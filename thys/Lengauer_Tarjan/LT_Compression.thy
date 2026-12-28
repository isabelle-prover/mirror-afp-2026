theory LT_Compression
  imports LT_Algorithm
begin

section \<open>Minimum labels on compressed tree segments\<close>

text \<open>The reference forest is fixed during a compression query. Each
  compressed edge skips a nonempty prefix of an original forest path; the
  label summarizes that prefix, excluding its next ancestor. This augments
  ordinary representative preservation with the LT-specific minimum label.
  Minimum selection itself is the existing list arg-min operation.\<close>

lemma choose_min_member: "choose_min key u v \<in> {u,v}"
  using arg_min_list_in[of "[u,v]" key] by simp

lemma choose_min_value: "key (choose_min key u v) = min (key u) (key v)"
  using f_arg_min_list_f[of "[u,v]" key] by simp

context ranked_forest
begin

definition lt_segments where
  "lt_segments s \<longleftrightarrow> (\<forall>v. case lt_ancestor s v of
      None \<Rightarrow> parent v = None \<and> lt_label s v = v
    | Some a \<Rightarrow> (\<exists>xs. forest_path v = xs @ forest_path a \<and> xs \<noteq> [] \<and>
        lt_label s v \<in> set xs \<and> (\<forall>x \<in> set xs. lt_semi s (lt_label s v) \<le> lt_semi s x)))"

lemma lt_segments_linked:
  assumes "lt_segments s" "lt_ancestor s v = Some a"
  obtains xs where "forest_path v = xs @ forest_path a" "xs \<noteq> []"
    "lt_label s v \<in> set xs" "\<forall>x \<in> set xs. lt_semi s (lt_label s v) \<le> lt_semi s x"
proof -
  note at_v = assms(1)[unfolded lt_segments_def, THEN spec, of v]
  show thesis using at_v assms(2) that by auto
qed

lemma lt_segments_decreasing:
  assumes "lt_segments s"
  shows "decreasing_ancestors s"
proof (unfold decreasing_ancestors_def, intro allI impI)
  fix v a assume va: "lt_ancestor s v = Some a"
  from lt_segments_linked[OF assms va] obtain xs where
    path: "forest_path v = xs @ forest_path a" and nonempty: "xs \<noteq> []" by blast
  have self: "a \<in> set (forest_path a)"
    using hd_in_set[OF forest_path_nonempty, of a] forest_path_head[of a] by simp
  have "a \<in> set (forest_path v)" using path self by simp
  then have av: "a \<le> v" by (rule forest_path_bound)
  have ne: "a \<noteq> v"
  proof
    assume "a = v"
    with path have "length (forest_path v) = length xs + length (forest_path v)"
      by (metis length_append)
    then have "xs = []" by simp
    with nonempty show False by contradiction
  qed
  show "a < v" using av ne by simp
qed

lemma lt_segments_label_bound:
  assumes "lt_segments s"
  shows "lt_label s v \<le> v"
proof (cases "lt_ancestor s v")
  case None
  note at_v = assms[unfolded lt_segments_def, THEN spec, of v]
  show ?thesis using at_v None by simp
next
  case (Some a)
  from lt_segments_linked[OF assms Some] obtain xs where
    path: "forest_path v = xs @ forest_path a" and label: "lt_label s v \<in> set xs" by blast
  have "lt_label s v \<in> set (forest_path v)" using path label by simp
  then show ?thesis by (rule forest_path_bound)
qed

lemma lt_segments_uncompressed:
  assumes "lt_ancestor s = parent" "lt_label s = id"
  shows "lt_segments s"
proof (unfold lt_segments_def assms, intro allI)
  fix v
  show "case parent v of None \<Rightarrow> parent v = None \<and> id v = v
    | Some a \<Rightarrow> (\<exists>xs. forest_path v = xs @ forest_path a \<and> xs \<noteq> [] \<and>
        id v \<in> set xs \<and> (\<forall>x \<in> set xs. lt_semi s (id v) \<le> lt_semi s x))"
  proof (cases "parent v")
    case None then show ?thesis by simp
  next
    case (Some a)
    have path: "forest_path v = [v] @ forest_path a"
      using Some by (subst forest_path.simps) simp
    show ?thesis using Some path by simp
  qed
qed

lemma lt_segments_identity:
  "lt_segments (lt_initial\<lparr>lt_ancestor := parent\<rparr>)"
  by (rule lt_segments_uncompressed) (simp_all add: lt_initial_def)

lemma lt_segments_update:
  assumes "lt_segments s"
    and "\<exists>xs. forest_path v = xs @ forest_path a \<and> xs \<noteq> [] \<and>
      l \<in> set xs \<and> (\<forall>x \<in> set xs. lt_semi s l \<le> lt_semi s x)"
  shows "lt_segments (s\<lparr>lt_label := (lt_label s)(v := l),
    lt_ancestor := (lt_ancestor s)(v := Some a)\<rparr>)"
  unfolding lt_segments_def
  apply (intro allI)
  subgoal for x
    using assms(1)[unfolded lt_segments_def, THEN spec, of x] assms(2)
    by (cases "x = v") (auto split: option.splits)
  done

lemma lt_segments_combine:
  assumes inv: "lt_segments s" and va: "lt_ancestor s v = Some a"
    and ab: "lt_ancestor s a = Some b"
  shows "lt_segments (s\<lparr>lt_label := (lt_label s)(v := choose_min (lt_semi s) (lt_label s v) (lt_label s a)),
    lt_ancestor := (lt_ancestor s)(v := Some b)\<rparr>)"
proof -
  from lt_segments_linked[OF inv va] obtain xs where
    vx: "forest_path v = xs @ forest_path a" and xn: "xs \<noteq> []"
    and vl: "lt_label s v \<in> set xs"
    and vm: "\<forall>x \<in> set xs. lt_semi s (lt_label s v) \<le> lt_semi s x" by blast
  from lt_segments_linked[OF inv ab] obtain ys where
    ay: "forest_path a = ys @ forest_path b" and yn: "ys \<noteq> []"
    and al: "lt_label s a \<in> set ys"
    and am: "\<forall>x \<in> set ys. lt_semi s (lt_label s a) \<le> lt_semi s x" by blast
  let ?l = "choose_min (lt_semi s) (lt_label s v) (lt_label s a)"
  have path: "forest_path v = (xs @ ys) @ forest_path b"
    using vx ay by (simp add: append_assoc)
  have member: "?l \<in> set (xs @ ys)"
    using choose_min_member[of "lt_semi s" "lt_label s v" "lt_label s a"] vl al by auto
  have left: "lt_semi s ?l \<le> lt_semi s (lt_label s v)" by (simp add: Let_def)
  have right: "lt_semi s ?l \<le> lt_semi s (lt_label s a)" by (simp add: Let_def)
  have minimum: "\<forall>x \<in> set (xs @ ys). lt_semi s ?l \<le> lt_semi s x"
    using left right vm am by (auto intro: order_trans)
  show ?thesis by (rule lt_segments_update[OF inv])
    (use path xn member minimum in \<open>intro exI[of _ "xs @ ys"]; simp\<close>)
qed

lemma lt_compress_preserves_segments:
  assumes "lt_segments s"
  shows "lt_segments (lt_compress fuel v s)"
  using assms
proof (induction fuel arbitrary: v s)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "lt_ancestor s v")
    case None then show ?thesis using Suc.prems by simp
  next
    case (Some a)
    note va = Some
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None with va show ?thesis using Suc.prems by simp
    next
      case (Some b)
      let ?t = "lt_compress fuel a s"
      have inv: "lt_segments ?t" by (rule Suc.IH[OF Suc.prems])
      have dec: "decreasing_ancestors s" by (rule lt_segments_decreasing[OF Suc.prems])
      have av: "a < v" using dec va by (auto simp: decreasing_ancestors_def)
      have frame: "lt_ancestor ?t v = Some a"
        using lt_compress_frame[OF dec av, of fuel] va by simp
      have linked: "lt_ancestor ?t a \<noteq> None"
        using Some lt_compress_preserves_roots[of fuel a s a] by simp
      then obtain c where ac: "lt_ancestor ?t a = Some c" by (cases "lt_ancestor ?t a") auto
      have "lt_segments (?t\<lparr>lt_label := (lt_label ?t)(v := choose_min (lt_semi ?t) (lt_label ?t v) (lt_label ?t a)),
        lt_ancestor := (lt_ancestor ?t)(v := Some c)\<rparr>)"
        by (rule lt_segments_combine[OF inv frame ac])
      then show ?thesis using va Some ac by (auto simp: Let_def split: if_splits)
    qed
  qed
qed

lemma lt_segments_root:
  assumes "lt_segments s" "lt_ancestor s v = None"
  shows "parent v = None" "lt_label s v = v"
  using assms(1)[unfolded lt_segments_def, THEN spec, of v] assms(2) by simp_all

lemma lt_segments_flat_query:
  assumes inv: "lt_segments s" and linked: "lt_ancestor s v = Some a"
    and root: "lt_ancestor s a = None"
  shows "lt_label s v \<in> set (eval_path v) \<and>
    (\<forall>x \<in> set (eval_path v). lt_semi s (lt_label s v) \<le> lt_semi s x)"
proof -
  from lt_segments_linked[OF inv linked] obtain xs where
    path: "forest_path v = xs @ forest_path a" and nonempty: "xs \<noteq> []"
    and label: "lt_label s v \<in> set xs"
    and minimum: "\<forall>x \<in> set xs. lt_semi s (lt_label s v) \<le> lt_semi s x" by blast
  have reference_root: "parent a = None" by (rule lt_segments_root(1)[OF inv root])
  have root_path: "forest_path a = [a]"
    using reference_root by (subst forest_path.simps) simp
  have reference_linked: "parent v \<noteq> None"
  proof
    assume "parent v = None"
    then have v_path: "forest_path v = [v]" by (subst forest_path.simps) simp
    have lengths: "length (forest_path v) = length xs + length (forest_path a)"
      using path by simp
    have "1 = length xs + 1" using lengths by (simp only: root_path v_path; simp)
    then have "xs = []" by simp
    with nonempty show False by contradiction
  qed
  have query_path: "eval_path v = xs"
    by (simp only: eval_path_def if_not_P[OF reference_linked] path root_path butlast_snoc)
  show ?thesis using label minimum by (simp only: query_path)
qed

lemma lt_eval_segments:
  assumes inv: "lt_segments s" and bound: "v \<le> fuel"
  shows "case lt_eval fuel v s of (u,t) \<Rightarrow>
    lt_segments t \<and> lt_semi t = lt_semi s \<and> u \<in> set (eval_path v) \<and>
      (\<forall>x \<in> set (eval_path v). lt_semi s u \<le> lt_semi s x)"
proof (cases "lt_ancestor s v")
  case None
  have reference_root: "parent v = None" by (rule lt_segments_root(1)[OF inv None])
  show ?thesis using None reference_root inv by (simp add: lt_eval_def eval_path_def)
next
  case (Some a)
  let ?t = "lt_compress fuel v s"
  have invt: "lt_segments ?t" by (rule lt_compress_preserves_segments[OF inv])
  have linked: "lt_ancestor ?t v \<noteq> None"
    using Some lt_compress_preserves_roots[of fuel v s v] by simp
  then obtain b where vb: "lt_ancestor ?t v = Some b" by (cases "lt_ancestor ?t v") auto
  have flat: "\<forall>b. lt_ancestor ?t v = Some b \<longrightarrow> lt_ancestor ?t b = None"
    by (rule lt_compress_query_flat[OF lt_segments_decreasing[OF inv] bound])
  have root: "lt_ancestor ?t b = None" using flat vb by blast
  have minimum: "lt_label ?t v \<in> set (eval_path v) \<and>
    (\<forall>x \<in> set (eval_path v). lt_semi ?t (lt_label ?t v) \<le> lt_semi ?t x)"
    by (rule lt_segments_flat_query[OF invt vb root])
  show ?thesis using Some invt minimum by (simp add: lt_eval_def Let_def)
qed

lemma lt_eval_reference_value:
  assumes "lt_segments s" "v \<le> fuel"
  shows "lt_semi s (fst (lt_eval fuel v s)) = lt_semi s (reference_eval (lt_semi s) v)"
proof -
  let ?u = "fst (lt_eval fuel v s)"
  from lt_eval_segments[OF assms] have member: "?u \<in> set (eval_path v)"
    and minimum: "\<forall>x \<in> set (eval_path v). lt_semi s ?u \<le> lt_semi s x"
    by (auto split: prod.splits)
  have ref: "reference_eval (lt_semi s) v \<in> set (eval_path v)"
    and ref_min: "\<forall>x \<in> set (eval_path v). lt_semi s (reference_eval (lt_semi s) v) \<le> lt_semi s x"
    using reference_eval_spec[of "lt_semi s" v] by auto
  show ?thesis using member minimum ref ref_min by (intro antisym) auto
qed


lemma lt_segments_root_key_update:
  assumes inv: "lt_segments s" and root: "parent r = None"
  shows "lt_segments (s\<lparr>lt_semi := (lt_semi s)(r := k)\<rparr>)"
  unfolding lt_segments_def
  apply (intro allI)
  subgoal for v
  proof (cases "lt_ancestor s v")
    case None
    show ?thesis using lt_segments_root[OF inv None] None by simp
  next
    case (Some a)
    from lt_segments_linked[OF inv Some] obtain xs where
      path: "forest_path v = xs @ forest_path a" and nonempty: "xs \<noteq> []"
      and label: "lt_label s v \<in> set xs"
      and minimum: "\<forall>x \<in> set xs. lt_semi s (lt_label s v) \<le> lt_semi s x" by blast
    have no_root: "r \<notin> set xs" using forest_path_prefix_no_root[OF path] root by blast
    have label_ne: "lt_label s v \<noteq> r" using no_root label by auto
    show ?thesis using Some path nonempty label minimum no_root label_ne
      by (auto intro!: exI[of _ xs])
  qed
  done

lemma lt_eval_index_bound:
  assumes "lt_segments s"
  shows "fst (lt_eval fuel v s) \<le> v"
proof (cases "lt_ancestor s v")
  case None then show ?thesis by (simp add: lt_eval_def)
next
  case (Some a)
  have "lt_label (lt_compress fuel v s) v \<le> v"
    by (rule lt_segments_label_bound[OF lt_compress_preserves_segments[OF assms]])
  with Some show ?thesis by (simp add: lt_eval_def Let_def)
qed

lemma lt_segments_link_root:
  assumes inv: "lt_segments s" and root: "lt_ancestor s w = None" and pw: "p < w"
  shows "ranked_forest.lt_segments (parent(w := Some p)) (lt_link p w s)"
proof -
  have reference_root: "parent w = None" by (rule lt_segments_root(1)[OF inv root])
  have root_label: "lt_label s w = w" by (rule lt_segments_root(2)[OF inv root])
  interpret linked: ranked_forest "parent(w := Some p)"
    by unfold_locales (use pw parent_decreases in \<open>auto split: if_splits\<close>)
  show ?thesis
    unfolding linked.lt_segments_def
    apply (intro allI)
    subgoal for v
    proof (cases "v = w")
      case True
      have path: "linked.forest_path w = [w] @ linked.forest_path p"
        by (subst linked.forest_path.simps) simp
      show ?thesis using True root_label path
        by (auto simp: lt_link_def intro!: exI[of _ "[w]"])
    next
      case False
      show ?thesis
      proof (cases "lt_ancestor s v")
        case None
        show ?thesis using False None lt_segments_root[OF inv None]
          by (simp add: lt_link_def)
      next
        case (Some a)
        from lt_segments_linked[OF inv Some] obtain xs where
          path: "forest_path v = xs @ forest_path a" and nonempty: "xs \<noteq> []"
          and label: "lt_label s v \<in> set xs"
          and minimum: "\<forall>x \<in> set xs. lt_semi s (lt_label s v) \<le> lt_semi s x" by blast
        have newpath: "linked.forest_path v = xs @ linked.forest_path a"
          by (rule forest_path_link_prefix[OF reference_root pw path])
        show ?thesis using False Some newpath nonempty label minimum
          by (auto simp: lt_link_def intro!: exI[of _ xs])
      qed
    qed
    done
qed

lemma lt_segments_cong:
  assumes "lt_ancestor t = lt_ancestor s" "lt_label t = lt_label s" "lt_semi t = lt_semi s"
  shows "lt_segments t \<longleftrightarrow> lt_segments s"
  unfolding lt_segments_def
  apply (rule all_cong1)
  subgoal for v using assms by (cases "lt_ancestor s v") simp_all
  done

lemma lt_eval_preserves_segments:
  assumes "lt_segments s"
  shows "lt_segments (snd (lt_eval fuel v s))"
proof (cases "lt_ancestor s v")
  case None then show ?thesis using assms by (simp add: lt_eval_def)
next
  case (Some a)
  have "lt_segments (lt_compress fuel v s)"
    by (rule lt_compress_preserves_segments[OF assms])
  with Some show ?thesis by (simp add: lt_eval_def Let_def)
qed

lemma scan_predecessor_preserves_segments:
  assumes inv: "lt_segments s" and root: "parent w = None"
  shows "lt_segments (scan_predecessor fuel w s v)"
proof -
  obtain u t where eval: "lt_eval fuel v s = (u,t)" by (cases "lt_eval fuel v s") auto
  have invt: "lt_segments t"
    using lt_eval_preserves_segments[OF inv, of fuel v] eval by simp
  have "lt_segments (t\<lparr>lt_semi := (lt_semi t)(w := min (lt_semi t w) (lt_semi t u))\<rparr>)"
    by (rule lt_segments_root_key_update[OF invt root])
  then show ?thesis using eval by (simp add: scan_predecessor_def Let_def)
qed

lemma scan_predecessor_key:
  assumes inv: "lt_segments s" and bound: "v \<le> fuel"
  shows "lt_semi (scan_predecessor fuel w s v) w =
    min (lt_semi s w) (lt_semi s (reference_eval (lt_semi s) v))"
proof -
  obtain u t where eval: "lt_eval fuel v s = (u,t)" by (cases "lt_eval fuel v s") auto
  have semi: "lt_semi t = lt_semi s" using lt_eval_preserves_semi[of fuel v s] eval by simp
  have key_value: "lt_semi s u = lt_semi s (reference_eval (lt_semi s) v)"
    using lt_eval_reference_value[OF inv bound] eval by simp
  show ?thesis using eval semi key_value by (simp add: scan_predecessor_def Let_def)
qed

lemma process_bucket_preserves_segments:
  assumes inv: "lt_segments s"
  shows "lt_segments (process_bucket_vertex fuel p s v)"
proof -
  obtain u t where eval: "lt_eval fuel v s = (u,t)" by (cases "lt_eval fuel v s") auto
  have invt: "lt_segments t"
    using lt_eval_preserves_segments[OF inv, of fuel v] eval by simp
  have "lt_segments (t\<lparr>lt_idom := (lt_idom t)(v := Some d)\<rparr>)" for d
    using lt_segments_cong[of "t\<lparr>lt_idom := (lt_idom t)(v := Some d)\<rparr>" t] invt by simp
  then show ?thesis using eval by (simp add: process_bucket_vertex_def Let_def)
qed


lemma lt_segments_root_iff:
  assumes inv: "lt_segments s"
  shows "lt_ancestor s w = None \<longleftrightarrow> parent w = None"
proof
  assume "lt_ancestor s w = None"
  then show "parent w = None" by (rule lt_segments_root(1)[OF inv])
next
  assume root: "parent w = None"
  show "lt_ancestor s w = None"
  proof (rule ccontr)
    assume "lt_ancestor s w \<noteq> None"
    then obtain a where wa: "lt_ancestor s w = Some a" by (cases "lt_ancestor s w") auto
    from lt_segments_linked[OF inv wa] obtain xs where
      path: "forest_path w = xs @ forest_path a" and nonempty: "xs \<noteq> []" by blast
    have singleton: "forest_path w = [w]" using root by (subst forest_path.simps) simp
    have "length (forest_path w) = length xs + length (forest_path a)"
      by (simp only: path length_append)
    then have "length xs + length (forest_path a) = 1" using singleton by simp
    moreover have "0 < length xs" using nonempty by simp
    moreover have "0 < length (forest_path a)" using forest_path_nonempty[of a] by simp
    ultimately show False by arith
  qed
qed

lemma scan_predecessors_preserve_segments:
  assumes inv: "lt_segments s" and root: "parent w = None"
  shows "lt_segments (foldl (scan_predecessor fuel w) s vs)"
  unfolding foldl_conv_fold
  by (rule fold_invariant[where Q="\<lambda>_. True" and P=lt_segments])
    (auto intro: inv scan_predecessor_preserves_segments[OF _ root])

lemma process_bucket_preserves_segments_fold:
  assumes inv: "lt_segments s"
  shows "lt_segments (foldl (process_bucket_vertex fuel p) s vs)"
  unfolding foldl_conv_fold
  by (rule fold_invariant[where Q="\<lambda>_. True" and P=lt_segments])
    (auto intro: inv process_bucket_preserves_segments)

lemma lt_reverse_step_preserves_segments:
  assumes inv: "lt_segments s" and root: "parent w = None" and pw: "par w < w"
  shows "ranked_forest.lt_segments (parent(w := Some (par w)))
    (lt_reverse_step fuel preds par s w)"
proof -
  let ?t = "foldl (scan_predecessor fuel w) s (preds w)"
  let ?b = "lt_semi ?t w"
  let ?t' = "?t\<lparr>lt_bucket := (lt_bucket ?t)(?b := w # lt_bucket ?t ?b)\<rparr>"
  let ?t'' = "lt_link (par w) w ?t'"
  let ?t''' = "foldl (process_bucket_vertex fuel (par w)) ?t'' (lt_bucket ?t'' (par w))"
  have invt: "lt_segments ?t" by (rule scan_predecessors_preserve_segments[OF inv root])
  have invt': "lt_segments ?t'" using lt_segments_cong[of ?t' ?t] invt by simp
  have root': "lt_ancestor ?t' w = None" using lt_segments_root_iff[OF invt'] root by simp
  interpret linked: ranked_forest "parent(w := Some (par w))"
    by unfold_locales (use pw parent_decreases in \<open>auto split: if_splits\<close>)
  have invt'': "linked.lt_segments ?t''" by (rule lt_segments_link_root[OF invt' root' pw])
  have invt''': "linked.lt_segments ?t'''"
    by (rule linked.process_bucket_preserves_segments_fold[OF invt''])
  show ?thesis using invt''' linked.lt_segments_cong[of
    "?t'''\<lparr>lt_bucket := (lt_bucket ?t''')(par w := [])\<rparr>" ?t''']
    by (simp add: lt_reverse_step_def Let_def)
qed

lemma lt_correct_step_preserves_segments:
  assumes "lt_segments s"
  shows "lt_segments (lt_correct_step s w)"
proof -
  have update: "lt_segments (s\<lparr>lt_idom := f\<rparr>)" for f
    using lt_segments_cong[of "s\<lparr>lt_idom := f\<rparr>" s] assms by simp
  show ?thesis using assms update by (auto simp: lt_correct_step_def split: option.splits)
qed

lemma eval_path_root_member:
  assumes root: "parent w = None" and member: "w \<in> set (eval_path v)"
  shows "v = w"
proof (cases "parent v")
  case None then show ?thesis using member by (simp add: eval_path_def)
next
  case (Some a)
  have mem: "w \<in> set (forest_path v)"
    using member Some by (auto simp: eval_path_def dest: in_set_butlastD)
  have "w = last (forest_path v)" by (rule forest_path_root_unique[OF mem root])
  with eval_path_excludes_root[of v] Some member show ?thesis by simp
qed

lemma reference_eval_key_cong:
  assumes "\<And>x. x \<in> set (eval_path v) \<Longrightarrow> key x = key' x"
  shows "key (reference_eval key v) = key' (reference_eval key' v)"
proof -
  have "key ` set (eval_path v) = key' ` set (eval_path v)" using assms by auto
  then show ?thesis
    by (simp add: reference_eval_def f_arg_min_list_f[OF eval_path_nonempty])
qed

lemma scan_predecessor_accumulator:
  assumes inv: "lt_segments s" and root: "parent w = None" and bound: "v \<le> fuel"
    and semi: "lt_semi s = key(w := c)" and lower: "c \<le> key w"
  shows "lt_semi (scan_predecessor fuel w s v) =
    key(w := min c (key (reference_eval key v)))"
proof -
  have acc: "min c (lt_semi s (reference_eval (lt_semi s) v)) =
    min c (key (reference_eval key v))"
  proof (cases "v = w")
    case True
    have query: "eval_path v = [w]" using True root by (simp add: eval_path_def)
    show ?thesis using lower semi by (simp add: reference_eval_def query)
  next
    case False
    have agree: "lt_semi s x = key x" if "x \<in> set (eval_path v)" for x
      using semi eval_path_root_member[where v=v, OF root] False that by auto
    show ?thesis
      using reference_eval_key_cong[where v=v and key="lt_semi s" and key'=key, OF agree]
      by simp
  qed
  obtain u t where eval: "lt_eval fuel v s = (u,t)" by (cases "lt_eval fuel v s") auto
  have semit: "lt_semi t = lt_semi s" using lt_eval_preserves_semi[of fuel v s] eval by simp
  have at_w: "lt_semi (scan_predecessor fuel w s v) w =
    min c (key (reference_eval key v))"
    using scan_predecessor_key[OF inv bound, of w] semi acc by simp
  show ?thesis
    using eval semit semi at_w by (auto simp: scan_predecessor_def Let_def fun_eq_iff)
qed

lemma scan_predecessors_accumulator:
  assumes inv: "lt_segments s" and root: "parent w = None"
    and bounds: "\<And>v. v \<in> set vs \<Longrightarrow> v \<le> fuel"
    and semi: "lt_semi s = key(w := c)" and lower: "c \<le> key w"
  shows "lt_semi (foldl (scan_predecessor fuel w) s vs) =
    key(w := foldl min c (map (\<lambda>v. key (reference_eval key v)) vs))"
  using inv bounds semi lower
proof (induction vs arbitrary: s c)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  let ?t = "scan_predecessor fuel w s v"
  let ?c = "min c (key (reference_eval key v))"
  have bound: "v \<le> fuel" using Cons.prems(2) by simp
  have invt: "lt_segments ?t"
    by (rule scan_predecessor_preserves_segments[OF Cons.prems(1) root])
  have semit: "lt_semi ?t = key(w := ?c)"
    by (rule scan_predecessor_accumulator[OF Cons.prems(1) root bound Cons.prems(3,4)])
  have lower: "?c \<le> key w" using Cons.prems(4) by simp
  have bounds: "x \<le> fuel" if "x \<in> set vs" for x using Cons.prems(2) that by simp
  show ?case using Cons.IH[OF invt bounds semit lower] by simp
qed

lemma scan_predecessors_key:
  assumes inv: "lt_segments s" and root: "parent w = None"
    and bounds: "\<And>v. v \<in> set vs \<Longrightarrow> v \<le> fuel"
  shows "lt_semi (foldl (scan_predecessor fuel w) s vs) =
    (lt_semi s)(w := foldl min (lt_semi s w)
      (map (\<lambda>v. lt_semi s (reference_eval (lt_semi s) v)) vs))"
  by (rule scan_predecessors_accumulator[OF inv root bounds]) simp_all

end

text \<open>The next invariant follows the evolving uncompressed reference forest.
  A vertex receives its reference parent exactly when its reverse step is run.
  Distinctness ensures that each such step links a current root. No property
  of the predecessor lists, or of the provisional dominators, is needed for
  this minimum-label invariant.\<close>

definition processed_parent where
  "processed_parent par ws v = (if v \<in> set ws then Some (par v) else None)"

lemma processed_parent_nonroot_graph:
  "{(p,v). processed_parent par [1..<n] v = Some p} =
    {(p,v). 0 < v \<and> v < n \<and> p = par v}"
  by (auto simp: processed_parent_def Suc_le_eq eq_commute split: if_splits)

lemma processed_parent_ranked:
  assumes "\<And>w. w \<in> set ws \<Longrightarrow> par w < w"
  shows "ranked_forest (processed_parent par ws)"
  by unfold_locales (use assms in \<open>auto simp: processed_parent_def split: if_splits\<close>)

lemma reverse_steps_preserve_segments:
  assumes distinct: "distinct ws" and decreasing: "\<And>w. w \<in> set ws \<Longrightarrow> par w < w"
  shows "ranked_forest.lt_segments (processed_parent par ws)
    (foldl (lt_reverse_step fuel preds par) lt_initial ws)"
  using assms
proof (induction ws rule: rev_induct)
  case Nil
  interpret empty: ranked_forest "processed_parent par []"
    by (rule processed_parent_ranked) simp
  have "empty.lt_segments lt_initial"
    by (rule empty.lt_segments_uncompressed) (simp_all add: processed_parent_def lt_initial_def fun_eq_iff)
  then show ?case by simp
next
  case (snoc w ws)
  have distinct_ws: "distinct ws" and fresh: "w \<notin> set ws" using snoc.prems(1) by auto
  have decreasing_ws: "par v < v" if "v \<in> set ws" for v
    using snoc.prems(2) that by simp
  have pw: "par w < w" using snoc.prems(2) by simp
  interpret reference: ranked_forest "processed_parent par ws"
    by (rule processed_parent_ranked[OF decreasing_ws])
  have inv: "reference.lt_segments (foldl (lt_reverse_step fuel preds par) lt_initial ws)"
    by (rule snoc.IH[OF distinct_ws decreasing_ws])
  have root: "processed_parent par ws w = None"
    using fresh by (simp add: processed_parent_def)
  have new_parent: "(processed_parent par ws)(w := Some (par w)) = processed_parent par (ws @ [w])"
    by (rule ext) (auto simp: processed_parent_def)
  show ?case using reference.lt_reverse_step_preserves_segments[
      where par=par and w=w and fuel=fuel and preds=preds, OF inv root pw]
    by (simp add: new_parent)
qed

lemma lt_numbered_segments:
  assumes decreasing: "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w < w"
  shows "ranked_forest.lt_segments (processed_parent par [1..<k]) (lt_numbered k preds par)"
proof -
  let ?ws = "rev [1..<k]"
  have dec: "par w < w" if "w \<in> set ?ws" for w using decreasing that by auto
  interpret reference: ranked_forest "processed_parent par [1..<k]"
    by (rule processed_parent_ranked) (use decreasing in auto)
  have same: "processed_parent par ?ws = processed_parent par [1..<k]"
    by (simp add: processed_parent_def fun_eq_iff)
  have inv: "reference.lt_segments (foldl (lt_reverse_step k preds par) lt_initial ?ws)"
    using reverse_steps_preserve_segments[where ws="rev [1..<k]" and par=par and fuel=k and preds=preds,
      OF distinct_rev[THEN iffD2, OF distinct_upt] dec]
    by (simp only: same)
  have "reference.lt_segments (fold (\<lambda>x s. lt_correct_step s x) [1..<k]
      (foldl (lt_reverse_step k preds par) lt_initial ?ws))"
    apply (rule fold_invariant[where Q="\<lambda>_. True" and P=reference.lt_segments])
      apply simp
     apply (rule inv)
    by (rule reference.lt_correct_step_preserves_segments) assumption
  then show ?thesis by (simp only: lt_numbered_def foldl_conv_fold[symmetric])
qed

lemma lt_numbered_decreasing:
  assumes "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w < w"
  shows "decreasing_ancestors (lt_numbered k preds par)"
proof -
  interpret reference: ranked_forest "processed_parent par [1..<k]"
    by (rule processed_parent_ranked) (use assms in auto)
  show ?thesis by (rule reference.lt_segments_decreasing[OF lt_numbered_segments[OF assms]])
qed

lemma lt_numbered_label_bound:
  assumes "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w < w"
  shows "lt_label (lt_numbered k preds par) v \<le> v"
proof -
  interpret reference: ranked_forest "processed_parent par [1..<k]"
    by (rule processed_parent_ranked) (use assms in auto)
  show ?thesis
    by (rule reference.lt_segments_label_bound[OF lt_numbered_segments[OF assms]])
qed

lemma lt_numbered_root_label:
  assumes "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w < w"
  shows "lt_ancestor (lt_numbered k preds par) 0 = None \<and> lt_label (lt_numbered k preds par) 0 = 0"
proof -
  interpret reference: ranked_forest "processed_parent par [1..<k]"
    by (rule processed_parent_ranked) (use assms in auto)
  have inv: "reference.lt_segments (lt_numbered k preds par)"
    by (rule lt_numbered_segments[OF assms])
  have "processed_parent par [1..<k] 0 = None" by (simp add: processed_parent_def)
  then have root: "lt_ancestor (lt_numbered k preds par) 0 = None"
    using reference.lt_segments_root_iff[OF inv, of 0] by simp
  show ?thesis using root reference.lt_segments_root(2)[OF inv root] by simp
qed

end
