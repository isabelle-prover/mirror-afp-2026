theory LT_Run_Cost
  imports LT_Compression_Cost LT_Refine
begin

section \<open>Operation counts of a run\<close>

subsection \<open>Compression queries of the algorithm\<close>

context ranked_forest
begin

lemma eval_path_bound:
  assumes "x\<in>set (eval_path v)"
  shows "x\<le>v"
proof (cases "parent v")
  case None then show ?thesis using assms by (simp add: eval_path_def)
next
  case (Some a)
  have "x\<in>set (forest_path v)" using assms Some
    by (auto simp: eval_path_def dest: in_set_butlastD)
  then show ?thesis by (rule forest_path_bound)
qed

lemma eval_path_gpath:
  "gpath (\<lambda>x y. parent x=Some y) v (eval_path v) (last (eval_path v))"
proof (cases "parent v")
  case None then show ?thesis by (simp add: eval_path_singleton gpath_single)
next
  case (Some a)
  let ?ep="eval_path v"
  let ?root="last (forest_path v)"
  have ep: "?ep=butlast (forest_path v)" using Some by (simp add: eval_path_def)
  have path: "forest_path v=?ep@[?root]" using ep by simp
  have rebuilt: "?ep=butlast ?ep@[last ?ep]" using eval_path_nonempty[of v] by simp
  have split: "forest_path v=butlast ?ep@last ?ep#[?root]"
  proof -
    have "forest_path v=?ep@[?root]" by (rule path)
    also have "...=(butlast ?ep@[last ?ep])@[?root]" by (rule arg_cong[OF rebuilt])
    also have "...=butlast ?ep@last ?ep#[?root]" by simp
    finally show ?thesis .
  qed
  have full: "gpath (\<lambda>x y. parent x=Some y) v (butlast ?ep@last ?ep#[?root]) ?root"
    using forest_path_gpath[of v]
      arg_cong[where f="\<lambda>ys. gpath (\<lambda>x y. parent x=Some y) v ys ?root", OF split]
    by blast
  have pre: "gpath (\<lambda>x y. parent x=Some y) v (butlast ?ep@[last ?ep]) (last ?ep)"
    by (rule gpath_split_at(1)[OF full])
  show ?thesis using pre eval_path_nonempty[of v] by simp
qed


lemma eval_path_last_linked:
  assumes linked: "parent v\<noteq>None"
  shows "parent (last (eval_path v))\<noteq>None"
proof
  assume root: "parent (last (eval_path v))=None"
  have member: "last (eval_path v)\<in>set (eval_path v)"
    by (rule last_in_set[OF eval_path_nonempty])
  have "v=last (eval_path v)" by (rule eval_path_root_member[OF root member])
  then show False using root linked by simp
qed

end

lemma lt_compress_ancestor_path:
  assumes dec: "decreasing_ancestors s" and bound: "v\<le>fuel"
  shows "lt_ancestor (lt_compress fuel v s)=
    lt_pc_step (lt_ancestor s) (ranked_forest.eval_path (lt_ancestor s) v)"
  using bound
proof (induction fuel arbitrary: v)
  case 0
  have v: "v=0" using "0.prems" by simp
  have root: "lt_ancestor s v=None"
    using dec v by (cases "lt_ancestor s v") (auto simp: decreasing_ancestors_def)
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  show ?case by (simp add: f.eval_path_singleton[OF root])
next
  case (Suc fuel)
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  show ?case
  proof (cases "lt_ancestor s v")
    case None then show ?thesis by (simp add: f.eval_path_singleton)
  next
    case (Some p)
    note vp=Some
    have pv: "p<v" by (rule f.parent_decreases[OF vp])
    have pb: "p\<le>fuel" using pv Suc.prems by arith
    show ?thesis
    proof (cases "lt_ancestor s p")
      case None
      have path: "f.eval_path v=[v]"
        by (simp add: f.eval_path_linked[OF vp] f.forest_path.simps None)
      show ?thesis by (simp add: vp None path)
    next
      case (Some a)
      let ?ep="f.eval_path p"
      have path: "f.eval_path v=v#?ep"
        by (simp only: f.eval_path_linked[OF vp]; simp add: f.eval_path_def Some)
      have nonempty: "?ep\<noteq>[]" by (rule f.eval_path_nonempty)
      have member: "p\<in>set ?ep" by (simp add: f.eval_path_linked[OF Some])
      have outside: "v\<notin>set ?ep" using f.eval_path_bound[of v p] pv by auto
      show ?thesis using Suc.IH[OF pb] nonempty member outside
        by (auto simp: vp Some Let_def path lt_pc_step_def fun_eq_iff)
    qed
  qed
qed

definition lt_pc_extend :: "(nat\<Rightarrow>nat option)\<Rightarrow>(nat\<Rightarrow>nat option)\<Rightarrow>nat\<Rightarrow>nat option" where
  "lt_pc_extend P A x=(case A x of None\<Rightarrow>P x | Some a\<Rightarrow>Some a)"

lemma lt_pc_extend_edge:
  "A x=Some y \<Longrightarrow> lt_pc_extend P A x=Some y"
  by (simp add: lt_pc_extend_def)

lemma lt_pc_extend_decreases:
  assumes original: "ranked_forest P" and actual: "ranked_forest A"
  shows "ranked_forest (lt_pc_extend P A)"
  by unfold_locales
    (use ranked_forest.parent_decreases[OF original] ranked_forest.parent_decreases[OF actual] in
      \<open>auto simp: lt_pc_extend_def split: option.splits\<close>)

lemma lt_pc_extend_link:
  assumes "A w=None" "P w=Some p"
  shows "lt_pc_extend P (A(w:=Some p))=lt_pc_extend P A"
  using assms by (auto simp: lt_pc_extend_def fun_eq_iff)

lemma lt_pc_extend_step:
  assumes nonempty: "xs\<noteq>[]" and last: "A (last xs)\<noteq>None"
  shows "lt_pc_extend P (lt_pc_step A xs)=lt_pc_step (lt_pc_extend P A) xs"
  using nonempty last
  by (auto simp: lt_pc_extend_def lt_pc_step_def fun_eq_iff split: option.splits)

lemma lt_eval_pc_step:
  assumes dec: "decreasing_ancestors s" and bound: "v\<le>fuel"
  shows "lt_pc_extend P (lt_ancestor (snd (lt_eval fuel v s)))=
    lt_pc_step (lt_pc_extend P (lt_ancestor s)) (ranked_forest.eval_path (lt_ancestor s) v)"
proof -
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  show ?thesis
  proof (cases "lt_ancestor s v")
    case None then show ?thesis by (simp add: lt_eval_def f.eval_path_singleton)
  next
    case (Some a)
    let ?ep="f.eval_path v"
    have linked: "lt_ancestor s (last ?ep)\<noteq>None"
      by (rule f.eval_path_last_linked) (simp add: Some)
    have after: "lt_ancestor (snd (lt_eval fuel v s))=lt_pc_step (lt_ancestor s) ?ep"
      using lt_compress_ancestor_path[OF dec bound] Some by (simp add: lt_eval_def Let_def)
    show ?thesis
      using lt_pc_extend_step[where P=P and A="lt_ancestor s" and xs="?ep", OF f.eval_path_nonempty[of v] linked]
      by (simp only: after)
  qed
qed

lemma lt_eval_pc_work:
  assumes dec: "decreasing_ancestors s" and bound: "v\<le>fuel"
  shows "lt_pc_cost (lt_pc_extend P (lt_ancestor s)) (ranked_forest.eval_path (lt_ancestor s) v)=
    lt_compress_work fuel v s"
proof -
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  note work=lt_compress_work_eval_path[OF dec bound]
  show ?thesis
  proof (cases "lt_ancestor s v")
    case None
    show ?thesis using work by (simp add: f.eval_path_singleton[OF None] lt_pc_cost_def)
  next
    case (Some a)
    let ?ep="f.eval_path v"
    have linked: "lt_ancestor s (last ?ep)\<noteq>None"
      by (rule f.eval_path_last_linked) (simp add: Some)
    then obtain r where edge: "lt_ancestor s (last ?ep)=Some r"
      by (cases "lt_ancestor s (last ?ep)") auto
    have target: "lt_pc_extend P (lt_ancestor s) (last ?ep)=Some r"
      by (rule lt_pc_extend_edge[where P=P and A="lt_ancestor s", OF edge])
    show ?thesis using work by (simp add: lt_pc_cost_def f.eval_path_nonempty target)
  qed
qed

lemma lt_eval_pc_path:
  assumes dec: "decreasing_ancestors s"
  shows "lt_pc_path (lt_pc_extend P (lt_ancestor s)) (ranked_forest.eval_path (lt_ancestor s) v)"
proof -
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  let ?ep="f.eval_path v"
  have original: "gpath (\<lambda>x y. lt_ancestor s x=Some y) v ?ep (last ?ep)"
    by (rule f.eval_path_gpath)
  have lifted: "gpath (\<lambda>x y. lt_pc_extend P (lt_ancestor s) x=Some y) (id v) (map id ?ep) (id (last ?ep))"
    by (rule gpath_map_on[OF original]) (auto simp: lt_pc_extend_def)
  show ?thesis using lifted gpath_endpoints[OF original] by (simp add: lt_pc_path_def)
qed

lemma lt_eval_pc_nodes:
  assumes dec: "decreasing_ancestors s" and vb: "v<k"
  shows "set (ranked_forest.eval_path (lt_ancestor s) v)\<subseteq>{..<k}"
proof -
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  show ?thesis using f.eval_path_bound[where v=v] vb by (auto intro: le_less_trans)
qed

lemma lt_eval_decreasing:
  "decreasing_ancestors s \<Longrightarrow> decreasing_ancestors (snd (lt_eval fuel v s))"
  by (auto simp: lt_eval_def Let_def intro: lt_compress_preserves_decreasing)

lemma lt_eval_root_iff:
  "(lt_ancestor (snd (lt_eval fuel v s)) x=None)\<longleftrightarrow>(lt_ancestor s x=None)"
  by (simp add: lt_eval_def Let_def lt_compress_preserves_roots)

lemma lt_scan_decreasing:
  "decreasing_ancestors s \<Longrightarrow> decreasing_ancestors (scan_predecessor fuel w s v)"
  using lt_eval_decreasing[where s=s and fuel=fuel and v=v]
  by (simp add: scan_predecessor_def case_prod_beta Let_def decreasing_ancestors_def)

lemma lt_process_decreasing:
  "decreasing_ancestors s \<Longrightarrow> decreasing_ancestors (process_bucket_vertex fuel p s v)"
  using lt_eval_decreasing[where s=s and fuel=fuel and v=v]
  by (simp add: process_bucket_vertex_def case_prod_beta Let_def decreasing_ancestors_def)

lemma lt_scan_root_iff:
  "(lt_ancestor (scan_predecessor fuel w s v) x=None)\<longleftrightarrow>(lt_ancestor s x=None)"
  by (simp add: scan_predecessor_def case_prod_beta Let_def lt_eval_root_iff)

lemma lt_process_root_iff:
  "(lt_ancestor (process_bucket_vertex fuel p s v) x=None)\<longleftrightarrow>(lt_ancestor s x=None)"
  by (simp add: process_bucket_vertex_def case_prod_beta Let_def lt_eval_root_iff)

lemma lt_scan_pc_step:
  assumes "decreasing_ancestors s" "v\<le>fuel"
  shows "lt_pc_extend P (lt_ancestor (scan_predecessor fuel w s v))=
    lt_pc_step (lt_pc_extend P (lt_ancestor s)) (ranked_forest.eval_path (lt_ancestor s) v)"
  using lt_eval_pc_step[where P=P, OF assms]
  by (simp add: scan_predecessor_def case_prod_beta Let_def)

lemma lt_process_pc_step:
  assumes "decreasing_ancestors s" "v\<le>fuel"
  shows "lt_pc_extend P (lt_ancestor (process_bucket_vertex fuel p s v))=
    lt_pc_step (lt_pc_extend P (lt_ancestor s)) (ranked_forest.eval_path (lt_ancestor s) v)"
  using lt_eval_pc_step[where P=P, OF assms]
  by (simp add: process_bucket_vertex_def case_prod_beta Let_def)

lemma lt_scan_fold_decreasing:
  "decreasing_ancestors s \<Longrightarrow> decreasing_ancestors (foldl (scan_predecessor fuel w) s vs)"
  unfolding foldl_conv_fold
  by (rule fold_invariant[where Q="\<lambda>_. True"]) (auto intro: lt_scan_decreasing)

lemma lt_process_fold_decreasing:
  "decreasing_ancestors s \<Longrightarrow> decreasing_ancestors (foldl (process_bucket_vertex fuel p) s vs)"
  unfolding foldl_conv_fold
  by (rule fold_invariant[where Q="\<lambda>_. True"]) (auto intro: lt_process_decreasing)

lemma lt_scan_fold_root_iff:
  "(lt_ancestor (foldl (scan_predecessor fuel w) s vs) x=None)\<longleftrightarrow>(lt_ancestor s x=None)"
  by (induction vs arbitrary: s) (simp_all add: lt_scan_root_iff)

lemma lt_process_fold_root_iff:
  "(lt_ancestor (foldl (process_bucket_vertex fuel p) s vs) x=None)\<longleftrightarrow>(lt_ancestor s x=None)"
  by (induction vs arbitrary: s) (simp_all add: lt_process_root_iff)

subsection \<open>The predecessor and bucket query traces\<close>

text \<open>These lists record the compression paths of the queries in their
  successive functional states. They are proof data only.\<close>

lemma lt_pc_sequence_append:
  "lt_pc_sequence X p (xss@yss)\<longleftrightarrow>
    lt_pc_sequence X p xss \<and> lt_pc_sequence X (foldl lt_pc_step p xss) yss"
  by (induction xss arbitrary: p) auto

lemma lt_pc_total_cost_append:
  "lt_pc_total_cost p (xss@yss)=lt_pc_total_cost p xss+
    lt_pc_total_cost (foldl lt_pc_step p xss) yss"
  by (induction xss arbitrary: p) (simp_all add: add.assoc)

fun lt_scan_paths :: "nat\<Rightarrow>nat\<Rightarrow>lt_state\<Rightarrow>nat list\<Rightarrow>nat list list" where
  "lt_scan_paths fuel w s []=[]"
| "lt_scan_paths fuel w s (v#vs)=ranked_forest.eval_path (lt_ancestor s) v#
    lt_scan_paths fuel w (scan_predecessor fuel w s v) vs"

fun lt_process_paths :: "nat\<Rightarrow>nat\<Rightarrow>lt_state\<Rightarrow>nat list\<Rightarrow>nat list list" where
  "lt_process_paths fuel p s []=[]"
| "lt_process_paths fuel p s (v#vs)=ranked_forest.eval_path (lt_ancestor s) v#
    lt_process_paths fuel p (process_bucket_vertex fuel p s v) vs"

lemma lt_scan_paths_correct:
  assumes dec: "decreasing_ancestors s" and safe: "set vs\<subseteq>{..<k}" and fuel: "k\<le>fuel"
  shows "lt_pc_sequence {..<k} (lt_pc_extend P (lt_ancestor s)) (lt_scan_paths fuel w s vs) \<and>
    foldl lt_pc_step (lt_pc_extend P (lt_ancestor s)) (lt_scan_paths fuel w s vs)=
      lt_pc_extend P (lt_ancestor (foldl (scan_predecessor fuel w) s vs)) \<and>
    lt_pc_total_cost (lt_pc_extend P (lt_ancestor s)) (lt_scan_paths fuel w s vs)=lt_scan_work fuel w s vs \<and>
    length (lt_scan_paths fuel w s vs)=length vs"
  using dec safe
proof (induction vs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  let ?s1="scan_predecessor fuel w s v"
  let ?ep="ranked_forest.eval_path (lt_ancestor s) v"
  have vb: "v<k" and tail: "set vs\<subseteq>{..<k}" using Cons.prems(2) by auto
  have vf: "v\<le>fuel" using vb fuel by arith
  have dec1: "decreasing_ancestors ?s1" by (rule lt_scan_decreasing[OF Cons.prems(1)])
  have path: "lt_pc_path (lt_pc_extend P (lt_ancestor s)) ?ep"
    by (rule lt_eval_pc_path[OF Cons.prems(1)])
  have nodes: "set ?ep\<subseteq>{..<k}" by (rule lt_eval_pc_nodes[OF Cons.prems(1) vb])
  have transition: "lt_pc_extend P (lt_ancestor ?s1)=lt_pc_step (lt_pc_extend P (lt_ancestor s)) ?ep"
    by (rule lt_scan_pc_step[OF Cons.prems(1) vf])
  have work: "lt_pc_cost (lt_pc_extend P (lt_ancestor s)) ?ep=lt_compress_work fuel v s"
    by (rule lt_eval_pc_work[OF Cons.prems(1) vf])
  show ?case using Cons.IH[OF dec1 tail] path nodes work
    by (simp add: transition)
qed

lemma lt_process_paths_correct:
  assumes dec: "decreasing_ancestors s" and safe: "set vs\<subseteq>{..<k}" and fuel: "k\<le>fuel"
  shows "lt_pc_sequence {..<k} (lt_pc_extend P (lt_ancestor s)) (lt_process_paths fuel p s vs) \<and>
    foldl lt_pc_step (lt_pc_extend P (lt_ancestor s)) (lt_process_paths fuel p s vs)=
      lt_pc_extend P (lt_ancestor (foldl (process_bucket_vertex fuel p) s vs)) \<and>
    lt_pc_total_cost (lt_pc_extend P (lt_ancestor s)) (lt_process_paths fuel p s vs)=lt_process_work fuel p s vs \<and>
    length (lt_process_paths fuel p s vs)=length vs"
  using dec safe
proof (induction vs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  let ?s1="process_bucket_vertex fuel p s v"
  let ?ep="ranked_forest.eval_path (lt_ancestor s) v"
  have vb: "v<k" and tail: "set vs\<subseteq>{..<k}" using Cons.prems(2) by auto
  have vf: "v\<le>fuel" using vb fuel by arith
  have dec1: "decreasing_ancestors ?s1" by (rule lt_process_decreasing[OF Cons.prems(1)])
  have path: "lt_pc_path (lt_pc_extend P (lt_ancestor s)) ?ep"
    by (rule lt_eval_pc_path[OF Cons.prems(1)])
  have nodes: "set ?ep\<subseteq>{..<k}" by (rule lt_eval_pc_nodes[OF Cons.prems(1) vb])
  have transition: "lt_pc_extend P (lt_ancestor ?s1)=lt_pc_step (lt_pc_extend P (lt_ancestor s)) ?ep"
    by (rule lt_process_pc_step[OF Cons.prems(1) vf])
  have work: "lt_pc_cost (lt_pc_extend P (lt_ancestor s)) ?ep=lt_compress_work fuel v s"
    by (rule lt_eval_pc_work[OF Cons.prems(1) vf])
  show ?case using Cons.IH[OF dec1 tail] path nodes work
    by (simp add: transition)
qed

definition lt_reverse_paths :: "nat\<Rightarrow>(nat\<Rightarrow>nat list)\<Rightarrow>(nat\<Rightarrow>nat)\<Rightarrow>lt_state\<Rightarrow>nat\<Rightarrow>nat list list" where
  "lt_reverse_paths fuel preds par s w =
    (let t=foldl (scan_predecessor fuel w) s (preds w);
         b=lt_semi t w;
         linked=lt_link (par w) w (t\<lparr>lt_bucket := (lt_bucket t)(b:=w#lt_bucket t b)\<rparr>)
     in lt_scan_paths fuel w s (preds w)@
       lt_process_paths fuel (par w) linked (lt_bucket linked (par w)))"

lemma lt_reverse_paths_correct:
  fixes preds :: "nat\<Rightarrow>nat list"
  assumes inv: "lt_inv k s"
    and wb: "w<k" and row: "set (preds w)\<subseteq>{..<k}"
    and parent: "par w<w" and root: "lt_ancestor s w=None"
    and ghost: "P w=Some (par w)" and fuel: "k\<le>fuel"
  shows "lt_pc_sequence {..<k} (lt_pc_extend P (lt_ancestor s)) (lt_reverse_paths fuel preds par s w) \<and>
    foldl lt_pc_step (lt_pc_extend P (lt_ancestor s)) (lt_reverse_paths fuel preds par s w)=
      lt_pc_extend P (lt_ancestor (lt_reverse_step fuel preds par s w)) \<and>
    lt_pc_total_cost (lt_pc_extend P (lt_ancestor s)) (lt_reverse_paths fuel preds par s w)=lt_reverse_work fuel preds par s w \<and>
    length (lt_reverse_paths fuel preds par s w)=lt_reverse_queries fuel preds par s w"
proof -
  let ?t="foldl (scan_predecessor fuel w) s (preds w)"
  let ?b="lt_semi ?t w"
  let ?u="?t\<lparr>lt_bucket := (lt_bucket ?t)(?b:=w#lt_bucket ?t ?b)\<rparr>"
  let ?linked="lt_link (par w) w ?u"
  have dec: "decreasing_ancestors s" using inv by (simp add: lt_inv_def)
  have pb: "par w<k" using parent wb by arith
  have "lt_inv k ?t" by (rule scan_fold_inv[OF inv wb row])
  then have bt: "lt_state_bounded k ?t" and dt: "decreasing_ancestors ?t"
    by (simp_all add: lt_inv_def)
  have kb: "?b<k" by (rule lt_state_boundedD(1)[OF bt wb])
  have entries: "set (w#lt_bucket ?t ?b)\<subseteq>{..<k}"
    using lt_state_boundedD(5)[OF bt kb] wb by auto
  have bu: "lt_state_bounded k ?u" by (rule lt_bounded_update_bucket[OF bt entries])
  have bl: "lt_state_bounded k ?linked"
    unfolding lt_link_def by (rule lt_bounded_update_ancestor[OF bu]) (use pb in simp)
  have ready: "set (lt_bucket ?linked (par w))\<subseteq>{..<k}"
    by (rule lt_state_boundedD(5)[OF bl pb])
  have rt: "lt_ancestor ?t w=None" using root lt_scan_fold_root_iff by blast
  have dl: "decreasing_ancestors ?linked"
    using dt parent by (auto simp: decreasing_ancestors_def lt_link_def)
  have link: "lt_pc_extend P (lt_ancestor ?linked)=lt_pc_extend P (lt_ancestor ?t)"
    using lt_pc_extend_link[where P=P and A="lt_ancestor ?t", OF rt ghost]
    by (simp add: lt_link_def)
  note scan=lt_scan_paths_correct[where P=P, OF dec row fuel]
  note process=lt_process_paths_correct[where P=P, OF dl ready fuel]
  show ?thesis using scan process[unfolded link]
    by (simp add: lt_reverse_paths_def lt_reverse_step_def lt_reverse_work_def
      lt_reverse_queries_def Let_def lt_pc_sequence_append lt_pc_total_cost_append foldl_append link)
qed

lemma lt_reverse_step_decreasing:
  fixes preds :: "nat\<Rightarrow>nat list"
  assumes "decreasing_ancestors s" "par w<w"
  shows "decreasing_ancestors (lt_reverse_step fuel preds par s w)"
proof -
  have d: "decreasing_ancestors (lt_link (par w) w
      ((foldl (scan_predecessor fuel w) s (preds w))\<lparr>lt_bucket := B\<rparr>))" for B
    using lt_scan_fold_decreasing[OF assms(1)] assms(2)
    by (auto simp: decreasing_ancestors_def lt_link_def)
  show ?thesis using lt_process_fold_decreasing[OF d]
    by (simp add: lt_reverse_step_def Let_def decreasing_ancestors_def)
qed

lemma lt_reverse_step_unprocessed:
  fixes preds :: "nat\<Rightarrow>nat list"
  assumes "lt_ancestor s x=None" "x\<noteq>w"
  shows "lt_ancestor (lt_reverse_step fuel preds par s w) x=None"
  using assms by (simp add: lt_reverse_step_def Let_def lt_process_fold_root_iff lt_link_def
    lt_scan_fold_root_iff)

fun lt_reverse_total_paths where
  "lt_reverse_total_paths 0 fuel preds par s=[]"
| "lt_reverse_total_paths (Suc w) fuel preds par s=
    lt_reverse_paths fuel preds par s (Suc w)@
      lt_reverse_total_paths w fuel preds par (lt_reverse_step fuel preds par s (Suc w))"

lemma lt_reverse_total_paths_correct:
  fixes preds :: "nat\<Rightarrow>nat list"
  assumes inv: "lt_inv k s"
    and roots: "\<And>v. v\<le>remaining\<Longrightarrow>lt_ancestor s v=None"
    and size: "Suc remaining\<le>k"
    and rows: "\<And>w. w<k\<Longrightarrow>set (preds w)\<subseteq>{..<k}"
    and parents: "\<And>w. 0<w\<Longrightarrow>w<k\<Longrightarrow>par w<w"
    and ghost: "\<And>w. 0<w\<Longrightarrow>w<k\<Longrightarrow>P w=Some (par w)"
    and fuel: "k\<le>fuel"
  shows "lt_pc_sequence {..<k} (lt_pc_extend P (lt_ancestor s)) (lt_reverse_total_paths remaining fuel preds par s) \<and>
    lt_pc_total_cost (lt_pc_extend P (lt_ancestor s)) (lt_reverse_total_paths remaining fuel preds par s)=
      lt_reverse_total_work remaining fuel preds par s \<and>
    length (lt_reverse_total_paths remaining fuel preds par s)=lt_reverse_total_queries remaining fuel preds par s"
  using inv roots size
proof (induction remaining arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc w)
  let ?next="lt_reverse_step fuel preds par s (Suc w)"
  have wb: "Suc w<k" using Suc.prems(3) by arith
  have pb: "par (Suc w)<Suc w" by (rule parents) (use wb in auto)
  have next_inv: "lt_inv k ?next"
    by (rule lt_reverse_step_inv[where par=par and preds=preds and w="Suc w",
          OF Suc.prems(1) wb rows[OF wb] pb])
  have next_roots: "lt_ancestor ?next v=None" if "v\<le>w" for v
    by (rule lt_reverse_step_unprocessed[OF Suc.prems(2)]) (use that in auto)
  have next_size: "Suc w\<le>k" using wb by arith
  note step=lt_reverse_paths_correct[where P=P and par=par and preds=preds and w="Suc w",
    OF Suc.prems(1) wb rows[OF wb] pb Suc.prems(2)[of "Suc w"] ghost[of "Suc w"] fuel]
  note tail=Suc.IH[OF next_inv next_roots next_size]
  show ?case using step[simplified wb] tail
    by (simp add: lt_pc_sequence_append lt_pc_total_cost_append)
qed

subsection \<open>The logarithmic bound for the reverse pass\<close>

lemma lt_reverse_total_work_logarithmic:
  fixes preds :: "nat\<Rightarrow>nat list"
  assumes positive: "0<k"
    and rows: "\<And>w. w<k\<Longrightarrow>set (preds w)\<subseteq>{..<k}"
    and parents: "\<And>w. 0<w\<Longrightarrow>w<k\<Longrightarrow>par w<w"
  shows "lt_reverse_total_work (k-1) k preds par lt_initial\<le>
    ceillog2 k*(k+lt_reverse_total_queries (k-1) k preds par lt_initial)"
proof -
  let ?P="processed_parent par [1..<k]"
  let ?paths="lt_reverse_total_paths (k-1) k preds par lt_initial"
  have ranked: "ranked_forest ?P"
    by (rule processed_parent_ranked) (auto intro: parents)
  interpret p: ranked_forest ?P by (rule ranked)
  have closed: "lt_pc_closed {..<k} ?P"
    using p.parent_decreases by (auto simp: lt_pc_closed_def intro: less_trans)
  have counter: "Suc (k-1)\<le>k" using positive by arith
  have ghost: "?P w=Some (par w)" if "0<w" "w<k" for w
    using that by (simp add: processed_parent_def)
  have roots: "lt_ancestor lt_initial v=None" for v by (simp add: lt_initial_def)
  note trace=lt_reverse_total_paths_correct[where P="?P" and fuel=k and remaining="k-1" and preds=preds and par=par and k=k and s=lt_initial,
    OF lt_initial_inv roots counter rows parents ghost order_refl]
  have initial: "lt_pc_extend ?P (lt_ancestor lt_initial)=?P"
    by (simp add: lt_pc_extend_def lt_initial_def fun_eq_iff)
  have tr: "lt_pc_sequence {..<k} ?P ?paths \<and>
      lt_pc_total_cost ?P ?paths=lt_reverse_total_work (k-1) k preds par lt_initial \<and>
      length ?paths=lt_reverse_total_queries (k-1) k preds par lt_initial"
    using trace by (simp only: initial)
  have bound: "lt_pc_total_cost ?P ?paths\<le>ceillog2 k*(k+lt_pc_total_weight ?P ?paths)"
    by (rule lt_pc_sequence_logarithmic_bound[OF ranked closed]) (use tr in auto)
  have "ceillog2 k*(k+lt_pc_total_weight ?P ?paths)\<le>ceillog2 k*(k+length ?paths)"
    by (rule mult_left_mono) (use lt_pc_total_weight_length[of "?P" "?paths"] in auto)
  then have total: "lt_pc_total_cost ?P ?paths\<le>ceillog2 k*(k+length ?paths)"
    by (rule order_trans[OF bound])
  from tr have work_eq: "lt_pc_total_cost ?P ?paths=lt_reverse_total_work (k-1) k preds par lt_initial"
    and length_eq: "length ?paths=lt_reverse_total_queries (k-1) k preds par lt_initial"
      by auto
  show ?thesis using total by (simp only: work_eq length_eq)
qed

subsection \<open>The numeric phase\<close>

text \<open>For @{term k} numbered vertices and predecessor lists of total
  length @{term m}, the numeric phase issues at most @{term "m + (k - 1)"}
  eval queries, and its path compressions rewrite at most
  @{term "ceillog2 k * (m + 2 * k)"} ancestor links. Both numbers are
  values of the counters of the functional algorithm. The assumptions are
  those of the refinement theorem @{thm [source] lt_numbered_impl_refine}
  of the list-level program.\<close>

theorem lt_numbered_operation_counts:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes positive: "0 < k"
    and rows: "\<And>w. w < k \<Longrightarrow> set (preds w) \<subseteq> {..<k}"
    and parents: "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w < w"
  defines "m \<equiv> sum_list (map (\<lambda>w. length (preds w)) [0..<k])"
  shows "lt_reverse_total_queries (k - 1) k preds par lt_initial \<le> m + (k - 1)"
    and "lt_reverse_total_work (k - 1) k preds par lt_initial \<le> ceillog2 k * (m + 2 * k)"
proof -
  let ?q = "lt_reverse_total_queries (k - 1) k preds par lt_initial"
  have counter: "Suc (k - 1) \<le> k" using positive by simp
  show queries: "?q \<le> m + (k - 1)"
    unfolding m_def by (rule lt_reverse_total_queries_bound[OF counter rows parents])
  have "lt_reverse_total_work (k - 1) k preds par lt_initial \<le> ceillog2 k * (k + ?q)"
    by (rule lt_reverse_total_work_logarithmic[OF positive rows parents])
  also have "\<dots> \<le> ceillog2 k * (m + 2 * k)"
    by (rule mult_left_mono) (use queries in simp_all)
  finally show "lt_reverse_total_work (k - 1) k preds par lt_initial \<le>
    ceillog2 k * (m + 2 * k)" .
qed

subsection \<open>The complete program\<close>

text \<open>The counters are now instantiated with the data that the complete
  program passes to its numeric phase: the number of numbered vertices is
  the number of reachable vertices, and the predecessor lists store at
  most one entry per edge of the input graph. The depth-first search, the
  construction of the predecessor lists and the correction pass are not
  counted.\<close>

lemma sum_list_nth_upt: "(\<Sum>i\<leftarrow>[0..<length xs]. f (xs ! i)) = sum_list (map f xs)"
proof -
  have "map (\<lambda>i. f (xs ! i)) [0..<length xs] = map f (map ((!) xs) [0..<length xs])"
    by simp
  then show ?thesis by (simp only: map_nth)
qed

context lt_input
begin

lemma card_edges: "card E = (\<Sum>u<n. length (succs ! u))"
proof -
  have "E = (SIGMA u:{..<n}. set (succs ! u))" by auto
  then have "card E = (\<Sum>u<n. card (set (succs ! u)))" by simp
  also have "\<dots> = (\<Sum>u<n. length (succs ! u))"
    by (rule sum.cong) (simp_all add: distinct_card succs_distinct)
  finally show ?thesis .
qed

theorem lt_operation_counts:
  assumes run: "lt_run G r s" and arrays: "dfs_arrays n num vertex par k (state.more s)"
  defines "preds \<equiv> (!) (preds_of succs num vertex k)"
  shows "k = card reachable"
    and "lt_reverse_total_queries (k - 1) k preds ((!) par) lt_initial \<le> card E + (k - 1)"
    and "lt_reverse_total_work (k - 1) k preds ((!) par) lt_initial \<le>
      ceillog2 k * (card E + 2 * k)"
proof -
  interpret run: lt_run G r s by (rule run)
  note f = dfs_arrays_run[OF run arrays]
  have num_bound: "\<forall>i<k. \<forall>v \<in> set (succs ! (vertex ! i)). num ! v < k"
    using f(6)[OF f(8)] f(8) by (simp add: f(1))
  note pr = preds_of_correct[OF num_bound]
  show k: "k = card reachable"
    using distinct_card[OF run.order_distinct] by (simp add: f(1))
  let ?m = "sum_list (map (\<lambda>w. length (preds w)) [0..<k])"
  have "?m = sum_list (map length (preds_of succs num vertex k))"
    unfolding preds_def using sum_list_nth_upt[of length "preds_of succs num vertex k"]
    by (simp add: pr(1))
  also have "\<dots> = (\<Sum>i\<leftarrow>[0..<k]. length (succs ! (vertex ! i)))"
    by (rule preds_of_total[OF num_bound])
  also have "\<dots> = (\<Sum>i\<leftarrow>[0..<k]. length (succs ! (run.order ! i)))"
    by (rule arg_cong[where f = sum_list]) (simp add: f(4))
  also have "\<dots> = sum_list (map (\<lambda>u. length (succs ! u)) run.order)"
    using sum_list_nth_upt[of "\<lambda>u. length (succs ! u)" run.order] by (simp add: f(1))
  also have "\<dots> = (\<Sum>u\<in>reachable. length (succs ! u))"
    by (simp add: sum_list_distinct_conv_sum_set)
  also have "\<dots> \<le> (\<Sum>u<n. length (succs ! u))"
    by (rule sum_mono2) (use reachable_V in auto)
  finally have m: "?m \<le> card E" by (simp only: card_edges)
  have rows: "set (preds w) \<subseteq> {..<k}" if "w < k" for w
    unfolding preds_def using pr(2)[OF that] by auto
  have parents: "par ! w < w" if "0 < w" "w < k" for w using f(7)[OF that] by simp
  note counts = lt_numbered_operation_counts[of k preds "(!) par", OF f(2) rows parents]
  show "lt_reverse_total_queries (k - 1) k preds ((!) par) lt_initial \<le> card E + (k - 1)"
    using counts(1) m by simp
  have "lt_reverse_total_work (k - 1) k preds ((!) par) lt_initial \<le>
      ceillog2 k * (?m + 2 * k)" by (rule counts(2))
  also have "\<dots> \<le> ceillog2 k * (card E + 2 * k)"
    by (rule mult_left_mono) (use m in simp_all)
  finally show "lt_reverse_total_work (k - 1) k preds ((!) par) lt_initial \<le>
      ceillog2 k * (card E + 2 * k)" .
qed

end

end
