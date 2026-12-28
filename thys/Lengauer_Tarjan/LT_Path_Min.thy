theory LT_Path_Min
  imports Main
begin

section \<open>Reference path minima for link/eval\<close>

abbreviation choose_min :: "('a \<Rightarrow> nat) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "choose_min key u v \<equiv> arg_min_list key [u,v]"

text \<open>A reference parent forest decreases in vertex number. The path
  exposed to eval excludes its forest root, except for a singleton query.
  This is a reference specification; it does not assert correctness of a
  mutable path-compression implementation.\<close>

locale ranked_forest =
  fixes parent :: "nat \<Rightarrow> nat option"
  assumes parent_decreases: "parent v = Some p \<Longrightarrow> p < v"
begin

function forest_path :: "nat \<Rightarrow> nat list" where
  "forest_path v = (case parent v of None \<Rightarrow> [v] | Some p \<Rightarrow> v # forest_path p)"
  by pat_completeness auto
termination
  by (relation "measure id") (auto dest: parent_decreases)

declare forest_path.simps [simp del]

lemma forest_path_nonempty [simp]: "forest_path v \<noteq> []"
  by (subst forest_path.simps) (auto split: option.splits)

lemma forest_path_head [simp]: "hd (forest_path v) = v"
  by (subst forest_path.simps) (auto split: option.splits)

lemma forest_path_bound:
  "x \<in> set (forest_path v) \<Longrightarrow> x \<le> v"
proof (induction v arbitrary: x rule: less_induct)
  case (less v)
  show ?case
  proof (cases "parent v")
    case None
    with less.prems show ?thesis by (subst (asm) forest_path.simps) simp
  next
    case (Some p)
    then have pv: "p < v" by (rule parent_decreases)
    from less.prems Some have "x = v \<or> x \<in> set (forest_path p)"
      by (subst (asm) forest_path.simps) simp
    with less.IH[OF pv] pv show ?thesis by (meson order_refl le_less_trans less_imp_le)
  qed
qed

lemma forest_path_distinct: "distinct (forest_path v)"
proof (induction v rule: less_induct)
  case (less v)
  show ?case
  proof (cases "parent v")
    case None
    then show ?thesis by (subst forest_path.simps) simp
  next
    case (Some p)
    then have pv: "p < v" by (rule parent_decreases)
    have "v \<notin> set (forest_path p)" using forest_path_bound[of v p] pv by auto
    with Some less.IH[OF pv] show ?thesis by (subst forest_path.simps) simp
  qed
qed

definition eval_path where
  "eval_path v = (if parent v = None then [v] else butlast (forest_path v))"

definition reference_eval where
  "reference_eval key v = arg_min_list key (eval_path v)"

lemma eval_path_nonempty: "eval_path v \<noteq> []"
proof (cases "parent v")
  case None
  then show ?thesis by (simp add: eval_path_def)
next
  case (Some p)
  have path: "forest_path v = v # forest_path p"
    using Some by (subst forest_path.simps) simp
  show ?thesis using Some forest_path_nonempty[of p]
    by (simp only: eval_path_def path option.distinct if_False butlast.simps list.distinct; simp)
qed

lemma eval_path_singleton: "parent v = None \<Longrightarrow> eval_path v = [v]"
  by (simp add: eval_path_def)

lemma eval_path_linked:
  "parent v = Some p \<Longrightarrow> eval_path v = v # butlast (forest_path p)"
  unfolding eval_path_def
  by (subst forest_path.simps) (auto simp del: forest_path.simps)

lemma forest_path_root:
  "parent (last (forest_path v)) = None"
proof (induction v rule: less_induct)
  case (less v)
  show ?case
  proof (cases "parent v")
    case None
    then show ?thesis by (subst forest_path.simps) simp
  next
    case (Some p)
    then have "p < v" by (rule parent_decreases)
    from less.IH[OF this] Some forest_path_nonempty[of p] show ?thesis
      by (subst forest_path.simps) (simp del: forest_path.simps)
  qed
qed

lemma eval_path_excludes_root:
  assumes "parent v \<noteq> None"
  shows "last (forest_path v) \<notin> set (eval_path v)"
proof -
  have "distinct (butlast (forest_path v) @ [last (forest_path v)])"
    using forest_path_distinct[of v] by (simp del: forest_path.simps)
  then have "set (butlast (forest_path v)) \<inter> set [last (forest_path v)] = {}"
    by (meson distinct_append)
  then have "last (forest_path v) \<notin> set (butlast (forest_path v))" by auto
  then show ?thesis by (simp only: eval_path_def if_not_P[OF assms]; simp)
qed

lemma reference_eval_spec:
  "reference_eval key v \<in> set (eval_path v) \<and>
   (\<forall>u \<in> set (eval_path v). key (reference_eval key v) \<le> key u)"
proof (intro conjI ballI)
  show "reference_eval key v \<in> set (eval_path v)"
    unfolding reference_eval_def by (rule arg_min_list_in[OF eval_path_nonempty])
next
  fix u assume "u \<in> set (eval_path v)"
  then have "Min (key ` set (eval_path v)) \<le> key u" by (intro Min_le) auto
  then show "key (reference_eval key v) \<le> key u"
    by (simp only: reference_eval_def f_arg_min_list_f[OF eval_path_nonempty])
qed

lemma forest_path_root_unique:
  assumes "x \<in> set (forest_path v)" "parent x = None"
  shows "x = last (forest_path v)"
  using assms
proof (induction v arbitrary: x rule: less_induct)
  case (less v)
  show ?case
  proof (cases "parent v")
    case None
    have path: "forest_path v = [v]" using None by (subst forest_path.simps) simp
    show ?thesis using less.prems(1) by (simp add: path)
  next
    case (Some a)
    have av: "a < v" by (rule parent_decreases[OF Some])
    have xv: "x \<noteq> v" using less.prems(2) Some by auto
    have mem: "x \<in> set (forest_path a)"
      using less.prems(1) Some xv by (subst (asm) forest_path.simps) simp
    have "x = last (forest_path a)" by (rule less.IH[OF av mem less.prems(2)])
    with Some show ?thesis by (subst forest_path.simps) simp
  qed
qed

lemma forest_path_prefix_no_root:
  assumes path: "forest_path v = xs @ forest_path a"
  shows "\<forall>x \<in> set xs. parent x \<noteq> None"
proof (intro ballI notI)
  fix x assume mem: "x \<in> set xs" and root: "parent x = None"
  have xv: "x \<in> set (forest_path v)" using mem path by simp
  have last: "x = last (forest_path v)" by (rule forest_path_root_unique[OF xv root])
  have "x = last (forest_path a)" using last path by simp
  then have xa: "x \<in> set (forest_path a)"
    using last_in_set[OF forest_path_nonempty, of a] by simp
  have disjoint: "set xs \<inter> set (forest_path a) = {}"
    using forest_path_distinct[of v] path by (auto simp: distinct_append)
  show False using mem xa disjoint by auto
qed

lemma forest_path_link_root:
  assumes root: "parent w = None" and pw: "p < w"
  shows "ranked_forest.forest_path (parent(w := Some p)) v =
    (if last (forest_path v) = w then forest_path v @ forest_path p else forest_path v)"
proof -
  interpret linked: ranked_forest "parent(w := Some p)"
    by unfold_locales (use pw parent_decreases in \<open>auto split: if_splits\<close>)
  have pbound: "last (forest_path p) \<le> p"
    by (rule forest_path_bound) (rule last_in_set[OF forest_path_nonempty])
  have not_w: "last (forest_path p) \<noteq> w" using pbound pw by arith
  show ?thesis
  proof (induction v rule: less_induct)
    case (less v)
    show ?case
    proof (cases "v = w")
      case True
      have pv: "p < v" using pw True by simp
      have ih: "linked.forest_path p = (if last (forest_path p) = w
          then forest_path p @ forest_path p else forest_path p)"
        by (rule less.IH[OF pv])
      have newp: "linked.forest_path p = forest_path p"
        using ih by (simp only: if_not_P[OF not_w])
      have oldw: "forest_path w = [w]" using root by (subst forest_path.simps) simp
      have neww: "linked.forest_path w = w # linked.forest_path p"
        by (subst linked.forest_path.simps) simp
      show ?thesis using True oldw neww newp by (simp add: fun_upd_def)
    next
      case False
      show ?thesis
      proof (cases "parent v")
        case None
        have old: "forest_path v = [v]" using None by (subst forest_path.simps) simp
        have new: "linked.forest_path v = [v]"
          using None False by (subst linked.forest_path.simps) simp
        show ?thesis using old new False by (simp add: fun_upd_def)
      next
        case (Some a)
        have av: "a < v" by (rule parent_decreases[OF Some])
        have old: "forest_path v = v # forest_path a"
          using Some by (subst forest_path.simps) simp
        have new: "linked.forest_path v = v # linked.forest_path a"
          using Some False by (subst linked.forest_path.simps) simp
        show ?thesis
          using old new less.IH[OF av] forest_path_nonempty[of a] by (simp add: fun_upd_def)
      qed
    qed
  qed
qed

lemma forest_path_link_prefix:
  assumes root: "parent w = None" and pw: "p < w"
    and path: "forest_path v = xs @ forest_path a"
  shows "ranked_forest.forest_path (parent(w := Some p)) v =
    xs @ ranked_forest.forest_path (parent(w := Some p)) a"
proof -
  have last: "last (forest_path v) = last (forest_path a)" using path by simp
  show ?thesis
    using forest_path_link_root[OF root pw, of v]
      forest_path_link_root[OF root pw, of a] last path by (simp add: append_assoc)
qed


lemma forest_path_ancestors:
  "x \<in> set (forest_path v) \<longleftrightarrow> (x,v) \<in> {(p,u). parent u = Some p}\<^sup>*"
proof (induction v arbitrary: x rule: less_induct)
  case (less v)
  let ?T = "{(p,u). parent u = Some p}"
  show ?case
  proof (cases "parent v")
    case None
    have closure: "(x,v) \<in> ?T\<^sup>* \<longleftrightarrow> x = v"
      using None by (auto elim: rtranclE)
    show ?thesis using None closure by (subst forest_path.simps) simp
  next
    case (Some p)
    have pv: "p < v" by (rule parent_decreases[OF Some])
    have closure: "(x,v) \<in> ?T\<^sup>* \<longleftrightarrow> x = v \<or> (x,p) \<in> ?T\<^sup>*"
      using Some by (auto elim: rtranclE intro: rtrancl_into_rtrancl)
    show ?thesis using Some closure less.IH[OF pv, of x]
      by (subst forest_path.simps) auto
  qed
qed

end

end
