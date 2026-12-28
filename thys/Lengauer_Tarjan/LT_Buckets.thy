theory LT_Buckets
  imports LT_Provisional_Idom
begin

section \<open>Reverse-pass bucket coverage\<close>

lemma scan_predecessor_preserves_bucket [simp]:
  "lt_bucket (scan_predecessor fuel w t v) = lt_bucket t"
  by (simp add: scan_predecessor_def lt_eval_def Let_def)

lemma scan_predecessor_preserves_idom [simp]:
  "lt_idom (scan_predecessor fuel w t v) = lt_idom t"
  by (simp add: scan_predecessor_def lt_eval_def Let_def)

lemma scan_predecessors_preserve_bucket [simp]:
  "lt_bucket (foldl (scan_predecessor fuel w) t vs) = lt_bucket t"
  by (induction vs arbitrary: t) simp_all

lemma scan_predecessors_preserve_idom [simp]:
  "lt_idom (foldl (scan_predecessor fuel w) t vs) = lt_idom t"
  by (induction vs arbitrary: t) simp_all

lemma process_bucket_preserves_bucket [simp]:
  "lt_bucket (process_bucket_vertex fuel p t v) = lt_bucket t"
  by (simp add: process_bucket_vertex_def lt_eval_def Let_def)

lemma process_bucket_fold_preserves_bucket [simp]:
  "lt_bucket (foldl (process_bucket_vertex fuel p) t vs) = lt_bucket t"
  by (induction vs arbitrary: t) simp_all

context numbered_LT_DFS
begin

lemma reference_tree_edges:
  "{(p,x). processed_parent par [1..<n] x = Some p} = tree_edges s"
  by (simp only: processed_parent_nonroot_graph parent_tree)

lemma reachable_time_order:
  assumes "x \<in> reachable" "y \<in> reachable"
  shows "x < y \<longleftrightarrow> the (discovered s x) < the (discovered s y)"
  using assms time_order by (auto simp only: numbers lessThan_iff)

lemma lt_recurrence:
  assumes positive: "0 < w" and bound: "w < n"
  shows "semi w = Min (semi_scan_candidates E
    {(p,x). processed_parent par [1..<n] x = Some p} n w)"
  unfolding reference_tree_edges
  by (rule semidominator_recurrence[OF final_run final_complete reachable_time_order numbers
        semi_nonempty positive bound parent_graph.semidominator_less[OF positive bound]])

lemma semantic_semi_ancestor:
  assumes positive: "0 < v" and bound: "v < n"
  shows "(semi v,v) \<in> ancestor"
proof -
  have order: "the (discovered s x) < the (discovered s y)"
    if "x \<in> reachable" "y \<in> reachable" "x < y" for x y
    using reachable_time_order[OF that(1,2)] that(3) by simp
  have reach: "{..<n} \<subseteq> reachable" by (simp only: numbers)
  show ?thesis by (rule semidominator_ancestor[OF final_run final_complete order reach bound
      semi_nonempty[OF positive bound] parent_graph.semidominator_less[OF positive bound]])
qed

lemma semidominator_child:
  assumes positive: "0 < v" and bound: "v < n"
  obtains c where "0 < c" "c \<le> v" "par c = semi v"
proof -
  have tree: "(semi v,v) \<in> ancestor" by (rule semantic_semi_ancestor[OF positive bound])
  have small: "semi v < v" by (rule parent_graph.semidominator_less[OF positive bound])
  have strict: "(semi v,v) \<in> (tree_edges s)\<^sup>+" using tree small by (auto dest: rtranclD)
  from tranclD[OF strict] obtain c where edge: "(semi v,c) \<in> tree_edges s"
    and tail: "(c,v) \<in> ancestor" by blast
  have cp: "0 < c" and cb: "c < n" and par: "par c = semi v"
    using edge by (auto simp: parent_tree)
  have cv: "c \<le> v" by (rule ancestor_order[OF tail cb bound])
  show thesis by (rule that[OF cp cv par])
qed

text \<open>A member inserted at v survives only if no later processed step x
  at or below v has cleared its bucket. This uses the original bucket
  operations and does not require a second forest-root invariant.\<close>

definition bucket_invariant where
  "bucket_invariant lo t \<longleftrightarrow>
    (\<forall>a v. v \<in> set (lt_bucket t a) \<longrightarrow> lo \<le> v \<and> v < n \<and> semi v = a \<and>
       (\<forall>x. lo \<le> x \<and> x \<le> v \<longrightarrow> par x \<noteq> a)) \<and>
    (\<forall>v. lo \<le> v \<and> v < n \<longrightarrow> lt_provisional_idom is_idom t v \<or>
       v \<in> set (lt_bucket t (semi v)))"

lemma initial_bucket_invariant:
  assumes "n \<le> lo"
  shows "bucket_invariant lo lt_initial"
  using assms by (auto simp: bucket_invariant_def lt_initial_def; arith)

lemma reverse_step_bucket_invariant:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes positive: "0 < w" and wb: "w < n"
    and old: "bucket_invariant (Suc w) t"
    and segments: "ranked_forest.lt_segments (processed_parent par [Suc w..<n]) t"
    and keys: "\<And>x. x < n \<Longrightarrow> lt_semi t x = (if w < x then semi x else x)"
    and predecessors: "set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
  shows "bucket_invariant w (lt_reverse_step n preds par t w)"
proof -
  let ?P = "processed_parent par [Suc w..<n]"
  let ?scan = "foldl (scan_predecessor n w) t (preds w)"
  let ?insert = "?scan\<lparr>lt_bucket := (lt_bucket ?scan)(semi w := w # lt_bucket ?scan (semi w))\<rparr>"
  let ?linked = "lt_link (par w) w ?insert"
  let ?vs = "lt_bucket ?linked (par w)"
  let ?done = "foldl (process_bucket_vertex n (par w)) ?linked ?vs"
  let ?final = "?done\<lparr>lt_bucket := (lt_bucket ?done)(par w := [])\<rparr>"
  interpret before: ranked_forest ?P
    by (rule processed_parent_ranked) (use parent_rank_less in auto)
  have root: "?P w = None" by (simp add: processed_parent_def)
  have bounds: "v \<le> n" if "v \<in> set (preds w)" for v
    using predecessors that by auto
  have scan: "lt_semi ?scan w = semi w"
    by (rule parent_graph.scan_predecessors_semidominator[OF positive wb predecessors
          segments keys lt_recurrence[OF positive wb]])
  have scan_map: "lt_semi ?scan = (lt_semi t)(w := semi w)"
  proof -
    note equation = before.scan_predecessors_key[OF segments root bounds]
    have "foldl min (lt_semi t w)
        (map (\<lambda>v. lt_semi t (before.reference_eval (lt_semi t) v)) (preds w)) = semi w"
      using equation scan by simp
    with equation show ?thesis by simp
  qed
  have result: "lt_reverse_step n preds par t w = ?final"
    by (simp only: lt_reverse_step_def Let_def scan)
  have linked_bucket: "lt_bucket ?linked = (lt_bucket t)(semi w := w # lt_bucket t (semi w))"
    by (simp add: lt_link_def)
  have linked_idom: "lt_idom ?linked = lt_idom t" by (simp add: lt_link_def)
  have linked_semi: "lt_semi ?linked = (lt_semi t)(w := semi w)"
    by (simp add: lt_link_def scan_map)
  have scan_segments: "before.lt_segments ?scan"
    by (rule before.scan_predecessors_preserve_segments[OF segments root])
  have insert_segments: "before.lt_segments ?insert"
    using before.lt_segments_cong[of ?insert ?scan] scan_segments by simp
  have insert_root: "lt_ancestor ?insert w = None"
    using before.lt_segments_root_iff[OF insert_segments] root by simp
  have update: "?P(w := Some (par w)) = processed_parent par [w..<n]"
    using wb by (auto simp: processed_parent_def fun_eq_iff)
  have linked_segments: "ranked_forest.lt_segments (processed_parent par [w..<n]) ?linked"
    using before.lt_segments_link_root[OF insert_segments insert_root parent_rank_less[OF positive wb]]
    by (simp only: update)
  have linked_keys: "lt_semi ?linked x = semi x" if "w \<le> x" "x < n" for x
    using keys[OF that(2)] that(1)
    by (auto simp only: linked_semi fun_upd_apply split: if_splits)
  have old_member: "Suc w \<le> v \<and> v < n \<and> semi v = a \<and>
      (\<forall>x. Suc w \<le> x \<and> x \<le> v \<longrightarrow> par x \<noteq> a)"
    if "v \<in> set (lt_bucket t a)" for a v
    using old that unfolding bucket_invariant_def by blast
  have linked_member: "w \<le> v \<and> v < n \<and> semi v = a"
    if "v \<in> set (lt_bucket ?linked a)" for a v
    using that wb
    by (auto simp only: linked_bucket fun_upd_apply list.set set_append mem_Collect_eq insert_iff dest: old_member split: if_splits)
  have members: "w \<le> v \<and> v < n \<and> semi v = par w" if "v \<in> set ?vs" for v
    by (rule linked_member[OF that])
  have flushed: "lt_provisional_idom is_idom ?done v" if "v \<in> set ?vs" for v
    using process_bucket_fold_provisional[OF positive wb members linked_segments linked_keys] that
    by blast
  have final_bucket: "lt_bucket ?final = (lt_bucket ?linked)(par w := [])" by simp
  have flushed_final: "lt_provisional_idom is_idom ?final v" if "v \<in> set ?vs" for v
    using flushed[OF that] by (simp add: lt_provisional_idom_def)
  have covered: "lt_provisional_idom is_idom ?final v \<or>
      v \<in> set (lt_bucket ?final (semi v))"
    if "v \<in> set (lt_bucket ?linked (semi v))" for v
  proof (cases "semi v = par w")
    case True
    have "v \<in> set ?vs" using that True by simp
    from flushed_final[OF this] show ?thesis by blast
  next
    case False with that show ?thesis
      by (simp only: final_bucket fun_upd_apply if_False; blast)
  qed
  have old_correct: "lt_provisional_idom is_idom ?final v"
    if vw: "w < v" and correct: "lt_provisional_idom is_idom t v" for v
  proof (cases "v \<in> set ?vs")
    case True then show ?thesis by (rule flushed_final)
  next
    case False
    have initial: "lt_provisional_idom is_idom ?linked v"
      using correct vw
      by (simp only: lt_provisional_idom_def linked_idom linked_semi fun_upd_apply; simp)
    have "lt_provisional_idom is_idom ?done v"
      by (rule process_bucket_fold_provisional_frame[OF False initial])
    then show ?thesis by (simp add: lt_provisional_idom_def)
  qed
  have coverage: "lt_provisional_idom is_idom ?final v \<or>
      v \<in> set (lt_bucket ?final (semi v))" if lower: "w \<le> v" and vb: "v < n" for v
  proof (cases "v = w")
    case True
    have "v \<in> set (lt_bucket ?linked (semi v))"
      using True by (simp only: linked_bucket fun_upd_apply list.set insert_iff; auto)
    then show ?thesis by (rule covered)
  next
    case False
    have vw: "w < v" using lower False by arith
    have previous: "lt_provisional_idom is_idom t v \<or> v \<in> set (lt_bucket t (semi v))"
      using old vw vb unfolding bucket_invariant_def by auto
    show ?thesis
    proof (cases "lt_provisional_idom is_idom t v")
      case True from old_correct[OF vw this] show ?thesis by blast
    next
      case False
      have pending: "v \<in> set (lt_bucket t (semi v))" using previous False by blast
      have "v \<in> set (lt_bucket ?linked (semi v))"
        using pending by (simp only: linked_bucket fun_upd_apply list.set insert_iff; auto)
      then show ?thesis by (rule covered)
    qed
  qed
  have pending: "w \<le> v \<and> v < n \<and> semi v = a \<and>
      (\<forall>x. w \<le> x \<and> x \<le> v \<longrightarrow> par x \<noteq> a)"
    if member: "v \<in> set (lt_bucket ?final a)" for a v
  proof -
    have uncleared: "a \<noteq> par w" and linked: "v \<in> set (lt_bucket ?linked a)"
      using member by (auto simp only: final_bucket fun_upd_apply list.set split: if_splits)
    have info: "w \<le> v \<and> v < n \<and> semi v = a" by (rule linked_member[OF linked])
    have no_reset: "par x \<noteq> a" if wx: "w \<le> x" and xv: "x \<le> v" for x
    proof (cases "x = w")
      case True with uncleared show ?thesis by auto
    next
      case False
      have above: "Suc w \<le> x" using wx False by arith
      have previous: "v \<in> set (lt_bucket t a)"
        using linked above xv
        by (auto simp only: linked_bucket fun_upd_apply list.set set_append mem_Collect_eq insert_iff split: if_splits)
      show ?thesis using old_member[OF previous] above xv by blast
    qed
    show ?thesis using info no_reset by blast
  qed
  show ?thesis unfolding result bucket_invariant_def using pending coverage by blast
qed

lemma completed_buckets_empty:
  assumes inv: "bucket_invariant 1 t"
  shows "lt_bucket t a = []"
proof -
  have "set (lt_bucket t a) = {}"
  proof (rule equals0I)
    fix v assume member: "v \<in> set (lt_bucket t a)"
    have lower: "1 \<le> v" and bound: "v < n" and bucket: "semi v = a"
      and no_reset: "\<forall>x. 1 \<le> x \<and> x \<le> v \<longrightarrow> par x \<noteq> a"
      using inv member unfolding bucket_invariant_def by auto
    have positive: "0 < v" using lower by arith
    from semidominator_child[OF positive bound] obtain c where cp: "0 < c"
      and cv: "c \<le> v" and par: "par c = semi v" by blast
    show False using no_reset cp cv par bucket by auto
  qed
  then show ?thesis by simp
qed

lemma completed_buckets_provisional:
  assumes inv: "bucket_invariant 1 t" and positive: "0 < v" and bound: "v < n"
  shows "lt_provisional_idom is_idom t v"
proof -
  have lower: "1 \<le> v" using positive by arith
  have covered: "lt_provisional_idom is_idom t v \<or> v \<in> set (lt_bucket t (semi v))"
    using inv lower bound unfolding bucket_invariant_def by blast
  show ?thesis using covered completed_buckets_empty[OF inv, of "semi v"] by simp
qed

lemma reverse_buckets:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes predecessors: "\<And>w. w < n \<Longrightarrow> set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
    and lower: "0 < lo"
  shows "bucket_invariant lo (foldl (lt_reverse_step n preds par) lt_initial (rev [lo..<n]))"
  using lower
proof (induction lo rule: measure_induct_rule[where f="\<lambda>lo. n - lo"])
  case (less lo)
  show ?case
  proof (cases "lo < n")
    case False
    then show ?thesis by (simp add: initial_bucket_invariant)
  next
    case True
    let ?ws = "rev [Suc lo..<n]"
    let ?t = "foldl (lt_reverse_step n preds par) lt_initial ?ws"
    let ?P = "processed_parent par [Suc lo..<n]"
    have progress: "n - Suc lo < n - lo" using True by arith
    have old: "bucket_invariant (Suc lo) ?t" by (rule less.IH[OF progress]) simp
    have dec: "par v < v" if "v \<in> set ?ws" for v
      using parent_rank_less that by auto
    have same: "processed_parent par ?ws = ?P"
      by (simp add: processed_parent_def fun_eq_iff)
    have segments: "ranked_forest.lt_segments ?P ?t"
      using reverse_steps_preserve_segments[where ws="?ws" and par=par and fuel=n and preds=preds,
        OF distinct_rev[THEN iffD2, OF distinct_upt] dec] by (simp only: same)
    have keys: "lt_semi ?t x = (if lo < x then semi x else x)" if "x < n" for x
      using parent_graph.reverse_steps_semidominators[where preds=preds and lo="Suc lo" and u=x,
        OF predecessors lt_recurrence _ that] by simp
    have step: "bucket_invariant lo (lt_reverse_step n preds par ?t lo)"
      by (rule reverse_step_bucket_invariant[where preds=preds, OF less.prems True old segments keys predecessors[OF True]])
    have order: "rev [lo..<n] = ?ws @ [lo]" using upt_conv_Cons[OF True] by simp
    show ?thesis using step by (simp only: order foldl_append foldl_Cons foldl_Nil)
  qed
qed

theorem lt_numbered_semidominators:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes predecessors: "\<And>w. w < n \<Longrightarrow> set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
    and positive: "0 < w" and bound: "w < n"
  shows "lt_semi (lt_numbered n preds par) w = semi w"
  by (rule lt_semidominators_for_DFS[OF final_run final_complete reachable_time_order
        numbers vertices_nonempty parent_graph.parent_less parent_graph.parent_edge
        reference_tree_edges[symmetric] predecessors positive bound])

theorem lt_numbered_idoms:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes predecessors: "\<And>w. w < n \<Longrightarrow> set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
    and positive: "0 < v" and bound: "v < n"
  shows "\<exists>d. lt_idom (lt_numbered n preds par) v = Some d \<and> is_idom d v"
proof -
  let ?t = "foldl (lt_reverse_step n preds par) lt_initial (rev [1..<n])"
  have buckets: "bucket_invariant 1 ?t"
    by (rule reverse_buckets[where preds=preds and lo=1, OF predecessors zero_less_one])
  have contracts: "lt_provisional_idom is_idom ?t x" if "0 < x" "x < n" for x
    by (rule completed_buckets_provisional[OF buckets that])
  show ?thesis
    unfolding lt_numbered_def by (rule lt_correct_provisional[OF contracts positive bound])
qed

corollary lt_numbered_dominance:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes predecessors: "\<And>w. w < n \<Longrightarrow> set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
  shows "dominates d v \<longleftrightarrow> v < n \<and>
    (d,v) \<in> {(u,v). 0 < v \<and> v < n \<and> lt_idom (lt_numbered n preds par) v = Some u}\<^sup>*"
proof -
  have reach: "reachable = {..<n}" by (rule numbers)
  have correct: "\<exists>u. lt_idom (lt_numbered n preds par) x = Some u \<and> is_idom u x"
    if "x \<in> reachable - {0}" for x
    by (rule lt_numbered_idoms[where preds=preds, OF predecessors]) (use that reach in auto)
  have edges: "{(u,v). v \<in> reachable - {0} \<and>
        lt_idom (lt_numbered n preds par) v = Some u} =
      {(u,v). 0 < v \<and> v < n \<and> lt_idom (lt_numbered n preds par) v = Some u}"
    by (simp only: reach; auto)
  have characterized: "dominates d v \<longleftrightarrow> v \<in> reachable \<and>
      (d,v) \<in> {(u,v). v \<in> reachable - {0} \<and>
        lt_idom (lt_numbered n preds par) v = Some u}\<^sup>*"
    by (rule dominates_iff_idom_ancestry) (rule correct, blast)
  show ?thesis using characterized unfolding edges by (simp only: reach lessThan_iff)
qed

end

end
