theory LT_Correctness
  imports LT_DFS
begin

section \<open>The Lengauer--Tarjan algorithm\<close>

text \<open>The algorithm runs the depth-first search of the DFS framework,
  renames the reachable vertices by their depth-first numbers, runs the
  numeric computation with link and eval on predecessor lists of the
  numbered graph and translates the resulting immediate-dominator table back.
  The predecessor lists are specified, not computed, at this level.\<close>

definition lt_idom_map :: "'v list \<Rightarrow> lt_state \<Rightarrow> 'v \<Rightarrow> 'v option" where
  "lt_idom_map order t v =
    (if v \<in> set order then map_option ((!) order) (lt_idom t (index order v)) else None)"

definition lt_preds_spec :: "('v \<times> 'v) set \<Rightarrow> 'v list \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> bool" where
  "lt_preds_spec E order preds \<longleftrightarrow> (\<forall>w < length order.
    set (preds w) = {index order u |u. u \<in> set order \<and> (u, order ! w) \<in> E})"

definition lt_dominators :: "('v, 'more) graph_rec_scheme \<Rightarrow> ('v \<Rightarrow> 'v option) nres" where
  "lt_dominators G = do {
    s \<leftarrow> lt_dfs G;
    let order = dfs_order s;
    let par = (\<lambda>i. index order (dfs_parent s (order ! i)));
    preds \<leftarrow> SPEC (lt_preds_spec (g_E G) order);
    RETURN (lt_idom_map order (lt_numbered (length order) preds par))
  }"

context lt_run
begin

lemma numbered_predecessors:
  assumes preds: "lt_preds_spec E order preds" and w: "w < k"
  shows "set (preds w) = {v. v < k \<and> (v,w) \<in> g_E numbered}"
proof -
  have "{num u |u. u \<in> reachable \<and> (u, order ! w) \<in> E} = {v. v < k \<and> (v,w) \<in> g_E numbered}"
  proof (intro set_eqI iffI)
    fix v assume "v \<in> {num u |u. u \<in> reachable \<and> (u, order ! w) \<in> E}"
    then obtain u where v: "v = num u" and u: "u \<in> reachable"
      and edge: "(u, order ! w) \<in> E" by blast
    have "(num u, num (order ! w)) \<in> g_E numbered" using u edge by simp blast
    then show "v \<in> {v. v < k \<and> (v,w) \<in> g_E numbered}" using u w by (simp add: v)
  next
    fix v assume "v \<in> {v. v < k \<and> (v,w) \<in> g_E numbered}"
    then have "\<exists>a b. v = num a \<and> w = num b \<and> (a,b) \<in> E \<and> a \<in> reachable" by simp
    then obtain a b where v: "v = num a" and wb: "w = num b" and ab: "(a,b) \<in> E"
      and a: "a \<in> reachable" by blast
    have "b \<in> reachable" by (rule reachable_step[OF a ab])
    then have "order ! w = b" by (simp add: wb)
    then show "v \<in> {num u |u. u \<in> reachable \<and> (u, order ! w) \<in> E}" using v a ab by blast
  qed
  then show ?thesis using preds w by (simp add: lt_preds_spec_def k_def)
qed

text \<open>The numeric computation determines the semidominators of the
  numbered graph and the immediate dominators of the input graph.\<close>

theorem lt_semidominators:
  assumes preds: "lt_preds_spec E order preds" and v: "v \<in> reachable" "v \<noteq> r"
  shows "lt_semi (lt_numbered k preds par) (num v) = semidominator (g_E numbered) k (num v)"
proof -
  have positive: "0 < num v" using num_eq_iff[OF v(1) root_reachable] v(2) by simp
  show ?thesis
    by (rule core.lt_numbered_semidominators[OF numbered_predecessors[OF preds] positive
          num_less[OF v(1)]])
qed

theorem lt_immediate_dominators:
  assumes preds: "lt_preds_spec E order preds" and v: "v \<in> reachable" "v \<noteq> r"
  shows "\<exists>d \<in> reachable. lt_idom (lt_numbered k preds par) (num v) = Some (num d) \<and> is_idom d v"
proof -
  have positive: "0 < num v" using num_eq_iff[OF v(1) root_reachable] v(2) by simp
  from core.lt_numbered_idoms[OF numbered_predecessors[OF preds] positive num_less[OF v(1)]]
  obtain j where j: "lt_idom (lt_numbered k preds par) (num v) = Some j"
    and idom: "core.is_idom j (num v)" by blast
  have "core.dominates j (num v)" using idom by (simp add: core.is_idom_iff)
  from core.dominator_reachable[OF this, unfolded numbered_simps(3) numbered_reachable]
  have jk: "j < k" by simp
  let ?d = "order ! j"
  have d: "?d \<in> reachable" using jk by simp
  have "is_idom ?d v" using transfer.is_idom_renamed[OF d v(1)] idom jk by simp
  then show ?thesis using d j jk by (intro bexI[of _ ?d]) simp_all
qed

theorem lt_idom_map_correct:
  assumes preds: "lt_preds_spec E order preds"
  shows "lt_idom_map order (lt_numbered k preds par) v = Some d \<longleftrightarrow> is_idom d v"
proof (cases "v \<in> reachable \<and> v \<noteq> r")
  case True
  from lt_immediate_dominators[OF preds] True obtain d' where d': "d' \<in> reachable"
    and table: "lt_idom (lt_numbered k preds par) (num v) = Some (num d')"
    and idom: "is_idom d' v" by blast
  have "d = d' \<longleftrightarrow> is_idom d v" using idom idom_exists_unique[of v] True by blast
  then show ?thesis using True table d' by (auto simp: lt_idom_map_def)
next
  case False
  then consider "v \<notin> reachable" | "v = r" by blast
  then show ?thesis
  proof cases
    case 1
    then have "\<not> is_idom d v" by (auto simp: is_idom_iff dest: dominated_reachable)
    with 1 show ?thesis by (simp add: lt_idom_map_def)
  next
    case 2
    then show ?thesis by (simp add: lt_idom_map_def)
  qed
qed

end

context flowgraph
begin

lemma lt_dfs_run: "lt_dfs G \<le> SPEC (lt_run G r)"
proof -
  interpret dfs: lt_dfs_graph G by unfold_locales
  have "lt_run G r s" if "inres (lt_dfs G) s" for s
    using that by (intro lt_run.intro lt_run_axioms.intro flowgraph_axioms)
  then show ?thesis by (auto simp: dfs.it_dfs_eq_spec)
qed

text \<open>The table returned by the algorithm is exactly the
  immediate-dominator relation of the Formal-SSA dominance predicate
  \<^cite>\<open>"Formal_SSA-AFP"\<close>. In particular it is undefined precisely at the
  root and at unreachable vertices.\<close>

theorem lt_dominators_correct:
  "lt_dominators G \<le> SPEC (\<lambda>idom. \<forall>v d. idom v = Some d \<longleftrightarrow> is_idom d v)"
  unfolding lt_dominators_def
proof (refine_vcg order_trans[OF lt_dfs_run])
  fix s preds v d
  assume "lt_run G r s"
  then interpret run: lt_run G r s .
  assume "lt_preds_spec E (dfs_order s) preds"
  then show "lt_idom_map (dfs_order s)
      (lt_numbered (length (dfs_order s)) preds
        (\<lambda>i. index (dfs_order s) (dfs_parent s (dfs_order s ! i)))) v = Some d \<longleftrightarrow> is_idom d v"
    using run.lt_idom_map_correct[of preds] by (simp add: run.k_def run.par_def[abs_def])
qed

text \<open>Consequently, dominance is ancestry in the computed tree.\<close>

corollary lt_dominators_dominance:
  "lt_dominators G \<le> SPEC (\<lambda>idom. \<forall>d v.
    dominates d v \<longleftrightarrow> v \<in> reachable \<and> (d,v) \<in> {(u,v). idom v = Some u}\<^sup>*)"
proof (rule order_trans[OF lt_dominators_correct], rule SPEC_rule, intro allI)
  fix idom :: "'v \<Rightarrow> 'v option" and d v
  assume correct: "\<forall>v d. idom v = Some d \<longleftrightarrow> is_idom d v"
  have unique: "\<exists>u. idom v = Some u \<and> is_idom u v" if "v \<in> reachable" "v \<noteq> r" for v
    using idom_exists_unique[OF that] correct by blast
  have "{(u,v). v \<in> reachable - {r} \<and> idom v = Some u} = {(u,v). idom v = Some u}"
    using correct by (auto simp: is_idom_iff dest: dominated_reachable)
  with dominates_iff_idom_ancestry[of idom d v, OF unique]
  show "dominates d v \<longleftrightarrow> v \<in> reachable \<and> (d,v) \<in> {(u,v). idom v = Some u}\<^sup>*" by simp
qed

end

end
