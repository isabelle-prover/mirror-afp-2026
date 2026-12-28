theory LT_Bucket_Semantics
  imports LT_Dominator_Semidominator LT_Scan_Semidominator
begin

section \<open>DFS intervals for bucket queries\<close>

context numbered_dominator_DFS
begin

lemma all_finished: "dom (finished s) = {..<n}"
  using inv.nc_finished_eq_reachable[OF final_stopped final_complete]
  by (simp only: numbers)

lemma subtree_interval:
  assumes path: "(x,v) \<in> ancestor" and xw: "x \<le> w" and wv: "w \<le> v" and vb: "v < n"
  shows "(x,w) \<in> ancestor"
proof (cases "x = w")
  case True then show ?thesis by simp
next
  case False
  have less: "x < w" using xw False by arith
  have xb: "x < n" and wb: "w < n" using xw wv vb by arith+
  have xfin: "x \<in> dom (finished s)" and vfin: "v \<in> dom (finished s)"
    using xb vb by (simp_all add: all_finished)
  have wdisc: "w \<in> dom (discovered s)" using wb by (simp add: all_discovered)
  have xv: "x \<noteq> v" using less wv by arith
  have strict_path: "(x,v) \<in> (tree_edges s)\<^sup>+" using path xv by (auto dest: rtranclD)
  have enclosed: "the (discovered s x) < the (discovered s v) \<and>
      the (finished s v) < the (finished s x)"
    using inv.tree_path_impl_parenthesis[OF strict_path xfin] by blast
  have before: "the (discovered s x) < the (discovered s w)"
    using time_order[OF xb wb] less by simp
  have middle: "the (discovered s w) \<le> the (discovered s v)"
    using time_order[OF wb vb] wv by (cases "w = v") auto
  have end_v: "the (discovered s v) < the (finished s v)" by (rule inv.disc_lt_fin[OF vfin])
  have during: "the (discovered s w) < the (finished s x)"
    using middle end_v enclosed by arith
  have contained: "w \<in> dom (finished s) \<and> the (finished s w) < the (finished s x)"
    by (rule inv.parenthesis_contained[OF xfin wdisc before during])
  have "(x,w) \<in> (tree_edges s)\<^sup>+"
    by (rule inv.parenthesis_impl_tree_path[OF xfin conjunct1[OF contained] before conjunct2[OF contained]])
  then show ?thesis by (rule trancl_into_rtrancl)
qed

lemma ancestor_before_parent:
  assumes edge: "(p,w) \<in> tree_edges s" and path: "(x,w) \<in> ancestor" and ne: "x \<noteq> w"
  shows "(x,p) \<in> ancestor"
proof -
  from path ne obtain y where prefix: "(x,y) \<in> ancestor" and last: "(y,w) \<in> tree_edges s"
    by (cases rule: rtranclE) auto
  have "y = p" by (rule inv.tree_eq_rule[OF last edge])
  with prefix show ?thesis by simp
qed

end

locale numbered_LT_DFS = numbered_dominator_DFS G param s n
  for G :: "(nat, 'more) graph_rec_scheme" and param :: "(nat, 'es) parameterization"
    and s :: "(nat, 'es) state_scheme" and n :: nat +
  fixes par :: "nat \<Rightarrow> nat"
  assumes parent_tree: "tree_edges s = {(p,v). 0 < v \<and> v < n \<and> p = par v}"
begin

lemma parent_rank_less:
  assumes positive: "0 < v" and bound: "v < n"
  shows "par v < v"
proof -
  have edge: "(par v,v) \<in> tree_edges s" using positive bound by (simp add: parent_tree)
  have pb: "par v < n" using edge inv.tree_edges_ssE E_ss by (auto simp: vertices)
  have "the (discovered s (par v)) < the (discovered s v)"
    by (rule inv.tree_edge_disc[OF edge])
  then show ?thesis using time_order[OF pb bound] by simp
qed

sublocale parent_graph: numbered_parent_graph n E par
proof
  show "0 < n" by (rule vertices_nonempty)
  fix v assume "0 < v" "v < n"
  then show "par v < v" by (rule parent_rank_less)
next
  fix v assume "0 < v" "v < n"
  then have "(par v,v) \<in> tree_edges s" by (simp add: parent_tree)
  then show "(par v, v) \<in> E" using inv.tree_edges_ssE by auto
qed

lemma reverse_linked_eval_ancestors:
  assumes positive: "0 < w" and wv: "w \<le> v" and vb: "v < n"
  shows "set (ranked_forest.eval_path (processed_parent par [w..<n]) v) =
    {u. w \<le> u \<and> (u,v) \<in> ancestor}"
proof -
  have full_tree: "{(p,x). processed_parent par [1..<n] x = Some p} = tree_edges s"
    by (simp only: processed_parent_nonroot_graph parent_tree)
  have before: "\<not> v \<le> w - 1" using positive wv by arith
  have step: "Suc (w - 1) = w" using positive by simp
  show ?thesis
    using processed_parent_eval_ancestors[where par=par and k=n and v=v and w="w - 1",
      OF parent_rank_less vb] before
    by (simp only: full_tree step if_False Suc_le_eq[symmetric])
qed

lemma bucket_query_domain:
  assumes positive: "0 < w" and wb: "w < n" and wv: "w \<le> v" and vb: "v < n"
  shows "set (ranked_forest.eval_path (processed_parent par [w..<n]) v) =
    {u. par w < u \<and> (u,v) \<in> ancestor}"
proof -
  have pw: "par w < w" by (rule parent_rank_less[OF positive wb])
  have pb: "par w < n" using pw wb by arith
  have parent_edge: "(par w,w) \<in> tree_edges s" using positive wb by (simp add: parent_tree)
  interpret full: ranked_forest "processed_parent par [1..<n]"
    by (rule processed_parent_ranked) (use parent_rank_less in auto)
  have full_tree: "{(p,x). processed_parent par [1..<n] x = Some p} = tree_edges s"
    by (simp only: processed_parent_nonroot_graph parent_tree)
  have threshold: "set (ranked_forest.eval_path (processed_parent par [w..<n]) v) =
      {u. w \<le> u \<and> (u,v) \<in> ancestor}"
    by (rule reverse_linked_eval_ancestors[OF positive wv vb])
  have bounded: "u < n" if tree: "(u,v) \<in> ancestor" for u
  proof -
    have "u \<in> set (full.forest_path v)" using tree
      by (simp only: full.forest_path_ancestors full_tree)
    then have "u \<le> v" by (rule full.forest_path_bound)
    with vb show ?thesis by arith
  qed
  have domain: "par w < u \<longleftrightarrow> w \<le> u" if tree: "(u,v) \<in> ancestor" for u
  proof
    assume above: "par w < u"
    show "w \<le> u"
    proof (rule ccontr)
      assume "\<not> w \<le> u"
      then have uw: "u < w" by simp
      have path: "(u,w) \<in> ancestor"
        by (rule subtree_interval[OF tree less_imp_le[OF uw] wv vb])
      have up: "(u,par w) \<in> ancestor"
        by (rule ancestor_before_parent[OF parent_edge path]) (use uw in auto)
      have "u \<le> par w" by (rule ancestor_order[OF up bounded[OF tree] pb])
      with above show False by arith
    qed
  next
    assume "w \<le> u"
    with pw show "par w < u" by arith
  qed
  show ?thesis unfolding threshold
  proof (rule set_eqI)
    fix u show "u \<in> {u. w \<le> u \<and> (u,v) \<in> ancestor} \<longleftrightarrow>
      u \<in> {u. par w < u \<and> (u,v) \<in> ancestor}" using domain[of u] by auto
  qed
qed

end

end
