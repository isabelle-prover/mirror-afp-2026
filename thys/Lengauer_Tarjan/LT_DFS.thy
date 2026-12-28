theory LT_DFS
  imports LT_DFS_Renaming LT_Buckets "List-Index.List_Index"
begin

section \<open>The depth-first search of the algorithm\<close>

text \<open>The first phase of the Lengauer--Tarjan algorithm \<^cite>\<open>LT1979\<close> is a
  depth-first search that numbers the reachable vertices in preorder and
  records their tree parents. We obtain it as a direct instance of the
  parameterized DFS of the DFS framework \<^cite>\<open>"DFS_Framework-AFP"\<close>. The
  framework owns the search, its timestamps and its tree edges. The
  extension state is the list of discovered vertices with their parents,
  most recent first; it is written by the hooks for new roots and for
  discoveries.\<close>

definition lt_dfs_param :: "('v, ('v \<times> 'v option) list) parameterization" where
  "lt_dfs_param \<equiv> (dflt_parametrization state.more (RETURN []))\<lparr>
    on_new_root := \<lambda>v s. RETURN ((v,None) # state.more s),
    on_discover := \<lambda>u v s. RETURN ((v,Some u) # state.more s)\<rparr>"

lemmas lt_dfs_param_simps [simp] =
  gen_parameterization.simps[mk_record_simp, OF lt_dfs_param_def[simplified]]

abbreviation lt_dfs :: "('v, 'more) graph_rec_scheme \<Rightarrow>
    ('v, ('v \<times> 'v option) list) state_scheme nres" where
  "lt_dfs G \<equiv> param_DFS_defs.it_dfs G lt_dfs_param"

definition dfs_order :: "('v, ('v \<times> 'v option) list) state_scheme \<Rightarrow> 'v list" where
  "dfs_order s = rev (map fst (state.more s))"

definition dfs_parent :: "('v, ('v \<times> 'v option) list) state_scheme \<Rightarrow> 'v \<Rightarrow> 'v" where
  "dfs_parent s v = the (the (map_of (state.more s) v))"

locale lt_dfs_graph = param_DFS G lt_dfs_param
  for G :: "('v, 'more) graph_rec_scheme"
begin

sublocale DFS G lt_dfs_param
  by unfold_locales simp_all

lemma trace_structure_invariant:
  "is_invar (\<lambda>s. distinct (map fst (state.more s)) \<and>
    fst ` set (state.more s) = dom (discovered s) \<and>
    {(p,v). (v,Some p) \<in> set (state.more s)} = tree_edges s)"
  apply (induct rule: establish_invarI)
       apply (simp_all add: empty_state_def)
  apply auto
  done

lemma trace_order_extend:
  assumes state: "DFS_invar G lt_dfs_param s"
    and ordered: "sorted_wrt (\<lambda>x y. the (discovered s x) < the (discovered s y))
      (rev (map fst (state.more s)))"
    and fresh: "v \<notin> dom (discovered s)"
  shows "sorted_wrt (\<lambda>x y.
      the (((discovered s)(v := Some (counter s))) x) <
      the (((discovered s)(v := Some (counter s))) y))
    (rev (map fst (state.more s)) @ [v])"
proof -
  interpret inv: DFS_invar G lt_dfs_param s by fact
  have trace_set: "fst ` set (state.more s) = dom (discovered s)"
    using inv.make_invar_thm[OF trace_structure_invariant] by blast
  have known: "x \<in> dom (discovered s)" if "x \<in> set (rev (map fst (state.more s)))" for x
    using trace_set that by auto
  have different: "x \<noteq> v" if "x \<in> set (rev (map fst (state.more s)))" for x
    using known[OF that] fresh by auto
  have below: "the (discovered s x) < counter s"
    if "x \<in> set (rev (map fst (state.more s)))" for x
    by (rule inv.timing_less_counter(1)[OF known[OF that]])
  have old_order: "sorted_wrt (\<lambda>x y.
      the (((discovered s)(v := Some (counter s))) x) <
      the (((discovered s)(v := Some (counter s))) y))
      (rev (map fst (state.more s)))"
    by (rule sorted_wrt_mono_rel[OF _ ordered]) (simp add: different)
  show ?thesis using old_order below different by (auto simp: sorted_wrt_append)
qed

lemma trace_order_invariant:
  "is_invar (\<lambda>s. sorted_wrt (\<lambda>x y. the (discovered s x) < the (discovered s y))
    (rev (map fst (state.more s))))"
  apply (induct rule: establish_invarI)
       apply (simp_all add: empty_state_def)
  subgoal for s s' v0
    using trace_order_extend[of s v0]
    by (auto simp: fun_upd_def sorted_wrt_iff_nth_less split: if_splits)
  subgoal for s s' u v
    using trace_order_extend[of s v]
    by (auto simp: fun_upd_def sorted_wrt_iff_nth_less split: if_splits)
  done

end

section \<open>Depth-first numbers\<close>

text \<open>A completed search of a flowgraph determines the graph of depth-first
  numbers. By the renaming theorem the renamed final state is a completed
  search of that graph, and vertex numbers agree with discovery order
  there. This is all the numeric part of the development needs.\<close>

locale lt_run = flowgraph G r
  for G :: "('v::linorder, 'more) graph_rec_scheme" and r :: 'v +
  fixes s :: "('v, ('v \<times> 'v option) list) state_scheme"
  assumes run: "inres (lt_dfs G) s"
begin

sublocale dfs: lt_dfs_graph G
  by unfold_locales

lemma final_state: "DFS_invar G lt_dfs_param s" "\<not> dfs.cond s"
  using inres_SPEC[OF run dfs.it_dfs_correct] by blast+

sublocale inv: DFS_invar G lt_dfs_param s
  by (rule final_state)

abbreviation order :: "'v list" where "order \<equiv> dfs_order s"
abbreviation num :: "'v \<Rightarrow> nat" where "num \<equiv> index order"

definition k :: nat where "k = length order"

definition par :: "nat \<Rightarrow> nat" where
  "par i = num (dfs_parent s (order ! i))"

lemma trace_facts:
  "distinct (map fst (state.more s))"
  "fst ` set (state.more s) = reachable"
  "{(p,v). (v,Some p) \<in> set (state.more s)} = tree_edges s"
  using inv.make_invar_thm[OF dfs.trace_structure_invariant]
    inv.nc_discovered_eq_reachable[OF final_state(2)]
  by auto

lemma order_set [simp]: "set order = reachable"
  using trace_facts(2) by (simp add: dfs_order_def)

lemma order_distinct [simp]: "distinct order"
  using trace_facts(1) by (simp add: dfs_order_def)

lemma num_less [simp]: "v \<in> reachable \<Longrightarrow> num v < k"
  by (simp add: k_def)

lemma order_num [simp]: "v \<in> reachable \<Longrightarrow> order ! num v = v"
  by simp

lemma num_order [simp]: "i < k \<Longrightarrow> num (order ! i) = i"
  by (simp add: k_def index_nth_id)

lemma order_reachable [simp]: "i < k \<Longrightarrow> order ! i \<in> reachable"
  using nth_mem[of i order] by (simp add: k_def)

lemma num_inj: "inj_on num reachable"
  using inj_on_index[of order] by simp

lemma num_eq_iff: "u \<in> reachable \<Longrightarrow> v \<in> reachable \<Longrightarrow> num u = num v \<longleftrightarrow> u = v"
  by (rule inj_on_eq_iff[OF num_inj])

lemma num_image: "num ` reachable = {..<k}"
proof (intro set_eqI iffI)
  fix i assume "i \<in> {..<k}"
  then have "i = num (order ! i)" "order ! i \<in> reachable" by simp_all
  then show "i \<in> num ` reachable" by (rule image_eqI)
next
  fix i assume "i \<in> num ` reachable"
  then obtain v where "v \<in> reachable" "i = num v" by blast
  then show "i \<in> {..<k}" by simp
qed

lemma num_mono:
  assumes u: "u \<in> reachable" and v: "v \<in> reachable"
  shows "num u < num v \<longleftrightarrow> the (discovered s u) < the (discovered s v)"
proof -
  have sorted: "sorted_wrt (\<lambda>x y. the (discovered s x) < the (discovered s y)) order"
    using inv.make_invar_thm[OF dfs.trace_order_invariant] by (simp add: dfs_order_def)
  have forward: "the (discovered s a) < the (discovered s b)"
    if "num a < num b" "a \<in> reachable" "b \<in> reachable" for a b
    using sorted_wrt_nth_less[OF sorted that(1)] that(2,3) by (simp add: k_def[symmetric])
  show ?thesis
    using forward[OF _ u v] forward[OF _ v u] num_eq_iff[OF u v]
    by (metis less_asym less_irrefl_nat less_linear)
qed

lemma tree_edge_num:
  assumes "(u,v) \<in> tree_edges s"
  shows "u \<in> reachable" "v \<in> reachable" "num u < num v"
proof -
  show u: "u \<in> reachable" and v: "v \<in> reachable"
    using inv.tree_edge_imp_discovered[OF assms] inv.discovered_reachable by auto
  show "num u < num v" using inv.tree_edge_disc[OF assms] by (simp add: num_mono[OF u v])
qed

lemma num_root [simp]: "num r = 0"
proof (rule ccontr)
  assume "num r \<noteq> 0"
  then have positive: "0 < num r" by simp
  then have kp: "0 < k" using num_less[OF root_reachable] by linarith
  let ?x = "order ! 0"
  have xr: "?x \<in> reachable" using kp by simp
  have "?x \<noteq> r" using positive num_order[OF kp] by auto
  then have "?x \<notin> V0" by (simp add: root)
  moreover have "?x \<in> dom (discovered s)"
    using xr inv.nc_discovered_eq_reachable[OF final_state(2)] by simp
  ultimately have "(r,?x) \<in> (tree_edges s)\<^sup>+"
    using inv.discovered_iff_tree_path[of ?x] by (simp add: root)
  then have "the (discovered s r) < the (discovered s ?x)" by (rule inv.tree_path_disc)
  then have "num r < num ?x" by (simp add: num_mono[OF root_reachable xr])
  then show False using num_order[OF kp] by simp
qed

lemma k_positive: "0 < k"
  using num_less[OF root_reachable] by linarith

lemma order_root [simp]: "order ! 0 = r"
  using order_num[OF root_reachable] by simp

lemma parent_unique:
  assumes "(u,v) \<in> tree_edges s"
  shows "dfs_parent s v = u"
proof -
  have "(v,Some u) \<in> set (state.more s)" using assms trace_facts(3) by blast
  then have "map_of (state.more s) v = Some (Some u)" using trace_facts(1) by simp
  then show ?thesis by (simp add: dfs_parent_def)
qed

lemma parent_edge:
  assumes v: "v \<in> reachable" and ne: "v \<noteq> r"
  shows "(dfs_parent s v, v) \<in> tree_edges s"
proof -
  have "v \<notin> V0" using ne by (simp add: root)
  moreover have "v \<in> dom (discovered s)"
    using v inv.nc_discovered_eq_reachable[OF final_state(2)] by simp
  ultimately have "(r,v) \<in> (tree_edges s)\<^sup>+"
    using inv.discovered_iff_tree_path[of v] by (simp add: root)
  then obtain u where edge: "(u,v) \<in> tree_edges s" by (auto elim: tranclE)
  with parent_unique[OF edge] show ?thesis by simp
qed

subsection \<open>The graph of depth-first numbers\<close>

definition numbered :: "nat graph_rec" where
  "numbered = \<lparr>g_V = {..<k},
    g_E = {(num u, num v) |u v. (u,v) \<in> E \<and> u \<in> reachable},
    g_V0 = {0}\<rparr>"

lemma numbered_simps [simp]:
  "g_V numbered = {..<k}"
  "g_E numbered = {(num u, num v) |u v. (u,v) \<in> E \<and> u \<in> reachable}"
  "g_V0 numbered = {0}"
  by (simp_all add: numbered_def)

lemma numbered_succs:
  assumes v: "v \<in> reachable"
  shows "g_E numbered `` {num v} = num ` (E `` {v})"
proof (intro set_eqI iffI)
  fix w assume "w \<in> g_E numbered `` {num v}"
  then have "\<exists>a b. num v = num a \<and> w = num b \<and> (a,b) \<in> E \<and> a \<in> reachable" by simp
  then obtain a b where a: "num v = num a" and w: "w = num b" and ab: "(a,b) \<in> E"
    and ar: "a \<in> reachable" by blast
  have "a = v" using a num_eq_iff[OF ar v] by simp
  then show "w \<in> num ` (E `` {v})" using ab w by blast
next
  fix w assume "w \<in> num ` (E `` {v})"
  then obtain b where "(v,b) \<in> E" "w = num b" by blast
  then have "(num v, w) \<in> g_E numbered" using v by simp blast
  then show "w \<in> g_E numbered `` {num v}" by blast
qed

lemma numbered_edge_bounds: "g_E numbered \<subseteq> {..<k} \<times> {..<k}"
proof
  fix e assume "e \<in> g_E numbered"
  then have "\<exists>u v. e = (num u, num v) \<and> (u,v) \<in> E \<and> u \<in> reachable" by simp
  then obtain u v where e: "e = (num u, num v)" and uv: "(u,v) \<in> E"
    and u: "u \<in> reachable" by blast
  have "v \<in> reachable" by (rule reachable_step[OF u uv])
  then show "e \<in> {..<k} \<times> {..<k}" using u by (simp add: e)
qed

lemma numbered_fb: "fb_graph numbered"
proof
  show "g_V0 numbered \<subseteq> g_V numbered" using k_positive by simp
  show "g_E numbered \<subseteq> g_V numbered \<times> g_V numbered"
    using numbered_edge_bounds by simp
  show "finite (g_V0 numbered)" by simp
  fix v
  have "g_E numbered `` {v} \<subseteq> {..<k}" using numbered_edge_bounds by blast
  then show "finite (g_E numbered `` {v})" by (rule finite_subset) simp
qed

sublocale ren: DFS_renaming G lt_dfs_param num numbered
  by (intro DFS_renaming.intro DFS_renaming_axioms.intro dfs.param_DFS_axioms
      num_inj numbered_succs numbered_fb) (simp add: root)

abbreviation numbered_state :: "nat state" where
  "numbered_state \<equiv> ren.ren s"

lemma numbered_run: "inres ren.ren.it_dfs numbered_state"
  by (rule ren.renamed_final[OF final_state]) simp

lemma numbered_discovered:
  "v \<in> reachable \<Longrightarrow> discovered numbered_state (num v) = discovered s v"
  by simp

lemma numbered_discovered_nth:
  assumes "i < k"
  shows "ren.ren_map (discovered s) i = discovered s (order ! i)"
  using ren.ren_map_apply[of "order ! i" "discovered s"] assms by simp

lemma par_tree_edge:
  assumes i: "0 < i" "i < k"
  shows "(order ! par i, order ! i) \<in> tree_edges s" "par i < i"
proof -
  have v: "order ! i \<in> reachable" using i by simp
  have "order ! i \<noteq> r"
  proof
    assume "order ! i = r"
    then have "num (order ! i) = 0" by simp
    with num_order[OF i(2)] i(1) show False by simp
  qed
  from parent_edge[OF v this] have edge: "(dfs_parent s (order ! i), order ! i) \<in> tree_edges s" .
  from tree_edge_num[OF edge] i show "(order ! par i, order ! i) \<in> tree_edges s" "par i < i"
    using edge by (simp_all add: par_def)
qed

lemma numbered_tree:
  "tree_edges numbered_state = {(p,v). 0 < v \<and> v < k \<and> p = par v}"
proof (intro set_eqI iffI)
  fix e assume "e \<in> tree_edges numbered_state"
  then obtain a b where e: "e = (num a, num b)" and ab: "(a,b) \<in> tree_edges s" by auto
  from tree_edge_num[OF ab] parent_unique[OF ab]
  show "e \<in> {(p,v). 0 < v \<and> v < k \<and> p = par v}" by (simp add: e par_def)
next
  fix e assume "e \<in> {(p,v). 0 < v \<and> v < k \<and> p = par v}"
  then obtain i where e: "e = (par i, i)" and i: "0 < i" "i < k" by auto
  from par_tree_edge[OF i] have edge: "(order ! par i, order ! i) \<in> tree_edges s"
    and less: "par i < i" by blast+
  have "map_prod num num (order ! par i, order ! i) = e" using i less by (simp add: e)
  then show "e \<in> tree_edges numbered_state" using edge by (simp add: rev_image_eqI)
qed

sublocale parents: numbered_parent_graph k "g_E numbered" par
proof
  show "0 < k" by (rule k_positive)
  fix i assume i: "0 < i" "i < k"
  show "par i < i" by (rule par_tree_edge(2)[OF i])
  from par_tree_edge[OF i] have edge: "(order ! par i, order ! i) \<in> tree_edges s"
    and less: "par i < i" by blast+
  have "(order ! par i, order ! i) \<in> E" using edge inv.tree_edges_ssE by blast
  moreover have "order ! par i \<in> reachable" using i less by simp
  ultimately have "(num (order ! par i), num (order ! i)) \<in> g_E numbered" by simp blast
  then show "(par i, i) \<in> g_E numbered" using i less by simp
qed

lemma numbered_reachable: "(g_E numbered)\<^sup>* `` {0} = {..<k}"
proof -
  interpret final: DFS_invar numbered ren.plain numbered_state
    by (rule ren.renamed_run[OF final_state(1)])
  have stopped: "\<not> ren.ren.cond numbered_state"
    using final_state(2) by (simp add: ren.ren_cond dfs.cond_alt)
  have "dom (discovered numbered_state) = (g_E numbered)\<^sup>* `` g_V0 numbered"
    by (rule final.nc_discovered_eq_reachable[OF stopped]) simp
  moreover have "dom (discovered numbered_state) = num ` reachable"
    using inv.nc_discovered_eq_reachable[OF final_state(2)]
    by (simp add: ren.ren_map_dom_eq)
  ultimately show ?thesis by (simp add: num_image)
qed

sublocale core: numbered_LT_DFS numbered ren.plain numbered_state k par
proof (intro numbered_LT_DFS.intro numbered_dominator_DFS.intro preorder_DFS.intro
    numbered_dominator_DFS_axioms.intro numbered_LT_DFS_axioms.intro)
  show "DFS numbered ren.plain" by (rule ren.ren.DFS_axioms)
  show "inres ren.ren.it_dfs numbered_state" by (rule numbered_run)
  show "\<not> is_break ren.plain numbered_state" by simp
  show "g_V numbered = {..<k}" by simp
  show "g_V0 numbered = {0}" by simp
  show "(g_E numbered)\<^sup>* `` g_V0 numbered = {..<k}" using numbered_reachable by simp
  show "x < y \<longleftrightarrow> the (discovered numbered_state x) < the (discovered numbered_state y)"
    if "x < k" "y < k" for x y
    using num_mono[of "order ! x" "order ! y"] that by (simp add: numbered_discovered_nth)
  show "semi_candidates (g_E numbered) k v \<noteq> {}" if "0 < v" "v < k" for v
    by (rule parents.nonroot_candidates_nonempty[OF that])
  show "tree_edges numbered_state = {(p,v). 0 < v \<and> v < k \<and> p = par v}"
    by (rule numbered_tree)
qed

sublocale transfer: flowgraph_renaming G r num numbered
  by (intro flowgraph_renaming.intro flowgraph_renaming_axioms.intro flowgraph_axioms num_inj)
    (use core.flowgraph_axioms in simp_all)

end

end
