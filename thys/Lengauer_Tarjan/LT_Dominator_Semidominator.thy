theory LT_Dominator_Semidominator
  imports LT_DFS_Semidominator
begin

section \<open>Dominance characterized by DFS semidominators\<close>

text \<open>The criterion below reuses the AFP DFS ancestor ordering and SSA
  path-dominance algebra. It yields the semantic alternatives in Theorems 2
  and 3 of Lengauer and Tarjan \<^cite>\<open>LT1979\<close>. Connecting bucket
  queries to these alternatives is a separate implementation invariant.\<close>

locale numbered_dominator_DFS = preorder_DFS G param
  for G :: "(nat, 'more) graph_rec_scheme" and param :: "(nat, 'es) parameterization" +
  fixes s :: "(nat, 'es) state_scheme" and n :: nat
  assumes final_run: "inres it_dfs s"
    and final_complete: "\<not> is_break param s"
    and vertices: "V = {..<n}"
    and roots: "V0 = {0}"
    and numbers: "reachable = {..<n}"
    and time_order: "\<And>x y. x < n \<Longrightarrow> y < n \<Longrightarrow>
      (x < y \<longleftrightarrow> the (discovered s x) < the (discovered s y))"
    and semi_nonempty: "\<And>v. 0 < v \<Longrightarrow> v < n \<Longrightarrow>
      semi_candidates E n v \<noteq> {}"
begin

abbreviation ancestor where "ancestor \<equiv> (tree_edges s)\<^sup>*"
abbreviation semi where "semi \<equiv> semidominator E n"

sublocale inv: DFS_invar G param s
  using inres_SPEC[OF final_run it_dfs_correct] by blast

lemma final_stopped: "\<not> cond s"
  using inres_SPEC[OF final_run it_dfs_correct] by blast

lemma all_discovered: "dom (discovered s) = {..<n}"
  using inv.nc_discovered_eq_reachable[OF final_stopped final_complete]
  by (simp only: numbers)

sublocale flowgraph G 0
proof
  show "V0 = {0}" by (rule roots)
  show "finite reachable" unfolding numbers by simp
qed

lemma vertices_nonempty: "0 < n"
  using root_reachable by (simp add: numbers)

lemma ancestor_root:
  assumes "v < n"
  shows "(0,v) \<in> ancestor"
proof (cases "v = 0")
  case True then show ?thesis by simp
next
  case False
  have disc: "v \<in> dom (discovered s)" using assms by (simp add: all_discovered)
  have "(0,v) \<in> (tree_edges s)\<^sup>+"
    using inv.discovered_iff_tree_path[of v] disc False by (simp add: roots)
  then show ?thesis by (rule trancl_into_rtrancl)
qed

lemma ancestor_order:
  assumes path: "(u,v) \<in> ancestor" and ub: "u < n" and vb: "v < n"
  shows "u \<le> v"
proof (cases "u = v")
  case True then show ?thesis by simp
next
  case False
  have "(u,v) \<in> (tree_edges s)\<^sup>+" using path False by (auto dest: rtranclD)
  then have "the (discovered s u) < the (discovered s v)" by (rule inv.tree_path_disc)
  then have "u < v" using time_order[OF ub vb] by simp
  then show ?thesis by simp
qed

lemma ancestor_path:
  assumes tree: "(u,v) \<in> ancestor" and ub: "u < n" and vb: "v < n"
  obtains p where "path E u p v" "\<forall>x \<in> insert v (set p). u \<le> x \<and> x \<le> v"
proof -
  from tree obtain xs where tpath: "path (tree_edges s) u xs v" by (rule rtrancl_is_path)
  have original: "path E u xs v" by (rule path_mono[OF inv.tree_edges_ssE tpath])
  have nodes: "x < n" if member: "x \<in> insert v (set xs)" for x
  proof -
    have "insert v (set xs) \<subseteq> E\<^sup>* `` {u}" by (rule path_nodes_reachable[OF original])
    then have "x \<in> E\<^sup>* `` {u}" using member by (rule subsetD)
    then have ux: "(u,x) \<in> E\<^sup>*" by simp
    have "u \<in> reachable" using ub by (simp only: numbers lessThan_iff)
    then have "x \<in> reachable" using ux by (rule rtrancl_image_advance_rtrancl)
    then show ?thesis by (simp only: numbers lessThan_iff)
  qed
  have bounds: "u \<le> x \<and> x \<le> v" if member: "x \<in> insert v (set xs)" for x
  proof -
    obtain a b where pre: "path (tree_edges s) u a x" and post: "path (tree_edges s) x b v"
    proof (rule path_vertex_split[OF tpath member])
      fix p1 p2 assume "path (tree_edges s) u p1 x" "path (tree_edges s) x p2 v"
      then show thesis by (rule that)
    qed
    have ux: "(u,x) \<in> ancestor" using pre by (rule path_is_rtrancl)
    have xv: "(x,v) \<in> ancestor" using post by (rule path_is_rtrancl)
    have xb: "x < n" by (rule nodes[OF member])
    show ?thesis by (intro conjI ancestor_order[OF ux ub xb] ancestor_order[OF xv xb vb])
  qed
  show thesis by (rule that[OF original]) (intro ballI bounds)
qed

lemma dominates_preorder:
  assumes dom: "dominates d v"
  shows "d \<le> v"
proof -
  have vb: "v < n" using dominated_reachable[OF dom] numbers by auto
  from ancestor_path[OF ancestor_root[OF vb] vertices_nonempty vb] obtain p where
    path: "path E 0 p v" and bounds: "\<forall>x\<in>insert v (set p). 0 \<le> x \<and> x \<le> v" by blast
  have "d \<in> insert v (set p)" using dom path unfolding dominates_iff by blast
  with bounds show ?thesis by blast
qed

lemma dominates_ancestor:
  assumes dom: "dominates d v"
  shows "(d,v) \<in> ancestor"
proof -
  have vb: "v < n" using dominated_reachable[OF dom] numbers by auto
  from ancestor_root[OF vb] obtain xs where
    tpath: "path (tree_edges s) 0 xs v" by (rule rtrancl_is_path)
  have epath: "path E 0 xs v" by (rule path_mono[OF inv.tree_edges_ssE tpath])
  have member: "d \<in> insert v (set xs)" using dom epath unfolding dominates_iff by blast
  from path_vertex_split[OF tpath member] obtain q where "path (tree_edges s) d q v"
    by blast
  then show ?thesis by (rule path_is_rtrancl)
qed

lemma dominates_along_ancestor:
  assumes dom: "dominates d v" and tree: "(u,v) \<in> ancestor"
    and less: "d < u" and ub: "u < n" and vb: "v < n"
  shows "dominates d u"
proof -
  obtain p where path: "path E u p v"
    and high: "\<forall>x\<in>insert v (set p). u \<le> x"
    by (rule ancestor_path[OF tree ub vb]) auto
  have start: "u \<in> reachable" using ub numbers by auto
  have lower: "u \<le> x" if "x \<in> set (tl (p @ [v]))" for x
    using high in_set_tlD[OF that] by auto
  have fresh: "0 \<notin> set (tl (p @ [v]))" using lower[of 0] less by auto
  have avoids: "d \<notin> set (tl (p @ [v]))"
  proof
    assume member: "d \<in> set (tl (p @ [v]))"
    have "u \<le> d" by (rule lower[OF member])
    with less show False by arith
  qed
  show ?thesis by (rule dominates_along_path[OF dom path start fresh avoids])
qed

lemma strict_dominator_semidominator:
  assumes dom: "dominates d v" and less: "d < v" and vb: "v < n"
  shows "dominates d (semi v)"
proof -
  have positive: "0 < v" using less by simp
  from semidominator_witness[OF semi_nonempty[OF positive vb]] obtain xs where
    path: "path E (semi v) (semi v # xs) v" and high: "\<forall>x\<in>set xs. v < x"
    by (auto simp: semi_path_def)
  have sb: "semi v < n" by (rule semidominator_witness(1)[OF semi_nonempty[OF positive vb]])
  have start: "semi v \<in> reachable" using sb numbers by auto
  have fresh: "0 \<notin> set (tl ((semi v # xs) @ [v]))"
    and avoids: "d \<notin> set (tl ((semi v # xs) @ [v]))" using high less by auto
  show ?thesis by (rule dominates_along_path[OF dom path start fresh avoids])
qed

lemma strict_dominator_le_semi:
  "dominates d v \<Longrightarrow> d < v \<Longrightarrow> v < n \<Longrightarrow> d \<le> semi v"
  by (intro dominates_preorder strict_dominator_semidominator)

lemma dominator_semidominator_criterion:
  assumes dw: "d \<le> w" and wb: "w < n"
  shows "dominates d w \<longleftrightarrow>
    (\<forall>u<n. d < u \<longrightarrow> (u,w) \<in> ancestor \<longrightarrow> d \<le> semi u)"
proof
  assume dom: "dominates d w"
  show "\<forall>u<n. d < u \<longrightarrow> (u,w) \<in> ancestor \<longrightarrow> d \<le> semi u"
  proof (intro allI impI)
    fix u assume ub: "u < n" and du: "d < u" and tree: "(u,w) \<in> ancestor"
    have "dominates d u" by (rule dominates_along_ancestor[OF dom tree du ub wb])
    then show "d \<le> semi u" by (rule strict_dominator_le_semi[OF _ du ub])
  qed
next
  assume lower: "\<forall>u<n. d < u \<longrightarrow> (u,w) \<in> ancestor \<longrightarrow> d \<le> semi u"
  show "dominates d w"
  proof (cases "d = 0")
    case True
    have "w \<in> reachable" using wb numbers by auto
    with True show ?thesis by (simp add: root_dominates)
  next
    case False
    have positive: "0 < d" using False by simp
    show ?thesis
    proof (unfold dominates_iff, intro conjI allI impI)
      show "w \<in> reachable" using wb numbers by auto
      fix p assume path: "path E 0 p w"
      show "d \<in> insert w (set p)"
      proof (rule ccontr)
        assume avoids: "d \<notin> insert w (set p)"
        have low_exists: "\<exists>x\<in>set (p @ [w]). x < d"
          using path_start_mem[OF path] positive by auto
        from split_list_last_prop[OF low_exists] obtain ps a qs where
          split: "p @ [w] = ps @ a # qs" and low: "a < d"
          and no_low: "\<forall>x\<in>set qs. \<not> x < d" by blast
        have high: "\<forall>x\<in>set qs. d \<le> x" using no_low by auto
        obtain xs where qs: "qs = xs @ [w]"
          using split low dw by (cases qs rule: rev_cases) auto
        have suffix: "path E a (a # xs) w"
          using path_split_at(2)[OF path split] by (simp add: qs)
        have ab: "a < n" using low dw wb by arith
        have start: "a \<in> reachable" using ab numbers by simp
        have order: "the (discovered s x) < the (discovered s y)"
          if "x \<in> reachable" "y \<in> reachable" "x < y" for x y
          using that time_order numbers by auto
        from first_ancestor_semi_path[OF final_run final_complete order start suffix]
        obtain ls u rs where cut: "xs @ [w] = ls @ u # rs" and tree: "(u,w) \<in> ancestor"
          and semi_path: "semi_path E a u" by blast
        have member: "u \<in> set qs" using qs cut by auto
        have upath: "u \<in> insert w (set p)"
          using member arg_cong[OF split, of set] by auto
        have lower_u: "d \<le> u" by (rule bspec[OF high member])
        have unequal: "d \<noteq> u" using avoids upath by auto
        have du: "d < u" using lower_u unequal by arith
        have ub: "u < n"
        proof -
          have "(0,u) \<in> E\<^sup>*" using path_nodes_reachable[OF path] upath by auto
          then have "u \<in> reachable" by (simp add: roots)
          then show ?thesis by (simp add: numbers)
        qed
        have candidate: "a \<in> semi_candidates E n u"
          using ab semi_path by (simp add: semi_candidates_def)
        have "semi u \<le> a" by (rule semidominator_minimal[OF candidate])
        moreover have "d \<le> semi u" using lower ub du tree by blast
        ultimately show False using low by arith
      qed
    qed
  qed
qed

lemma semidominator_immediate:
  assumes wb: "w < n" and less: "semi w < w"
    and lower: "\<And>u. u < n \<Longrightarrow> semi w < u \<Longrightarrow> (u,w) \<in> ancestor \<Longrightarrow> semi w \<le> semi u"
  shows "is_idom (semi w) w"
proof -
  have dom: "dominates (semi w) w"
    using dominator_semidominator_criterion[OF less_imp_le[OF less] wb] lower by blast
  have maximal: "dominates d (semi w)" if strict: "dominates d w" "d \<noteq> w" for d
  proof -
    have dw: "d < w" using dominates_preorder[OF strict(1)] strict(2) by simp
    show ?thesis by (rule strict_dominator_semidominator[OF strict(1) dw wb])
  qed
  show ?thesis unfolding is_idom_iff using dom less maximal by auto
qed

lemma ordered_ancestors:
  assumes xw: "(x,w) \<in> ancestor" and uw: "(u,w) \<in> ancestor"
    and less: "x < u" and xb: "x < n" and ub: "u < n"
  shows "(x,u) \<in> ancestor"
proof (cases "u = w")
  case True with xw show ?thesis by simp
next
  case False
  have xne: "x \<noteq> w"
  proof
    assume "x = w"
    then have "u \<le> x" using ancestor_order[OF uw ub] xb by simp
    then show False using less by arith
  qed
  have xp: "(x,w) \<in> (tree_edges s)\<^sup>+" using xw xne by (auto dest: rtranclD)
  have up: "(u,w) \<in> (tree_edges s)\<^sup>+" using uw False by (auto dest: rtranclD)
  have time: "the (discovered s x) < the (discovered s u)"
    using time_order[OF xb ub] less by simp
  have "(x,u) \<in> (tree_edges s)\<^sup>+" by (rule inv.tree_subpath[OF xp up time])
  then show ?thesis by (rule trancl_into_rtrancl)
qed

lemma minimum_semidominator_idoms:
  assumes wb: "w < n" and less: "semi w < w" and ub: "u < n"
    and below: "semi w < u" and tree: "(u,w) \<in> ancestor"
    and minimum: "\<And>x. x < n \<Longrightarrow> semi w < x \<Longrightarrow> (x,w) \<in> ancestor \<Longrightarrow> semi u \<le> semi x"
  shows "is_idom d w \<longleftrightarrow> is_idom d u"
proof -
  have min_le: "semi u \<le> semi w" by (rule minimum[OF wb less]) simp
  have same_strict: "(dominates c w \<and> c \<noteq> w) \<longleftrightarrow> (dominates c u \<and> c \<noteq> u)" for c
  proof
    assume strict: "dominates c w \<and> c \<noteq> w"
    then have dom: "dominates c w" by simp
    have cw: "c < w" using dominates_preorder[OF dom] strict by simp
    have ca: "c \<le> semi w" by (rule strict_dominator_le_semi[OF dom cw wb])
    have cu: "c < u" using ca below by arith
    have "dominates c u" by (rule dominates_along_ancestor[OF dom tree cu ub wb])
    then show "dominates c u \<and> c \<noteq> u" using cu by simp
  next
    assume strict: "dominates c u \<and> c \<noteq> u"
    then have dom: "dominates c u" by simp
    have cu: "c < u" using dominates_preorder[OF dom] strict by simp
    have cb: "c \<le> semi u" by (rule strict_dominator_le_semi[OF dom cu ub])
    have ca: "c \<le> semi w" using cb min_le by arith
    have cw: "c < w" using ca less by arith
    have lower_u: "\<forall>x<n. c < x \<longrightarrow> (x,u) \<in> ancestor \<longrightarrow> c \<le> semi x"
      using dominator_semidominator_criterion[OF less_imp_le[OF cu] ub] dom by blast
    have lower_w: "c \<le> semi x" if xb: "x < n" and cx: "c < x" and xw: "(x,w) \<in> ancestor" for x
    proof (cases "u \<le> x")
      case True
      have ax: "semi w < x" using below True by arith
      have "semi u \<le> semi x" by (rule minimum[OF xb ax xw])
      with cb show ?thesis by arith
    next
      case False
      have xu: "x < u" using False by simp
      have "(x,u) \<in> ancestor" by (rule ordered_ancestors[OF xw tree xu xb ub])
      with lower_u xb cx show ?thesis by blast
    qed
    have "dominates c w"
      using dominator_semidominator_criterion[OF less_imp_le[OF cw] wb] lower_w by blast
    then show "dominates c w \<and> c \<noteq> w" using cw by simp
  qed
  have "is_idom d w \<longleftrightarrow> (dominates d w \<and> d \<noteq> w) \<and>
      (\<forall>x. (dominates x w \<and> x \<noteq> w) \<longrightarrow> dominates x d)"
    by (auto simp: is_idom_iff)
  also have "\<dots> \<longleftrightarrow> (dominates d u \<and> d \<noteq> u) \<and>
      (\<forall>x. (dominates x u \<and> x \<noteq> u) \<longrightarrow> dominates x d)"
    by (simp only: same_strict)
  also have "\<dots> \<longleftrightarrow> is_idom d u" by (auto simp: is_idom_iff)
  finally show ?thesis .
qed

lemma correction_precedes_target:
  assumes "(u,w) \<in> ancestor" "u < n" "w < n" "semi u < semi w"
  shows "u < w"
  using ancestor_order[OF assms(1-3)] assms(4) by (cases "u = w") auto

end

end
