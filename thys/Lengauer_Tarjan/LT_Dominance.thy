theory LT_Dominance
  imports "CAVA_Automata.Digraph" "Formal_SSA.Graph_path"
begin

section \<open>Dominance in rooted graphs\<close>

text \<open>Graphs are graph records of the CAVA automata library
  \<^cite>\<open>"CAVA_Automata-AFP"\<close> and paths are its relation paths. Dominance and
  immediate dominators are the notions of the verified SSA construction
  \<^cite>\<open>"Formal_SSA-AFP"\<close>. Its entry graphs have no edge into the entry
  and no unreachable node. A flowgraph in the sense of Lengauer and Tarjan
  \<^cite>\<open>LT1979\<close> may have both, so the interpretation below uses the
  reachable part of the graph without the edges into the root.
  Theorem @{text dominates_iff} shows that this changes nothing: the SSA
  notion is dominance with respect to all paths of the original graph.\<close>

subsection \<open>Two facts about relation paths\<close>

lemma path_start_mem: "path E u p v \<Longrightarrow> u \<in> insert v (set p)"
  by (cases p) (auto simp: path_cons_conv)

lemma path_first: "path E u p v \<Longrightarrow> hd (p @ [v]) = u"
  by (cases p) (auto simp: path_cons_conv)

lemma path_split_at:
  assumes "path E a p v" "p @ [v] = ps @ u # qs"
  shows "path E a ps u" "path E u (butlast (u # qs)) v"
proof -
  have "path E a ps u \<and> path E u (butlast (u # qs)) v"
  proof (cases qs rule: rev_cases)
    case Nil
    with assms show ?thesis by simp
  next
    case (snoc qs' y)
    with assms(2) have p: "p = ps @ u # qs'" by simp
    from assms(1) obtain z where "path E a ps z" "path E z (u # qs') v"
      unfolding p by (rule path_unconc)
    then show ?thesis using snoc by (auto simp: path_cons_conv)
  qed
  then show "path E a ps u" "path E u (butlast (u # qs)) v" by simp_all
qed

lemma path_vertex_split:
  assumes path: "path E u p v" and member: "x \<in> insert v (set p)"
  obtains p1 p2 where "path E u p1 x" "path E x p2 v"
    "set p1 \<subseteq> set p" "set p2 \<subseteq> set p"
proof (cases "x \<in> set p")
  case True
  then obtain p1 p2 where split: "p = p1 @ x # p2" by (auto simp: in_set_conv_decomp)
  from path_split_at[of E u p v p1 x "p2 @ [v]"] path split
  have "path E u p1 x" "path E x (x # p2) v" by (simp_all add: butlast_append)
  then show ?thesis using split by (intro that[of p1 "x # p2"]) auto
next
  case False
  with member have "x = v" by simp
  with path show ?thesis by (intro that[of p "[]"]) auto
qed

subsection \<open>Flowgraphs\<close>

locale flowgraph = Digraph.graph G
  for G :: "('v::linorder, 'more) graph_rec_scheme" +
  fixes r :: 'v
  assumes root: "V0 = {r}"
    and finite_reachable [simp, intro!]: "finite reachable"
begin

lemma root_reachable [simp, intro!]: "r \<in> reachable"
  by (simp add: root)

lemma reachable_step: "u \<in> reachable \<Longrightarrow> (u,v) \<in> E \<Longrightarrow> v \<in> reachable"
  by (rule rtrancl_image_advance)

lemma reachable_path: "v \<in> reachable \<longleftrightarrow> (\<exists>p. path E r p v)"
  by (auto simp: root dest: path_is_rtrancl elim: rtrancl_is_path)

sublocale fb_graph G
proof
  show "finite V0" by (simp add: root)
  fix v assume "v \<in> reachable"
  then have "succ v \<subseteq> reachable" by (auto intro: reachable_step)
  then show "finite (succ v)" by (rule finite_subset) simp
qed

subsection \<open>Removing the edges into the root\<close>

definition entry_edges :: "'v digraph" where
  "entry_edges = {(u,v) \<in> E. u \<in> reachable \<and> v \<noteq> r}"

lemma entry_edges_subset: "entry_edges \<subseteq> E"
  by (auto simp: entry_edges_def)

lemma entry_edge_closed:
  "(u,v) \<in> entry_edges \<Longrightarrow> u \<in> reachable \<and> v \<in> reachable"
  by (auto simp: entry_edges_def intro: reachable_step)

lemma entry_path_original: "path entry_edges u p v \<Longrightarrow> path E u p v"
  by (rule path_mono[OF entry_edges_subset])

lemma entry_path_normalize:
  assumes "path E u p v" "u \<in> reachable" "r \<notin> set (tl (p @ [v]))"
  shows "path entry_edges u p v"
  using assms
proof (induction rule: path.induct)
  case (path0 u)
  show ?case by simp
next
  case (path_prepend u v l w)
  have fresh: "r \<notin> set (l @ [w])" using path_prepend.prems(2) by simp
  have "v \<in> set (l @ [w])"
    using path_start_mem[OF path_prepend.hyps(2)] by simp
  with fresh have ne: "v \<noteq> r" by auto
  have vr: "v \<in> reachable"
    by (rule reachable_step[OF path_prepend.prems(1) path_prepend.hyps(1)])
  have tail: "r \<notin> set (tl (l @ [w]))" using fresh by (auto dest: in_set_tlD)
  have edge: "(u,v) \<in> entry_edges"
    using path_prepend.hyps(1) path_prepend.prems(1) ne by (simp add: entry_edges_def)
  show ?case by (rule path.path_prepend[OF edge path_prepend.IH[OF vr tail]])
qed

text \<open>A path from the root is cut at its last visit of the root.\<close>

lemma root_path_normalize:
  assumes path: "path E r p v"
  obtains q where "path entry_edges r q v" "set q \<subseteq> set p"
proof (cases "v = r")
  case True
  show ?thesis by (rule that[of "[]"]) (simp_all add: True)
next
  case False
  have member: "r \<in> set p" using path_start_mem[OF path] False by auto
  from split_list_last[OF member] obtain ps qs where
    split: "p = ps @ r # qs" and fresh: "r \<notin> set qs" by blast
  have suffix: "path E r (r # qs) v"
    using path_split_at(2)[of E r p v ps r "qs @ [v]"] path split
    by (simp add: butlast_append)
  have "path entry_edges r (r # qs) v"
    by (rule entry_path_normalize[OF suffix]) (use fresh False in auto)
  then show ?thesis by (rule that) (use split in auto)
qed

subsection \<open>The SSA entry graph\<close>

definition entry_vertices :: "'v list" where
  "entry_vertices = sorted_list_of_set reachable"

definition entry_predecessors :: "'v \<Rightarrow> ('v \<times> unit) list" where
  "entry_predecessors v =
    map (\<lambda>u. (u, ())) (filter (\<lambda>u. (u,v) \<in> entry_edges) entry_vertices)"

abbreviation entry_triples :: "('v \<times> unit \<times> 'v) set" where
  "entry_triples \<equiv> {(u,(),v) |u v. (u,v) \<in> entry_edges}"

lemma entry_vertices_set [simp]: "set entry_vertices = reachable"
  by (simp add: entry_vertices_def)

lemma entry_vertices_distinct [simp]: "distinct entry_vertices"
  by (simp add: entry_vertices_def)

sublocale ssa_path: graph_path_base "\<lambda>_::unit. entry_triples"
    "\<lambda>_. entry_vertices" "\<lambda>_. True" "\<lambda>_ v. entry_predecessors v" .

lemma ssa_predecessors [simp]:
  "u \<in> set (ssa_path.predecessors () v) \<longleftrightarrow> (u,v) \<in> entry_edges"
  unfolding ssa_path.predecessors_def ssa_path.inEdges_def
  by (auto simp: entry_predecessors_def dest: entry_edge_closed)

lemma ssa_path_original:
  assumes "ssa_path.path () p"
  shows "p \<noteq> [] \<and> path entry_edges (hd p) (butlast p) (last p) \<and> set p \<subseteq> reachable"
  using assms
proof (induction rule: ssa_path.path.induct)
  case (empty_path n)
  then show ?case by simp
next
  case (Cons_path ns u)
  then have "(u, hd ns) \<in> entry_edges" by simp
  with Cons_path.IH show ?case
    by (auto intro: path_prepend dest: entry_edge_closed)
qed

lemma ssa_path_complete:
  assumes "path entry_edges u p v" "u \<in> reachable"
  shows "ssa_path.path () (p @ [v])"
  using assms
proof (induction rule: path.induct)
  case (path0 u)
  then show ?case by (simp add: ssa_path.empty_path)
next
  case (path_prepend u v l w)
  have vr: "v \<in> reachable" using entry_edge_closed[OF path_prepend.hyps(1)] by blast
  have tail: "ssa_path.path () (l @ [w])" by (rule path_prepend.IH[OF vr])
  have "hd (l @ [w]) = v" by (rule path_first[OF path_prepend.hyps(2)])
  then have "u \<in> set (ssa_path.predecessors () (hd (l @ [w])))"
    using path_prepend.hyps(1) by simp
  from ssa_path.Cons_path[OF tail this] show ?case by simp
qed

lemma ssa_path_iff:
  "ssa_path.path2 () u p v \<longleftrightarrow>
    u \<in> reachable \<and> (\<exists>q. p = q @ [v] \<and> path entry_edges u q v)"
proof
  assume "ssa_path.path2 () u p v"
  then have "ssa_path.path () p" and u: "u = hd p" and v: "v = last p"
    by (simp_all add: ssa_path.path2_def)
  from ssa_path_original[OF this(1)] u v
  show "u \<in> reachable \<and> (\<exists>q. p = q @ [v] \<and> path entry_edges u q v)"
    by (intro conjI exI[of _ "butlast p"]) auto
next
  assume "u \<in> reachable \<and> (\<exists>q. p = q @ [v] \<and> path entry_edges u q v)"
  then obtain q where ur: "u \<in> reachable" and p: "p = q @ [v]"
    and path: "path entry_edges u q v" by blast
  show "ssa_path.path2 () u p v"
    unfolding ssa_path.path2_def p
    using ssa_path_complete[OF path ur] path_first[OF path] by simp
qed

lemma entry_triples_finite: "finite entry_triples"
proof (rule finite_subset)
  show "entry_triples \<subseteq> (\<lambda>(u,v). (u,(),v)) ` (reachable \<times> reachable)"
    by (auto dest: entry_edge_closed)
  show "finite ((\<lambda>(u,v). (u,(),v)) ` (reachable \<times> reachable))" by simp
qed

lemma entry_predecessors_distinct: "distinct (entry_predecessors v)"
  by (simp add: entry_predecessors_def distinct_map inj_on_def)

lemma entry_predecessors_set:
  "set (entry_predecessors v) = pred \<lparr>nodes = reachable, edges = entry_triples\<rparr> v"
  unfolding entry_predecessors_def pred_def by (auto dest: entry_edge_closed)

sublocale ssa_graph: graph_path "\<lambda>_::unit. entry_triples"
    "\<lambda>_. entry_vertices" "\<lambda>_. True" "\<lambda>_ v. entry_predecessors v"
  apply unfold_locales
       apply (simp_all add: entry_triples_finite)
     apply (force dest: entry_edge_closed)
    apply (force dest: entry_edge_closed)
   apply (subst entry_vertices_set[symmetric])
   apply (rule set_iterator_foldri_correct[OF entry_vertices_distinct])
  apply (subst entry_predecessors_set[symmetric])
  apply (rule set_iterator_foldri_correct[OF entry_predecessors_distinct])
  done

sublocale ssa: graph_Entry "\<lambda>_::unit. entry_triples"
    "\<lambda>_. entry_vertices" "\<lambda>_. True" "\<lambda>_ v. entry_predecessors v" "\<lambda>_. r"
proof (unfold_locales)
  fix g :: unit
  show "r \<in> set entry_vertices" by simp
  show "True \<Longrightarrow> ssa_path.inEdges g r = []"
    unfolding ssa_path.inEdges_def by (simp add: entry_predecessors_def entry_edges_def)
  fix v assume "v \<in> set entry_vertices" "True"
  then obtain p where "path E r p v" by (auto simp: reachable_path)
  then obtain q where "path entry_edges r q v" by (rule root_path_normalize)
  then show "\<exists>p. ssa_path.path2 g r p v" using ssa_path_iff by (cases g) auto
qed

subsection \<open>Dominance\<close>

abbreviation dominates :: "'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "dominates \<equiv> ssa.dominates ()"

abbreviation is_idom :: "'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "is_idom d v \<equiv> ssa.isIdom () v d"

text \<open>The SSA notion, read on the paths of the unmodified graph: a vertex
  dominates a reachable vertex if it lies on every path from the root.
  Unreachable vertices have no dominators.\<close>

theorem dominates_iff:
  "dominates d v \<longleftrightarrow> v \<in> reachable \<and> (\<forall>p. path E r p v \<longrightarrow> d \<in> insert v (set p))"
proof -
  have entry: "dominates d v \<longleftrightarrow>
      v \<in> reachable \<and> (\<forall>q. path entry_edges r q v \<longrightarrow> d \<in> insert v (set q))"
    unfolding ssa.dominates_def by (auto simp: ssa_path_iff)
  show ?thesis
  proof
    assume dom: "dominates d v"
    show "v \<in> reachable \<and> (\<forall>p. path E r p v \<longrightarrow> d \<in> insert v (set p))"
    proof (intro conjI allI impI)
      show "v \<in> reachable" using dom entry by blast
      fix p assume "path E r p v"
      then obtain q where "path entry_edges r q v" "set q \<subseteq> set p"
        by (rule root_path_normalize)
      with dom entry show "d \<in> insert v (set p)" by blast
    qed
  next
    assume "v \<in> reachable \<and> (\<forall>p. path E r p v \<longrightarrow> d \<in> insert v (set p))"
    then show "dominates d v" unfolding entry by (blast dest: entry_path_original)
  qed
qed

lemma dominated_reachable: "dominates d v \<Longrightarrow> v \<in> reachable"
  by (simp add: dominates_iff)

lemma dominator_reachable:
  assumes "dominates d v"
  shows "d \<in> reachable"
proof -
  from assms obtain p where path: "path E r p v"
    by (auto simp: dominates_iff reachable_path)
  with assms have "d \<in> insert v (set p)" by (simp add: dominates_iff)
  with path_nodes_reachable[OF path] show ?thesis by (auto simp: root)
qed

lemma dominates_refl: "dominates v v \<longleftrightarrow> v \<in> reachable"
  by (simp add: dominates_iff)

lemma root_dominates: "dominates r v \<longleftrightarrow> v \<in> reachable"
  by (auto simp: dominates_iff dest: path_start_mem)

lemma dominates_root [simp]: "dominates d r \<longleftrightarrow> d = r"
proof
  assume "dominates d r"
  then have "path E r [] r \<longrightarrow> d \<in> insert r (set [])" unfolding dominates_iff by blast
  then show "d = r" by simp
next
  assume "d = r"
  then show "dominates d r" by (simp add: root_dominates)
qed

lemma dominates_trans: "dominates a b \<Longrightarrow> dominates b c \<Longrightarrow> dominates a c"
  using ssa.dominates_trans[of "()" a b c] by simp

lemma dominates_antisym: "dominates u v \<Longrightarrow> dominates v u \<Longrightarrow> u = v"
  using ssa.dominates_antisymm[of "()" u v] by simp

lemma dominators_linear:
  assumes "dominates u w" "dominates v w"
  shows "dominates u v \<or> dominates v u"
  using ssa.dominates_antitrans[of "()" u w v] assms by auto

lemma is_idom_iff:
  "is_idom d v \<longleftrightarrow> dominates d v \<and> d \<noteq> v \<and>
    (\<forall>x. dominates x v \<and> x \<noteq> v \<longrightarrow> dominates x d)"
  unfolding ssa.isIdom_def by (auto dest: dominator_reachable)

lemma no_root_idom [simp]: "\<not> is_idom d r"
  by (auto simp: is_idom_iff)

lemma idom_exists_unique:
  assumes "v \<in> reachable" "v \<noteq> r"
  shows "\<exists>!d. is_idom d v"
  using ssa.idom_ex[where g="()" and n=v] assms by simp

text \<open>Dominance is inherited backwards along a path that avoids the
  dominator and the root after its first vertex.\<close>

lemma dominates_along_path:
  assumes dom: "dominates d v" and path: "path E u p v"
    and start: "u \<in> reachable" and fresh: "r \<notin> set (tl (p @ [v]))"
    and avoids: "d \<notin> set (tl (p @ [v]))"
  shows "dominates d u"
proof -
  have "path entry_edges u p v" by (rule entry_path_normalize[OF path start fresh])
  then have "ssa_path.path2 () u (p @ [v]) v" using start by (simp add: ssa_path_iff)
  from ssa.dominates_extend[OF dom this avoids] show ?thesis .
qed

subsection \<open>Dominance is ancestry in the immediate-dominator tree\<close>

text \<open>The premise is correctness of a candidate parent map. The proof
  follows parent links along the shortest-path measure of the SSA entry.\<close>

lemma idom_distance_decreases:
  assumes "is_idom u v"
  shows "ssa.shortestPath () u < ssa.shortestPath () v"
  using ssa.strict_dom_shortestPath_order[where g="()" and n=u and m=v] assms
  by (auto simp: is_idom_iff dest: dominated_reachable)

theorem dominates_iff_idom_ancestry:
  fixes parent :: "'v \<Rightarrow> 'v option"
  assumes correct: "\<And>v. v \<in> reachable \<Longrightarrow> v \<noteq> r \<Longrightarrow>
      \<exists>u. parent v = Some u \<and> is_idom u v"
  shows "dominates d v \<longleftrightarrow> v \<in> reachable \<and>
    (d,v) \<in> {(u,v). v \<in> reachable - {r} \<and> parent v = Some u}\<^sup>*"
proof -
  let ?T = "{(u,v). v \<in> reachable - {r} \<and> parent v = Some u}"
  have edge_sound: "dominates u v" if "(u,v) \<in> ?T" for u v
    using correct[of v] that by (auto simp: is_idom_iff)
  have complete: "(d,v) \<in> ?T\<^sup>*" if "v \<in> reachable" "dominates d v" for v
    using that
  proof (induction v rule: measure_induct_rule[where f="\<lambda>v. ssa.shortestPath () v"])
    case (less v)
    show ?case
    proof (cases "d = v")
      case True then show ?thesis by simp
    next
      case False
      have ne: "v \<noteq> r" using less.prems(2) False by auto
      from correct[OF less.prems(1) ne] obtain u where par: "parent v = Some u"
        and idom: "is_idom u v" by blast
      have ur: "u \<in> reachable"
        using idom by (auto simp: is_idom_iff dest: dominator_reachable)
      have du: "dominates d u" using idom less.prems(2) False by (auto simp: is_idom_iff)
      have "(d,u) \<in> ?T\<^sup>*" by (rule less.IH[OF idom_distance_decreases[OF idom] ur du])
      moreover have "(u,v) \<in> ?T" using less.prems(1) ne par by simp
      ultimately show ?thesis by (rule rtrancl_into_rtrancl)
    qed
  qed
  have sound: "dominates d v" if "(d,v) \<in> ?T\<^sup>*" "v \<in> reachable" for v
    using that
  proof (induction rule: rtrancl_induct)
    case base
    then show ?case by (simp add: dominates_refl)
  next
    case (step u v)
    have uv: "dominates u v" by (rule edge_sound[OF step.hyps(2)])
    from step.IH[OF dominator_reachable[OF uv]] uv show ?case by (rule dominates_trans)
  qed
  show ?thesis using complete sound dominated_reachable by blast
qed

end

subsection \<open>Renaming vertices\<close>

text \<open>Dominance is invariant under an injective renaming of the reachable
  vertices. The algorithm uses this for the passage from the input graph to
  the graph of depth-first numbers.\<close>

locale flowgraph_renaming = flowgraph G r
  for G :: "('v::linorder, 'more) graph_rec_scheme" and r :: 'v +
  fixes f :: "'v \<Rightarrow> 'w::linorder" and G' :: "('w, 'more') graph_rec_scheme"
  assumes inj: "inj_on f reachable"
    and renamed_edges: "g_E G' = {(f u, f v) |u v. (u,v) \<in> E \<and> u \<in> reachable}"
    and renamed_flowgraph: "flowgraph G' (f r)"
begin

sublocale ren: flowgraph G' "f r"
  by (rule renamed_flowgraph)

lemma renamed_path:
  assumes "path E u p v" "u \<in> reachable"
  shows "path ren.E (f u) (map f p) (f v)"
  using assms
proof (induction rule: path.induct)
  case (path0 u)
  show ?case by simp
next
  case (path_prepend u v l w)
  have "(f u, f v) \<in> ren.E" using path_prepend.hyps(1) path_prepend.prems
    unfolding renamed_edges by blast
  moreover have "v \<in> reachable"
    by (rule reachable_step[OF path_prepend.prems path_prepend.hyps(1)])
  ultimately show ?case using path_prepend.IH by (simp add: path_cons_conv) blast
qed

lemma original_path:
  assumes "path ren.E (f u) q w" "u \<in> reachable"
  shows "\<exists>p v. q = map f p \<and> w = f v \<and> path E u p v"
  using assms
proof (induction q arbitrary: u)
  case Nil
  then show ?case by (intro exI[of _ "[]"] exI[of _ u]) simp
next
  case (Cons a q)
  from Cons.prems(1) obtain y where a: "a = f u" and edge: "(f u, y) \<in> ren.E"
    and rest: "path ren.E y q w" by (auto simp: path_cons_conv)
  from edge have "\<exists>x b. f u = f x \<and> y = f b \<and> (x,b) \<in> E \<and> x \<in> reachable"
    unfolding renamed_edges by simp
  then obtain x b where x: "f u = f x" and y: "y = f b" and xb: "(x,b) \<in> E"
    and xr: "x \<in> reachable" by blast
  have xu: "x = u" using x xr Cons.prems(2) by (simp add: inj_on_eq_iff[OF inj])
  have br: "b \<in> reachable" using reachable_step xr xb by blast
  from Cons.IH[OF rest[unfolded y] br] obtain p v where
    "q = map f p" "w = f v" "path E b p v" by blast
  then show ?case using a xb xu
    by (intro exI[of _ "u # p"] exI[of _ v]) (simp add: path_cons_conv, blast)
qed

lemma renamed_reachable: "ren.reachable = f ` reachable"
proof (intro set_eqI iffI)
  fix w assume "w \<in> ren.reachable"
  then obtain q where "path ren.E (f r) q w" by (auto simp: ren.reachable_path)
  from original_path[OF this root_reachable] obtain p v where
    "w = f v" "path E r p v" by blast
  then show "w \<in> f ` reachable" using reachable_path by blast
next
  fix w assume "w \<in> f ` reachable"
  then obtain v where w: "w = f v" and "v \<in> reachable" by blast
  then obtain p where "path E r p v" using reachable_path by blast
  from renamed_path[OF this root_reachable] show "w \<in> ren.reachable"
    unfolding w using ren.reachable_path by blast
qed

lemma dominates_renamed:
  assumes d: "d \<in> reachable" and v: "v \<in> reachable"
  shows "ren.dominates (f d) (f v) \<longleftrightarrow> dominates d v"
proof
  assume dom: "ren.dominates (f d) (f v)"
  show "dominates d v"
  proof (unfold dominates_iff, intro conjI allI impI)
    show "v \<in> reachable" by (rule v)
    fix p assume path: "path E r p v"
    have nodes: "insert v (set p) \<subseteq> reachable"
      using path_nodes_reachable[OF path] root_reachable
      by (auto intro: rtrancl_image_advance_rtrancl)
    from renamed_path[OF path root_reachable] dom
    have "f d \<in> f ` insert v (set p)" unfolding ren.dominates_iff by auto
    then obtain x where x: "x \<in> insert v (set p)" and fx: "f x = f d" by force
    have "x \<in> reachable" using nodes x by blast
    then have "x = d" using fx d by (simp add: inj_on_eq_iff[OF inj])
    then show "d \<in> insert v (set p)" using x by simp
  qed
next
  assume dom: "dominates d v"
  show "ren.dominates (f d) (f v)"
  proof (unfold ren.dominates_iff, intro conjI allI impI)
    show "f v \<in> ren.reachable" using v by (simp add: renamed_reachable)
    fix q assume "path ren.E (f r) q (f v)"
    from original_path[OF this root_reachable] obtain p x where
      q: "q = map f p" and x: "f v = f x" and path: "path E r p x" by blast
    have "x \<in> reachable" using path reachable_path by blast
    then have "x = v" using x v by (simp add: inj_on_eq_iff[OF inj])
    then have "d \<in> insert v (set p)" using dom path unfolding dominates_iff by blast
    then show "f d \<in> insert (f v) (set q)" unfolding q by auto
  qed
qed

lemma is_idom_renamed:
  assumes d: "d \<in> reachable" and v: "v \<in> reachable"
  shows "ren.is_idom (f d) (f v) \<longleftrightarrow> is_idom d v"
proof
  assume idom: "ren.is_idom (f d) (f v)"
  show "is_idom d v"
  proof (unfold is_idom_iff, intro conjI allI impI)
    show "dominates d v" using idom dominates_renamed[OF d v] by (simp add: ren.is_idom_iff)
    show "d \<noteq> v" using idom by (auto simp: ren.is_idom_iff)
    fix x assume x: "dominates x v \<and> x \<noteq> v"
    then have xr: "x \<in> reachable" by (blast dest: dominator_reachable)
    have "f x \<noteq> f v" using x xr v by (simp add: inj_on_eq_iff[OF inj])
    moreover have "ren.dominates (f x) (f v)" using x dominates_renamed[OF xr v] by simp
    ultimately have "ren.dominates (f x) (f d)" using idom by (simp add: ren.is_idom_iff)
    then show "dominates x d" by (simp add: dominates_renamed[OF xr d])
  qed
next
  assume idom: "is_idom d v"
  show "ren.is_idom (f d) (f v)"
  proof (unfold ren.is_idom_iff, intro conjI allI impI)
    show "ren.dominates (f d) (f v)"
      using idom dominates_renamed[OF d v] by (simp add: is_idom_iff)
    show "f d \<noteq> f v" using idom d v by (simp add: is_idom_iff inj_on_eq_iff[OF inj])
    fix y assume y: "ren.dominates y (f v) \<and> y \<noteq> f v"
    then have "y \<in> ren.reachable" by (blast dest: ren.dominator_reachable)
    then obtain x where yx: "y = f x" and xr: "x \<in> reachable"
      by (auto simp: renamed_reachable)
    have "dominates x v" "x \<noteq> v" using y dominates_renamed[OF xr v] by (auto simp: yx)
    then have "dominates x d" using idom by (simp add: is_idom_iff)
    then show "ren.dominates y (f d)" by (simp add: yx dominates_renamed[OF xr d])
  qed
qed

end

end
