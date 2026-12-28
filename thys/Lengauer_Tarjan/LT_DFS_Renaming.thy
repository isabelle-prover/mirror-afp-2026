theory LT_DFS_Renaming
  imports "DFS_Framework.Param_DFS"
begin

section \<open>Renaming the vertices of a depth-first search\<close>

text \<open>The Lengauer--Tarjan algorithm identifies every reachable vertex with
  its depth-first number. We therefore need to regard a run of the
  parameterized DFS of the DFS framework \<^cite>\<open>"DFS_Framework-AFP"\<close> on
  the input graph as a run on the graph of depth-first numbers. This theory
  provides the general fact behind that step: an injective renaming of the
  reachable vertices maps every reachable state of a parameterized DFS to a
  reachable state of the plain DFS on the renamed graph. The proof is a
  simulation of the five DFS operations and uses the framework's own
  invariant rule.\<close>

locale DFS_renaming = param_DFS G param
  for G :: "('v, 'more) graph_rec_scheme" and param :: "('v, 'es) parameterization" +
  fixes f :: "'v \<Rightarrow> 'w" and G' :: "('w, 'more') graph_rec_scheme"
  assumes inj: "inj_on f reachable"
    and renamed_roots: "g_V0 G' = f ` V0"
    and renamed_succs: "\<And>v. v \<in> reachable \<Longrightarrow> g_E G' `` {f v} = f ` (E `` {v})"
    and renamed_fb: "fb_graph G'"
begin

abbreviation (input) plain :: "('w, unit) parameterization" where
  "plain \<equiv> dflt_parametrization state.more (RETURN ())"

sublocale ren: DFS G' plain
  by (intro DFS.intro param_DFS.intro DFS_axioms.intro renamed_fb) simp_all

definition ren_map :: "('v \<rightharpoonup> nat) \<Rightarrow> ('w \<rightharpoonup> nat)" where
  "ren_map m w = (if w \<in> f ` reachable then m (the_inv_into reachable f w) else None)"

definition ren :: "('v, 'es) state_scheme \<Rightarrow> 'w state" where
  "ren s = \<lparr>counter = counter s,
    discovered = ren_map (discovered s),
    finished = ren_map (finished s),
    pending = map_prod f f ` pending s,
    stack = map f (stack s),
    tree_edges = map_prod f f ` tree_edges s,
    back_edges = map_prod f f ` back_edges s,
    cross_edges = map_prod f f ` cross_edges s\<rparr>"

lemma ren_simps [simp]:
  "counter (ren s) = counter s"
  "discovered (ren s) = ren_map (discovered s)"
  "finished (ren s) = ren_map (finished s)"
  "pending (ren s) = map_prod f f ` pending s"
  "stack (ren s) = map f (stack s)"
  "tree_edges (ren s) = map_prod f f ` tree_edges s"
  "back_edges (ren s) = map_prod f f ` back_edges s"
  "cross_edges (ren s) = map_prod f f ` cross_edges s"
  by (simp_all add: ren_def)

lemma ren_more [simp]: "ren (s\<lparr>state.more := x\<rparr>) = ren s"
  by (simp add: ren_def)

lemma unit_more [simp]: "(x :: 'w state)\<lparr>state.more := ()\<rparr> = x"
  by (cases x) simp

lemma inv_f [simp]: "v \<in> reachable \<Longrightarrow> the_inv_into reachable f (f v) = v"
  by (rule the_inv_into_f_f[OF inj])

lemma ren_map_apply [simp]: "v \<in> reachable \<Longrightarrow> ren_map m (f v) = m v"
  by (simp add: ren_map_def)

lemma ren_map_empty [simp]: "ren_map Map.empty = Map.empty"
  by (rule ext) (simp add: ren_map_def)

lemma ren_map_upd:
  assumes v: "v \<in> reachable"
  shows "ren_map (m(v \<mapsto> c)) = (ren_map m)(f v \<mapsto> c)"
proof (rule ext)
  fix w
  show "ren_map (m(v \<mapsto> c)) w = ((ren_map m)(f v \<mapsto> c)) w"
  proof (cases "w \<in> f ` reachable")
    case False
    then have "w \<noteq> f v" using v by blast
    then show ?thesis using False by (simp add: ren_map_def)
  next
    case True
    then obtain x where x: "x \<in> reachable" and w: "w = f x" by blast
    show ?thesis using x v by (simp add: w inj_on_eq_iff[OF inj])
  qed
qed

lemma ren_map_dom [simp]:
  "v \<in> reachable \<Longrightarrow> f v \<in> dom (ren_map m) \<longleftrightarrow> v \<in> dom m"
  by (simp add: domIff)

lemma ren_map_dom_eq: "dom (ren_map m) = f ` (dom m \<inter> reachable)"
proof (intro set_eqI iffI)
  fix w assume "w \<in> dom (ren_map m)"
  then have "w \<in> f ` reachable" by (auto simp: ren_map_def domIff split: if_splits)
  then obtain v where v: "v \<in> reachable" and w: "w = f v" by blast
  with \<open>w \<in> dom (ren_map m)\<close> show "w \<in> f ` (dom m \<inter> reachable)" by simp
next
  fix w assume "w \<in> f ` (dom m \<inter> reachable)"
  then obtain v where "v \<in> reachable" "v \<in> dom m" "w = f v" by blast
  then show "w \<in> dom (ren_map m)" by simp
qed

lemma ren_image:
  assumes v: "v \<in> reachable" and P: "P \<subseteq> reachable \<times> reachable"
  shows "(map_prod f f ` P) `` {f v} = f ` (P `` {v})"
proof (intro set_eqI iffI)
  fix w assume "w \<in> (map_prod f f ` P) `` {f v}"
  then obtain a b where ab: "(a,b) \<in> P" and a: "f a = f v" and b: "w = f b" by auto
  have "a \<in> reachable" using ab P by blast
  then have "a = v" using a v by (simp add: inj_on_eq_iff[OF inj])
  then show "w \<in> f ` (P `` {v})" using ab b by blast
next
  fix w assume "w \<in> f ` (P `` {v})"
  then show "w \<in> (map_prod f f ` P) `` {f v}" by force
qed

lemma ren_remove:
  assumes "P \<subseteq> reachable \<times> reachable" "(u,v) \<in> P"
  shows "map_prod f f ` (P - {(u,v)}) = map_prod f f ` P - {(f u, f v)}"
proof -
  have "inj_on (map_prod f f) (reachable \<times> reachable)"
    by (rule map_prod_inj_on[OF inj inj])
  from inj_on_image_set_diff[OF this, of P "{(u,v)}"] assms show ?thesis by auto
qed

lemma ren_star: "map_prod f f ` ({v} \<times> A) = {f v} \<times> f ` A"
  by auto

subsection \<open>The five operations commute with the renaming\<close>

lemma ren_new_root:
  "v0 \<in> reachable \<Longrightarrow> ren (new_root v0 s) = ren.new_root (f v0) (ren s)"
  by (simp add: ren_def new_root_def ren.new_root_def ren_map_upd ren_star renamed_succs)

lemma ren_discover:
  "v \<in> reachable \<Longrightarrow> ren (discover u v s) = ren.discover (f u) (f v) (ren s)"
  by (simp add: ren_def discover_def ren.discover_def ren_map_upd ren_star renamed_succs
      image_Un)

lemma ren_finish:
  "u \<in> reachable \<Longrightarrow> ren (finish u s) = ren.finish (f u) (ren s)"
  by (simp add: ren_def finish_def ren.finish_def ren_map_upd map_tl)

lemma ren_cross_edge: "ren (cross_edge u v s) = ren.cross_edge (f u) (f v) (ren s)"
  by (simp add: ren_def cross_edge_def ren.cross_edge_def)

lemma ren_back_edge: "ren (back_edge u v s) = ren.back_edge (f u) (f v) (ren s)"
  by (simp add: ren_def back_edge_def ren.back_edge_def)

lemma ren_pending_update:
  "ren (s\<lparr>pending := P\<rparr>) = (ren s)\<lparr>pending := map_prod f f ` P\<rparr>"
  by (simp add: ren_def)

lemma ren_empty: "ren (empty_state e) = ren.empty_state ()"
  by (simp add: ren_def empty_state_def ren.empty_state_def)

subsection \<open>Simulation\<close>

lemma ren_cond:
  "ren.cond (ren s) \<longleftrightarrow> (V0 \<subseteq> dom (discovered s) \<longrightarrow> stack s \<noteq> [])"
proof -
  have "f v \<in> dom (ren_map (discovered s)) \<longleftrightarrow> v \<in> dom (discovered s)" if "v \<in> V0" for v
    using that by (intro ren_map_dom) auto
  then have "g_V0 G' \<subseteq> dom (ren_map (discovered s)) \<longleftrightarrow> V0 \<subseteq> dom (discovered s)"
    unfolding renamed_roots by blast
  then show ?thesis by (simp add: ren.cond_alt)
qed

lemma ren_step_nofail: "nofail (ren.step x)"
  unfolding ren.step_def ren.do_defs ren.get_pending_def ren.get_new_root_def
  by (auto simp: refine_pw_simps split: option.split)

lemma ren_stepI:
  assumes "DFS_invar G' plain (ren s)" "cond s" "RETURN y \<le> ren.step (ren s)"
  shows "DFS_invar G' plain y"
proof -
  have "ren.cond (ren s)" using assms(2) by (simp add: ren_cond cond_alt)
  from ren.DFS_invar_step'[OF ren_step_nofail assms(1) this] assms(3)
  show ?thesis by (auto simp: pw_le_iff)
qed

lemma ren_initial: "DFS_invar G' plain (ren.empty_state ())"
  using ren.init_leof_invar by (simp add: ren.init_def pw_leof_iff)

lemmas ren_step_defs = ren.step_def ren.do_defs ren.get_pending_def ren.get_new_root_def
  ren.pred_defs

lemma step_new_root:
  assumes "stack x = []" "v \<in> g_V0 G'" "v \<notin> dom (discovered x)"
  shows "RETURN (ren.new_root v x) \<le> ren.step x"
  unfolding ren_step_defs using assms by (auto simp: pw_le_iff refine_pw_simps)

lemma step_finish:
  assumes "stack x \<noteq> []" "pending x `` {hd (stack x)} = {}"
  shows "RETURN (ren.finish (hd (stack x)) x) \<le> ren.step x"
  unfolding ren_step_defs using assms by (simp add: pw_le_iff refine_pw_simps)

lemma step_cross_edge:
  assumes "stack x \<noteq> []" "(hd (stack x), v) \<in> pending x"
    "v \<in> dom (discovered x)" "v \<in> dom (finished x)"
  shows "RETURN (ren.cross_edge (hd (stack x)) v
    (x\<lparr>pending := pending x - {(hd (stack x), v)}\<rparr>)) \<le> ren.step x"
  unfolding ren_step_defs using assms
  by (auto simp: pw_le_iff refine_pw_simps intro!: exI[of _ v])

lemma step_back_edge:
  assumes "stack x \<noteq> []" "(hd (stack x), v) \<in> pending x"
    "v \<in> dom (discovered x)" "v \<notin> dom (finished x)"
  shows "RETURN (ren.back_edge (hd (stack x)) v
    (x\<lparr>pending := pending x - {(hd (stack x), v)}\<rparr>)) \<le> ren.step x"
  unfolding ren_step_defs using assms
  by (auto simp: pw_le_iff refine_pw_simps intro!: exI[of _ v])

lemma step_discover:
  assumes "stack x \<noteq> []" "(hd (stack x), v) \<in> pending x" "v \<notin> dom (discovered x)"
  shows "RETURN (ren.discover (hd (stack x)) v
    (x\<lparr>pending := pending x - {(hd (stack x), v)}\<rparr>)) \<le> ren.step x"
  unfolding ren_step_defs using assms
  by (auto simp: pw_le_iff refine_pw_simps intro!: exI[of _ v])

theorem ren_invar: "is_invar (\<lambda>s. DFS_invar G' plain (ren s))"
proof (rule establish_invarI, goal_cases)
  case 1
  show ?case by (rule leof_True_rule) (simp add: ren_empty ren_initial)
next
  case (2 s s' v0)
  have v0: "v0 \<in> reachable" using 2(6) by auto
  have "RETURN (ren s') \<le> ren.step (ren s)"
    unfolding 2(8) ren_new_root[OF v0]
    by (rule step_new_root) (use 2(5-7) v0 in \<open>simp_all add: renamed_roots\<close>)
  from ren_stepI[OF 2(2,3) this] show ?case by (intro leof_True_rule) simp
next
  case (3 s s' u)
  interpret inv: DFS_invar G param s by fact
  have u: "u \<in> reachable" using 3(5,6) inv.stack_reachable by (cases "stack s") auto
  have top: "hd (map f (stack s)) = f u" using 3(5,6) by (simp add: hd_map)
  have "RETURN (ren.finish (f u) (ren s)) \<le> ren.step (ren s)"
    using step_finish[of "ren s"] 3(5,7) ren_image[OF u inv.pending_reachable]
    by (simp add: top)
  then have "RETURN (ren s') \<le> ren.step (ren s)"
    by (simp only: 3(8) ren_finish[OF u])
  from ren_stepI[OF 3(2,3) this] show ?case by (intro leof_True_rule) simp
next
  case (4 s s' u v)
  interpret inv: DFS_invar G param s by fact
  have u: "u \<in> reachable" and v: "v \<in> reachable" using 4(6) inv.pending_reachable by auto
  have top: "hd (map f (stack s)) = f u" using 4(5,7) by (simp add: hd_map)
  have edge: "(f u, f v) \<in> map_prod f f ` pending s" using 4(6) by force
  have "RETURN (ren.cross_edge (f u) (f v)
      ((ren s)\<lparr>pending := pending (ren s) - {(f u, f v)}\<rparr>)) \<le> ren.step (ren s)"
    using step_cross_edge[of "ren s" "f v"] 4(5,8,9) v edge by (simp add: top)
  then have "RETURN (ren s') \<le> ren.step (ren s)"
    by (simp only: 4(10) ren_cross_edge ren_pending_update ren_simps
        ren_remove[OF inv.pending_reachable 4(6)])
  from ren_stepI[OF 4(2,3) this] show ?case by (intro leof_True_rule) simp
next
  case (5 s s' u v)
  interpret inv: DFS_invar G param s by fact
  have u: "u \<in> reachable" and v: "v \<in> reachable" using 5(6) inv.pending_reachable by auto
  have top: "hd (map f (stack s)) = f u" using 5(5,7) by (simp add: hd_map)
  have edge: "(f u, f v) \<in> map_prod f f ` pending s" using 5(6) by force
  have "RETURN (ren.back_edge (f u) (f v)
      ((ren s)\<lparr>pending := pending (ren s) - {(f u, f v)}\<rparr>)) \<le> ren.step (ren s)"
    using step_back_edge[of "ren s" "f v"] 5(5,8,9) v edge by (simp add: top)
  then have "RETURN (ren s') \<le> ren.step (ren s)"
    by (simp only: 5(10) ren_back_edge ren_pending_update ren_simps
        ren_remove[OF inv.pending_reachable 5(6)])
  from ren_stepI[OF 5(2,3) this] show ?case by (intro leof_True_rule) simp
next
  case (6 s s' u v)
  interpret inv: DFS_invar G param s by fact
  have u: "u \<in> reachable" and v: "v \<in> reachable" using 6(6) inv.pending_reachable by auto
  have top: "hd (map f (stack s)) = f u" using 6(5,7) by (simp add: hd_map)
  have edge: "(f u, f v) \<in> map_prod f f ` pending s" using 6(6) by force
  have "RETURN (ren.discover (f u) (f v)
      ((ren s)\<lparr>pending := pending (ren s) - {(f u, f v)}\<rparr>)) \<le> ren.step (ren s)"
    using step_discover[of "ren s" "f v"] 6(5,8) v edge by (simp add: top)
  then have "RETURN (ren s') \<le> ren.step (ren s)"
    by (simp only: 6(9) ren_discover[OF v] ren_pending_update ren_simps
        ren_remove[OF inv.pending_reachable 6(6)])
  from ren_stepI[OF 6(2,3) this] show ?case by (intro leof_True_rule) simp
qed

corollary renamed_run:
  assumes "DFS_invar G param s"
  shows "DFS_invar G' plain (ren s)"
proof -
  interpret inv: DFS_invar G param s by fact
  show ?thesis by (rule inv.make_invar_thm[OF ren_invar])
qed

corollary renamed_final:
  assumes "DFS_invar G param s" "\<not> cond s" "\<not> is_break param s"
  shows "inres ren.it_dfs (ren s)"
  using renamed_run[OF assms(1)] assms(2,3)
  by (simp add: ren.it_dfs_eq_spec ren_cond cond_alt)

end

end
