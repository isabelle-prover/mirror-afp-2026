theory LT_Refine_DFS
  imports LT_DFS "DFS_Framework.Simple_Impl"
begin

section \<open>The depth-first search on lists\<close>

text \<open>The DFS framework \<^cite>\<open>"DFS_Framework-AFP"\<close> refines every
  parameterized search to a tail-recursive program over a stack of pending
  successor sets and a set of visited vertices. We instantiate this
  implementation for the search of the algorithm and refine its data to a
  program whose state consists of a stack of successor lists and three
  lists of numbers: the preorder number of every vertex, the vertex of every
  number, and the number of the parent of every number. Termination is
  inherited from the framework.\<close>

subsection \<open>The tail-recursive implementation of the framework\<close>

definition lt_dfs_impl_param ::
  "('v, ('v, ('v \<times> 'v option) list) simple_state_scheme,
      ('v \<times> 'v option) list) gen_parameterization" where
  "lt_dfs_impl_param \<equiv> (dflt_parametrization simple_state.more (RETURN []))\<lparr>
    on_new_root := \<lambda>v s. RETURN ((v,None) # simple_state.more s),
    on_discover := \<lambda>u v s. RETURN ((v,Some u) # simple_state.more s)\<rparr>"

lemmas lt_dfs_impl_param_simps [simp, DFS_code_unfold] =
  gen_parameterization.simps[mk_record_simp, OF lt_dfs_impl_param_def[simplified]]

interpretation lt_dfs_impl: simple_impl_defs G lt_dfs_impl_param lt_dfs_param for G .

lemmas tailrec_unfold =
  lt_dfs_impl.tr_impl_while_body_def lt_dfs_impl.c.gds_simps lt_dfs_impl.c.gbs_simps
  lt_dfs_impl.c.do_action_defs lt_dfs_impl.c.impl_defs

context lt_dfs_graph
begin

sublocale implementation: simple_impl G lt_dfs_param lt_dfs_impl_param Id
  by unfold_locales (auto simp: simple_state_rel_def fun_rel_def refine_pw_simps)

lemma tailrec_refines:
  assumes "finite reachable"
  shows "lt_dfs_impl.tailrec_implT TYPE('more) G \<le> \<Down>(\<langle>Id\<rangle>simple_state_rel) (lt_dfs G)"
  using implementation.simple_tailrecT_refine by (simp add: it_dfsT_eq_it_dfs[OF assms])

end

subsection \<open>Numbering lists\<close>

text \<open>The lists represent the trace of discoveries: @{term "num ! v"} is
  the position of @{term v} in the discovery order, or @{term n} if
  @{term v} is undiscovered; @{term "vertex ! i"} is the vertex at position
  @{term i}; and @{term "par ! i"} is the position of its parent.\<close>

definition dfs_arrays ::
  "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat option) list \<Rightarrow> bool" where
  "dfs_arrays n num vertex par k tr \<longleftrightarrow> (let order = rev (map fst tr) in
    distinct order \<and> set order \<subseteq> {..<n} \<and>
    length num = n \<and> length vertex = n \<and> length par = n \<and> k = length order \<and>
    (\<forall>i<k. vertex ! i = order ! i) \<and>
    (\<forall>v<n. num ! v = (if v \<in> set order then index order v else n)) \<and>
    (\<forall>v p. (v, Some p) \<in> set tr \<longrightarrow> p \<in> set order \<and> par ! index order v = index order p))"

lemma dfs_arraysD:
  assumes "dfs_arrays n num vertex par k tr"
  defines "order \<equiv> rev (map fst tr)"
  shows "distinct order" "set order \<subseteq> {..<n}"
    "length num = n" "length vertex = n" "length par = n" "k = length order"
    "\<And>i. i < k \<Longrightarrow> vertex ! i = order ! i"
    "\<And>v. v < n \<Longrightarrow> num ! v = (if v \<in> set order then index order v else n)"
    "\<And>v p. (v, Some p) \<in> set tr \<Longrightarrow> p \<in> set order \<and> par ! index order v = index order p"
  using assms unfolding dfs_arrays_def Let_def by blast+

lemma dfs_arrays_bound:
  assumes "dfs_arrays n num vertex par k tr"
  shows "k \<le> n"
proof -
  note d = dfs_arraysD[OF assms]
  have "card (set (rev (map fst tr))) \<le> card {..<n}" by (rule card_mono) (use d(2) in auto)
  then show ?thesis using d(1,6) distinct_card[of "rev (map fst tr)"] by simp
qed

lemma dfs_arrays_num_iff:
  assumes "dfs_arrays n num vertex par k tr" "v < n"
  shows "num ! v < n \<longleftrightarrow> v \<in> fst ` set tr"
proof -
  note d = dfs_arraysD[OF assms(1)]
  have "index (rev (map fst tr)) v < n" if "v \<in> fst ` set tr"
    using that dfs_arrays_bound[OF assms(1)] d(6)
      index_less_size_conv[of "rev (map fst tr)" v] by simp
  then show ?thesis using d(8)[OF assms(2)] by auto
qed

lemma dfs_arrays_root:
  "r < n \<Longrightarrow>
    dfs_arrays n ((replicate n n)[r := 0]) ((replicate n 0)[0 := r]) (replicate n 0) (Suc 0)
      [(r, None)]"
  by (auto simp: dfs_arrays_def nth_list_update)

lemma dfs_arrays_discover:
  assumes arrays: "dfs_arrays n num vertex par k tr"
    and v: "v < n" "v \<notin> fst ` set tr" and u: "u \<in> fst ` set tr"
  shows "k < n"
    "dfs_arrays n (num[v := k]) (vertex[k := v]) (par[k := num ! u]) (Suc k) ((v, Some u) # tr)"
proof -
  let ?order = "rev (map fst tr)"
  note d = dfs_arraysD[OF arrays]
  have fresh: "v \<notin> set ?order" using v(2) by simp
  have "set ?order \<subset> {..<n}" using d(2) fresh v(1) by auto
  then have "card (set ?order) < card {..<n}" by (intro psubset_card_mono) simp_all
  then show kn: "k < n" using d(1,6) distinct_card[of ?order] by simp
  have un: "u < n" "u \<in> set ?order" using u d(2) by auto
  have numu: "num ! u = index ?order u" using d(8)[OF un(1)] un(2) by simp
  have order': "rev (map fst ((v, Some u) # tr)) = ?order @ [v]" by simp
  show "dfs_arrays n (num[v := k]) (vertex[k := v]) (par[k := num ! u]) (Suc k) ((v, Some u) # tr)"
    unfolding dfs_arrays_def Let_def order'
  proof (intro conjI allI impI)
    show "distinct (?order @ [v])" using d(1) fresh by simp
    show "set (?order @ [v]) \<subseteq> {..<n}" using d(2) v(1) by simp
    show "length (num[v := k]) = n" "length (vertex[k := v]) = n" "length (par[k := num ! u]) = n"
      using d(3-5) by simp_all
    show "Suc k = length (?order @ [v])" using d(6) by simp
  next
    fix i assume "i < Suc k"
    then show "vertex[k := v] ! i = (?order @ [v]) ! i"
      using d(4,6) d(7)[of i] kn by (auto simp: nth_append nth_list_update)
  next
    fix x assume "x < n"
    then show "num[v := k] ! x = (if x \<in> set (?order @ [v]) then index (?order @ [v]) x else n)"
      using d(3,6) d(8)[of x] fresh v(1) by (auto simp: nth_list_update index_append)
  next
    fix x p assume e: "(x, Some p) \<in> set ((v, Some u) # tr)"
    have "p \<in> set (?order @ [v]) \<and>
      par[k := num ! u] ! index (?order @ [v]) x = index (?order @ [v]) p"
    proof (cases "(x, Some p) \<in> set tr")
      case True
      then have xin: "x \<in> set ?order" by force
      then have "index ?order x < k" using d(6) by simp
      then show ?thesis using d(9)[OF True] xin d(5) kn
        by (auto simp: index_append nth_list_update)
    next
      case False
      then have "x = v" "p = u" using e by auto
      then show ?thesis using fresh un(2) numu d(5,6) kn
        by (simp add: index_append nth_list_update)
    qed
    then show "p \<in> set (?order @ [v])"
      and "par[k := num ! u] ! index (?order @ [v]) x = index (?order @ [v]) p"
      by simp_all
  qed
qed

subsection \<open>The program\<close>

type_synonym dfs_lists = "(nat \<times> nat list) list \<times> nat list \<times> nat list \<times> nat list \<times> nat"

definition dfs_step :: "nat \<Rightarrow> nat list list \<Rightarrow> dfs_lists \<Rightarrow> dfs_lists nres" where
  "dfs_step n succs \<equiv> \<lambda>(stk, num, vertex, par, k). do {
    ASSERT (stk \<noteq> []);
    let (u, vs) = hd stk;
    let stk = tl stk;
    case vs of
      [] \<Rightarrow> RETURN (stk, num, vertex, par, k)
    | v # vs \<Rightarrow> do {
        ASSERT (v < length num);
        if num ! v < n then RETURN ((u, vs) # stk, num, vertex, par, k)
        else do {
          ASSERT (u < length num \<and> k < length vertex \<and> k < length par \<and> v < length succs);
          let p = num ! u;
          RETURN ((v, succs ! v) # (u, vs) # stk, num[v := k], vertex[k := v], par[k := p], Suc k)
        }
      }
  }"

definition dfs_impl ::
  "nat \<Rightarrow> nat list list \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat list \<times> nat list \<times> nat) nres" where
  "dfs_impl n succs r = do {
    ASSERT (r < n \<and> r < length succs);
    let num = (replicate n n)[r := 0];
    let vertex = (replicate n 0)[0 := r];
    let par = replicate n 0;
    (stk, num, vertex, par, k) \<leftarrow> WHILE\<^sub>T (\<lambda>(stk, num, vertex, par, k). stk \<noteq> [])
      (dfs_step n succs) ([(r, succs ! r)], num, vertex, par, 1);
    RETURN (num, vertex, par, k)
  }"

subsection \<open>Input graphs\<close>

text \<open>The input is an adjacency structure on the vertices
  @{term "{..<n}"}: a list of @{term n} duplicate-free successor lists.\<close>

definition lt_graph :: "nat \<Rightarrow> nat list list \<Rightarrow> nat \<Rightarrow> nat graph_rec" where
  "lt_graph n succs r =
    \<lparr>g_V = {..<n}, g_E = {(u, v). u < n \<and> v \<in> set (succs ! u)}, g_V0 = {r}\<rparr>"

lemma lt_graph_simps [simp]:
  "g_V (lt_graph n succs r) = {..<n}"
  "g_E (lt_graph n succs r) = {(u, v). u < n \<and> v \<in> set (succs ! u)}"
  "g_V0 (lt_graph n succs r) = {r}"
  by (simp_all add: lt_graph_def)

locale lt_input =
  fixes n :: nat and succs :: "nat list list" and r :: nat
  assumes length_succs: "length succs = n" and root_valid: "r < n"
    and succs_distinct: "\<And>u. u < n \<Longrightarrow> distinct (succs ! u)"
    and succs_bounded: "\<And>u. u < n \<Longrightarrow> set (succs ! u) \<subseteq> {..<n}"
begin

abbreviation G :: "nat graph_rec" where "G \<equiv> lt_graph n succs r"

sublocale flowgraph G r
proof
  show "g_V0 G \<subseteq> g_V G" using root_valid by simp
  show "g_E G \<subseteq> g_V G \<times> g_V G" using succs_bounded by auto
  then interpret graph: Digraph.graph G by unfold_locales (use root_valid in simp_all)
  show "g_V0 G = {r}" by simp
  show "finite ((g_E G)\<^sup>* `` g_V0 G)"
    by (rule finite_subset[OF graph.reachable_V]) simp
qed

sublocale dfs: lt_dfs_graph G
proof -
  have "finite (g_E G `` {v})" for v
    by (rule finite_subset[of _ "set (succs ! v)"]) auto
  then show "lt_dfs_graph G"
    by (intro lt_dfs_graph.intro param_DFS.intro fb_graph.intro graph_axioms
        fb_graph_axioms.intro) simp_all
qed

lemma successors: "v < n \<Longrightarrow> g_E G `` {v} = set (succs ! v)"
  by auto

end

subsection \<open>Refinement\<close>

definition dfs_rel_pred where
  "dfs_rel_pred n stk num vertex par k S vis tr \<longleftrightarrow>
    S = map (\<lambda>(u, vs). (u, set vs)) stk \<and>
    (\<forall>(u, vs) \<in> set stk. u \<in> vis \<and> distinct vs \<and> set vs \<subseteq> {..<n}) \<and>
    vis = fst ` set tr \<and> dfs_arrays n num vertex par k tr"

definition dfs_rel ::
  "nat \<Rightarrow> (dfs_lists \<times> (nat, (nat \<times> nat option) list) simple_state_scheme) set" where
  "dfs_rel n = {((stk, num, vertex, par, k), s).
    dfs_rel_pred n stk num vertex par k (ss_stack s) (visited s) (simple_state.more s)}"

lemma dfs_rel_pop:
  assumes "dfs_rel_pred n ((u, []) # stk) num vertex par k S vis tr"
  shows "dfs_rel_pred n stk num vertex par k (tl S) vis tr"
  using assms by (auto simp: dfs_rel_pred_def)

lemma dfs_rel_skip:
  assumes "dfs_rel_pred n ((u, v # vs) # stk) num vertex par k S vis tr"
  shows "dfs_rel_pred n ((u, vs) # stk) num vertex par k ((u, set (v # vs) - {v}) # tl S) vis tr"
  using assms by (auto simp: dfs_rel_pred_def)

definition dfs_trace_rel ::
  "nat \<Rightarrow> ((nat list \<times> nat list \<times> nat list \<times> nat) \<times>
    (nat, (nat \<times> nat option) list) simple_state_scheme) set" where
  "dfs_trace_rel n = {((num, vertex, par, k), s).
    dfs_arrays n num vertex par k (simple_state.more s)}"

definition dfs_result_rel ::
  "nat \<Rightarrow> ((nat list \<times> nat list \<times> nat list \<times> nat) \<times>
    (nat, (nat \<times> nat option) list) state_scheme) set" where
  "dfs_result_rel n = {((num, vertex, par, k), s).
    dfs_arrays n num vertex par k (state.more s)}"

lemma FOREACHci_singleton_refine:
  assumes "m \<le> \<Down>R (f x s)"
  shows "m \<le> \<Down>R (FOREACHci I {x} (\<lambda>_. True) f s)"
proof -
  have "nfoldli [x] (\<lambda>_. True) f s \<le> \<Down>Id (FOREACHci I {x} (\<lambda>_. True) f s)"
    by (rule LFOci_refine[where A=Id and R=Id]) (auto simp: list_set_rel_def br_def)
  moreover have "nfoldli [] (\<lambda>_. True) f = RETURN" by (rule ext) simp
  ultimately have "f x s \<le> FOREACHci I {x} (\<lambda>_. True) f s" by simp
  with assms show ?thesis by (rule ref_two_step)
qed

lemma RES_bind_choose_refine:
  assumes "v \<in> S" "m \<le> \<Down>R (f v)"
  shows "m \<le> \<Down>R (RES S \<bind> f)"
  using assms by (simp add: pw_le_iff refine_pw_simps) blast

context lt_input
begin

lemma dfs_rel_discover:
  assumes rel: "dfs_rel_pred n ((u, v # vs) # stk) num vertex par k S vis tr" and fresh: "v \<notin> vis"
  shows "v < n" "u < n" "k < n"
    "dfs_rel_pred n ((v, succs ! v) # (u, vs) # stk) (num[v := k]) (vertex[k := v])
      (par[k := num ! u]) (Suc k)
      ((v, g_E G `` {v}) # (u, set (v # vs) - {v}) # tl S) (insert v vis) ((v, Some u) # tr)"
proof -
  from rel have S: "S = map (\<lambda>(u, vs). (u, set vs)) ((u, v # vs) # stk)"
    and entries: "\<forall>(u, vs) \<in> set ((u, v # vs) # stk). u \<in> vis \<and> distinct vs \<and> set vs \<subseteq> {..<n}"
    and vis: "vis = fst ` set tr" and arrays: "dfs_arrays n num vertex par k tr"
    unfolding dfs_rel_pred_def by blast+
  show vn: "v < n" using entries by auto
  have uV: "u \<in> vis" using entries by auto
  then show "u < n" using vis dfs_arraysD(2)[OF arrays] by auto
  note discover = dfs_arrays_discover[OF arrays vn fresh[unfolded vis] uV[unfolded vis]]
  show "k < n" by (rule discover(1))
  show "dfs_rel_pred n ((v, succs ! v) # (u, vs) # stk) (num[v := k]) (vertex[k := v])
      (par[k := num ! u]) (Suc k)
      ((v, g_E G `` {v}) # (u, set (v # vs) - {v}) # tl S) (insert v vis) ((v, Some u) # tr)"
    unfolding dfs_rel_pred_def
    using S entries vis discover(2) successors[OF vn] succs_distinct[OF vn] succs_bounded[OF vn]
    by auto
qed

lemma dfs_step_refine:
  assumes rel: "(c, s) \<in> dfs_rel n" and nonempty: "ss_stack s \<noteq> []"
  shows "dfs_step n succs c \<le> \<Down>(dfs_rel n) (lt_dfs_impl.tr_impl_while_body TYPE(unit) G s)"
proof -
  obtain stk num vertex par k where c: "c = (stk, num, vertex, par, k)" by (cases c)
  from rel have pred: "dfs_rel_pred n stk num vertex par k (ss_stack s) (visited s)
    (simple_state.more s)"
    by (simp add: dfs_rel_def c)
  then have stack: "ss_stack s = map (\<lambda>(u, vs). (u, set vs)) stk"
    and arrays: "dfs_arrays n num vertex par k (simple_state.more s)"
    and visited: "visited s = fst ` set (simple_state.more s)"
    by (simp_all add: dfs_rel_pred_def)
  from nonempty stack obtain u vs rest where stk: "stk = (u, vs) # rest" by (cases stk) auto
  note lens = dfs_arraysD(3-5)[OF arrays]
  show ?thesis
  proof (cases vs)
    case Nil
    note pop = dfs_rel_pop[OF pred[unfolded stk Nil]]
    show ?thesis
      unfolding dfs_step_def c stk Nil using stack pop
      by (simp add: tailrec_unfold stk Nil dfs_rel_def pw_le_iff refine_pw_simps
          cong: if_cong option.case_cong)
  next
    case (Cons v vs')
    note pred' = pred[unfolded stk Cons]
    have vn: "v < n" using pred' by (auto simp: dfs_rel_pred_def)
    have vl: "v < length num" using vn lens by simp
    have head: "hd (ss_stack s) = (u, set (v # vs'))" using stack by (simp add: stk Cons)
    show ?thesis
    proof (cases "v \<in> visited s")
      case True
      then have known: "num ! v < n" using dfs_arrays_num_iff[OF arrays vn] visited by simp
      note skip = dfs_rel_skip[OF pred']
      show ?thesis
        unfolding dfs_step_def c stk Cons
        apply (simp add: tailrec_unfold head nonempty known cong: if_cong option.case_cong)
        apply (rule RES_bind_choose_refine[where v=v])
         apply simp
        using True skip vl
        by (auto simp: dfs_rel_def pw_le_iff refine_pw_simps)
    next
      case False
      then have unknown: "\<not> num ! v < n"
        using dfs_arrays_num_iff[OF arrays vn] visited by simp
      note discover = dfs_rel_discover[OF pred' False]
      have bounds: "u < length num" "k < length vertex" "k < length par" "v < length succs"
        using discover(1-3) lens length_succs by simp_all
      show ?thesis
        unfolding dfs_step_def c stk Cons
        apply (simp add: tailrec_unfold head nonempty unknown cong: if_cong option.case_cong)
        apply (rule RES_bind_choose_refine[where v=v])
         apply simp
        using False discover(4) bounds vl
        by (auto simp: dfs_rel_def pw_le_iff refine_pw_simps)
    qed
  qed
qed

lemma dfs_impl_refine_tailrec:
  "dfs_impl n succs r \<le> \<Down>(dfs_trace_rel n) (lt_dfs_impl.tailrec_implT TYPE(unit) G)"
proof -
  let ?c1 = "([(r, succs ! r)], (replicate n n)[r := 0], (replicate n 0)[0 := r],
    replicate n 0, 1)"
  have loop: "WHILE\<^sub>T (\<lambda>(stk, num, vertex, par, k). stk \<noteq> []) (dfs_step n succs) ?c1 \<le>
    \<Down>(dfs_rel n) (WHILEIT I (\<lambda>s. ss_stack s \<noteq> [])
      (lt_dfs_impl.tr_impl_while_body TYPE(unit) G) s1)"
    if "(?c1, s1) \<in> dfs_rel n" for I s1
    unfolding WHILET_def
  proof (rule WHILEIT_refine)
    show "(?c1, s1) \<in> dfs_rel n" by (rule that)
    show "(case c of (stk, num, vertex, par, k) \<Rightarrow> stk \<noteq> []) = (ss_stack s \<noteq> [])"
      if "(c, s) \<in> dfs_rel n" for c s
      using that by (auto simp: dfs_rel_def dfs_rel_pred_def)
    show "dfs_step n succs c \<le> \<Down>(dfs_rel n) (lt_dfs_impl.tr_impl_while_body TYPE(unit) G s)"
      if "(c, s) \<in> dfs_rel n" "ss_stack s \<noteq> []" for c s
      by (rule dfs_step_refine[OF that])
  qed simp
  have project: "dfs_impl n succs r \<le> \<Down>(dfs_trace_rel n) (WHILEIT I (\<lambda>s. ss_stack s \<noteq> [])
      (lt_dfs_impl.tr_impl_while_body TYPE(unit) G) s1)"
    if "(?c1, s1) \<in> dfs_rel n" for I s1
  proof -
    have "WHILE\<^sub>T (\<lambda>(stk, num, vertex, par, k). stk \<noteq> []) (dfs_step n succs) ?c1 \<bind>
        (\<lambda>(stk, num, vertex, par, k). RETURN (num, vertex, par, k)) \<le>
      \<Down>(dfs_trace_rel n) (WHILEIT I (\<lambda>s. ss_stack s \<noteq> [])
        (lt_dfs_impl.tr_impl_while_body TYPE(unit) G) s1 \<bind> RETURN)"
      by (rule bind_refine[OF loop[OF that]])
        (auto simp: dfs_rel_def dfs_rel_pred_def dfs_trace_rel_def intro!: RETURN_refine)
    then show ?thesis
      unfolding dfs_impl_def using root_valid length_succs by (simp add: Let_def)
  qed
  show ?thesis
    unfolding lt_dfs_impl.tailrec_implT_def
    apply (simp add: lt_dfs_impl.c.gds_simps lt_dfs_impl.c.gbs_simps lt_dfs_impl.c.do_action_defs
        lt_dfs_impl.c.impl_defs comp_def cong: if_cong)
    apply (rule FOREACHci_singleton_refine)
    apply simp
    apply (rule project)
    using root_valid succs_distinct[OF root_valid] succs_bounded[OF root_valid]
    by (auto simp: dfs_rel_def dfs_rel_pred_def dfs_arrays_root)
qed

theorem dfs_impl_refine: "dfs_impl n succs r \<le> \<Down>(dfs_result_rel n) (lt_dfs G)"
proof -
  note dfs_impl_refine_tailrec
  also note dfs.tailrec_refines[OF finite_reachable]
  finally have "dfs_impl n succs r \<le>
    \<Down>(dfs_trace_rel n) (\<Down>(\<langle>Id\<rangle>simple_state_rel) (lt_dfs G))" .
  also have "\<dots> \<le> \<Down>(dfs_result_rel n) (lt_dfs G)"
    unfolding conc_fun_chain
    by (rule conc_fun_R_mono)
      (auto simp: dfs_trace_rel_def dfs_result_rel_def simple_state_rel_def)
  finally show ?thesis .
qed

end

end
