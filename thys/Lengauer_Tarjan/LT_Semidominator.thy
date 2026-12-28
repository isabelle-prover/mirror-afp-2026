theory LT_Semidominator
  imports LT_Dominance
begin

section \<open>Path specification of semidominators\<close>

text \<open>Numbered vertices use zero for the root. A semidominator witness has
  at least one edge; only internal vertices must have numbers above the
  target. In particular a self-loop is a permitted witness, but a zero-edge
  path is not. This specification does not assume the LT recurrence.\<close>

definition semi_path :: "nat digraph \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "semi_path E u v \<longleftrightarrow> (\<exists>xs. path E u (u # xs) v \<and> (\<forall>x \<in> set xs. v < x))"

lemma semi_path_extend_high:
  assumes semi: "semi_path E a u" and path: "path E u p v"
    and high: "\<forall>x \<in> insert v (set p). w < x" and edge: "(v,w) \<in> E"
  shows "semi_path E a w"
proof -
  from semi obtain xs where witness: "path E a (a # xs) u"
    and internal: "\<forall>x \<in> set xs. u < x" by (auto simp: semi_path_def)
  have u: "w < u" using high path_start_mem[OF path] by blast
  have "path E a ((a # xs) @ p @ [v]) w"
    by (rule path_conc[OF witness path_append[OF path edge]])
  then show ?thesis unfolding semi_path_def
    using internal high u by (intro exI[of _ "xs @ p @ [v]"]) (auto intro: less_trans)
qed

definition semi_candidates where
  "semi_candidates E n v = {u. u < n \<and> semi_path E u v}"

definition semidominator where
  "semidominator E n v = Min (semi_candidates E n v)"

lemma edge_semi_path: "(u,v) \<in> E \<Longrightarrow> semi_path E u v"
  unfolding semi_path_def by (intro exI[of _ "[]"]) (auto intro: path1)

lemma finite_semi_candidates: "finite (semi_candidates E n v)"
  unfolding semi_candidates_def by (rule finite_subset[of _ "{..<n}"]) auto

lemma semidominator_witness:
  assumes "semi_candidates E n v \<noteq> {}"
  shows "semidominator E n v < n" "semi_path E (semidominator E n v) v"
  using Min_in[OF finite_semi_candidates assms]
  by (auto simp: semidominator_def semi_candidates_def)

lemma semidominator_minimal:
  "u \<in> semi_candidates E n v \<Longrightarrow> semidominator E n v \<le> u"
  unfolding semidominator_def by (rule Min_le[OF finite_semi_candidates])

lemma semidominator_characterization:
  assumes "semi_candidates E n v \<noteq> {}"
  shows "semidominator E n v = u \<longleftrightarrow>
    u \<in> semi_candidates E n v \<and> (\<forall>w \<in> semi_candidates E n v. u \<le> w)"
  unfolding semidominator_def
  using finite_semi_candidates[of E n v] assms by (metis Min_eq_iff)

text \<open>The two kinds of candidates in Theorem 4 of Lengauer and
  Tarjan \<^cite>\<open>LT1979\<close> are lower-numbered direct predecessors and
  semidominators along higher-numbered tree paths. The relation argument is
  the DFS tree; this definition alone asserts no recurrence.\<close>

definition semi_scan_candidates where
  "semi_scan_candidates E T n w = {v. v < n \<and> v < w \<and> (v,w) \<in> E} \<union>
    {semidominator E n u |u v. w < u \<and> u < n \<and> v < n \<and> (v,w) \<in> E \<and> (u,v) \<in> T\<^sup>*}"

lemma finite_semi_scan_candidates: "finite (semi_scan_candidates E T n w)"
proof (rule finite_subset[of _ "{..<n} \<union> semidominator E n ` {..<n}"])
  show "semi_scan_candidates E T n w \<subseteq> {..<n} \<union> semidominator E n ` {..<n}"
    by (auto simp: semi_scan_candidates_def)
  show "finite ({..<n} \<union> semidominator E n ` {..<n})" by simp
qed

locale numbered_parent_graph =
  fixes n :: nat and E :: "nat digraph" and parent :: "nat \<Rightarrow> nat"
  assumes nonempty: "0 < n"
      and parent_less: "0 < v \<Longrightarrow> v < n \<Longrightarrow> parent v < v"
      and parent_edge: "0 < v \<Longrightarrow> v < n \<Longrightarrow> (parent v, v) \<in> E"
begin

text \<open>These parent assumptions are weaker than DFS correctness. They are
  recorded explicitly and do not assert a connection to the concrete discovery order.\<close>

lemma parent_semi_candidate:
  assumes "0 < v" "v < n"
  shows "parent v \<in> semi_candidates E n v"
  using parent_less[OF assms] edge_semi_path[OF parent_edge[OF assms]] assms
  by (auto simp: semi_candidates_def)

lemma nonroot_candidates_nonempty:
  "0 < v \<Longrightarrow> v < n \<Longrightarrow> semi_candidates E n v \<noteq> {}"
  using parent_semi_candidate by blast

lemma semidominator_less:
  assumes "0 < v" "v < n"
  shows "semidominator E n v < v"
  using semidominator_minimal[OF parent_semi_candidate[OF assms]] parent_less[OF assms]
  by linarith

end

end
