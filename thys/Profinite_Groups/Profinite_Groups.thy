theory Profinite_Groups
  imports Inverse_Limit_Topology
begin

section \<open>The original profinite hypothesis with explicit operations\<close>

text \<open>The index in this definition uses right cosets.  The compact Hausdorff
  and open-normal finite-index basis hypotheses are unchanged by the migration;
  no total-disconnectedness equivalence is asserted here.\<close>

definition new_open_normal_subgroup where
  "new_open_normal_subgroup G multiplication unit T N \<longleftrightarrow>
    normal_subgroup N G multiplication unit \<and> openin T N \<and>
    finite (coset_notation.Right_Coset multiplication N ` G)"

lemma new_open_normal_subgroup_normal:
  "new_open_normal_subgroup G multiplication unit T N \<Longrightarrow>
    normal_subgroup N G multiplication unit"
  by (simp add: new_open_normal_subgroup_def)

lemma new_open_normal_subgroup_subgroup:
  assumes "new_open_normal_subgroup G multiplication unit T N"
  shows "Subgroup N G multiplication unit"
proof -
  interpret N: normal_subgroup N G multiplication unit
    by (rule new_open_normal_subgroup_normal[OF assms])
  show ?thesis by (rule N.Subgroup_axioms)
qed

lemma new_open_normal_subgroup_open:
  "new_open_normal_subgroup G multiplication unit T N \<Longrightarrow> openin T N"
  by (simp add: new_open_normal_subgroup_def)

lemma new_open_normal_subgroup_finite_index:
  "new_open_normal_subgroup G multiplication unit T N \<Longrightarrow>
    finite (coset_notation.Right_Coset multiplication N ` G)"
  by (simp add: new_open_normal_subgroup_def)

definition new_profinite_group where
  "new_profinite_group G multiplication unit T \<longleftrightarrow>
    new_topological_group G multiplication unit T \<and>
    compact_space T \<and> Hausdorff_space T \<and>
    (\<forall>U. openin T U \<and> unit \<in> U \<longrightarrow>
      (\<exists>N. new_open_normal_subgroup G multiplication unit T N \<and> N \<subseteq> U))"

lemma new_profinite_group_topological_group:
  "new_profinite_group G multiplication unit T \<Longrightarrow>
    new_topological_group G multiplication unit T"
  by (simp add: new_profinite_group_def)

lemma new_profinite_group_compact:
  "new_profinite_group G multiplication unit T \<Longrightarrow> compact_space T"
  by (simp add: new_profinite_group_def)

lemma new_profinite_group_Hausdorff:
  "new_profinite_group G multiplication unit T \<Longrightarrow> Hausdorff_space T"
  by (simp add: new_profinite_group_def)

lemma new_profinite_group_open_normal_basis:
  assumes "new_profinite_group G multiplication unit T" "openin T U" "unit \<in> U"
  obtains N where "new_open_normal_subgroup G multiplication unit T N" "N \<subseteq> U"
  using assms by (auto simp: new_profinite_group_def)

theorem finite_discrete_new_profinite_group:
  assumes group: "Group G multiplication unit" and finite: "finite G"
  shows "new_profinite_group G multiplication unit (discrete_topology G)"
proof -
  interpret G: Group G multiplication unit by fact
  have trivial: "new_open_normal_subgroup G multiplication unit (discrete_topology G) {unit}"
    using G.trivial_normal_subgroup finite
    by (simp add: new_open_normal_subgroup_def)
  show ?thesis
    unfolding new_profinite_group_def
    using G.discrete_new_topological_group finite trivial
    by (auto simp: compact_space_discrete_topology)
qed

lemma new_profinite_open_normal_separates:
  assumes profinite: "new_profinite_group G multiplication unit T"
    and g: "g \<in> G" and nontrivial: "g \<noteq> unit"
  shows "\<exists>N. new_open_normal_subgroup G multiplication unit T N \<and> g \<notin> N"
proof -
  interpret G: new_topological_group G multiplication unit T
    by (rule new_profinite_group_topological_group[OF profinite])
  have Hausdorff: "Hausdorff_space T"
    by (rule new_profinite_group_Hausdorff[OF profinite])
  have one: "unit \<in> topspace T" by simp
  have g_space: "g \<in> topspace T" using g by simp
  obtain U V where U: "openin T U" "unit \<in> U"
    and V: "openin T V" "g \<in> V" and disjoint: "disjnt U V"
    using Hausdorff one g_space nontrivial
    unfolding Hausdorff_space_def by blast
  obtain N where N: "new_open_normal_subgroup G multiplication unit T N" "N \<subseteq> U"
    by (rule new_profinite_group_open_normal_basis[OF profinite U])
  have "g \<notin> N"
    using N(2) V(2) disjoint by (auto simp: disjnt_iff)
  with N show ?thesis by blast
qed

end
