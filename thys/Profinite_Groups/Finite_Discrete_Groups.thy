theory Finite_Discrete_Groups
  imports Carrier_Topological_Group "HOL-Analysis.T1_Spaces"
begin

text \<open>The carrier-level homomorphism predicate intentionally does not assume
  group laws.  This preserves the scope of the original unbundled homomorphism
  lemmas.  For groups it is equivalent to a restricted native homomorphism.\<close>

definition new_carrier_hom where
  "new_carrier_hom G multiplication H multiplication' f \<longleftrightarrow>
    f ` G \<subseteq> H \<and>
    (\<forall>x\<in>G. \<forall>y\<in>G. f (multiplication x y) = multiplication' (f x) (f y))"

definition new_carrier_kernel where
  "new_carrier_kernel G target_unit f = {x \<in> G. f x = target_unit}"

definition new_topological_group_hom ::
  "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a topology \<Rightarrow>
   'b set \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> 'b topology \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "new_topological_group_hom G multiplication unit T H multiplication' unit' U f \<longleftrightarrow>
    new_carrier_hom G multiplication H multiplication' f \<and> continuous_map T U f"

definition new_topological_group_isomorphism ::
  "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a topology \<Rightarrow>
   'b set \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> 'b topology \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "new_topological_group_isomorphism G multiplication unit T H multiplication' unit' U f \<longleftrightarrow>
    new_carrier_hom G multiplication H multiplication' f \<and> bij_betw f G H \<and>
    continuous_map T U f \<and> continuous_map U T (inv_into G f)"

lemma new_carrier_hom_native_iff:
  assumes "Group G multiplication unit" "Group H multiplication' unit'"
  shows "new_carrier_hom G multiplication H multiplication' f \<longleftrightarrow>
    group_homomorphism (restrict f G) G multiplication unit H multiplication' unit'"
  using restricted_group_homomorphism_iff_multiplicative[OF assms]
  by (simp add: new_carrier_hom_def)

lemma new_topological_group_homD:
  assumes "new_topological_group_hom G multiplication unit T H multiplication' unit' U f"
  shows "new_carrier_hom G multiplication H multiplication' f" "continuous_map T U f"
  using assms by (auto simp: new_topological_group_hom_def)

lemma new_topological_group_homI:
  assumes "new_carrier_hom G multiplication H multiplication' f" "continuous_map T U f"
  shows "new_topological_group_hom G multiplication unit T H multiplication' unit' U f"
  using assms by (simp add: new_topological_group_hom_def)

lemma new_topological_group_hom_compose:
  assumes "new_topological_group_hom G multiplication unit T H multiplication' unit' U f"
    and "new_topological_group_hom H multiplication' unit' U K multiplication'' unit'' V g"
  shows "new_topological_group_hom G multiplication unit T K multiplication'' unit'' V (g \<circ> f)"
  using assms
  by (auto simp: new_topological_group_hom_def new_carrier_hom_def
      intro: continuous_map_compose; blast)

definition new_totally_disconnected_space where
  "new_totally_disconnected_space T \<longleftrightarrow>
    (\<forall>C. connectedin T C \<longrightarrow> (\<exists>x. C \<subseteq> {x}))"

lemma finite_group_discrete_compact:
  "finite G \<Longrightarrow> compact_space (discrete_topology G)"
  by (simp add: compact_space_discrete_topology)

lemma finite_group_discrete_Hausdorff:
  "Hausdorff_space (discrete_topology G)" by simp

lemma discrete_totally_disconnected_space:
  "new_totally_disconnected_space (discrete_topology U)"
  by (simp add: new_totally_disconnected_space_def connectedin_discrete_topology)

lemma finite_group_discrete_topological_group:
  "Group G multiplication unit \<Longrightarrow>
    new_topological_group G multiplication unit (discrete_topology G)"
  by (rule Group.discrete_new_topological_group)

lemma continuous_map_from_group_discrete_topology:
  "f ` G \<subseteq> topspace T \<Longrightarrow> continuous_map (discrete_topology G) T f"
  by (auto simp: continuous_map_from_discrete_topology Pi_iff)

lemma continuous_map_into_discrete_topology_iff:
  "continuous_map T (discrete_topology U) f \<longleftrightarrow>
    f ` topspace T \<subseteq> U \<and>
    (\<forall>u \<in> U. openin T {x \<in> topspace T. f x = u})"
proof
  assume f: "continuous_map T (discrete_topology U) f"
  then have image: "f ` topspace T \<subseteq> U"
    using continuous_map_image_subset_topspace by force
  moreover have "openin T {x \<in> topspace T. f x = u}" if "u \<in> U" for u
    using f that
    by (auto simp: continuous_map openin_discrete_topology)
  ultimately show
    "f ` topspace T \<subseteq> U \<and>
      (\<forall>u \<in> U. openin T {x \<in> topspace T. f x = u})"
    by blast
next
  assume f:
    "f ` topspace T \<subseteq> U \<and>
      (\<forall>u \<in> U. openin T {x \<in> topspace T. f x = u})"
  show "continuous_map T (discrete_topology U) f"
    unfolding continuous_map
  proof (intro conjI allI impI)
    show "f ` topspace T \<subseteq> topspace (discrete_topology U)"
      using f by simp
  next
    fix V
    assume "openin (discrete_topology U) V"
    then have V: "V \<subseteq> U"
      by simp
    have "{x \<in> topspace T. f x \<in> V} =
        \<Union> ((\<lambda>u. {x \<in> topspace T. f x = u}) ` V)"
      by auto
    also have "openin T ... "
      using f V by (intro openin_Union) auto
    finally show "openin T {x \<in> topspace T. f x \<in> V}" .
  qed
qed

lemma continuous_map_into_finite_discrete_group_iff:
  assumes "finite H"
  shows "continuous_map T (discrete_topology (H)) f \<longleftrightarrow>
    f ` topspace T \<subseteq> H \<and>
    (\<forall>h \<in> H. openin T {x \<in> topspace T. f x = h})"
  by (simp only: continuous_map_into_discrete_topology_iff)

end
