(*
  Portions adapted from the AFP entry Topological_Groups:
    Topological_Group.thy and Topological_Group_Examples.thy
  Original author: Niklas Krofta.
  Source: https://isa-afp.org/entries/Topological_Groups.html
  License: BSD. Retained copyright notice, conditions and disclaimer: LICENSE.
  This file ports the needed arguments to HOL-New_Algebra.
*)

section \<open>Topological groups with the new algebra interface\<close>

theory Carrier_Topological_Group
  imports
    "HOL-New_Algebra.Group_Theory"
    "HOL-Analysis.Abstract_Topology"
    "HOL-Analysis.Product_Topology"
begin

text \<open>This native foundation uses carriers and operations, not algebraic records.
  Homomorphisms supplied by callers need only satisfy laws on the carrier.  The
  restriction in the interface below supplies the extensional map required by
  the new algebra library without imposing a new assumption on those callers.\<close>

locale new_topological_group = Group G multiplication unit
  for G :: "'a set" and multiplication :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and unit :: 'a +
  fixes T :: "'a topology"
  assumes group_is_space [simp]: "topspace T = G"
    and inverse_continuous: "continuous_map T T inverse"
    and multiplication_continuous:
      "continuous_map (prod_topology T T) T (\<lambda>(x,y). multiplication x y)"
begin

lemma left_translation_continuous:
  assumes "a \<in> G"
  shows "continuous_map T T (multiplication a)"
proof -
  have "continuous_map T (prod_topology T T) (\<lambda>x. (a,x))"
    using assms by (auto intro: continuous_map_pairedI)
  then have "continuous_map T T ((\<lambda>(x,y). multiplication x y) \<circ> (\<lambda>x. (a,x)))"
    using multiplication_continuous by (rule continuous_map_compose)
  then show ?thesis by (simp add: o_def)
qed

lemma right_translation_continuous:
  assumes "a \<in> G"
  shows "continuous_map T T (\<lambda>x. multiplication x a)"
proof -
  have "continuous_map T (prod_topology T T) (\<lambda>x. (x,a))"
    using assms by (auto intro: continuous_map_pairedI)
  then have "continuous_map T T ((\<lambda>(x,y). multiplication x y) \<circ> (\<lambda>x. (x,a)))"
    using multiplication_continuous by (rule continuous_map_compose)
  then show ?thesis by (simp add: o_def)
qed

lemma subgroup_topology:
  assumes "Subgroup H G multiplication unit"
  shows "new_topological_group H multiplication unit (subtopology T H)"
proof -
  interpret H: Subgroup H G multiplication unit by fact
  have space: "topspace (subtopology T H) = H"
    using H.subset by auto
  have ambient_inverse: "continuous_map (subtopology T H) T inverse"
    by (rule continuous_map_from_subtopology[OF inverse_continuous])
  have subgroup_inverse: "continuous_map (subtopology T H) T H.sub.inverse"
    by (rule continuous_map_eq[OF ambient_inverse])
       (simp add: space H.subgroup_inverse_equality)
  have inverse: "continuous_map (subtopology T H) (subtopology T H) H.sub.inverse"
    by (rule continuous_map_into_subtopology[OF subgroup_inverse])
       (auto simp: space Pi_iff)
  have ambient_multiplication:
    "continuous_map (prod_topology (subtopology T H) (subtopology T H))
      T (\<lambda>(x,y). multiplication x y)"
    using continuous_map_from_subtopology[OF multiplication_continuous, of "H \<times> H"]
    by (simp add: subtopology_Times)
  have multiplication:
    "continuous_map (prod_topology (subtopology T H) (subtopology T H))
      (subtopology T H) (\<lambda>(x,y). multiplication x y)"
    by (rule continuous_map_into_subtopology[OF ambient_multiplication])
       (auto simp: space topspace_prod_topology Pi_iff)
  show ?thesis
    unfolding new_topological_group_def new_topological_group_axioms_def
    using H.sub.Group_axioms space inverse multiplication by blast
qed

end

lemma (in Group) discrete_new_topological_group:
  "new_topological_group G composition unit (discrete_topology G)"
  unfolding new_topological_group_def new_topological_group_axioms_def
  using Group_axioms
  by (auto simp: prod_topology_discrete_topology[symmetric] Pi_iff)

lemma continuous_map_restrict_carrier:
  assumes "topspace T = G"
  shows "continuous_map T U (restrict f G) \<longleftrightarrow> continuous_map T U f"
  using assms by simp

lemma restricted_group_homomorphism_iff:
  assumes source: "Group G multiplication unit"
    and target: "Group H multiplication' unit'"
  shows "group_homomorphism (restrict f G) G multiplication unit H multiplication' unit'
    \<longleftrightarrow> f ` G \<subseteq> H \<and> f unit = unit' \<and>
      (\<forall>x\<in>G. \<forall>y\<in>G. f (multiplication x y) = multiplication' (f x) (f y))"
proof -
  interpret source: Group G multiplication unit by fact
  interpret target: Group H multiplication' unit' by fact
  show ?thesis
    unfolding group_homomorphism_def Monoid_homomorphism_def
      Monoid_homomorphism_axioms_def map_def
    using source.Group_axioms target.Group_axioms source.Monoid_axioms target.Monoid_axioms
    by (auto simp: PiE_iff restrict_def extensional_def)
qed

lemma multiplicative_map_preserves_unit:
  assumes source: "Group G multiplication unit"
    and target: "Group H multiplication' unit'"
    and image: "f ` G \<subseteq> H"
    and multiplicative: "\<And>x y. \<lbrakk>x \<in> G; y \<in> G\<rbrakk> \<Longrightarrow>
      f (multiplication x y) = multiplication' (f x) (f y)"
  shows "f unit = unit'"
proof -
  interpret source: Group G multiplication unit by fact
  interpret target: Group H multiplication' unit' by fact
  have fu: "f unit \<in> H" using image source.unit_closed by blast
  have idempotent: "multiplication' (f unit) (f unit) = f unit"
    using multiplicative[OF source.unit_closed source.unit_closed] by simp
  have "multiplication' (f unit) (f unit) = multiplication' (f unit) unit'"
    using idempotent fu by simp
  then show ?thesis
    using target.invertible_left_cancel[OF target.invertible[OF fu]
      fu fu target.unit_closed]
    by blast
qed

lemma restricted_group_homomorphism_iff_multiplicative:
  assumes source: "Group G multiplication unit"
    and target: "Group H multiplication' unit'"
  shows "group_homomorphism (restrict f G) G multiplication unit H multiplication' unit'
    \<longleftrightarrow> f ` G \<subseteq> H \<and>
      (\<forall>x\<in>G. \<forall>y\<in>G. f (multiplication x y) = multiplication' (f x) (f y))"
  unfolding restricted_group_homomorphism_iff[OF source target]
  using multiplicative_map_preserves_unit[OF source target] by blast

text \<open>The identity and composition equations below hold for arbitrary original
  functions.  In particular normalization does not require their values outside
  the source carriers to agree with any chosen default.\<close>

lemma restrict_identity_on_carrier:
  assumes "\<And>x. x \<in> G \<Longrightarrow> f x = x"
  shows "restrict f G = restrict id G"
  using assms by (auto simp: restrict_def fun_eq_iff)

lemma restrict_composition_on_carrier:
  assumes "f ` G \<subseteq> H"
  shows "restrict ((restrict g H) \<circ> (restrict f G)) G = restrict (g \<circ> f) G"
  using assms by (auto simp: restrict_def fun_eq_iff)

locale new_continuous_group_homomorphism =
  source: new_topological_group G multiplication unit T +
  target: new_topological_group H multiplication' unit' U
  for G multiplication unit T H multiplication' unit' U +
  fixes f
  assumes image_subset: "f ` G \<subseteq> H"
    and preserves_unit: "f unit = unit'"
    and preserves_multiplication:
      "\<lbrakk>x \<in> G; y \<in> G\<rbrakk> \<Longrightarrow>
        f (multiplication x y) = multiplication' (f x) (f y)"
    and continuous: "continuous_map T U f"
begin

sublocale normalized: group_homomorphism "restrict f G"
    G multiplication unit H multiplication' unit'
  using image_subset preserves_unit preserves_multiplication
  by (simp add: restricted_group_homomorphism_iff[OF source.Group_axioms target.Group_axioms])

lemma normalized_continuous:
  "continuous_map T U (restrict f G)"
  using continuous continuous_map_restrict_carrier[OF source.group_is_space] by blast

lemma normalized_agrees:
  "x \<in> G \<Longrightarrow> restrict f G x = f x"
  by simp

end

end
