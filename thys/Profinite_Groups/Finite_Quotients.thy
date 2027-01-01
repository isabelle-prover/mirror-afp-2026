theory Finite_Quotients
  imports Open_Normal_Subgroups
begin

lemma new_quotient_projection_kernel_set:
  "new_carrier_kernel G N (coset_notation.Right_Coset multiplication N) =
    {x \<in> G. coset_notation.Right_Coset multiplication N x = N}"
  by (simp add: new_carrier_kernel_def)

lemma (in Group) subgroup_coset_eq_self_set:
  assumes H: "Subgroup H G composition unit"
  shows "{x \<in> G. coset_notation.Right_Coset composition H x = H} = H"
proof -
  interpret H: subgroup_of_group H G composition unit
    by (rule subgroup_of_groupI[OF assms Group_axioms])
  interpret D: new_topological_group G composition unit "discrete_topology G"
    by (rule discrete_new_topological_group)
  show ?thesis
    using D.right_coset_eq_iff[OF assms _ unit_closed] H.Right_Coset_unit H.subset
    by auto
qed

theorem open_normal_quotient_finite:
  assumes "new_open_normal_subgroup G multiplication unit T N"
  shows "finite (Equivalence.Partition G (normal_subgroup.Congruence N G multiplication unit))"
proof -
  interpret N: normal_subgroup N G multiplication unit
    by (rule new_open_normal_subgroup_normal[OF assms])
  show ?thesis
    using new_open_normal_subgroup_finite_index[OF assms]
    by (simp add: N.Factor_Group_eq_Right_Cosets)
qed

context new_topological_normal_subgroup
begin

theorem open_normal_quotient_discrete:
  assumes "new_open_normal_subgroup G multiplication unit T N"
  shows "coset_topology N = discrete_topology N.Factor_Group"
  using open_subgroup_coset_topology_discrete[OF N.Subgroup_axioms
      new_open_normal_subgroup_open[OF assms]]
  by (simp add: N.Factor_Group_eq_Right_Cosets)

lemma projection_continuous_open:
  "continuous_map T (coset_topology N) (right_coset N) \<and>
    open_map T (coset_topology N) (right_coset N)"
  using new_projection_continuous coset_projection_open[OF N.Subgroup_axioms] by blast

sublocale projection: group_homomorphism "restrict (right_coset N) G"
  G multiplication unit N.Factor_Group N.quotient_composition "N.Class unit"
  unfolding restricted_group_homomorphism_iff[OF Group_axioms
    N.quotient.Group_axioms]
proof (intro conjI)
  show "right_coset N ` G \<subseteq> N.Factor_Group"
    using N.Factor_Group_eq_Right_Cosets by blast
  show "right_coset N unit = N.Class unit"
    using class_is_right_coset[OF unit_closed] by (rule sym)
  show "\<forall>x\<in>G. \<forall>y\<in>G. right_coset N (multiplication x y) =
      N.quotient_composition (right_coset N x) (right_coset N y)"
  proof (intro ballI)
    fix x y assume x: "x \<in> G" and y: "y \<in> G"
    show "right_coset N (multiplication x y) =
        N.quotient_composition (right_coset N x) (right_coset N y)"
      using class_is_right_coset[OF composition_closed[OF x y]]
        class_is_right_coset[OF x] class_is_right_coset[OF y]
        N.Class_commutes_with_composition[OF x y] by metis
  qed
qed

lemma quotient_projection_kernel_set:
  "projection.Ker = {x \<in> G. right_coset N x = N.Class unit}"
proof (rule set_eqI)
  fix x
  show "x \<in> projection.Ker \<longleftrightarrow> x \<in> {x \<in> G. right_coset N x = N.Class unit}"
    by (cases "x \<in> G")
       (simp only: projection.Ker_def Int_iff vimage_eq mem_Collect_eq singleton_iff
         restrict_apply if_True if_False simp_thms)+
qed

lemma quotient_projection_kernel:
  "projection.Ker = N"
  by (subst quotient_projection_kernel_set)
     (simp only: N.Class_unit_normal_subgroup
       subgroup_coset_eq_self_set[OF N.Subgroup_axioms])

end

lemma finite_discrete_kernel_open:
  assumes source: "new_topological_group G multiplication unit T"
    and target: "Group H multiplication' unit'"
    and finite_target: "finite H"
    and hom: "group_homomorphism (restrict f G) G multiplication unit H multiplication' unit'"
    and continuous: "continuous_map T (discrete_topology H) f"
  shows "openin T {x \<in> G. f x = unit'}"
proof -
  interpret G: new_topological_group G multiplication unit T by fact
  interpret H: Group H multiplication' unit' by fact
  have singleton: "openin (discrete_topology H) {unit'}" by simp
  have "openin T {x \<in> topspace T. f x \<in> {unit'}}"
    by (rule openin_continuous_map_preimage[OF continuous singleton])
  then show ?thesis by simp
qed

end
