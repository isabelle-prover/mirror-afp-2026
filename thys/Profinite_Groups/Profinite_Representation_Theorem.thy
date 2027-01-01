theory Profinite_Representation_Theorem
  imports Canonical_Finite_Quotient_System
begin

section \<open>The profinite representation theorem\<close>

context new_profinite_group_context
begin

lemma canonical_finite_quotient_limit_Hausdorff:
  "Hausdorff_space finite_quotients.limit_topology"
  by (rule finite_quotients.inverse_limit_Hausdorff) simp

lemma canonical_finite_quotient_limit_compact:
  "compact_space finite_quotients.limit_topology"
  by (rule finite_quotients.inverse_limit_compact)
     (auto simp: compact_space_discrete_topology intro: quotient_finite)

theorem canonical_finite_quotient_map_image_closed:
  "closedin finite_quotients.limit_topology (canonical_finite_quotient_map ` G)"
proof -
  have compact_carrier: "compactin T G"
    using new_profinite_group_compact[OF profinite]
    by (simp add: compact_space_def)
  have continuous: "continuous_map T finite_quotients.limit_topology
    canonical_finite_quotient_map"
    by (rule new_topological_group_homD(2)[OF canonical_finite_quotient_map_hom])
  show ?thesis
    by (rule compactin_imp_closedin[OF canonical_finite_quotient_limit_Hausdorff
          image_compactin[OF compact_carrier continuous]])
qed

theorem canonical_finite_quotient_map_surjective:
  "canonical_finite_quotient_map ` G = finite_quotients.limit_carrier"
proof -
  interpret L: new_topological_group finite_quotients.limit_carrier
    finite_quotients.product.Pcomp finite_quotients.product.Punit
      finite_quotients.limit_topology
    by (rule finite_quotients.inverse_limit_topological_group)
  have "finite_quotients.limit_topology closure_of (canonical_finite_quotient_map ` G) =
      canonical_finite_quotient_map ` G"
    using canonical_finite_quotient_map_image_closed by (simp add: closure_of_eq)
  then show ?thesis using canonical_finite_quotient_map_dense by simp
qed

theorem profinite_as_inverse_limit:
  "new_topological_group_isomorphism G multiplication unit T
    finite_quotients.limit_carrier finite_quotients.product.Pcomp
      finite_quotients.product.Punit
    finite_quotients.limit_topology canonical_finite_quotient_map"
proof -
  interpret L: new_topological_group finite_quotients.limit_carrier
    finite_quotients.product.Pcomp finite_quotients.product.Punit
      finite_quotients.limit_topology
    by (rule finite_quotients.inverse_limit_topological_group)
  have continuous: "continuous_map T finite_quotients.limit_topology
    canonical_finite_quotient_map"
    by (rule new_topological_group_homD(2)[OF canonical_finite_quotient_map_hom])
  have inverse_continuous:
    "continuous_map finite_quotients.limit_topology T (inv_into G
      canonical_finite_quotient_map)"
  proof -
    have compact: "compact_space T" by (rule new_profinite_group_compact[OF profinite])
    have left_inverse:
      "inv_into G canonical_finite_quotient_map (canonical_finite_quotient_map g) = g"
      if "g \<in> topspace T" for g
      using that by (simp add: inv_into_f_f[OF
        canonical_finite_quotient_map_injective])
    have target_subset:
      "topspace finite_quotients.limit_topology \<subseteq>
        canonical_finite_quotient_map ` topspace T"
      by (simp add: canonical_finite_quotient_map_surjective)
    have "continuous_map
      (subtopology finite_quotients.limit_topology (topspace
        finite_quotients.limit_topology))
      T (inv_into G canonical_finite_quotient_map)"
      by (rule continuous_inverse_map[OF compact
        canonical_finite_quotient_limit_Hausdorff
          continuous left_inverse target_subset])
    then show ?thesis by (simp only: subtopology_topspace)
  qed
  show ?thesis
    using new_topological_group_homD(1)[OF canonical_finite_quotient_map_hom]
      canonical_finite_quotient_map_injective canonical_finite_quotient_map_surjective
      continuous inverse_continuous
    by (simp add: new_topological_group_isomorphism_def bij_betw_def)
qed

end
end
