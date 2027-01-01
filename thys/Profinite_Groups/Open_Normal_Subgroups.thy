theory Open_Normal_Subgroups
  imports Profinite_Groups Quotient_Topology
begin

context new_topological_group
begin

lemma open_subgroup_cosets_open:
  assumes H: "Subgroup H G multiplication unit" and H_open: "openin T H"
    and C: "C \<in> right_coset H ` G"
  shows "openin T C"
proof -
  obtain g where "g \<in> G" "C = right_coset H g" using C by blast
  then show ?thesis
    using right_translation_open H_open
    unfolding open_map_def coset_notation.Right_Coset_def by blast
qed

lemma open_subgroup_coset_topology_discrete:
  assumes H: "Subgroup H G multiplication unit" and H_open: "openin T H"
  shows "coset_topology H = discrete_topology (right_coset H ` G)"
proof -
  interpret H: Subgroup H G multiplication unit by fact
  have preimage_union:
    "{x \<in> G. right_coset H x \<in> U} = \<Union>U"
    if U: "U \<subseteq> right_coset H ` G" for U
  proof (rule Set.set_eqI)
    fix x
    show "x \<in> {x \<in> G. right_coset H x \<in> U} \<longleftrightarrow> x \<in> \<Union>U"
    proof
      assume "x \<in> {x \<in> G. right_coset H x \<in> U}"
      then have xG: "x \<in> G" and HU: "right_coset H x \<in> U" by auto
      have "x \<in> right_coset H x"
        using right_coset_eq_iff[OF assms(1) xG xG] by simp
      with HU show "x \<in> \<Union>U" by blast
    next
      assume "x \<in> \<Union>U"
      then obtain C where CU: "C \<in> U" and xC: "x \<in> C" by blast
      obtain g where gG: "g \<in> G" and C: "C = right_coset H g"
        using U CU by blast
      have xG: "x \<in> G"
        using xC C gG H.subset
        by (auto simp: coset_notation.Right_Coset_def)
      have "right_coset H x = right_coset H g"
        using right_coset_eq_iff[OF assms(1) xG gG] xC C by blast
      then show "x \<in> {x \<in> G. right_coset H x \<in> U}"
        using xG CU C by simp
    qed
  qed
  show ?thesis
    unfolding topology_eq
  proof (intro allI iffI)
    fix U
    assume "openin (coset_topology H) U"
    then show "openin (discrete_topology (right_coset H ` G)) U"
      by (simp add: new_quot_topology_open)
  next
    fix U
    assume "openin (discrete_topology (right_coset H ` G)) U"
    then have U: "U \<subseteq> right_coset H ` G" by simp
    have "\<And>C. C \<in> U \<Longrightarrow> openin T C"
      using U open_subgroup_cosets_open[OF assms] by blast
    then have "openin T (\<Union>U)" by (rule openin_Union)
    then show "openin (coset_topology H) U"
      using U preimage_union[OF U] by (simp add: new_quot_topology_open)
  qed
qed

theorem compact_open_subgroup_finite_index:
  assumes compact: "compact_space T"
    and H: "Subgroup H G multiplication unit" and H_open: "openin T H"
  shows "finite (right_coset H ` G)"
proof -
  have "compactin (coset_topology H) (right_coset H ` topspace T)"
    by (rule image_compactin[OF _ new_projection_continuous])
       (use compact in \<open>simp add: compact_space_def\<close>)
  then have "compact_space (coset_topology H)"
    by (simp add: compact_space_def)
  then show ?thesis
    by (simp add: open_subgroup_coset_topology_discrete[OF H H_open]
        compact_space_discrete_topology)
qed

lemma normal_subgroup_intersect:
  assumes H: "normal_subgroup H G multiplication unit"
    and K: "normal_subgroup K G multiplication unit"
  shows "normal_subgroup (H \<inter> K) G multiplication unit"
proof -
  interpret H: normal_subgroup H G multiplication unit by fact
  interpret K: normal_subgroup K G multiplication unit by fact
  interpret HK: subgroup_of_group "H \<inter> K" G multiplication unit
    by (rule subgroup_of_groupI[OF subgroup_intersection[OF H.Subgroup_axioms K.Subgroup_axioms]
          Group_axioms])
  show ?thesis by unfold_locales (auto intro: H.normal K.normal)
qed

lemma compact_open_normal_subgroupI:
  assumes "compact_space T" "normal_subgroup N G multiplication unit" "openin T N"
  shows "new_open_normal_subgroup G multiplication unit T N"
proof -
  interpret N: normal_subgroup N G multiplication unit by fact
  have "finite (right_coset N ` G)"
    by (rule compact_open_subgroup_finite_index[OF assms(1) N.Subgroup_axioms assms(3)])
  then show ?thesis using assms by (simp add: new_open_normal_subgroup_def)
qed

lemma open_normal_subgroup_intersection:
  assumes profinite: "new_profinite_group G multiplication unit T"
    and H: "new_open_normal_subgroup G multiplication unit T H"
    and K: "new_open_normal_subgroup G multiplication unit T K"
  shows "new_open_normal_subgroup G multiplication unit T (H \<inter> K)"
proof (rule compact_open_normal_subgroupI)
  show "compact_space T" by (rule new_profinite_group_compact[OF profinite])
  show "normal_subgroup (H \<inter> K) G multiplication unit"
    by (rule normal_subgroup_intersect)
       (use H K in \<open>auto simp: new_open_normal_subgroup_def\<close>)
  show "openin T (H \<inter> K)"
    using H K by (auto simp: new_open_normal_subgroup_def)
qed

end

end
