theory Profinite_Group_Constructions
  imports Profinite_Representation_Theorem
begin

section \<open>Constructions of profinite groups\<close>

locale new_topological_group_family =
  fixes I :: "'i set" and G :: "'i \<Rightarrow> 'a set"
    and multiplication :: "'i \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and unit :: "'i \<Rightarrow> 'a" and T :: "'i \<Rightarrow> 'a topology"
  assumes factor_topological_group:
    "i \<in> I \<Longrightarrow> new_topological_group (G i) (multiplication i) (unit i) (T i)"
begin
lemma factor_group: "i \<in> I \<Longrightarrow> Group (G i) (multiplication i) (unit i)"
proof -
  assume i: "i \<in> I"
  interpret Gi: new_topological_group "G i" "multiplication i" "unit i" "T i"
    by (rule factor_topological_group[OF i])
  show ?thesis by (rule Gi.Group_axioms)
qed
sublocale product: group_family I G multiplication unit
  by (rule group_family.intro) (rule factor_group)
lemma product_inverse_component:
  assumes "x \<in> product.Pcarrier" "i \<in> I"
  shows "product.product.inverse x i = Monoid.inverse (G i) (multiplication i) (unit i) (x i)"
proof -
  interpret h: group_homomorphism "product.Pproj i"
    product.Pcarrier product.Pcomp product.Punit "G i" "multiplication i" "unit i"
    by (rule product.Pproj_hom[OF assms(2)])
  have inverse_in_carrier: "product.product.inverse x \<in> product.Pcarrier"
    by (rule product.product.invertible_inverse_closed
        [OF product.product.invertible[OF assms(1)] assms(1)])
  show ?thesis
    using h.invertible_commutes_with_inverse[OF
      product.product.invertible[OF assms(1)] assms(1)]
    by (simp only: product.Pproj_apply[OF inverse_in_carrier]
        product.Pproj_apply[OF assms(1)])
qed

lemma topspace_system_product:
  "topspace (product_topology T I) = product.Pcarrier"
proof -
  have space: "topspace (T i) = G i" if "i \<in> I" for i
  proof -
    interpret Gi: new_topological_group "G i" "multiplication i" "unit i" "T i"
      by (rule factor_topological_group[OF that])
    show ?thesis by simp
  qed
  show ?thesis using space by (auto simp: product.Pcarrier_def)
qed

lemma product_inversion_continuous:
  "continuous_map (product_topology T I) (product_topology T I)
    product.product.inverse"
proof (subst continuous_map_componentwise, intro conjI ballI)
  show "product.product.inverse ` topspace (product_topology T I) \<subseteq> extensional I"
    unfolding topspace_system_product
    using product.product.invertible_inverse_closed product.product.invertible
      product.Pcarrier_extensional by blast
next
  fix i assume i: "i \<in> I"
  interpret Gi: new_topological_group "G i" "multiplication i" "unit i" "T i"
    by (rule factor_topological_group[OF i])
  have component: "continuous_map (product_topology T I) (T i) (Gi.inverse \<circ> (\<lambda>x. x i))"
    by (rule continuous_map_compose)
       (rule continuous_map_product_projection[OF i], rule Gi.inverse_continuous)
  show "continuous_map (product_topology T I) (T i) (\<lambda>x. product.product.inverse x i)"
    by (rule continuous_map_eq[OF component])
       (simp only: o_apply topspace_system_product; simp add:
         product_inverse_component i)
qed

lemma product_multiplication_continuous:
  "continuous_map
    (prod_topology (product_topology T I) (product_topology T I))
    (product_topology T I)
    (\<lambda>(x,y). product.Pcomp x y)"
proof -
  let ?P = "product_topology T I"
  let ?PP = "prod_topology ?P ?P"
  let ?m = "\<lambda>z. (\<lambda>i\<in>I.
    multiplication i (fst z i) (snd z i))"
  have component:
    "continuous_map ?PP (T i)
      (\<lambda>z. multiplication i (fst z i) (snd z i))"
    if iI: "i \<in> I" for i
  proof -
    interpret Gi: new_topological_group "G i" "multiplication i" "unit i" "T i"
      by (rule factor_topological_group[OF iI])
    have proj: "continuous_map ?P (T i) (\<lambda>x. x i)"
      by (rule continuous_map_product_projection[OF iI])
    have fst_cont: "continuous_map ?PP (T i) (\<lambda>z. fst z i)"
      using continuous_map_compose[OF continuous_map_fst proj]
      by (simp add: o_def)
    have snd_cont: "continuous_map ?PP (T i) (\<lambda>z. snd z i)"
      using continuous_map_compose[OF continuous_map_snd proj]
      by (simp add: o_def)
    have pair_cont:
      "continuous_map ?PP (prod_topology (T i) (T i))
        (\<lambda>z. (fst z i, snd z i))"
      by (rule continuous_map_pairedI[OF fst_cont snd_cont])
    show ?thesis
      using continuous_map_compose[OF pair_cont Gi.multiplication_continuous]
      by (simp add: o_def)
  qed
  have m_cont: "continuous_map ?PP ?P ?m"
    using component
    by (auto simp: continuous_map_componentwise extensional_def)
  then show ?thesis
    by (simp add: product.Pcomp_def case_prod_unfold)
qed


theorem product_topological_group:
  "new_topological_group product.Pcarrier product.Pcomp
    product.Punit (product_topology T I)"
  unfolding new_topological_group_def new_topological_group_axioms_def
  using product.Group_Pcarrier topspace_system_product
    product_inversion_continuous product_multiplication_continuous by blast


lemma PiE_normal_product_group:
  assumes normal: "\<And>i. i \<in> I \<Longrightarrow> normal_subgroup (N i) (G i) (multiplication i) (unit i)"
  shows "normal_subgroup (PiE I N) product.Pcarrier product.Pcomp product.Punit"
proof -
  have component_subset: "N i \<subseteq> G i" if "i \<in> I" for i
  proof -
    interpret N: normal_subgroup "N i" "G i" "multiplication i" "unit i"
      by (rule normal[OF that])
    show ?thesis by (rule N.subset)
  qed
  have subset: "PiE I N \<subseteq> product.Pcarrier"
    using component_subset by (auto simp: product.Pcarrier_def)
  have one: "product.Punit \<in> PiE I N"
  proof (rule PiE_I)
    fix i assume i: "i \<in> I"
    interpret N: normal_subgroup "N i" "G i" "multiplication i" "unit i"
      by (rule normal[OF i])
    show "product.Punit i \<in> N i" by (simp add: product.Punit_apply i)
  qed (simp add: product.Punit_def)
  have mul: "product.Pcomp x y \<in> PiE I N" if "x \<in> PiE I N" "y \<in> PiE I N" for x y
  proof (rule PiE_I)
    fix i assume i: "i \<in> I"
    interpret N: normal_subgroup "N i" "G i" "multiplication i" "unit i"
      by (rule normal[OF i])
    show "product.Pcomp x y i \<in> N i"
      using that i by (auto simp: product.Pcomp_apply)
  qed (simp add: product.Pcomp_def)
  have inv: "product.product.inverse x \<in> PiE I N" if x: "x \<in> PiE I N" for x
  proof (rule PiE_I)
    fix i assume i: "i \<in> I"
    interpret N: normal_subgroup "N i" "G i" "multiplication i" "unit i"
      by (rule normal[OF i])
    have xi: "x i \<in> N i" using x i by auto
    show "product.product.inverse x i \<in> N i"
      using xi by (simp add: product_inverse_component[OF subsetD[OF subset x] i]
          N.submonoid_inverse_closed)
  next
    fix i assume i: "i \<notin> I"
    have x_carrier: "x \<in> product.Pcarrier"
      by (rule subsetD[OF subset x])
    have inverse_in_carrier: "product.product.inverse x \<in> product.Pcarrier"
      by (rule product.product.invertible_inverse_closed
          [OF product.product.invertible[OF x_carrier] x_carrier])
    show "product.product.inverse x i = undefined"
      using product.Pcarrier_extensional[OF inverse_in_carrier] i
      by (simp add: extensional_def)
  qed
  have subgroup: "Subgroup (PiE I N) product.Pcarrier product.Pcomp product.Punit"
    by (rule product.product.subgroupI) (use subset one mul inv in auto)
  show ?thesis
  proof (intro normal_subgroup.intro subgroup_of_groupI[OF subgroup
    product.Group_Pcarrier]
      normal_subgroup_axioms.intro)
    fix x h assume x: "x \<in> product.Pcarrier" and h: "h \<in> PiE I N"
    show "product.Pcomp (product.Pcomp (product.product.inverse x) h) x \<in> PiE I N"
    proof (rule PiE_I)
      fix i assume i: "i \<in> I"
      interpret N: normal_subgroup "N i" "G i" "multiplication i" "unit i"
        by (rule normal[OF i])
      have hi: "h i \<in> N i" using h i by auto
      show "product.Pcomp (product.Pcomp (product.product.inverse x) h) x i \<in> N i"
        using product.Pcarrier_mem_component[OF x i] hi i
        by (simp add: product.Pcomp_apply product_inverse_component[OF x i] N.normal)
    qed (simp add: product.Pcomp_def)
  qed
qed

end

lemma PiE_normal_product_group:
  assumes groups: "\<And>i. i \<in> I \<Longrightarrow> Group (G i) (multiplication i) (unit i)"
    and normal: "\<And>i. i \<in> I \<Longrightarrow> normal_subgroup (N i) (G i) (multiplication i) (unit i)"
  shows "normal_subgroup (PiE I N) (group_family.Pcarrier I G)
    (group_family.Pcomp I multiplication) (group_family.Punit I unit)"
proof -
  interpret P: new_topological_group_family I G multiplication unit
    "\<lambda>i. discrete_topology (G i)"
    by (rule new_topological_group_family.intro)
       (rule Group.discrete_new_topological_group[OF groups])
  show ?thesis by (rule P.PiE_normal_product_group[OF normal])
qed

lemma profinite_product_topological_group:
  assumes "\<And>i. i \<in> I \<Longrightarrow> new_profinite_group (G i) (multiplication i) (unit i) (T i)"
  shows "new_topological_group (group_family.Pcarrier I G)
    (group_family.Pcomp I multiplication)
    (group_family.Punit I unit) (product_topology T I)"
proof -
  interpret P: new_topological_group_family I G multiplication unit T
    by (rule new_topological_group_family.intro)
       (rule new_profinite_group_topological_group[OF assms])
  show ?thesis by (rule P.product_topological_group)
qed

context Group
begin
lemma native_normal_self: "normal_subgroup G G composition unit"
  by unfold_locales auto
end

theorem profinite_product:
  assumes factors:
    "\<And>i. i \<in> I \<Longrightarrow> new_profinite_group (G i) (multiplication i) (unit i) (T i)"
  shows "new_profinite_group (group_family.Pcarrier I G)
    (group_family.Pcomp I multiplication)
    (group_family.Punit I unit) (product_topology T I)"
proof -
  interpret P: new_topological_group_family I G multiplication unit T
    by (rule new_topological_group_family.intro)
       (rule new_profinite_group_topological_group[OF factors])
  let ?P = "product_topology T I"
  let ?PG = "P.product.Pcarrier"
  have product_tg: "new_topological_group ?PG P.product.Pcomp P.product.Punit ?P"
    by (rule P.product_topological_group)
  have product_compact: "compact_space ?P"
    using factors
    by (auto simp: compact_space_product_topology
        intro: new_profinite_group_compact)
  have product_Hausdorff: "Hausdorff_space ?P"
    using factors
    by (auto simp: Hausdorff_space_product_topology
        intro: new_profinite_group_Hausdorff)
  show ?thesis
    unfolding new_profinite_group_def
  proof (intro conjI product_tg product_compact
      product_Hausdorff allI impI)
    fix U
    assume U:
      "openin ?P U \<and> P.product.Punit \<in> U"
    have U_open: "openin ?P U"
      using U by simp
    have one_U: "P.product.Punit \<in> U"
      using U by simp
    obtain X where basis:
        "P.product.Punit \<in> PiE I X"
        "\<forall>i. openin (T i) (X i)"
        "finite {i. X i \<noteq> topspace (T i)}"
        "PiE I X \<subseteq> U"
      using product_topology_open_contains_basis
        [OF U_open one_U]
      by blast
    let ?J = "{i \<in> I. X i \<noteq> topspace (T i)}"
    have finite_J: "finite ?J"
    proof (rule finite_subset)
      show "?J \<subseteq> {i. X i \<noteq> topspace (T i)}"
        by auto
      show "finite {i. X i \<noteq> topspace (T i)}"
        by (rule basis(3))
    qed
    have one_in:
      "unit i \<in> X i"
      if iJ: "i \<in> ?J" for i
      using basis(1) iJ by (auto simp: PiE_iff P.product.Punit_apply)
    have choices:
      "\<exists>N. new_open_normal_subgroup (G i) (multiplication i) (unit i) (T i) N
          \<and> N \<subseteq> X i"
      if iJ: "i \<in> ?J" for i
    proof -
      have iI: "i \<in> I"
        using iJ by simp
      show ?thesis
        using new_profinite_group_open_normal_basis
          [OF factors[OF iI]
            basis(2)[rule_format, of i] one_in[OF iJ]]
        by blast
    qed
    obtain K where K:
      "\<And>i. i \<in> ?J \<Longrightarrow>
        new_open_normal_subgroup (G i) (multiplication i) (unit i) (T i) (K i)
          \<and> K i \<subseteq> X i"
      using choices by metis
    let ?K = "\<lambda>i.
      if i \<in> ?J then K i else topspace (T i)"
    let ?N = "PiE I ?K"
    have factor_group:
      "\<And>i. i \<in> I \<Longrightarrow> Group (G i) (multiplication i) (unit i)"
      by (rule P.factor_group)
    have normal_N: "normal_subgroup ?N ?PG P.product.Pcomp P.product.Punit"
    proof (rule P.PiE_normal_product_group)
      fix i
      assume iI: "i \<in> I"
      show "normal_subgroup (?K i) (G i) (multiplication i) (unit i)"
      proof (cases "i \<in> ?J")
        case True
        have "normal_subgroup (K i) (G i) (multiplication i) (unit i)"
          by (rule new_open_normal_subgroup_normal
              [OF conjunct1[OF K[OF True]]])
        with True show ?thesis
          by simp
      next
        case False
        interpret Gi: Group "G i" "multiplication i" "unit i"
          by (rule factor_group[OF iI])
        have space: "topspace (T i) = G i"
          using new_profinite_group_topological_group[OF factors[OF iI]]
          by (rule new_topological_group.group_is_space)
        have "?K i = topspace (T i)"
          by (simp only: if_not_P[OF False])
        also have "... = G i"
          by (rule space)
        finally have Ki: "?K i = G i" .
        show ?thesis
          by (subst Ki, rule Gi.native_normal_self)
      qed
    qed
    have open_N: "openin ?P ?N"
    proof (rule product_topology_basis)
      fix i
      show "openin (T i) (?K i)"
      proof (cases "i \<in> ?J")
        case True
        have "openin (T i) (K i)"
          by (rule new_open_normal_subgroup_open
              [OF conjunct1[OF K[OF True]]])
        with True show ?thesis
          by simp
      next
        case False
        have Ki: "?K i = topspace (T i)"
          by (simp only: if_not_P[OF False])
        show ?thesis
          by (subst Ki, rule openin_topspace)
      qed
      show "finite {i. ?K i \<noteq> topspace (T i)}"
        by (rule finite_subset[OF _ finite_J]) auto
    qed
    have open_normal_N: "new_open_normal_subgroup ?PG
      P.product.Pcomp P.product.Punit ?P ?N"
      by (rule new_topological_group.compact_open_normal_subgroupI
          [OF product_tg product_compact normal_N open_N])
    have subset_basis: "?N \<subseteq> PiE I X"
    proof (rule PiE_mono)
      fix i
      assume iI: "i \<in> I"
      show "?K i \<subseteq> X i"
      proof (cases "i \<in> ?J")
        case True
        then show ?thesis
          using K[OF True] by simp
      next
        case False
        have Xi: "X i = topspace (T i)"
          using False iI by auto
        have Ki: "?K i = topspace (T i)"
          by (simp only: if_not_P[OF False])
        show ?thesis
          unfolding Xi Ki by simp
      qed
    qed
    show "\<exists>N. new_open_normal_subgroup ?PG P.product.Pcomp P.product.Punit ?P N
        \<and> N \<subseteq> U"
      using open_normal_N subset_basis basis(4) by blast
  qed
qed

theorem profinite_closed_subgroup:
  assumes profinite: "new_profinite_group G multiplication unit T"
    and subgroup: "Subgroup H G multiplication unit"
    and closed: "closedin T H"
  shows "new_profinite_group H multiplication unit (subtopology T H)"
proof -
  interpret G: new_topological_group G multiplication unit T
    by (rule new_profinite_group_topological_group[OF profinite])
  let ?H = "H"
  let ?HT = "subtopology T H"
  have subgroup_tg: "new_topological_group ?H multiplication unit ?HT"
    by (rule G.subgroup_topology[OF subgroup])
  have subgroup_compact: "compact_space ?HT"
  proof -
    have "compactin T H"
      by (rule closedin_compact_space
          [OF new_profinite_group_compact[OF profinite] closed])
    then show ?thesis
      by (rule compact_space_subtopology)
  qed
  have subgroup_Hausdorff: "Hausdorff_space ?HT"
    by (rule Hausdorff_space_subtopology
        [OF new_profinite_group_Hausdorff[OF profinite]])
  show ?thesis
    unfolding new_profinite_group_def
  proof (intro conjI subgroup_tg subgroup_compact
      subgroup_Hausdorff allI impI)
    fix U
    assume U:
      "openin ?HT U \<and> unit \<in> U"
    obtain V where V_open: "openin T V"
        and U_eq: "U = V \<inter> H"
      using U unfolding openin_subtopology by blast
    have one_V: "unit \<in> V"
      using U U_eq by simp
    obtain N where N:
        "new_open_normal_subgroup G multiplication unit T N"
        "N \<subseteq> V"
      by (rule new_profinite_group_open_normal_basis
          [OF profinite V_open one_V])
    let ?K = "N \<inter> H"
    have normal_K: "normal_subgroup ?K ?H multiplication unit"
      using G.normal_subgroup_intersection[OF
        new_open_normal_subgroup_normal[OF N(1)] subgroup]
      by (simp add: Int_commute)
    have open_K: "openin ?HT ?K"
      using new_open_normal_subgroup_open[OF N(1)]
      by (auto simp: openin_subtopology)
    have open_normal_K: "new_open_normal_subgroup ?H multiplication unit ?HT ?K"
      by (rule new_topological_group.compact_open_normal_subgroupI
          [OF subgroup_tg subgroup_compact normal_K open_K])
    have "?K \<subseteq> U"
      using N(2) U_eq by blast
    with open_normal_K
    show "\<exists>K. new_open_normal_subgroup ?H multiplication unit ?HT K
        \<and> K \<subseteq> U"
      by blast
  qed
qed

context new_topological_normal_subgroup
begin

lemma quotient_normal_image:
  assumes "normal_subgroup K G multiplication unit"
  shows "normal_subgroup (right_coset N ` K) N.Factor_Group
    N.quotient_composition (N.Class unit)"
proof -
  interpret K: normal_subgroup K G multiplication unit by fact
  have image_eq: "right_coset N ` K = N.Class ` K"
    using K.subset class_is_right_coset by (intro image_cong) auto
  have subgroup: "Subgroup (N.Class ` K) N.Factor_Group N.quotient_composition (N.Class unit)"
  proof (rule N.quotient.subgroupI)
    show "N.Class ` K \<subseteq> N.Factor_Group" using K.subset by auto
    show "N.Class unit \<in> N.Class ` K" by auto
    show "\<And>x y. x \<in> N.Class ` K \<Longrightarrow> y \<in> N.Class ` K \<Longrightarrow>
      N.quotient_composition x y \<in> N.Class ` K"
      using K.subset K.sub_composition_closed
      by (auto simp: N.Class_commutes_with_composition intro: image_eqI)
    show "\<And>x. x \<in> N.Class ` K \<Longrightarrow> N.quotient.invertible x"
      using K.subset by auto
    show "\<And>x. x \<in> N.Class ` K \<Longrightarrow> N.quotient.inverse x \<in> N.Class ` K"
      using K.subset K.submonoid_inverse_closed
      by (auto simp: N.Class_commutes_with_inverse intro: image_eqI)
  qed
  have "normal_subgroup (N.Class ` K) N.Factor_Group N.quotient_composition (N.Class unit)"
  proof (intro normal_subgroup.intro subgroup_of_groupI[OF subgroup
    N.quotient.Group_axioms]
      normal_subgroup_axioms.intro)
    fix X Y assume X: "X \<in> N.Factor_Group" and Y: "Y \<in> N.Class ` K"
    obtain x where x: "x \<in> G" "X = N.Class x" using N.representant_exists[OF X] by blast
    obtain y where y: "y \<in> K" "Y = N.Class y" using Y by blast
    have yG: "y \<in> G" using K.subset y by blast
    have eq: "N.quotient_composition (N.quotient_composition (N.quotient.inverse X) Y) X =
        N.Class (multiplication (multiplication (inverse x) y) x)"
      using x y yG by (simp add: N.Class_commutes_with_inverse
        N.Class_commutes_with_composition)
    show "N.quotient_composition (N.quotient_composition (N.quotient.inverse X) Y) X \<in> N.Class ` K"
      unfolding eq by (rule imageI) (rule K.normal[OF x(1) y(1)])
  qed
  then show ?thesis by (simp add: image_eq)
qed

end

theorem profinite_closed_normal_quotient:
  assumes profinite: "new_profinite_group G multiplication unit T"
    and normal: "normal_subgroup N G multiplication unit"
    and closed: "closedin T N"
  shows "new_profinite_group (new_quotient_carrier G multiplication N)
    (new_quotient_multiplication G multiplication unit N) N
    (new_quot_topology T (new_right_coset multiplication N))"
proof -
  interpret G: new_topological_group G multiplication unit T
    by (rule new_profinite_group_topological_group[OF profinite])
  interpret Q: new_topological_normal_subgroup G multiplication unit T N
    by (rule new_topological_normal_subgroup.intro[OF
      G.new_topological_group_axioms normal])
  let ?q = "new_right_coset multiplication N"
  let ?QT = "new_quot_topology T ?q"
  have quotient_tg: "new_topological_group Q.N.Factor_Group
    Q.N.quotient_composition (Q.N.Class unit) ?QT"
    by (rule Q.topological_quotient_group)
  interpret QT: new_topological_group Q.N.Factor_Group
    Q.N.quotient_composition "Q.N.Class unit" ?QT
    by (rule quotient_tg)
  have quotient_compact: "compact_space ?QT"
  proof -
    have "compactin ?QT (?q ` topspace T)"
      by (rule image_compactin[OF _ new_projection_continuous])
         (use new_profinite_group_compact[OF profinite] in
           \<open>simp add: compact_space_def\<close>)
    then show ?thesis by (simp add: compact_space_def)
  qed
  have quotient_Hausdorff: "Hausdorff_space ?QT"
    by (rule G.Hausdorff_coset_space[OF Q.N.Subgroup_axioms closed])
  have quotient_profinite: "new_profinite_group Q.N.Factor_Group
    Q.N.quotient_composition (Q.N.Class unit) ?QT"
    unfolding new_profinite_group_def
  proof (intro conjI quotient_tg quotient_compact quotient_Hausdorff allI impI)
    fix U assume U: "openin ?QT U \<and> Q.N.Class unit \<in> U"
    let ?V = "{x \<in> topspace T. ?q x \<in> U}"
    have V_open: "openin T ?V" using U by (simp only: new_quot_topology_open)
    have one_V: "unit \<in> ?V"
      using U Q.class_is_right_coset[OF G.unit_closed] by simp
    obtain K where K: "new_open_normal_subgroup G multiplication unit T K" "K \<subseteq> ?V"
      by (rule new_profinite_group_open_normal_basis[OF profinite V_open one_V])
    have normal_image: "normal_subgroup (?q ` K) Q.N.Factor_Group
      Q.N.quotient_composition (Q.N.Class unit)"
      by (rule Q.quotient_normal_image[OF new_open_normal_subgroup_normal[OF K(1)]])
    have open_image: "openin ?QT (?q ` K)"
      using G.coset_projection_open[OF Q.N.Subgroup_axioms]
        new_open_normal_subgroup_open[OF K(1)] unfolding open_map_def by blast
    have image_open_normal:
      "new_open_normal_subgroup Q.N.Factor_Group
        Q.N.quotient_composition (Q.N.Class unit) ?QT (?q ` K)"
      by (rule QT.compact_open_normal_subgroupI[OF quotient_compact
        normal_image open_image])
    show "\<exists>L. new_open_normal_subgroup Q.N.Factor_Group
      Q.N.quotient_composition (Q.N.Class unit) ?QT L \<and> L
      \<subseteq> U"
      using image_open_normal K(2) by auto
  qed
  then show ?thesis
    by (simp add: Q.N.native_quotient_carrier
      new_quotient_multiplication_def
      Q.N.Class_unit_normal_subgroup)
qed

end
