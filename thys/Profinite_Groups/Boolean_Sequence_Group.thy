theory Boolean_Sequence_Group
  imports Profinite_Group_Constructions
begin

section \<open>The profinite group of Boolean sequences\<close>

text \<open>
  The countable product of the group of order two is an infinite profinite
  group. Its finite quotients are given by restriction to initial segments:
  the quotient at length $n$ has $2^n$ elements. The kernels
  of these restrictions form a neighbourhood basis at the identity.
\<close>

abbreviation boolean_carrier :: "nat set \<Rightarrow> (nat \<Rightarrow> bool) set" where
  "boolean_carrier I \<equiv> group_family.Pcarrier I (\<lambda>_. UNIV :: bool set)"

abbreviation boolean_product :: "nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
    (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool)" where
  "boolean_product I \<equiv> group_family.Pcomp I (\<lambda>_ a b. a \<noteq> b)"

abbreviation boolean_unit :: "nat set \<Rightarrow> (nat \<Rightarrow> bool)" where
  "boolean_unit I \<equiv> group_family.Punit I (\<lambda>_. False)"

abbreviation boolean_topology :: "nat set \<Rightarrow> (nat \<Rightarrow> bool) topology" where
  "boolean_topology I \<equiv> product_topology (\<lambda>_. discrete_topology UNIV) I"

abbreviation boolean_prefix :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool)" where
  "boolean_prefix n x \<equiv> restrict x {..<n}"

definition boolean_prefix_kernel :: "nat \<Rightarrow> (nat \<Rightarrow> bool) set" where
  "boolean_prefix_kernel n = {x. \<forall>i<n. \<not> x i}"

lemma boolean_group: "Group (UNIV :: bool set) (\<noteq>) False"
proof (rule GroupI)
  fix a b c :: bool
  show "((a \<noteq> b) \<noteq> c) = (a \<noteq> (b \<noteq> c))"
    by blast
next
  fix a :: bool
  show "\<exists>b\<in>UNIV. (a \<noteq> b) = False \<and> (b \<noteq> a) = False"
    by (rule bexI[of _ a]) simp_all
qed simp_all

interpretation Boolean_Factors: group_family I "\<lambda>_. UNIV :: bool set"
  "\<lambda>_ a b. a \<noteq> b" "\<lambda>_. False" for I :: "nat set"
  by (rule group_family.intro) (rule boolean_group)

lemma boolean_product_group: "Group (boolean_carrier I) (boolean_product I) (boolean_unit I)"
  by (rule Boolean_Factors.Group_Pcarrier)

lemma boolean_carrier_UNIV: "boolean_carrier UNIV = UNIV"
  by (simp add: Boolean_Factors.Pcarrier_def PiE_UNIV_domain)

lemma topspace_boolean_topology: "topspace (boolean_topology I) = boolean_carrier I"
  by (simp add: topspace_product_topology Boolean_Factors.Pcarrier_def)

theorem profinite_boolean_product:
  "new_profinite_group (boolean_carrier I) (boolean_product I) (boolean_unit I)
    (boolean_topology I)"
  by (rule profinite_product)
     (rule finite_discrete_new_profinite_group[OF boolean_group], simp)

theorem infinite_boolean_sequences: "infinite (boolean_carrier UNIV)"
proof -
  let ?f = "\<lambda>i::nat. \<lambda>j. j = i"
  have "inj ?f"
  proof (rule injI)
    fix i j :: nat
    assume "?f i = ?f j"
    then have "?f i i = ?f j i" by (rule fun_cong)
    then show "i = j" by simp
  qed
  then have "infinite (?f ` UNIV)" by (simp add: finite_image_iff)
  moreover have "?f ` UNIV \<subseteq> boolean_carrier UNIV"
    by (simp add: boolean_carrier_UNIV)
  ultimately show ?thesis using finite_subset by blast
qed

lemma boolean_prefix_eq_iff:
  assumes "y \<in> boolean_carrier {..<n}"
  shows "boolean_prefix n x = y \<longleftrightarrow> (\<forall>i<n. x i = y i)"
proof
  assume eq: "boolean_prefix n x = y"
  show "\<forall>i<n. x i = y i"
  proof (intro allI impI)
    fix i
    assume "i < n"
    with fun_cong[OF eq, of i] show "x i = y i" by simp
  qed
next
  assume agree: "\<forall>i<n. x i = y i"
  have "y \<in> extensional {..<n}"
    using assms by (simp add: Boolean_Factors.Pcarrier_def PiE_iff)
  then show "boolean_prefix n x = y"
    by (rule extensionalityI[OF restrict_extensional]) (use agree in auto)
qed

lemma boolean_prefix_surjective:
  "boolean_prefix n ` boolean_carrier UNIV = boolean_carrier {..<n}"
proof
  show "boolean_prefix n ` boolean_carrier UNIV \<subseteq> boolean_carrier {..<n}"
    by (auto simp: Boolean_Factors.Pcarrier_def PiE_iff)
next
  show "boolean_carrier {..<n} \<subseteq> boolean_prefix n ` boolean_carrier UNIV"
  proof
    fix y assume y: "y \<in> boolean_carrier {..<n}"
    then have "boolean_prefix n y = y" by (simp add: boolean_prefix_eq_iff)
    then show "y \<in> boolean_prefix n ` boolean_carrier UNIV"
      by (metis UNIV_I boolean_carrier_UNIV image_eqI)
  qed
qed

lemma boolean_prefix_continuous:
  "continuous_map (boolean_topology UNIV) (discrete_topology (boolean_carrier {..<n}))
    (boolean_prefix n)"
proof (subst continuous_map_into_discrete_topology_iff, intro conjI ballI)
  show "boolean_prefix n ` topspace (boolean_topology UNIV) \<subseteq> boolean_carrier {..<n}"
    by (simp only: topspace_boolean_topology boolean_prefix_surjective subset_refl)
next
  fix y assume y: "y \<in> boolean_carrier {..<n}"
  let ?X = "\<lambda>i. if i < n then {y i} else UNIV"
  have coordinate: "x i \<in> ?X i \<longleftrightarrow> (i < n \<longrightarrow> x i = y i)" for x i
    by (cases "i < n") simp_all
  have fiber: "{x \<in> topspace (boolean_topology UNIV). boolean_prefix n x = y} =
      PiE UNIV ?X"
  proof (rule set_eqI)
    fix x
    show "x \<in> {x \<in> topspace (boolean_topology UNIV). boolean_prefix n x = y}
        \<longleftrightarrow> x \<in> PiE UNIV ?X"
      by (simp only: topspace_boolean_topology boolean_carrier_UNIV UNIV_I mem_Collect_eq
          simp_thms boolean_prefix_eq_iff[OF y] PiE_UNIV_domain Pi_iff ball_UNIV coordinate)
  qed
  show "openin (boolean_topology UNIV)
      {x \<in> topspace (boolean_topology UNIV). boolean_prefix n x = y}"
    unfolding fiber
  proof (rule product_topology_basis)
    show "\<And>i. openin (discrete_topology UNIV) (?X i)"
      by simp
    show "finite {i. ?X i \<noteq> topspace (discrete_topology UNIV)}"
      by (rule finite_subset[OF _ finite_lessThan[of n]]) auto
  qed
qed

theorem boolean_prefix_finite_quotient:
  "new_topological_group_hom (boolean_carrier UNIV) (boolean_product UNIV) (boolean_unit UNIV)
    (boolean_topology UNIV) (boolean_carrier {..<n}) (boolean_product {..<n}) (boolean_unit {..<n})
    (discrete_topology (boolean_carrier {..<n})) (boolean_prefix n)"
  "quotient_map (boolean_topology UNIV) (discrete_topology (boolean_carrier {..<n}))
    (boolean_prefix n)"
  "finite (boolean_carrier {..<n})"
  "card (boolean_carrier {..<n}) = 2 ^ n"
proof -
  show "new_topological_group_hom
    (boolean_carrier UNIV) (boolean_product UNIV) (boolean_unit UNIV) (boolean_topology UNIV)
    (boolean_carrier {..<n}) (boolean_product {..<n}) (boolean_unit {..<n})
    (discrete_topology (boolean_carrier {..<n})) (boolean_prefix n)"
  proof (rule new_topological_group_homI[OF _ boolean_prefix_continuous])
    show "new_carrier_hom (boolean_carrier UNIV) (boolean_product UNIV)
      (boolean_carrier {..<n}) (boolean_product {..<n}) (boolean_prefix n)"
      unfolding new_carrier_hom_def
    proof (intro conjI ballI)
      show "boolean_prefix n ` boolean_carrier UNIV \<subseteq> boolean_carrier {..<n}"
        by (simp only: boolean_prefix_surjective subset_refl)
      fix x y
      assume "x \<in> boolean_carrier UNIV" "y \<in> boolean_carrier UNIV"
      show "boolean_prefix n (boolean_product UNIV x y) =
          boolean_product {..<n} (boolean_prefix n x) (boolean_prefix n y)"
        unfolding Boolean_Factors.Pcomp_def
        by (rule ext) (auto simp: restrict_def split: if_splits)
    qed
  qed
  show "quotient_map (boolean_topology UNIV) (discrete_topology (boolean_carrier {..<n}))
      (boolean_prefix n)"
  proof (rule continuous_closed_imp_quotient_map[OF boolean_prefix_continuous])
    show "closed_map (boolean_topology UNIV) (discrete_topology (boolean_carrier {..<n}))
      (boolean_prefix n)"
      unfolding closed_map_into_discrete_topology Pi_iff
    proof (intro ballI)
      fix x assume "x \<in> topspace (boolean_topology UNIV)"
      then have "boolean_prefix n x \<in> boolean_prefix n ` topspace (boolean_topology UNIV)"
        by (rule imageI)
      then show "boolean_prefix n x \<in> boolean_carrier {..<n}"
        by (simp only: topspace_boolean_topology boolean_prefix_surjective)
    qed
    show "boolean_prefix n ` topspace (boolean_topology UNIV) =
        topspace (discrete_topology (boolean_carrier {..<n}))"
      by (simp only: topspace_boolean_topology topspace_discrete_topology boolean_prefix_surjective)
  qed
  show "finite (boolean_carrier {..<n})"
    by (simp add: Boolean_Factors.Pcarrier_def finite_PiE)
  show "card (boolean_carrier {..<n}) = 2 ^ n"
    by (simp add: Boolean_Factors.Pcarrier_def card_PiE prod_constant)
qed

theorem boolean_prefix_kernel_open_normal:
  "new_open_normal_subgroup (boolean_carrier UNIV) (boolean_product UNIV) (boolean_unit UNIV)
    (boolean_topology UNIV) (boolean_prefix_kernel n)"
proof -
  let ?G = "boolean_carrier UNIV"
  let ?H = "boolean_carrier {..<n}"
  interpret prefix: group_homomorphism "restrict (boolean_prefix n) ?G"
    ?G "boolean_product UNIV" "boolean_unit UNIV" ?H "boolean_product {..<n}" "boolean_unit {..<n}"
    by (rule new_carrier_hom_native_iff[OF boolean_product_group boolean_product_group, THEN iffD1])
       (rule new_topological_group_homD(1)[OF boolean_prefix_finite_quotient(1)])
  have top_group: "new_topological_group ?G (boolean_product UNIV) (boolean_unit UNIV)
      (boolean_topology UNIV)"
    by (rule new_profinite_group_topological_group[OF profinite_boolean_product])
  interpret G: new_topological_group ?G "boolean_product UNIV" "boolean_unit UNIV"
    "boolean_topology UNIV"
    by (rule top_group)
  have fiber: "prefix.Ker = {x \<in> ?G. boolean_prefix n x = boolean_unit {..<n}}"
  proof (rule set_eqI)
    fix x
    show "x \<in> prefix.Ker \<longleftrightarrow>
        x \<in> {x \<in> ?G. boolean_prefix n x = boolean_unit {..<n}}"
      by (cases "x \<in> ?G")
         (simp only: prefix.Ker_def Int_iff vimage_eq mem_Collect_eq singleton_iff
           restrict_apply if_True if_False simp_thms)+
  qed
  have unit: "boolean_unit {..<n} \<in> ?H"
    by (rule Boolean_Factors.Punit_closed)
  have kernel: "prefix.Ker = boolean_prefix_kernel n"
    unfolding fiber boolean_prefix_kernel_def
    by (simp only: boolean_prefix_eq_iff[OF unit])
       (simp add: boolean_carrier_UNIV Boolean_Factors.Punit_def)
  have open_kernel: "openin (boolean_topology UNIV) prefix.Ker"
    unfolding fiber
    by (rule finite_discrete_kernel_open[OF top_group
          boolean_product_group boolean_prefix_finite_quotient(3) prefix.group_homomorphism_axioms
          boolean_prefix_continuous])
  show ?thesis
    unfolding kernel[symmetric]
    by (rule G.compact_open_normal_subgroupI
        [OF new_profinite_group_compact[OF profinite_boolean_product]
            prefix.kernel.normal_subgroup_axioms open_kernel])
qed

theorem boolean_prefix_kernel_basis:
  assumes "openin (boolean_topology UNIV) U" "boolean_unit UNIV \<in> U"
  obtains n where "boolean_prefix_kernel n \<subseteq> U"
proof -
  obtain X where X:
    "boolean_unit UNIV \<in> PiE UNIV X"
    "finite {i. X i \<noteq> topspace (discrete_topology UNIV :: bool topology)}"
    "PiE UNIV X \<subseteq> U"
    using product_topology_open_contains_basis[OF assms] by blast
  then obtain n where n: "{i. X i \<noteq> UNIV} \<subseteq> {..<n}"
    by (auto simp: finite_nat_iff_bounded)
  have zero: "False \<in> X i" for i
    using X(1) by (auto simp: Boolean_Factors.Punit_def PiE_UNIV_domain Pi_iff)
  have "boolean_prefix_kernel n \<subseteq> PiE UNIV X"
  proof
    fix x assume x: "x \<in> boolean_prefix_kernel n"
    have "x i \<in> X i" for i
    proof (cases "i < n")
      case True
      with x show ?thesis by (simp add: boolean_prefix_kernel_def zero)
    next
      case False
      with n have "X i = UNIV" by blast
      then show ?thesis by simp
    qed
    then show "x \<in> PiE UNIV X" by (simp add: PiE_UNIV_domain Pi_iff)
  qed
  also have "... \<subseteq> U" by (rule X(3))
  finally show thesis by (rule that)
qed

theorem boolean_prefix_separates:
  assumes "x \<noteq> y"
  obtains n where "boolean_prefix n x \<noteq> boolean_prefix n y"
proof -
  obtain i where "x i \<noteq> y i"
    using assms by (auto simp: fun_eq_iff)
  then have "boolean_prefix (Suc i) x i \<noteq> boolean_prefix (Suc i) y i"
    by simp
  then show thesis by (intro that[of "Suc i"]) (metis fun_cong)
qed

end
