theory Canonical_Finite_Quotient_System
  imports Finite_Quotients
begin

section \<open>The canonical system of finite quotients\<close>

abbreviation new_right_coset where
  "new_right_coset m N x \<equiv> coset_notation.Right_Coset m N x"
definition new_quotient_carrier where
  "new_quotient_carrier G m N = new_right_coset m N ` G"
definition new_quotient_multiplication where
  "new_quotient_multiplication G m u N =
    Monoid_congruence.quotient_composition G m (normal_subgroup.Congruence N G m u)"

context normal_subgroup
begin
lemma native_quotient_carrier:
  "new_quotient_carrier G composition K = Factor_Group"
  by (simp add: new_quotient_carrier_def Factor_Group_eq_Right_Cosets)
lemma native_quotient_group:
  "Group (new_quotient_carrier G composition K)
    (new_quotient_multiplication G composition unit K) K"
  using quotient.Group_axioms
  by (simp add: native_quotient_carrier
    new_quotient_multiplication_def Class_unit_normal_subgroup)
lemma native_quotient_class:
  "x \<in> G \<Longrightarrow> Class x = new_right_coset composition K x"
  by (simp add: Class_is_Left_Coset Left_equals_Right_coset)
lemma native_quotient_multiply:
  assumes "x \<in> G" "y \<in> G"
  shows "new_quotient_multiplication G composition unit K
    (new_right_coset composition K x) (new_right_coset composition K y) =
    new_right_coset composition K (composition x y)"
  using assms by (simp add: new_quotient_multiplication_def
    native_quotient_class[symmetric]
      Class_commutes_with_composition)
lemma native_quotient_unit:
  "new_right_coset composition K unit = K"
  using native_quotient_class[OF unit_closed] Class_unit_normal_subgroup by simp
end

definition new_open_normal_subgroups where
  "new_open_normal_subgroups G m u T = {N. new_open_normal_subgroup G m u T N}"
definition finite_quotient_order where
  "finite_quotient_order N M \<longleftrightarrow> M \<subseteq> N"
definition new_finite_quotient_bonding_map where
  "new_finite_quotient_bonding_map G m M N X =
    new_right_coset m N (SOME x. x \<in> G \<and> new_right_coset m M x = X)"

lemma nested_right_coset_subset:
  "M \<subseteq> N \<Longrightarrow> new_right_coset m M x \<subseteq> new_right_coset m N x"
  by (auto simp: coset_notation.Right_Coset_def)

lemma finite_quotient_bonding_map_coordinate:
  assumes M: "normal_subgroup M G m u" and N: "normal_subgroup N G m u"
    and MN: "M \<subseteq> N" and x: "x \<in> G"
  shows "new_finite_quotient_bonding_map G m M N (new_right_coset m M x) =
    new_right_coset m N x"
proof -
  interpret M: normal_subgroup M G m u by fact
  interpret N: normal_subgroup N G m u by fact
  let ?y = "SOME y. y \<in> G \<and> new_right_coset m M y = new_right_coset m M x"
  have y: "?y \<in> G \<and> new_right_coset m M ?y = new_right_coset m M x"
    by (rule someI[of _ x]) (simp add: x)
  have "M.Class ?y = M.Class x"
    using x y by (simp add: M.native_quotient_class)
  then have "(?y,x) \<in> M.Congruence"
    using x y by (simp add: M.Class_equivalence)
  then have "(?y,x) \<in> N.Congruence"
    using MN by (auto simp: M.Congruence_def N.Congruence_def)
  then have "N.Class ?y = N.Class x" by (rule N.Class_eq)
  then show ?thesis
    using x y by (simp add: new_finite_quotient_bonding_map_def
      N.native_quotient_class)
qed

lemma finite_quotient_bonding_map_spec:
  assumes M: "normal_subgroup M G m u" and N: "normal_subgroup N G m u"
    and MN: "M \<subseteq> N"
  shows "new_carrier_hom (new_quotient_carrier G m M)
    (new_quotient_multiplication G m u M) (new_quotient_carrier G m N)
    (new_quotient_multiplication G m u N) (new_finite_quotient_bonding_map G m M N)"
    and "\<And>x. x \<in> G \<Longrightarrow> new_finite_quotient_bonding_map G m M N
      (new_right_coset m M x) = new_right_coset m N x"
proof -
  interpret M: normal_subgroup M G m u by fact
  interpret N: normal_subgroup N G m u by fact
  show "new_carrier_hom (new_quotient_carrier G m M)
    (new_quotient_multiplication G m u M) (new_quotient_carrier G m N)
    (new_quotient_multiplication G m u N) (new_finite_quotient_bonding_map G m M N)"
    unfolding new_carrier_hom_def new_quotient_carrier_def
    by (auto simp: finite_quotient_bonding_map_coordinate[OF M N MN]
      M.native_quotient_multiply N.native_quotient_multiply)
  show "\<And>x. x \<in> G \<Longrightarrow> new_finite_quotient_bonding_map G m M N
    (new_right_coset m M x) = new_right_coset m N x"
    by (rule finite_quotient_bonding_map_coordinate[OF M N MN])
qed

lemma finite_quotient_bonding_map_exists:
  assumes "normal_subgroup M G m u" "normal_subgroup N G m u" "M \<subseteq> N"
  shows "\<exists>f. new_carrier_hom (new_quotient_carrier G m M)
    (new_quotient_multiplication G m u M) (new_quotient_carrier G m N)
    (new_quotient_multiplication G m u N) f \<and>
    (\<forall>x\<in>G. f (new_right_coset m M x) = new_right_coset m N x)"
  using finite_quotient_bonding_map_spec[OF assms] by blast

locale new_profinite_group_context =
  fixes G :: "'a set" and multiplication :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and unit :: 'a and T :: "'a topology"
  assumes profinite: "new_profinite_group G multiplication unit T"
begin
sublocale G: new_topological_group G multiplication unit T
  by (rule new_profinite_group_topological_group[OF profinite])

abbreviation indices where "indices \<equiv> new_open_normal_subgroups G multiplication unit T"
abbreviation Q where "Q \<equiv> new_quotient_carrier G multiplication"
abbreviation qm where "qm \<equiv> new_quotient_multiplication G multiplication unit"
abbreviation bond where "bond \<equiv>
  new_finite_quotient_bonding_map G multiplication"

lemma index_normal:
  "N \<in> indices \<Longrightarrow> normal_subgroup N G multiplication unit"
  by (simp add: new_open_normal_subgroups_def new_open_normal_subgroup_def)
lemma index_open_normal:
  "N \<in> indices \<Longrightarrow> new_open_normal_subgroup G multiplication unit T N"
  by (simp add: new_open_normal_subgroups_def)
lemma quotient_group:
  "N \<in> indices \<Longrightarrow> Group (Q N) (qm N) N"
  by (rule normal_subgroup.native_quotient_group[OF index_normal])
lemma quotient_finite:
  "N \<in> indices \<Longrightarrow> finite (Q N)"
  by (simp add: new_open_normal_subgroups_def
    new_open_normal_subgroup_def new_quotient_carrier_def)
lemma open_normal_subgroups_nonempty: "indices \<noteq> {}"
proof -
  obtain N where "new_open_normal_subgroup G multiplication unit T N"
    using new_profinite_group_open_normal_basis[OF profinite openin_topspace]
    by auto
  then show ?thesis by (auto simp: new_open_normal_subgroups_def)
qed

sublocale finite_quotients: new_surjective_inverse_system indices
  finite_quotient_order Q qm id
  "\<lambda>N. discrete_topology (Q N)" bond
proof (intro new_surjective_inverse_system.intro new_inverse_system.intro
    new_surjective_inverse_system_axioms.intro)
  show "indices \<noteq> {}" by (rule open_normal_subgroups_nonempty)
  show "\<And>N. N \<in> indices \<Longrightarrow> finite_quotient_order N N"
    by (simp add: finite_quotient_order_def)
  show "\<And>N M L. N \<in> indices \<Longrightarrow> M \<in> indices \<Longrightarrow> L \<in> indices \<Longrightarrow>
    finite_quotient_order N M \<Longrightarrow> finite_quotient_order M L \<Longrightarrow> finite_quotient_order N L"
    by (auto simp: finite_quotient_order_def)
  show "\<And>N M. N \<in> indices \<Longrightarrow> M \<in> indices \<Longrightarrow>
    \<exists>L\<in>indices. finite_quotient_order N L \<and> finite_quotient_order M L"
  proof -
    fix N M assume N: "N \<in> indices" and M: "M \<in> indices"
    have "N \<inter> M \<in> indices"
      using G.open_normal_subgroup_intersection[OF profinite index_open_normal[OF N] index_open_normal[OF M]]
      by (simp add: new_open_normal_subgroups_def)
    then show "\<exists>L\<in>indices. finite_quotient_order N L \<and> finite_quotient_order M L"
      by (intro bexI[of _ "N \<inter> M"]) (auto simp: finite_quotient_order_def)
  qed
  show "\<And>N. N \<in> indices \<Longrightarrow> Group (Q N) (qm N) (id N)"
    by (simp add: quotient_group)
  show "\<And>N. N \<in> indices \<Longrightarrow>
    new_topological_group (Q N) (qm N) (id N) (discrete_topology (Q N))"
    by (simp add: Group.discrete_new_topological_group quotient_group)
  show "\<And>N M. N \<in> indices \<Longrightarrow> M \<in> indices \<Longrightarrow> finite_quotient_order N M \<Longrightarrow>
    group_homomorphism (restrict (bond M N) (Q M)) (Q M) (qm M) (id M) (Q N) (qm N) (id N)"
  proof -
    fix N M assume N: "N \<in> indices" and M: "M \<in> indices"
      and order: "finite_quotient_order N M"
    have subset: "M \<subseteq> N" using order by (simp only: finite_quotient_order_def)
    have hom: "new_carrier_hom (Q M) (qm M) (Q N) (qm N) (bond M N)"
      by (rule finite_quotient_bonding_map_spec(1)
          [OF index_normal[OF M] index_normal[OF N] subset])
    show "group_homomorphism (restrict (bond M N) (Q M))
        (Q M) (qm M) (id M) (Q N) (qm N) (id N)"
      using hom by (simp only: id_apply
          new_carrier_hom_native_iff[OF quotient_group[OF M] quotient_group[OF N]])
  qed
  show "\<And>N M. N \<in> indices \<Longrightarrow> M \<in> indices \<Longrightarrow> finite_quotient_order N M \<Longrightarrow>
    continuous_map (discrete_topology (Q M)) (discrete_topology (Q N)) (bond M N)"
  proof -
    fix N M assume N: "N \<in> indices" and M: "M \<in> indices"
      and order: "finite_quotient_order N M"
    have subset: "M \<subseteq> N" using order by (simp only: finite_quotient_order_def)
    have hom: "new_carrier_hom (Q M) (qm M) (Q N) (qm N) (bond M N)"
      by (rule finite_quotient_bonding_map_spec(1)
          [OF index_normal[OF M] index_normal[OF N] subset])
    show "continuous_map (discrete_topology (Q M)) (discrete_topology (Q N)) (bond M N)"
      using hom by (auto simp: continuous_map_from_discrete_topology
        new_carrier_hom_def Pi_iff)
  qed
  show "\<And>N X. N \<in> indices \<Longrightarrow> X \<in> Q N \<Longrightarrow> bond N N X = X"
    using finite_quotient_bonding_map_coordinate[where G=G and
      m=multiplication and u=unit] index_normal
    by (auto simp: new_quotient_carrier_def)
  show "\<And>N M L X. N \<in> indices \<Longrightarrow> M \<in> indices \<Longrightarrow> L \<in> indices \<Longrightarrow>
    finite_quotient_order N M \<Longrightarrow> finite_quotient_order M L \<Longrightarrow> X \<in> Q L \<Longrightarrow>
    bond M N (bond L M X) = bond L N X"
    using finite_quotient_bonding_map_coordinate[where G=G and
      m=multiplication and u=unit] index_normal
    by (auto simp: new_quotient_carrier_def finite_quotient_order_def)
  show "\<And>N M. N \<in> indices \<Longrightarrow> M \<in> indices \<Longrightarrow> finite_quotient_order N M \<Longrightarrow>
    bond M N ` Q M = Q N"
    using finite_quotient_bonding_map_coordinate[where G=G and
      m=multiplication and u=unit] index_normal
    by (auto simp: new_quotient_carrier_def finite_quotient_order_def image_image)

qed

lemma canonical_bond_surjective:
  assumes "N \<in> indices" "M \<in> indices" "finite_quotient_order N M"
  shows "bond M N ` Q M = Q N"
  using finite_quotient_bonding_map_coordinate[OF index_normal[OF assms(2)]
      index_normal[OF assms(1)]] assms(3)
  by (auto simp: new_quotient_carrier_def finite_quotient_order_def image_image)

definition canonical_finite_quotient_map where
  "canonical_finite_quotient_map = finite_quotients.limit_lift (new_right_coset multiplication)"

lemma canonical_quotient_projection:
  assumes N: "N \<in> indices"
  shows "new_topological_group_hom G multiplication unit T
    (Q N) (qm N) N (discrete_topology (Q N)) (new_right_coset multiplication N)"
proof -
  interpret N: new_topological_normal_subgroup G multiplication unit T N
    by (rule new_topological_normal_subgroup.intro[OF
      G.new_topological_group_axioms index_normal[OF N]])
  have hom: "new_carrier_hom G multiplication (Q N) (qm N) (new_right_coset multiplication N)"
    using N.N.native_quotient_multiply
    by (auto simp: new_carrier_hom_def new_quotient_carrier_def)
  have topology: "new_quot_topology T
    (new_right_coset multiplication N) = discrete_topology (Q N)"
    using N.open_normal_quotient_discrete[OF index_open_normal[OF N]]
    by (simp add: N.N.native_quotient_carrier)
  show ?thesis
    using hom new_projection_continuous[of T "new_right_coset multiplication N"] topology
    by (simp add: new_topological_group_hom_def)
qed

lemma canonical_quotient_cone_compatible:
  assumes "N \<in> indices" "M \<in> indices" "finite_quotient_order N M" "g \<in> G"
  shows "bond M N (new_right_coset multiplication M g) = new_right_coset multiplication N g"
  using assms by (intro finite_quotient_bonding_map_coordinate[where u=unit])
    (auto simp: finite_quotient_order_def intro: index_normal)

lemma canonical_projection_native:
  assumes "N \<in> indices"
  shows "group_homomorphism (restrict (new_right_coset multiplication N) G)
    G multiplication unit (Q N) (qm N) N"
  using new_topological_group_homD(1)[OF
    canonical_quotient_projection[OF assms]]
  by (simp add: new_carrier_hom_native_iff[OF G.Group_axioms quotient_group[OF assms]])

lemma canonical_map_native_hom:
  "group_homomorphism (restrict canonical_finite_quotient_map G) G multiplication unit
    finite_quotients.limit_carrier finite_quotients.product.Pcomp
      finite_quotients.product.Punit"
  unfolding canonical_finite_quotient_map_def
  by (rule finite_quotients.limit_lift_hom[simplified id_apply, OF G.Group_axioms
        canonical_projection_native canonical_quotient_cone_compatible])

theorem canonical_finite_quotient_map_hom:
  "new_topological_group_hom G multiplication unit T
    finite_quotients.limit_carrier finite_quotients.product.Pcomp
      finite_quotients.product.Punit
    finite_quotients.limit_topology canonical_finite_quotient_map"
proof (rule new_topological_group_homI)
  show "new_carrier_hom G multiplication finite_quotients.limit_carrier
    finite_quotients.product.Pcomp canonical_finite_quotient_map"
    using canonical_map_native_hom
    by (simp add: new_carrier_hom_native_iff[OF G.Group_axioms
      finite_quotients.limit_group])
  show "continuous_map T finite_quotients.limit_topology
    canonical_finite_quotient_map"
    unfolding canonical_finite_quotient_map_def
    by (rule finite_quotients.limit_lift_continuous[simplified
      id_apply, OF G.group_is_space G.Group_axioms
          canonical_projection_native
          new_topological_group_homD(2)[OF canonical_quotient_projection]
          canonical_quotient_cone_compatible])
qed

lemma canonical_finite_quotient_map_coordinate:
  "N \<in> indices \<Longrightarrow> canonical_finite_quotient_map g N = new_right_coset multiplication N g"
  by (simp add: canonical_finite_quotient_map_def finite_quotients.limit_lift_def)

theorem canonical_finite_quotient_map_injective:
  "inj_on canonical_finite_quotient_map G"
proof -
  interpret f: group_homomorphism "restrict canonical_finite_quotient_map G" G multiplication unit
    finite_quotients.limit_carrier finite_quotients.product.Pcomp
      finite_quotients.product.Punit
    by (rule canonical_map_native_hom)
  have kernel: "f.Ker = {unit}"
  proof
    show "f.Ker \<subseteq> {unit}"
    proof
      fix g assume gK: "g \<in> f.Ker"
      have membership: "restrict canonical_finite_quotient_map G g =
          finite_quotients.product.Punit \<and> g \<in> G"
        using gK by (simp only: f.Ker_def Int_iff vimage_eq singleton_iff)
      have g: "g \<in> G" by (rule conjunct2[OF membership])
      have fg: "canonical_finite_quotient_map g = finite_quotients.product.Punit"
        using conjunct1[OF membership] by (simp only: restrict_apply'[OF g])
      show "g \<in> {unit}"
      proof (rule ccontr)
        assume "g \<notin> {unit}"
        then obtain N where N: "new_open_normal_subgroup G multiplication unit T N" "g \<notin> N"
          using new_profinite_open_normal_separates[OF profinite g] by blast
        have NI: "N \<in> indices" using N(1) by (simp add:
          new_open_normal_subgroups_def)
        have coset: "new_right_coset multiplication N g = N"
          using fun_cong[OF fg, of N] canonical_finite_quotient_map_coordinate[OF NI]
          by (simp add: finite_quotients.product.Punit_apply NI)
        interpret NN: normal_subgroup N G multiplication unit
          by (rule index_normal[OF NI])
        have "g \<in> new_right_coset multiplication N g"
          using NN.Class_self[OF g] by (simp add: NN.native_quotient_class[OF g])
        then show False using coset N(2) by simp
      qed
    qed
    show "{unit} \<subseteq> f.Ker" by auto
  qed
  have "inj_on (restrict canonical_finite_quotient_map G) G"
    by (rule iffD2[OF f.injective_iff_kernel_unit kernel])
  then show ?thesis by (simp add: inj_on_def)
qed

theorem canonical_finite_quotient_map_dense:
  "finite_quotients.limit_topology closure_of
      (canonical_finite_quotient_map ` G) =
    topspace finite_quotients.limit_topology"
  unfolding dense_intersects_open
proof (intro allI impI)
  fix U
  assume U:
    "openin finite_quotients.limit_topology U \<and>
      U \<noteq> {}"
  obtain x where xU: "x \<in> U"
    using U by blast
  obtain V where
      V_open:
        "openin
          (product_topology
            (\<lambda>N. discrete_topology (Q N))
            (indices))
          V"
    and U_eq: "U = finite_quotients.limit_carrier \<inter> V"
    using U xU
    unfolding finite_quotients.limit_topology_def
    by (auto simp: openin_subtopology)
  have x_limit: "x \<in> finite_quotients.limit_carrier"
    and xV: "x \<in> V"
    using xU U_eq by auto
  obtain X where
      x_basis:
        "x \<in> (\<Pi>\<^sub>E N\<in>indices. X N)"
    and X_open:
        "\<forall>N. openin
          (discrete_topology (Q N)) (X N)"
    and X_finite:
        "finite {N.
          X N \<noteq> topspace
            (discrete_topology (Q N))}"
    and basis_subset:
        "(\<Pi>\<^sub>E N\<in>indices. X N) \<subseteq> V"
    using product_topology_open_contains_basis[OF V_open xV]
    by blast
  let ?I = "indices"
  let ?J = "{N \<in> ?I.
    X N \<noteq> topspace
      (discrete_topology (Q N))}"
  have J_finite: "finite ?J"
    by (rule finite_subset[OF _ X_finite]) auto
  have J_subset: "?J \<subseteq> ?I"
    by simp
  obtain K where K: "K \<in> ?I"
    and upper: "\<forall>N\<in>?J. finite_quotient_order N K"
    using finite_quotients.finite_index_upper_bound
      [OF J_finite J_subset]
    by blast
  have x_product:
    "x \<in> finite_quotients.product.Pcarrier"
    using x_limit
    by (auto simp: finite_quotients.limit_carrier_def)
  have xK: "x K \<in> Q K"
    using x_product K by (auto simp: finite_quotients.product.Pcarrier_def)
  obtain g where g: "g \<in> G"
    and xK_eq: "x K = new_right_coset multiplication K g"
    using xK by (auto simp: new_quotient_carrier_def)
  have agreement:
    "canonical_finite_quotient_map g N = x N"
    if N: "N \<in> ?J" for N
  proof -
    have N_index: "N \<in> ?I"
      using N by simp
    have order: "finite_quotient_order N K"
      using upper N by blast
    have compatibility:
      "bond K N (x K) = x N"
      using x_limit N_index K order
      by (auto simp: finite_quotients.limit_carrier_def)
    have cone:
      "bond K N
          (new_right_coset multiplication K g) =
        new_right_coset multiplication N g"
      by (rule canonical_quotient_cone_compatible
          [OF N_index K order g])
    show ?thesis
      using compatibility cone xK_eq
        canonical_finite_quotient_map_coordinate[OF N_index]
      by simp
  qed
  have map_limit:
    "canonical_finite_quotient_map g \<in>
      finite_quotients.limit_carrier"
    using new_topological_group_homD(1)[OF canonical_finite_quotient_map_hom] g
    by (auto simp: new_carrier_hom_def)

  have map_product:
    "canonical_finite_quotient_map g \<in>
      finite_quotients.product.Pcarrier"
    using map_limit
    by (auto simp: finite_quotients.limit_carrier_def)
  have map_basis:
    "canonical_finite_quotient_map g \<in>
      (\<Pi>\<^sub>E N\<in>?I. X N)"
  proof -
    have coordinates:
      "canonical_finite_quotient_map g N \<in> X N"
      if N_index: "N \<in> ?I" for N
    proof (cases "N \<in> ?J")
      case True
      then have "canonical_finite_quotient_map g N = x N"
        by (rule agreement)
      moreover have "x N \<in> X N"
        using x_basis N_index by auto
      ultimately show ?thesis
        by simp
    next
      case False
      then have X_top:
        "X N =
          topspace (discrete_topology (Q N))"
        using N_index by simp
      have "canonical_finite_quotient_map g N \<in>
          Q N"
        using map_product N_index by (auto simp:
          finite_quotients.product.Pcarrier_def)
      then show ?thesis
        using X_top by simp
    qed
    show ?thesis
      using map_product coordinates
      by (auto simp: PiE_iff finite_quotients.product.Pcarrier_def)
  qed
  have map_V: "canonical_finite_quotient_map g \<in> V"
    using map_basis basis_subset by blast
  have map_U: "canonical_finite_quotient_map g \<in> U"
    using map_limit map_V U_eq by simp
  show "(canonical_finite_quotient_map ` G) \<inter> U \<noteq> {}"
    using g map_U by blast
qed

end


theorem canonical_finite_quotient_system:
  assumes "new_profinite_group G multiplication unit T"
  shows "new_surjective_inverse_system (new_open_normal_subgroups G multiplication unit T)
    finite_quotient_order (new_quotient_carrier G multiplication)
    (new_quotient_multiplication G multiplication unit) id
    (\<lambda>N. discrete_topology (new_quotient_carrier G multiplication N))
    (new_finite_quotient_bonding_map G multiplication)"
proof -
  interpret P: new_profinite_group_context G multiplication unit T
    by (unfold_locales; rule assms)
  show ?thesis by (rule P.finite_quotients.new_surjective_inverse_system_axioms)
qed

end
