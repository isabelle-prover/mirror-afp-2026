theory Inverse_Limit_Topology
  imports Inverse_Systems Topological_Inverse_Limits
begin

context new_inverse_system
begin

definition limit_topology :: "('i \<Rightarrow> 'a) topology" where
  "limit_topology = subtopology (product_topology T I) limit_carrier"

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

sublocale topological_limit: topological_inverse_diagram I r T bond
  by unfold_locales

lemma topological_limit_carrier:
  "topological_limit.space_limit = limit_carrier"
  unfolding topological_limit.space_limit_def limit_carrier_def
  by (simp only: topspace_system_product)

lemma topological_limit_topology:
  "topological_limit.space_limit_topology = limit_topology"
  by (simp add: topological_limit.space_limit_topology_def topological_limit_carrier limit_topology_def)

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

theorem inverse_limit_topological_group:
  "new_topological_group limit_carrier product.Pcomp product.Punit limit_topology"
proof -
  interpret P: new_topological_group product.Pcarrier product.Pcomp product.Punit "product_topology T I"
    by (rule product_topological_group)
  show ?thesis
    unfolding limit_topology_def by (rule P.subgroup_topology[OF limit_subgroup])
qed

lemma limit_projection_continuous:
  assumes "i \<in> I"
  shows "continuous_map limit_topology (T i) (\<lambda>x. x i)"
  using topological_limit.space_limit_projection[OF assms]
  by (simp only: topological_limit_topology)

lemma limit_group:
  "Group limit_carrier product.Pcomp product.Punit"
proof -
  interpret L: Subgroup limit_carrier product.Pcarrier product.Pcomp product.Punit
    by (rule limit_subgroup)
  show ?thesis by (rule L.sub.Group_axioms)
qed

lemma limit_projection_hom:
  assumes "i \<in> I"
  shows "group_homomorphism (restrict (\<lambda>x. x i) limit_carrier)
    limit_carrier product.Pcomp product.Punit (G i) (multiplication i) (unit i)"
  unfolding restricted_group_homomorphism_iff[OF limit_group factor_group[OF assms]]
  using assms limit_carrier_subset product.Pcarrier_mem_component
  by (auto simp: product.Punit_apply product.Pcomp_apply)

definition limit_lift :: "('i \<Rightarrow> 'b \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> ('i \<Rightarrow> 'a)" where
  "limit_lift f h = (\<lambda>i\<in>I. f i h)"

lemma limit_lift_projection:
  "i \<in> I \<Longrightarrow> limit_lift f h i = f i h"
  by (simp add: limit_lift_def)

lemma topological_limit_lift:
  "topological_limit.space_lift f = limit_lift f"
  unfolding topological_limit.space_lift_def limit_lift_def
  by (rule refl)

text \<open>The lift into the underlying inverse-limit space requires
  only a continuous compatible cone; its source need not be a group.\<close>

lemma limit_lift_continuous_topological:
  assumes continuous: "\<And>i. i \<in> I \<Longrightarrow> continuous_map U (T i) (f i)"
    and compatible: "\<And>i j h. \<lbrakk>i \<in> I; j \<in> I; r i j; h \<in> topspace U\<rbrakk> \<Longrightarrow>
      bond j i (f j h) = f i h"
  shows "continuous_map U limit_topology (limit_lift f)"
  using topological_limit.space_lift_continuous[OF continuous compatible]
  by (simp only: topological_limit_topology topological_limit_lift)

lemma inverse_limit_lift_hom:
  assumes cone: "\<And>i. i \<in> I \<Longrightarrow>
      new_carrier_hom H composition_H (G i) (multiplication i) (f i)"
    and compatible: "\<And>i j h. \<lbrakk>i \<in> I; j \<in> I; r i j; h \<in> H\<rbrakk> \<Longrightarrow>
      bond j i (f j h) = f i h"
  shows "new_carrier_hom H composition_H limit_carrier product.Pcomp (limit_lift f)"
proof -
  have component: "f i h \<in> G i" if "i \<in> I" "h \<in> H" for i h
    using cone[OF that(1)] that(2) unfolding new_carrier_hom_def by blast
  have image: "limit_lift f ` H \<subseteq> limit_carrier"
    using component compatible
    by (auto simp: new_carrier_hom_def limit_lift_def
      limit_carrier_def product.Pcarrier_def PiE_iff
      image_subset_iff)
  have comp: "limit_lift f (composition_H x y) = product.Pcomp (limit_lift f x) (limit_lift f y)"
    if "x \<in> H" "y \<in> H" for x y
    using cone that
    by (auto simp: new_carrier_hom_def limit_lift_def product.Pcomp_def fun_eq_iff)
  show ?thesis using image comp by (simp add: new_carrier_hom_def)
qed

lemma limit_lift_hom:
  assumes source: "Group H composition_H unit_H"
    and cone: "\<And>i. i \<in> I \<Longrightarrow>
      group_homomorphism (restrict (f i) H) H composition_H unit_H
        (G i) (multiplication i) (unit i)"
    and compatible: "\<And>i j h. \<lbrakk>i \<in> I; j \<in> I; r i j; h \<in> H\<rbrakk> \<Longrightarrow>
      bond j i (f j h) = f i h"
  shows "group_homomorphism (restrict (limit_lift f) H)
    H composition_H unit_H limit_carrier product.Pcomp product.Punit"
proof -
  have laws: "f i ` H \<subseteq> G i \<and> f i unit_H = unit i \<and>
      (\<forall>x\<in>H. \<forall>y\<in>H. f i (composition_H x y) = multiplication i (f i x) (f i y))"
    if "i \<in> I" for i
    using cone[OF that]
      restricted_group_homomorphism_iff[OF source factor_group[OF that]] by blast
  have component: "f i h \<in> G i" if "i \<in> I" "h \<in> H" for i h
    using laws[OF that(1)] that(2) by blast
  have image: "limit_lift f ` H \<subseteq> limit_carrier"
    using component compatible
    by (auto simp: limit_lift_def limit_carrier_def
      product.Pcarrier_def PiE_iff image_subset_iff)
  have unit: "limit_lift f unit_H = product.Punit"
    using laws by (auto simp: limit_lift_def product.Punit_def fun_eq_iff)
  have comp: "limit_lift f (composition_H x y) = product.Pcomp (limit_lift f x) (limit_lift f y)"
    if "x \<in> H" "y \<in> H" for x y
    using laws that by (auto simp: limit_lift_def product.Pcomp_def fun_eq_iff)
  show ?thesis
    using image unit comp
    by (simp add: restricted_group_homomorphism_iff[OF source limit_group])
qed

lemma limit_lift_continuous:
  assumes space: "topspace U = H"
    and source: "Group H composition_H unit_H"
    and cone: "\<And>i. i \<in> I \<Longrightarrow>
      group_homomorphism (restrict (f i) H) H composition_H unit_H
        (G i) (multiplication i) (unit i)"
    and continuous: "\<And>i. i \<in> I \<Longrightarrow> continuous_map U (T i) (f i)"
    and compatible: "\<And>i j h. \<lbrakk>i \<in> I; j \<in> I; r i j; h \<in> H\<rbrakk> \<Longrightarrow>
      bond j i (f j h) = f i h"
  shows "continuous_map U limit_topology (limit_lift f)"
proof (rule limit_lift_continuous_topological[OF continuous])
  fix i j h
  assume i: "i \<in> I" and j: "j \<in> I" and ij: "r i j" and h: "h \<in> topspace U"
  have "h \<in> H" using h space by simp
  then show "bond j i (f j h) = f i h" by (rule compatible[OF i j ij])
qed

lemma limit_lift_unique:
  assumes range: "g ` H \<subseteq> limit_carrier"
    and coordinates: "\<And>i h. \<lbrakk>i \<in> I; h \<in> H\<rbrakk> \<Longrightarrow> g h i = f i h"
    and h: "h \<in> H"
  shows "g h = limit_lift f h"
proof -
  have member: "g h \<in> topological_limit.space_limit"
    using range h by (auto simp: topological_limit_carrier)
  have "g h = topological_limit.space_lift f h"
    by (rule topological_limit.space_lift_unique[where g=g and x=h and f=f])
       (rule member, use coordinates h in blast)
  then show ?thesis by (simp only: topological_limit_lift)
qed

lemma inverse_limit_projection:
  assumes "i \<in> I"
  shows "new_topological_group_hom limit_carrier product.Pcomp
    product.Punit limit_topology
    (G i) (multiplication i) (unit i) (T i) (\<lambda>x. x i)"
  using limit_projection_hom[OF assms] limit_projection_continuous[OF assms]
    new_carrier_hom_native_iff[OF limit_group factor_group[OF assms]]
  by (simp add: new_topological_group_hom_def)

theorem inverse_limit_universal:
  assumes source: "new_topological_group H composition_H unit_H U"
    and cone: "\<And>i. i \<in> I \<Longrightarrow>
      new_topological_group_hom H composition_H unit_H U (G i) (multiplication i) (unit i) (T i) (f i)"
    and compatible: "\<And>i j h. \<lbrakk>i \<in> I; j \<in> I; r i j; h \<in> H\<rbrakk> \<Longrightarrow>
      bond j i (f j h) = f i h"
  shows "\<exists>g. new_topological_group_hom H composition_H unit_H U
      limit_carrier product.Pcomp product.Punit limit_topology g
    \<and> (\<forall>i\<in>I. \<forall>h\<in>H. g h i = f i h)
    \<and> (\<forall>g'. new_topological_group_hom H composition_H unit_H U
      limit_carrier product.Pcomp product.Punit limit_topology g'
      \<longrightarrow> (\<forall>i\<in>I. \<forall>h\<in>H. g' h i = f i h)
      \<longrightarrow> (\<forall>h\<in>H. g' h = g h))"
proof -
  interpret H: new_topological_group H composition_H unit_H U by fact
  have cone_hom: "group_homomorphism (restrict (f i) H)
      H composition_H unit_H (G i) (multiplication i) (unit i)" if "i \<in> I" for i
    using new_topological_group_homD(1)[OF cone[OF that]]
      new_carrier_hom_native_iff[OF H.Group_axioms factor_group[OF that]] by blast
  have cone_cont: "continuous_map U (T i) (f i)" if "i \<in> I" for i
    by (rule new_topological_group_homD(2)[OF cone[OF that]])
  have lift_hom: "new_carrier_hom H composition_H limit_carrier product.Pcomp (limit_lift f)"
    using limit_lift_hom[OF H.Group_axioms cone_hom compatible]
      new_carrier_hom_native_iff[OF H.Group_axioms limit_group] by blast
  have lift_cont: "continuous_map U limit_topology (limit_lift f)"
    by (rule limit_lift_continuous[OF H.group_is_space H.Group_axioms cone_hom cone_cont compatible])
  have lift_top: "new_topological_group_hom H composition_H unit_H U
      limit_carrier product.Pcomp product.Punit limit_topology (limit_lift f)"
    by (rule new_topological_group_homI[OF lift_hom lift_cont])
  have unique: "g' h = limit_lift f h"
    if top: "new_topological_group_hom H composition_H unit_H U
        limit_carrier product.Pcomp product.Punit limit_topology g'"
      and coordinates: "\<forall>i\<in>I. \<forall>h\<in>H. g' h i = f i h"
      and h: "h \<in> H" for g' h
  proof (rule limit_lift_unique[OF _ _ h])
    show "g' ` H \<subseteq> limit_carrier"
      using top by (simp add: new_topological_group_hom_def new_carrier_hom_def)
    show "g' h i = f i h" if "i \<in> I" "h \<in> H" for i h
      using coordinates that by blast
  qed
  show ?thesis
    by (intro exI[where x = "limit_lift f"]) (metis (full_types) lift_top limit_lift_projection unique)
qed

lemma inverse_limit_closed:
  assumes factor_Hausdorff: "\<And>i. i \<in> I \<Longrightarrow> Hausdorff_space (T i)"
  shows "closedin (product_topology T I) limit_carrier"
proof -
  let ?P = "product_topology T I"
  let ?C =
    "\<lambda>i j. if r i j
      then {x \<in> topspace ?P. bond j i (x j) = x i}
      else topspace ?P"
  have constraint_closed: "closedin ?P (?C i j)"
    if iI: "i \<in> I" and jI: "j \<in> I" for i j
  proof -
    show ?thesis
    proof (cases "r i j")
      case True
      have proj_j: "continuous_map ?P (T j) (\<lambda>x. x j)"
        by (rule continuous_map_product_projection[OF jI])
      have bond_eval:
        "continuous_map ?P (T i) (\<lambda>x. bond j i (x j))"
      proof -
        have "continuous_map ?P (T i) (bond j i \<circ> (\<lambda>x. x j))"
          by (rule continuous_map_compose
              [where X' = "T j", OF proj_j
                bond_continuous[OF iI jI True]])
        then show ?thesis
          by (simp add: o_def)
      qed
      have proj_i: "continuous_map ?P (T i) (\<lambda>x. x i)"
        by (rule continuous_map_product_projection[OF iI])
      have "closedin ?P
          {x \<in> topspace ?P. bond j i (x j) = x i}"
        by (rule closedin_continuous_maps_eq
            [OF factor_Hausdorff[OF iI] bond_eval proj_i])
      then show ?thesis
        using True by simp
    next
      case False
      then show ?thesis
        by (smt (cvc5, interleave) closedin_topspace)
    qed
  qed
  have constraints_closed:
    "closedin ?P (\<Inter>i\<in>I. \<Inter>j\<in>I. ?C i j)"
  proof (rule closedin_INT[OF index_nonempty])
    fix i
    assume iI: "i \<in> I"
    show "closedin ?P (\<Inter>j\<in>I. ?C i j)"
    proof (rule closedin_INT[OF index_nonempty])
      fix j
      assume "j \<in> I"
      then show "closedin ?P (?C i j)"
        by (rule constraint_closed[OF iI])
    qed
  qed
  moreover have
    "(\<Inter>i\<in>I. \<Inter>j\<in>I. ?C i j) = limit_carrier"
  proof (rule Set.set_eqI)
    fix x
    show "x \<in> (\<Inter>i\<in>I. \<Inter>j\<in>I. ?C i j)
        \<longleftrightarrow> x \<in> limit_carrier"
    proof
      assume x: "x \<in> (\<Inter>i\<in>I. \<Inter>j\<in>I. ?C i j)"
      obtain k where kI: "k \<in> I"
        using index_nonempty by blast
      have xCkk: "x \<in> ?C k k"
        using x kI by auto
      have xtop: "x \<in> topspace ?P"
        using xCkk index_refl[OF kI]
        by (simp only: if_True mem_Collect_eq)
      have xc: "x \<in> product.Pcarrier"
        using xtop topspace_system_product by simp
      have compat:
        "\<forall>i\<in>I. \<forall>j\<in>I.
          r i j \<longrightarrow> bond j i (x j) = x i"
      proof (intro ballI impI)
        fix i j
        assume iI: "i \<in> I" and jI: "j \<in> I" and ij: "r i j"
        have "x \<in> ?C i j"
          using x iI jI by auto
        then show "bond j i (x j) = x i"
          using ij by simp
      qed
      show "x \<in> limit_carrier"
        using xc compat by (simp add: limit_carrier_def)
    next
      assume x: "x \<in> limit_carrier"
      have xc: "x \<in> product.Pcarrier"
        using x by (auto simp: limit_carrier_def)
      have xtop: "x \<in> topspace ?P"
        using xc topspace_system_product by simp
      show "x \<in> (\<Inter>i\<in>I. \<Inter>j\<in>I. ?C i j)"
        using x xtop by (auto simp: limit_carrier_def)
    qed
  qed
  ultimately show ?thesis
    by simp
qed

theorem inverse_limit_compact:
  assumes factor_compact:
      "\<And>i. i \<in> I \<Longrightarrow> compact_space (T i)"
    and factor_Hausdorff:
      "\<And>i. i \<in> I \<Longrightarrow> Hausdorff_space (T i)"
  shows "compact_space limit_topology"
proof -
  have product_compact: "compact_space (product_topology T I)"
    using compact_space_product_topology factor_compact by blast
  have "compactin (product_topology T I) limit_carrier"
    by (rule closedin_compact_space
        [OF product_compact inverse_limit_closed[OF factor_Hausdorff]])
  then show ?thesis
    unfolding limit_topology_def
    by (rule compact_space_subtopology)
qed

theorem inverse_limit_Hausdorff:
  assumes factor_Hausdorff:
    "\<And>i. i \<in> I \<Longrightarrow> Hausdorff_space (T i)"
  shows "Hausdorff_space limit_topology"
proof -
  have "Hausdorff_space (product_topology T I)"
    using Hausdorff_space_product_topology factor_Hausdorff by blast
  then show ?thesis
    unfolding limit_topology_def
    by (rule Hausdorff_space_subtopology)
qed


end

end
