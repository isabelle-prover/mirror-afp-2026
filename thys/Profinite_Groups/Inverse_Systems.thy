section \<open>Inverse systems over explicit carriers and operations\<close>

theory Inverse_Systems
  imports Finite_Discrete_Groups
    "HOL-New_Algebra.Group_Family_Product"
begin

text \<open>Bonding maps retain their arbitrary values outside the carrier.  Only
  their restrictions are presented to the new algebra homomorphism locale.\<close>

locale new_inverse_system =
  fixes I :: "'i set"
    and r :: "'i \<Rightarrow> 'i \<Rightarrow> bool"
    and G :: "'i \<Rightarrow> 'a set"
    and multiplication :: "'i \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and unit :: "'i \<Rightarrow> 'a"
    and T :: "'i \<Rightarrow> 'a topology"
    and bond :: "'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes index_nonempty: "I \<noteq> {}"
    and index_refl: "i \<in> I \<Longrightarrow> r i i"
    and index_trans:
      "\<lbrakk>i \<in> I; j \<in> I; k \<in> I; r i j; r j k\<rbrakk> \<Longrightarrow> r i k"
    and index_directed:
      "\<lbrakk>i \<in> I; j \<in> I\<rbrakk> \<Longrightarrow> \<exists>k\<in>I. r i k \<and> r j k"
    and factor_group: "i \<in> I \<Longrightarrow> Group (G i) (multiplication i) (unit i)"
    and factor_topological_group:
      "i \<in> I \<Longrightarrow> new_topological_group (G i) (multiplication i) (unit i) (T i)"
    and bond_hom:
      "\<lbrakk>i \<in> I; j \<in> I; r i j\<rbrakk> \<Longrightarrow>
        group_homomorphism (restrict (bond j i) (G j))
          (G j) (multiplication j) (unit j) (G i) (multiplication i) (unit i)"
    and bond_continuous:
      "\<lbrakk>i \<in> I; j \<in> I; r i j\<rbrakk> \<Longrightarrow> continuous_map (T j) (T i) (bond j i)"
    and bond_id: "\<lbrakk>i \<in> I; x \<in> G i\<rbrakk> \<Longrightarrow> bond i i x = x"
    and bond_comp:
      "\<lbrakk>i \<in> I; j \<in> I; k \<in> I; r i j; r j k; x \<in> G k\<rbrakk> \<Longrightarrow>
        bond j i (bond k j x) = bond k i x"
begin

sublocale product: group_family I G multiplication unit
  by (rule group_family.intro) (rule factor_group)

lemma bond_homomorphism:
  assumes "i \<in> I" "j \<in> I" "r i j"
  shows "new_carrier_hom (G j) (multiplication j) (G i) (multiplication i) (bond j i)"
  using bond_hom[OF assms]
    new_carrier_hom_native_iff[OF factor_group[OF assms(2)]
      factor_group[OF assms(1)]] by blast

lemma bond_closed:
  assumes "i \<in> I" "j \<in> I" "r i j" "x \<in> G j"
  shows "bond j i x \<in> G i"
proof -
  interpret h: group_homomorphism "restrict (bond j i) (G j)"
    "G j" "multiplication j" "unit j" "G i" "multiplication i" "unit i"
    by (rule bond_hom[OF assms(1-3)])
  show ?thesis using h.map_closed[OF assms(4)] assms(4) by simp
qed

lemma bond_unit:
  assumes "i \<in> I" "j \<in> I" "r i j"
  shows "bond j i (unit j) = unit i"
proof -
  interpret h: group_homomorphism "restrict (bond j i) (G j)"
    "G j" "multiplication j" "unit j" "G i" "multiplication i" "unit i"
    by (rule bond_hom[OF assms])
  show ?thesis using h.commutes_with_unit by simp
qed

lemma bond_multiplication:
  assumes "i \<in> I" "j \<in> I" "r i j" "x \<in> G j" "y \<in> G j"
  shows "bond j i (multiplication j x y) = multiplication i (bond j i x) (bond j i y)"
proof -
  interpret h: group_homomorphism "restrict (bond j i) (G j)"
    "G j" "multiplication j" "unit j" "G i" "multiplication i" "unit i"
    by (rule bond_hom[OF assms(1-3)])
  show ?thesis using h.commutes_with_composition[OF assms(4,5)] assms(4,5) by simp
qed

lemma bond_inverse:
  assumes "i \<in> I" "j \<in> I" "r i j" "x \<in> G j"
  shows "bond j i (Monoid.inverse (G j) (multiplication j) (unit j) x) =
    Monoid.inverse (G i) (multiplication i) (unit i) (bond j i x)"
proof -
  interpret h: group_homomorphism "restrict (bond j i) (G j)"
    "G j" "multiplication j" "unit j" "G i" "multiplication i" "unit i"
    by (rule bond_hom[OF assms(1-3)])
  show ?thesis
    using h.invertible_commutes_with_inverse[OF h.source.invertible[OF assms(4)] assms(4)]
      assms(4) by simp
qed

lemma product_inverse_component:
  assumes "x \<in> product.Pcarrier" "i \<in> I"
  shows "product.product.inverse x i = Monoid.inverse (G i) (multiplication i) (unit i) (x i)"
proof -
  interpret h: group_homomorphism "product.Pproj i"
    product.Pcarrier product.Pcomp product.Punit "G i" "multiplication i" "unit i"
    by (rule product.Pproj_hom[OF assms(2)])
  show ?thesis
    using h.invertible_commutes_with_inverse[OF
      product.product.invertible[OF assms(1)] assms(1)]
      assms(1) by (simp add: product.Pproj_apply)
qed

definition limit_carrier :: "('i \<Rightarrow> 'a) set" where
  "limit_carrier = {x \<in> product.Pcarrier.
    \<forall>i\<in>I. \<forall>j\<in>I. r i j \<longrightarrow> bond j i (x j) = x i}"

lemma limit_carrier_subset:
  "limit_carrier \<subseteq> product.Pcarrier"
  by (auto simp: limit_carrier_def)

lemma limit_unit:
  "product.Punit \<in> limit_carrier"
  using bond_unit
  by (auto simp: limit_carrier_def product.Punit_apply)

lemma limit_multiplication:
  assumes "x \<in> limit_carrier" "y \<in> limit_carrier"
  shows "product.Pcomp x y \<in> limit_carrier"
  using assms bond_multiplication
  by (auto simp: limit_carrier_def product.Pcomp_apply
      dest: product.Pcarrier_mem_component; metis
        product.Pcarrier_mem_component)

lemma limit_inverse:
  assumes "x \<in> limit_carrier"
  shows "product.product.inverse x \<in> limit_carrier"
proof -
  have xP: "x \<in> product.Pcarrier"
    using assms limit_carrier_subset by blast
  have equation:
    "bond j i (product.product.inverse x j) = product.product.inverse x i"
    if "i \<in> I" "j \<in> I" "r i j" for i j
    using bond_inverse[OF that product.Pcarrier_mem_component[OF xP that(2)]]
      assms that
    by (simp add: product_inverse_component[OF xP] limit_carrier_def)
  show ?thesis
    using xP equation by (auto simp: limit_carrier_def)
qed

lemma limit_subgroup:
  "Subgroup limit_carrier product.Pcarrier product.Pcomp product.Punit"
  by (rule product.product.subgroupI)
     (auto intro: limit_carrier_subset limit_unit limit_multiplication limit_inverse
       dest: subsetD[OF limit_carrier_subset])

lemma normalized_bond_id:
  assumes "i \<in> I"
  shows "restrict (bond i i) (G i) = restrict id (G i)"
  by (rule restrict_identity_on_carrier) (rule bond_id[OF assms])

lemma normalized_bond_comp:
  assumes "i \<in> I" "j \<in> I" "k \<in> I" "r i j" "r j k"
  shows "restrict ((restrict (bond j i) (G j)) \<circ> (restrict (bond k j) (G k))) (G k)
    = restrict (bond k i) (G k)"
  using bond_closed[OF assms(2,3,5)] bond_comp[OF assms]
  by (auto simp: restrict_def fun_eq_iff)

lemma finite_index_upper_bound:
  assumes "finite J" "J \<subseteq> I"
  shows "\<exists>k \<in> I. \<forall>i \<in> J. r i k"
  using assms
proof (induction J rule: finite_induct)
  case empty
  then show ?case
    using index_nonempty by blast
next
  case (insert i J)
  have iI: "i \<in> I" and JI: "J \<subseteq> I"
    using insert.prems by auto
  obtain k where kI: "k \<in> I" and k: "\<forall>j \<in> J. r j k"
    using insert.IH[OF JI] by blast
  obtain l where lI: "l \<in> I" and il: "r i l" and kl: "r k l"
    using index_directed[OF iI kI] by blast
  have "\<forall>j \<in> J. r j l"
    using JI k index_trans[OF _ kI lI _ kl] by blast
  then show ?case
    using lI il by blast
qed

lemma inverse_limit_nonempty:
  "limit_carrier \<noteq> {}"
  using limit_unit by blast

end

locale new_surjective_inverse_system = new_inverse_system I r G multiplication unit T bond
  for I :: "'i set" and r :: "'i \<Rightarrow> 'i \<Rightarrow> bool"
    and G :: "'i \<Rightarrow> 'a set"
    and multiplication :: "'i \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and unit :: "'i \<Rightarrow> 'a" and T :: "'i \<Rightarrow> 'a topology"
    and bond :: "'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> 'a" +
  assumes bond_surjective:
    "\<lbrakk>i \<in> I; j \<in> I; r i j\<rbrakk> \<Longrightarrow> bond j i ` G j = G i"

end
