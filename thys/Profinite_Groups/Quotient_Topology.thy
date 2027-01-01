(* General quotient topology and open product-map proofs adapted from the
   BSD-licensed AFP Topological_Groups entry by Niklas Krofta. *)
\<^marker>\<open>creator "Niklas Krofta"\<close>
section \<open>Native quotient topologies\<close>
theory Quotient_Topology
  imports Carrier_Topological_Group "HOL-Analysis.T1_Spaces"
begin
text \<open>The general quotient-topology construction is adapted from\linebreak
  Niklas Krofta's AFP entry Topological Groups. All group interfaces here are native
  HOL-New\_Algebra interfaces.\<close>
definition new_quot_topology :: "'a topology \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'b topology" where
"new_quot_topology T q = topology (\<lambda>U. U \<subseteq> q`(topspace T) \<and> openin T {x \<in> topspace T. q x \<in> U})"

lemma new_quot_topology_open:
  fixes T :: "'a topology" and q :: "'a \<Rightarrow> 'b"
  defines "openin_quot U \<equiv> U \<subseteq> q`(topspace T) \<and> openin T {x \<in> topspace T. q x \<in> U}"
  shows "openin (new_quot_topology T q) = openin_quot"
proof -
  have "istopology openin_quot"
  proof -
    have "openin_quot (U\<^sub>1 \<inter> U\<^sub>2)" if "openin_quot U\<^sub>1 \<and> openin_quot U\<^sub>2" for U\<^sub>1 U\<^sub>2
    proof -
      have "{x \<in> topspace T. q x \<in> U\<^sub>1 \<inter> U\<^sub>2} = {x \<in> topspace T. q x \<in> U\<^sub>1} \<inter> {x \<in> topspace T. q x \<in> U\<^sub>2}" by blast
      then show ?thesis using that unfolding openin_quot_def by auto
    qed
    moreover have "openin_quot (\<Union> \<U>)" if "\<forall>U\<in>\<U>. openin_quot U" for \<U>
    proof -
      have "{x \<in> topspace T. q x \<in> \<Union> \<U>} = \<Union> {{x \<in> topspace T. q x \<in> U} | U. U \<in> \<U>}" by blast
      then show ?thesis using that unfolding openin_quot_def by auto
    qed
    ultimately show ?thesis unfolding istopology_def by blast
  qed
  from topology_inverse'[OF this] show ?thesis using new_quot_topology_def unfolding openin_quot_def by metis
qed

lemma new_projection_quotient_map: "quotient_map T (new_quot_topology T q) q" 
proof (unfold quotient_map_def, intro conjI)
  have "openin (new_quot_topology T q) (q ` topspace T)" using
    new_quot_topology_open
    by (smt (verit) image_subset_iff mem_Collect_eq openin_subtopology_refl subsetI subtopology_superset)
  then show "q ` topspace T = topspace (new_quot_topology T q)"
    using new_quot_topology_open
    by (metis (no_types, opaque_lifting) openin_subset
      openin_topspace subset_antisym)
next
  show "\<forall>U \<subseteq> topspace (new_quot_topology T q).
       openin T {x \<in> topspace T. q x \<in> U} = openin (new_quot_topology T q) U"
    using new_quot_topology_open by (metis (mono_tags, lifting) openin_topspace order_trans)
qed

corollary new_quot_topology_topspace [simp]: "topspace (new_quot_topology T q) = q`(topspace T)"
  using new_projection_quotient_map quotient_imp_surjective_map by metis

corollary new_projection_continuous: "continuous_map T (new_quot_topology T q) q"
  using new_projection_quotient_map quotient_imp_continuous_map by fast

lemma new_open_map_prod_top:
  assumes "open_map T\<^sub>1 T\<^sub>3 f" and "open_map T\<^sub>2 T\<^sub>4 g"
  shows "open_map (prod_topology T\<^sub>1 T\<^sub>2) (prod_topology T\<^sub>3 T\<^sub>4) (\<lambda>(x, y). (f x, g y))"
proof (unfold open_map_def, standard, standard)
  let ?p = "\<lambda>(x, y). (f x, g y)"
  fix U assume "openin (prod_topology T\<^sub>1 T\<^sub>2) U"
  then obtain \<U> where h\<U>: "\<U> \<subseteq> {V \<times> W | V W. openin T\<^sub>1 V \<and> openin T\<^sub>2 W} \<and> \<Union> \<U> = U"
    unfolding openin_prod_topology union_of_def using arbitrary_def by auto
  then have "?p`U = \<Union> {?p`VW | VW. VW \<in> \<U>}" by blast
  then have "?p`U = \<Union> {?p`(V \<times> W) | V W. V \<times> W \<in> \<U> \<and> openin T\<^sub>1 V \<and> openin T\<^sub>2 W}" 
    using h\<U> by blast
  moreover have "?p`(V \<times> W) = (f`V) \<times> (g`W)" for V W by fast
  ultimately have "?p`U = \<Union> {(f`V) \<times> (g`W) | V W. V \<times> W \<in> \<U> \<and> openin T\<^sub>1 V \<and> openin T\<^sub>2 W}" by presburger
  moreover have "openin (prod_topology T\<^sub>3 T\<^sub>4) ((f`V) \<times> (g`W))" if "openin T\<^sub>1 V \<and> openin T\<^sub>2 W" for V W
    using openin_prod_Times_iff assms that open_map_def by metis
  ultimately show "openin (prod_topology T\<^sub>3 T\<^sub>4) (?p`U)" by fastforce
qed

context new_topological_group
begin

abbreviation right_coset where
  "right_coset H x \<equiv> coset_notation.Right_Coset multiplication H x"
abbreviation coset_topology where
  "coset_topology H \<equiv> new_quot_topology T (right_coset H)"

lemma left_translation_open:
  assumes a: "a \<in> G"
  shows "open_map T T (multiplication a)"
proof -
  have "homeomorphic_maps T T (multiplication a) (multiplication (inverse a))"
    using left_translation_continuous[OF a]
      left_translation_continuous[of "inverse a"] a
    by (auto simp: homeomorphic_maps_def associative
      invertible_left_inverse2 invertible_right_inverse2)
  then show ?thesis
    by (meson homeomorphic_maps_imp_map homeomorphic_imp_open_map)
qed

lemma right_translation_open:
  assumes a: "a \<in> G"
  shows "open_map T T (\<lambda>x. multiplication x a)"
proof -
  have "homeomorphic_maps T T (\<lambda>x. multiplication x a) (\<lambda>x. multiplication x (inverse a))"
    using right_translation_continuous[OF a]
      right_translation_continuous[of "inverse a"] a
    by (auto simp: homeomorphic_maps_def associative
      invertible_left_inverse2 invertible_right_inverse2)
  then show ?thesis
    by (meson homeomorphic_maps_imp_map homeomorphic_imp_open_map)
qed

lemma right_coset_eq_iff:
  assumes H: "Subgroup H G multiplication unit" and x: "x \<in> G" and y: "y \<in> G"
  shows "right_coset H x = right_coset H y \<longleftrightarrow> x \<in> right_coset H y"
proof -
  interpret H: Subgroup H G multiplication unit by fact
  have inclusion: "right_coset H u \<subseteq> right_coset H v"
    if u: "u \<in> right_coset H v" and v: "v \<in> G" for u v
  proof
    fix z assume "z \<in> right_coset H u"
    then obtain k where k: "k \<in> H" "z = multiplication k u"
      unfolding coset_notation.Right_Coset_def by blast
    obtain h where h: "h \<in> H" "u = multiplication h v"
      using u unfolding coset_notation.Right_Coset_def by blast
    have kh: "multiplication k h \<in> H" using k h by simp
    have "z = multiplication (multiplication k h) v"
      using k h v by (simp add: associative)
    then show "z \<in> right_coset H v"
      using kh unfolding coset_notation.Right_Coset_def by blast
  qed
  show ?thesis
  proof
    assume eq: "right_coset H x = right_coset H y"
    have "multiplication unit x \<in> right_coset H x"
      using H.sub.unit_closed unfolding coset_notation.Right_Coset_def by blast
    then show "x \<in> right_coset H y" using eq x by simp
  next
    assume member: "x \<in> right_coset H y"
    then obtain h where h: "h \<in> H" "x = multiplication h y"
      unfolding coset_notation.Right_Coset_def by blast
    have hi: "inverse h \<in> H" using h(1) by simp
    have reverse: "y = multiplication (inverse h) x"
      using h y by (simp add: invertible_left_inverse2
        del: H.subgroup_inverse_equality)
    have "y \<in> right_coset H x"
      using reverse hi unfolding coset_notation.Right_Coset_def by blast
    then show "right_coset H x = right_coset H y"
      using inclusion[OF member y] inclusion[OF _ x] by blast
  qed
qed

lemma coset_projection_open:
  assumes H: "Subgroup H G multiplication unit"
  shows "open_map T (coset_topology H) (right_coset H)"
proof (unfold open_map_def, intro allI impI)
  fix U assume U: "openin T U"
  interpret H: Subgroup H G multiplication unit by fact
  have UG: "U \<subseteq> G" using openin_subset[OF U] by simp
  have saturation:
    "{x \<in> G. right_coset H x \<in> right_coset H ` U} =
      (\<Union>h\<in>H. multiplication h ` U)"
  proof -
    have "{x \<in> G. right_coset H x \<in> right_coset H ` U} =
      {x \<in> G. \<exists>y\<in>U. x \<in> right_coset H y}"
      using UG right_coset_eq_iff[OF H] by blast
    also have "... = (\<Union>h\<in>H. multiplication h ` U)"
      using UG H.subset by (auto simp: coset_notation.Right_Coset_def)
    finally show ?thesis .
  qed
  have "openin T (multiplication h ` U)" if "h \<in> H" for h
    using left_translation_open H.subset that U unfolding open_map_def by blast
  then have "openin T {x \<in> G. right_coset H x \<in> right_coset H ` U}"
    unfolding saturation by auto
  then show "openin (coset_topology H) (right_coset H ` U)"
    using UG by (simp add: new_quot_topology_open image_mono)
qed

lemma right_coset_eq_iff_difference:
  assumes H: "Subgroup H G multiplication unit" and x: "x \<in> G" and y: "y \<in> G"
  shows "right_coset H x = right_coset H y \<longleftrightarrow> multiplication x (inverse y) \<in> H"
proof -
  interpret H: Subgroup H G multiplication unit by fact
  have "x \<in> right_coset H y \<longleftrightarrow> multiplication x (inverse y) \<in> H"
  proof
    assume "x \<in> right_coset H y"
    then obtain h where h: "h \<in> H" "x = multiplication h y"
      unfolding coset_notation.Right_Coset_def by blast
    then show "multiplication x (inverse y) \<in> H"
      using y by (simp add: associative)
  next
    assume h: "multiplication x (inverse y) \<in> H"
    have "x = multiplication (multiplication x (inverse y)) y"
      using x y by (simp add: associative)
    then show "x \<in> right_coset H y"
      using h unfolding coset_notation.Right_Coset_def by blast
  qed
  then show ?thesis using right_coset_eq_iff[OF H x y] by simp
qed

lemma difference_continuous:
  "continuous_map (prod_topology T T) T (\<lambda>(x,y). multiplication x (inverse y))"
proof -
  have "continuous_map (prod_topology T T) (prod_topology T T) (\<lambda>(x,y). (x,inverse y))"
    using inverse_continuous by (simp add: continuous_map_prod_top)
  from continuous_map_compose[OF this multiplication_continuous]
  show ?thesis by (simp add: o_def case_prod_unfold)
qed

lemma Hausdorff_coset_space:
  assumes H: "Subgroup H G multiplication unit" and closed: "closedin T H"
  shows "Hausdorff_space (coset_topology H)"
proof (unfold Hausdorff_space_def, intro allI impI)
  fix A B
  assume AB: "A \<in> topspace (coset_topology H) \<and>
    B \<in> topspace (coset_topology H) \<and> A \<noteq> B"
  then obtain x y where xy: "x \<in> G" "y \<in> G"
    and reps: "A = right_coset H x" "B = right_coset H y" by auto
  let ?W = "{p \<in> topspace (prod_topology T T).
    (case p of (u,v) \<Rightarrow> multiplication u (inverse v)) \<in> G - H}"
  have OH: "openin T (G - H)"
    using closed by (simp add: closedin_def)
  have OW: "openin (prod_topology T T) ?W"
    by (rule openin_continuous_map_preimage[OF difference_continuous OH])
  have "(x,y) \<in> ?W"
    using AB xy reps right_coset_eq_iff_difference[OF H xy]
    by (auto simp: topspace_prod_topology)
  from openin_prod_topology_alt[THEN iffD1, OF OW, rule_format, OF this]
  obtain U V where UV: "openin T U" "openin T V" "x \<in> U" "y \<in> V"
    "U \<times> V \<subseteq> ?W" by blast
  have disjoint: "disjnt (right_coset H ` U) (right_coset H ` V)"
  proof (rule ccontr)
    assume "\<not> disjnt (right_coset H ` U) (right_coset H ` V)"
    then obtain u v where uv: "u \<in> U" "v \<in> V"
      "right_coset H u = right_coset H v" unfolding disjnt_def by blast
    have "u \<in> G" "v \<in> G"
      using openin_subset[OF UV(1)] openin_subset[OF UV(2)] uv by auto
    then have "multiplication u (inverse v) \<in> H"
      using uv(3) right_coset_eq_iff_difference[OF H] by blast
    then show False using UV(5) uv by auto
  qed
  have "openin (coset_topology H) (right_coset H ` U)"
    "openin (coset_topology H) (right_coset H ` V)"
    using coset_projection_open[OF H] UV unfolding open_map_def by blast+
  then show "\<exists>U V. openin (coset_topology H) U \<and> openin (coset_topology H) V \<and>
    A \<in> U \<and> B \<in> V \<and> disjnt U V"
    using UV reps disjoint by blast
qed

end

locale new_topological_normal_subgroup =
  new_topological_group G multiplication unit T +
  N: normal_subgroup N G multiplication unit
  for G multiplication unit T N
begin

lemma class_is_right_coset:
  "x \<in> G \<Longrightarrow> N.Class x = right_coset N x"
  by (simp add: N.Class_is_Left_Coset N.Left_equals_Right_coset)

lemma factor_group_topspace [simp]:
  "topspace (coset_topology N) = N.Factor_Group"
  by (simp add: N.Factor_Group_eq_Right_Cosets)

lemma quotient_inverse_continuous:
  "continuous_map (coset_topology N) (coset_topology N) N.quotient.inverse"
proof -
  have C: "continuous_map T (coset_topology N) ((right_coset N) \<circ> inverse)"
    by (rule continuous_map_compose[OF inverse_continuous
      new_projection_continuous])
  have "continuous_map T (coset_topology N) (N.quotient.inverse \<circ> right_coset N)"
    by (rule continuous_map_eq[OF C])
       (simp add: class_is_right_coset[symmetric] N.Class_commutes_with_inverse)
  then show ?thesis
    by (rule continuous_compose_quotient_map[OF new_projection_quotient_map])
qed

lemma quotient_multiplication_continuous:
  "continuous_map (prod_topology (coset_topology N) (coset_topology N))
     (coset_topology N) (\<lambda>(x,y). N.quotient_composition x y)"
proof -
  let ?q = "right_coset N"
  let ?q2 = "\<lambda>(x,y). (?q x, ?q y)"
  let ?Q = "coset_topology N"
  have C: "continuous_map (prod_topology T T) (prod_topology ?Q ?Q) ?q2"
    by (simp add: continuous_map_prod_top new_projection_continuous)
  have O: "open_map (prod_topology T T) (prod_topology ?Q ?Q) ?q2"
    by (rule new_open_map_prod_top; rule coset_projection_open[OF
      N.Subgroup_axioms])
  have S: "?q2 ` topspace (prod_topology T T) = topspace (prod_topology ?Q ?Q)"
    by (auto simp: topspace_prod_topology N.Factor_Group_eq_Right_Cosets)
  have Q: "quotient_map (prod_topology T T) (prod_topology ?Q ?Q) ?q2"
    by (rule continuous_open_imp_quotient_map[OF C O S])
  have D: "continuous_map (prod_topology T T) ?Q
      (?q \<circ> (\<lambda>(x,y). multiplication x y))"
    by (rule continuous_map_compose[OF multiplication_continuous
      new_projection_continuous])
  have "continuous_map (prod_topology T T) ?Q
      ((\<lambda>(x,y). N.quotient_composition x y) \<circ> ?q2)"
    by (rule continuous_map_eq[OF D])
       (auto simp: topspace_prod_topology class_is_right_coset[symmetric]
         N.Class_commutes_with_composition)
  then show ?thesis by (rule continuous_compose_quotient_map[OF Q])
qed

lemma topological_quotient_group:
  "new_topological_group N.Factor_Group N.quotient_composition (N.Class unit)
    (coset_topology N)"
  unfolding new_topological_group_def new_topological_group_axioms_def
  using N.quotient.Group_axioms factor_group_topspace quotient_inverse_continuous
    quotient_multiplication_continuous by blast

end
end
