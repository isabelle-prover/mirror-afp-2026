section \<open>The topological universal property of inverse limits\<close>

theory Topological_Inverse_Limits
  imports "HOL-Analysis.Abstract_Topological_Spaces"
begin

text \<open>
  The universal property of an inverse limit is a consequence of the product
  topology and the subspace of compatible tuples. No algebraic structure,
  compactness, separation, nonemptiness, or directedness is needed for this
  argument. We formulate it for an arbitrary diagram of bonding maps
  indexed by a relation. In particular, it applies to inverse systems of
  topological spaces, including systems with empty spaces or an empty
  index set. Maps are compared on the topspace of their source.
\<close>

locale topological_inverse_diagram =
  fixes I :: "'i set"
    and r :: "'i \<Rightarrow> 'i \<Rightarrow> bool"
    and T :: "'i \<Rightarrow> 'a topology"
    and bond :: "'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> 'a"
begin

definition space_limit :: "('i \<Rightarrow> 'a) set" where
  "space_limit = {x \<in> topspace (product_topology T I).
    \<forall>i\<in>I. \<forall>j\<in>I. r i j \<longrightarrow> bond j i (x j) = x i}"

definition space_limit_topology :: "('i \<Rightarrow> 'a) topology" where
  "space_limit_topology = subtopology (product_topology T I) space_limit"

lemma space_limit_subset:
  "space_limit \<subseteq> topspace (product_topology T I)"
  by (simp add: space_limit_def)

lemma space_limit_topspace [simp]:
  "topspace space_limit_topology = space_limit"
  unfolding space_limit_topology_def using space_limit_subset by auto

lemma space_limit_projection:
  assumes "i \<in> I"
  shows "continuous_map space_limit_topology (T i) (\<lambda>x. x i)"
  unfolding space_limit_topology_def
  by (rule continuous_map_from_subtopology)
     (rule continuous_map_product_projection[OF assms])

lemma space_limit_compatible:
  assumes "x \<in> topspace space_limit_topology" "i \<in> I" "j \<in> I" "r i j"
  shows "bond j i (x j) = x i"
  using assms by (auto simp: space_limit_def)

definition space_lift :: "('i \<Rightarrow> 'b \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> ('i \<Rightarrow> 'a)" where
  "space_lift f x = (\<lambda>i\<in>I. f i x)"

lemma space_lift_projection:
  "i \<in> I \<Longrightarrow> space_lift f x i = f i x"
  by (simp add: space_lift_def)

lemma space_lift_continuous:
  assumes cone: "\<And>i. i \<in> I \<Longrightarrow> continuous_map U (T i) (f i)"
    and compatible:
      "\<And>i j x. \<lbrakk>i \<in> I; j \<in> I; r i j; x \<in> topspace U\<rbrakk>
        \<Longrightarrow> bond j i (f j x) = f i x"
  shows "continuous_map U space_limit_topology (space_lift f)"
proof -
  have product_cont: "continuous_map U (product_topology T I) (space_lift f)"
    using cone by (auto simp: continuous_map_componentwise space_lift_def extensional_def)
  have product_range: "space_lift f ` topspace U \<subseteq> topspace (product_topology T I)"
    by (rule continuous_map_image_subset_topspace[OF product_cont])
  have range: "space_lift f \<in> topspace U \<rightarrow> space_limit"
    using product_range compatible
    by (auto simp: space_limit_def space_lift_def Pi_iff)
  show ?thesis unfolding space_limit_topology_def
    by (rule continuous_map_into_subtopology[OF product_cont range])
qed

lemma space_lift_unique:
  assumes range: "g x \<in> space_limit"
    and coordinates: "\<And>i. i \<in> I \<Longrightarrow> g x i = f i x"
  shows "g x = space_lift f x"
proof (rule ext)
  fix i
  show "g x i = space_lift f x i"
  proof (cases "i \<in> I")
    case True
    then show ?thesis using coordinates by (simp add: space_lift_def)
  next
    case False
    have "g x \<in> extensional I"
      using range by (auto simp: space_limit_def PiE_iff)
    then show ?thesis using False by (simp add: space_lift_def extensional_def)
  qed
qed

theorem topological_inverse_limit_universal:
  assumes cone: "\<And>i. i \<in> I \<Longrightarrow> continuous_map U (T i) (f i)"
    and compatible:
      "\<And>i j x. \<lbrakk>i \<in> I; j \<in> I; r i j; x \<in> topspace U\<rbrakk>
        \<Longrightarrow> bond j i (f j x) = f i x"
  shows "\<exists>g. continuous_map U space_limit_topology g
    \<and> (\<forall>i\<in>I. \<forall>x\<in>topspace U. g x i = f i x)
    \<and> (\<forall>g'. continuous_map U space_limit_topology g'
      \<longrightarrow> (\<forall>i\<in>I. \<forall>x\<in>topspace U. g' x i = f i x)
      \<longrightarrow> (\<forall>x\<in>topspace U. g' x = g x))"
proof -
  have lift_cont: "continuous_map U space_limit_topology (space_lift f)"
    by (rule space_lift_continuous[OF cone compatible])
  have unique: "g' x = space_lift f x"
    if g': "continuous_map U space_limit_topology g'"
      and coordinates: "\<forall>i\<in>I. \<forall>x\<in>topspace U. g' x i = f i x"
      and x: "x \<in> topspace U" for g' x
  proof (rule space_lift_unique)
    show "g' x \<in> space_limit"
      using continuous_map_image_subset_topspace[OF g'] x by auto
    show "g' x i = f i x" if "i \<in> I" for i
      using coordinates that x by blast
  qed
  show ?thesis
    using lift_cont space_lift_projection unique by (smt (cvc5, best))
qed

text \<open>
  For maps normalized off the source topspace, uniqueness is literal
  equality of functions, not merely pointwise equality on the source.
\<close>

theorem topological_inverse_limit_unique_restricted:
  assumes cone: "\<And>i. i \<in> I \<Longrightarrow> continuous_map U (T i) (f i)"
    and compatible:
      "\<And>i j x. \<lbrakk>i \<in> I; j \<in> I; r i j; x \<in> topspace U\<rbrakk>
        \<Longrightarrow> bond j i (f j x) = f i x"
  shows "\<exists>!g. continuous_map U space_limit_topology g
    \<and> g \<in> extensional (topspace U)
    \<and> (\<forall>i\<in>I. \<forall>x\<in>topspace U. g x i = f i x)"
proof -
  let ?g = "restrict (space_lift f) (topspace U)"
  have lift: "continuous_map U space_limit_topology (space_lift f)"
    by (rule space_lift_continuous[OF cone compatible])
  have g_cont: "continuous_map U space_limit_topology ?g"
    by (rule continuous_map_eq[OF lift]) simp
  show ?thesis
  proof (rule ex1I[of _ ?g])
    show "continuous_map U space_limit_topology ?g \<and> ?g \<in> extensional (topspace U)
      \<and> (\<forall>i\<in>I. \<forall>x\<in>topspace U. ?g x i = f i x)"
      using g_cont by (auto simp: extensional_def restrict_def space_lift_def)
  next
    fix g
    assume h: "continuous_map U space_limit_topology g \<and> g \<in> extensional (topspace U)
      \<and> (\<forall>i\<in>I. \<forall>x\<in>topspace U. g x i = f i x)"
    show "g = ?g"
    proof (rule ext)
      fix x
      show "g x = ?g x"
      proof (cases "x \<in> topspace U")
        case True
        have range: "g x \<in> space_limit"
          using continuous_map_image_subset_topspace[OF h[THEN conjunct1]] True by auto
        have eq: "g x = space_lift f x"
          by (rule space_lift_unique[where g=g and x=x and f=f])
             (rule range, use h True in blast)
        show ?thesis using True eq by simp
      next
        case False
        then show ?thesis using h by (auto simp: extensional_def restrict_def)
      qed
    qed
  qed
qed

lemma empty_factor_space_limit:
  assumes "i \<in> I" "topspace (T i) = {}"
  shows "space_limit = {}"
  using assms by (auto simp: space_limit_def PiE_iff)

lemma empty_index_space_limit:
  assumes "I = {}"
  shows "space_limit = {\<lambda>i. undefined}"
proof -
  have "space_limit = {x \<in> topspace (product_topology T I).
      \<forall>i\<in>I. \<forall>j\<in>I. r i j \<longrightarrow> bond j i (x j) = x i}"
    by (rule space_limit_def)
  also have "... = {\<lambda>i. undefined}" using assms by simp
  finally show ?thesis .
qed

end

end