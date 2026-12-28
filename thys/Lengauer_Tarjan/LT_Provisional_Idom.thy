theory LT_Provisional_Idom
  imports LT_Bucket_Semantics LT_Idom_Correction
begin

section \<open>The provisional immediate-dominator contract\<close>

definition lt_provisional_idom where
  "lt_provisional_idom idom s v \<longleftrightarrow> (\<exists>u. lt_idom s v = Some u \<and>
    ((u = lt_semi s v \<and> idom u v) \<or>
     (u \<noteq> lt_semi s v \<and> 0 < u \<and> u < v \<and>
      (\<forall>d. idom d u \<longleftrightarrow> idom d v))))"

lemma lt_correct_provisional:
  assumes "\<And>v. 0 < v \<Longrightarrow> v < n \<Longrightarrow> lt_provisional_idom idom s v"
    "0 < v" "v < n"
  shows "\<exists>d. lt_idom (foldl lt_correct_step s [1..<n]) v = Some d \<and> idom d v"
  by (rule lt_final_correction[OF _ assms(2,3)]) (use assms(1) in \<open>simp add: lt_provisional_idom_def\<close>)

lemma process_bucket_vertex_frame:
  "x \<noteq> v \<Longrightarrow> lt_idom (process_bucket_vertex fuel p t v) x = lt_idom t x"
  by (simp add: process_bucket_vertex_def lt_eval_def Let_def)

lemma process_bucket_fold_frame:
  "x \<notin> set vs \<Longrightarrow> lt_idom (foldl (process_bucket_vertex fuel p) t vs) x = lt_idom t x"
  by (induction vs arbitrary: t) (auto simp: process_bucket_vertex_frame)

lemma lt_provisional_idom_cong:
  "lt_idom t v = lt_idom q v \<Longrightarrow> lt_semi t v = lt_semi q v \<Longrightarrow>
    lt_provisional_idom idom t v \<longleftrightarrow> lt_provisional_idom idom q v"
  by (simp add: lt_provisional_idom_def)

lemma process_bucket_fold_provisional_frame:
  assumes "x \<notin> set vs" "lt_provisional_idom idom t x"
  shows "lt_provisional_idom idom (foldl (process_bucket_vertex fuel p) t vs) x"
  using assms process_bucket_fold_frame[OF assms(1)]
  by (simp add: lt_provisional_idom_def)

context numbered_LT_DFS
begin

lemma process_bucket_provisional:
  assumes positive: "0 < w" and wb: "w < n" and wv: "w \<le> v" and vb: "v < n"
    and bucket: "semi v = par w"
    and inv: "ranked_forest.lt_segments (processed_parent par [w..<n]) t"
    and keys: "\<And>x. w \<le> x \<Longrightarrow> x < n \<Longrightarrow> lt_semi t x = semi x"
  shows "lt_provisional_idom is_idom (process_bucket_vertex n (par w) t v) v"
proof -
  interpret reference: ranked_forest "processed_parent par [w..<n]"
    by (rule processed_parent_ranked) (use parent_rank_less positive in auto)
  obtain u q where eval: "lt_eval n v t = (u,q)" by (cases "lt_eval n v t") auto
  have fuel: "v \<le> n" using vb by arith
  from reference.lt_eval_segments[OF inv fuel] eval
  have member: "u \<in> set (reference.eval_path v)"
    and minimum: "\<forall>x\<in>set (reference.eval_path v). lt_semi t u \<le> lt_semi t x"
    and semi_q: "lt_semi q = lt_semi t" by auto
  have domain: "set (reference.eval_path v) = {x. par w < x \<and> (x,v) \<in> ancestor}"
    by (rule bucket_query_domain[OF positive wb wv vb])
  have threshold: "set (reference.eval_path v) = {x. w \<le> x \<and> (x,v) \<in> ancestor}"
    by (rule reverse_linked_eval_ancestors[OF positive wv vb])
  have linked: "processed_parent par [w..<n] v \<noteq> None"
    using wv vb by (simp add: processed_parent_def)
  have bounded: "x < n" if mem: "x \<in> set (reference.eval_path v)" for x
  proof -
    have "x \<in> set (reference.forest_path v)"
      using mem linked by (auto simp: reference.eval_path_def dest: in_set_butlastD)
    then have "x \<le> v" by (rule reference.forest_path_bound)
    with vb show ?thesis by arith
  qed
  have agree: "lt_semi t x = semi x" if mem: "x \<in> set (reference.eval_path v)" for x
  proof -
    have "w \<le> x" using mem by (simp only: threshold mem_Collect_eq)
    then show ?thesis by (rule keys[OF _ bounded[OF mem]])
  qed
  have ub: "u < n" by (rule bounded[OF member])
  have below: "semi v < u" and tree: "(u,v) \<in> ancestor" using member domain bucket by auto
  have key_u: "lt_semi t u = semi u" by (rule agree[OF member])
  have key_v: "lt_semi t v = semi v" by (rule keys[OF wv vb])
  have semantic_minimum: "semi u \<le> semi x"
    if xb: "x < n" and above: "semi v < x" and xv: "(x,v) \<in> ancestor" for x
  proof -
    have mem: "x \<in> set (reference.eval_path v)" using above xv domain bucket by auto
    have "lt_semi t u \<le> lt_semi t x" by (rule bspec[OF minimum mem])
    then show ?thesis by (simp only: key_u agree[OF mem])
  qed
  have vpos: "0 < v" using positive wv by arith
  have small: "semi v < v" by (rule parent_graph.semidominator_less[OF vpos vb])
  let ?result = "process_bucket_vertex n (par w) t v"
  have result: "lt_idom ?result v = Some (if semi u < semi v then u else par w)"
    using eval semi_q key_u key_v by (simp add: process_bucket_vertex_def Let_def)
  have result_key: "lt_semi ?result v = semi v" using key_v by simp
  show ?thesis
  proof (cases "semi u < semi v")
    case True
    have same: "\<forall>d. is_idom d v \<longleftrightarrow> is_idom d u"
      by (intro allI) (rule minimum_semidominator_idoms[OF vb small ub below tree semantic_minimum])
    have uv: "u < v" by (rule correction_precedes_target[OF tree ub vb True])
    have up: "0 < u" using below by arith
    show ?thesis using result result_key True below uv up same
      unfolding lt_provisional_idom_def by auto
  next
    case False
    have lower: "semi v \<le> semi x" if "x < n" "semi v < x" "(x,v) \<in> ancestor" for x
      using semantic_minimum[OF that] False by arith
    have idom: "is_idom (semi v) v"
      by (rule semidominator_immediate[OF vb small lower])
    show ?thesis using result result_key False bucket idom
      unfolding lt_provisional_idom_def by auto
  qed
qed

lemma process_bucket_fold_provisional:
  assumes positive: "0 < w" and wb: "w < n"
    and members: "\<And>v. v \<in> set vs \<Longrightarrow> w \<le> v \<and> v < n \<and> semi v = par w"
    and inv: "ranked_forest.lt_segments (processed_parent par [w..<n]) t"
    and keys: "\<And>x. w \<le> x \<Longrightarrow> x < n \<Longrightarrow> lt_semi t x = semi x"
  shows "\<forall>v\<in>set vs. lt_provisional_idom is_idom (foldl (process_bucket_vertex n (par w)) t vs) v"
  using inv keys members
proof (induction vs arbitrary: t)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  let ?next = "process_bucket_vertex n (par w) t v"
  have head: "w \<le> v" "v < n" "semi v = par w" using Cons.prems(3)[of v] by simp_all
  have established: "lt_provisional_idom is_idom ?next v"
    by (rule process_bucket_provisional[OF positive wb head Cons.prems(1,2)])
  interpret reference: ranked_forest "processed_parent par [w..<n]"
    by (rule processed_parent_ranked) (use parent_rank_less positive in auto)
  have inv_next: "reference.lt_segments ?next"
    by (rule reference.process_bucket_preserves_segments[OF Cons.prems(1)])
  have keys_next: "lt_semi ?next x = semi x" if "w \<le> x" "x < n" for x
    using Cons.prems(2)[OF that] by simp
  have members_tail: "w \<le> x \<and> x < n \<and> semi x = par w" if "x \<in> set vs" for x
    using Cons.prems(3)[of x] that by simp
  have tail: "\<forall>x\<in>set vs. lt_provisional_idom is_idom
      (foldl (process_bucket_vertex n (par w)) ?next vs) x"
    by (rule Cons.IH[OF inv_next keys_next members_tail])
  show ?case
  proof (intro ballI)
    fix x assume member: "x \<in> set (v # vs)"
    show "lt_provisional_idom is_idom (foldl (process_bucket_vertex n (par w)) t (v # vs)) x"
    proof (cases "x \<in> set vs")
      case True with tail show ?thesis by simp
    next
      case False
      have xv: "x = v" using member False by simp
      have "lt_provisional_idom is_idom (foldl (process_bucket_vertex n (par w)) ?next vs) x"
        by (rule process_bucket_fold_provisional_frame[OF False]) (use established xv in simp)
      then show ?thesis by simp
    qed
  qed
qed

end

end
