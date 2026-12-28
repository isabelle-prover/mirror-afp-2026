theory LT_Idom_Correction
  imports LT_Algorithm
begin

section \<open>The ascending immediate-dominator correction\<close>

lemma lt_correct_step_frame:
  "x \<noteq> w \<Longrightarrow> lt_idom (lt_correct_step s w) x = lt_idom s x"
  by (auto simp: lt_correct_step_def split: option.splits)

lemma lt_correct_fold_frame:
  "x \<notin> set ws \<Longrightarrow> lt_idom (foldl lt_correct_step s ws) x = lt_idom s x"
  by (induction ws arbitrary: s) (auto simp: lt_correct_step_frame)

text \<open>The premise is the contract needed from the bucket pass. The proof
  below verifies the actual ascending correction loop. Establishing the
  contract for the reverse pass is a separate obligation.\<close>

theorem lt_final_correction:
  assumes provisional: "\<And>v. 0 < v \<Longrightarrow> v < n \<Longrightarrow> \<exists>u.
      lt_idom s v = Some u \<and>
      ((u = lt_semi s v \<and> idom u v) \<or>
       (u \<noteq> lt_semi s v \<and> 0 < u \<and> u < v \<and>
        (\<forall>d. idom d u \<longleftrightarrow> idom d v)))"
    and positive: "0 < v" and bound: "v < n"
  shows "\<exists>d. lt_idom (foldl lt_correct_step s [1..<n]) v = Some d \<and> idom d v"
  using positive bound
proof (induction v rule: less_induct)
  case (less v)
  let ?result = "foldl lt_correct_step s [1..<n]"
  let ?prefix = "foldl lt_correct_step s [1..<v]"
  let ?next = "lt_correct_step ?prefix v"
  have split: "[1..<n] = [1..<v] @ [v..<n]"
    using upt_add_eq_append[of 1 v "n - v"] less.prems by simp
  have tail: "[v..<n] = v # [Suc v..<n]" using less.prems(2) by (rule upt_conv_Cons)
  have result: "?result = foldl lt_correct_step ?next [Suc v..<n]"
    by (simp only: split foldl_append tail foldl_Cons)
  have frame: "lt_idom ?result v = lt_idom ?next v"
    unfolding result by (rule lt_correct_fold_frame) simp
  have prefix: "lt_idom ?prefix v = lt_idom s v" by (rule lt_correct_fold_frame) simp
  from provisional[OF less.prems] obtain u where idom_value: "lt_idom s v = Some u"
    and alternatives: "(u = lt_semi s v \<and> idom u v) \<or>
       (u \<noteq> lt_semi s v \<and> 0 < u \<and> u < v \<and>
        (\<forall>d. idom d u \<longleftrightarrow> idom d v))" by blast
  show ?case
  proof (cases "u = lt_semi s v")
    case True
    have step: "lt_idom ?next v = Some u"
      using idom_value prefix True by (simp add: lt_correct_step_def)
    have "idom u v" using alternatives True by blast
    with step frame show ?thesis by auto
  next
    case False
    have up: "0 < u" and uv: "u < v" and same: "\<forall>d. idom d u \<longleftrightarrow> idom d v"
      using alternatives False by blast+
    have un: "u < n" using uv less.prems(2) by arith
    from less.IH[OF uv up un] obtain d where correct: "lt_idom ?result u = Some d"
      and idom: "idom d u" by blast
    have past: "lt_idom ?result u = lt_idom ?prefix u"
      unfolding split foldl_append by (rule lt_correct_fold_frame) (use uv in auto)
    have step: "lt_idom ?next v = lt_idom ?prefix u"
      using idom_value prefix False uv by (simp add: lt_correct_step_def)
    have "lt_idom ?result v = Some d" using frame step past correct by simp
    moreover have "idom d v" using same idom by blast
    ultimately show ?thesis by blast
  qed
qed

end
