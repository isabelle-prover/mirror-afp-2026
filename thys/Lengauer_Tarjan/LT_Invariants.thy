theory LT_Invariants
  imports LT_Algorithm
begin

section \<open>Invariants of the functional state\<close>

text \<open>All table entries of the numeric phase stay below the number of
  reachable vertices, and ancestor links decrease. These two invariants
  justify the index bounds and the termination of path compression in the
  list-level program, and they are reused by the operation counts.\<close>

definition lt_state_bounded :: "nat \<Rightarrow> lt_state \<Rightarrow> bool" where
  "lt_state_bounded k s \<longleftrightarrow> (\<forall>v<k.
    lt_semi s v < k \<and> lt_label s v < k \<and>
    (\<forall>p. lt_ancestor s v = Some p \<longrightarrow> p < k) \<and>
    (\<forall>d. lt_idom s v = Some d \<longrightarrow> d < k) \<and>
    set (lt_bucket s v) \<subseteq> {..<k})"

lemma lt_state_boundedD:
  assumes "lt_state_bounded k s" "v < k"
  shows "lt_semi s v < k" "lt_label s v < k"
    "lt_ancestor s v = Some p \<Longrightarrow> p < k"
    "lt_idom s v = Some d \<Longrightarrow> d < k"
    "set (lt_bucket s v) \<subseteq> {..<k}"
  using assms unfolding lt_state_bounded_def by blast+

lemma lt_bounded_update_semi:
  assumes bounded: "lt_state_bounded k s" and valid: "x<k"
  shows "lt_state_bounded k (s\<lparr>lt_semi := (lt_semi s)(v:=x)\<rparr>)"
  unfolding lt_state_bounded_def
proof (intro allI impI)
  fix i assume ib: "i<k"
  let ?t = "s\<lparr>lt_semi := (lt_semi s)(v:=x)\<rparr>"
  show "lt_semi ?t i<k \<and> lt_label ?t i<k \<and>
    (\<forall>p. lt_ancestor ?t i=Some p \<longrightarrow> p<k) \<and>
    (\<forall>d. lt_idom ?t i=Some d \<longrightarrow> d<k) \<and> set (lt_bucket ?t i) \<subseteq> {..<k}"
    using lt_state_boundedD[OF bounded ib] valid by auto
qed

lemma lt_bounded_update_label:
  assumes bounded: "lt_state_bounded k s" and valid: "x<k"
  shows "lt_state_bounded k (s\<lparr>lt_label := (lt_label s)(v:=x)\<rparr>)"
  unfolding lt_state_bounded_def
proof (intro allI impI)
  fix i assume ib: "i<k"
  let ?t = "s\<lparr>lt_label := (lt_label s)(v:=x)\<rparr>"
  show "lt_semi ?t i<k \<and> lt_label ?t i<k \<and>
    (\<forall>p. lt_ancestor ?t i=Some p \<longrightarrow> p<k) \<and>
    (\<forall>d. lt_idom ?t i=Some d \<longrightarrow> d<k) \<and> set (lt_bucket ?t i) \<subseteq> {..<k}"
    using lt_state_boundedD[OF bounded ib] valid by auto
qed

lemma lt_bounded_update_ancestor:
  assumes bounded: "lt_state_bounded k s" and valid: "\<forall>p. x=Some p \<longrightarrow> p<k"
  shows "lt_state_bounded k (s\<lparr>lt_ancestor := (lt_ancestor s)(v:=x)\<rparr>)"
  unfolding lt_state_bounded_def
proof (intro allI impI)
  fix i assume ib: "i<k"
  let ?t = "s\<lparr>lt_ancestor := (lt_ancestor s)(v:=x)\<rparr>"
  show "lt_semi ?t i<k \<and> lt_label ?t i<k \<and>
    (\<forall>p. lt_ancestor ?t i=Some p \<longrightarrow> p<k) \<and>
    (\<forall>d. lt_idom ?t i=Some d \<longrightarrow> d<k) \<and> set (lt_bucket ?t i) \<subseteq> {..<k}"
    using lt_state_boundedD[OF bounded ib] valid by auto
qed

lemma lt_bounded_update_idom:
  assumes bounded: "lt_state_bounded k s" and valid: "\<forall>d. x=Some d \<longrightarrow> d<k"
  shows "lt_state_bounded k (s\<lparr>lt_idom := (lt_idom s)(v:=x)\<rparr>)"
  unfolding lt_state_bounded_def
proof (intro allI impI)
  fix i assume ib: "i<k"
  let ?t = "s\<lparr>lt_idom := (lt_idom s)(v:=x)\<rparr>"
  show "lt_semi ?t i<k \<and> lt_label ?t i<k \<and>
    (\<forall>p. lt_ancestor ?t i=Some p \<longrightarrow> p<k) \<and>
    (\<forall>d. lt_idom ?t i=Some d \<longrightarrow> d<k) \<and> set (lt_bucket ?t i) \<subseteq> {..<k}"
    using lt_state_boundedD[OF bounded ib] valid by auto
qed

lemma lt_bounded_update_bucket:
  assumes bounded: "lt_state_bounded k s" and valid: "set x \<subseteq> {..<k}"
  shows "lt_state_bounded k (s\<lparr>lt_bucket := (lt_bucket s)(v:=x)\<rparr>)"
  unfolding lt_state_bounded_def
proof (intro allI impI)
  fix i assume ib: "i<k"
  let ?t = "s\<lparr>lt_bucket := (lt_bucket s)(v:=x)\<rparr>"
  show "lt_semi ?t i<k \<and> lt_label ?t i<k \<and>
    (\<forall>p. lt_ancestor ?t i=Some p \<longrightarrow> p<k) \<and>
    (\<forall>d. lt_idom ?t i=Some d \<longrightarrow> d<k) \<and> set (lt_bucket ?t i) \<subseteq> {..<k}"
    using lt_state_boundedD[OF bounded ib] valid by auto
qed

lemma lt_initial_bounded: "lt_state_bounded k lt_initial"
  by (simp add: lt_state_bounded_def lt_initial_def)

lemma lt_compress_bounded:
  "lt_state_bounded k s \<Longrightarrow> v < k \<Longrightarrow> lt_state_bounded k (lt_compress fuel v s)"
proof (induction fuel arbitrary: v s)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "lt_ancestor s v")
    case None then show ?thesis using Suc.prems by simp
  next
    case (Some a)
    note va = Some
    have ab: "a < k" by (rule lt_state_boundedD(3)[OF Suc.prems va])
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None then show ?thesis using Suc.prems va by simp
    next
      case (Some b)
      let ?t = "lt_compress fuel a s"
      let ?l = "choose_min (lt_semi ?t) (lt_label ?t v) (lt_label ?t a)"
      have ih: "lt_state_bounded k ?t" by (rule Suc.IH[OF Suc.prems(1) ab])
      have lb: "?l < k"
        using lt_state_boundedD(2)[OF ih Suc.prems(2)] lt_state_boundedD(2)[OF ih ab]
        by (simp add: Let_def)
      have parent: "\<forall>p. lt_ancestor ?t a = Some p \<longrightarrow> p < k"
        using lt_state_boundedD(3)[OF ih ab] by blast
      have "lt_state_bounded k
        ((?t\<lparr>lt_label := (lt_label ?t)(v := ?l)\<rparr>)
          \<lparr>lt_ancestor := (lt_ancestor ?t)(v := lt_ancestor ?t a)\<rparr>)"
        using lt_bounded_update_ancestor[OF lt_bounded_update_label[OF ih lb] parent, where v=v]
        by simp
      then show ?thesis
        using va Some by (simp only: lt_compress.simps(2) option.simps Let_def)
    qed
  qed
qed

definition lt_inv :: "nat \<Rightarrow> lt_state \<Rightarrow> bool" where
  "lt_inv k s \<longleftrightarrow> lt_state_bounded k s \<and> decreasing_ancestors s"

lemma lt_initial_inv: "lt_inv k lt_initial"
  by (simp add: lt_inv_def lt_initial_bounded lt_initial_decreasing)

lemma lt_compress_inv: "lt_inv k s \<Longrightarrow> v < k \<Longrightarrow> lt_inv k (lt_compress fuel v s)"
  by (simp add: lt_inv_def lt_compress_bounded lt_compress_preserves_decreasing)

lemma lt_eval_inv:
  assumes "lt_inv k s" "v < k"
  shows "fst (lt_eval fuel v s) < k" "lt_inv k (snd (lt_eval fuel v s))"
  using assms lt_compress_inv[OF assms, of fuel]
  by (auto simp: lt_eval_def Let_def lt_inv_def dest: lt_state_boundedD(2))

lemma scan_predecessor_inv:
  assumes "lt_inv k s" "v < k" "w < k"
  shows "lt_inv k (scan_predecessor fuel w s v)"
proof -
  let ?t = "snd (lt_eval fuel v s)" and ?u = "fst (lt_eval fuel v s)"
  have ub: "?u < k" and bt: "lt_inv k ?t" by (rule lt_eval_inv[OF assms(1,2)])+
  have key: "min (lt_semi ?t w) (lt_semi ?t ?u) < k"
    using lt_state_boundedD(1)[OF _ ub, of ?t] bt
    by (simp add: lt_inv_def min_less_iff_disj)
  have "lt_state_bounded k (?t\<lparr>lt_semi := (lt_semi ?t)(w := min (lt_semi ?t w) (lt_semi ?t ?u))\<rparr>)"
    by (rule lt_bounded_update_semi[OF _ key]) (use bt in \<open>simp add: lt_inv_def\<close>)
  then show ?thesis using bt
    by (simp add: scan_predecessor_def case_prod_beta Let_def lt_inv_def decreasing_ancestors_def)
qed

lemma process_bucket_vertex_inv:
  assumes "lt_inv k s" "v < k" "p < k"
  shows "lt_inv k (process_bucket_vertex fuel p s v)"
proof -
  let ?t = "snd (lt_eval fuel v s)" and ?u = "fst (lt_eval fuel v s)"
  have ub: "?u < k" and bt: "lt_inv k ?t" by (rule lt_eval_inv[OF assms(1,2)])+
  let ?d = "if lt_semi ?t ?u < lt_semi ?t v then ?u else p"
  have "lt_state_bounded k (?t\<lparr>lt_idom := (lt_idom ?t)(v := Some ?d)\<rparr>)"
    by (rule lt_bounded_update_idom) (use bt ub assms(3) in \<open>simp_all add: lt_inv_def\<close>)
  then show ?thesis using bt
    by (simp add: process_bucket_vertex_def case_prod_beta Let_def lt_inv_def decreasing_ancestors_def)
qed

lemma scan_fold_inv:
  assumes "lt_inv k s" "w < k" "set vs \<subseteq> {..<k}"
  shows "lt_inv k (foldl (scan_predecessor fuel w) s vs)"
  using assms(3,1)
  by (induction vs arbitrary: s) (simp_all add: scan_predecessor_inv assms(2))

lemma process_fold_inv:
  assumes "lt_inv k s" "p < k" "set vs \<subseteq> {..<k}"
  shows "lt_inv k (foldl (process_bucket_vertex fuel p) s vs)"
  using assms(3,1)
  by (induction vs arbitrary: s) (simp_all add: process_bucket_vertex_inv assms(2))

lemma lt_reverse_step_inv:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes inv: "lt_inv k s" and wb: "w < k"
    and row: "set (preds w) \<subseteq> {..<k}" and pw: "par w < w"
  shows "lt_inv k (lt_reverse_step fuel preds par s w)"
proof -
  let ?t = "foldl (scan_predecessor fuel w) s (preds w)"
  have it: "lt_inv k ?t" by (rule scan_fold_inv[OF inv wb row])
  let ?key = "lt_semi ?t w"
  have kb: "?key < k" using lt_state_boundedD(1)[OF _ wb] it by (simp add: lt_inv_def)
  have entries: "set (w # lt_bucket ?t ?key) \<subseteq> {..<k}"
    using lt_state_boundedD(5)[OF _ kb] it wb by (auto simp: lt_inv_def)
  let ?u = "?t\<lparr>lt_bucket := (lt_bucket ?t)(?key := w # lt_bucket ?t ?key)\<rparr>"
  have pb: "par w < k" using pw wb by simp
  let ?linked = "lt_link (par w) w ?u"
  have bu: "lt_state_bounded k ?u"
    by (rule lt_bounded_update_bucket[OF _ entries]) (use it in \<open>simp add: lt_inv_def\<close>)
  have "lt_state_bounded k ?linked"
    unfolding lt_link_def by (rule lt_bounded_update_ancestor[OF bu]) (use pb in simp)
  moreover have "decreasing_ancestors ?linked"
    using it pw by (simp add: lt_inv_def lt_link_def decreasing_ancestors_def)
  ultimately have il: "lt_inv k ?linked" by (simp add: lt_inv_def)
  have ready: "set (lt_bucket ?linked (par w)) \<subseteq> {..<k}"
    using lt_state_boundedD(5)[OF _ pb] il by (simp add: lt_inv_def)
  have "lt_inv k (foldl (process_bucket_vertex fuel (par w)) ?linked (lt_bucket ?linked (par w)))"
    by (rule process_fold_inv[OF il pb ready])
  then show ?thesis unfolding lt_reverse_step_def Let_def lt_inv_def
    by (auto intro: lt_bounded_update_bucket simp: decreasing_ancestors_def)
qed

lemma lt_correct_step_inv:
  assumes "lt_inv k s" "w < k"
  shows "lt_inv k (lt_correct_step s w)"
proof (cases "lt_idom s w")
  case None then show ?thesis using assms by (simp add: lt_correct_step_def)
next
  case (Some d)
  have db: "d < k"
    using lt_state_boundedD(4)[OF _ assms(2) Some] assms(1) by (simp add: lt_inv_def)
  have "\<forall>p. lt_idom s d = Some p \<longrightarrow> p < k"
    using lt_state_boundedD(4)[OF _ db] assms(1) by (auto simp: lt_inv_def)
  then have "lt_state_bounded k (s\<lparr>lt_idom := (lt_idom s)(w := lt_idom s d)\<rparr>)"
    by (rule lt_bounded_update_idom[rotated]) (use assms in \<open>simp add: lt_inv_def\<close>)
  then show ?thesis using assms Some
    by (simp add: lt_correct_step_def lt_inv_def decreasing_ancestors_def)
qed

lemma lt_compress_root:
  "lt_ancestor s v = None \<Longrightarrow> lt_compress fuel v s = s"
  by (cases fuel) simp_all

lemma lt_compress_child_of_root:
  "lt_ancestor s v = Some a \<Longrightarrow> lt_ancestor s a = None \<Longrightarrow> lt_compress fuel v s = s"
  by (cases fuel) simp_all

end
