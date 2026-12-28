theory LT_Algorithm
  imports LT_Path_Min
begin

section \<open>Executable candidate: simple LT with path compression\<close>

text \<open>Functional maps precede array refinement. Compression has an
  explicit fuel bound. For decreasing ancestors, the results below prove
  fuel stability and complete query flattening. The separate compression
  theory establishes minimum-label segment invariants throughout the numbered
  execution. @{text LT_Correctness} proves actual semidominators, final
  immediate dominators and exact public dominance using the concrete
  traversal-to-AFP run correspondence. Array refinement and cost analysis are
  separate layers; no complexity bound follows from these definitions.\<close>


record lt_state =
  lt_semi :: "nat \<Rightarrow> nat"
  lt_ancestor :: "nat \<Rightarrow> nat option"
  lt_label :: "nat \<Rightarrow> nat"
  lt_bucket :: "nat \<Rightarrow> nat list"
  lt_idom :: "nat \<Rightarrow> nat option"

definition lt_initial :: lt_state where
  "lt_initial = \<lparr>lt_semi = id, lt_ancestor = (\<lambda>_. None), lt_label = id,
    lt_bucket = (\<lambda>_. []), lt_idom = (\<lambda>_. None)\<rparr>"

fun lt_compress :: "nat \<Rightarrow> nat \<Rightarrow> lt_state \<Rightarrow> lt_state" where
  "lt_compress 0 v s = s"
| "lt_compress (Suc k) v s =
    (case lt_ancestor s v of None \<Rightarrow> s | Some a \<Rightarrow>
      (case lt_ancestor s a of None \<Rightarrow> s | Some b \<Rightarrow>
        (let t = lt_compress k a s;
             l = choose_min (lt_semi t) (lt_label t v) (lt_label t a)
         in t\<lparr>lt_label := (lt_label t)(v := l),
                 lt_ancestor := (lt_ancestor t)(v := lt_ancestor t a)\<rparr>)))"

definition lt_eval where
  "lt_eval fuel v s = (if lt_ancestor s v = None then (v,s)
    else (let t = lt_compress fuel v s in (lt_label t v,t)))"

definition lt_link where
  "lt_link p v s = s\<lparr>lt_ancestor := (lt_ancestor s)(v := Some p)\<rparr>"

definition scan_predecessor where
  "scan_predecessor fuel w s v =
    (let (u,t) = lt_eval fuel v s in
      t\<lparr>lt_semi := (lt_semi t)(w := min (lt_semi t w) (lt_semi t u))\<rparr>)"

definition process_bucket_vertex where
  "process_bucket_vertex fuel p s v =
    (let (u,t) = lt_eval fuel v s;
         d = (if lt_semi t u < lt_semi t v then u else p)
     in t\<lparr>lt_idom := (lt_idom t)(v := Some d)\<rparr>)"

definition lt_reverse_step where
  "lt_reverse_step fuel preds parent s w =
    (let t = foldl (scan_predecessor fuel w) s (preds w);
         b = lt_semi t w;
         t' = t\<lparr>lt_bucket := (lt_bucket t)(b := w # lt_bucket t b)\<rparr>;
         p = parent w;
         t'' = lt_link p w t';
         t''' = foldl (process_bucket_vertex fuel p) t'' (lt_bucket t'' p)
     in t'''\<lparr>lt_bucket := (lt_bucket t''')(p := [])\<rparr>)"

definition lt_correct_step where
  "lt_correct_step s w = (case lt_idom s w of None \<Rightarrow> s | Some d \<Rightarrow>
    (if d = lt_semi s w then s else s\<lparr>lt_idom := (lt_idom s)(w := lt_idom s d)\<rparr>))"

definition lt_numbered where
  "lt_numbered k preds parent =
    foldl lt_correct_step
      (foldl (lt_reverse_step k preds parent) lt_initial (rev [1..<k])) [1..<k]"

lemma lt_compress_preserves_semi [simp]: "lt_semi (lt_compress fuel v s) = lt_semi s"
  by (induction fuel arbitrary: v s) (auto simp: Let_def split: option.splits)

lemma lt_eval_preserves_semi [simp]: "lt_semi (snd (lt_eval fuel v s)) = lt_semi s"
  by (simp add: lt_eval_def Let_def)

lemma lt_compress_preserves_bucket [simp]: "lt_bucket (lt_compress fuel v s) = lt_bucket s"
  by (induction fuel arbitrary: v s) (auto simp: Let_def split: option.splits)

lemma lt_compress_preserves_idom [simp]: "lt_idom (lt_compress fuel v s) = lt_idom s"
  by (induction fuel arbitrary: v s) (auto simp: Let_def split: option.splits)

lemma lt_link_ancestor [simp]: "lt_ancestor (lt_link p v s) = (lt_ancestor s)(v := Some p)"
  by (simp add: lt_link_def)


definition decreasing_ancestors where
  "decreasing_ancestors s \<longleftrightarrow> (\<forall>v p. lt_ancestor s v = Some p \<longrightarrow> p < v)"

lemma lt_initial_decreasing: "decreasing_ancestors lt_initial"
  by (simp add: decreasing_ancestors_def lt_initial_def)

lemma lt_link_preserves_decreasing:
  "decreasing_ancestors s \<Longrightarrow> p < v \<Longrightarrow> decreasing_ancestors (lt_link p v s)"
  by (auto simp: decreasing_ancestors_def lt_link_def)

lemma lt_compress_preserves_decreasing:
  assumes "decreasing_ancestors s"
  shows "decreasing_ancestors (lt_compress fuel v s)"
  using assms
proof (induction fuel arbitrary: v s)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "lt_ancestor s v")
    case None
    then show ?thesis using Suc.prems by simp
  next
    case (Some a)
    note va = Some
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None
      with va Suc.prems show ?thesis by simp
    next
      case (Some b)
      let ?t = "lt_compress fuel a s"
      have inv: "decreasing_ancestors ?t" by (rule Suc.IH[OF Suc.prems])
      have av: "a < v" using Suc.prems va by (auto simp: decreasing_ancestors_def)
      show ?thesis using inv av va Some
        unfolding decreasing_ancestors_def
        by (auto simp: Let_def split: if_splits) (meson less_trans)
    qed
  qed
qed


lemma lt_compress_frame:
  assumes "decreasing_ancestors s" "v < x"
  shows "lt_ancestor (lt_compress fuel v s) x = lt_ancestor s x \<and>
         lt_label (lt_compress fuel v s) x = lt_label s x"
  using assms
proof (induction fuel arbitrary: v s)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "lt_ancestor s v")
    case None
    then show ?thesis by simp
  next
    case (Some a)
    note va = Some
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None
      with va show ?thesis by simp
    next
      case (Some b)
      have av: "a < v" using Suc.prems va by (auto simp: decreasing_ancestors_def)
      have ax: "a < x" by (rule less_trans[OF av Suc.prems(2)])
      have frame: "lt_ancestor (lt_compress fuel a s) x = lt_ancestor s x \<and>
        lt_label (lt_compress fuel a s) x = lt_label s x"
        by (rule Suc.IH[OF Suc.prems(1) ax])
      with va Some Suc.prems(2) show ?thesis by (simp add: Let_def)
    qed
  qed
qed

lemma lt_compress_fuel_step:
  assumes decreasing: "decreasing_ancestors s" and bound: "v \<le> fuel"
  shows "lt_compress fuel v s = lt_compress (Suc fuel) v s"
  using assms
proof (induction fuel arbitrary: v s)
  case 0
  have v: "v = 0" using "0.prems"(2) by simp
  have root: "lt_ancestor s v = None"
    using "0.prems"(1) v by (cases "lt_ancestor s v") (auto simp: decreasing_ancestors_def)
  show ?case using root by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "lt_ancestor s v")
    case None then show ?thesis by simp
  next
    case (Some a)
    note va = Some
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None with va show ?thesis by simp
    next
      case (Some b)
      have av: "a < v" using Suc.prems(1) va by (auto simp: decreasing_ancestors_def)
      have bound: "a \<le> fuel" using av Suc.prems(2) by arith
      have recurse: "lt_compress fuel a s = lt_compress (Suc fuel) a s"
        by (rule Suc.IH[OF Suc.prems(1) bound])
      have expand: "lt_compress (Suc k) v s =
        (let t = lt_compress k a s;
             l = choose_min (lt_semi t) (lt_label t v) (lt_label t a)
         in t\<lparr>lt_label := (lt_label t)(v := l),
                 lt_ancestor := (lt_ancestor t)(v := lt_ancestor t a)\<rparr>)" for k
        using va Some by (simp only: lt_compress.simps(2) option.simps)
      show ?thesis by (simp only: expand recurse)
    qed
  qed
qed

lemma lt_compress_fuel_add:
  assumes "decreasing_ancestors s" "v \<le> fuel"
  shows "lt_compress (fuel + extra) v s = lt_compress fuel v s"
proof (induction extra)
  case 0 show ?case by simp
next
  case (Suc extra)
  have bound: "v \<le> fuel + extra" using assms(2) by arith
  have step: "lt_compress (fuel + extra) v s = lt_compress (Suc (fuel + extra)) v s"
    by (rule lt_compress_fuel_step[OF assms(1) bound])
  show ?case using step Suc.IH by simp
qed

lemma lt_eval_fuel_add:
  "decreasing_ancestors s \<Longrightarrow> v \<le> fuel \<Longrightarrow>
    lt_eval (fuel + extra) v s = lt_eval fuel v s"
  by (simp add: lt_eval_def lt_compress_fuel_add)


lemma lt_compress_preserves_roots:
  "(lt_ancestor (lt_compress fuel v s) x = None) \<longleftrightarrow> (lt_ancestor s x = None)"
  by (induction fuel arbitrary: v s x) (auto simp: Let_def split: option.splits if_splits)

lemma lt_compress_query_flat:
  assumes "decreasing_ancestors s" "v \<le> fuel"
  shows "\<forall>a. lt_ancestor (lt_compress fuel v s) v = Some a \<longrightarrow>
    lt_ancestor (lt_compress fuel v s) a = None"
  using assms
proof (induction fuel arbitrary: v s)
  case 0
  have v: "v = 0" using "0.prems"(2) by simp
  have root: "lt_ancestor s v = None"
    using "0.prems"(1) v by (cases "lt_ancestor s v") (auto simp: decreasing_ancestors_def)
  show ?case using root by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "lt_ancestor s v")
    case None then show ?thesis by simp
  next
    case (Some a)
    note va = Some
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None with va show ?thesis by simp
    next
      case (Some b)
      let ?t = "lt_compress fuel a s"
      have av: "a < v" using Suc.prems(1) va by (auto simp: decreasing_ancestors_def)
      have bound: "a \<le> fuel" using av Suc.prems(2) by arith
      have flat: "\<forall>c. lt_ancestor ?t a = Some c \<longrightarrow> lt_ancestor ?t c = None"
        by (rule Suc.IH[OF Suc.prems(1) bound])
      have linked: "lt_ancestor ?t a \<noteq> None"
        using Some lt_compress_preserves_roots[of fuel a s a] by simp
      then obtain c where ac: "lt_ancestor ?t a = Some c" by (cases "lt_ancestor ?t a") auto
      have root: "lt_ancestor ?t c = None" using flat ac by blast
      have inv: "decreasing_ancestors ?t"
        by (rule lt_compress_preserves_decreasing[OF Suc.prems(1)])
      have ca: "c < a" using inv ac by (auto simp: decreasing_ancestors_def)
      have cv: "c \<noteq> v" using ca av by arith
      show ?thesis using va Some ac root cv by (simp add: Let_def)
    qed
  qed
qed

lemma process_bucket_preserves_semi [simp]:
  "lt_semi (process_bucket_vertex fuel p s v) = lt_semi s"
  by (simp add: process_bucket_vertex_def lt_eval_def Let_def)

lemma process_bucket_fold_preserves_semi [simp]:
  "lt_semi (foldl (process_bucket_vertex fuel p) s vs) = lt_semi s"
  by (induction vs arbitrary: s) simp_all

lemma lt_reverse_step_semi:
  "lt_semi (lt_reverse_step fuel preds par s w) =
    lt_semi (foldl (scan_predecessor fuel w) s (preds w))"
  by (simp add: lt_reverse_step_def lt_link_def Let_def)

lemma lt_correct_step_preserves_semi [simp]:
  "lt_semi (lt_correct_step s w) = lt_semi s"
  by (auto simp: lt_correct_step_def split: option.splits)

lemma lt_correct_fold_preserves_semi [simp]:
  "lt_semi (foldl lt_correct_step s ws) = lt_semi s"
  by (induction ws arbitrary: s) simp_all

subsection \<open>The root has no provisional immediate dominator\<close>

definition lt_root_invariant where
  "lt_root_invariant s \<longleftrightarrow> lt_idom s 0 = None \<and> (\<forall>p. 0 \<notin> set (lt_bucket s p))"

lemma lt_initial_root_invariant: "lt_root_invariant lt_initial"
  by (simp add: lt_root_invariant_def lt_initial_def)

lemma scan_predecessor_root_invariant:
  "lt_root_invariant s \<Longrightarrow> lt_root_invariant (scan_predecessor fuel w s v)"
  by (simp add: lt_root_invariant_def scan_predecessor_def lt_eval_def Let_def)

lemma process_bucket_root_invariant:
  "lt_root_invariant s \<Longrightarrow> v \<noteq> 0 \<Longrightarrow>
    lt_root_invariant (process_bucket_vertex fuel p s v)"
  by (simp add: lt_root_invariant_def process_bucket_vertex_def lt_eval_def Let_def)

lemma lt_reverse_step_root_invariant:
  assumes inv: "lt_root_invariant s" and positive: "0 < w"
  shows "lt_root_invariant (lt_reverse_step fuel preds par s w)"
proof -
  let ?t = "foldl (scan_predecessor fuel w) s (preds w)"
  let ?b = "lt_semi ?t w"
  let ?t' = "?t\<lparr>lt_bucket := (lt_bucket ?t)(?b := w # lt_bucket ?t ?b)\<rparr>"
  let ?t'' = "lt_link (par w) w ?t'"
  let ?t''' = "foldl (process_bucket_vertex fuel (par w)) ?t'' (lt_bucket ?t'' (par w))"
  have invt: "lt_root_invariant ?t"
    unfolding foldl_conv_fold
    by (rule fold_invariant[where Q="\<lambda>_. True" and P=lt_root_invariant])
      (auto intro: inv scan_predecessor_root_invariant)
  have invt': "lt_root_invariant ?t'"
    using invt positive by (simp add: lt_root_invariant_def)
  have invt'': "lt_root_invariant ?t''"
    using invt' by (simp add: lt_root_invariant_def lt_link_def)
  have no_root: "0 \<notin> set (lt_bucket ?t'' (par w))"
    using invt'' unfolding lt_root_invariant_def by blast
  have "lt_root_invariant (fold (\<lambda>v s. process_bucket_vertex fuel (par w) s v)
      (lt_bucket ?t'' (par w)) ?t'')"
    apply (rule fold_invariant[where Q="\<lambda>v. v \<noteq> 0" and P=lt_root_invariant])
      subgoal using no_root
        by (auto simp: lt_link_def fun_upd_def split: if_splits; metis neq0_conv)
     apply (rule invt'')
    by (rule process_bucket_root_invariant) assumption+
  then have invt''': "lt_root_invariant ?t'''" by (simp only: foldl_conv_fold[symmetric])
  show ?thesis
    using invt''' by (simp add: lt_reverse_step_def lt_root_invariant_def Let_def)
qed

lemma lt_correct_step_root_invariant:
  "lt_root_invariant s \<Longrightarrow> 0 < w \<Longrightarrow> lt_root_invariant (lt_correct_step s w)"
  by (auto simp: lt_correct_step_def lt_root_invariant_def split: option.splits)

lemma lt_numbered_root_invariant: "lt_root_invariant (lt_numbered k preds par)"
proof -
  let ?s = "fold (\<lambda>w s. lt_reverse_step k preds par s w) (rev [1..<k]) lt_initial"
  have inv: "lt_root_invariant ?s"
    by (rule fold_invariant[where Q="\<lambda>w. 0 < w" and P=lt_root_invariant])
      (auto intro: lt_initial_root_invariant lt_reverse_step_root_invariant)
  have "lt_root_invariant (fold (\<lambda>w s. lt_correct_step s w) [1..<k] ?s)"
    apply (rule fold_invariant[where Q="\<lambda>w. 0 < w" and P=lt_root_invariant])
      subgoal by auto
     apply (rule inv)
    by (rule lt_correct_step_root_invariant) assumption+
  then show ?thesis by (simp only: lt_numbered_def foldl_conv_fold)
qed

lemma lt_numbered_root_idom [simp]: "lt_idom (lt_numbered k preds par) 0 = None"
  using lt_numbered_root_invariant[of k preds par] by (simp add: lt_root_invariant_def)

end
