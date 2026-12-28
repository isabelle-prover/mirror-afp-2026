theory LT_Refine_Numbered
  imports LT_Invariants "Refine_Monadic.Refine_Monadic"
begin

section \<open>The numbered algorithm on lists\<close>

text \<open>This theory refines the functional numbered algorithm to a program
  of the nondeterminism monad whose state consists of five lists indexed by
  preorder numbers. Every list access is guarded by an asserted index bound,
  and path compression is a terminating recursion without fuel. The program
  is the input of the Imperative Refinement Framework
  \<^cite>\<open>"Refine_Imperative_HOL-AFP"\<close>, which replaces the lists by
  arrays.\<close>

subsection \<open>The list state\<close>

type_synonym lt_lists =
  "nat list \<times> nat option list \<times> nat list \<times> nat list list \<times> nat option list"

definition lt_rel :: "nat \<Rightarrow> (lt_lists \<times> lt_state) set" where
  "lt_rel k = {((semi, anc, lab, bkt, idom), s).
    length semi = k \<and> length anc = k \<and> length lab = k \<and> length bkt = k \<and> length idom = k \<and>
    (\<forall>i<k. semi ! i = lt_semi s i \<and> anc ! i = lt_ancestor s i \<and> lab ! i = lt_label s i \<and>
      bkt ! i = lt_bucket s i \<and> idom ! i = lt_idom s i)}"

lemma lt_relD:
  assumes "((semi, anc, lab, bkt, idom), s) \<in> lt_rel k"
  shows "length semi = k" "length anc = k" "length lab = k" "length bkt = k" "length idom = k"
    "i < k \<Longrightarrow> semi ! i = lt_semi s i" "i < k \<Longrightarrow> anc ! i = lt_ancestor s i"
    "i < k \<Longrightarrow> lab ! i = lt_label s i" "i < k \<Longrightarrow> bkt ! i = lt_bucket s i"
    "i < k \<Longrightarrow> idom ! i = lt_idom s i"
  using assms by (simp_all add: lt_rel_def)

subsection \<open>Path compression and evaluation\<close>

definition lt_compress_body ::
  "nat list \<Rightarrow> (nat \<times> nat option list \<times> nat list \<Rightarrow> (nat option list \<times> nat list) nres) \<Rightarrow>
    nat \<times> nat option list \<times> nat list \<Rightarrow> (nat option list \<times> nat list) nres" where
  "lt_compress_body semi D = (\<lambda>(v, anc, lab). do {
    ASSERT (v < length anc);
    case anc ! v of
      None \<Rightarrow> RETURN (anc, lab)
    | Some a \<Rightarrow> do {
        ASSERT (a < v);
        case anc ! a of
          None \<Rightarrow> RETURN (anc, lab)
        | Some _ \<Rightarrow> do {
            (anc, lab) \<leftarrow> D (a, anc, lab);
            ASSERT (v < length anc \<and> v < length lab);
            let lv = lab ! v;
            let la = lab ! a;
            ASSERT (lv < length semi \<and> la < length semi);
            let l = (if semi ! lv \<le> semi ! la then lv else la);
            let b = anc ! a;
            RETURN (anc[v := b], lab[v := l])
          }
      }
  })"

definition lt_compress_impl ::
  "nat list \<Rightarrow> nat \<Rightarrow> nat option list \<Rightarrow> nat list \<Rightarrow> (nat option list \<times> nat list) nres" where
  "lt_compress_impl semi v anc lab = REC\<^sub>T (lt_compress_body semi) (v, anc, lab)"

lemma lt_compress_body_mono: "trimono (lt_compress_body semi)"
  unfolding lt_compress_body_def by refine_mono

lemma lt_compress_impl_unfold:
  "lt_compress_impl semi v anc lab =
    lt_compress_body semi (\<lambda>(v, anc, lab). lt_compress_impl semi v anc lab) (v, anc, lab)"
proof -
  have "(\<lambda>(v, anc, lab). lt_compress_impl semi v anc lab) = REC\<^sub>T (lt_compress_body semi)"
    by (auto simp: lt_compress_impl_def)
  then show ?thesis
    using fun_cong[OF RECT_unfold[OF lt_compress_body_mono], of semi "(v, anc, lab)"]
    by (simp add: lt_compress_impl_def)
qed

lemma lt_compress_impl_refine:
  assumes "((semi, anc, lab, bkt, idom), s) \<in> lt_rel k" "lt_inv k s" "v < k" "v \<le> fuel"
  shows "lt_compress_impl semi v anc lab \<le> SPEC (\<lambda>(anc', lab').
    ((semi, anc', lab', bkt, idom), lt_compress fuel v s) \<in> lt_rel k)"
  using assms
proof (induction v arbitrary: anc lab s fuel rule: less_induct)
  case (less v)
  note rel = less.prems(1) and inv = less.prems(2) and vk = less.prems(3)
  note [simp] = lt_relD[OF rel]
  show ?case
  proof (cases "lt_ancestor s v")
    case None
    then show ?thesis using rel vk
      by (subst lt_compress_impl_unfold) (simp add: lt_compress_body_def lt_compress_root)
  next
    case (Some a)
    note va = Some
    have av: "a < v" using inv va by (auto simp: lt_inv_def decreasing_ancestors_def)
    have ak: "a < k" using av vk by simp
    show ?thesis
    proof (cases "lt_ancestor s a")
      case None
      then show ?thesis using rel vk va av ak
        by (subst lt_compress_impl_unfold)
          (simp add: lt_compress_body_def lt_compress_child_of_root)
    next
      case (Some b)
      from less.prems(4) av obtain f where fuel: "fuel = Suc f" and af: "a \<le> f"
        by (cases fuel) auto
      let ?t = "lt_compress f a s"
      note IH = less.IH[OF av rel inv ak af]
      have it: "lt_inv k ?t" by (rule lt_compress_inv[OF inv ak])
      have labels: "lt_label ?t v < k" "lt_label ?t a < k"
        using it vk ak by (auto simp: lt_inv_def dest: lt_state_boundedD(2))
      have result: "lt_compress fuel v s =
        ?t\<lparr>lt_label := (lt_label ?t)(v :=
              choose_min (lt_semi ?t) (lt_label ?t v) (lt_label ?t a)),
            lt_ancestor := (lt_ancestor ?t)(v := lt_ancestor ?t a)\<rparr>"
        using va Some by (simp add: fuel Let_def)
      show ?thesis
        apply (subst lt_compress_impl_unfold)
        apply (simp add: lt_compress_body_def va Some vk ak av)
        apply (refine_vcg IH)
        using vk ak labels
        by (auto simp: lt_rel_def result nth_list_update)
    qed
  qed
qed

definition lt_eval_impl ::
  "nat list \<Rightarrow> nat \<Rightarrow> nat option list \<Rightarrow> nat list \<Rightarrow>
    (nat \<times> nat option list \<times> nat list) nres" where
  "lt_eval_impl semi v anc lab = do {
    ASSERT (v < length anc);
    case anc ! v of
      None \<Rightarrow> RETURN (v, anc, lab)
    | Some _ \<Rightarrow> do {
        (anc, lab) \<leftarrow> lt_compress_impl semi v anc lab;
        ASSERT (v < length lab);
        RETURN (lab ! v, anc, lab)
      }
  }"

lemma lt_eval_impl_refine:
  assumes "((semi, anc, lab, bkt, idom), s) \<in> lt_rel k" "lt_inv k s" "v < k"
  shows "lt_eval_impl semi v anc lab \<le> SPEC (\<lambda>(u, anc', lab').
    u = fst (lt_eval k v s) \<and>
    ((semi, anc', lab', bkt, idom), snd (lt_eval k v s)) \<in> lt_rel k)"
  unfolding lt_eval_impl_def
  apply (refine_vcg lt_compress_impl_refine[OF assms less_imp_le[OF assms(3)]])
  using assms by (auto simp: lt_eval_def Let_def lt_rel_def)

subsection \<open>Loops over predecessors and buckets\<close>

lemma nfoldli_foldl_rule:
  assumes "R c0 a0" "I a0"
    and step: "\<And>x c a. x \<in> set xs \<Longrightarrow> R c a \<Longrightarrow> I a \<Longrightarrow> f x c \<le> SPEC (\<lambda>c'. R c' (g a x))"
    and inv: "\<And>x a. x \<in> set xs \<Longrightarrow> I a \<Longrightarrow> I (g a x)"
  shows "nfoldli xs (\<lambda>_. True) f c0 \<le> SPEC (\<lambda>c. R c (foldl g a0 xs) \<and> I (foldl g a0 xs))"
  using assms
proof (induction xs arbitrary: c0 a0)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have first: "f x c0 \<le> SPEC (\<lambda>c'. R c' (g a0 x))"
    by (rule Cons.prems(3)[OF _ Cons.prems(1,2)]) simp
  have rest: "nfoldli xs (\<lambda>_. True) f c' \<le>
    SPEC (\<lambda>c. R c (foldl g (g a0 x) xs) \<and> I (foldl g (g a0 x) xs))" if "R c' (g a0 x)" for c'
    by (rule Cons.IH[OF that]) (use Cons.prems in auto)
  show ?case
    by (simp, rule bind_rule, rule order_trans[OF first], rule SPEC_rule, rule rest)
qed

definition lt_scan_impl :: "nat \<Rightarrow> nat \<Rightarrow> lt_lists \<Rightarrow> lt_lists nres" where
  "lt_scan_impl w v \<equiv> \<lambda>(semi, anc, lab, bkt, idom). do {
    (u, anc, lab) \<leftarrow> lt_eval_impl semi v anc lab;
    ASSERT (w < length semi \<and> u < length semi);
    let su = semi ! u;
    let sw = semi ! w;
    RETURN (semi[w := (if su < sw then su else sw)], anc, lab, bkt, idom)
  }"

lemma lt_scan_impl_refine:
  assumes "(c, s) \<in> lt_rel k" "lt_inv k s" "v < k" "w < k"
  shows "lt_scan_impl w v c \<le> SPEC (\<lambda>c'. (c', scan_predecessor k w s v) \<in> lt_rel k)"
proof -
  obtain semi anc lab bkt idom where c: "c = (semi, anc, lab, bkt, idom)" by (cases c)
  show ?thesis
    unfolding lt_scan_impl_def c prod.case
    apply (refine_vcg lt_eval_impl_refine[OF assms(1)[unfolded c] assms(2,3)])
    using assms lt_eval_inv[OF assms(2,3), of k]
    by (auto simp: scan_predecessor_def case_prod_beta Let_def lt_rel_def nth_list_update c
        min_def)
qed

definition lt_process_impl :: "nat \<Rightarrow> nat \<Rightarrow> lt_lists \<Rightarrow> lt_lists nres" where
  "lt_process_impl p v \<equiv> \<lambda>(semi, anc, lab, bkt, idom). do {
    (u, anc, lab) \<leftarrow> lt_eval_impl semi v anc lab;
    ASSERT (u < length semi \<and> v < length semi \<and> v < length idom);
    let d = (if semi ! u < semi ! v then u else p);
    RETURN (semi, anc, lab, bkt, idom[v := Some d])
  }"

lemma lt_process_impl_refine:
  assumes "(c, s) \<in> lt_rel k" "lt_inv k s" "v < k"
  shows "lt_process_impl p v c \<le> SPEC (\<lambda>c'. (c', process_bucket_vertex k p s v) \<in> lt_rel k)"
proof -
  obtain semi anc lab bkt idom where c: "c = (semi, anc, lab, bkt, idom)" by (cases c)
  show ?thesis
    unfolding lt_process_impl_def c prod.case
    apply (refine_vcg lt_eval_impl_refine[OF assms(1)[unfolded c] assms(2,3)])
    using assms lt_eval_inv[OF assms(2,3), of k]
    by (auto simp: process_bucket_vertex_def case_prod_beta Let_def lt_rel_def nth_list_update c)
qed

lemma lt_scan_fold_refine:
  assumes "(c, s) \<in> lt_rel k" "lt_inv k s" "w < k" "set vs \<subseteq> {..<k}"
  shows "nfoldli vs (\<lambda>_. True) (lt_scan_impl w) c \<le> SPEC (\<lambda>c'.
    (c', foldl (scan_predecessor k w) s vs) \<in> lt_rel k)"
  by (rule order_trans[OF nfoldli_foldl_rule[where R="\<lambda>c s. (c, s) \<in> lt_rel k" and I="lt_inv k"
          and g="scan_predecessor k w"]])
    (use assms in \<open>auto intro!: lt_scan_impl_refine scan_predecessor_inv\<close>)

lemma lt_process_fold_refine:
  assumes "(c, s) \<in> lt_rel k" "lt_inv k s" "p < k" "set vs \<subseteq> {..<k}"
  shows "nfoldli vs (\<lambda>_. True) (lt_process_impl p) c \<le> SPEC (\<lambda>c'.
    (c', foldl (process_bucket_vertex k p) s vs) \<in> lt_rel k)"
  by (rule order_trans[OF nfoldli_foldl_rule[where R="\<lambda>c s. (c, s) \<in> lt_rel k" and I="lt_inv k"
          and g="process_bucket_vertex k p"]])
    (use assms in \<open>auto intro!: lt_process_impl_refine process_bucket_vertex_inv\<close>)

subsection \<open>The two passes\<close>

definition lt_reverse_step_impl ::
  "nat list list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> lt_lists \<Rightarrow> lt_lists nres" where
  "lt_reverse_step_impl preds par w c = do {
    ASSERT (w < length preds \<and> w < length par);
    (semi, anc, lab, bkt, idom) \<leftarrow> nfoldli (preds ! w) (\<lambda>_. True) (lt_scan_impl w) c;
    ASSERT (w < length semi);
    let b = semi ! w;
    ASSERT (b < length bkt);
    let bkt = bkt[b := w # bkt ! b];
    let p = par ! w;
    ASSERT (w < length anc \<and> p < length bkt);
    let anc = anc[w := Some p];
    let ready = bkt ! p;
    (semi, anc, lab, bkt, idom) \<leftarrow>
      nfoldli ready (\<lambda>_. True) (lt_process_impl p) (semi, anc, lab, bkt, idom);
    ASSERT (p < length bkt);
    RETURN (semi, anc, lab, bkt[p := []], idom)
  }"

lemma lt_reverse_step_impl_refine:
  assumes rel: "(c, s) \<in> lt_rel k" and inv: "lt_inv k s" and wk: "w < k"
    and lens: "k \<le> length preds" "k \<le> length par"
    and row: "set (preds ! w) \<subseteq> {..<k}" and pw: "par ! w < w"
  shows "lt_reverse_step_impl preds par w c \<le> SPEC (\<lambda>c'.
    (c', lt_reverse_step k ((!) preds) ((!) par) s w) \<in> lt_rel k)"
proof -
  let ?p = "par ! w"
  let ?t = "foldl (scan_predecessor k w) s (preds ! w)"
  have it: "lt_inv k ?t" by (rule scan_fold_inv[OF inv wk row])
  let ?key = "lt_semi ?t w"
  have kb: "?key < k" using lt_state_boundedD(1)[OF _ wk] it by (simp add: lt_inv_def)
  have entries: "set (w # lt_bucket ?t ?key) \<subseteq> {..<k}"
    using lt_state_boundedD(5)[OF _ kb] it wk by (auto simp: lt_inv_def)
  let ?u = "?t\<lparr>lt_bucket := (lt_bucket ?t)(?key := w # lt_bucket ?t ?key)\<rparr>"
  have pb: "?p < k" using pw wk by simp
  let ?linked = "lt_link ?p w ?u"
  have bu: "lt_state_bounded k ?u"
    by (rule lt_bounded_update_bucket[OF _ entries]) (use it in \<open>simp add: lt_inv_def\<close>)
  have "lt_state_bounded k ?linked"
    unfolding lt_link_def by (rule lt_bounded_update_ancestor[OF bu]) (use pb in simp)
  moreover have "decreasing_ancestors ?linked"
    using it pw by (simp add: lt_inv_def lt_link_def decreasing_ancestors_def)
  ultimately have il: "lt_inv k ?linked" by (simp add: lt_inv_def)
  have ready: "set (lt_bucket ?linked ?p) \<subseteq> {..<k}"
    using lt_state_boundedD(5)[OF _ pb] il by (simp add: lt_inv_def)
  have result: "lt_reverse_step k ((!) preds) ((!) par) s w =
    (let t = foldl (process_bucket_vertex k ?p) ?linked (lt_bucket ?linked ?p)
     in t\<lparr>lt_bucket := (lt_bucket t)(?p := [])\<rparr>)"
    by (simp add: lt_reverse_step_def Let_def)
  have scanned: "w < length semi \<and> semi ! w < length bkt \<and> w < length anc \<and>
      ?p < length (bkt[semi ! w := w # bkt ! (semi ! w)]) \<and>
      ((semi, anc[w := Some ?p], lab, bkt[semi ! w := w # bkt ! (semi ! w)], idom), ?linked)
        \<in> lt_rel k \<and>
      set (bkt[semi ! w := w # bkt ! (semi ! w)] ! ?p) \<subseteq> {..<k}"
    if rel': "((semi, anc, lab, bkt, idom), ?t) \<in> lt_rel k" for semi anc lab bkt idom
  proof -
    note d = lt_relD[OF rel']
    have l: "((semi, anc[w := Some ?p], lab, bkt[semi ! w := w # bkt ! (semi ! w)], idom),
        ?linked) \<in> lt_rel k"
      using rel' wk kb by (auto simp: lt_rel_def lt_link_def nth_list_update)
    show ?thesis using d(1-5) d(6)[OF wk] kb wk pb l lt_relD(9)[OF l pb] ready by simp
  qed
  have processed: "?p < length bkt \<and> ((semi, anc, lab, bkt[?p := []], idom),
      lt_reverse_step k ((!) preds) ((!) par) s w) \<in> lt_rel k"
    if "((semi, anc, lab, bkt, idom),
        foldl (process_bucket_vertex k ?p) ?linked (bkt' ! ?p)) \<in> lt_rel k"
      and "((semi', anc', lab', bkt', idom'), ?linked) \<in> lt_rel k"
    for semi anc lab bkt idom semi' anc' lab' bkt' idom'
    using that(1) lt_relD(9)[OF that(2) pb] pb
    by (auto simp: result Let_def lt_rel_def nth_list_update)
  have wl: "w < length preds" "w < length par" using wk lens by simp_all
  show ?thesis
    unfolding lt_reverse_step_impl_def
    apply (refine_vcg lt_scan_fold_refine[OF rel inv wk row]
        lt_process_fold_refine[where k=k and s="?linked", OF _ il pb])
    using wl by (auto dest!: scanned dest: processed)
qed

definition lt_correct_impl :: "nat list \<Rightarrow> nat \<Rightarrow> nat option list \<Rightarrow> nat option list nres" where
  "lt_correct_impl semi w idom = do {
    ASSERT (w < length idom \<and> w < length semi);
    case idom ! w of
      None \<Rightarrow> RETURN idom
    | Some d \<Rightarrow>
        if d = semi ! w then RETURN idom
        else do {
          ASSERT (d < length idom);
          RETURN (idom[w := idom ! d])
        }
  }"

lemma lt_correct_impl_refine:
  assumes "((semi, anc, lab, bkt, idom), s) \<in> lt_rel k" "lt_inv k s" "w < k"
  shows "lt_correct_impl semi w idom \<le> SPEC (\<lambda>idom'.
    ((semi, anc, lab, bkt, idom'), lt_correct_step s w) \<in> lt_rel k)"
  unfolding lt_correct_impl_def
  apply refine_vcg
  using assms
  by (auto simp: lt_correct_step_def lt_rel_def lt_inv_def nth_list_update
      dest: lt_state_boundedD(4))

definition lt_iota_impl :: "nat \<Rightarrow> nat list nres" where
  "lt_iota_impl k = nfoldli [0..<k] (\<lambda>_. True)
    (\<lambda>i xs. do { ASSERT (i < length xs); RETURN (xs[i := i]) }) (replicate k 0)"

lemma lt_iota_impl_correct: "lt_iota_impl k \<le> SPEC (\<lambda>xs. xs = [0..<k])"
  unfolding lt_iota_impl_def
  apply (rule nfoldli_rule[where I="\<lambda>l1 _ xs. length xs = k \<and> (\<forall>i < length l1. xs ! i = i)"])
     apply (simp_all add: nth_append nth_list_update)
   apply (refine_vcg; auto simp: nth_list_update upt_eq_append_conv upt_eq_Cons_conv)
  apply (auto intro!: nth_equalityI)
  done

definition lt_numbered_impl :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list \<Rightarrow> nat option list nres" where
  "lt_numbered_impl k preds par = do {
    semi \<leftarrow> lt_iota_impl k;
    lab \<leftarrow> lt_iota_impl k;
    (semi, anc, lab, bkt, idom) \<leftarrow> nfoldli [1..<k] (\<lambda>_. True)
      (\<lambda>i. lt_reverse_step_impl preds par (k - i))
      (semi, replicate k None, lab, replicate k [], replicate k None);
    nfoldli [1..<k] (\<lambda>_. True) (lt_correct_impl semi) idom
  }"

lemma rev_upt_conv_map: "rev [1..<k] = map (\<lambda>i. k - i) [1..<k]"
  by (rule nth_equalityI) (auto simp: rev_nth)

theorem lt_numbered_impl_refine:
  assumes lens: "k \<le> length preds" "k \<le> length par"
    and rows: "\<And>w. w < k \<Longrightarrow> set (preds ! w) \<subseteq> {..<k}"
    and parents: "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par ! w < w"
  shows "lt_numbered_impl k preds par \<le> SPEC (\<lambda>idom. length idom = k \<and>
    (\<forall>v<k. idom ! v = lt_idom (lt_numbered k ((!) preds) ((!) par)) v \<and>
      (\<forall>d. idom ! v = Some d \<longrightarrow> d < k)))"
proof -
  let ?step = "lt_reverse_step k ((!) preds) ((!) par)"
  let ?mid = "foldl ?step lt_initial (rev [1..<k])"
  have initial: "(([0..<k], replicate k None, [0..<k], replicate k [], replicate k None),
    lt_initial) \<in> lt_rel k"
    by (simp add: lt_rel_def lt_initial_def)
  have rows': "set (preds ! (k - i)) \<subseteq> {..<k}" and parents': "par ! (k - i) < k - i"
    if "i \<in> set [1..<k]" for i
    using rows[of "k - i"] parents[of "k - i"] that by auto
  have reverse: "nfoldli [1..<k] (\<lambda>_. True) (\<lambda>i. lt_reverse_step_impl preds par (k - i))
      (semi, replicate k None, lab, replicate k [], replicate k None) \<le>
    SPEC (\<lambda>c. (c, ?mid) \<in> lt_rel k \<and> lt_inv k ?mid)"
    if "semi = [0..<k]" "lab = [0..<k]" for semi lab
    unfolding rev_upt_conv_map foldl_map that
    by (rule nfoldli_foldl_rule[where R="\<lambda>c s. (c, s) \<in> lt_rel k" and I="lt_inv k"])
      (use lens rows' parents' in
        \<open>auto intro!: lt_reverse_step_impl_refine lt_reverse_step_inv initial lt_initial_inv\<close>)
  have correct: "nfoldli [1..<k] (\<lambda>_. True) (lt_correct_impl semi) idom \<le>
    SPEC (\<lambda>idom'. ((semi, anc, lab, bkt, idom'), foldl lt_correct_step ?mid [1..<k]) \<in> lt_rel k \<and>
      lt_inv k (foldl lt_correct_step ?mid [1..<k]))"
    if "((semi, anc, lab, bkt, idom), ?mid) \<in> lt_rel k" "lt_inv k ?mid" for semi anc lab bkt idom
    by (rule nfoldli_foldl_rule[where
          R="\<lambda>idom' s. ((semi, anc, lab, bkt, idom'), s) \<in> lt_rel k" and I="lt_inv k"
          and g=lt_correct_step])
      (use that in \<open>auto intro!: lt_correct_impl_refine lt_correct_step_inv\<close>)
  show ?thesis
    unfolding lt_numbered_impl_def
    apply (refine_vcg lt_iota_impl_correct reverse correct)
    by (auto simp: lt_numbered_def lt_rel_def lt_inv_def dest: lt_state_boundedD(4))
qed

text \<open>The functional algorithm only reads predecessors and parents of
  the vertices @{term "1::nat"} to @{term "k - 1"}.\<close>

lemma lt_numbered_cong:
  assumes "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> preds w = preds' w"
    and "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w = par' w"
  shows "lt_numbered k preds par = lt_numbered k preds' par'"
proof -
  have "foldl (lt_reverse_step k preds par) s ws = foldl (lt_reverse_step k preds' par') s ws"
    if "set ws \<subseteq> {1..<k}" for s ws
    using that assms by (induction ws arbitrary: s) (simp_all add: lt_reverse_step_def)
  then show ?thesis by (simp add: lt_numbered_def)
qed

end
