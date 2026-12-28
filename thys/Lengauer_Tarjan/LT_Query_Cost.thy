theory LT_Query_Cost
  imports LT_Invariants LT_Buckets
begin

section \<open>Operation counts of the numeric phase\<close>

text \<open>The following functions count, for a run of the functional numeric
  phase, the eval queries and the ancestor links that path compression
  rewrites. All bounds of this and the following two theories are bounds
  on these counters. They are not statements about the running time of the
  list-level program or of the generated imperative code: the refinement
  theorems relate results, and no theorem relates the counters to the
  steps of those programs.\<close>

fun lt_compress_work :: "nat \<Rightarrow> nat \<Rightarrow> lt_state \<Rightarrow> nat" where
  "lt_compress_work 0 v s = 0"
| "lt_compress_work (Suc fuel) v s =
    (case lt_ancestor s v of None \<Rightarrow> 0 | Some p \<Rightarrow>
      (case lt_ancestor s p of None \<Rightarrow> 0 | Some q \<Rightarrow>
        Suc (lt_compress_work fuel p s)))"

fun lt_scan_work :: "nat \<Rightarrow> nat \<Rightarrow> lt_state \<Rightarrow> nat list \<Rightarrow> nat" where
  "lt_scan_work fuel w s [] = 0"
| "lt_scan_work fuel w s (v # vs) = lt_compress_work fuel v s +
    lt_scan_work fuel w (scan_predecessor fuel w s v) vs"

fun lt_process_work :: "nat \<Rightarrow> nat \<Rightarrow> lt_state \<Rightarrow> nat list \<Rightarrow> nat" where
  "lt_process_work fuel p s [] = 0"
| "lt_process_work fuel p s (v # vs) = lt_compress_work fuel v s +
    lt_process_work fuel p (process_bucket_vertex fuel p s v) vs"

definition lt_reverse_work ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> lt_state \<Rightarrow> nat \<Rightarrow> nat" where
  "lt_reverse_work fuel preds par s w =
    (let t = foldl (scan_predecessor fuel w) s (preds w);
         b = lt_semi t w;
         linked = lt_link (par w) w (t\<lparr>lt_bucket := (lt_bucket t)(b := w # lt_bucket t b)\<rparr>)
     in lt_scan_work fuel w s (preds w) +
       lt_process_work fuel (par w) linked (lt_bucket linked (par w)))"

definition lt_reverse_queries ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> lt_state \<Rightarrow> nat \<Rightarrow> nat" where
  "lt_reverse_queries fuel preds par s w =
    (let t = foldl (scan_predecessor fuel w) s (preds w);
         b = lt_semi t w;
         linked = lt_link (par w) w (t\<lparr>lt_bucket := (lt_bucket t)(b := w # lt_bucket t b)\<rparr>)
     in length (preds w) + length (lt_bucket linked (par w)))"

text \<open>The totals over the reverse pass, which visits the vertices
  @{term w}, @{term "w - 1"}, \dots, @{term "1::nat"}.\<close>

fun lt_reverse_total_work ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> lt_state \<Rightarrow> nat" where
  "lt_reverse_total_work 0 fuel preds par s = 0"
| "lt_reverse_total_work (Suc w) fuel preds par s =
    lt_reverse_work fuel preds par s (Suc w) +
      lt_reverse_total_work w fuel preds par (lt_reverse_step fuel preds par s (Suc w))"

fun lt_reverse_total_queries ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> lt_state \<Rightarrow> nat" where
  "lt_reverse_total_queries 0 fuel preds par s = 0"
| "lt_reverse_total_queries (Suc w) fuel preds par s =
    lt_reverse_queries fuel preds par s (Suc w) +
      lt_reverse_total_queries w fuel preds par (lt_reverse_step fuel preds par s (Suc w))"

subsection \<open>Eval queries and pending bucket entries\<close>

text \<open>Every vertex enters a bucket once and is queried when it leaves
  it. Hence the number of bucket queries is bounded by the number of
  processed vertices.\<close>

definition lt_bucket_potential :: "nat \<Rightarrow> lt_state \<Rightarrow> nat" where
  "lt_bucket_potential k s = (\<Sum>i<k. length (lt_bucket s i))"

lemma lt_bucket_potential_update:
  assumes "j < k"
  shows "lt_bucket_potential k (s\<lparr>lt_bucket := (lt_bucket s)(j := xs)\<rparr>) +
    length (lt_bucket s j) = lt_bucket_potential k s + length xs"
proof -
  have rest: "(\<Sum>i\<in>{..<k} - {j}. length (((lt_bucket s)(j := xs)) i)) =
      (\<Sum>i\<in>{..<k} - {j}. length (lt_bucket s i))"
    by (rule sum.cong) auto
  show ?thesis using assms rest
    by (simp add: lt_bucket_potential_def sum.remove[of "{..<k}" j])
qed

lemma lt_reverse_step_query_potential:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes inv: "lt_inv k s" and wb: "w < k"
    and row: "set (preds w) \<subseteq> {..<k}" and pb: "par w < k"
  shows "lt_reverse_queries fuel preds par s w +
    lt_bucket_potential k (lt_reverse_step fuel preds par s w) =
    length (preds w) + lt_bucket_potential k s + 1"
proof -
  let ?t = "foldl (scan_predecessor fuel w) s (preds w)"
  have "lt_inv k ?t" by (rule scan_fold_inv[OF inv wb row])
  then have bt: "lt_state_bounded k ?t" by (simp add: lt_inv_def)
  let ?key = "lt_semi ?t w"
  have kb: "?key < k" by (rule lt_state_boundedD(1)[OF bt wb])
  let ?u = "?t\<lparr>lt_bucket := (lt_bucket ?t)(?key := w # lt_bucket ?t ?key)\<rparr>"
  let ?linked = "lt_link (par w) w ?u"
  let ?ready = "lt_bucket ?linked (par w)"
  let ?finished = "foldl (process_bucket_vertex fuel (par w)) ?linked ?ready"
  have scan: "lt_bucket_potential k ?t = lt_bucket_potential k s"
    by (simp add: lt_bucket_potential_def)
  have insertion: "lt_bucket_potential k ?u = lt_bucket_potential k s + 1"
    using lt_bucket_potential_update[OF kb, where s = "?t" and xs = "w # lt_bucket ?t ?key"]
    by (simp add: scan)
  have link: "lt_bucket_potential k ?linked = lt_bucket_potential k ?u"
    by (simp add: lt_bucket_potential_def lt_link_def)
  have finish: "lt_bucket_potential k ?finished = lt_bucket_potential k ?linked"
    by (simp add: lt_bucket_potential_def)
  have clearing:
    "lt_bucket_potential k (?finished\<lparr>lt_bucket := (lt_bucket ?finished)(par w := [])\<rparr>) +
      length ?ready = lt_bucket_potential k ?finished"
    using lt_bucket_potential_update[OF pb, where s = "?finished" and xs = "[]"] by simp
  show ?thesis using insertion link finish clearing
    by (simp add: lt_reverse_queries_def lt_reverse_step_def Let_def)
qed

lemma lt_reverse_total_query_potential:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes inv: "lt_inv k s" and counter: "Suc remaining \<le> k"
    and rows: "\<forall>w<k. set (preds w) \<subseteq> {..<k}"
    and parents: "\<forall>w. 0 < w \<longrightarrow> w < k \<longrightarrow> par w < w"
  shows "lt_reverse_total_queries remaining fuel preds par s +
    lt_bucket_potential k (foldl (lt_reverse_step fuel preds par) s (rev [1..<Suc remaining])) =
    sum_list (map (\<lambda>w. length (preds w)) [1..<Suc remaining]) +
      lt_bucket_potential k s + remaining"
  using inv counter
proof (induction remaining arbitrary: s)
  case 0
  then show ?case by simp
next
  case (Suc remaining)
  let ?w = "Suc remaining"
  have wb: "?w < k" and counter: "Suc remaining \<le> k" using Suc.prems(2) by auto
  have row: "set (preds ?w) \<subseteq> {..<k}" using rows wb by blast
  have pw: "par ?w < ?w" using parents wb by simp
  then have pb: "par ?w < k" using wb by simp
  have inv': "lt_inv k (lt_reverse_step fuel preds par s ?w)"
    by (rule lt_reverse_step_inv[where preds = preds and par = par, OF Suc.prems(1) wb row pw])
  have step: "lt_reverse_queries fuel preds par s ?w +
      lt_bucket_potential k (lt_reverse_step fuel preds par s ?w) =
      length (preds ?w) + lt_bucket_potential k s + 1"
    by (rule lt_reverse_step_query_potential[where preds = preds and par = par,
          OF Suc.prems(1) wb row pb])
  note tail = Suc.IH[OF inv' counter]
  show ?case using step tail by (simp add: upt_Suc_append)
qed

text \<open>The reverse pass issues at most one eval query per stored
  predecessor and one per processed vertex.\<close>

theorem lt_reverse_total_queries_bound:
  fixes preds :: "nat \<Rightarrow> nat list"
  assumes "Suc remaining \<le> k"
    and "\<And>w. w < k \<Longrightarrow> set (preds w) \<subseteq> {..<k}"
    and "\<And>w. 0 < w \<Longrightarrow> w < k \<Longrightarrow> par w < w"
  shows "lt_reverse_total_queries remaining fuel preds par lt_initial \<le>
    sum_list (map (\<lambda>w. length (preds w)) [0..<k]) + remaining"
proof -
  have rows: "\<forall>w<k. set (preds w) \<subseteq> {..<k}" using assms(2) by blast
  have parents: "\<forall>w. 0 < w \<longrightarrow> w < k \<longrightarrow> par w < w" using assms(3) by blast
  note identity = lt_reverse_total_query_potential[where fuel = fuel and preds = preds
      and par = par, OF lt_initial_inv assms(1) rows parents]
  have initial: "lt_bucket_potential k lt_initial = 0"
    by (simp add: lt_bucket_potential_def lt_initial_def)
  have subset: "{1..<Suc remaining} \<subseteq> {0..<k}" using assms(1) by auto
  have sums: "sum_list (map (\<lambda>w. length (preds w)) [1..<Suc remaining]) \<le>
      sum_list (map (\<lambda>w. length (preds w)) [0..<k])"
    by (simp only: sum_list_distinct_conv_sum_set[OF distinct_upt] set_upt)
      (rule sum_mono2[OF finite_atLeastLessThan subset]; simp)
  show ?thesis using identity initial sums by arith
qed

end
