theory LT_Refine
  imports LT_Correctness LT_Refine_DFS LT_Refine_Numbered
begin

section \<open>The complete list-level program\<close>

text \<open>This theory assembles the list-level depth-first search and the
  list-level numeric phase into one program on adjacency lists and shows
  that it refines the abstract algorithm @{const lt_dominators}. Two
  small loops are added: one computes the predecessor lists of the
  numbered graph, the other translates the numeric immediate-dominator
  table back to the vertices of the input.\<close>

subsection \<open>Predecessor lists of the numbered graph\<close>

definition add_pred :: "nat list \<Rightarrow> nat \<Rightarrow> nat list list \<Rightarrow> nat \<Rightarrow> nat list list" where
  "add_pred num i pr v = pr[num ! v := i # pr ! (num ! v)]"

definition preds_of :: "nat list list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list list" where
  "preds_of succs num vertex k =
    foldl (\<lambda>pr i. foldl (add_pred num i) pr (succs ! (vertex ! i))) (replicate k []) [0..<k]"

lemma add_pred_fold:
  assumes "\<And>v. v \<in> set vs \<Longrightarrow> num ! v < length pr"
  shows "length (foldl (add_pred num i) pr vs) = length pr \<and>
    (\<forall>w < length pr. set (foldl (add_pred num i) pr vs ! w) =
      set (pr ! w) \<union> (if w \<in> (!) num ` set vs then {i} else {}))"
  using assms
proof (induction vs arbitrary: pr)
  case Nil
  show ?case by simp
next
  case (Cons v vs)
  have "\<And>u. u \<in> set vs \<Longrightarrow> num ! u < length (add_pred num i pr v)"
    using Cons.prems by (simp add: add_pred_def)
  from Cons.IH[OF this] Cons.prems[of v] show ?case
    by (auto simp: add_pred_def nth_list_update split: if_splits)
qed

lemma preds_fold:
  assumes "\<And>i v. i \<in> set is \<Longrightarrow> v \<in> set (succs ! (vertex ! i)) \<Longrightarrow> num ! v < length pr"
  shows "length (foldl (\<lambda>pr i. foldl (add_pred num i) pr (succs ! (vertex ! i))) pr is) =
      length pr \<and>
    (\<forall>w < length pr.
      set (foldl (\<lambda>pr i. foldl (add_pred num i) pr (succs ! (vertex ! i))) pr is ! w) =
      set (pr ! w) \<union> {i \<in> set is. w \<in> (!) num ` set (succs ! (vertex ! i))})"
  using assms
proof (induction "is" arbitrary: pr)
  case Nil
  show ?case by simp
next
  case (Cons i "is")
  let ?pr = "foldl (add_pred num i) pr (succs ! (vertex ! i))"
  have "num ! v < length pr" if "v \<in> set (succs ! (vertex ! i))" for v
    by (rule Cons.prems[OF _ that]) simp
  note first = add_pred_fold[of "succs ! (vertex ! i)" num pr i, OF this]
  have "num ! v < length ?pr" if "j \<in> set is" "v \<in> set (succs ! (vertex ! j))" for j v
    using Cons.prems[OF _ that(2)] that(1) first by simp
  from Cons.IH[OF this] first show ?case by auto
qed

lemma preds_of_correct:
  assumes "\<forall>i<k. \<forall>v \<in> set (succs ! (vertex ! i)). num ! v < k"
  shows "length (preds_of succs num vertex k) = k"
    and "w < k \<Longrightarrow> set (preds_of succs num vertex k ! w) =
      {i. i < k \<and> w \<in> (!) num ` set (succs ! (vertex ! i))}"
  using preds_fold[of "[0..<k]" succs vertex num "replicate k []"] assms
  by (simp_all add: preds_of_def)

lemma add_pred_fold_total:
  assumes "\<And>v. v \<in> set vs \<Longrightarrow> num ! v < length pr"
  shows "sum_list (map length (foldl (add_pred num i) pr vs)) =
    sum_list (map length pr) + length vs"
  using assms
proof (induction vs arbitrary: pr)
  case Nil
  show ?case by simp
next
  case (Cons v vs)
  let ?j = "num ! v"
  have j: "?j < length pr" using Cons.prems by simp
  have "\<And>u. u \<in> set vs \<Longrightarrow> num ! u < length (add_pred num i pr v)"
    using Cons.prems by (simp add: add_pred_def)
  from Cons.IH[OF this]
  have "sum_list (map length (foldl (add_pred num i) pr (v # vs))) =
      sum_list (map length (add_pred num i pr v)) + length vs" by simp
  also have "map length (add_pred num i pr v) = (map length pr)[?j := Suc (length (pr ! ?j))]"
    by (simp add: add_pred_def map_update)
  also have "sum_list \<dots> = Suc (sum_list (map length pr))"
    using j by (simp add: sum_list_update)
  finally show ?case by simp
qed

text \<open>The predecessor lists store one entry per edge that leaves a
  numbered vertex.\<close>

lemma preds_of_total:
  assumes "\<forall>i<k. \<forall>v \<in> set (succs ! (vertex ! i)). num ! v < k"
  shows "sum_list (map length (preds_of succs num vertex k)) =
    (\<Sum>i\<leftarrow>[0..<k]. length (succs ! (vertex ! i)))"
proof -
  let ?row = "\<lambda>pr i. foldl (add_pred num i) pr (succs ! (vertex ! i))"
  have *: "length (foldl ?row pr is) = k \<and> sum_list (map length (foldl ?row pr is)) =
      sum_list (map length pr) + (\<Sum>i\<leftarrow>is. length (succs ! (vertex ! i)))"
    if "length pr = k" "set is \<subseteq> {..<k}" for pr "is"
    using that
  proof (induction "is" arbitrary: pr)
    case Nil
    then show ?case by simp
  next
    case (Cons i "is")
    have bound: "num ! v < length pr" if "v \<in> set (succs ! (vertex ! i))" for v
      using assms Cons.prems that by auto
    have len: "length (?row pr i) = k"
      using add_pred_fold[of "succs ! (vertex ! i)" num pr i, OF bound] Cons.prems(1)
      by simp
    from Cons.IH[OF len] Cons.prems(2) add_pred_fold_total[where i = i, OF bound]
    show ?case by simp
  qed
  have "set [0..<k] \<subseteq> {..<k}" by auto
  from *[of "replicate k []" "[0..<k]", OF _ this] show ?thesis
    by (simp add: preds_of_def sum_list_replicate)
qed

definition preds_add_impl :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list list \<Rightarrow> nat list list nres" where
  "preds_add_impl num i v pr = do {
    ASSERT (v < length num);
    let j = num ! v;
    ASSERT (j < length pr);
    RETURN (pr[j := i # pr ! j])
  }"

definition preds_impl ::
  "nat list list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list list nres" where
  "preds_impl succs num vertex k =
    nfoldli [0..<k] (\<lambda>_. True) (\<lambda>i pr. do {
      ASSERT (i < length vertex);
      let u = vertex ! i;
      ASSERT (u < length succs);
      nfoldli (succs ! u) (\<lambda>_. True) (preds_add_impl num i) pr
    }) (replicate k [])"

lemma preds_impl_correct:
  assumes vertex: "k \<le> length vertex" "\<And>i. i < k \<Longrightarrow> vertex ! i < length succs"
    and num: "\<And>i v. i < k \<Longrightarrow> v \<in> set (succs ! (vertex ! i)) \<Longrightarrow>
      v < length num \<and> num ! v < k"
  shows "preds_impl succs num vertex k \<le> SPEC (\<lambda>pr. pr = preds_of succs num vertex k)"
proof -
  have add: "preds_add_impl num i v pr \<le> SPEC (\<lambda>pr'. pr' = add_pred num i pr v)"
    if "v < length num" "num ! v < length pr" for i v pr
    unfolding preds_add_impl_def by (refine_vcg) (use that in \<open>simp_all add: add_pred_def\<close>)
  have row: "nfoldli (succs ! (vertex ! i)) (\<lambda>_. True) (preds_add_impl num i) pr \<le>
      SPEC (\<lambda>pr'. pr' = foldl (add_pred num i) pr (succs ! (vertex ! i)) \<and> length pr' = k)"
    if "i < k" "length pr = k" for i pr
  proof -
    have "nfoldli (succs ! (vertex ! i)) (\<lambda>_. True) (preds_add_impl num i) pr \<le>
      SPEC (\<lambda>pr'. pr' = foldl (add_pred num i) pr (succs ! (vertex ! i)) \<and>
        length (foldl (add_pred num i) pr (succs ! (vertex ! i))) = k)"
    proof (rule nfoldli_foldl_rule[where R="(=)" and I="\<lambda>pr. length pr = k"])
      fix v c and a :: "nat list list"
      assume v: "v \<in> set (succs ! (vertex ! i))" and c: "c = a" and len: "length a = k"
      show "preds_add_impl num i v c \<le> SPEC (\<lambda>c'. c' = add_pred num i a v)"
        unfolding c by (rule add) (use num[OF that(1) v] len in simp_all)
    next
      fix v and a :: "nat list list"
      assume "length a = k"
      then show "length (add_pred num i a v) = k" by (simp add: add_pred_def)
    qed (use that in simp_all)
    then show ?thesis by (rule order_trans) auto
  qed
  have "preds_impl succs num vertex k \<le> SPEC (\<lambda>pr. pr = preds_of succs num vertex k \<and>
      length (preds_of succs num vertex k) = k)"
    unfolding preds_impl_def preds_of_def
  proof (rule nfoldli_foldl_rule[where R="(=)" and I="\<lambda>pr. length pr = k"])
    fix i c a
    assume "i \<in> set [0..<k]" "c = a" and len: "length (a :: nat list list) = k"
    then have ik: "i < k" and c: "c = a" by simp_all
    have "nfoldli (succs ! (vertex ! i)) (\<lambda>_. True) (preds_add_impl num i) a \<le>
        SPEC (\<lambda>c'. c' = foldl (add_pred num i) a (succs ! (vertex ! i)))"
      by (rule order_trans[OF row[OF ik len]]) auto
    then show "do {
        ASSERT (i < length vertex);
        let u = vertex ! i;
        ASSERT (u < length succs);
        nfoldli (succs ! u) (\<lambda>_. True) (preds_add_impl num i) c
      } \<le> SPEC (\<lambda>c'. c' = foldl (add_pred num i) a (succs ! (vertex ! i)))"
      using ik vertex by (simp add: c Let_def)
  next
    fix i and a :: "nat list list"
    assume "i \<in> set [0..<k]" "length a = k"
    then show "length (foldl (add_pred num i) a (succs ! (vertex ! i))) = k"
      using add_pred_fold[of "succs ! (vertex ! i)" num a i] num[of i] by simp
  qed simp_all
  then show ?thesis by (rule order_trans) auto
qed

subsection \<open>Translating the result\<close>

definition idom_table_step ::
  "nat list \<Rightarrow> nat option list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat option list" where
  "idom_table_step vertex idom res i =
    (case idom ! i of None \<Rightarrow> res | Some d \<Rightarrow> res[vertex ! i := Some (vertex ! d)])"

definition idom_table :: "nat \<Rightarrow> nat list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat option list" where
  "idom_table n vertex idom k =
    foldl (idom_table_step vertex idom) (replicate n None) [0..<k]"

lemma idom_table_correct:
  assumes inj: "\<forall>i<k. \<forall>j<k. vertex ! i = vertex ! j \<longrightarrow> i = j"
    and bound: "\<forall>i<k. vertex ! i < n"
  shows "length (idom_table n vertex idom k) = n"
    and "\<And>i. i < k \<Longrightarrow>
      idom_table n vertex idom k ! (vertex ! i) = map_option ((!) vertex) (idom ! i)"
    and "\<And>v. v < n \<Longrightarrow> v \<notin> (!) vertex ` {..<k} \<Longrightarrow> idom_table n vertex idom k ! v = None"
proof -
  let ?t = "\<lambda>j. foldl (idom_table_step vertex idom) (replicate n None) [0..<j]"
  have "length (?t j) = n \<and>
      (\<forall>i<j. ?t j ! (vertex ! i) = map_option ((!) vertex) (idom ! i)) \<and>
      (\<forall>v<n. v \<notin> (!) vertex ` {..<j} \<longrightarrow> ?t j ! v = None)" if "j \<le> k" for j
    using that
  proof (induction j)
    case 0
    show ?case by simp
  next
    case (Suc j)
    define T where "T = ?t j"
    from Suc.prems have jk: "j < k" by simp
    have conj: "length T = n \<and>
      (\<forall>i<j. T ! (vertex ! i) = map_option ((!) vertex) (idom ! i)) \<and>
      (\<forall>v<n. v \<notin> (!) vertex ` {..<j} \<longrightarrow> T ! v = None)"
      unfolding T_def by (rule Suc.IH) (use jk in simp)
    note IH = conj[THEN conjunct1] conj[THEN conjunct2, THEN conjunct1, rule_format]
      conj[THEN conjunct2, THEN conjunct2, rule_format]
    have step: "?t (Suc j) = idom_table_step vertex idom T j" by (simp add: T_def)
    have distinct: "vertex ! i \<noteq> vertex ! j" if "i < j" for i
    proof
      assume eq: "vertex ! i = vertex ! j"
      have "i = j" by (rule inj[rule_format, OF _ jk eq]) (use that jk in simp)
      then show False using that by simp
    qed
    have fresh: "vertex ! j \<notin> (!) vertex ` {..<j}"
    proof
      assume "vertex ! j \<in> (!) vertex ` {..<j}"
      then obtain i where "i < j" "vertex ! j = vertex ! i" by (auto simp: image_iff)
      with distinct[of i] show False by simp
    qed
    have bj: "vertex ! j < n" using bound jk by simp
    show ?case
    proof (intro conjI allI impI)
      show "length (?t (Suc j)) = n"
        unfolding step using IH(1) by (simp add: idom_table_step_def split: option.split)
    next
      fix i assume "i < Suc j"
      then consider "i < j" | "i = j" by linarith
      then show "?t (Suc j) ! (vertex ! i) = map_option ((!) vertex) (idom ! i)"
      proof cases
        case 1
        then show ?thesis
          unfolding step using IH(2)[OF 1] distinct[OF 1]
          by (simp add: idom_table_step_def split: option.split)
      next
        case 2
        show ?thesis
          unfolding step 2 using IH(1) bj IH(3)[OF bj fresh]
          by (simp add: idom_table_step_def split: option.split)
      qed
    next
      fix v assume v: "v < n" "v \<notin> (!) vertex ` {..<Suc j}"
      then have "v \<noteq> vertex ! j" "v \<notin> (!) vertex ` {..<j}" by (auto simp: lessThan_Suc)
      then show "?t (Suc j) ! v = None"
        unfolding step using IH(3)[OF v(1)]
        by (simp add: idom_table_step_def split: option.split)
    qed
  qed
  note final = this[OF order_refl]
  show "length (idom_table n vertex idom k) = n"
    unfolding idom_table_def by (rule final[THEN conjunct1])
  show "\<And>i. i < k \<Longrightarrow>
      idom_table n vertex idom k ! (vertex ! i) = map_option ((!) vertex) (idom ! i)"
    unfolding idom_table_def by (rule final[THEN conjunct2, THEN conjunct1, rule_format])
  show "\<And>v. v < n \<Longrightarrow> v \<notin> (!) vertex ` {..<k} \<Longrightarrow> idom_table n vertex idom k ! v = None"
    unfolding idom_table_def by (rule final[THEN conjunct2, THEN conjunct2, rule_format])
qed

definition idom_table_impl ::
  "nat \<Rightarrow> nat list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat option list nres" where
  "idom_table_impl n vertex idom k =
    nfoldli [0..<k] (\<lambda>_. True) (\<lambda>i res. do {
      ASSERT (i < length idom);
      case idom ! i of
        None \<Rightarrow> RETURN res
      | Some d \<Rightarrow> do {
          ASSERT (i < length vertex \<and> d < length vertex);
          let v = vertex ! i;
          ASSERT (v < length res);
          RETURN (res[v := Some (vertex ! d)])
        }
    }) (replicate n None)"

lemma idom_table_impl_correct:
  assumes "k \<le> length idom" "k \<le> length vertex" "\<And>i. i < k \<Longrightarrow> vertex ! i < n"
    and "\<And>i d. i < k \<Longrightarrow> idom ! i = Some d \<Longrightarrow> d < k"
  shows "idom_table_impl n vertex idom k \<le> SPEC (\<lambda>res. res = idom_table n vertex idom k)"
proof -
  have "idom_table_impl n vertex idom k \<le> SPEC (\<lambda>res. res = idom_table n vertex idom k \<and>
      length (idom_table n vertex idom k) = n)"
    unfolding idom_table_impl_def idom_table_def
  proof (rule nfoldli_foldl_rule[where R="(=)" and I="\<lambda>res. length res = n"])
    fix i c a
    assume "i \<in> set [0..<k]" "c = a" "length (a :: nat option list) = n"
    then have ik: "i < k" and c: "c = a" and len: "length a = n" by simp_all
    note b = assms(4)[OF ik]
    show "do {
        ASSERT (i < length idom);
        case idom ! i of
          None \<Rightarrow> RETURN c
        | Some d \<Rightarrow> do {
            ASSERT (i < length vertex \<and> d < length vertex);
            let v = vertex ! i;
            ASSERT (v < length c);
            RETURN (c[v := Some (vertex ! d)])
          }
      } \<le> SPEC (\<lambda>c'. c' = idom_table_step vertex idom a i)"
      apply refine_vcg
      using assms(1-3) ik len by (auto simp: c idom_table_step_def dest: b)
  qed (simp_all add: idom_table_step_def split: option.split)
  then show ?thesis by (rule order_trans) auto
qed

subsection \<open>The program\<close>

definition lt_impl :: "nat \<Rightarrow> nat list list \<Rightarrow> nat \<Rightarrow> nat option list nres" where
  "lt_impl n succs r = do {
    (num, vertex, par, k) \<leftarrow> dfs_impl n succs r;
    preds \<leftarrow> preds_impl succs num vertex k;
    idom \<leftarrow> lt_numbered_impl k preds par;
    idom_table_impl n vertex idom k
  }"

definition lt_table_rel :: "nat \<Rightarrow> (nat option list \<times> (nat \<Rightarrow> nat option)) set" where
  "lt_table_rel n = {(res, idom). length res = n \<and> (\<forall>v<n. res ! v = idom v)}"

lemma SPEC_bind_RETURN_refine:
  assumes "m \<le> SPEC (\<lambda>x. \<exists>p. \<Phi> p \<and> (x, f p) \<in> R)"
  shows "m \<le> \<Down>R (SPEC \<Phi> \<bind> (\<lambda>p. RETURN (f p)))"
  using assms by (simp add: pw_le_iff refine_pw_simps) blast

context lt_input
begin

text \<open>The arrays computed by the list-level search agree with the
  numbering of the abstract search.\<close>

lemma dfs_arrays_run:
  assumes run: "lt_run G r s" and arrays: "dfs_arrays n num vertex par k (state.more s)"
  shows "k = length (dfs_order s)" and "0 < k" and "k \<le> n"
    and "\<And>i. i < k \<Longrightarrow> vertex ! i = dfs_order s ! i"
    and "\<And>i. i < k \<Longrightarrow> vertex ! i \<in> reachable"
    and "\<And>v. v \<in> reachable \<Longrightarrow> v < n \<and> num ! v = index (dfs_order s) v"
    and "\<And>i. 0 < i \<Longrightarrow> i < k \<Longrightarrow>
      par ! i = index (dfs_order s) (dfs_parent s (dfs_order s ! i)) \<and> par ! i < i"
    and "\<And>i v. i < k \<Longrightarrow> v \<in> set (succs ! (vertex ! i)) \<Longrightarrow> v \<in> reachable"
proof -
  interpret run: lt_run G r s by (rule run)
  note [simp del] = lt_graph_simps
  have edge_iff: "(u, v) \<in> E \<longleftrightarrow> u < n \<and> v \<in> set (succs ! u)" for u v
    by (simp add: lt_graph_simps)
  note d = dfs_arraysD[OF arrays, folded dfs_order_def]
  have k: "k = run.k" using d(6) by (simp add: run.k_def)
  have kn: "k \<le> n" by (rule dfs_arrays_bound[OF arrays])
  have reach: "v < n" if "v \<in> reachable" for v
    using that reachable_V by (auto simp: lt_graph_simps)
  have vertex: "vertex ! i = run.order ! i" if "i < k" for i using d(7)[OF that] .
  have vertex_reach: "vertex ! i \<in> reachable" if "i < k" for i
    using that by (simp add: vertex k)
  have num: "num ! v = run.num v" if "v \<in> reachable" for v
    using d(8)[OF reach[OF that]] that by simp
  have par: "par ! i = run.par i" and par_less: "par ! i < i" if "0 < i" "i < k" for i
  proof -
    note edge = run.par_tree_edge[OF that(1) that(2)[unfolded k]]
    then have "(run.order ! i, Some (run.order ! run.par i)) \<in> set (state.more s)"
      using run.trace_facts(3) by blast
    from d(9)[OF this] have "par ! run.num (run.order ! i) = run.num (run.order ! run.par i)"
      by simp
    then show "par ! i = run.par i" using edge(2) that(2) by (simp add: k)
    then show "par ! i < i" using edge(2) by simp
  qed
  have succ_reach: "v \<in> reachable" if "i < k" "v \<in> set (succs ! (vertex ! i))" for i v
  proof -
    have "(vertex ! i, v) \<in> E"
      using that reach[OF vertex_reach[OF that(1)]] by (simp add: edge_iff)
    then show ?thesis by (rule reachable_step[OF vertex_reach[OF that(1)]])
  qed
  show "k = length (dfs_order s)" using k by (simp add: run.k_def)
  show "0 < k" using run.k_positive by (simp add: k)
  show "k \<le> n" by (rule kn)
  show "\<And>i. i < k \<Longrightarrow> vertex ! i = dfs_order s ! i" by (rule vertex)
  show "\<And>i. i < k \<Longrightarrow> vertex ! i \<in> reachable" by (rule vertex_reach)
  show "\<And>v. v \<in> reachable \<Longrightarrow> v < n \<and> num ! v = index (dfs_order s) v"
    using reach num by simp
  show "\<And>i. 0 < i \<Longrightarrow> i < k \<Longrightarrow>
      par ! i = index (dfs_order s) (dfs_parent s (dfs_order s ! i)) \<and> par ! i < i"
    using par par_less by (simp add: run.par_def)
  show "\<And>i v. i < k \<Longrightarrow> v \<in> set (succs ! (vertex ! i)) \<Longrightarrow> v \<in> reachable"
    by (rule succ_reach)
qed

lemma numeric_phase:
  assumes run: "lt_run G r s" and arrays: "dfs_arrays n num vertex par k (state.more s)"
  shows "do {
      preds \<leftarrow> preds_impl succs num vertex k;
      idom \<leftarrow> lt_numbered_impl k preds par;
      idom_table_impl n vertex idom k
    } \<le> SPEC (\<lambda>res. \<exists>p. lt_preds_spec E (dfs_order s) p \<and>
      (res, lt_idom_map (dfs_order s) (lt_numbered (length (dfs_order s)) p
        (\<lambda>i. index (dfs_order s) (dfs_parent s (dfs_order s ! i))))) \<in> lt_table_rel n)"
proof -
  interpret run: lt_run G r s by (rule run)
  note [simp del] = lt_graph_simps
  have edge_iff: "(u, v) \<in> E \<longleftrightarrow> u < n \<and> v \<in> set (succs ! u)" for u v
    by (simp add: lt_graph_simps)
  note f = dfs_arrays_run[OF run arrays]
  note d = dfs_arraysD[OF arrays, folded dfs_order_def]
  have k: "k = run.k" using f(1) by (simp add: run.k_def)
  note kn = f(3) and vertex = f(4) and vertex_reach = f(5) and succ_reach = f(8)
  have reach: "v < n" if "v \<in> reachable" for v using f(6)[OF that] by simp
  have num: "num ! v = run.num v" if "v \<in> reachable" for v using f(6)[OF that] by simp
  have par: "par ! i = run.par i" and par_less: "par ! i < i" if "0 < i" "i < k" for i
    using f(7)[OF that] by (simp_all add: run.par_def)
  have num_bound: "\<forall>i<k. \<forall>v \<in> set (succs ! (vertex ! i)). num ! v < k"
    using succ_reach by (auto simp: num k)
  have num_length: "v < length num" if "i < k" "v \<in> set (succs ! (vertex ! i))" for i v
    using reach[OF succ_reach[OF that]] by (simp add: d(3))
  let ?pr = "preds_of succs num vertex k"
  note pr = preds_of_correct[OF num_bound]
  have rows: "set (?pr ! w) \<subseteq> {..<k}" if "w < k" for w using pr(2)[OF that] by auto
  have spec: "lt_preds_spec E run.order ((!) ?pr)"
    unfolding lt_preds_spec_def
  proof (intro allI impI)
    fix w assume "w < length run.order"
    then have wk: "w < k" by (simp add: k run.k_def)
    have "{i. i < k \<and> w \<in> (!) num ` set (succs ! (vertex ! i))} =
        {run.num u |u. u \<in> set run.order \<and> (u, run.order ! w) \<in> E}"
    proof (intro set_eqI iffI)
      fix i assume "i \<in> {i. i < k \<and> w \<in> (!) num ` set (succs ! (vertex ! i))}"
      then obtain v where ik: "i < k" and v: "v \<in> set (succs ! (vertex ! i))"
        and w: "w = num ! v" by blast
      have "w = run.num v" using num[OF succ_reach[OF ik v]] w by simp
      then have "run.order ! w = v" using succ_reach[OF ik v] by simp
      moreover have "(vertex ! i, v) \<in> E"
        using v reach[OF vertex_reach[OF ik]] by (simp add: edge_iff)
      ultimately have "(run.order ! i, run.order ! w) \<in> E" using vertex[OF ik] by simp
      moreover have "i = run.num (run.order ! i)" using ik by (simp add: k)
      moreover have "run.order ! i \<in> set run.order"
        using vertex_reach[OF ik] vertex[OF ik] by simp
      ultimately show "i \<in> {run.num u |u. u \<in> set run.order \<and> (u, run.order ! w) \<in> E}"
        by blast
    next
      fix i assume "i \<in> {run.num u |u. u \<in> set run.order \<and> (u, run.order ! w) \<in> E}"
      then obtain u where i: "i = run.num u" and u: "u \<in> reachable"
        and edge: "(u, run.order ! w) \<in> E" by auto
      have ik: "i < k" using u by (simp add: i k)
      have vi: "vertex ! i = u" unfolding vertex[OF ik] using u by (simp add: i)
      have target: "run.order ! w \<in> set (succs ! (vertex ! i))"
        using edge by (simp add: vi edge_iff)
      have "num ! (run.order ! w) = w"
        using num[OF succ_reach[OF ik target]] wk by (simp add: k)
      then show "i \<in> {i. i < k \<and> w \<in> (!) num ` set (succs ! (vertex ! i))}"
        using ik target by force
    qed
    then show "set (?pr ! w) = {run.num u |u. u \<in> set run.order \<and> (u, run.order ! w) \<in> E}"
      using pr(2)[OF wk] by simp
  qed
  let ?t = "lt_numbered k ((!) ?pr) ((!) par)"
  have t: "lt_numbered run.k ((!) ?pr) run.par = ?t"
    unfolding k[symmetric] by (rule lt_numbered_cong) (simp_all add: par)
  have inj: "\<forall>i<k. \<forall>j<k. vertex ! i = vertex ! j \<longrightarrow> i = j"
    using run.order_distinct by (simp add: vertex nth_eq_iff_index_eq k run.k_def)
  have vn: "\<forall>i<k. vertex ! i < n" using reach[OF vertex_reach] by simp
  note table = idom_table_correct[OF inj vn]
  have result: "(idom_table n vertex idom k, lt_idom_map run.order ?t) \<in> lt_table_rel n"
    if len: "length idom = k" and vals: "\<And>v. v < k \<Longrightarrow> idom ! v = lt_idom ?t v"
      and bounds: "\<And>v d. v < k \<Longrightarrow> idom ! v = Some d \<Longrightarrow> d < k" for idom
    unfolding lt_table_rel_def
  proof (intro CollectI case_prodI conjI allI impI)
    show "length (idom_table n vertex idom k) = n" by (rule table(1))
    fix v assume v: "v < n"
    show "idom_table n vertex idom k ! v = lt_idom_map run.order ?t v"
    proof (cases "v \<in> reachable")
      case True
      let ?i = "run.num v"
      have ik: "?i < k" using True by (simp add: k)
      have "idom_table n vertex idom k ! (vertex ! ?i) = map_option ((!) vertex) (idom ! ?i)"
        by (rule table(2)[OF ik])
      also have "vertex ! ?i = v" using True by (simp add: vertex[OF ik])
      also have "map_option ((!) vertex) (idom ! ?i) = map_option ((!) run.order) (idom ! ?i)"
        using bounds[OF ik] vertex by (cases "idom ! ?i") simp_all
      finally show ?thesis using True by (simp add: lt_idom_map_def vals[OF ik])
    next
      case False
      have "v \<notin> (!) vertex ` {..<k}" using False vertex_reach by auto
      from table(3)[OF v this] False show ?thesis by (simp add: lt_idom_map_def)
    qed
  qed
  let ?Q = "\<lambda>res. (res, lt_idom_map run.order ?t) \<in> lt_table_rel n"
  have preds: "preds_impl succs num vertex k \<le> SPEC (\<lambda>pr. pr = ?pr)"
    by (rule preds_impl_correct)
      (use kn d(4) vn num_bound num_length length_succs in auto)
  have numbered: "lt_numbered_impl k ?pr par \<le> SPEC (\<lambda>idom. length idom = k \<and>
      (\<forall>v<k. idom ! v = lt_idom ?t v \<and> (\<forall>d. idom ! v = Some d \<longrightarrow> d < k)))"
    by (rule lt_numbered_impl_refine) (use kn d(5) pr(1) rows par_less in auto)
  have table_impl: "idom_table_impl n vertex idom k \<le> SPEC ?Q"
    if "length idom = k" "\<forall>v<k. idom ! v = lt_idom ?t v \<and> (\<forall>d. idom ! v = Some d \<longrightarrow> d < k)"
    for idom
  proof -
    have impl: "idom_table_impl n vertex idom k \<le> SPEC (\<lambda>res. res = idom_table n vertex idom k)"
      by (rule idom_table_impl_correct) (use that kn d(4) vn in auto)
    have "?Q (idom_table n vertex idom k)" by (rule result) (use that in auto)
    then show ?thesis by (intro order_trans[OF impl]) simp
  qed
  have inner: "lt_numbered_impl k ?pr par \<bind> (\<lambda>idom. idom_table_impl n vertex idom k) \<le>
      SPEC ?Q"
    by (rule bind_rule, rule order_trans[OF numbered], rule SPEC_rule, rule table_impl) simp_all
  have outer: "preds_impl succs num vertex k \<bind> (\<lambda>preds. lt_numbered_impl k preds par \<bind>
      (\<lambda>idom. idom_table_impl n vertex idom k)) \<le> SPEC ?Q"
    by (rule bind_rule, rule order_trans[OF preds], rule SPEC_rule) (simp add: inner)
  note t' = t[unfolded run.k_def run.par_def[abs_def]]
  show ?thesis
    by (rule order_trans[OF outer], intro SPEC_rule exI[of _ "(!) ?pr"]) (simp add: spec t')
qed

theorem lt_impl_refine: "lt_impl n succs r \<le> \<Down>(lt_table_rel n) (lt_dominators G)"
  unfolding lt_impl_def lt_dominators_def
proof (rule bind_refine'[OF dfs_impl_refine])
  fix c s
  assume rel: "(c, s) \<in> dfs_result_rel n" and "inres (lt_dfs G) s"
  then have run: "lt_run G r s"
    by (intro lt_run.intro lt_run_axioms.intro flowgraph_axioms)
  obtain num vertex par k where c: "c = (num, vertex, par, k)" by (cases c)
  have arrays: "dfs_arrays n num vertex par k (state.more s)"
    using rel by (simp add: c dfs_result_rel_def)
  show "(case c of (num, vertex, par, k) \<Rightarrow> do {
        preds \<leftarrow> preds_impl succs num vertex k;
        idom \<leftarrow> lt_numbered_impl k preds par;
        idom_table_impl n vertex idom k
      }) \<le> \<Down>(lt_table_rel n) (
        let order = dfs_order s; par = \<lambda>i. index order (dfs_parent s (order ! i))
        in SPEC (lt_preds_spec E order) \<bind>
          (\<lambda>preds. RETURN (lt_idom_map order (lt_numbered (length order) preds par))))"
    unfolding c prod.case Let_def
    by (rule SPEC_bind_RETURN_refine) (rule numeric_phase[OF run arrays])
qed

text \<open>The list-level program returns the immediate-dominator table of
  the input graph: entry @{term v} holds the immediate dominator of
  @{term v} and is empty exactly for the root and the unreachable
  vertices.\<close>

theorem lt_impl_correct:
  "lt_impl n succs r \<le> SPEC (\<lambda>res. length res = n \<and>
    (\<forall>v<n. \<forall>d. res ! v = Some d \<longleftrightarrow> is_idom d v))"
proof -
  note lt_impl_refine
  also have "\<Down>(lt_table_rel n) (lt_dominators G) \<le>
      \<Down>(lt_table_rel n) (SPEC (\<lambda>idom. \<forall>v d. idom v = Some d \<longleftrightarrow> is_idom d v))"
    by (rule conc_fun_mono[THEN monoD, OF lt_dominators_correct])
  also have "\<dots> \<le> SPEC (\<lambda>res. length res = n \<and>
      (\<forall>v<n. \<forall>d. res ! v = Some d \<longleftrightarrow> is_idom d v))"
    by (auto simp: conc_fun_SPEC lt_table_rel_def)
  finally show ?thesis .
qed

end

end
