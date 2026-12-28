theory LT_Scan_Semidominator
  imports LT_Compression LT_DFS_Semidominator
begin

section \<open>Reference queries at a reverse-scan threshold\<close>

text \<open>Before scanning vertex w, precisely the higher numbered vertices
  have been linked to their DFS parents. The existing reference path is
  related below to relational tree ancestry. This adapter identifies the
  query domain without assuming any property of mutable semidominator keys.\<close>

lemma processed_parent_eval_path:
  assumes decreasing: "\<And>u. 0 < u \<Longrightarrow> u < k \<Longrightarrow> par u < u"
    and bound: "v < k"
  shows "set (ranked_forest.eval_path (processed_parent par [Suc w..<k]) v) =
    (if v \<le> w then {v} else
      {u \<in> set (ranked_forest.forest_path (processed_parent par [1..<k]) v). w < u})"
proof -
  interpret full: ranked_forest "processed_parent par [1..<k]"
    by (rule processed_parent_ranked) (use decreasing in auto)
  interpret partial: ranked_forest "processed_parent par [Suc w..<k]"
    by (rule processed_parent_ranked) (use decreasing in auto)
  show ?thesis using bound
  proof (induction v rule: less_induct)
    case (less v)
    show ?case
    proof (cases "v \<le> w")
      case True
      have "processed_parent par [Suc w..<k] v = None"
        using True by (simp add: processed_parent_def)
      then show ?thesis using True by (simp add: partial.eval_path_def)
    next
      case False
      then have wv: "w < v" by simp
      have positive: "0 < v" using wv by arith
      have pv: "par v < v" by (rule decreasing[OF positive less.prems])
      have pk: "par v < k" using pv less.prems by arith
      have full_parent: "processed_parent par [1..<k] v = Some (par v)"
        using positive less.prems by (simp add: processed_parent_def)
      have partial_parent: "processed_parent par [Suc w..<k] v = Some (par v)"
        using wv less.prems by (simp add: processed_parent_def)
      have full_path: "full.forest_path v = v # full.forest_path (par v)"
        using full_parent by (subst full.forest_path.simps) simp
      have partial_path: "partial.eval_path v = v # butlast (partial.forest_path (par v))"
        by (rule partial.eval_path_linked[OF partial_parent])
      show ?thesis
      proof (cases "par v \<le> w")
        case True
        have root: "processed_parent par [Suc w..<k] (par v) = None"
          using True by (simp add: processed_parent_def)
        have tail: "partial.forest_path (par v) = [par v]"
          using root by (subst partial.forest_path.simps) simp
        have low: "u \<le> w" if "u \<in> set (full.forest_path (par v))" for u
          using full.forest_path_bound[OF that] True by arith
        have no_high: "{u \<in> set (full.forest_path (par v)). w < u} = {}"
        proof (rule equals0I)
          fix u assume "u \<in> {u \<in> set (full.forest_path (par v)). w < u}"
          then have mem: "u \<in> set (full.forest_path (par v))" and high: "w < u" by auto
          have "u \<le> w" by (rule low[OF mem])
          with high show False by simp
        qed
        show ?thesis unfolding full_path partial_path tail using wv no_high by auto
      next
        case False
        have linked: "processed_parent par [Suc w..<k] (par v) \<noteq> None"
          using False pk by (simp add: processed_parent_def)
        have tail: "partial.eval_path (par v) = butlast (partial.forest_path (par v))"
          by (simp only: partial.eval_path_def if_not_P[OF linked])
        have ih: "set (partial.eval_path (par v)) =
          {u \<in> set (full.forest_path (par v)). w < u}"
          using less.IH[OF pv pk] False by simp
        show ?thesis using wv full_path partial_path tail ih by auto
      qed
    qed
  qed
qed

lemma processed_parent_eval_ancestors:
  assumes decreasing: "\<And>u. 0 < u \<Longrightarrow> u < k \<Longrightarrow> par u < u"
    and bound: "v < k"
  shows "set (ranked_forest.eval_path (processed_parent par [Suc w..<k]) v) =
    (if v \<le> w then {v} else
      {u. w < u \<and> (u,v) \<in> {(p,x). processed_parent par [1..<k] x = Some p}\<^sup>*})"
proof -
  interpret full: ranked_forest "processed_parent par [1..<k]"
    by (rule processed_parent_ranked) (use decreasing in auto)
  show ?thesis using processed_parent_eval_path[OF decreasing bound, of w]
    by (simp only: full.forest_path_ancestors) auto
qed

context numbered_parent_graph
begin

lemma scan_predecessors_semidominator:
  assumes positive: "0 < w" and bound: "w < n"
    and predecessors: "set vs = {v. v < n \<and> (v,w) \<in> E}"
    and inv: "ranked_forest.lt_segments (processed_parent parent [Suc w..<n]) s"
    and keys: "\<And>u. u < n \<Longrightarrow> lt_semi s u =
      (if w < u then semidominator E n u else u)"
    and recurrence: "semidominator E n w = Min (semi_scan_candidates E
      {(p,x). processed_parent parent [1..<n] x = Some p} n w)"
  shows "lt_semi (foldl (scan_predecessor n w) s vs) w = semidominator E n w"
proof -
  let ?P = "processed_parent parent [Suc w..<n]"
  let ?T = "{(p,x). processed_parent parent [1..<n] x = Some p}"
  let ?C = "semi_scan_candidates E ?T n w"
  interpret partial: ranked_forest ?P
    by (rule processed_parent_ranked) (use parent_less in auto)
  interpret full: ranked_forest "processed_parent parent [1..<n]"
    by (rule processed_parent_ranked) (use parent_less in auto)
  let ?q = "partial.reference_eval (lt_semi s)"
  let ?S = "insert w ((\<lambda>v. lt_semi s (?q v)) ` set vs)"
  have finiteS: "finite ?S" by simp
  have nonemptyS: "?S \<noteq> {}" by simp
  have finiteC: "finite ?C" by (rule finite_semi_scan_candidates)
  have parent_candidate: "parent w \<in> ?C"
    using parent_less[OF positive bound] parent_edge[OF positive bound] bound
    by (auto simp: semi_scan_candidates_def)
  have nonemptyC: "?C \<noteq> {}" using parent_candidate by blast
  have semi_less: "semidominator E n w < w" by (rule semidominator_less[OF positive bound])
  have query_member: "?q v \<in> set (partial.eval_path v)" for v
    using partial.reference_eval_spec[of "lt_semi s" v] by blast
  have query_min: "lt_semi s (?q v) \<le> lt_semi s u"
    if "u \<in> set (partial.eval_path v)" for u v
    using partial.reference_eval_spec[of "lt_semi s" v] that by blast
  have domain: "set (partial.eval_path v) =
    (if v \<le> w then {v} else {u. w < u \<and> (u,v) \<in> ?T\<^sup>*})" if "v < n" for v
    by (rule processed_parent_eval_ancestors[OF parent_less that])
  have query_bound: "?q v < n" if vb: "v < n" for v
  proof -
    have self: "v \<in> set (partial.forest_path v)"
      using hd_in_set[OF partial.forest_path_nonempty, of v] by simp
    have "?q v \<in> set (partial.forest_path v)"
      using query_member[of v] self
      by (auto simp: partial.eval_path_def split: if_splits dest: in_set_butlastD)
    then have "?q v \<le> v" by (rule partial.forest_path_bound)
    with vb show ?thesis by arith
  qed
  have low_query: "lt_semi s (?q v) = v" if vb: "v < n" and low: "v \<le> w" for v
  proof -
    have "?q v = v" using query_member[of v] domain[OF vb] low by simp
    with keys[OF vb] low show ?thesis by simp
  qed
  have query_lower: "semidominator E n w \<le> lt_semi s (?q v)" if mem: "v \<in> set vs" for v
  proof -
    have vb: "v < n" and edge: "(v,w) \<in> E" using mem predecessors by auto
    show ?thesis
    proof (cases "v \<le> w")
      case True
      show ?thesis
      proof (cases "v = w")
        case True
        then show ?thesis using low_query[OF vb \<open>v \<le> w\<close>] semi_less by simp
      next
        case False
        have "v \<in> ?C" using vb edge \<open>v \<le> w\<close> False
          by (auto simp: semi_scan_candidates_def)
        then have "Min ?C \<le> v" by (rule Min_le[OF finiteC])
        then show ?thesis using recurrence low_query[OF vb \<open>v \<le> w\<close>] by simp
      qed
    next
      case False
      have qw: "w < ?q v" and tree: "(?q v,v) \<in> ?T\<^sup>*"
        using query_member[of v] domain[OF vb] False by auto
      have candidate: "semidominator E n (?q v) \<in> ?C"
        using qw query_bound[OF vb] vb edge tree by (auto simp: semi_scan_candidates_def)
      have "Min ?C \<le> semidominator E n (?q v)" by (rule Min_le[OF finiteC candidate])
      then show ?thesis using keys[OF query_bound[OF vb]] qw recurrence by simp
    qed
  qed
  have lower: "semidominator E n w \<le> Min ?S"
  proof (rule Min.boundedI[OF finiteS nonemptyS])
    fix x assume "x \<in> ?S"
    then show "semidominator E n w \<le> x" using query_lower semi_less by auto
  qed
  have close: "Min ?S \<le> x" if member: "x \<in> ?C" for x
  proof -
    from member consider (low) "x < n" "x < w" "(x,w) \<in> E"
      | (high) u v where "x = semidominator E n u" "w < u" "u < n" "v < n"
          "(v,w) \<in> E" "(u,v) \<in> ?T\<^sup>*"
      by (auto simp: semi_scan_candidates_def)
    then show ?thesis
    proof cases
      case low
      have preds: "x \<in> set vs" using low predecessors by auto
      have value_x: "lt_semi s (?q x) = x"
        by (rule low_query[OF low(1)]) (use low(2) in simp)
      have "x \<in> ?S" using preds value_x by force
      then show ?thesis by (rule Min_le[OF finiteS])
    next
      case (high u v)
      have tree_member: "u \<in> set (full.forest_path v)"
        using high(6) by (simp only: full.forest_path_ancestors)
      have uv: "u \<le> v" by (rule full.forest_path_bound[OF tree_member])
      have vw: "w < v" using high(2) uv by arith
      have member: "u \<in> set (partial.eval_path v)"
        using domain[OF high(4)] high(2,6) vw by simp
      have minimum: "lt_semi s (?q v) \<le> x"
        using query_min[OF member] keys[OF high(3)] high(1,2) by simp
      have preds: "v \<in> set vs" using high(4,5) predecessors by auto
      have "lt_semi s (?q v) \<in> ?S" using preds by force
      then have "Min ?S \<le> lt_semi s (?q v)" by (rule Min_le[OF finiteS])
      then show ?thesis using minimum by (rule order_trans)
    qed
  qed
  have upper: "Min ?S \<le> semidominator E n w"
    using close[OF Min_in[OF finiteC nonemptyC]] recurrence by simp
  have minimum: "Min ?S = semidominator E n w" by (rule antisym[OF upper lower])
  have root: "?P w = None" by (simp add: processed_parent_def)
  have bounds: "v \<le> n" if "v \<in> set vs" for v using predecessors that by auto
  have initial: "lt_semi s w = w" using keys[OF bound] by simp
  have fold_min: "foldl min (lt_semi s w) (map (\<lambda>v. lt_semi s (?q v)) vs) = Min ?S"
    using Min.set_eq_fold[of w "map (\<lambda>v. lt_semi s (?q v)) vs"] initial
    by (simp add: foldl_conv_fold min.commute)
  show ?thesis
    using partial.scan_predecessors_key[OF inv root bounds] fold_min minimum by simp
qed

lemma reverse_steps_semidominators:
  assumes predecessors: "\<And>w. w < n \<Longrightarrow> set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
    and recurrence: "\<And>w. 0 < w \<Longrightarrow> w < n \<Longrightarrow>
      semidominator E n w = Min (semi_scan_candidates E
        {(p,x). processed_parent parent [1..<n] x = Some p} n w)"
    and lower: "0 < lo" and bound: "u < n"
  shows "lt_semi (foldl (lt_reverse_step n preds parent) lt_initial (rev [lo..<n])) u =
    (if lo \<le> u then semidominator E n u else u)"
  using lower bound
proof (induction lo arbitrary: u rule: measure_induct_rule[where f="\<lambda>lo. n - lo"])
  case (less lo)
  show ?case
  proof (cases "lo < n")
    case False
    have "\<not> lo \<le> u" using False less.prems(2) by arith
    then show ?thesis using False by (simp add: lt_initial_def)
  next
    case True
    let ?ws = "rev [Suc lo..<n]"
    let ?s = "foldl (lt_reverse_step n preds parent) lt_initial ?ws"
    let ?P = "processed_parent parent [Suc lo..<n]"
    have progress: "n - Suc lo < n - lo" using True by arith
    have keys: "lt_semi ?s v = (if lo < v then semidominator E n v else v)" if "v < n" for v
      using less.IH[of "Suc lo" v] progress that by simp
    have dec: "parent v < v" if "v \<in> set ?ws" for v using parent_less that by auto
    have same: "processed_parent parent ?ws = ?P"
      by (simp add: processed_parent_def fun_eq_iff)
    have inv: "ranked_forest.lt_segments ?P ?s"
      using reverse_steps_preserve_segments[where ws="?ws" and par=parent and fuel=n and preds=preds,
        OF distinct_rev[THEN iffD2, OF distinct_upt] dec] by (simp only: same)
    interpret partial: ranked_forest ?P
      by (rule processed_parent_ranked) (use parent_less in auto)
    have root: "?P lo = None" by (simp add: processed_parent_def)
    have bounds: "v \<le> n" if "v \<in> set (preds lo)" for v
      using predecessors[OF True] that by auto
    have scan: "lt_semi (foldl (scan_predecessor n lo) ?s (preds lo)) lo = semidominator E n lo"
      by (rule scan_predecessors_semidominator[OF less.prems(1) True
            predecessors[OF True] inv keys recurrence[OF less.prems(1) True]])
    have scan_map: "lt_semi (foldl (scan_predecessor n lo) ?s (preds lo)) =
      (lt_semi ?s)(lo := semidominator E n lo)"
    proof -
      note equation = partial.scan_predecessors_key[OF inv root bounds]
      have "foldl min (lt_semi ?s lo)
          (map (\<lambda>v. lt_semi ?s (partial.reference_eval (lt_semi ?s) v)) (preds lo)) =
          semidominator E n lo" using equation scan by simp
      with equation show ?thesis by simp
    qed
    have order: "rev [lo..<n] = ?ws @ [lo]" using upt_conv_Cons[OF True] by simp
    have step: "foldl (lt_reverse_step n preds parent) lt_initial (rev [lo..<n]) =
      lt_reverse_step n preds parent ?s lo" by (simp only: order foldl_append foldl_Cons foldl_Nil)
    show ?thesis using scan_map keys[OF less.prems(2)]
      by (simp add: step lt_reverse_step_semi; auto)
  qed
qed

theorem lt_numbered_semidominators:
  assumes predecessors: "\<And>w. w < n \<Longrightarrow> set (preds w) = {v. v < n \<and> (v,w) \<in> E}"
    and recurrence: "\<And>w. 0 < w \<Longrightarrow> w < n \<Longrightarrow>
      semidominator E n w = Min (semi_scan_candidates E
        {(p,x). processed_parent parent [1..<n] x = Some p} n w)"
    and positive: "0 < w" and bound: "w < n"
  shows "lt_semi (lt_numbered n preds parent) w = semidominator E n w"
  using reverse_steps_semidominators[where preds=preds and lo=1 and u=w, OF predecessors recurrence] positive bound
  by (simp add: lt_numbered_def)

end

context preorder_DFS
begin

text \<open>The recurrence premise of the executable theorem is discharged here
  by the existing AFP DFS run. @{text LT_DFS_Refinement} supplies the concrete run,
  parent relation and time order; @{text LT_Correctness} assembles the actual result.\<close>

theorem lt_semidominators_for_DFS:
  assumes run: "inres it_dfs dfs_state" and complete: "\<not> is_break param dfs_state"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow>
      (x < y \<longleftrightarrow> the (discovered dfs_state x) < the (discovered dfs_state y))"
    and domain: "reachable = {..<n}" and nonempty: "0 < n"
    and parent_less: "\<And>v. 0 < v \<Longrightarrow> v < n \<Longrightarrow> par v < v"
    and parent_edge: "\<And>v. 0 < v \<Longrightarrow> v < n \<Longrightarrow> (par v,v) \<in> E"
    and tree: "tree_edges dfs_state = {(p,x). processed_parent par [1..<n] x = Some p}"
    and predecessors: "\<And>v. v < n \<Longrightarrow> set (preds v) = {u. u < n \<and> (u,v) \<in> E}"
    and positive: "0 < w" and bound: "w < n"
  shows "lt_semi (lt_numbered n preds par) w = semidominator E n w"
proof -
  interpret numbered: numbered_parent_graph n E par
    by unfold_locales (use nonempty parent_less parent_edge in auto)
  have recurrence: "semidominator E n v =
      Min (semi_scan_candidates E
        {(p,x). processed_parent par [1..<n] x = Some p} n v)"
    if pos: "0 < v" and vb: "v < n" for v
  proof -
    have "semidominator E n v =
        Min (semi_scan_candidates E (tree_edges dfs_state) n v)"
      by (rule semidominator_recurrence[OF run complete order domain
            numbered.nonroot_candidates_nonempty pos vb numbered.semidominator_less[OF pos vb]])
    then show ?thesis by (simp only: tree)
  qed
  show ?thesis
    by (rule numbered.lt_numbered_semidominators[OF predecessors recurrence positive bound])
qed

end

end
