theory LT_DFS_Semidominator
  imports LT_Semidominator "DFS_Framework.DFS_Invars_Basic"
begin

section \<open>Semidominator ancestry from the AFP white-path theorem\<close>

text \<open>The existing DFS framework supplies the white-path theorem. The
  order premise below relates vertex numbers to discovery times; it does not
  equate them, since the framework clock also counts finish events. The
  concrete traversal supplies a final framework-state witness in
  @{text LT_DFS_Refinement}; @{text LT_Correctness} uses it to discharge these premises.\<close>

locale preorder_DFS = DFS G param
  for G :: "(nat, 'more) graph_rec_scheme"
    and param :: "(nat, 'es) parameterization"
begin

lemma semi_path_white:
  assumes order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow> x < y \<Longrightarrow>
      the (discovered s x) < the (discovered s y)"
    and u: "u \<in> reachable" and v: "v \<in> reachable"
    and semi: "semi_path E u v" and less: "u < v"
  shows "white_path s u v"
proof -
  from semi obtain xs where path: "path E u (u # xs) v"
    and high: "\<forall>x \<in> set xs. v < x"
    by (auto simp: semi_path_def)
  have nodes: "set xs \<subseteq> reachable"
  proof
    fix x assume "x \<in> set xs"
    with path_nodes_reachable[OF path] have "(u,x) \<in> E\<^sup>*" by auto
    with u show "x \<in> reachable" by (rule rtrancl_image_advance_rtrancl)
  qed
  have times: "\<forall>x \<in> set xs. the (discovered s u) < the (discovered s x)"
    using nodes high less by (blast intro: order[OF u] less_trans)
  show ?thesis unfolding white_path_def
    using path times order[OF u v less]
    by (intro impI exI[of _ "u # xs"]) simp
qed

lemma semi_path_ancestor:
  assumes run: "inres it_dfs s" and complete: "\<not> is_break param s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow> x < y \<Longrightarrow>
      the (discovered s x) < the (discovered s y)"
    and u: "u \<in> reachable" and v: "v \<in> reachable"
    and semi: "semi_path E u v" and less: "u < v"
  shows "(u,v) \<in> (tree_edges s)\<^sup>*"
proof -
  have white: "white_path s u v" by (rule semi_path_white[OF order u v semi less])
  have "white_path s u v \<longleftrightarrow> (u,v) \<in> (tree_edges s)\<^sup>*"
    using inres_SPEC[OF run white_path] u v complete by blast
  with white show ?thesis by blast
qed

lemma path_least_ancestor:
  assumes run: "inres it_dfs s" and complete: "\<not> is_break param s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow> x < y \<Longrightarrow>
      the (discovered s x) < the (discovered s y)"
    and start: "a \<in> reachable" and path: "path E a p b"
  shows "\<exists>z \<in> insert b (set p). (\<forall>x \<in> insert b (set p). z \<le> x) \<and> (z,b) \<in> (tree_edges s)\<^sup>*"
proof -
  let ?P = "insert b (set p)"
  define z where "z = Min ?P"
  have member: "z \<in> ?P" unfolding z_def by (rule Min_in) auto
  have least: "\<And>x. x \<in> ?P \<Longrightarrow> z \<le> x" unfolding z_def by (rule Min_le) auto
  have nodes: "?P \<subseteq> reachable"
  proof
    fix x assume "x \<in> ?P"
    with path_nodes_reachable[OF path] have ax: "(a,x) \<in> E\<^sup>*" by auto
    show "x \<in> reachable" by (rule rtrancl_image_advance_rtrancl[OF start ax])
  qed
  have ancestor: "(z,b) \<in> (tree_edges s)\<^sup>*"
  proof (cases "z = b")
    case True then show ?thesis by simp
  next
    case False
    then have "z \<in> set p" using member by simp
    from split_list_last[OF this] obtain ps qs where
      split: "p = ps @ z # qs" and fresh: "z \<notin> set qs" by blast
    have suffix: "path E z (z # qs) b"
      using path_split_at(2)[of E a p b ps z "qs @ [b]"] path split
      by (simp add: butlast_append)
    have high: "z < x" if mem: "x \<in> set qs" for x
    proof -
      have "z \<le> x" using mem split by (intro least) auto
      moreover have "z \<noteq> x" using fresh mem by auto
      ultimately show ?thesis by simp
    qed
    have zreach: "z \<in> reachable" using member nodes by blast
    have breach: "b \<in> reachable" using nodes by blast
    have zb: "z < b" using least[of b] False by auto
    have times: "\<forall>x \<in> set qs. the (discovered s z) < the (discovered s x)"
    proof
      fix x assume mem: "x \<in> set qs"
      have xr: "x \<in> reachable" using nodes mem split by auto
      show "the (discovered s z) < the (discovered s x)"
        by (rule order[OF zreach xr high[OF mem]])
    qed
    have white: "white_path s z b"
      unfolding white_path_def
      using suffix order[OF zreach breach zb] times
      by (intro impI exI[of _ "z # qs"]) simp
    show ?thesis using inres_SPEC[OF run white_path] complete zreach breach white by blast
  qed
  show ?thesis by (rule bexI[of _ z]) (use member least ancestor in auto)
qed

lemma first_ancestor_semi_path:
  assumes run: "inres it_dfs s" and complete: "\<not> is_break param s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow> x < y \<Longrightarrow>
      the (discovered s x) < the (discovered s y)"
    and start: "a \<in> reachable"
    and path: "path E a (a # xs) v"
  shows "\<exists>ps u qs. xs @ [v] = ps @ u # qs \<and>
    (u,v) \<in> (tree_edges s)\<^sup>* \<and> semi_path E a u"
proof -
  have exists: "\<exists>u \<in> set (xs @ [v]). (u,v) \<in> (tree_edges s)\<^sup>*" by auto
  from split_list_first_prop[OF exists] obtain ps u qs where
    split: "xs @ [v] = ps @ u # qs" and ancestor: "(u,v) \<in> (tree_edges s)\<^sup>*"
    and earlier: "\<forall>x \<in> set ps. (x,v) \<notin> (tree_edges s)\<^sup>*" by blast
  have prefix: "path E a (a # ps) u"
    using path_split_at(1)[of E a "a # xs" v "a # ps" u qs] path split by simp
  have nodes: "set (xs @ [v]) \<subseteq> reachable"
  proof
    fix x assume "x \<in> set (xs @ [v])"
    with path_nodes_reachable[OF path] have ax: "(a,x) \<in> E\<^sup>*" by auto
    show "x \<in> reachable" by (rule rtrancl_image_advance_rtrancl[OF start ax])
  qed
  have high: "\<forall>x \<in> set ps. u < x"
  proof (intro ballI, rule ccontr)
    fix x assume mem: "x \<in> set ps" and not_less: "\<not> u < x"
    have ne: "x \<noteq> u" using earlier mem ancestor by blast
    have xu: "x < u" using not_less ne by simp
    obtain ls rs where ps: "ps = ls @ x # rs" using split_list[OF mem] by blast
    have suffix: "path E x (x # rs) u"
      using path_split_at(2)[of E a "a # ps" u "a # ls" x "rs @ [u]"] prefix ps
      by (simp add: butlast_append)
    have xreach: "x \<in> reachable" using mem nodes split by auto
    from path_least_ancestor[OF run complete order xreach suffix]
    obtain z where z: "z \<in> insert u (set (x # rs))"
      and least: "\<forall>y \<in> insert u (set (x # rs)). z \<le> y"
      and zu: "(z,u) \<in> (tree_edges s)\<^sup>*" by blast
    have zx: "z \<le> x" using least by simp
    have "z \<noteq> u" using zx xu by auto
    then have zmem: "z \<in> set ps" using z ps by auto
    have "(z,v) \<in> (tree_edges s)\<^sup>*" by (rule rtrancl_trans[OF zu ancestor])
    with earlier zmem show False by blast
  qed
  have semi: "semi_path E a u"
    unfolding semi_path_def using prefix high by (intro exI[of _ ps]) simp
  show ?thesis using split ancestor semi by blast
qed

lemma tree_path_high:
  assumes run: "inres it_dfs s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow>
      (x < y \<longleftrightarrow> the (discovered s x) < the (discovered s y))"
    and start: "u \<in> reachable" and tree: "(u,v) \<in> (tree_edges s)\<^sup>*"
    and less: "w < u"
  shows "\<exists>p. path E u p v \<and> (\<forall>x \<in> insert v (set p). w < x)"
proof -
  have inv: "DFS_invar G param s" using inres_SPEC[OF run it_dfs_correct] by blast
  interpret inv: DFS_invar G param s by fact
  from tree obtain xs where tree_path: "path (tree_edges s) u xs v"
    by (rule rtrancl_is_path)
  have path: "path E u xs v"
    by (rule path_mono[OF inv.tree_edges_ssE tree_path])
  have nodes: "insert v (set xs) \<subseteq> reachable"
  proof
    fix x assume "x \<in> insert v (set xs)"
    with path_nodes_reachable[OF path] have ux: "(u,x) \<in> E\<^sup>*" by auto
    show "x \<in> reachable" by (rule rtrancl_image_advance_rtrancl[OF start ux])
  qed
  have high: "\<forall>x \<in> insert v (set xs). w < x"
  proof
    fix x assume mem: "x \<in> insert v (set xs)"
    have reach: "x \<in> reachable" using nodes mem by blast
    have ux: "(u,x) \<in> (tree_edges s)\<^sup>*"
      using path_nodes_reachable[OF tree_path] mem by auto
    show "w < x"
    proof (cases "u = x")
      case True then show ?thesis using less by simp
    next
      case False
      have "(u,x) \<in> (tree_edges s)\<^sup>+" using ux False by (auto dest: rtranclD)
      then have "the (discovered s u) < the (discovered s x)" by (rule inv.tree_path_disc)
      then have "u < x" using order[OF start reach] by simp
      with less show ?thesis by (rule less_trans)
    qed
  qed
  with path show ?thesis by blast
qed

lemma tree_semidominator_candidate:
  assumes run: "inres it_dfs s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow>
      (x < y \<longleftrightarrow> the (discovered s x) < the (discovered s y))"
    and reachable_numbers: "reachable = {..<n}"
    and high: "w < u" and bound: "u < n"
    and nonempty: "semi_candidates E n u \<noteq> {}"
    and tree: "(u,v) \<in> (tree_edges s)\<^sup>*" and edge: "(v,w) \<in> E"
  shows "semidominator E n u \<in> semi_candidates E n w"
proof -
  have start: "u \<in> reachable" using reachable_numbers bound by simp
  from tree_path_high[OF run order start tree high] obtain p where
    path: "path E u p v" and high: "\<forall>x \<in> insert v (set p). w < x" by blast
  have semi: "semi_path E (semidominator E n u) w"
    by (rule semi_path_extend_high[OF semidominator_witness(2)[OF nonempty] path high edge])
  show ?thesis
    using semi semidominator_witness(1)[OF nonempty] by (simp add: semi_candidates_def)
qed

lemma semidominator_ancestor:
  assumes run: "inres it_dfs s" and complete: "\<not> is_break param s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow> x < y \<Longrightarrow>
      the (discovered s x) < the (discovered s y)"
    and reachable_numbers: "{..<n} \<subseteq> reachable" and bound: "v < n"
    and nonempty: "semi_candidates E n v \<noteq> {}"
    and less: "semidominator E n v < v"
  shows "(semidominator E n v, v) \<in> (tree_edges s)\<^sup>*"
proof -
  have u: "semidominator E n v \<in> reachable"
    using semidominator_witness(1)[OF nonempty] reachable_numbers by auto
  have v: "v \<in> reachable" using bound reachable_numbers by auto
  show ?thesis
    by (rule semi_path_ancestor[OF run complete order u v semidominator_witness(2)[OF nonempty] less])
qed

lemma semidominator_recurrence:
  assumes run: "inres it_dfs s" and complete: "\<not> is_break param s"
    and order: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow>
      (x < y \<longleftrightarrow> the (discovered s x) < the (discovered s y))"
    and reachable_numbers: "reachable = {..<n}"
    and nonempty: "\<And>u. 0 < u \<Longrightarrow> u < n \<Longrightarrow> semi_candidates E n u \<noteq> {}"
    and positive: "0 < w" and bound: "w < n"
    and less: "semidominator E n w < w"
  shows "semidominator E n w =
    Min (semi_scan_candidates E (tree_edges s) n w)"
proof -
  let ?a = "semidominator E n w"
  let ?S = "semi_scan_candidates E (tree_edges s) n w"
  have mono: "\<And>x y. x \<in> reachable \<Longrightarrow> y \<in> reachable \<Longrightarrow> x < y \<Longrightarrow>
      the (discovered s x) < the (discovered s y)" using order by blast
  have sound: "\<And>x. x \<in> ?S \<Longrightarrow> ?a \<le> x"
  proof -
    fix x assume "x \<in> ?S"
    then consider (low) "x < n" "x < w" "(x,w) \<in> E"
      | (high) u v where "x = semidominator E n u" "w < u" "u < n" "v < n"
          "(v,w) \<in> E" "(u,v) \<in> (tree_edges s)\<^sup>*"
      by (auto simp: semi_scan_candidates_def)
    then show "?a \<le> x"
    proof cases
      case low
      have semi: "semi_path E x w" by (rule edge_semi_path) (rule low(3))
      have "x \<in> semi_candidates E n w"
        using low(1) semi by (simp add: semi_candidates_def)
      then show ?thesis by (rule semidominator_minimal)
    next
      case (high u v)
      have pos: "0 < u" using high(2) by arith
      have "semidominator E n u \<in> semi_candidates E n w"
        by (rule tree_semidominator_candidate[OF run order reachable_numbers high(2,3)
              nonempty[OF pos high(3)] high(6,5)])
      then show ?thesis using high(1) semidominator_minimal by blast
    qed
  qed
  have candidates: "semi_candidates E n w \<noteq> {}" by (rule nonempty[OF positive bound])
  have ab: "?a < n" by (rule semidominator_witness(1)[OF candidates])
  have areach: "?a \<in> reachable" using ab reachable_numbers by simp
  from semidominator_witness(2)[OF candidates] obtain xs where
    witness: "path E ?a (?a # xs) w" and high: "\<forall>x \<in> set xs. w < x"
    by (auto simp: semi_path_def)
  have close: "\<exists>x \<in> ?S. x \<le> ?a"
  proof (cases "xs = []")
    case True
    have edge: "(?a,w) \<in> E" using witness True by (auto simp: path_cons_conv)
    have "?a \<in> ?S" using edge ab less by (auto simp: semi_scan_candidates_def)
    then show ?thesis by blast
  next
    case False
    obtain ys v where xs: "xs = ys @ [v]" using False by (cases xs rule: rev_cases) auto
    have rewritten: "path E ?a ((?a # ys) @ [v]) w"
      using witness by (simp add: xs)
    from rewritten[unfolded path_append_conv]
    have prefix: "path E ?a (?a # ys) v" and edge: "(v,w) \<in> E" by blast+
    from first_ancestor_semi_path[OF run complete mono areach prefix] obtain ps u qs where
      split: "ys @ [v] = ps @ u # qs" and tree: "(u,v) \<in> (tree_edges s)\<^sup>*"
      and semi: "semi_path E ?a u" by blast
    have umem: "u \<in> set xs" using xs split by auto
    have vmem: "v \<in> set xs" using xs by simp
    have wu: "w < u" using high umem by blast
    note path = witness
    have nodes: "set xs \<subseteq> reachable"
    proof
      fix x assume "x \<in> set xs"
      with path_nodes_reachable[OF path] have ax: "(?a,x) \<in> E\<^sup>*" by auto
      show "x \<in> reachable" by (rule rtrancl_image_advance_rtrancl[OF areach ax])
    qed
    have ub: "u < n" and vb: "v < n" using nodes umem vmem reachable_numbers by auto
    have member: "semidominator E n u \<in> ?S"
      using wu ub vb edge tree by (auto simp: semi_scan_candidates_def)
    have "?a \<in> semi_candidates E n u" using ab semi by (simp add: semi_candidates_def)
    then have "semidominator E n u \<le> ?a" by (rule semidominator_minimal)
    with member show ?thesis by blast
  qed
  have finite: "finite ?S" by (rule finite_semi_scan_candidates)
  have nonempty: "?S \<noteq> {}" using close by blast
  have lower: "?a \<le> Min ?S" by (rule sound[OF Min_in[OF finite nonempty]])
  from close obtain x where x: "x \<in> ?S" "x \<le> ?a" by blast
  have "Min ?S \<le> x" by (rule Min_le[OF finite x(1)])
  then have upper: "Min ?S \<le> ?a" using x(2) by (rule order_trans)
  show ?thesis by (rule antisym[OF lower upper])
qed


end

end
