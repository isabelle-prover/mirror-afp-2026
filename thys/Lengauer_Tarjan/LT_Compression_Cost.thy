theory LT_Compression_Cost
  imports LT_Query_Cost "CAVA_Automata.Digraph" "HOL-Library.Log_Nat"
begin

section \<open>The cost of path compression\<close>

subsection \<open>Paths including their end point\<close>

text \<open>The analysis of path compression argues about the vertex lists of
  compressed paths, including their last vertex. Such a list is a relation
  path of the CAVA automata library \<^cite>\<open>"CAVA_Automata-AFP"\<close> with
  its end point appended.\<close>

definition gpath :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> bool" where
  "gpath E u p v \<longleftrightarrow> (\<exists>xs. p = xs @ [v] \<and> Digraph_Basic.path {(x,y). E x y} u xs v)"

lemma gpath_single: "gpath E v [v] v"
  unfolding gpath_def by (intro exI[of _ "[]"]) (simp add: path0)

lemma gpath_prepend:
  assumes "E u v" "gpath E v p w"
  shows "gpath E u (u # p) w"
proof -
  from assms(2) obtain xs where p: "p = xs @ [w]"
    and path: "Digraph_Basic.path {(x,y). E x y} v xs w" by (auto simp: gpath_def)
  have "Digraph_Basic.path {(x,y). E x y} u (u # xs) w"
    by (rule path_prepend[OF _ path]) (simp add: assms(1))
  then show ?thesis unfolding gpath_def using p by (intro exI[of _ "u # xs"]) simp
qed

lemmas gpath_intros = gpath_single gpath_prepend

lemma gpath_induct [consumes 1, case_names single prepend]:
  assumes "gpath E u p v"
      and single: "\<And>v. P v [v] v"
      and prepend: "\<And>u v p w. E u v \<Longrightarrow> gpath E v p w \<Longrightarrow> P v p w \<Longrightarrow> P u (u # p) w"
  shows "P u p v"
proof -
  from assms(1) obtain xs where p: "p = xs @ [v]"
    and path: "Digraph_Basic.path {(x,y). E x y} u xs v" by (auto simp: gpath_def)
  have "P u (xs @ [v]) v"
    using path
  proof (induction rule: Digraph_Basic.path.induct)
    case (path0 v)
    show ?case using single[of v] by simp
  next
    case (path_prepend u v xs w)
    have edge: "E u v" using path_prepend.hyps(1) by simp
    have tail: "gpath E v (xs @ [w]) w"
      unfolding gpath_def using path_prepend.hyps(2) by blast
    from prepend[OF edge tail path_prepend.IH] show ?case by simp
  qed
  with p show ?thesis by simp
qed

lemma gpath_nonempty: "gpath E u p v \<Longrightarrow> p \<noteq> []"
  by (induction rule: gpath_induct) auto

lemma gpath_endpoints:
  "gpath E u p v \<Longrightarrow> hd p = u \<and> last p = v \<and> u \<in> set p \<and> v \<in> set p"
  by (induction rule: gpath_induct) auto

lemma gpath_split_at:
  assumes path: "gpath E a (p @ u # q) v"
  shows "gpath E a (p @ [u]) u" "gpath E u (u # q) v"
proof -
  have result: "gpath E a (p @ [u]) u \<and> gpath E u (u # q) v"
  proof (cases "q = []")
    case True
    have "u = v" using gpath_endpoints[OF path] True by simp
    with path True show ?thesis by (auto intro: gpath_single)
  next
    case False
    have last: "last q = v" using gpath_endpoints[OF path] False by simp
    have q: "q = butlast q @ [v]" using append_butlast_last_id[OF False] last by simp
    have rewritten: "gpath E a ((p @ u # butlast q) @ [v]) v"
      using path by (subst (asm) q) (simp only: append_assoc append_Cons)
    have full: "Digraph_Basic.path {(x,y). E x y} a (p @ u # butlast q) v"
      using rewritten by (auto simp: gpath_def)
    then obtain x where prefix: "Digraph_Basic.path {(x,y). E x y} a p x"
      and suffix: "Digraph_Basic.path {(x,y). E x y} x (u # butlast q) v"
      by (auto simp: path_conc_conv)
    have x: "x = u" using suffix by (auto simp: path_cons_conv)
    have pre: "gpath E a (p @ [u]) u"
      unfolding gpath_def using prefix x by blast
    have suf: "gpath E u (u # q) v"
      apply (subst q)
      unfolding gpath_def
      using suffix x by (intro exI[of _ "u # butlast q"]) simp
    show ?thesis using pre suf by blast
  qed
  then show "gpath E a (p @ [u]) u" "gpath E u (u # q) v" by auto
qed

lemma gpath_split:
  assumes "gpath E u p v" "x \<in> set p"
  shows "\<exists>a b. gpath E u a x \<and> gpath E x b v \<and> set a \<subseteq> set p \<and> set b \<subseteq> set p"
  using assms
proof (induction rule: gpath_induct)
  case (single v)
  then show ?case
    by (intro exI[of _ "[v]"] exI[of _ "[v]"]) (auto intro: gpath_single)
next
  case (prepend u v p w)
  show ?case
  proof (cases "x = u")
    case True
    with prepend show ?thesis
      by (intro exI[of _ "[u]"] exI[of _ "u # p"]) (auto intro: gpath_intros)
  next
    case False
    with prepend obtain a b where
      "gpath E v a x" "gpath E x b w" "set a \<subseteq> set p" "set b \<subseteq> set p"
      by auto
    with prepend.hyps(1) show ?thesis
      by (intro exI[of _ "u # a"] exI[of _ b]) (auto intro: gpath_prepend)
  qed
qed

lemma gpath_map_on:
  assumes path: "gpath E u p v"
    and edges: "\<And>x y. x \<in> set p \<Longrightarrow> E x y \<Longrightarrow> F (f x) (f y)"
  shows "gpath F (f u) (map f p) (f v)"
proof -
  from path obtain xs where p: "p = xs @ [v]"
    and original: "Digraph_Basic.path {(x,y). E x y} u xs v" by (auto simp: gpath_def)
  have mapped: "Digraph_Basic.path
      (pairself f ` ({(x,y). E x y} \<inter> set xs \<times> insert v (set (tl xs))))
      (f u) (map f xs) (f v)"
    by (rule path_mapI[OF path_restrict[OF original]])
  have subset: "pairself f ` ({(x,y). E x y} \<inter> set xs \<times> insert v (set (tl xs)))
      \<subseteq> {(x,y). F x y}"
    using edges p by auto
  have "Digraph_Basic.path {(x,y). F x y} (f u) (map f xs) (f v)"
    by (rule path_mono[OF subset mapped])
  then show ?thesis using p by (auto simp: gpath_def)
qed

subsection \<open>Compression paths and update work\<close>

text \<open>The path exposed by eval excludes the root of its tree. Its
  number of edges is the number of ancestor links that compression
  rewrites.\<close>

lemma lt_compress_work_eval_path:
  assumes dec: "decreasing_ancestors s" and bound: "v\<le>fuel"
  shows "lt_compress_work fuel v s =
    length (ranked_forest.eval_path (lt_ancestor s) v)-1"
  using bound
proof (induction fuel arbitrary: v)
  case 0
  have v: "v=0" using "0.prems" by simp
  have root: "lt_ancestor s v=None"
    using dec v by (cases "lt_ancestor s v") (auto simp: decreasing_ancestors_def)
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  show ?case by (simp add: f.eval_path_singleton[OF root])
next
  case (Suc fuel)
  interpret f: ranked_forest "lt_ancestor s"
    by unfold_locales (use dec in \<open>auto simp: decreasing_ancestors_def\<close>)
  show ?case
  proof (cases "lt_ancestor s v")
    case None
    then show ?thesis by (simp add: f.eval_path_singleton)
  next
    case (Some p)
    note vp=Some
    have pv: "p<v" by (rule f.parent_decreases[OF vp])
    have pb: "p\<le>fuel" using pv Suc.prems by arith
    show ?thesis
    proof (cases "lt_ancestor s p")
      case None
      have path: "f.eval_path v=[v]"
        by (simp add: f.eval_path_linked[OF vp] f.forest_path.simps None)
      show ?thesis by (simp add: vp None path)
    next
      case (Some a)
      have path: "f.eval_path v=v#f.eval_path p"
        by (simp only: f.eval_path_linked[OF vp]; simp add: f.eval_path_def Some)
      have positive: "0<length (f.eval_path p)" using f.eval_path_nonempty[of p] by simp
      show ?thesis using Suc.IH[OF pb] positive by (simp add: vp Some path)
    qed
  qed
qed

context ranked_forest
begin

lemma forest_path_gpath:
  "gpath (\<lambda>x y. parent x=Some y) v (forest_path v) (last (forest_path v))"
proof (induction v rule: less_induct)
  case (less v)
  show ?case
  proof (cases "parent v")
    case None
    then show ?thesis by (simp add: forest_path.simps gpath_single)
  next
    case (Some p)
    have pv: "p<v" by (rule parent_decreases[OF Some])
    have path: "forest_path v=v#forest_path p" using Some by (subst forest_path.simps) simp
    show ?thesis using gpath_prepend[OF Some less.IH[OF pv]] by (simp add: path)
  qed
qed

lemma gpath_forest_path:
  assumes "gpath (\<lambda>x y. parent x=Some y) a xs z"
  shows "forest_path a=butlast xs@forest_path z"
  using assms
proof (induction rule: gpath_induct)
  case (single v) then show ?case by simp
next
  case (prepend u v xs z)
  have step: "forest_path u=u#forest_path v"
    using prepend.hyps(1) by (subst forest_path.simps) simp
  show ?case using prepend.IH gpath_nonempty[OF prepend.hyps(2)]
    by (simp add: step)
qed

lemma gpath_forest_prefix:
  assumes path: "gpath (\<lambda>x y. parent x=Some y) a xs z"
  shows "prefix xs (forest_path a)"
proof -
  have root_tail: "forest_path z=z#tl (forest_path z)"
    using forest_path_head[of z] forest_path_nonempty[of z]
    by (cases "forest_path z") auto
  have xs: "butlast xs@[z]=xs"
    using append_butlast_last_id[OF gpath_nonempty[OF path]] gpath_endpoints[OF path]
    by simp
  have "forest_path a=butlast xs@forest_path z" by (rule gpath_forest_path[OF path])
  also have "...=butlast xs@(z#tl (forest_path z))" by (rule arg_cong[OF root_tail])
  also have "...=(butlast xs@[z])@tl (forest_path z)" by simp
  also have "...=xs@tl (forest_path z)" by (simp only: xs)
  finally have "forest_path a=xs@tl (forest_path z)" .
  then show ?thesis by (auto simp: prefix_def)
qed

lemma gpath_forest_bounds:
  assumes path: "gpath (\<lambda>x y. parent x=Some y) a xs z" and mem: "x\<in>set xs"
  shows "x\<le>a" "z\<le>x"
proof -
  have subset: "set xs\<subseteq>set (forest_path a)"
    using gpath_forest_prefix[OF path] by (auto simp: prefix_def)
  show "x\<le>a" by (rule forest_path_bound) (use subset mem in auto)
  from gpath_split[OF path mem] obtain pre suf where suffix:
      "gpath (\<lambda>x y. parent x=Some y) x suf z" by blast
  have "z\<in>set (forest_path x)"
    using gpath_forest_prefix[OF suffix] gpath_endpoints[OF suffix]
    by (auto simp: prefix_def)
  then show "z\<le>x" by (rule forest_path_bound)
qed

end

lemma lt_pc_gpath_restrict:
  assumes path: "gpath E a xs z" and nodes: "set xs\<subseteq>S"
  shows "gpath (\<lambda>x y. E x y \<and> x\<in>S \<and> y\<in>S) a xs z"
proof -
  from path obtain ys where xs: "xs=ys@[z]"
    and original: "Digraph_Basic.path {(x,y). E x y} a ys z"
    by (auto simp: gpath_def)
  have edges: "{(x,y). E x y}\<inter>set ys\<times>insert z (set (tl ys))\<subseteq>
      {(x,y). E x y \<and> x\<in>S \<and> y\<in>S}"
    using nodes xs by auto
  have restricted: "Digraph_Basic.path {(x,y). E x y \<and> x\<in>S \<and> y\<in>S} a ys z"
    by (rule path_mono[OF edges path_restrict[OF original]])
  show ?thesis unfolding gpath_def using xs restricted by blast
qed

lemma lt_pc_gpath_nonfinal:
  assumes path: "gpath E a xs z" and mem: "x\<in>set (butlast xs)"
  obtains y where "y\<in>set xs" "E x y"
proof -
  from path obtain ys where xs: "xs=ys@[z]"
    and original: "Digraph_Basic.path {(x,y). E x y} a ys z"
    by (auto simp: gpath_def)
  have edges: "set ys\<subseteq>fst`({(x,y). E x y}\<inter>set ys\<times>insert z (set (tl ys)))"
    by (rule path_nodes_edges[OF path_restrict[OF original]])
  have xys: "x\<in>set ys" using xs mem by simp
  have "x\<in>fst`({(x,y). E x y}\<inter>set ys\<times>insert z (set (tl ys)))"
    by (rule subsetD[OF edges xys])
  then obtain y where target: "y\<in>insert z (set (tl ys))" and edge: "E x y" by force
  have "y\<in>set xs" using target xs set_tl[of ys] by auto
  then show thesis by (rule that[OF _ edge])
qed

section \<open>Root cuts for the dissection analysis\<close>

text \<open>The analysis follows the top-down dissection method of Seidel
  and Sharir \<^cite>\<open>"SeidelSharir2003"\<close>. A projected path ending at a root
  must still clear its preceding parent links. Such root cuts have zero
  traversal cost, but cannot be discarded from a projected sequence.\<close>

definition lt_pc_restrict :: "nat set \<Rightarrow> (nat\<Rightarrow>nat option) \<Rightarrow> nat\<Rightarrow>nat option" where
  "lt_pc_restrict S p x=(if x\<in>S then
    (case p x of None\<Rightarrow>None | Some y\<Rightarrow>if y\<in>S then Some y else None)
    else None)"

definition lt_pc_step :: "(nat\<Rightarrow>nat option)\<Rightarrow>nat list\<Rightarrow>nat\<Rightarrow>nat option" where
  "lt_pc_step p xs=(if xs=[] then p else
    (\<lambda>x. if x\<in>set xs then p (last xs) else p x))"

definition lt_pc_cost where
  "lt_pc_cost p xs=(if xs=[] \<or> p (last xs)=None then 0 else length xs-1)"

definition lt_pc_weight where
  "lt_pc_weight p xs=(if xs=[] \<or> p (last xs)=None then 0 else 1::nat)"

definition lt_pc_path where
  "lt_pc_path p xs\<longleftrightarrow>xs=[] \<or> gpath (\<lambda>x y. p x=Some y) (hd xs) xs (last xs)"

definition lt_pc_closed where
  "lt_pc_closed X p\<longleftrightarrow>(\<forall>x\<in>X. \<forall>y. p x=Some y\<longrightarrow>y\<in>X)"

fun lt_pc_sequence where
  "lt_pc_sequence X p []=True"
| "lt_pc_sequence X p (xs#xss)=(set xs\<subseteq>X \<and> lt_pc_path p xs \<and>
    lt_pc_sequence X (lt_pc_step p xs) xss)"

fun lt_pc_total_cost where
  "lt_pc_total_cost p []=0"
| "lt_pc_total_cost p (xs#xss)=lt_pc_cost p xs+
    lt_pc_total_cost (lt_pc_step p xs) xss"

fun lt_pc_total_weight where
  "lt_pc_total_weight p []=0"
| "lt_pc_total_weight p (xs#xss)=lt_pc_weight p xs+
    lt_pc_total_weight (lt_pc_step p xs) xss"

definition lt_pc_internal where
  "lt_pc_internal B p={x\<in>B. \<exists>y\<in>B. p x=Some y}"

lemma lt_pc_step_empty [simp]: "lt_pc_step p []=p"
  by (simp add: lt_pc_step_def)

lemma lt_pc_step_single [simp]: "lt_pc_step p [v]=p"
  by (auto simp: lt_pc_step_def fun_eq_iff)

lemma lt_pc_restrict_decreases:
  assumes "ranked_forest p"
  shows "ranked_forest (lt_pc_restrict S p)"
  by unfold_locales
    (use ranked_forest.parent_decreases[OF assms] in
      \<open>auto simp: lt_pc_restrict_def split: option.splits if_splits\<close>)

lemma lt_pc_restrict_closed:
  "lt_pc_closed S (lt_pc_restrict S p)"
  by (auto simp: lt_pc_closed_def lt_pc_restrict_def split: option.splits if_splits)

lemma lt_pc_total_weight_length:
  "lt_pc_total_weight p xss\<le>length xss"
  proof (induction xss arbitrary: p)
  case Nil then show ?case by simp
next
  case (Cons xs xss)
  have tail: "lt_pc_total_weight (lt_pc_step p xs) xss\<le>length xss" by (rule Cons.IH)
  show ?case using tail by (auto simp: lt_pc_weight_def; arith)
qed

lemma lt_pc_restrict_edge:
  "lt_pc_restrict S p x=Some y \<longleftrightarrow> p x=Some y \<and> x\<in>S \<and> y\<in>S"
  by (auto simp: lt_pc_restrict_def split: option.splits if_splits)

lemma lt_pc_path_restrict:
  assumes path: "lt_pc_path p xs" and nodes: "set xs\<subseteq>S"
  shows "lt_pc_path (lt_pc_restrict S p) xs"
proof (cases "xs=[]")
  case True then show ?thesis by (simp add: lt_pc_path_def)
next
  case False
  have original: "gpath (\<lambda>x y. p x=Some y) (hd xs) xs (last xs)"
    using path False by (simp add: lt_pc_path_def)
  have restricted: "gpath (\<lambda>x y. p x=Some y \<and> x\<in>S \<and> y\<in>S) (hd xs) xs (last xs)"
    by (rule lt_pc_gpath_restrict[OF original nodes])
  show ?thesis using restricted by (simp add: lt_pc_path_def lt_pc_restrict_edge)
qed

lemma lt_pc_step_closed:
  assumes closed: "lt_pc_closed X p" and nodes: "set xs\<subseteq>X"
  shows "lt_pc_closed X (lt_pc_step p xs)"
  using closed nodes last_in_set[of xs]
  by (auto simp: lt_pc_closed_def lt_pc_step_def split: if_splits)

lemma lt_pc_step_decreases:
  assumes forest: "ranked_forest p" and path: "lt_pc_path p xs"
  shows "ranked_forest (lt_pc_step p xs)"
proof -
  interpret f: ranked_forest p by (rule forest)
  show ?thesis
  proof (unfold_locales)
    fix v a assume edge: "lt_pc_step p xs v=Some a"
    show "a<v"
    proof (cases "xs\<noteq>[] \<and> v\<in>set xs")
      case False
      have "p v=Some a" using edge False by (auto simp: lt_pc_step_def split: if_splits)
      then show ?thesis by (rule f.parent_decreases)
    next
      case True
      have original: "gpath (\<lambda>x y. p x=Some y) (hd xs) xs (last xs)"
        using path True by (simp add: lt_pc_path_def)
      have lower: "last xs\<le>v"
        by (rule f.gpath_forest_bounds(2)[OF original]) (use True in simp)
      have target: "p (last xs)=Some a" using edge True by (simp add: lt_pc_step_def)
      show ?thesis using f.parent_decreases[OF target] lower by arith
    qed
  qed
qed

lemma lt_pc_interval_closed:
  assumes forest: "ranked_forest p" and closed: "lt_pc_closed {l..<u} p"
  shows "lt_pc_closed {l..<min u b} p"
proof (unfold lt_pc_closed_def, intro ballI allI impI)
  fix x y assume x: "x\<in>{l..<min u b}" and edge: "p x=Some y"
  have xX: "x\<in>{l..<u}" using x by auto
  have "y\<in>{l..<u}" by (rule closed[unfolded lt_pc_closed_def, rule_format, OF xX edge])
  moreover have "y<x" by (rule ranked_forest.parent_decreases[OF forest edge])
  ultimately show "y\<in>{l..<min u b}" using x by auto
qed

lemma lt_pc_interval_paths:
  assumes forest: "ranked_forest p" and path: "lt_pc_path p xs"
    and nodes: "set xs\<subseteq>{l..<u}" and cut: "l\<le>b"
  defines "bs\<equiv>takeWhile (\<lambda>x. b\<le>x) xs"
    and "ts\<equiv>dropWhile (\<lambda>x. b\<le>x) xs"
  shows "xs=bs@ts"
    "set bs\<subseteq>{b..<u}" "set ts\<subseteq>{l..<min u b}"
    "lt_pc_path p bs" "lt_pc_path p ts"
    "bs=filter (\<lambda>x. x\<in>{b..<u}) xs"
    "ts=filter (\<lambda>x. x\<in>{l..<min u b}) xs"
    "bs\<noteq>[] \<Longrightarrow> ts\<noteq>[] \<Longrightarrow> p (last bs)=Some (hd ts)"
proof -
  interpret f: ranked_forest p by (rule forest)
  have split: "xs=bs@ts" by (simp add: bs_def ts_def)
  have sub_bs: "set bs\<subseteq>set xs" and sub_ts: "set ts\<subseteq>set xs"
    using split by auto
  have bottom: "set bs\<subseteq>{b..<u}"
  proof
    fix x assume mem: "x\<in>set bs"
    have "x\<in>set xs \<and> b\<le>x" using mem[unfolded bs_def] by (rule set_takeWhileD)
    then show "x\<in>{b..<u}" using nodes by auto
  qed
  have suffix: "lt_pc_path p ts"
  proof (cases "ts=[]")
    case True then show ?thesis by (simp add: lt_pc_path_def)
  next
    case False
    have nonempty: "xs\<noteq>[]" using split False by auto
    have original: "gpath (\<lambda>x y. p x=Some y) (hd xs) (bs@hd ts#tl ts) (last xs)"
      using path nonempty split False by (simp add: lt_pc_path_def)
    have suf: "gpath (\<lambda>x y. p x=Some y) (hd ts) (hd ts#tl ts) (last xs)"
      by (rule gpath_split_at(2)[OF original])
    have "last xs=last ts" using split False by simp
    then show ?thesis using suf False by (simp add: lt_pc_path_def)
  qed
  have top: "set ts\<subseteq>{l..<min u b}"
  proof (cases "ts=[]")
    case True then show ?thesis by simp
  next
    case False
    have head: "hd ts<b" using hd_dropWhile[of "\<lambda>x. b\<le>x" xs] False by (simp add: ts_def)
    have suf: "gpath (\<lambda>x y. p x=Some y) (hd ts) ts (last ts)"
      using suffix False by (simp add: lt_pc_path_def)
    show ?thesis
    proof
      fix x assume mem: "x\<in>set ts"
      have "x\<le>hd ts" by (rule f.gpath_forest_bounds(1)[OF suf mem])
      then show "x\<in>{l..<min u b}" using head nodes sub_ts mem by auto
    qed
  qed
  have prefix: "lt_pc_path p bs"
  proof (cases "bs=[]")
    case True then show ?thesis by (simp add: lt_pc_path_def)
  next
    case False
    have nonempty: "xs\<noteq>[]" using split False by auto
    have rebuilt: "butlast bs@last bs#ts=bs@ts"
    proof -
      have "butlast bs@last bs#ts=(butlast bs@[last bs])@ts" by simp
      also have "...=bs@ts" using False by simp
      finally show ?thesis .
    qed
    have original: "gpath (\<lambda>x y. p x=Some y) (hd xs)
        (butlast bs@last bs#ts) (last xs)"
      using path nonempty split False by (simp add: lt_pc_path_def rebuilt)
    have pre: "gpath (\<lambda>x y. p x=Some y) (hd xs) (butlast bs@[last bs]) (last bs)"
      by (rule gpath_split_at(1)[OF original])
    have "hd xs=hd bs" using split False by simp
    then show ?thesis using pre False by (simp add: lt_pc_path_def)
  qed
  show "xs=bs@ts" by (rule split)
  show "set bs\<subseteq>{b..<u}" by (rule bottom)
  show "set ts\<subseteq>{l..<min u b}" by (rule top)
  show "lt_pc_path p bs" "lt_pc_path p ts" by (rule prefix, rule suffix)
  have disjoint: "{b..<u}\<inter>{l..<min u b}={}" by auto
  have fbb: "filter (\<lambda>x. x\<in>{b..<u}) bs=bs" using bottom by (auto simp: filter_id_conv)
  have fbt: "filter (\<lambda>x. x\<in>{b..<u}) ts=[]"
    using top disjoint by (auto simp: filter_empty_conv)
  have ftb: "filter (\<lambda>x. x\<in>{l..<min u b}) bs=[]"
    using bottom disjoint by (auto simp: filter_empty_conv)
  have ftt: "filter (\<lambda>x. x\<in>{l..<min u b}) ts=ts" using top by (auto simp: filter_id_conv)
  show "bs=filter (\<lambda>x. x\<in>{b..<u}) xs"
    by (simp only: split filter_append fbb fbt append_Nil append_Nil2)
  show "ts=filter (\<lambda>x. x\<in>{l..<min u b}) xs"
    by (simp only: split filter_append ftb ftt append_Nil)
  show "p (last bs)=Some (hd ts)" if bn: "bs\<noteq>[]" and tn: "ts\<noteq>[]"
  proof -
    have nonempty: "xs\<noteq>[]" using split bn by auto
    have original: "gpath (\<lambda>x y. p x=Some y) (hd xs) (bs@hd ts#tl ts) (last xs)"
      using path nonempty split tn by (simp add: lt_pc_path_def)
    have pre: "gpath (\<lambda>x y. p x=Some y) (hd xs) (bs@[hd ts]) (hd ts)"
      by (rule gpath_split_at(1)[OF original])
    have raw: "Digraph_Basic.path {(x,y). p x=Some y} (hd xs) bs (hd ts)"
      using pre by (auto simp: gpath_def)
    have "Digraph_Basic.path {(x,y). p x=Some y} (hd xs) (butlast bs@[last bs]) (hd ts)"
      using raw bn by simp
    then show ?thesis by (simp add: path_append_conv)
  qed
qed

lemma lt_pc_internal_subset:
  "lt_pc_internal B p\<subseteq>B"
  by (auto simp: lt_pc_internal_def)

lemma lt_pc_internal_path:
  assumes path: "lt_pc_path p xs" and nodes: "set xs\<subseteq>B" and nonempty: "xs\<noteq>[]"
  shows "lt_pc_internal B p\<inter>set xs=
    (if \<exists>y\<in>B. p (last xs)=Some y then set xs else set (butlast xs))"
proof -
  have original: "gpath (\<lambda>x y. p x=Some y) (hd xs) xs (last xs)"
    using path nonempty by (simp add: lt_pc_path_def)
  have inside: "set (butlast xs)\<subseteq>lt_pc_internal B p"
  proof
    fix x assume mem: "x\<in>set (butlast xs)"
    obtain y where ym: "y\<in>set xs" and edge: "p x=Some y"
      by (rule lt_pc_gpath_nonfinal[OF original mem])
    show "x\<in>lt_pc_internal B p"
      using mem in_set_butlastD[OF mem] nodes ym edge by (auto simp: lt_pc_internal_def)
  qed
  have set_eq: "set (butlast xs@[last xs])=set xs"
    by (rule arg_cong[OF append_butlast_last_id[OF nonempty]])
  have decomp: "set xs=insert (last xs) (set (butlast xs))" using set_eq by auto
  have last: "last xs\<in>B" using last_in_set[OF nonempty] nodes by auto
  show ?thesis using inside decomp last
    by (auto simp: lt_pc_internal_def split: if_splits)
qed

lemma lt_pc_internal_step:
  assumes "xs\<noteq>[]"
  shows "lt_pc_internal B (lt_pc_step p xs)=
    (lt_pc_internal B p-set xs)\<union>
      (if \<exists>y\<in>B. p (last xs)=Some y then B\<inter>set xs else {})"
  using assms by (auto simp: lt_pc_internal_def lt_pc_step_def)

lemma lt_pc_path_distinct:
  assumes forest: "ranked_forest p" and path: "lt_pc_path p xs"
  shows "distinct xs"
proof (cases "xs=[]")
  case True then show ?thesis by simp
next
  case False
  interpret f: ranked_forest p by (rule forest)
  have original: "gpath (\<lambda>x y. p x=Some y) (hd xs) xs (last xs)"
    using path False by (simp add: lt_pc_path_def)
  show ?thesis using f.gpath_forest_prefix[OF original] f.forest_path_distinct[of "hd xs"]
    by (auto simp: prefix_def)
qed

lemma lt_pc_split_step:
  assumes split: "xs=bs@ts" and bottom: "set bs\<subseteq>B" and top: "set ts\<subseteq>T"
    and disjoint: "B\<inter>T={}"
    and closed: "lt_pc_closed T p"
    and boundary: "bs\<noteq>[] \<Longrightarrow> ts\<noteq>[] \<Longrightarrow> p (last bs)=Some (hd ts)"
  shows "lt_pc_restrict B (lt_pc_step p xs)=lt_pc_step (lt_pc_restrict B p) bs"
    "lt_pc_restrict T (lt_pc_step p xs)=lt_pc_step (lt_pc_restrict T p) ts"
    "lt_pc_weight (lt_pc_restrict B p) bs+lt_pc_weight (lt_pc_restrict T p) ts\<le>lt_pc_weight p xs"
proof -
  have b_last: "bs\<noteq>[] \<Longrightarrow> last bs\<in>B" using bottom last_in_set[of bs] by auto
  have t_last: "ts\<noteq>[] \<Longrightarrow> last ts\<in>T" using top last_in_set[of ts] by auto
  have t_head: "ts\<noteq>[] \<Longrightarrow> hd ts\<in>T" using top hd_in_set[of ts] by auto
  have b_root: "lt_pc_restrict B p (last bs)=None" if bn: "bs\<noteq>[]" and tn: "ts\<noteq>[]"
    using boundary[OF bn tn] t_head[OF tn] disjoint
    by (auto simp: lt_pc_restrict_def)
  have target: "y\<in>T" if tn: "ts\<noteq>[]" and edge: "p (last xs)=Some y" for y
  proof -
    have last: "last xs\<in>T" using split tn t_last[OF tn] by simp
    show ?thesis by (rule closed[unfolded lt_pc_closed_def, rule_format, OF last edge])
  qed
  show "lt_pc_restrict B (lt_pc_step p xs)=lt_pc_step (lt_pc_restrict B p) bs"
  proof (cases "ts=[]")
    case True
    show ?thesis using split bottom top disjoint True b_last
      by (cases "bs=[]") (auto simp: lt_pc_restrict_def lt_pc_step_def fun_eq_iff split: option.splits if_splits)
  next
    case False
    show ?thesis using split bottom top disjoint False b_root b_last target[OF False]
      by (cases "p (last xs)")
        (auto simp: lt_pc_restrict_def lt_pc_step_def fun_eq_iff split: option.splits if_splits)
  qed
  show "lt_pc_restrict T (lt_pc_step p xs)=lt_pc_step (lt_pc_restrict T p) ts"
    using split bottom top disjoint t_last
    by (cases "ts=[]")
      (auto simp: lt_pc_restrict_def lt_pc_step_def fun_eq_iff split: option.splits if_splits)
  show "lt_pc_weight (lt_pc_restrict B p) bs+lt_pc_weight (lt_pc_restrict T p) ts\<le>lt_pc_weight p xs"
  proof (cases "ts=[]")
    case True
    show ?thesis using split True b_last
      by (cases "bs=[]"; cases "p (last xs)") (auto simp: lt_pc_weight_def lt_pc_restrict_def)
  next
    case False
    have bottom_weight: "lt_pc_weight (lt_pc_restrict B p) bs=0"
      using b_root False by (cases "bs=[]") (auto simp: lt_pc_weight_def)
    have top_weight: "lt_pc_weight (lt_pc_restrict T p) ts=lt_pc_weight p xs"
      using split False t_last[OF False] target[OF False]
      by (cases "p (last xs)") (auto simp: lt_pc_weight_def lt_pc_restrict_def)
    show ?thesis by (simp add: bottom_weight top_weight)
  qed
qed

lemma lt_pc_split_potential:
  assumes finite: "finite B" and forest: "ranked_forest p"
    and split: "xs=bs@ts" and bottom: "set bs\<subseteq>B" and top: "set ts\<subseteq>T"
    and disjoint: "B\<inter>T={}" and closed: "lt_pc_closed T p"
    and path: "lt_pc_path p bs"
    and boundary: "bs\<noteq>[] \<Longrightarrow> ts\<noteq>[] \<Longrightarrow> p (last bs)=Some (hd ts)"
  shows "if \<exists>y\<in>B. p (last xs)=Some y then
      card (lt_pc_internal B (lt_pc_step p xs))=card (lt_pc_internal B p)
    else card (lt_pc_internal B (lt_pc_step p xs))+(length bs-1)=card (lt_pc_internal B p)"
proof (cases "xs=[]")
  case True then show ?thesis using split by simp
next
  case False
  have b_last: "bs\<noteq>[] \<Longrightarrow> last bs\<in>B" using bottom last_in_set[of bs] by auto
  have t_head: "ts\<noteq>[] \<Longrightarrow> hd ts\<in>T" using top hd_in_set[of ts] by auto
  have t_last: "ts\<noteq>[] \<Longrightarrow> last xs\<in>T" using split top last_in_set[of ts] by auto
  have target: "y\<in>T" if tn: "ts\<noteq>[]" and edge: "p (last xs)=Some y" for y
    by (rule closed[unfolded lt_pc_closed_def, rule_format, OF t_last[OF tn] edge])
  have no_top: "lt_pc_internal B p\<inter>set ts={}"
    using lt_pc_internal_subset[of B p] top disjoint by auto
  show ?thesis
  proof (cases "\<exists>y\<in>B. p (last xs)=Some y")
    case True
    then obtain y where yb: "y\<in>B" and edge: "p (last xs)=Some y" by blast
    have empty_top: "ts=[]" using target[OF _ edge] yb disjoint by blast
    have bn: "bs\<noteq>[]" using split False empty_top by simp
    have lookup: "\<exists>y\<in>B. p (last bs)=Some y" using True split empty_top by simp
    have whole: "lt_pc_internal B p\<inter>set xs=set xs"
      using lt_pc_internal_path[OF path bottom bn] split empty_top lookup by simp
    have inside: "set xs\<subseteq>B" using split bottom empty_top by simp
    have unchanged: "lt_pc_internal B (lt_pc_step p xs)=lt_pc_internal B p"
      using lt_pc_internal_step[OF False, where B=B and p=p] True whole inside by auto
    show ?thesis by (simp add: True unchanged)
  next
    case False
    note target_outside=False
    have slice: "lt_pc_internal B p\<inter>set bs=set (butlast bs)"
    proof (cases "bs=[]")
      case True then show ?thesis by simp
    next
      case False
      have no_target: "\<not>(\<exists>y\<in>B. p (last bs)=Some y)"
      proof (cases "ts=[]")
        case True then show ?thesis using target_outside split by simp
      next
        case False
        show ?thesis using boundary[OF \<open>bs\<noteq>[]\<close> False] t_head[OF False] disjoint by auto
      qed
      show ?thesis using lt_pc_internal_path[OF path bottom False] no_target by simp
    qed
    have intersection: "lt_pc_internal B p\<inter>set xs=set (butlast bs)"
      using split slice no_top by auto
    have changed: "lt_pc_internal B (lt_pc_step p xs)=lt_pc_internal B p-set (butlast bs)"
      using lt_pc_internal_step[OF \<open>xs\<noteq>[]\<close>, where B=B and p=p] target_outside intersection
      by auto
    have subset: "set (butlast bs)\<subseteq>lt_pc_internal B p" using intersection by auto
    have finite_internal: "finite (lt_pc_internal B p)"
      by (rule finite_subset[OF lt_pc_internal_subset finite])
    have cardinal: "card (set (butlast bs))=length bs-1"
      using lt_pc_path_distinct[OF forest path]
      by (simp add: distinct_card distinct_butlast)
    have card_le: "card (set (butlast bs))\<le>card (lt_pc_internal B p)"
      by (rule card_mono[OF finite_internal subset])
    have balance: "card (lt_pc_internal B (lt_pc_step p xs))+card (set (butlast bs))=
        card (lt_pc_internal B p)"
      using card_Diff_subset[OF finite_set subset] card_le changed by simp
    show ?thesis using balance cardinal target_outside by simp
  qed
qed

lemma lt_pc_split_cost:
  assumes finite: "finite B" and forest: "ranked_forest p"
    and split: "xs=bs@ts" and bottom: "set bs\<subseteq>B" and top: "set ts\<subseteq>T"
    and disjoint: "B\<inter>T={}" and closed: "lt_pc_closed T p"
    and path: "lt_pc_path p bs"
    and boundary: "bs\<noteq>[] \<Longrightarrow> ts\<noteq>[] \<Longrightarrow> p (last bs)=Some (hd ts)"
  shows "lt_pc_cost p xs+card (lt_pc_internal B (lt_pc_step p xs))\<le>
    lt_pc_cost (lt_pc_restrict B p) bs+lt_pc_cost (lt_pc_restrict T p) ts+
      card (lt_pc_internal B p)+lt_pc_weight (lt_pc_restrict T p) ts"
proof (cases "xs=[]")
  case True then show ?thesis using split by (simp add: lt_pc_cost_def lt_pc_weight_def)
next
  case False
  note nonempty=False
  note potential=lt_pc_split_potential[OF finite forest split bottom top disjoint closed path boundary]
  have b_last: "bs\<noteq>[] \<Longrightarrow> last bs\<in>B" using bottom last_in_set[of bs] by auto
  have t_last: "ts\<noteq>[] \<Longrightarrow> last ts\<in>T" using top last_in_set[of ts] by auto
  have t_head: "ts\<noteq>[] \<Longrightarrow> hd ts\<in>T" using top hd_in_set[of ts] by auto
  have target: "y\<in>T" if tn: "ts\<noteq>[]" and edge: "p (last xs)=Some y" for y
  proof -
    have last: "last xs\<in>T" using split tn t_last[OF tn] by simp
    show ?thesis by (rule closed[unfolded lt_pc_closed_def, rule_format, OF last edge])
  qed
  have b_root: "lt_pc_restrict B p (last bs)=None" if bn: "bs\<noteq>[]" and tn: "ts\<noteq>[]"
    using boundary[OF bn tn] t_head[OF tn] disjoint by (auto simp: lt_pc_restrict_def)
  show ?thesis
  proof (cases "\<exists>y\<in>B. p (last xs)=Some y")
    case True
    then obtain y where yb: "y\<in>B" and edge: "p (last xs)=Some y" by blast
    have empty_top: "ts=[]"
    proof (rule ccontr)
      assume "ts\<noteq>[]"
      from target[OF this edge] yb disjoint show False by auto
    qed
    have bn: "bs\<noteq>[]" using split nonempty empty_top by simp
    have b_target: "lt_pc_restrict B p (last bs)=Some y"
      using edge yb b_last[OF bn] split empty_top by (simp add: lt_pc_restrict_def)
    show ?thesis using potential True split empty_top bn b_target edge
      by (simp add: lt_pc_cost_def lt_pc_weight_def)
  next
    case False
    note outside=False
    have balance: "card (lt_pc_internal B (lt_pc_step p xs))+(length bs-1)=card (lt_pc_internal B p)"
      using potential outside by simp
    show ?thesis
    proof (cases "p (last xs)")
      case None
      have zero: "lt_pc_cost p xs=0" by (simp add: lt_pc_cost_def None)
      show ?thesis using balance by (simp only: zero add_0_left; arith)
    next
      case (Some y)
      show ?thesis
      proof (cases "ts=[]")
        case True
        have bn: "bs\<noteq>[]" using split nonempty True by simp
        have not_in: "y\<notin>B" using Some outside by auto
        have b_target: "lt_pc_restrict B p (last bs)=None"
          using Some not_in split True by (simp add: lt_pc_restrict_def)
        show ?thesis using balance Some split True bn b_target
          by (simp add: lt_pc_cost_def lt_pc_weight_def)
      next
        case False
        have yt: "y\<in>T" by (rule target[OF False Some])
        have t_target: "lt_pc_restrict T p (last ts)=Some y"
          using Some yt split False t_last[OF False] by (simp add: lt_pc_restrict_def)
        have bottom_cost: "lt_pc_cost (lt_pc_restrict B p) bs=0"
          using b_root[OF _ False] by (cases "bs=[]") (auto simp: lt_pc_cost_def)
        have top_cost: "lt_pc_cost (lt_pc_restrict T p) ts=length ts-1"
          by (simp add: lt_pc_cost_def False t_target)
        have top_weight: "lt_pc_weight (lt_pc_restrict T p) ts=1"
          by (simp add: lt_pc_weight_def False t_target)
        have source_cost: "lt_pc_cost p xs=length bs+length ts-1"
          using split nonempty Some by (simp add: lt_pc_cost_def)
        have positive: "0<length ts" using False by simp
        show ?thesis using balance positive
          by (simp only: bottom_cost top_cost top_weight source_cost add_0_left; arith)
      qed
    qed
  qed
qed

section \<open>Dissection of a finite compression sequence\<close>

lemma lt_pc_interval_sequence:
  assumes forest: "ranked_forest p" and closed: "lt_pc_closed {l..<u} p"
    and sequence: "lt_pc_sequence {l..<u} p xss" and cut: "l\<le>b"
  defines "B\<equiv>{b..<u}" and "T\<equiv>{l..<min u b}"
  shows "lt_pc_sequence B (lt_pc_restrict B p) (map (filter (\<lambda>x. x\<in>B)) xss) \<and>
    lt_pc_sequence T (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) xss) \<and>
    lt_pc_total_weight (lt_pc_restrict B p) (map (filter (\<lambda>x. x\<in>B)) xss)+
      lt_pc_total_weight (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) xss)\<le>
        lt_pc_total_weight p xss \<and>
    lt_pc_total_cost p xss+card (lt_pc_internal B (foldl lt_pc_step p xss))\<le>
      lt_pc_total_cost (lt_pc_restrict B p) (map (filter (\<lambda>x. x\<in>B)) xss)+
      lt_pc_total_cost (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) xss)+
        card (lt_pc_internal B p)+
      lt_pc_total_weight (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) xss)"
  using forest closed sequence
proof (induction xss arbitrary: p)
  case Nil then show ?case by simp
next
  case (Cons xs xss)
  let ?bs="takeWhile (\<lambda>x. b\<le>x) xs"
  let ?ts="dropWhile (\<lambda>x. b\<le>x) xs"
  let ?p1="lt_pc_step p xs"
  let ?cb="map (filter (\<lambda>x. x\<in>B)) xss"
  let ?ct="map (filter (\<lambda>x. x\<in>T)) xss"
  from Cons.prems(3) have nodes: "set xs\<subseteq>{l..<u}" and path: "lt_pc_path p xs"
    and tail: "lt_pc_sequence {l..<u} ?p1 xss" by auto
  have forest1: "ranked_forest ?p1" by (rule lt_pc_step_decreases[OF Cons.prems(1) path])
  have closed1: "lt_pc_closed {l..<u} ?p1"
    by (rule lt_pc_step_closed[OF Cons.prems(2) nodes])
  from Cons.IH[OF forest1 closed1 tail]
  have vb: "lt_pc_sequence B (lt_pc_restrict B ?p1) ?cb"
    and vt: "lt_pc_sequence T (lt_pc_restrict T ?p1) ?ct"
    and weight_tail: "lt_pc_total_weight (lt_pc_restrict B ?p1) ?cb+
      lt_pc_total_weight (lt_pc_restrict T ?p1) ?ct\<le>lt_pc_total_weight ?p1 xss"
    and cost_tail: "lt_pc_total_cost ?p1 xss+card (lt_pc_internal B (foldl lt_pc_step ?p1 xss))\<le>
      lt_pc_total_cost (lt_pc_restrict B ?p1) ?cb+lt_pc_total_cost (lt_pc_restrict T ?p1) ?ct+
        card (lt_pc_internal B ?p1)+lt_pc_total_weight (lt_pc_restrict T ?p1) ?ct" by blast+
  note paths=lt_pc_interval_paths[OF Cons.prems(1) path nodes cut]
  have split: "xs=?bs@?ts" by (rule paths(1))
  have bottom: "set ?bs\<subseteq>B" using paths(2) by (simp only: B_def)
  have top: "set ?ts\<subseteq>T" using paths(3) by (simp only: T_def)
  have pb: "lt_pc_path p ?bs" by (rule paths(4))
  have pt: "lt_pc_path p ?ts" by (rule paths(5))
  have fb: "?bs=filter (\<lambda>x. x\<in>B) xs" using paths(6) by (simp only: B_def)
  have ft: "?ts=filter (\<lambda>x. x\<in>T) xs" using paths(7) by (simp only: T_def)
  have boundary: "?bs\<noteq>[] \<Longrightarrow> ?ts\<noteq>[] \<Longrightarrow> p (last ?bs)=Some (hd ?ts)" by (rule paths(8))
  have disjoint: "B\<inter>T={}" by (auto simp: B_def T_def)
  have closed_top: "lt_pc_closed T p"
    unfolding T_def by (rule lt_pc_interval_closed[OF Cons.prems(1,2)])
  note split_step=lt_pc_split_step[OF split bottom top disjoint closed_top boundary]
  have step_b: "lt_pc_restrict B ?p1=lt_pc_step (lt_pc_restrict B p) ?bs"
    by (rule split_step(1))
  have step_t: "lt_pc_restrict T ?p1=lt_pc_step (lt_pc_restrict T p) ?ts"
    by (rule split_step(2))
  have path_b: "lt_pc_path (lt_pc_restrict B p) ?bs"
    by (rule lt_pc_path_restrict[OF pb bottom])
  have path_t: "lt_pc_path (lt_pc_restrict T p) ?ts"
    by (rule lt_pc_path_restrict[OF pt top])
  have valid_b: "lt_pc_sequence B (lt_pc_restrict B p) (map (filter (\<lambda>x. x\<in>B)) (xs#xss))"
    using vb bottom path_b by (simp add: step_b fb)
  have valid_t: "lt_pc_sequence T (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) (xs#xss))"
    using vt top path_t by (simp add: step_t ft)
  have weight_head: "lt_pc_weight (lt_pc_restrict B p) ?bs+lt_pc_weight (lt_pc_restrict T p) ?ts\<le>lt_pc_weight p xs"
    by (rule split_step(3))
  have weights: "lt_pc_total_weight (lt_pc_restrict B p) (map (filter (\<lambda>x. x\<in>B)) (xs#xss))+
      lt_pc_total_weight (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) (xs#xss))\<le>
      lt_pc_total_weight p (xs#xss)"
    using weight_head weight_tail
    by (simp only: list.map lt_pc_total_weight.simps step_b step_t fb ft; arith)
  have finite_b: "finite B" by (simp add: B_def)
  have cost_head: "lt_pc_cost p xs+card (lt_pc_internal B ?p1)\<le>
      lt_pc_cost (lt_pc_restrict B p) ?bs+lt_pc_cost (lt_pc_restrict T p) ?ts+
        card (lt_pc_internal B p)+lt_pc_weight (lt_pc_restrict T p) ?ts"
    by (rule lt_pc_split_cost[OF finite_b Cons.prems(1) split bottom top disjoint closed_top pb boundary])
  have costs: "lt_pc_total_cost p (xs#xss)+card (lt_pc_internal B (foldl lt_pc_step p (xs#xss)))\<le>
      lt_pc_total_cost (lt_pc_restrict B p) (map (filter (\<lambda>x. x\<in>B)) (xs#xss))+
      lt_pc_total_cost (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) (xs#xss))+
        card (lt_pc_internal B p)+
      lt_pc_total_weight (lt_pc_restrict T p) (map (filter (\<lambda>x. x\<in>T)) (xs#xss))"
    using cost_head cost_tail
    by (simp only: list.map lt_pc_total_cost.simps lt_pc_total_weight.simps foldl_Cons step_b step_t fb ft; arith)
  show ?case using valid_b valid_t weights costs by blast
qed

lemma lt_pc_small_sequence_cost:
  assumes forest: "ranked_forest p" and sequence: "lt_pc_sequence X p xss"
    and finite: "finite X" and small: "card X\<le>1"
  shows "lt_pc_total_cost p xss=0"
  using forest sequence
proof (induction xss arbitrary: p)
  case Nil then show ?case by simp
next
  case (Cons xs xss)
  from Cons.prems(2) have nodes: "set xs\<subseteq>X" and path: "lt_pc_path p xs"
    and tail: "lt_pc_sequence X (lt_pc_step p xs) xss" by auto
  have distinct: "distinct xs" by (rule lt_pc_path_distinct[OF Cons.prems(1) path])
  have length: "length xs\<le>1"
    using card_mono[OF finite nodes] distinct_card[OF distinct] small by arith
  have zero: "lt_pc_cost p xs=0" using length by (auto simp: lt_pc_cost_def)
  have forest1: "ranked_forest (lt_pc_step p xs)"
    by (rule lt_pc_step_decreases[OF Cons.prems(1) path])
  have tail_zero: "lt_pc_total_cost (lt_pc_step p xs) xss=0"
    by (rule Cons.IH[OF forest1 tail])
  show ?case by (simp add: zero tail_zero)
qed

theorem lt_pc_interval_cost:
  assumes forest: "ranked_forest p" and closed: "lt_pc_closed {l..<u} p"
    and sequence: "lt_pc_sequence {l..<u} p xss" and capacity: "card {l..<u}\<le>2^h"
  shows "lt_pc_total_cost p xss\<le>h*(card {l..<u}+lt_pc_total_weight p xss)"
  using forest closed sequence capacity
proof (induction h arbitrary: l u p xss)
  case 0
  have small: "card {l..<u}\<le>1" using "0.prems"(4) by simp
  have zero: "lt_pc_total_cost p xss=0"
    by (rule lt_pc_small_sequence_cost[OF "0.prems"(1,3) finite_atLeastLessThan small])
  show ?case by (simp add: zero)
next
  case (Suc h)
  let ?b="l+2^h"
  let ?B="{?b..<u}"
  let ?T="{l..<min u ?b}"
  let ?cb="map (filter (\<lambda>x. x\<in>?B)) xss"
  let ?ct="map (filter (\<lambda>x. x\<in>?T)) xss"
  let ?pb="lt_pc_restrict ?B p"
  let ?pt="lt_pc_restrict ?T p"
  have cut: "l\<le>?b" by simp
  from lt_pc_interval_sequence[OF Suc.prems(1-3) cut]
  have vb: "lt_pc_sequence ?B ?pb ?cb" and vt: "lt_pc_sequence ?T ?pt ?ct"
    and weights: "lt_pc_total_weight ?pb ?cb+lt_pc_total_weight ?pt ?ct\<le>lt_pc_total_weight p xss"
    and dissection: "lt_pc_total_cost p xss+card (lt_pc_internal ?B (foldl lt_pc_step p xss))\<le>
      lt_pc_total_cost ?pb ?cb+lt_pc_total_cost ?pt ?ct+card (lt_pc_internal ?B p)+lt_pc_total_weight ?pt ?ct"
    by blast+
  have forest_b: "ranked_forest ?pb" and forest_t: "ranked_forest ?pt"
    by (rule lt_pc_restrict_decreases[OF Suc.prems(1)])+
  have closed_b: "lt_pc_closed ?B ?pb" and closed_t: "lt_pc_closed ?T ?pt"
    by (rule lt_pc_restrict_closed)+
  have capacity_b: "card ?B\<le>2^h" using Suc.prems(4)
    by (simp add: card_atLeastLessThan power_Suc; arith)
  have capacity_t: "card ?T\<le>2^h"
    by (simp add: card_atLeastLessThan; arith)
  have cost_b: "lt_pc_total_cost ?pb ?cb\<le>h*(card ?B+lt_pc_total_weight ?pb ?cb)"
    by (rule Suc.IH[where l="?b" and u=u and p="?pb" and xss="?cb",
        OF forest_b closed_b vb capacity_b])
  have cost_t: "lt_pc_total_cost ?pt ?ct\<le>h*(card ?T+lt_pc_total_weight ?pt ?ct)"
    by (rule Suc.IH[where l=l and u="min u ?b" and p="?pt" and xss="?ct",
        OF forest_t closed_t vt capacity_t])
  have sizes: "card ?B+card ?T=card {l..<u}"
    by (simp add: card_atLeastLessThan; arith)
  have internal: "card (lt_pc_internal ?B p)\<le>card ?B"
    by (rule card_mono[OF finite_atLeastLessThan lt_pc_internal_subset])
  have child_costs: "lt_pc_total_cost ?pb ?cb+lt_pc_total_cost ?pt ?ct\<le>
      h*(card ?B+card ?T+lt_pc_total_weight ?pb ?cb+lt_pc_total_weight ?pt ?ct)"
    using cost_b cost_t by (simp add: algebra_simps; arith)
  have scaled: "h*(card ?B+card ?T+lt_pc_total_weight ?pb ?cb+lt_pc_total_weight ?pt ?ct)\<le>
      h*(card {l..<u}+lt_pc_total_weight p xss)"
    by (rule mult_left_mono; use sizes weights in arith)
  have boundary: "card ?B+lt_pc_total_weight ?pt ?ct\<le>card {l..<u}+lt_pc_total_weight p xss"
    using sizes weights by arith
  have combined: "lt_pc_total_cost ?pb ?cb+lt_pc_total_cost ?pt ?ct\<le>
      h*(card {l..<u}+lt_pc_total_weight p xss)" by (rule order_trans[OF child_costs scaled])
  have "lt_pc_total_cost p xss\<le>
      lt_pc_total_cost ?pb ?cb+lt_pc_total_cost ?pt ?ct+card ?B+lt_pc_total_weight ?pt ?ct"
    using dissection internal by arith
  also have "...=(lt_pc_total_cost ?pb ?cb+lt_pc_total_cost ?pt ?ct)+
      (card ?B+lt_pc_total_weight ?pt ?ct)" by (simp add: add.assoc)
  also have "...\<le>h*(card {l..<u}+lt_pc_total_weight p xss)+
      (card {l..<u}+lt_pc_total_weight p xss)" by (rule add_mono[OF combined boundary])
  also have "...=Suc h*(card {l..<u}+lt_pc_total_weight p xss)"
    by (simp only: mult_Suc add.commute)
  finally show ?case .
qed

corollary lt_pc_sequence_logarithmic_bound:
  assumes forest: "ranked_forest p" and closed: "lt_pc_closed {..<k} p"
    and sequence: "lt_pc_sequence {..<k} p xss"
  shows "lt_pc_total_cost p xss\<le>ceillog2 k*(k+lt_pc_total_weight p xss)"
proof -
  have closed0: "lt_pc_closed {0..<k} p" using closed by (simp add: atLeast0LessThan)
  have sequence0: "lt_pc_sequence {0..<k} p xss"
    using sequence by (simp add: atLeast0LessThan)
  have capacity: "card {0..<k}\<le>2^ceillog2 k" by (simp add: le_two_power_ceillog2)
  show ?thesis using lt_pc_interval_cost[OF forest closed0 sequence0 capacity] by simp
qed

end
