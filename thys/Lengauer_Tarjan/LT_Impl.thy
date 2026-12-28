theory LT_Impl
  imports LT_Refine "Refine_Imperative_HOL.IICF"
begin

section \<open>Imperative implementation\<close>

text \<open>The list-level program is translated to Imperative HOL with the
  Sepref tool of the Imperative Refinement Framework
  \<^cite>\<open>"Refine_Imperative_HOL-AFP"\<close>. All tables become mutable
  arrays; adjacency rows, buckets and the search stack are functional
  lists.\<close>

abbreviation "nat_array \<equiv> array_assn nat_assn"
abbreviation "opt_array \<equiv> array_assn (option_assn nat_assn)"
abbreviation "list_array \<equiv> array_assn (list_assn nat_assn)"

subsection \<open>The numeric phase\<close>

abbreviation "lt_assn \<equiv> nat_array \<times>\<^sub>a opt_array \<times>\<^sub>a nat_array \<times>\<^sub>a list_array \<times>\<^sub>a opt_array"

sepref_definition lt_compress_code is "uncurry3 lt_compress_impl"
  :: "nat_array\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a opt_array\<^sup>d *\<^sub>a nat_array\<^sup>d \<rightarrow>\<^sub>a opt_array \<times>\<^sub>a nat_array"
  unfolding lt_compress_impl_def lt_compress_body_def
  by sepref

sepref_register lt_compress_impl
lemmas [sepref_fr_rules] = lt_compress_code.refine

sepref_definition lt_eval_code is "uncurry3 lt_eval_impl"
  :: "nat_array\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a opt_array\<^sup>d *\<^sub>a nat_array\<^sup>d \<rightarrow>\<^sub>a
      nat_assn \<times>\<^sub>a opt_array \<times>\<^sub>a nat_array"
  unfolding lt_eval_impl_def
  by sepref

sepref_register lt_eval_impl
lemmas [sepref_fr_rules] = lt_eval_code.refine

sepref_definition lt_scan_code is "uncurry2 lt_scan_impl"
  :: "nat_assn\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a lt_assn\<^sup>d \<rightarrow>\<^sub>a lt_assn"
  unfolding lt_scan_impl_def
  by sepref

sepref_register lt_scan_impl
lemmas [sepref_fr_rules] = lt_scan_code.refine

sepref_definition lt_process_code is "uncurry2 lt_process_impl"
  :: "nat_assn\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a lt_assn\<^sup>d \<rightarrow>\<^sub>a lt_assn"
  unfolding lt_process_impl_def
  by sepref

sepref_register lt_process_impl
lemmas [sepref_fr_rules] = lt_process_code.refine

sepref_definition lt_reverse_step_code is "uncurry3 lt_reverse_step_impl"
  :: "list_array\<^sup>k *\<^sub>a nat_array\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a lt_assn\<^sup>d \<rightarrow>\<^sub>a lt_assn"
  unfolding lt_reverse_step_impl_def HOL_list.fold_custom_empty
  by sepref

sepref_register lt_reverse_step_impl
lemmas [sepref_fr_rules] = lt_reverse_step_code.refine

sepref_definition lt_correct_code is "uncurry2 lt_correct_impl"
  :: "nat_array\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a opt_array\<^sup>d \<rightarrow>\<^sub>a opt_array"
  unfolding lt_correct_impl_def
  by sepref

sepref_register lt_correct_impl
lemmas [sepref_fr_rules] = lt_correct_code.refine

sepref_definition lt_iota_code is "lt_iota_impl"
  :: "nat_assn\<^sup>k \<rightarrow>\<^sub>a nat_array"
  unfolding lt_iota_impl_def array_fold_custom_replicate
  by sepref

sepref_register lt_iota_impl
lemmas [sepref_fr_rules] = lt_iota_code.refine

sepref_definition lt_numbered_code is "uncurry2 lt_numbered_impl"
  :: "nat_assn\<^sup>k *\<^sub>a list_array\<^sup>k *\<^sub>a nat_array\<^sup>k \<rightarrow>\<^sub>a opt_array"
  unfolding lt_numbered_impl_def HOL_list.fold_custom_empty array_fold_custom_replicate
  by sepref

sepref_register lt_numbered_impl
lemmas [sepref_fr_rules] = lt_numbered_code.refine

subsection \<open>Depth-first search\<close>

abbreviation "stack_assn \<equiv> list_assn (nat_assn \<times>\<^sub>a list_assn nat_assn)"
abbreviation "dfs_assn \<equiv> stack_assn \<times>\<^sub>a nat_array \<times>\<^sub>a nat_array \<times>\<^sub>a nat_array \<times>\<^sub>a nat_assn"

sepref_definition dfs_step_code is "uncurry2 dfs_step"
  :: "nat_assn\<^sup>k *\<^sub>a list_array\<^sup>k *\<^sub>a dfs_assn\<^sup>d \<rightarrow>\<^sub>a dfs_assn"
  unfolding dfs_step_def
  by sepref

sepref_register dfs_step
lemmas [sepref_fr_rules] = dfs_step_code.refine

lemma singleton_custom_empty: "[x] = x # op_HOL_list_empty"
  by simp

sepref_definition dfs_code is "uncurry2 dfs_impl"
  :: "nat_assn\<^sup>k *\<^sub>a list_array\<^sup>k *\<^sub>a nat_assn\<^sup>k \<rightarrow>\<^sub>a
      nat_array \<times>\<^sub>a nat_array \<times>\<^sub>a nat_array \<times>\<^sub>a nat_assn"
  unfolding dfs_impl_def singleton_custom_empty array_fold_custom_replicate
  by sepref

sepref_register dfs_impl
lemmas [sepref_fr_rules] = dfs_code.refine

subsection \<open>Predecessor lists and result table\<close>

sepref_definition preds_add_code is "uncurry3 preds_add_impl"
  :: "nat_array\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a nat_assn\<^sup>k *\<^sub>a list_array\<^sup>d \<rightarrow>\<^sub>a list_array"
  unfolding preds_add_impl_def
  by sepref

sepref_register preds_add_impl
lemmas [sepref_fr_rules] = preds_add_code.refine

sepref_definition preds_code is "uncurry3 preds_impl"
  :: "list_array\<^sup>k *\<^sub>a nat_array\<^sup>k *\<^sub>a nat_array\<^sup>k *\<^sub>a nat_assn\<^sup>k \<rightarrow>\<^sub>a list_array"
  unfolding preds_impl_def HOL_list.fold_custom_empty array_fold_custom_replicate
  by sepref

sepref_register preds_impl
lemmas [sepref_fr_rules] = preds_code.refine

sepref_definition idom_table_code is "uncurry3 idom_table_impl"
  :: "nat_assn\<^sup>k *\<^sub>a nat_array\<^sup>k *\<^sub>a opt_array\<^sup>k *\<^sub>a nat_assn\<^sup>k \<rightarrow>\<^sub>a opt_array"
  unfolding idom_table_impl_def array_fold_custom_replicate
  by sepref

sepref_register idom_table_impl
lemmas [sepref_fr_rules] = idom_table_code.refine

subsection \<open>The complete program\<close>

sepref_definition lt_code is "uncurry2 lt_impl"
  :: "nat_assn\<^sup>k *\<^sub>a list_array\<^sup>k *\<^sub>a nat_assn\<^sup>k \<rightarrow>\<^sub>a opt_array"
  unfolding lt_impl_def
  by sepref

text \<open>The synthesised program satisfies the following Hoare triple of
  separation logic: started on an array holding the adjacency lists, it
  leaves the input intact and returns an array holding the
  immediate-dominator table.\<close>

context lt_input
begin

theorem lt_code_correct:
  "<list_array succs a> lt_code n a r
   <\<lambda>res. list_array succs a * (\<exists>\<^sub>Aidom. opt_array idom res *
      \<up>(length idom = n \<and> (\<forall>v<n. \<forall>d. idom ! v = Some d \<longleftrightarrow> is_idom d v)))>\<^sub>t"
proof -
  have [simp]: "nofail (lt_impl n succs r)"
    using lt_impl_correct by (simp add: pw_le_iff)
  have spec: "length idom = n \<and> (\<forall>v<n. \<forall>d. idom ! v = Some d \<longleftrightarrow> is_idom d v)"
    if "RETURN idom \<le> lt_impl n succs r" for idom
    using that lt_impl_correct by (simp add: pw_le_iff)
  note rl = lt_code.refine[THEN hfrefD, of "((n, succs), r)" "((n, a), r)", THEN hn_refineD,
      simplified]
  show ?thesis
    apply (rule cons_rule[OF _ _ rl])
     apply (sep_auto simp: pure_def)
    apply (sep_auto simp: pure_def dest!: spec)
    done
qed

end

subsection \<open>A list interface\<close>

text \<open>For convenience, the following wrapper allocates the input array
  from a list of adjacency lists and returns the table as a list.\<close>

definition lt_dominators_code :: "nat list list \<Rightarrow> nat \<Rightarrow> nat option list Heap" where
  "lt_dominators_code succs r = do {
    a \<leftarrow> Array.of_list succs;
    res \<leftarrow> lt_code (length succs) a r;
    Array.freeze res
  }"

lemma list_array_conv: "list_array = is_array"
  by (intro ext) (simp add: array_assn_def list_assn_pure_conv hr_comp_Id2 the_pure_pure)

lemma opt_array_conv: "opt_array = is_array"
  by (intro ext)
    (simp add: array_assn_def option_assn_pure_conv hr_comp_Id2 the_pure_pure)

theorem (in lt_input) lt_dominators_code_correct:
  "<emp> lt_dominators_code succs r
   <\<lambda>idom. \<up>(length idom = n \<and>
      (\<forall>v<n. \<forall>d. idom ! v = Some d \<longleftrightarrow> is_idom d v))>\<^sub>t"
  unfolding lt_dominators_code_def length_succs
  by (sep_auto
      heap: lt_code_correct[unfolded list_array_conv opt_array_conv is_array_def])

subsection \<open>Arbitrary adjacency lists\<close>

text \<open>The contract @{locale lt_input} asks for a root of the graph and for
  duplicate-free rows whose entries are vertices. The following wrapper
  establishes it for an arbitrary list of adjacency lists: it discards
  the entries of a row that are not vertices and all but one occurrence of
  a repeated entry, so that the rows denote the edge set stated in
  @{text edges} below. For a root that is not a vertex it returns the
  table without entries. The normalization is a plain list function that
  runs before the array program. It uses @{const remdups}, whose running
  time is quadratic in the length of a row.\<close>

definition lt_normalize :: "nat list list \<Rightarrow> nat list list" where
  "lt_normalize succs =
    map (\<lambda>row. remdups (filter (\<lambda>v. v < length succs) row)) succs"

definition lt_dominators_total_code ::
  "nat list list \<Rightarrow> nat \<Rightarrow> nat option list Heap" where
  "lt_dominators_total_code succs r =
    (if r < length succs then lt_dominators_code (lt_normalize succs) r
     else return (replicate (length succs) None))"

lemma lt_dominators_total_code_invalid_root:
  "\<not> r < length succs \<Longrightarrow>
    lt_dominators_total_code succs r = return (replicate (length succs) None)"
  by (simp add: lt_dominators_total_code_def)

locale lt_list_input =
  fixes succs :: "nat list list" and r :: nat
  assumes root_vertex: "r < length succs"

sublocale lt_list_input \<subseteq> lt_input "length succs" "lt_normalize succs" r
  by unfold_locales (use root_vertex in \<open>auto simp: lt_normalize_def\<close>)

context lt_list_input
begin

lemma edges:
  "E = {(u, v). u < length succs \<and> v < length succs \<and> v \<in> set (succs ! u)}"
  by (auto simp: lt_normalize_def)

theorem lt_dominators_total_code_correct:
  "<emp> lt_dominators_total_code succs r
   <\<lambda>idom. \<up>(length idom = length succs \<and>
      (\<forall>v<length succs. \<forall>d. idom ! v = Some d \<longleftrightarrow> is_idom d v))>\<^sub>t"
  unfolding lt_dominators_total_code_def using root_vertex
  by (simp add: lt_dominators_code_correct)

end

export_code lt_dominators_code lt_dominators_total_code checking SML

subsection \<open>Regression tests\<close>

text \<open>The following checks run the exported code; they are tests, not
  theorems. The reference is a direct ML transcription of the definition:
  a vertex dominates a reachable vertex if deleting it makes that vertex
  unreachable from the root.\<close>

ML \<open>
structure LT_Test =
struct

val nat = @{code nat_of_integer};

fun run code graph root =
  code (map (map nat) graph) (nat root) ()
  |> map (Option.map @{code integer_of_nat});

val strict = run @{code lt_dominators_code};
val total = run @{code lt_dominators_total_code};

fun reference graph root =
  let
    val n = length graph;
    val vertices = 0 upto n - 1;
    fun reach removed =
      let
        fun visit v seen =
          if v >= n orelse v = removed orelse member (op =) seen v then seen
          else fold visit (nth graph v) (v :: seen);
      in visit root [] end;
    val reachable = reach ~1;
    val without = map reach vertices;
    fun dominates d v =
      member (op =) reachable v andalso
        (d = v orelse not (member (op =) (nth without d) v));
    fun idom v =
      let
        val strict_dominators =
          filter (fn d => d <> v andalso dominates d v) vertices;
      in
        find_first (fn d => forall (fn e => dominates e d) strict_dominators)
          strict_dominators
      end;
  in map idom vertices end;

fun lists_upto len xs =
  if len = 0 then [[]]
  else
    lists_upto (len - 1) xs
    |> maps (fn ys => map (fn x => x :: ys) xs)
    |> cons []
    |> distinct (op =);

fun subsets [] = [[]]
  | subsets (x :: xs) =
      let val rest = subsets xs
      in rest @ map (cons x) rest end;

fun graphs rows n =
  if n = 0 then [[]]
  else
    graphs rows (n - 1)
    |> maps (fn graph => map (fn row => row :: graph) rows);

end
\<close>

text \<open>Named cases: the diamond with a back edge and an unreachable vertex;
  self-loops and edges into the root; a root other than vertex 0; a graph
  whose last vertex has an immediate dominator different from its
  semidominator; two graphs with a single vertex; and the flowgraph of
  Figure~1 of Lengauer and Tarjan \<^cite>\<open>"LT1979"\<close> with the vertices
  $R, A, \ldots, L$ numbered $0, \ldots, 12$, whose expected table is the
  dominator tree of their Figure~2.\<close>

ML_val \<open>
  open LT_Test;
  fun check graph root expected =
    (@{assert} (strict graph root = expected);
     @{assert} (reference graph root = expected));
  val () =
    check [[1, 2], [3], [3], [4], [1], [0]] 0
      [NONE, SOME 0, SOME 0, SOME 0, SOME 3, NONE];
  val () = check [[0, 1], [1, 2, 0], [0]] 0 [NONE, SOME 0, SOME 1];
  val () =
    check [[1], [0], [0, 3], [2], [2]] 2
      [SOME 2, SOME 0, NONE, SOME 2, NONE];
  val () =
    check [[1, 2], [2, 3], [3], []] 0 [NONE, SOME 0, SOME 0, SOME 0];
  val () = check [[]] 0 [NONE];
  val () = check [[0]] 0 [NONE];
  val () =
    check
      [[1, 2, 3], [4], [1, 4, 5], [6, 7], [12], [8], [9], [9, 10],
       [5, 11], [11], [9], [9, 0], [8]] 0
      [NONE, SOME 0, SOME 0, SOME 0, SOME 0, SOME 0, SOME 3, SOME 3,
       SOME 0, SOME 0, SOME 7, SOME 0, SOME 4];
\<close>

text \<open>All inputs within the contract on up to four vertices: every choice
  of duplicate-free rows and every root.\<close>

ML_val \<open>
  open LT_Test;
  fun check_all n =
    graphs (subsets (0 upto n - 1)) n |> List.app (fn graph =>
      (0 upto n - 1) |> List.app (fn root =>
        @{assert} (strict graph root = reference graph root)));
  val () = List.app check_all [1, 2, 3, 4];
\<close>

text \<open>The wrapper for arbitrary adjacency lists, on up to three vertices:
  rows of at most two entries that may repeat or lie outside the graph,
  and every root including one outside the graph.\<close>

ML_val \<open>
  open LT_Test;
  fun check_all n =
    graphs (lists_upto 2 (0 upto n)) n |> List.app (fn graph =>
      (0 upto n) |> List.app (fn root =>
        @{assert} (total graph root = reference graph root)));
  val () = List.app check_all [0, 1, 2, 3];
  val () =
    @{assert} (total [[1, 1, 7], [0, 2, 2], []] 0 = [NONE, SOME 0, SOME 1]);
  val () = @{assert} (total [[1], [0]] 2 = [NONE, NONE]);
\<close>

end
