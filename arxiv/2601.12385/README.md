# Formalization of `arXiv:2601.12385`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Feifei Li, Xiao Chen, Xiaoyu Sun, Xi Xiao, Shaohua Wang, Yong Ding,
Sheng Wen, and Qing Li, *"Context-Free Grammar Inference for Complex Programming Languages in
Black Box Settings"* (`arXiv:2601.12385`).

## Source & Attribution

- **Title**: *Context-Free Grammar Inference for Complex Programming Languages in Black Box Settings*
- **Author(s)**: Feifei Li, Xiao Chen, Xiaoyu Sun, Xi Xiao, Shaohua Wang, Yong Ding, Sheng Wen, Qing Li
- **Copyright**: Copyright © 2026 the author(s) (source TeX: `\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2601.12385 (`arXiv:2601.12385v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2601.12385`) introduces **CRUCIO**, a black-box context-free grammar
inference framework combining decomposition-forest search, decision-tree lexical inference with
regular-language generalization, and distributional-matrix / swap-graph syntactic grammar
inference, together with a **swap precision** metric for evaluating inferred grammars.

Because `arXiv:2601.12385` is a software-engineering systems paper without numbered LaTeX
theorem environments, its empirical evaluation sections (Section 4 experimental benchmarks,
RQ1–RQ3, Tables 1–3, and Tables 5–6) lie outside formal proof scope. This package formalizes
all mathematical definitions, algorithms (Algorithm 1 and Algorithm 2), theoretical correctness,
termination, monotonicity, and partition properties stated in Sections 2, 3.1–3.3, and 4.2,
sharpness and structural-bias results, and worked examples unconditionally under standard Lean
axioms.

## Module Structure

All declarations live in `namespace Papers.arxiv_2601_12385` and are re-exported by
`Papers/arxiv_2601_12385.lean`:

- `Papers/arxiv_2601_12385/Defs.lean`: Section 2 CFG example (`abGrammar`, `abLanguage`),
  string contexts (`Context`), substrings, parse trees (`ParseTree`), forest swap sets
  (`swapSet`), first-order swap correctness (`FirstOrderSwapCorrect`), and grammar extraction
  (`toGrammar`).
- `Papers/arxiv_2601_12385/DecompositionForest.lean`: Section 3.1 decomposition strategies
  (`maxSubseqDeletions`, `binaryMaxSubseqDeletions`, `subseqReplacements`,
  `crucioDecompositionStrategy`) and terminating recursive search (`searchTree`, `searchForest`)
  with soundness, complexity reduction, subsequence preservation, and local minimality.
- `Papers/arxiv_2601_12385/LexicalInference.lean`: Section 3.2 lexical boundary refinement
  (`refineBoundaries`), Algorithm 1 token classification (`TokenDecisionTree.classifyToken`) with
  invariant preservation and exact contextual-equivalence partitioning, character-level regular
  lexical DFAs (`Cslib.Automata.DA.FinAcc`), and validation counterexample separation.
- `Papers/arxiv_2601_12385/ParseTreeMerge.lean`: Elementary parse-tree bubble-wrapping and
  nonterminal-renaming steps (`MergeOp`, `RealizesMerge`), yield and root preservation, CFG
  language monotonicity, and substring/context containment bounds.
- `Papers/arxiv_2601_12385/DistributionalMatrix.lean`: Section 3.3 distributional matrix
  (`distributionalMatrix`, `matrixAccepts`), swap graph (`swapGraph`), oracle-free clique merge
  soundness (`cliqueMerge_firstOrderSwapCorrect`), termination and end-to-end correctness of
  Algorithm 2 (`inferGrammarForest`, `inferGrammar`, `inferGrammar_correct`), and sharpness
  (`firstOrderSwapCorrect_not_implies_perfect_precision`).
- `Papers/arxiv_2601_12385/SwapPrecision.lean`: Section 4.2 metrics (`swapPrecision`,
  `grammarRecall`, `f1Score`), characterization of `swapPrecision = 1`, harmonic-mean bounds,
  and the structural-bias contrast (`structural_bias_sampling_vs_swap_precision`).
- `Papers/arxiv_2601_12385/Examples.lean`: Worked examples from Sections 2, 3.1–3.3, and 4.2,
  including end-to-end execution of Algorithm 2 on the paper's TinyC example
  (`E = [";", "a;", "(a);"]`) producing the recursive grammar `S → X ; | ;`, `X → a | ( X )`.

## Formalized Results & Source Correspondence

| Source Reference (`main.tex`) | Mathematical Concept / Claim | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2 (`main.tex:232-236`) | Context-free grammar for $\{a^n b^n \mid n \ge 1\}$ | `abGrammar`, `abLanguage`, `abGrammar_language`, `abLanguage_isContextFree` |
| §3.1 (`main.tex:296-312`) | Decomposition strategies & dynamic tree/forest search | `crucioDecompositionStrategy`, `searchTree`, `searchTree_satisfies`, `searchTree_length_le`, `searchTree_sublist`, `searchTree_locally_minimal`, `searchForest_spec` |
| §3.2.1 (`main.tex:330-394`) | Grammar-insensitive delimiter boundary refinement | `IsGrammarInsensitive`, `refineBoundaries`, `refineBoundaries_flatten`, `refineBoundaries_length_le`, `refineBoundaries_confirmed`, `refineBoundaries_confirmed_double` |
| §3.2.2 (`main.tex:395-485`, Alg. 1) | Decision-tree token classification & contextual equivalence | `TokenDecisionTree.classifyToken`, `classifyToken_satisfiesInvariant`, `leaves_pairwise_disjoint`, `same_leaf_iff_context_equiv` |
| §3.2.3–3.2.4 (`main.tex:486-555`) | Token oracle, regular lexical DFAs, validation counterexamples | `tokenOracle`, `tokenOracle_iff_representative`, `ApproxEquivAccepted`, `lexicalDFA_isRegular`, `lexicalDFA_covers_seeds_and_regular`, `lexical_validation_separates_tokens` |
| §3.3 (`main.tex:589-608`) | Contexts, substrings, parse trees, swap set, `toGrammar` | `Context`, `allSubstrings`, `nonemptySubstrings`, `allContexts`, `nonemptyContexts`, `ParseTree`, `swapSet`, `FirstOrderSwapCorrect`, `toGrammar`, `swapSet_subset_toGrammar_language`, `firstOrderSwapCorrect_buildFlatParseTrees` |
| §3.3 (`main.tex:665-733`, Alg. 2) | Distributional matrix, swap graph cliques, bubble merging, termination | `distributionalMatrix`, `swapGraph`, `RealizesMerge.language_mono`, `swapGraph_clique_sound`, `cliqueMerge_firstOrderSwapCorrect`, `maximalClique_merge_firstOrderSwapCorrect`, `generalizingStep_card_lt`, `inferGrammar`, `inferGrammar_correct` |
| §3.3.5 / §5 (`main.tex:733,1070`) | First-order swap correctness does not imply perfect precision | `firstOrderSwapCorrect_not_implies_perfect_precision` |
| §4.2 (`main.tex:855-893`, Table 4) | Swap precision, recall, F1 bounds, and structural bias | `swapPrecision`, `swapPrecision_eq_one_iff`, `swapPrecision_inferGrammar_eq_one`, `grammarRecall_eq_one_iff`, `f1Score_le_arithMean`, `f1Score_eq_one_iff`, `structural_bias_sampling_vs_swap_precision` |
| §2–§4.2 worked examples | Concrete worked examples & joint non-vacuity witnesses | `abGrammar_worked_example`, `decomposition_search_witness`, `boundary_refinement_witness`, `alg1_tinyC_worked_example`, `lexical_dfa_worked_example`, `abc_substrings_and_contexts_example`, `alg2_tinyC_worked_example`, `structural_bias_witness` |

## Upstream Library Reuse

- `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`,
  `Produces`, `Derives`, `Generates`, `language`, `Language.IsContextFree`)
- `Mathlib.Combinatorics.SimpleGraph.Basic` and `Mathlib.Combinatorics.SimpleGraph.Clique`
  (`SimpleGraph`, `SimpleGraph.IsClique`, `Maximal G.IsClique`)
- `Mathlib.Data.Matrix.Basic` (`Matrix`)
- `Cslib.Computability.Automata.DA.Basic` (`Cslib.Automata.DA.FinAcc`,
  `Cslib.Automata.Acceptor.language`)
- `Cslib.Computability.Languages.RegularLanguage` (`Cslib.Language.IsRegular.iff_dfa`)
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar`
  (`ContextFreeGrammar.Derives.append`, `ContextFreeGrammar.derives_nonterminal_iff`,
  `ContextFreeGrammar.derives_map_terminal_iff`)

## Formalization Notes

Three minor notational or pseudocode discrepancies in the compiled source (`arXiv:2601.12385`,
`main.tex`) are resolved transparently in the formalization:

1. **Context concatenation example (`main.tex:592`)**: The inline example writes
   $a \odot (b \square c) = abc$, whereas the set-level definition on the immediately following
   line (`main.tex:593`) defines $C \odot S = \{ l u r \mid l \square r \in C,\ u \in S \}$
   and `main.tex:608` specifies inserting $s_i$ into the hole $\square$. The formalization uses
   hole-insertion semantics (`Context.plug ⟨p, q⟩ u = p ++ u ++ q`), under which plugging `['a']`
   into `⟨['b'], ['c']⟩` yields `['b', 'a', 'c']` (verified in
   `Papers.arxiv_2601_12385.abc_substrings_and_contexts_example`).
2. **Algorithm 1 left-child update (`main.tex:462,477-479`)**: Algorithm 1 invokes `UpdateTree`
   on line 462 (defined as `UpdateNode` on line 467), omits the example set parameter in the
   recursive calls on lines 478–479, and writes `T.l.v ← V \ T.r.v` on line 477 instead of
   `T.v \ T.r.v`. Literally using `{V} \ T.r.v` drops previously classified rejected tokens from
   the left subtree, breaking token conservation (`T.l.v ∪ T.r.v = T.v`), as witnessed under
   standard Lean axioms by `Papers.arxiv_2601_12385.alg1_line477_literal_drops_tokens`. The
   formalized `TokenDecisionTree.updateNode` uses `T.v \ T.r.v` (partitioning the node's full
   token set), under which `classifyToken_satisfiesInvariant`, `leaves_pairwise_disjoint`, and
   `same_leaf_iff_context_equiv` hold unconditionally.
3. **Child-bubble context scope (`main.tex:684`)**: Section 3.3.3 informally describes a child
   bubble's contexts as inherited from all contexts of its nonterminal parent. When a parent
   nonterminal appears across multiple parse trees with differing surrounding contexts, lifting a
   child bubble's sibling offsets into another tree's parent context can produce a context outside
   the initial example context set `exampleContexts E` (so it does not appear in the precomputed
   distributional matrix `M(E)`), as witnessed under standard Lean axioms by
   `Papers.arxiv_2601_12385.lifted_parent_context_outside_matrix_example`. Defining each span
   bubble's context as its actual parse-tree context (`BubbleSpec.contexts`) keeps all bubble
   substrings and contexts strictly inside `exampleSubstrings E` and `exampleContexts E`
   (`forestSubstrings_subset_examples`, `forestContexts_subset_examples`), preserving the paper's
   oracle-free distributional-matrix property and first-order swap correctness across merges.
