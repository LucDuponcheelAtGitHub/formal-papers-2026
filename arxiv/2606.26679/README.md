# Efficient Regex Matching with Sparse Counting-Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Martin Berglund, Brink van der Merwe, and Sicheol Sung**, *Efficient Regex Matching with Sparse Counting-Sets* (`arXiv:2606.26679`, DOI `10.4204/EPTCS.446.2`, NCMA 2026 / EPTCS 446.2).

All mathematical definitions, algorithms, lemmas, propositions, corollaries, theorems, and worked examples from the paper (Sections 2–3, plus the case-study regex families of Section 4.1) are formalized under `namespace Papers.arxiv_2606_26679` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Efficient Regex Matching with Sparse Counting-Sets*
- **Author(s)**: Martin Berglund, Brink van der Merwe, Sicheol Sung
- **Copyright**: Copyright © 2026 Martin Berglund, Brink van der Merwe, Sicheol Sung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26679 (`arXiv:2606.26679v1`); DOI: https://doi.org/10.4204/EPTCS.446.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Integration

The formalization directly builds on canonical carriers from `Mathlib` and `Cslib`:

- `Mathlib.Computability.Language` (`Language`, `KStar.kstar`, `Semiring`) for symbolic c-regex language semantics.
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `LTS.MTr`) for symbolic counter-automaton configuration transitions and multi-step runs.
- `Cslib.Computability.Automata.Acceptors.Acceptor` (`Cslib.Automata.Acceptor`, `Acceptor.language`) for the accepted language of a symbolic counter automaton.
- `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`, `TimeM.tick`) for explicit, computable step-count cost instrumentation of `merge`, `sparseMerge`, and Algorithm 1.

## Module Structure

Root export module: `Papers/arxiv_2606_26679.lean`.

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2606_26679/Defs.lean` | Effective Boolean algebras, symbolic c-regexes, language semantics, flatness, `rewriteInf`, symbolic counter automata (`Cslib.LTS` / `Cslib.Automata.Acceptor`), super-configurations, counter scopes, transition types, Properties 1–2, and replication. |
| `Papers/arxiv_2606_26679/PositionCA.lean` | Computable Glushkov/position counter automaton `positionCA`, state/transition count bounds (`≤ 3 (|r|_Σ + 1)²`), counter scopes, flatness, and Properties 1–2. |
| `Papers/arxiv_2606_26679/PositionCAEquiv.lean` | Language equivalence `Acceptor.language (positionCA B r) = r.language B` for every flat c-regex `r`. |
| `Papers/arxiv_2606_26679/PositionCARep.lean` | Non-replication preservation under the unbounded-bound rewrite `rewriteInf`. |
| `Papers/arxiv_2606_26679/CountingSet.lean` | Standard offset-list counting-sets (Definition 6), `TimeM ℕ`-instrumented `mergeM`, semantic correctness, list-size bounds, and merge-cost bounds. |
| `Papers/arxiv_2606_26679/SparseCountingSet.lean` | Sparse counting-sets (Definition 9), **Lemma 1**, **Lemma 2**, **Proposition 2** (with tightened and literal early-stop analyses and boundary witness), and `sparseMergeM` cost bounds. |
| `Papers/arxiv_2606_26679/SparseEquiv.lean` | Three-case sandwich relation `Covers` and **Lemma 3** (`lemma_sparse_counting_set`). |
| `Papers/arxiv_2606_26679/Matching.lean` | Counter configurations (Definitions 7–8), computable `TimeM ℕ`-instrumented Algorithm 1 (`matchCountingSetM`, `matchSparseCountingSetM`), and standard representation soundness. |
| `Papers/arxiv_2606_26679/SparseMatching.lean` | Statewise sandwich covering invariant (`OptionCovers`, `CConfigCovers`) and **Corollary 1** (`corollary_sparse_matching_equiv`). |
| `Papers/arxiv_2606_26679/Complexity.lean` | `d`-sparse c-regexes (Definition 10), Example 5, potential-function amortized analysis, **Proposition 1**, and **Theorem 1**. |
| `Papers/arxiv_2606_26679/Examples.lean` | Worked paper examples (Examples 1–3, 5; Figures 1–2; Section 4.1 regex families) and unconditional joint non-vacuity witnesses for Proposition 1 and Theorem 1. |

## Formalization Map

All declarations below live in `namespace Papers.arxiv_2606_26679`.

| Paper item (`main.tex` lines) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Effective Boolean algebra (`368-378`) | `EffectiveBooleanAlgebra`, `EffectiveBooleanAlgebra.ofSet`, `EffectiveBooleanAlgebra.ofBoolPred` |
| Definition 2: C-regexes, `L(r)`, `|r|_Σ`, flatness, `H(r)`, `r^{l,∞}` rewrite (`385-416`) | `CRegex`, `CRegex.language`, `CRegex.predCount`, `CRegex.countingHeight`, `CRegex.IsFlat`, `CRegex.maxFiniteBound`, `CRegex.rewriteInf`, `CRegex.rewriteInf_language` |
| Definition 3: Symbolic counter automata, runs, super-configurations (`462-595`) | `CounterAutomaton`, `CounterAutomaton.toLTS`, `CounterAutomaton.instAcceptor`, `CounterAutomaton.SuperConfig`, `CounterAutomaton.superStep`, `CounterAutomaton.superRun`, `CounterAutomaton.mem_language_iff_superRun` |
| Definition 4: Counter scopes & flat CAs (`625-636`) | `CounterAutomaton.InScope`, `CounterAutomaton.IsFlatCA` |
| Definition 5: Transition types (`638-654`) | `CounterAutomaton.TransitionType` |
| Property 1: Transition property (`656-673`) | `CounterAutomaton.SatisfiesTransitionProperty`, `CRegex.positionCA_transitionProperty` |
| Property 2: Scope property (`675-688`) | `CounterAutomaton.SatisfiesScopeProperty`, `CounterAutomaton.satisfiesScopeProperty_of_transitionProperty`, `CRegex.positionCA_scopeProperty` |
| Position CA construction & equivalence (`689-766`) | `CRegex.positionCA`, `CRegex.positionCA_transitions_length_le`, `CRegex.positionCA_isFlat`, `CRegex.positionCA_language`, `CRegex.rewriteInf_not_isReplicating` |
| Definition 6: Counting-sets & operations (`775-847`) | `CountingSet`, `CountingSet.init`, `CountingSet.check`, `CountingSet.inc`, `CountingSet.addOne`, `CountingSet.mergeM`, `CountingSet.merge`, `CountingSet.check_eq_true_iff`, `CountingSet.inc_repSet`, `CountingSet.addOne_repSet`, `CountingSet.mergeM_repSet` |
| Definition 7: Counter configurations (`849-854`) | `CConfig`, `CConfig.RepresentsPartial`, `CConfig.RepresentsSuperConfig` |
| Definition 8: C-config transitions, pruning & replication (`866-916`) | `CConfig.StepRel`, `CConfig.prune`, `CConfig.prune_representsSuperConfig`, `CounterAutomaton.IsReplicating` |
| Proposition 1: Standard counting-set matching complexity (`924-928`) | `proposition_replicating` |
| Algorithm 1: Counting-set CA matching (`931-997`) | `stepCConfigM`, `runCConfigM`, `acceptsCConfigM`, `matchCountingSetM`, `matchSparseCountingSetM`, `matchCountingSetM_ret_iff` |
| Definition 9: Sparse counting-sets (`1012-1035`) | `CountingSet.IsSparse`, `CountingSet.sparseAddOne`, `CountingSet.sparsifySmartM`, `CountingSet.sparsifyNaiveM`, `CountingSet.sparseMergeM`, `CountingSet.sparseMerge`, `CountingSet.ReachableSparse` |
| Lemma 1: Sparse alternating-gap inequality (`1040-1059`) | `CountingSet.lemma_ineq_ell` |
| Lemma 2: Sparse counting-set size bound `H'(l, h)` (`1066-1091`) | `CountingSet.sparseBound`, `CountingSet.lemma_sparseness` |
| Proposition 2: `sparseMerge` element & triple bounds (`1100-1102`) | `CountingSet.mergeWindowBound`, `CountingSet.prop_merge_cost_active_elements`, `CountingSet.prop_merge_cost_smart_triples`, `CountingSet.prop_merge_cost_literal_triples`, `CountingSet.literal_sparseMerge_exceeds_prop2_bound` |
| Lemma 3: Sparse vs. standard counting-set equivalence (`1118-1140`) | `CountingSet.Covers`, `CountingSet.ParallelCountingPair`, `CountingSet.lemma_sparse_counting_set` |
| Corollary 1: Sparse vs. standard Algorithm 1 equivalence (`1142-1161`) | `corollary_sparse_matching_equiv`, `matchSparseCountingSetM_ret_eq`, `matchSparseCountingSetM_ret_iff` |
| Definition 10: `d`-sparse c-regexes (`1163-1167`) | `CRegex.IsDSparse` |
| Example 5: `l = 0` or `h = ∞` implies `2`-sparse (`1169-1172`) | `CRegex.example_two_sparse`, `exTwoSparse_isTwoSparse` |
| Theorem 1: Sparse matching complexity (`1179-1195`) | `thm_sparse_matching_bound` |
| Worked Examples 1–3, Figure 2, Section 4.1 regex families (`445-611`, `757-764`, `1227-1244`) | `exReplicating`, `exReplicating_isReplicating`, `exFigure2`, `exFigure2_matches`, `exTwoSparse_thm1_witness`, `exNonReplicating_not_isReplicating`, `exNonReplicating_prop1_thm1_witness`, `exUnbounded_prop1_thm1_witness` |

## Formalization Notes

### Proposition 2 (`main.tex:1100-1102`, `arXiv:2606.26679`) and the Definition 9 Early-Stopping Rule (`main.tex:1032`)

In Definition 9 (`main.tex:1027-1033`), the sparsification loop of $\mathsf{sparseMerge}(s_1, s_2)$ (with $o_2 \le o_1$) scans triples $(\ell'_{i-1}, \ell'_i, \ell'_{i+1})$ left-to-right, deleting $\ell'_i$ whenever $\ell'_{i-1} - \ell'_{i+1} \le k$, and states that scanning may stop once $\ell'_{i-1} < o_1 - o_2$. Proposition 2 (`main.tex:1100-1102`) then states that for sparse counting-sets $s_1, s_2$ arising during Algorithm 1 with $o_2 \le o_1$, the merge considers at most $2\lceil o_2 / (k+1) \rceil$ elements from each list and investigates at most $2 \cdot 2\lceil o_2 / (k+1) \rceil$ triples from the merged list to restore sparsity.

Formalization reveals an off-by-one boundary interaction between the literal stopping predicate $\ell'_{i-1} < o_1 - o_2$ and the triple-count bound $2 \cdot 2\lceil o_2 / (k+1) \rceil$:

- **Exact bound under the literal stopping rule:** Let $m \le 2 \cdot 2\lceil o_2 / (k+1) \rceil$ be the number of elements $\ge o_1 - o_2$ in the merged list $\ell'$. Whenever the last element $\ge o_1 - o_2$ is kept as $\ell'_{i-1}$ and deletes a following element $\ell'_i < o_1 - o_2$ from the tail of $\ell^1$, it still satisfies $\ell'_{i-1} \ge o_1 - o_2$ and therefore triggers one extra triple check against the next element of the already-sparse tail before exiting. Under the literal stopping rule (`CountingSet.sparsifyNaiveM`), the exact upper bound on inspected triples is $2 \cdot 2\lceil o_2 / (k+1) \rceil + 1$ (`CountingSet.prop_merge_cost_literal_triples`).
- **Concrete compiling witness:** `CountingSet.literal_sparseMerge_exceeds_prop2_bound` constructs Algorithm-1-reachable sparse counting-sets $s_1 = (10, \langle 9, 8, 5, 4, 0 \rangle, 8, 10)$ and $s_2 = (4, \langle 1, 0 \rangle, 8, 10)$ ($k = 3$, $o_1 = 10$, $o_2 = 4$, $o_1 - o_2 = 6$) satisfying all hypotheses of Proposition 2, for which $2 \cdot 2\lceil o_2 / (k+1) \rceil = 4$, yet the literal stopping rule (`CountingSet.sparsifyNaiveM`) inspects $5$ triples on the merged list $\langle 9, 8, 7, 6, 5, 4, 0 \rangle$.
- **Tightened early-stopping rule (sharp repair matching Proposition 2 verbatim):** Because the suffix of $\ell^1$ consisting of elements $< o_1 - o_2$ is already sparse, if a triple $(a, b, c)$ with $a \ge o_1 - o_2 > b > c$ deletes $b$ and is followed by any $d < c$, then $b, c, d$ lie in that sparse suffix so $a - d > b - d > k$; hence $(a, c, d)$ cannot trigger a further deletion and all subsequent triples start at $c < o_1 - o_2$. Stopping immediately after deleting an element $b < o_1 - o_2$ (as well as when $a < o_1 - o_2$), formalized as `CountingSet.sparsifySmartM`, produces the exact same sparsified list (`CountingSet.sparsifySmartM_ret_eq`) while inspecting at most $2 \cdot \mathrm{mergeWindowBound}(l, h, o_2)$ triples (`CountingSet.prop_merge_cost_smart_triples`), achieving the verbatim Proposition 2 bound (and inspecting $4$ triples on the witness above).
- **Unbounded case $h = \infty$:** When $h = \infty$ ($k = \infty$), $\mathrm{mergeWindowBound}(l, \infty, o_2) = 2$ (`CountingSet.mergeWindowBound`), matching the $H'(l, \infty) = 2$ branch of Lemma 2 (`main.tex:1072`) without division by $\infty$. This preserves the asymptotic complexity of `sparseMergeM` and Theorem 1 identically in both finite and infinite upper-bound regimes.
