# Online Graph Embedding in Star Graphs (`arXiv:2605.17051`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms of *Online Graph Embedding in Star Graphs* by Julien Dallot, Darya Melnyk, Maciej Pacut, and Stefan Schmid (`arXiv:2605.17051`).

## Source & Attribution

- **Title**: *Online Graph Embedding in Star Graphs*
- **Author(s)**: Julien Dallot, Darya Melnyk, Maciej Pacut, Stefan Schmid
- **Copyright**: Copyright © 2026 Julien Dallot, Darya Melnyk, Maciej Pacut, Stefan Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17051 (`arXiv:2605.17051v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds directly on Mathlib's `SimpleGraph.starGraph` and `SimpleGraph.dist`, `Cslib.Probability.PMF` (`PMF.uniformOfFinset`, `PMF.uniformOfFintype`), and `CslibFrontier.DataStructure.Online` (`Problem`, `DetStrategy`, `RandStrategy`, `BehavioralStrategy`, Yao's principle `RandStrategy.exists_le_mul_expectedCost`, and adaptive request sequences `DetStrategy.adaptiveRequests`).

All declarations live inside `namespace Papers.arxiv_2605_17051` across six modules exported by `Papers/arxiv_2605_17051.lean`:

| Module | Contents |
| :--- | :--- |
| `Model.lean` | `Request X`, star distances on `SimpleGraph.starGraph r`, adjacent-swap Cayley graph `starSwapGraph`, `starEmbeddingProblem`, exact center-node cost equivalence (`centerScheduleCost_le_scheduleCost`, `scheduleCost_liftCenterSchedule`), and candidate-set dynamics (`candStep`, `candSetFrom`, `candSet`). |
| `OptStar.lean` | Phases & pivots (`IsPhase`), reverse-lexicographically optimal offline schedule `OPT*` (`IsOptStar`, `exists_isOptStar`), Lemma 1 (`optStar_phase_starts_with_pivot`), and Lemma 2 / Appendix A (`tracking_lemma`). |
| `Deterministic.lean` | Cheap/expensive requests (`IsCheapFor`, `IsExpensiveFor`), unique block decomposition `Γ* (E+ Γ+)* E*` (`Block`, `BlockDecomposition`, `exists_blockDecomposition`, `blockDecomposition_unique`), Algorithm 1 (`deterministicPivotTracking`), Theorem 1 (`deterministicPivotTracking_isCompetitive`), and Theorem 2 (`deterministic_lower_bound`, `deterministic_lower_bound_strict`). |
| `RandomizedUpper.lean` | Algorithm 2 (`randomizedPivotTracking`), center-marginal dynamics (`centerPMF`), Theorem 4 (`randomizedPivotTracking_isCompetitive`), and `ambiguous_block_nonuniform_witness`. |
| `RandomizedLower.lean` | Theorem 3 (`randomized_lower_bound`, `randomized_lower_bound_behavioral`, plus `n ≥ 4` generalizations `randomized_lower_bound_of_four`, `randomized_lower_bound_behavioral_of_four`), Section 4.1 Markov distribution (`section41Dist`), permutation invariance (`section41Dist_map_equiv`), offline bound (`section41Dist_support_opt`), and `section41_stayPut_expectedCost` / `section41_stayPut_counterexample_ten`. |
| `Section41Asymptotic.lean` | Asymptotic `(c, b)` lower bounds on `section41Dist` as `n → ∞` (`section41_asymptotic_lower_bound`, `section41_asymptotic_lower_bound_behavioral`) and joint intended-domain non-vacuity witness (`main_theorems_nonvacuity_witness`). |

## Formalized Results

All 12 compiled source items from `main.tex` (`arXiv:2605.17051`) are formalized under standard Lean axioms:

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:det_d_unit_leadertracking`, L424–447) | `Papers.arxiv_2605_17051.deterministicPivotTracking` | Faithful (`DetStrategy`) |
| Definition 1 (`def:phase_and_pivot`, L456–462) | `Papers.arxiv_2605_17051.IsPhase`, `Papers.arxiv_2605_17051.phaseLengths` | Faithful |
| Definition 2 (`def:OPTstar`, L465–467) | `Papers.arxiv_2605_17051.IsOptStar`, `Papers.arxiv_2605_17051.exists_isOptStar` | Faithful |
| Lemma 1 (`lem:phaseStartsWithX`, L477–481) | `Papers.arxiv_2605_17051.optStar_phase_starts_with_pivot` | Faithful |
| Lemma 2 (`lem:tracking`, L488–494 & Appendix A L845–925) | `Papers.arxiv_2605_17051.tracking_lemma` | Faithful |
| Definition 3 (`def:expensive_cheap`, L497–501) | `Papers.arxiv_2605_17051.IsCheapFor`, `Papers.arxiv_2605_17051.IsExpensiveFor` | Faithful |
| Definition 4 (`def:block_decomposition`, L507–519) | `Papers.arxiv_2605_17051.Block`, `Papers.arxiv_2605_17051.BlockDecomposition`, `Papers.arxiv_2605_17051.exists_blockDecomposition`, `Papers.arxiv_2605_17051.blockDecomposition_unique` | Faithful |
| Theorem 1 (`th:det-ub`, L524–526) | `Papers.arxiv_2605_17051.deterministicPivotTracking_cost_le`, `Papers.arxiv_2605_17051.deterministicPivotTracking_isCompetitive` | Faithful (`3/2`-competitive, `b = 0`) |
| Theorem 2 (`lem:any_r_lb-det`, L555–557) | `Papers.arxiv_2605_17051.deterministic_lower_bound`, `Papers.arxiv_2605_17051.deterministic_lower_bound_strict` | Generalizes (holds for any `b < ∞` and `n ≥ 3`) |
| Theorem 3 (`th:lb-rand`, L631–633) | `Papers.arxiv_2605_17051.randomized_lower_bound`, `Papers.arxiv_2605_17051.randomized_lower_bound_behavioral`, `Papers.arxiv_2605_17051.randomized_lower_bound_of_four`, `Papers.arxiv_2605_17051.randomized_lower_bound_behavioral_of_four` | Faithful (`11/9` for `n ≥ 10`, generalized to `n ≥ 4`, for both `RandStrategy` and `BehavioralStrategy`; see Formalization Notes) |
| Algorithm 2 (`alg:rand_leadertracking`, L685–709) | `Papers.arxiv_2605_17051.randomizedPivotTracking` | Faithful (`BehavioralStrategy`) |
| Theorem 4 (`th:rand-ub`, L714–717) | `Papers.arxiv_2605_17051.randomizedPivotTracking_isCompetitive` | Faithful (`11/9`-competitive, `b = 0`; see Formalization Notes) |

## Formalization Notes

1. **Theorem 3 (`th:lb-rand`) and Section 4.1 Case-3 charging (`main.tex:660-671`, `arXiv:2605.17051`)**:
   - Under the paper's definition of randomized `c`-competitiveness (`main.tex:390-392`, `E[ALG(σ)] ≤ c · OPT(σ)`, i.e., zero additive constant), Theorem 3 holds unconditionally — in fact for every star host graph with `n ≥ 4` (and hence `n ≥ 10`), for both mixed (`RandStrategy`) and behavioural (`BehavioralStrategy`) randomized online strategies (`Papers.arxiv_2605_17051.randomized_lower_bound`, `Papers.arxiv_2605_17051.randomized_lower_bound_behavioral`, `Papers.arxiv_2605_17051.randomized_lower_bound_of_four`, `Papers.arxiv_2605_17051.randomized_lower_bound_behavioral_of_four`). The proof uses a uniform distribution over three length-2 request sequences on four distinct nodes, each with offline optimum `3`, on which every deterministic strategy averages at least `11/3`.
   - In the paper's Section 4.1 proof (`main.tex:660-671`), Case 3 argues that on the Pattern 1 / Pattern 2 Markov distribution (`p = 2/3`), every pair after the first has expected cost at least `11/3` once `n ≥ 10`. Because the Markov distribution (`Papers.arxiv_2605_17051.section41Dist`) is invariant under all guest-node permutations (`Papers.arxiv_2605_17051.section41Dist_map_equiv`), every individual request hits any fixed node with exact probability `2 / n`. Consequently, the static deterministic strategy `Papers.arxiv_2605_17051.stayPutStrategy` achieves exact expected cost `(T + 1) * (4 - 4 / n)` over `T + 1` pairs (`Papers.arxiv_2605_17051.section41_stayPut_expectedCost`), which for `n = 10` equals `(18 / 5) * (T + 1)` — i.e., `3.6 < 11/3` per pair — while the paper's offline algorithm `OFF` pays at most `3 * (T + 1)` (`Papers.arxiv_2605_17051.section41_stayPut_counterexample_ten`).
   - Nevertheless, the exact same Section 4.1 Markov distribution (`p = 2/3`) yields a per-pair conditional expected cost of at least `11/3 - 2 / (n - 4)` for every `n ≥ 9` and every online strategy, which approaches `11/3` as `n → ∞`. We formalize this asymptotic lower bound for arbitrary finite additive constants `b < ∞` in `Papers.arxiv_2605_17051.section41_asymptotic_lower_bound` (via Yao's principle for `RandStrategy`) and `Papers.arxiv_2605_17051.section41_asymptotic_lower_bound_behavioral` (for `BehavioralStrategy`).

2. **Theorem 4 (`th:rand-ub`) ambiguous-block marginal and exponent notation (`main.tex:786, 814`, `arXiv:2605.17051`)**:
   - In the proof of Theorem 4, `main.tex:786` asserts that at the end of an ambiguous block (`|C| = 2`), the two surviving candidates each hold center probability `1/2` (and `main.tex:814` writes `3^{\epsilon_1}` in place of `3^{\epsilon_q}`). When a block contains `ε ≥ 2` expensive requests whose endpoints enter `C` at different times, the surviving pair need not be uniform: on `Fin 5` starting from center `0`, after the ambiguous block `[(1, 2), (3, 4), (1, 3)]` (`ε = 2`, `γ = 1`), the candidate set is `{1, 3}` with exact center probabilities `7/18` on `1` and `11/18` on `3` (`Papers.arxiv_2605_17051.ambiguous_block_nonuniform_witness`).
   - Theorem 4 itself holds unconditionally as stated (`Papers.arxiv_2605_17051.randomizedPivotTracking_isCompetitive`): after any `ε ≥ 1` union steps, every node has center probability at most `1/3`, which guarantees that at the end of every ambiguous block both candidates have center probability at least `1/3`. Pairing this invariant with the block potential `Φ(C) = 0` for `|C| = 1` and `Φ(C) = 1/3` for `|C| = 2` yields `E[ALG(B)] + Φ(C_end) ≤ (11/9) * OPT*(B) + Φ(C_start)` across all six block transitions.
