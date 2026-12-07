# Formalization of *A General Framework for Dynamic Consistent Submodular Maximization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, and Morteza Zadimoghaddam, *"A General Framework for Dynamic Consistent Submodular Maximization"* (`arXiv:2606.04946`), in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2606_04946`.

All proofs are verified `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems. Every compiled result of Sections 3–5 and Appendix A is formalized, including a formal counterexample and sharp repair for the Section 5 / Lemma A.3 consistency exponent under the single-level `d = ε² k` parameterization (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *A General Framework for Dynamic Consistent Submodular Maximization*
- **Author(s)**: Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam
- **Copyright**: Copyright © 2026 Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04946 (`arXiv:2606.04946v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

The umbrella module [Papers/arxiv_2606_04946.lean](Papers/arxiv_2606_04946/) re-exports eleven submodules under `Papers/arxiv_2606_04946/`:

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2606_04946/Defs.lean) | Normalized monotone submodular objectives (`IsNormMonoSubmod`), dynamic streams without re-insertions (`DynamicStream`), worst-case consistency (`IsConsistent`), dynamic optima (`matroidOpt`, `cardOpt`), finite-support expectations (`expectedVal`), inverse-weight sampling (`invWeightPMF`) |
| [FeasibleTransition.lean](Papers/arxiv_2606_04946/FeasibleTransition.lean) | Matroid basis-exchange feasible transition partition (Appendix A) and chunked transitions (`matroid_feasible_partition`, `chunkedTransition`) |
| [Scheduling.lean](Papers/arxiv_2606_04946/Scheduling.lean) | Multi-level randomized scheduling (`ScheduleParams`, `randomSchedulingPMF`, Remark 3.1, Lemma 3.2) and matroid parameter calibration (`matroidScheduleParams`) |
| [MatroidSwapping.lean](Papers/arxiv_2606_04946/MatroidSwapping.lean) | Algorithms 1–2 (`robustSwapPMF`, `nonRobustSwap`), Claims 4.3, 4.5, and 4.7, direct standard-Lean-axioms proof of the Badanidiyuru-type weight bound, and deletion robustness of `Robust-Swap` |
| [MatroidRun.lean](Papers/arxiv_2606_04946/MatroidRun.lean) | Active-window cover, safe matroid chunked transitions, dynamic execution (`stepMatroid`, `runMatroidPrefix`, `consistentMatroidPMF`), and run invariants |
| [MatroidMain.lean](Papers/arxiv_2606_04946/MatroidMain.lean) | Ancestor-level deletion robustness (Claim 4.2, Lemma 4.1) and non-transition approximation (Lemma 4.4) |
| [MatroidConsistency.lean](Papers/arxiv_2606_04946/MatroidConsistency.lean) | Worst-case consistency (Lemma 4.6) and Theorem 4.8 (`consistentMatroid_approx_and_consistent`, `consistentMatroid_approx_seven_eps`) |
| [RobustGreedy.lean](Papers/arxiv_2606_04946/RobustGreedy.lean) | Algorithm 3 (`robustGreedyPMF`), threshold and deletion-robustness analysis (`eq:I_vs_I'`), and budget-aware cardinality transitions (`cardChunkedTransition`) |
| [Cardinality.lean](Papers/arxiv_2606_04946/Cardinality.lean) | Single-level cardinality framework (`ConsistentCardinality`), Lemmas A.1 and A.2, repaired Lemma A.3, and repaired Theorem 5.1 (`consistentCardinality_approx_and_consistent`) |
| [CardinalityCounterexample.lean](Papers/arxiv_2606_04946/CardinalityCounterexample.lean) | Formal counterexample (`cardinality_inv_sq_consistency_counterexample`) disproving the literal `O(1 / ε²)` consistency claim of Section 5 / Lemma A.3 under `d = ε² k` |
| [Witnesses.lean](Papers/arxiv_2606_04946/Witnesses.lean) | Non-degenerate joint-hypothesis witnesses on a rank-4 partition matroid, a strictly non-modular coverage function, insertions and deletions, and both randomized scheduling regimes |

**Upstream declarations reused directly:**
- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `IsSubmodular`, `marginalGain`, `marginalGain_of_mem`, `IsSubmodular.marginalGain_le_of_monotone`, `IsSubmodular.sub_le_sum_marginalGain_full_of_monotone`, `weightedCoverage`, `weightedCoverage_empty`, `monotone_weightedCoverage`, `isSubmodular_weightedCoverage`.
- `CslibFrontier.Algorithms.Lean.Submodular.Greedy`: `submodularGreedy`, `card_submodularGreedy_le`, `submodularGreedy_subset_toFinset`, `one_sub_exp_neg_one_mul_le_submodularGreedy`.
- `Cslib.Probability.PMF` & `CslibFrontier.Probability.PMF`: `PMF`, `uniformOfFintype`, `uniformOfFintype_apply`, `bind_apply_toReal_tsum`.
- `PaperLib.Combinatorics.Matroid.{Rank,BasisExchange}`: `PaperLib.Matroid.unifOn`, `PaperLib.Matroid.partitionMatroid`, `PaperLib.Matroid.partitionMatroid_eRank_le`, `PaperLib.Matroid.partitionMatroid_indep_iff`.
- `Mathlib.Combinatorics.Matroid.*`: `Matroid`, `Matroid.Indep`, `Matroid.Indep.augment_finset`, `Matroid.fundCircuit`, `Matroid.Indep.encard_le_eRank`.

## Source-to-Lean Statement Mapping

All Lean identifiers below live in `namespace Papers.arxiv_2606_04946` and match the compiled numbering of `main.tex` (`arXiv:2606.04946`):

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| `Random-Scheduling` (Alg., L442–460) | `ScheduleParams`, `randomSchedulingPMF`, `isTransStart`, `inLevelWindow`, `isInTransWindow`, `isNonTrans`, `lastTransBefore` | Formalized |
| Remark 3.1 (`remark:remove_n`, L462–465) | `schedule_nontransition_prob` (no `d₀ ∣ n` hypothesis needed) | Formalized |
| Lemma 3.2 (`lem:schedule`, L469–475) | `schedule_windows_disjoint`, `schedule_window_intervals_disjoint`, `schedule_last_transition_dist`, `schedule_parent_transition_dist`, `schedule_transition_count_period`, `schedule_transition_fraction`, `schedule_nontransition_prob` | Formalized |
| Framework Alg. (L500–525) | `stepMatroid`, `runMatroidPrefix`, `consistentMatroidPMF`, `stepCard`, `runCardPrefix`, `consistentCardinalityPMF` | Formalized |
| Appendix A Feasible Transition (L760–771) | `matroid_feasible_step_seq`, `matroid_feasible_partition`, `chunkedTransition` | Formalized |
| Algorithm 1 `Robust-Swap` (`alg:robust`, L535–553) | `robustSwapLoop`, `robustSwapPMF`, `robustSwapPMF_spec`, `robustSwapPMF_deletion_robust` | Formalized |
| Algorithm 2 `Swap` (`alg:non-robust`, L557–571) | `nonRobustSwapList`, `nonRobustSwap`, `nonRobustSwap_spec` | Formalized |
| Lemma 4.1 (`lem:deletion_rob_matroid`, L581–586) | `lemma_deletion_robust_matroid` | Formalized |
| Claim 4.2 (`cl:U_after_deletions`, L590–593) | `claim_U_after_deletions` | Formalized |
| Claim 4.3 (`cl:swapping`, L596–599) | `claim_swapping` | Formalized |
| Lemma 4.4 (`lem:approx`, L613–619) | `lemma_approx_matroid` | Formalized |
| Claim 4.5 (`cl:f_vs_w`, L624–629) | `claim_f_ge_weight`, `claim_four_mul_weight_ge_f` | Formalized |
| Lemma 4.6 (`lem:consistenty`, L639–642) | `lemma_consistency_matroid` | Formalized |
| Claim 4.7 (`cl:stability`, L645–648) | `claim_stability_robustSwap`, `claim_stability_nonRobustSwap` | Formalized |
| Theorem 4.8 (L679–681) | `consistentMatroid_approx_and_consistent` (`1/4 - 3ε`), `consistentMatroid_approx_seven_eps` (`1/4 - 7ε`), consistency `144 (⌊log₂ k⌋ + 1) / ε² + 5` | Formalized |
| Algorithm 3 `Robust-Greedy` (`alg:rebustgreedy`, L717–732) | `robustGreedyLoop`, `robustGreedyPMF`, `robustGreedyPMF_spec`, `robustGreedyPMF_deletion_robust` (`eq:I_vs_I'`, L893) | Formalized |
| Lemma A.1 (`lem:robustness_card`, L864–870) | `lemma_robustness_card_sharp` (`1 - ε`), `lemma_robustness_card` (`1 - 2ε`) | Formalized |
| Lemma A.2 (`lem:theta`, L908–914) | `lemma_theta_card` | Formalized |
| Lemma A.3 (`lem:consistenty_cardinality`, L931–934) | `cardinality_inv_sq_consistency_counterexample` (disproof of `O(1/ε²)`), `lemma_consistency_cardinality_repaired` (sharp `O(1/ε³)` repair) | Repaired (see below) |
| Theorem 5.1 (L713–715) | `consistentCardinality_approx_and_consistent` (`(1/2 - 3ε)` approx., `8 / ε³ + 3` consistency) | Repaired (see below) |
| Non-degenerate Witnesses | `consistentMatroid_nontrivial_witness`, `consistentCardinality_nontrivial_witness`, `scheduleParams_large_regime_witness`, `cardinality_counterexample_witness` | Formalized |

## Formalization Notes

1. **Section 5 / Lemma A.3 consistency bound (`main.tex:707, 714, 933, 936`, `arXiv:2606.04946`):**
   Section 5 instantiates `Random-Scheduling` with a single robustness level (`|L| = 1`, so `ε' = ε`) and `d = ε² k` (`main.tex:707`). Under this parameterization, `Random-Scheduling` gives transition windows of length `w = ε' d = ε³ k` rather than `ε² k` (cf. `main.tex:936`). Moving from an empty solution to a newly computed solution of size `r = (1 - 2ε) k` across `w = ε³ k` steps requires at least `r / w = (1 - 2ε) / ε³ = Ω(1 / ε³)` changes in at least one step.
   - **Formal counterexample:** `Papers.arxiv_2606_04946.cardinality_inv_sq_consistency_counterexample` (proved under standard Lean axioms in [CardinalityCounterexample.lean](Papers/arxiv_2606_04946/CardinalityCounterexample.lean), instantiated in `cardinality_counterexample_witness`) shows that for every constant `C : ℝ` and every window length `M ≥ 1`, there exist `ε ∈ (0, 1/2)`, `k = M q³`, `d = ε² k`, `w = ε³ k = M`, `s = d / ε`, `r = (1 - 2ε) k`, `P` with `P.effEps = ε` and `P.period ∣ n`, a normalized monotone submodular coverage function `ceObj k M`, and a valid dynamic stream `ceStream` such that `({none}, ∅)` lies in the support of `robustGreedyPMF` at `t₁ ∈ T₀`, the maintained solution at `t₂ - 1` is `∅`, every realization `p` of `robustGreedyPMF` at `t₂ = t₁ + d ∈ T₀` has `|p.1| = r` and `p.1 ⊆ X_{t₂ + w - 1}`, and every sequence transitioning from `∅` to a superset of `p.1` across `[t₂, t₂ + w)` makes strictly more than `C / ε²` changes at some step.
   - **Sharp repair:** `Papers.arxiv_2606_04946.lemma_consistency_cardinality_repaired` and `Papers.arxiv_2606_04946.consistentCardinality_approx_and_consistent` (in [Cardinality.lean](Papers/arxiv_2606_04946/Cardinality.lean)) establish the sharp repaired consistency bound `2 * ⌊k / w⌋ + 3 ≤ 8 / ε³ + 3` (`O(1 / ε³)`) while retaining the exact `(1/2 - 3ε)` expected approximation guarantee of Theorem 5.1.

2. **Explicit candidate-set truncation and transition target in `ConsistentCardinality` (`main.tex:709, 730`, `arXiv:2606.04946`):**
   - In Algorithm 3 (`Robust-Greedy`, `main.tex:730`), when all `r` sampling iterations complete, `robustGreedyLoop` returns `C_out = topCandidates f I Cpos s` (so `|C_out| ≤ s` always holds, preserving `|I ∪ C_out| + d ≤ k` for `r + s + d = k`, while every element outside `I ∪ C_out` still has marginal gain at most `θ = min_{x ∈ C_out} f(x | I)`).
   - During a transition window starting at `t'`, `stepCard` transitions from `ALG_{t'-1}` to `I_{t'} ∪ C_{t'}` via the budget-aware `cardChunkedTransition` while absorbing newly arrived elements `X_t \ X_{t'}`. Because `|I_{t'} ∪ C_{t'}| + d ≤ k` and `2 w ≤ d`, every intermediate step maintains `|ALG_t| ≤ k`, and every non-transition step modifies at most `1` element.

3. **Normalization and small-`k` fallback:**
   - `IsNormMonoSubmod` includes the standard normalization `f(∅) = 0` (`map_empty`), used throughout Sections 4–5 for nonnegativity and marginal-sum telescoping.
   - When `k` is below the discrete scheduling threshold (`k < matroidBaseRobust k ε` in Section 4, `ε³ k < 4` in Section 5), `consistentMatroidPMF` and `consistentCardinalityPMF` invoke deterministic `nonRobustSwap` and `Cslib.Algorithms.Lean.Submodular.submodularGreedy`, respectively, guaranteeing both the target approximation ratio and the worst-case consistency bound for all `k : ℕ`.
