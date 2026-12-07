# Asymptotically Optimal Sequential Change Detection for Bounded Means

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, theorems, and corollaries in:

> Ashwin Ram and Aaditya Ramdas, *Asymptotically optimal sequential change detection for bounded means*, `arXiv:2602.05272v1`.

## Source & Attribution

- **Title**: *Asymptotically optimal sequential change detection for bounded means*
- **Author(s)**: Ashwin Ram, Aaditya Ramdas
- **Copyright**: Copyright © 2026 Ashwin Ram, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05272 (`arXiv:2602.05272v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical results in the compiled preprint (`arXiv:2602.05272v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the universal composite conditional average detection delay (CADD) lower bound (Theorem 1), the minimax CADD lower bound (Corollary 1), the $\mathrm{KL}_{\inf}(Q; m)$ positivity/finiteness/separation/variational-duality characterization (Lemma 6), the countable mixture Shiryaev–Roberts bounded-mean e-detector, its average run length (ARL) calibration, its pointwise and uniform minimax asymptotic optimality (Theorem 2), the affine reduction from general bounded intervals $[a, b]$ to $[0, 1]$, and an explicit non-degenerate dyadic-grid witness.

## Module Map

| Paper Section / Topic | Lean Module | Key Declarations (`Papers.arxiv_2602_05272.*`) |
| :--- | :--- | :--- |
| Auxiliary Random-Walk & Calibration Lemmas (Lemmas 3, 5, and 7; Equation (10)) | [`RandomWalkLemmas.lean`](Papers/arxiv_2602_05272/RandomWalkLemmas.lean) | `maxPartialSum`, `ae_limsup_maxPartialSum_div`, `tendsto_measure_maxPartialSum_gt`, `blockLenParam`, `logThresholdParam`, `lower_bound_param_asymptotics_add_delta`, `walkCrossingTime`, `walkCrossingTime_expectation_bounds`, `tendsto_walkCrossingTime_expectation_div` |
| Sequential Change-Point Model & Likelihood Ratios (Equations (1)–(3); Lemmas 1–2) | [`SequentialModel.lean`](Papers/arxiv_2602_05272/SequentialModel.lean) | `obsFiltration`, `noChangeLaw`, `changeLaw`, `expectedRunLength`, `worstCaseARL`, `postChangeDelay`, `condDelay`, `pollakCADD`, `compositeCADD`, `klInf`, `exists_near_minimizer_klInf`, `postChange_llr_iid`, `indep_obsFiltration_postChangeTailSigma`, `cond_changeLaw_eq_of_measurableSet_postChangeWindowSigma`, `stoppedCumLogLR`, `changeLaw_eq_setLIntegral_exp_stoppedCumLogLR`, `cond_changeLaw_eq_div_noChangeLaw` |
| Universal CADD & Minimax Lower Bounds (Theorem 1; Corollary 1; Lemma 4; Equations (5)–(6)) | [`UniversalLowerBound.lean`](Papers/arxiv_2602_05272/UniversalLowerBound.lean) | `arlBlockMass`, `arlBlockSurvival`, `tsum_arlBlockMass`, `tsum_arlBlockMass_eq_one`, `exists_arl_low_cond_window`, `exists_condDelay_ge_blockLenParam_mul_one_sub`, `inv_klInf_le_liminf_compositeCADD_div_log`, `one_div_toReal_klInf_le_liminf_toReal_compositeCADD_div_log`, `one_le_liminf_iSup_klInf_mul_compositeCADD_div_log`, `one_le_liminf_sSup_toReal_klInf_mul_compositeCADD_div_log` |
| Bounded-Mean $\mathrm{KL}_{\inf}$, Betting Factors & Pinsker Gap (Lemma 6; Equation (7); Definition 1) | [`BoundedMeanKL.lean`](Papers/arxiv_2602_05272/BoundedMeanKL.lean) | `unitMean`, `preChangeBoundedMean`, `postChangeBoundedMean`, `klInfBoundedMean`, `bettingFactor`, `isEVariable_bettingFactor`, `probTVDist`, `probTVDist_eq_tvDist_div_two`, `ofReal_two_mul_probTVDist_sq_le_klDiv`, `abs_unitMean_sub_le_probTVDist`, `klInfBoundedMean_lt_top`, `klInfBoundedMean_pos`, `ofReal_two_mul_sq_le_klInfBoundedMean`, `two_mul_sq_le_iInf_klInfBoundedMean` |
| Bounded-Mean Variational Duality & Dense Approximation (Lemma 6; Equation (14) and dual representation) | [`BoundedMeanDuality.lean`](Papers/arxiv_2602_05272/BoundedMeanDuality.lean) | `expectLogBet`, `hasDerivAt_expectLogBet`, `concaveOn_expectLogBet`, `erealExpectLogBet`, `expectLogBet_le_klInfBoundedMean`, `klInfBoundedMean_toReal_eq_sSup_Ioo`, `klInfBoundedMean_toReal_eq_sSup_Ico`, `ereal_klInfBoundedMean_eq_iSup_Icc`, `exists_dense_betting_fraction`, `exists_mul_le_expectLogBet_of_dense` |
| Mixture Shiryaev–Roberts Detector & Delay Domination (Theorem 2, Part 1; Equations (8)–(9) and (11)–(13)) | [`BoundedMeanDetector.lean`](Papers/arxiv_2602_05272/BoundedMeanDetector.lean) | `srStat`, `srStat_eq_shiryaevRobertsProcess`, `supermartingale_srStat_sub_natCast`, `mixtureSRStat`, `supermartingale_mixtureSRStat_sub_natCast`, `isEDetector_mixtureSRStat`, `boundedMeanDetector`, `boundedMeanDetector_eq_eDetectorStoppingTime`, `isStoppingTime_boundedMeanDetector`, `ofReal_le_expectedRunLength_boundedMeanDetector`, `ofReal_le_worstCaseARL_boundedMeanDetector`, `singleSRDetector`, `boundedMeanDetector_le_singleSRDetector`, `postChangeDelay_boundedMeanDetector_le_walkCrossingTime`, `compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime` |
| Pointwise & Uniform Minimax Optimality, $[a, b]$ Affine Reduction & Witness (Theorem 2, Parts 2–3; uniform betting-fraction selection) | [`BoundedMeanOptimality.lean`](Papers/arxiv_2602_05272/BoundedMeanOptimality.lean) | `eventually_compositeCADD_boundedMeanDetector_ne_top`, `tendsto_toReal_compositeCADD_boundedMeanDetector_div_log`, `tendsto_compositeCADD_boundedMeanDetector_div_log`, `exists_finset_uniform_betting_fraction`, `eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le`, `tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log`, `tendsto_iSup_klInf_mul_compositeCADD_boundedMeanDetector_div_log`, `boundedMeanDetector_asymptotic_optimality`, `unitIntervalEquiv`, `preChangeIntervalMean`, `postChangeIntervalMean`, `klInf_map_unitIntervalEquiv`, `dyadicBettingGrid`, `exists_nontrivial_boundedMean_optimality_witness` |

Umbrella import: [`Papers/arxiv_2602_05272.lean`](Papers/arxiv_2602_05272/). See [Formalization Notes](#formalization-notes) for two minor hypothesis-omission notes in `arXiv:2602.05272v1` together with compiling counterexamples and repaired statements.

## Formalization Notes

All notes below refer to the compiled preprint `arXiv:2602.05272v1` (*Asymptotically optimal sequential change detection for bounded means*, by Ashwin Ram and Aaditya Ramdas).

### 1. Defective Stopping Times in the ARL Block-Partition Lemma (Lemma 4)

- **Source location**: Section 2, Lemma 4 (`colt2026-MAIN.tex`, lines 171–185 of `arXiv:2602.05272v1`).
- **Discrepancy**: For a stopping time $T$ satisfying $\mathbb E_{P^\infty}[T] \ge \gamma$ and block length $f \in \mathbb N_{\ge 1}$, the lemma defines $x_r := P^\infty(T \in C_r)$ on disjoint blocks $C_r = \{(r - 1)f + 1, \dots, rf\}$ ($r \ge 1$) and states $\sum_{r \ge 1} x_r = 1$ without requiring $T$ to be almost surely finite (or $T \ge 1$ almost surely). Because $\bigsqcup_{r \ge 1} C_r = \mathbb N_{\ge 1}$, the exact sum is
  $$\sum_{r \ge 1} x_r = P^\infty(1 \le T < \infty) \le 1,$$
  which equals $1$ if and only if $P^\infty(1 \le T < \infty) = 1$. In particular, any stopping time $T$ with $P^\infty(T = \infty) > 0$ automatically satisfies $\mathbb E_{P^\infty}[T] = \infty \ge \gamma$ while having $\sum_{r \ge 1} x_r = 1 - P^\infty(T = \infty) < 1$. (Note that the downstream inequality $\sum_{r \ge 1} y_r \ge \mathbb E_{P^\infty}[T] / f \ge \gamma / f$ and the existence of $r^\star$ with $x_{r^\star} / y_{r^\star} \le f / \gamma$ remain unconditionally valid because $\sum_{r \ge 1} x_r \le 1$ suffices in the proof.)
- **Formalized counterexample**: `Papers.arxiv_2602_05272.exists_counterexample_arl_block_mass_sum_ne_one` in [`UniversalLowerBound.lean`](Papers/arxiv_2602_05272/UniversalLowerBound.lean) constructs, on $\mathcal X = \mathrm{Bool}$ with fair-coin law $P = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$, for every $\gamma \in \mathbb R$ and every $f \ge 1$, a non-constant $(\mathcal F_n)$-stopping time $T$ with $T \ge 1$ everywhere and $\mathbb E_{P^\infty}[T] = \infty \ge \gamma$ such that $\sum_{r \ge 1} x_r = \frac{1}{2} \ne 1$.
- **Repaired formalization**:
  - `Papers.arxiv_2602_05272.tsum_arlBlockMass` proves the exact identity $\sum_{r \ge 1} x_r = P^\infty(1 \le T < \infty)$ for every stopping time $T$ and $f \ge 1$.
  - `Papers.arxiv_2602_05272.tsum_arlBlockMass_eq_one` and `Papers.arxiv_2602_05272.tsum_toReal_arlBlockMass_eq_one` prove $\sum_{r \ge 1} x_r = 1$ under the standing non-defective hypothesis $1 \le T < \infty$ $P^\infty$-almost everywhere.

### 2. Stopped Change-of-Measure Identity on $\{T = \infty\}$ (Lemma 2)

- **Source location**: Section 2, Lemma 2 (`colt2026-MAIN.tex`, lines 128–144 of `arXiv:2602.05272v1`).
- **Discrepancy**: The lemma states that for every stopping time $T$ and every $A \in \mathcal F_T$,
  $$\mathbb P_{k, Q}(A) = \mathbb E_{P^\infty}\!\left[e^{L_{k, T}} \mathbf{1}_A\right],$$
  without restricting $A$ to $A \subseteq \{T < \infty\}$ (or assuming $T < \infty$ $\mathbb P_{k, Q}$-almost surely). On $\{T = \infty\} \in \mathcal F_T$, the post-change law $\mathbb P_{k, Q}$ need not be absolutely continuous with respect to $P^\infty$: an event $A \subseteq \{T = \infty\}$ can have $P^\infty(A) = 0$ (so $\mathbb E_{P^\infty}[Z \mathbf{1}_A] = 0$ for every measurable integrand $Z$) while $\mathbb P_{k, Q}(A) = 1$. (In the proof of Theorem 1, Lemma 2 is only applied to subsets of $A_k = \{k \le T \le k + f - 1\} \subseteq \{T < \infty\}$, where the identity holds unconditionally.)
- **Formalized counterexample**: `Papers.arxiv_2602_05272.exists_counterexample_stopped_density_at_top` in [`SequentialModel.lean`](Papers/arxiv_2602_05272/SequentialModel.lean) constructs, on $\mathcal X = \mathrm{Bool}$ with $P = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ and $Q = \delta_{\mathrm{true}}$ (so $Q \ll P$ and $0 < \mathrm{KL}_{\inf}(Q; \{P\}) = \log 2 < \infty$), for every $\gamma > 0$, an $(\mathcal F_n)$-stopping time $T$ with $\gamma \le \mathbb E_{P^\infty}[T] < \infty$ and $P^\infty(T = \infty) = 0$ such that $A = \{T = \infty\} \in \mathcal F_T$ satisfies $\mathbb P_{1, Q}(A) = 1$ while $\int_A Z \, dP^\infty = 0$ for every measurable $Z : \Omega \to [0, \infty]$.
- **Repaired formalization**:
  - `Papers.arxiv_2602_05272.changeLaw_eq_setLIntegral_exp_stoppedCumLogLR` proves $\mathbb P_{k, Q}(A) = \int_A e^{L_{k, T}} \, dP^\infty$ for every $A \in \mathcal F_T$ satisfying $A \subseteq \{T < \infty\}$.
  - `Papers.arxiv_2602_05272.cond_changeLaw_eq_div_noChangeLaw` proves the conditional identity $\mathbb P_{k, Q}(A \mid T \ge k) = \mathbb E_{P^\infty}[e^{L_{k, T}} \mathbf{1}_A \mid T \ge k]$ for every $A \in \mathcal F_T$ with $A \subseteq \{T < \infty\}$ and $P^\infty(T \ge k) > 0$.
