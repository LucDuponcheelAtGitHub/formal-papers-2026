# On Same-Sample and Independent-Sample Stochastic Extragradient for Monotone Variational Inequalities (`arXiv:2608.06182v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of TaeHo Yoon and Nicolas Loizou, *On Same-Sample and Independent-Sample Stochastic Extragradient for Monotone Variational Inequalities*, [`arXiv:2608.06182v1`](https://arxiv.org/abs/2608.06182) (`math.OC`, 2026-08-06; `arxiv.tex`).

## Scope

- **Namespace & verification**: Every declaration lives in `namespace Papers.arxiv_2608_06182` across [`Papers/arxiv_2608_06182.lean`](Papers/arxiv_2608_06182/) and 21 submodules, and every theorem is verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using zero megatheorems and zero conjecture axioms.
- **Compiled mathematical coverage & statement repairs**: All compiled assumptions, definitions, lemmas, propositions, theorems, and corollaries in `arxiv.tex` (plus the weighted-average remark at `arxiv.tex:591-596`, the `[0, 1]` blowup remark at `arxiv.tex:1728`, the `I-SEG` convergence remark on the `S-SEG` divergence problem at `arxiv.tex:1703-1729`, and the shifted step-size remark `r > 0` at `arxiv.tex:1483`) are formalized. Four minor statement discrepancies (three in the cited prior-work propositions of Section 2.2 and one strict-inequality boundary case in Lemma `lemma:almost-sure-sequence-lemma`(ii)) are paired with explicit counterexamples on genuine canonical carriers and repaired sharp positive bounds; see [Formalization Notes](#formalization-notes) (along with one minor proof-display omission at `arxiv.tex:1352`). In [`Setup.lean`](Papers/arxiv_2608_06182/Setup.lean), `HasBoundedVariance` generalizes `σ > 0` (`arxiv.tex:476`) to `0 ≤ σ` for positive upper bounds (such as zero-diameter or deterministic zero-sample cases in `uniformLipschitzOn_implies_boundedVariance_of_compact`).
- **Missing figure files & prose sections**: Both PDF files referenced by `\label{fig:seg-counterexample-plane-trajectories}` (`Figures/sseg_counterexample_plane_trajectory.pdf` and `Figures/iseg_counterexample_plane_trajectory.pdf`, `arxiv.tex:202-221`) are missing from the distributed source archive; the mathematical behavior illustrated by those plots (`(ρ, ν) = (2, 0)` and `(0, 2)` with `γ_k = \hat{γ}_k = (k + 25)^{-1/2}`) is formally proved for arbitrary shift `r > 0` (including `r = 25`) by `same_sample_unbounded_divergence_nonzero_mean_shift`, `iseg_converges_on_sseg_divergence_example_shift`, and `independent_sample_unbounded_divergence_generalized_variance_shift` in [`PlanarDivergence.lean`](Papers/arxiv_2608_06182/PlanarDivergence.lean). Section 5 (`Conclusion`, `arxiv.tex:2404-2417`) and `Acknowledgments` (`arxiv.tex:2420-2423`) contain informal discussion and acknowledgments without new formal claims.

## Source & Attribution

- **Title**: *On Same-Sample and Independent-Sample Stochastic Extragradient for Monotone Variational Inequalities*
- **Author(s)**: TaeHo Yoon, Nicolas Loizou
- **Copyright**: Copyright © 2026 TaeHo Yoon, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06182 (`arXiv:2608.06182v1`, pinned version `arXiv:2608.06182v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2608_06182.lean`](Papers/arxiv_2608_06182/): Top-level umbrella module exporting all 21 submodules.
- [`Setup.lean`](Papers/arxiv_2608_06182/Setup.lean): Minty/Stampacchia VIP equivalence, restricted and ball gap functions, discrete/integral averaging bounds, finite-sum mean operator, Lipschitz/monotonicity/unbiasedness/variance assumptions, `segIter`/`segExtrap` recursions, adaptedness, generalized variance bound from uniform Lipschitzness, first projection key bound, and joint non-vacuity witness `exists_joint_seg_witness`.
- [`WrongMeasureCounterexample.lean`](Papers/arxiv_2608_06182/WrongMeasureCounterexample.lean): Counterexample showing `G_D(E[x_k]) = 0` while `E[G_{B(0,D)}(x_k)] → ∞`, and an a.e.-null `[0, 1]` blowup sequence with `∫ → ∞`.
- [`SequenceLemma.lean`](Papers/arxiv_2608_06182/SequenceLemma.lean): Robbins–Siegmund and Ville-based almost-sure sequence bounds (with repaired boundary condition), conditional-expectation high-probability conversion, and martingale-difference `L²`/`L¹` bounds.
- [`PriorGapBounds.lean`](Papers/arxiv_2608_06182/PriorGapBounds.lean): Compact-domain `I-SEG` counterexample (`iseg_gap_compact_seven_eighths_counterexample`) and repaired sharp bounds (`iseg_weighted_restrictedGap_le`, `iseg_gap_compact_centered`, `iseg_gap_compact_general`).
- [`PriorGapBoundsConvex.lean`](Papers/arxiv_2608_06182/PriorGapBoundsConvex.lean): Closed-convex `I-SEG` counterexample (`iseg_gap_convex_closed_shifted_counterexample`) and repaired weighted/constant-step bounds (`iseg_gap_convex_closed_weighted`, `iseg_gap_convex_closed_centered`, `iseg_gap_convex_closed_general`).
- [`PriorGapBoundsFlipped.lean`](Papers/arxiv_2608_06182/PriorGapBoundsFlipped.lean) and [`PriorGapBoundsFlippedRepaired.lean`](Papers/arxiv_2608_06182/PriorGapBoundsFlippedRepaired.lean): Counterexamples to the literal flipped-measure `S-SEG` bound and repaired `O(1 / (L √(N + 1)))` constant-step bounds (`sseg_flipped_measure_constant_step`, `sseg_flipped_measure_repaired`).
- [`CompactGap.lean`](Papers/arxiv_2608_06182/CompactGap.lean): Self-contained compact-domain `S-SEG` restricted-gap convergence rate and constant/diminishing step-size corollaries.
- [`QuasiStrictLastIterate.lean`](Papers/arxiv_2608_06182/QuasiStrictLastIterate.lean): Almost-sure last-iterate convergence under quasi-strict monotonicity for `I-SEG` (compact domains) and `S-SEG` (general closed convex domains).
- [`NonLipschitzCounterexample.lean`](Papers/arxiv_2608_06182/NonLipschitzCounterexample.lean): 1D monotone VIP whose mean operator is `1`-Lipschitz while sample realizations fail Lipschitzness and trap `S-SEG` away from `x_* = 0` with positive probability.
- [`UnboundedRateHelpers.lean`](Papers/arxiv_2608_06182/UnboundedRateHelpers.lean), [`ISegUnboundedHighProb.lean`](Papers/arxiv_2608_06182/ISegUnboundedHighProb.lean), [`ISegUnboundedRate.lean`](Papers/arxiv_2608_06182/ISegUnboundedRate.lean), [`SSegUnboundedHighProb.lean`](Papers/arxiv_2608_06182/SSegUnboundedHighProb.lean), and [`SSegUnboundedRate.lean`](Papers/arxiv_2608_06182/SSegUnboundedRate.lean): Growth-control lemmas, conditional expected gap bounds, polynomial rate instantiations, and `(1 - δ - ρ)` high-probability bounds on general closed convex domains for both `I-SEG` and `S-SEG`.
- [`PlanarCounterexample.lean`](Papers/arxiv_2608_06182/PlanarCounterexample.lean), [`PlanarDivergence.lean`](Papers/arxiv_2608_06182/PlanarDivergence.lean), and [`PlanarTightness.lean`](Papers/arxiv_2608_06182/PlanarTightness.lean): Planar skew-rotation family `planarSampleOp ρ ν`, canonical Rademacher probability spaces `iidBitMeasure` / `iidBitPairMeasure`, almost-sure divergence of `S-SEG` (`(2, 0)`) and `I-SEG` (`(0, 2)`), convergence of `I-SEG` on `(2, 0)`, and `O(1 / √(N + 1))` tightness of high-probability unbounded-domain bounds.
- [`DSEGGapConvergence.lean`](Papers/arxiv_2608_06182/DSEGGapConvergence.lean) and [`DSEGLastIterate.lean`](Papers/arxiv_2608_06182/DSEGLastIterate.lean): `I-SEG` restricted-gap and almost-sure last-iterate convergence in `ℝ^d` (and separable Hilbert spaces) under double step-size (`DSEG`) schedules.
- [`PlanarDSEGDivergence.lean`](Papers/arxiv_2608_06182/PlanarDSEGDivergence.lean): Almost-sure divergence of `γ`-weighted ergodic `S-SEG` iterates under `DSEG` polynomial step sizes on the planar counterexample.

## Source-to-Lean Coverage

Every declaration below is in `namespace Papers.arxiv_2608_06182`.

| Source Item (`arxiv.tex`) | Module(s) | Lean Declaration(s) |
| :--- | :--- | :--- |
| VIP & finite-sum mean (`eqn:VIP`, `eqn:objective-F`, `L102-122`) | `Setup.lean` | `IsMintyVIPSol`, `isMintyVIPSol_iff_isVariationalInequalitySol`, `meanOperator` |
| `I-SEG` / `S-SEG` & gap (`eqn:I-SEG`, `eqn:S-SEG`, `eqn:gap-function`, `L172-229`) | `Setup.lean` | `segIter`, `segExtrap`, `ergodicAvg`, `weightedAvg`, `restrictedGap`, `ballGap` |
| Assumptions (`assumption:monotonicity`..`quasi-strict-monotone`, `L445-533`) | `Setup.lean` | `GameTheory.IsMonotoneOperatorOn`, `IsLipschitzOn`, `IsUniformLipschitzOn`, `IsUnbiasedOracle`, `HasBoundedVariance`, `HasGeneralizedVarianceBound`, `IsQuasiStrictlyMonotoneOn` |
| `proposition:uniform-lipschitzness-implies-variance-bound` (`L500-523`) | `Setup.lean` | `uniformLipschitzOn_implies_generalizedVarianceBound`, `uniformLipschitzOn_implies_boundedVariance_of_compact` |
| `proposition:I-SEG-gap-compact` (`L559-569`) [Case-1 repaired] | `PriorGapBounds.lean` | `iseg_gap_compact_seven_eighths_counterexample`, `iseg_gap_compact_centered`, `iseg_gap_compact_general` |
| `proposition:I-SEG-gap-convex-closed` + weighted remark (`L578-596`) [Case-1 repaired] | `PriorGapBoundsConvex.lean` | `iseg_gap_convex_closed_shifted_counterexample`, `iseg_gap_convex_closed_weighted`, `iseg_gap_convex_closed_centered`, `iseg_gap_convex_closed_general` |
| `proposition:S-SEG-gap-compact` (`L600-609`, proof `L797-869`) | `CompactGap.lean` | `sseg_gap_compact` |
| `corollary:S-SEG-compact-constant-step` (`L618-624`) | `CompactGap.lean` | `sseg_gap_compact_constant_step` |
| `corollary:S-SEG-compact-diminishing-step` (`L626-632`) | `CompactGap.lean` | `sseg_gap_compact_diminishing_step` |
| `proposition:S-SEG-flipped-measure` (`L636-645`) [Case-1 repaired] | `PriorGapBoundsFlipped.lean`, `PriorGapBoundsFlippedRepaired.lean` | `sseg_flipped_measure_noncentered_counterexample`, `sseg_flipped_measure_diminishing_counterexample`, `sseg_flipped_measure_constant_counterexample`, `sseg_flipped_measure_constant_step`, `sseg_flipped_measure_repaired` |
| `proposition:wrong-measure-convergence` + `[0, 1]` remark (`L658-670`, `L1728`) | `WrongMeasureCounterexample.lean` | `wrong_measure_convergence_example`, `tendsto_integral_closedBallGap_wrongMeasureSeq_atTop`, `exists_ae_tendsto_zero_integral_tendsto_atTop` |
| `proposition:I-SEG-almost-sure-strictly-monotone` (`L682-687`) | `QuasiStrictLastIterate.lean` | `iseg_almost_sure_quasi_strict_monotone_compact`, `iseg_almost_sure_quasi_strict_monotone_compact_euclidean` |
| `proposition:I-SEG-almost-sure-DSEG` / `eqn:DSEG` (`L691-711`) | `DSEGLastIterate.lean` | `iseg_almost_sure_dseg`, `iseg_almost_sure_dseg_euclidean`, `iseg_almost_sure_dseg_poly` |
| `lemma:first-key-bound` (`L758-793`) | `Setup.lean` | `seg_first_key_bound`, `segIter_first_key_bound` |
| `proposition:same-sample-nonlipschitz-realizations-positive-measure` (`L877-944`) | `NonLipschitzCounterexample.lean` | `same_sample_nonlipschitz_realizations_positive_measure` |
| `theorem:independent-sample-SEG-unbounded-domain-high-probability-bound` (`L966-990`, `L1172-1356`) | `ISegUnboundedHighProb.lean`, `ISegUnboundedRate.lean` | `iseg_unbounded_domain_high_prob_cond_exp_bound`, `iseg_unbounded_domain_high_prob_poly_rate` |
| `theorem:same-sample-SEG-unbounded-domain-high-probability-bound` (`L992-1010`, `L1359-1443`) | `SSegUnboundedHighProb.lean`, `SSegUnboundedRate.lean` | `sseg_unbounded_domain_high_prob_cond_exp_bound`, `sseg_unbounded_domain_high_prob_poly_rate` |
| `corollary:conditional-expectation-to-high-probability` (`L1012-1027`) | `SequenceLemma.lean`, `ISegUnboundedRate.lean`, `SSegUnboundedRate.lean` | `highProb_of_condExp_event_le`, `iseg_unbounded_domain_high_prob`, `sseg_unbounded_domain_high_prob` |
| `lemma:almost-sure-sequence-lemma` (`L1031-1062`) [Case-1 repaired part (ii)] | `SequenceLemma.lean` | `almostSureSequenceLemma_part1`, `almostSureSequenceLemma_integral_le`, `almostSureSequenceLemma_part2_le`, `almostSureSequenceLemma_part2_lt`, `almostSureSequenceLemma_part2_zero_counterexample` |
| `lemma:I-SEG-dist-to-sol-growth-control` (`L1066-1131`) | `ISegUnboundedHighProb.lean` | `iseg_dist_to_sol_growth_control` |
| `lemma:S-SEG-dist-to-sol-growth-control` (`L1133-1170`) | `SSegUnboundedHighProb.lean` | `sseg_dist_to_sol_growth_control` |
| `theorem:same-sample-unbounded-divergence-nonzero-mean` + remarks (`L1456-1467`, `L1483`, `L1533-1729`) | `PlanarDivergence.lean` | `same_sample_unbounded_divergence_nonzero_mean`, `same_sample_unbounded_divergence_nonzero_mean_shift`, `iseg_converges_on_sseg_divergence_example`, `iseg_converges_on_sseg_divergence_example_shift` |
| `theorem:independent-sample-unbounded-divergence-generalized-variance` + `r > 0` (`L1469-1483`, `L1733-1788`) | `PlanarDivergence.lean` | `independent_sample_unbounded_divergence_generalized_variance`, `independent_sample_unbounded_divergence_generalized_variance_shift` |
| `lemma:stochastic-vip-counterexample` (`L1489-1531`) | `PlanarCounterexample.lean` | `planarToComplex`, `rotJ`, `planarSampleOp`, `ssegFactor`, `isegFactor`, `planarToComplex_ssegStep`, `planarToComplex_isegStep` |
| `theorem:unbounded-gap-high-probability-tightness` (`L1797-1953`) | `PlanarTightness.lean` | `unbounded_gap_high_probability_tightness`, `sseg_unbounded_tightness_norm_converges`, `iseg_unbounded_tightness_norm_converges` |
| `proposition:independent-sample-DSEG-restricted-gap` / `eqn:independent-DSEG-gap-rate` (`L1963-2103`) | `DSEGGapConvergence.lean` | `iseg_dseg_restricted_gap`, `iseg_dseg_restricted_gap_poly`, `iseg_dseg_restricted_gap_euclidean`, `iseg_dseg_restricted_gap_poly_euclidean` |
| `theorem:S-SEG-almost-sure-strictly-monotone` (`L2127-2198`) | `QuasiStrictLastIterate.lean` | `sseg_almost_sure_quasi_strict_monotone`, `sseg_almost_sure_quasi_strict_monotone_euclidean` |
| `theorem:same-sample-DSEG-gamma-average-divergence` (`L2209-2401`) | `PlanarDSEGDivergence.lean` | `same_sample_dseg_gamma_average_divergence` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2608_06182'`
- `lake exe axioms --module 'Papers.arxiv_2608_06182'`

## Formalization Notes

This document records statement discrepancies and omitted hypotheses identified while formalizing TaeHo Yoon and Nicolas Loizou, *On Same-Sample and Independent-Sample Stochastic Extragradient for Monotone Variational Inequalities*, `arXiv:2608.06182v1` (`math.OC`, 2026-08-06; `arxiv.tex`). All counterexamples and repaired positive theorems listed below reside in `namespace Papers.arxiv_2608_06182` and are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine canonical carriers satisfying all standing assumptions.

### 1. Compact-Domain `I-SEG` Gap Bound (`proposition:I-SEG-gap-compact`)

- **Source location**: `arxiv.tex:559-569` (citing Juditsky, Nemirovski, and Tauvel 2011, Corollary 1).
- **Statement discrepancy**:
  The non-dominant leading term `7 L D^2 / (8(N+1))` requires the initial iterate `x_0` to satisfy the centering radius bound `∀ u ∈ \mathcal{X},\, \|u - x_0\| ≤ D / 2` (for instance, when `\mathcal{X}` is a closed Euclidean ball centered at `x_0`). For an arbitrary initial point `x_0 ∈ \mathcal{X}`, `\|u - x_0\|` can be as large as `D = \mathrm{diam}(\mathcal{X})`, replacing the `7 / 8` coefficient by `7 / 4` (giving `7 L D^2 / (4(N+1))`). (Note that `assumption:bounded-variance` at `arxiv.tex:476` assumes `0 < σ`, so `0 < M^2 + 2σ^2` holds automatically under the standing assumption.)
- **Formal counterexample ([`PriorGapBounds.lean`](Papers/arxiv_2608_06182/PriorGapBounds.lean))**:
  - `iseg_gap_compact_seven_eighths_counterexample`: `X = [0, 1]`, `x_0 = 1`, `N = 3999999`, `L = 1`, `M = 0`, `σ = \sqrt{3}/16000 > 0`, and constant operator `F(x) = \sqrt{3}/100000`, where the expected restricted gap exceeds `\max\{7 L D^2 / (8(N+1)),\, 7 D \sqrt{(M^2 + 2σ^2)/(6(N+1))}\}`.
- **Repaired positive theorems ([`PriorGapBounds.lean`](Papers/arxiv_2608_06182/PriorGapBounds.lean))**:
  - `iseg_gap_compact_centered`: retains `7 / 8` under `0 < M^2 + 2σ^2` and `∀ u ∈ X, ‖u - x0‖ ≤ D / 2`.
  - `iseg_gap_compact_general`: holds for arbitrary `x0 ∈ X` under `0 < M^2 + 2σ^2` with `7 / 4`.
  - `iseg_gap_compact_shared_bound` and `iseg_weighted_restrictedGap_le`: parameterized radius/weighted-average forms.

### 2. Closed-Convex `I-SEG` Ball-Gap Bound (`proposition:I-SEG-gap-convex-closed`)

- **Source location**: `arxiv.tex:578-586` and weighted-average remark at `arxiv.tex:591-596` (citing Gidel et al. 2019, Theorem' 3).
- **Statement discrepancy**:
  The literal statement takes an arbitrary reference center `y` without tying `y` to the initial iterate `x_0` (nor requiring `(\mathcal{X} \cap B(y, D))` to be nonempty). When `y ≠ x_0`, `\|u - x_0\|` over `u ∈ \mathcal{X} \cap B(y, D)` is only bounded by `D + \|x_0 - y\|` (up to `2D` when `x_0 ∈ \mathcal{X} \cap B(y, D)`), rather than `D`. (Positivity `0 < γ_c` is written explicitly in the Lean constant-step bounds, matching the tacit positivity of step sizes in `D^2 / (γ(N+1))`.)
- **Formal counterexample ([`PriorGapBoundsConvex.lean`](Papers/arxiv_2608_06182/PriorGapBoundsConvex.lean))**:
  - `iseg_gap_convex_closed_shifted_counterexample`: `X = [-1, ∞)`, `F(x) = 2`, `y = 0`, `D = 1`, `x_0 = 1 ∈ X \cap B(y, D)`, `N = 1`, `L = 1`, `σ = 1/10`, `γ = 1/(2\sqrt{3}) > 0`, where the expected ball gap `4 - \sqrt{3}` strictly exceeds `\sqrt{3} + 7/(400\sqrt{3})`.
- **Repaired positive theorems ([`PriorGapBoundsConvex.lean`](Papers/arxiv_2608_06182/PriorGapBoundsConvex.lean))**:
  - `iseg_gap_convex_closed_centered`: exact bound `D^2 / (γ_c(N+1)) + 7γ_c σ^2 / 2` when `y = x_0`, `0 < D`, and `0 < γ_c ≤ 1/(2\sqrt{3}L)`.
  - `iseg_gap_convex_closed_general`: bound `4D^2 / (γ_c(N+1)) + 7γ_c σ^2 / 2` when `x_0 ∈ X \cap B(y, D)` and `0 < γ_c ≤ 1/(2\sqrt{3}L)`.
  - `iseg_gap_convex_closed_weighted` and `iseg_gap_convex_closed_weighted_radius`: weighted-average forms (`arxiv.tex:591-596`) with explicit positivity of `\sum_{k=0}^N γ_k`.

### 3. Flipped-Measure `S-SEG` Bound (`proposition:S-SEG-flipped-measure`)

- **Source location**: `arxiv.tex:636-645` (citing Mishchenko et al. 2020, Theorem 3).
- **Statement discrepancy**:
  1. **Omitted centering & distance terms**: The bound leaves `y` unlinked to `x_0` (missing `\|u - x_0\| ≤ R_0`) and omits `x_*`-distance dependence `\|u - x_*\| ≤ R_*` and `\|x_0 - x_*\|` (relevant even when `σ_* = 0`).
  2. **Omitted step-size constant**: The asymptotic step-size specification `γ_k = \hat{γ}_k = \mathcal{O}(1/(\sqrt{k} L))` is written with no explicit upper bound; literal `γ_k = 1/(L\sqrt{k+1})` or `γ_c = 1/(L\sqrt{N+1})` fails on the planar skew-rotation operator with `(ρ, ν) = (2, 0)` (where Lipschitzness only permits `γ_c ≤ 1/(9L)` or similar small constant factors), and the numerical prefactors on `L^2 D^2` and `σ_*^2` must reflect the `S-SEG` constant-step bound.
- **Formal counterexamples ([`PriorGapBoundsFlipped.lean`](Papers/arxiv_2608_06182/PriorGapBoundsFlipped.lean))**:
  - `sseg_flipped_measure_noncentered_counterexample`: 1D problem `X = [0, ∞)` with `y = 0`, `D = 1`, `x_0 = 10`, showing failure at `N = 1`.
  - `sseg_flipped_measure_diminishing_counterexample`: planar `planarSampleOp 2 0` on `X = ℝ^2` with `y = x_0 = (1, 0)`, `D = 1`, `σ_* = 0`, `N = 49`, `γ_k = 1/(L\sqrt{k+1})`.
  - `sseg_flipped_measure_constant_counterexample`: planar `planarSampleOp 2 0` on `X = ℝ^2` with `y = x_0 = (10, 0)`, `D = 1`, `σ_* = 0`, `N = 179`, `γ_c = 1/(L\sqrt{N+1}) = 1/30`.
- **Repaired positive theorems ([`PriorGapBoundsFlippedRepaired.lean`](Papers/arxiv_2608_06182/PriorGapBoundsFlippedRepaired.lean))**:
  - `sseg_flipped_measure_constant_step`: general constant-step bound for `0 < γ_c ≤ 1/(9L)` tracking `R_0`, `R_*`, `\|x_0 - x_*\|`, `σ_*^2`, and `M_2`.
  - `sseg_flipped_measure_repaired`: centered (`y = x_0`) `O(1/(L\sqrt{N+1}))` bound at `γ_c = 1/(9 L \sqrt{N+1})`.

### 4. Almost-Sure Sequence Lemma Strict Inequality Boundary (`lemma:almost-sure-sequence-lemma`(ii))

- **Source location**: `arxiv.tex:1039` (and proof at `arxiv.tex:1053-1061`).
- **Statement discrepancy**: Part (ii) asserts `\sup_k a_k < R_δ := (a_0 + C) e^D / δ` with probability at least `1 - δ` for all nonnegative sequences `a_k` with fixed `a_0 ≥ 0` and deterministic summable `c_k, d_k ≥ 0`. However, when `a_0 = 0` and `c_k \equiv 0` (hence `C = 0`), one has `a_k \equiv 0` and `R_δ = 0`, so `\sup_k a_k = 0 = R_δ`, falsifying the strict inequality `<` (`0 < 0` fails with probability `1`).
- **Formal counterexample ([`SequenceLemma.lean`](Papers/arxiv_2608_06182/SequenceLemma.lean))**:
  - `almostSureSequenceLemma_part2_zero_counterexample`: uniform coin space on `Bool` with `a ≡ 0`, `c ≡ 0`, `d ≡ 0`, `a0 = 0`, `δ = 1 / 2`, where every hypothesis holds yet `R_δ = 0` and the strict-inequality event is empty (`μ.real · = 0 < 1 - δ`).
- **Repaired positive theorems ([`SequenceLemma.lean`](Papers/arxiv_2608_06182/SequenceLemma.lean))**:
  - `almostSureSequenceLemma_part2_le` and `almostSureSequenceLemma_part2_set_le`: prove the non-strict inequality `∀ k, a k ω ≤ R_δ` for all `0 ≤ a_0` and `0 < δ` (holding with probability `1` when `a_0 + C = 0`).
  - `almostSureSequenceLemma_part2_lt`: proves the strict inequality `∀ k, a k ω < R_δ` under the added positivity hypothesis `0 < a_0 + \sum_{j=0}^∞ c_j`.

### 5. Minor Proof-Display Typo in `I-SEG` High-Probability Theorem Proof

- **Source location**: `arxiv.tex:1352` (proof of `theorem:independent-sample-SEG-unbounded-domain-high-probability-bound`).
- **Note**: The final display in the proof (`arxiv.tex:1346-1354`) omits the `1 / (N + 1)` normalization factor in front of `\sum_{k=0}^N γ_k`, whereas the theorem statement itself (`arxiv.tex:986`) includes `1 / (N + 1)` correctly. The Lean proof of `iseg_unbounded_domain_high_prob_cond_exp_bound` in [`ISegUnboundedHighProb.lean`](Papers/arxiv_2608_06182/ISegUnboundedHighProb.lean) establishes the exact stated theorem at `arxiv.tex:980-988`.
