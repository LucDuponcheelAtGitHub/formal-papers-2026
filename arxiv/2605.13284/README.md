# Formalization of *Learning Perturbations to Extrapolate Your LLM* (`arXiv:2605.13284v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li, Yunxiao Chen, and Chengchun Shi,
*Learning Perturbations to Extrapolate Your LLM* (`arXiv:2605.13284v1`), placed inside
`namespace Papers.«arxiv-2605.13284»` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All compiled algorithms, model definitions, Fisher consistency propositions, and
identifiable/over-parameterized asymptotic theorems in
`arxiv/arxiv_main.tex` are formalized on normalized conditional and
latent probability models with active `HasPerturbedDGP` non-vacuity witnesses. The unguarded
over-parameterized statements (`lem: unique_iden` (i)–(ii), `thm: consistency_2_rate`, and
`thm: normality_2`) and unguarded regularity assumptions (`ass: smooth_J`, `ass: reg_psi`, and
`ass: smooth`) admit explicit Case-1 counterexamples under their unamended hypotheses and are
formalized with sharp repaired hypotheses together with verified counterexamples; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Learning Perturbations to Extrapolate Your LLM*
- **Author(s)**: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li, Yunxiao Chen, Chengchun Shi
- **Copyright**: Copyright © 2026 Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li, Yunxiao Chen, Chengchun Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13284 (`arXiv:2605.13284v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

* [`Papers/arxiv-2605.13284.lean`](Papers/arxiv_2605_13284/): Umbrella module importing all seventeen
  leaves.
* [`Model.lean`](Papers/arxiv_2605_13284/Model.lean): Normalized continuous perturbation model `ContinuousPerturbModel`
  (unit-integral `baseCondDensity`, unit-integral `latentDensity`, conditional generator
  `synthToken`), observation record `PerturbTrainingObs` with auxiliary noise `tildeNoise` and
  candidate-parameter synthetic draw `synthObsToken`, stop-gradient training/inference objectives
  (`alg:enpretrain_pro`, `alg:enpretrain_pro_inference`, `sec:method`), estimating equations
  `sampleScoreDiff` and `empiricalEstimatingEq`, exact corpus gradient identities
  `∇_{γ'} ℒ_n(γ, γ')|_{γ'=γ} = n • Ψ_n(γ)`, population objects (`popGrad`, `popHessian`,
  `stationarySet`), and `AssCompact`.
* [`FisherConsistency.lean`](Papers/arxiv_2605_13284/FisherConsistency.lean): Two-stage conditional DGP `HasPerturbedDGP`,
  `fisher_consistency` (`prop: fisher_consistency`), `fisher_consistency_set` /
  `fisher_consistency_set_of_dgp` (`prop: fisher_consistency_2`), and active 1D Gaussian-location
  witness `exists_fisher_consistency_witness` with non-constant `sampleScoreDiff` and `popGrad`.
* [`UniformConvergence.lean`](Papers/arxiv_2605_13284/UniformConvergence.lean): Integral Taylor identity
  `sub_eq_integral_fderiv_smul`, continuity under dominated expectation, and Newey–McFadden uniform
  law of large numbers on compact parameter sets (`ulln_tendstoInMeasure_banach`,
  `ulln_tendstoInMeasure_euclidean_fin`, `ulln_tendstoInMeasure_clm_fin`).
* [`EmpiricalProcessBounds.lean`](Papers/arxiv_2605_13284/EmpiricalProcessBounds.lean) and
  [`StochasticEquicontinuity.lean`](Papers/arxiv_2605_13284/StochasticEquicontinuity.lean): Empirical process maximal bounds,
  Dudley `L²`-chaining tightness (`empiricalProcess_sup_tight`), and stochastic equicontinuity in
  probability (`empiricalProcess_equicontinuous_in_prob`).
* [`IdentifiableAsymptotics.lean`](Papers/arxiv_2605_13284/IdentifiableAsymptotics.lean) and
  [`IdentifiableWitness.lean`](Papers/arxiv_2605_13284/IdentifiableWitness.lean): Assumptions `AssIdentify`, repaired
  `AssRegPsi`, `AssFiniVar`, repaired `AssSmooth`, consistency `consistency_identifiable`
  (`thm: consistency`), asymptotic normality `asymptotic_normality_identifiable` and
  `asymptotic_normality_identifiable_of_fast_opt` (`thm: normality`), and active normalized 2D
  witness `exists_identifiable_asymptotics_witness` satisfying `HasPerturbedDGP`.
* [`OverparametrizedConsistency.lean`](Papers/arxiv_2605_13284/OverparametrizedConsistency.lean): Repaired `AssSmoothJ`,
  `AssHessian`, `AssVariance`, set consistency `overparametrized_consistency` (`thm: consistency_2`),
  bridges `dist_convexProj_eq_paramSetDist` and `measurable_convexProj` for canonical
  `Optimization.convexProj`, and repaired uniqueness/distance results
  `unique_identifiable_component_part1`, `subsingleton_proj_stationarySet`,
  `existsUnique_proj_stationarySet`, `unique_identifiable_component_part2`, and
  `unique_identifiable_component_part2_of_rel_interior` (`lem: unique_iden`).
* [`OverparametrizedRate.lean`](Papers/arxiv_2605_13284/OverparametrizedRate.lean): Tubular neighborhood Taylor expansion
  and repaired convergence rate `overparametrized_convergence_rate` /
  `overparametrized_convergence_rate_of_tendsto_norm` (`thm: consistency_2_rate`).
* [`OverparametrizedNormality.lean`](Papers/arxiv_2605_13284/OverparametrizedNormality.lean): Repaired over-parameterized
  Bahadur expansion and asymptotic normality `overparametrized_asymptotic_normality`,
  `overparametrized_asymptotic_normality_of_score_invariant`, and
  `overparametrized_asymptotic_normality_of_fast_opt` (`thm: normality_2`).
* [`OverparametrizedWitness.lean`](Papers/arxiv_2605_13284/OverparametrizedWitness.lean): Active normalized 2D
  over-parameterized witness `exists_overparametrized_asymptotics_witness` (`d = 2, p = 2, r₀ = 1`,
  `HasPerturbedDGP` across `Γ*`, `g* = ![1] ≠ 0`, `rank H = 1`, `Σ̃ = !![2]`).
* [`ErrataModels.lean`](Papers/arxiv_2605_13284/ErrataModels.lean) and [`GaussianModel.lean`](Papers/arxiv_2605_13284/GaussianModel.lean): Shared
  smooth bump / 2D linear helpers and normalized product-Gaussian `HasPerturbedDGP` builders.
* [`Errata.lean`](Papers/arxiv_2605_13284/Errata.lean), [`RateErratum.lean`](Papers/arxiv_2605_13284/RateErratum.lean),
  [`NormalityErratum.lean`](Papers/arxiv_2605_13284/NormalityErratum.lean), and [`EnvelopeErrata.lean`](Papers/arxiv_2605_13284/EnvelopeErrata.lean):
  Compiling normalized-DGP counterexamples `erratum_lemma1_part1_counterexample`,
  `erratum_lemma1_part2_counterexample`, `erratum_lemma1_part2_boundary_impossibility`,
  `erratum_rate_counterexample`, `erratum_normality_counterexample`, and
  `erratum_regularity_envelope_counterexample`.

## Source Correspondence

| Source label (`arxiv_main.tex:line`) | Formalization (`Papers.«arxiv-2605.13284».*`) | Notes |
| :--- | :--- | :--- |
| `sec:method` (324–438), `alg:enpretrain_pro` (359–388) | `ContinuousPerturbModel`, `PerturbTrainingObs`, `perturbedPrefix`, `synthObsToken`, `sampleLogLikWithDebiasAt`, `sampleLogLikWithDebias`, `corpusObjectiveWithDebiasAt`, `corpusObjectiveWithDebias`, `corpusObjectiveWithDebias_false_eq`, `gradVec_corpusObjectiveWithDebiasAt_true` | Normalized model, debias flag, candidate-`γ` synthetic token, corpus objective |
| `alg:enpretrain_pro_inference` (391–411) | `inferenceStepDensity`, `appendTokenEmb` | Autoregressive perturbation inference |
| `sec:theory` (457–480), `eqn: def_psi` (1215), `eqn: def_estimate_eqn` (1231) | `sampleLogLikDiffAt`, `sampleLogLikDiff`, `popObjective`, `scoreFn`, `sampleScoreDiff`, `empiricalEstimatingEq`, `popGrad`, `popHessian`, `stationarySet`, `paramSetDist` | Estimating equation and stationary set |
| `subsec: additional_expla_method` (1235–1238) | `gradVec_sampleLogLikDiffAt_eq_sampleScoreDiff`, `gradVec_corpusObjectiveAt_eq_nsmul_empiricalEstimatingEq` | Exact `n • Ψ_n` scaling noted in [Formalization Notes](#formalization-notes) §6 |
| `ass: compact` (487–490) | `AssCompact` | Compact `Γ`, `Γ* ⊆ interior Γ` |
| `ass: smooth_J` (493–499) | `AssSmoothJ`; counterexample `erratum_regularity_envelope_counterexample` | Repaired with measurability and `D`/`D'` envelopes ([Formalization Notes](#formalization-notes) §5) |
| `thm: consistency_2` (525–530, 1616–1636) | `overparametrized_consistency`; witness `exists_overparametrized_asymptotics_witness` | `d(γ̂_n, Γ*) →p 0` under repaired `AssSmoothJ` ([Formalization Notes](#formalization-notes) §5) |
| `ass: Hessian` (538–544) | `AssHessian` | Closed convex `Γ*`, constant rank, `Qᵀ H Q < 0` |
| `lem: unique_iden` (i)–(ii) (1414–1457) | `unique_identifiable_component_part1`, `unique_identifiable_component_part2`, `unique_identifiable_component_part2_of_rel_interior` via `Optimization.convexProj`; counterexamples in `Errata.lean` | Repaired ([Formalization Notes](#formalization-notes) §§1–2) |
| `thm: consistency_2_rate` (553–558, 1644–1711) | `overparametrized_convergence_rate`, `overparametrized_convergence_rate_of_tendsto_norm`; counterexample `erratum_rate_counterexample`; witness `exists_overparametrized_asymptotics_witness` | Repaired ([Formalization Notes](#formalization-notes) §3) |
| `ass: variance` (1267–1273) | `AssVariance` | Positive definite `Qᵀ Σ(γ*) Q = Σ̃` |
| `prop: fisher_consistency_2` (1277–1281, 1465–1468) | `fisher_consistency_set`, `fisher_consistency_set_of_dgp` | Unbiasedness on `Γ*` |
| `thm: normality_2` (1288–1298, 1717–1804) | `overparametrized_asymptotic_normality`, `overparametrized_asymptotic_normality_of_score_invariant`, `overparametrized_asymptotic_normality_of_fast_opt`; counterexample `erratum_normality_counterexample`; witness `exists_overparametrized_asymptotics_witness` | Repaired ([Formalization Notes](#formalization-notes) §4) |
| `ass: identify` (1330–1332) | `AssIdentify` | Unique zero `γ₀ ∈ Γ` of `∇J` |
| `ass: reg_psi` (1335–1341) | `AssRegPsi`; counterexample `erratum_regularity_envelope_counterexample` | Repaired with measurability and integrable envelope `D` ([Formalization Notes](#formalization-notes) §5) |
| `ass: fini_var` (1345–1347) | `AssFiniVar` | `L²` score and positive definite `Σ(γ₀)` |
| `ass: smooth` (1352–1358) | `AssSmooth`; counterexample `erratum_regularity_envelope_counterexample` | Repaired with measurability and integrable envelope `D'` ([Formalization Notes](#formalization-notes) §5) |
| `prop: fisher_consistency` (1376–1378, 1473–1501) | `HasPerturbedDGP`, `fisher_consistency`, `exists_fisher_consistency_witness` | Unbiasedness at `γ₀` |
| `thm: consistency` (1382–1385, 1506–1544) | `consistency_identifiable`, `consistency_identifiable_of_tendsto_norm`; witness `exists_identifiable_asymptotics_witness` | `γ̂_n →p γ₀` under repaired `AssRegPsi` ([Formalization Notes](#formalization-notes) §5) |
| `thm: normality` (1389–1398, 1550–1609) | `asymptotic_normality_identifiable`, `asymptotic_normality_identifiable_of_fast_opt`; witness `exists_identifiable_asymptotics_witness` | Bahadur expansion and `𝒩(0, V₀⁻¹ Σ(γ₀) V₀⁻¹ᵀ)` limit under repaired `AssSmooth` ([Formalization Notes](#formalization-notes) §5) |

## Formalization Notes

* **Statement Discrepancies**: See [Formalization Notes](#formalization-notes) for Case 1 discrepancies in
  `lem: unique_iden` (i)–(ii), `thm: consistency_2_rate`, `thm: normality_2`, and the unguarded
  regularity/envelope assumptions (`ass: reg_psi`, `ass: smooth`, `ass: smooth_J`), the `n`-factor
  note in Appendix B.1, and pointers to the six compiling counterexample and obstruction theorems.
* **Empirical Sections**: Sections 4 (`sec:experiments`: synthetic bigram simulations and
  WikiText-2/out-of-domain LLM benchmarks), Appendix A (`appsec:numerical`), and Appendix D
  (`appsec:sim_details`, `appsec:real_details`) report empirical evaluations, figures, and
  hyperparameter tables rather than mathematical claims.

This document records statement discrepancies encountered while formalizing Zetai Cen, Chenfei Gu,
Jin Zhu, Ting Li, Yunxiao Chen, and Chengchun Shi, *Learning Perturbations to Extrapolate Your LLM*
(`arXiv:2605.13284v1`, compiled source `arxiv/arxiv_main.tex`),
together with verified Lean 4 counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and sharp repaired theorems in `namespace Papers.«arxiv-2605.13284»`.

### Summary

Seven Case 1 discrepancies appear across `arXiv:2605.13284v1` — Lemma 1 (`lem: unique_iden`) parts
(i) and (ii), Theorem 2 (`thm: consistency_2_rate`), Theorem 3 (`thm: normality_2`), and the three
unguarded regularity assumptions (`ass: smooth_J`, `ass: reg_psi`, `ass: smooth`, where uniform
integrable/`L²` dominating envelopes and measurability in the observation `X_{≤L}` were omitted) —
and one gradient identity in Appendix B.1 (`arxiv_main.tex:1238`) drops a factor of `n`. All
unguarded statements admit explicit normalized product-Gaussian counterexamples satisfying
`HasPerturbedDGP` and every stated assumption of `arxiv_main.tex`, alongside sharp repaired theorems
proved in full.

---

### 1. Lemma 1(i) (`lem: unique_iden`, `arxiv_main.tex:1417, 1432`)

* **Compiled claim**: Under Assumption `ass: Hessian` (`arxiv_main.tex:538-544`) — `Γ*` closed and
  convex, `H(γ*)` exists, is continuous, and has constant rank on `Γ*`, and `H* = Qᵀ H(γ*) Q` is
  strictly negative definite for an orthonormal-column matrix `Q` (`Qᵀ Q = I`) — the projected set
  `Qᵀ Γ* = {Qᵀ γ* : γ* ∈ Γ*}` is a singleton. Its proof (`arxiv_main.tex:1432`) writes
  `Qᵀ H(γ*) = H* Qᵀ` ("by a straightforward argument using singular value decomposition").
* **Discrepancy**: Even when `H(γ*)` is symmetric, rank-constant, and `Qᵀ H(γ*) Q` is strictly
  negative definite, `Qᵀ H(γ*) = H* Qᵀ` fails unless `range Q` is invariant under `H(γ*)` —
  equivalently, `(I - Q Qᵀ) H(γ*) = 0` on `Γ*` (when `H(γ*)` is symmetric, this gives
  `Qᵀ H(γ*) = Qᵀ H(γ*) Q Qᵀ = H* Qᵀ`). Without eigenspace alignment, cross-terms between
  `range Q` and `ker Qᵀ` prevent `H(γ*) (γ₂* - γ₁*) = 0` from forcing `Qᵀ (γ₂* - γ₁*) = 0`.
* **Verified counterexample (`Papers.«arxiv-2605.13284».erratum_lemma1_part1_counterexample`,
  `Errata.lean`)**: Realizes a normalized product-Gaussian `ContinuousPerturbModel`
  (`d = 2, L = 2, K = 1, r = 1`, unit-integral densities wrt Lebesgue volume) on `ℝ²` (`r₀ = 1`)
  and i.i.d. observation process `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across all
  of `Γ* = {γ : γ₀ = γ₁ ∧ |γ₀| ≤ 1} ⊆ interior Γ`, with `Γ = [-2, 2]²`, `Γ₀ = Metric.ball 0 4`,
  `Q = [1, 0]ᵀ`, and constant symmetric Hessian `H(γ*) = !![-1, 1; 1, -1]` of rank `1` satisfying
  `Qᵀ H(γ*) Q = !![-1]` (negative definite). Every condition of `AssCompact`, `AssSmoothJ`,
  `AssHessian`, and Hessian symmetry holds, yet `(I - Q Qᵀ) H(γ*) ≠ 0`,
  `Qᵀ H(γ*) ≠ (Qᵀ H(γ*) Q) Qᵀ`, and `Qᵀ Γ*` contains both `![0]` and `![1]`.
* **Sharp repair (`OverparametrizedConsistency.lean`)**: Proved in
  `unique_identifiable_component_part1`, `subsingleton_proj_stationarySet`, and
  `existsUnique_proj_stationarySet` under the additional hypotheses `hsymm` (`(hessMat M μ γ*).IsSymm`)
  and `halign` (`(1 - Q * Qᵀ) * hessMat M μ γ* = 0`) for `γ* ∈ Γ*`.

---

### 2. Lemma 1(ii) (`lem: unique_iden`, `arxiv_main.tex:1418-1424, 1448-1456`)

* **Compiled claim**: For every `γ ∈ Γ`, denoting the Euclidean projection onto `Γ*` by
  `Π_{Γ*}(γ) := argmin_{γ* ∈ Γ*} ‖γ - γ*‖` (`Optimization.convexProj Γ* γ`), one has
  `d(γ, Γ*) = ‖Qᵀ (γ - Π_{Γ*}(γ))‖`.
* **Discrepancy**: In the over-parameterized regime `r₀ < p`, the orthogonal projection onto `Γ*`
  only satisfies `γ - Π_{Γ*}(γ) ∈ range Q` if `Π_{Γ*}(γ)` has no active boundary obstruction in
  directions of `ker Qᵀ`. Whenever `γ` steps away from an extreme point of `Γ*` along `ker Qᵀ`,
  `Qᵀ (γ - Π_{Γ*}(γ)) = 0` whereas `d(γ, Γ*) > 0`. This holds even when `H(γ*)` is symmetric and
  aligned, `H*` is constant, and `Qᵀ Γ*` is a singleton.
* **Verified counterexample (`Papers.«arxiv-2605.13284».erratum_lemma1_part2_counterexample`,
  `Errata.lean`)**: Realizes a normalized product-Gaussian `ContinuousPerturbModel`
  (`d = 2, L = 2, K = 1, r = 1`) on `ℝ²` (`r₀ = 1`) and i.i.d. `(gpmP 2, gpmZ 2, gpmMu 2)`
  satisfying `HasPerturbedDGP` across all of `Γ* = {0} × [-1, 1] ⊆ interior Γ`, with `Γ = [-2, 2]²`,
  `Γ₀ = Metric.ball 0 4`, `Q = [1, 0]ᵀ`, `H(γ*) = !![-1, 0; 0, 0]`, full `AssCompact`, `AssSmoothJ`,
  `AssHessian`, symmetry, alignment `(I - Q Qᵀ) H(γ*) = 0`, constant `H* = !![-1]`, and singleton
  `Qᵀ Γ* = {![0]}`. At `γ = (0, 2) ∈ Γ`, the unique nearest point in `Γ*` is `γ* = (0, 1)`, giving
  `d(γ, Γ*) = 1 ≠ 0 = ‖Qᵀ (γ - γ*)‖`.
* **Universal obstruction (`Papers.«arxiv-2605.13284».erratum_lemma1_part2_boundary_impossibility`,
  `Errata.lean`)**: Whenever `r₀ < p`, `Γ` is compact, `Γ*` is nonempty, closed, and contained in
  `interior Γ`, and `Qᵀ Γ*` is a singleton, there always exist `γ ∈ Γ` and a nearest point
  `γ* ∈ Γ*` satisfying `‖Qᵀ (γ - γ*)‖ < d(γ, Γ*)`.
* **Sharp repair (`OverparametrizedConsistency.lean`)**:
  - `unique_identifiable_component_part2`: proves `d(γ, Γ*) = ‖Qᵀ (γ - Optimization.convexProj Γ* γ)‖`
    assuming `Qᵀ Q = I` and `γ - Optimization.convexProj Γ* γ ∈ range Q`.
  - `unique_identifiable_component_part2_of_rel_interior`: derives both
    `γ - Optimization.convexProj Γ* γ ∈ range Q` and
    `d(γ, Γ*) = ‖Qᵀ (γ - Optimization.convexProj Γ* γ)‖` whenever `Optimization.convexProj Γ* γ`
    lies in the relative interior of `Γ*` within its `Qᵀ`-fiber
    (`∃ δ > 0, ∀ v ∈ ker Qᵀ, ‖v‖ < δ → Optimization.convexProj Γ* γ + v ∈ Γ*`).

---

### 3. Theorem 2 (`thm: consistency_2_rate`, `arxiv_main.tex:553-558, 1644-1711`)

* **Compiled claim**: Under Assumptions `ass: compact`–`ass: Hessian`,
  `d(γ̂_n, Γ*) = O_P(n⁻¹/² + ‖Ψ_n(γ̂_n)‖)`.
* **Discrepancy**: The proof (`arxiv_main.tex:1690-1709`) relies on Lemma 1(i)–(ii)
  (`Qᵀ H(Π_{Γ*}(γ̂_n)) = H* Qᵀ` and `‖γ̂_n - Π_{Γ*}(γ̂_n)‖ = ‖Qᵀ (γ̂_n - Π_{Γ*}(γ̂_n))‖ = d(γ̂_n, Γ*)`)
  and assumes a uniform invertibility constant `c_{H*}` across `γ* ∈ Γ*`. Without the eigenspace
  alignment condition from Lemma 1(i) and the range condition
  `γ̂_n - Optimization.convexProj Γ* γ̂_n ∈ range Q` w.p.a.1 from Lemma 1(ii), exact solutions
  `Ψ_n(γ̂_n) = 0` lying off `Γ*` in flat `ker Qᵀ` directions can converge arbitrarily slowly (e.g.
  `n⁻¹/⁸` rather than `n⁻¹/²`).
* **Verified counterexample (`Papers.«arxiv-2605.13284».erratum_rate_counterexample`,
  `RateErratum.lean`)**: Realizes a normalized product-Gaussian `ContinuousPerturbModel`
  (`d = 2, L = 2, K = 1, r = 1`) on `ℝ²` (`r₀ = 1`) and i.i.d. observations
  `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across all of `Γ*`, `AssCompact`,
  `AssSmoothJ`, `AssHessian`, Hessian symmetry, alignment `(I - Q Qᵀ) H(γ*) = 0`, and constant
  `H* = !![-1]`, together with a measurable consistent estimator `γ̂_n ∈ Γ` satisfying
  `d(γ̂_n, Γ*) →p 0`, `‖Ψ_n(γ̂_n)‖ →p 0`, and `P(Ψ_n(γ̂_n) ≠ 0) → 0`, yet for all `n ≥ 4`,
  `P(Ψ_n(γ̂_n) = 0 ∧ √n d(γ̂_n, Γ*) ≥ c n^(3/8)) ≥ η > 0`, directly refuting
  `d(γ̂_n, Γ*) = O_P(n⁻¹/² + ‖Ψ_n(γ̂_n)‖)`.
* **Sharp repair (`OverparametrizedRate.lean`)**:
  `overparametrized_convergence_rate` and `overparametrized_convergence_rate_of_tendsto_norm` prove
  `d(γ̂_n, Γ*) = O_P(n⁻¹/² + ‖Ψ_n(γ̂_n)‖)` assuming `hsymm`, `halign`, `hconstH`
  (`Qᵀ H(γ*) Q = H*` constant on `Γ*`, which together with `halign` implies uniform coercivity),
  and `hproj_range` (`P(γ̂_n - Optimization.convexProj Γ* γ̂_n ∉ range Q) → 0`, which follows from
  relative-interior stability via `tendsto_proj_diff_notMem_range_of_rel_interior`).

---

### 4. Theorem 3 (`thm: normality_2`, `arxiv_main.tex:1288-1298, 1717-1804`)

* **Compiled claim**: Under Assumptions `ass: compact`–`ass: variance`,
  `√n Qᵀ (γ̂ - g*) = Z_{Γ*} + O_P(√n ‖Ψ(γ̂)‖) + o_P(1)` where
  `Z_{Γ*} ~ 𝒩(0, (H*)⁻¹ Σ̃ (H*)⁻¹ᵀ)`.
* **Discrepancy (a) — Dimensional notation**: Line 1291 writes `√n Qᵀ (γ̂ - g*)`, although `γ̂ ∈ ℝ^p`,
  `Qᵀ ∈ ℝ^{r₀ × p}`, and `g* ∈ ℝ^{r₀}`. As shown in the proof (`arxiv_main.tex:1720, 1729`), the
  intended quantity is `√n (Qᵀ γ̂ - g*)`.
* **Discrepancy (b) — Unstabilized projection `Π_{Γ*}(γ̂_n)` along `Γ*`**: Even when `AssCompact`,
  `AssSmoothJ`, `AssHessian`, `AssVariance`, symmetry, alignment, constant `H*`, constant `g*`,
  `γ̂_n - Optimization.convexProj Γ* γ̂_n ∈ range Q` everywhere, `d(γ̂_n, Γ*) = O_P(n⁻¹/²)`, and
  `√n ‖Ψ_n(γ̂_n)‖ →p 0` all hold, the proof (`arxiv_main.tex:1754-1802`) partitions `Γ*` into
  finitely many `δ`-balls `B_1, …, B_m` and passes to a subsequence along which the ball index
  `j_n` containing `Π_{Γ*}(γ̂_n)` is constant (`arxiv_main.tex:1794-1796`). Because `j_n` is random
  and may depend on the sample, `√n Qᵀ Ψ_n(Π_{Γ*}(γ̂_n))` evaluated along a subsequence is not forced
  to have the unconditional marginal distribution `𝒩(0, Σ̃)` when `γ* ↦ Qᵀ ψ(γ*; obs)` varies with
  `γ* ∈ Γ*` (even when `Qᵀ Σ(γ*) Q = Σ̃` is constant).
* **Verified counterexample (`Papers.«arxiv-2605.13284».erratum_normality_counterexample`,
  `NormalityErratum.lean`)**: Realizes a normalized product-Gaussian `ContinuousPerturbModel`
  (`d = 3, L = 2, K = 1, r = 1`) on `ℝ²` (`r₀ = 1`) and i.i.d. observations
  `(gpmP 3, gpmZ 3, gpmMu 3)` satisfying `HasPerturbedDGP` across all of `Γ*`, where
  `(Qᵀ ψ((0, θ); obs))₀ = sin(θ) · obsD obs 1 + cos(θ) · obsD obs 2` with `obsD obs j ~ 𝒩(0, 2)`
  has constant variance `Σ̃ = !![2]` for all `(0, θ) ∈ Γ*`, all hypotheses above (including
  `γ̂_n - Optimization.convexProj Γ* γ̂_n ∈ range Q` everywhere, `d(γ̂_n, Γ*) = O_P(n⁻¹/²)`, and
  `√n ‖Ψ_n(γ̂_n)‖ →p 0`) hold, yet choosing `(γ̂_n)_1` as the polar angle of `(z̄₂, z̄₁)` gives
  `(√n (Qᵀ γ̂_n - g*))₀ = √n √(z̄₁² + z̄₂²) ≥ 0` everywhere, which cannot converge in distribution to
  `𝒩(0, (H*)⁻¹ Σ̃ (H*)⁻¹ᵀ) = 𝒩(0, 2)`.
* **Sharp repair (`OverparametrizedNormality.lean`)**:
  - `overparametrized_asymptotic_normality`: proves the Bahadur decomposition
    `√n (Qᵀ γ̂_n - g*) = Z_lin + R_opt + R_rem` with `Z_lin →_d 𝒩(0, H*⁻¹ Σ̃ H*⁻¹ᵀ)`,
    `R_opt = O_P(√n ‖Ψ_n(γ̂_n)‖)`, and `R_rem = o_P(1)` under the stabilization hypothesis
    `∃ γ*₀ ∈ Γ*, Optimization.convexProj Γ* γ̂_n →p γ*₀` (together with `hconstH`, `hgStar`,
    `hproj_range`).
  - `overparametrized_asymptotic_normality_of_score_invariant`: proves the same decomposition without
    requiring `Optimization.convexProj Γ* γ̂_n` to stabilize when `Qᵀ ψ(γ*; obs)` is invariant on
    `Γ*`.
  - `overparametrized_asymptotic_normality_of_fast_opt`: deduces
    `√n (Qᵀ γ̂_n - g*) →_d 𝒩(0, H*⁻¹ Σ̃ H*⁻¹ᵀ)` when additionally `√n ‖Ψ_n(γ̂_n)‖ →p 0`.

---

### 5. Regularity, Measurability, and Envelope Assumptions (`ass: smooth_J`, `ass: reg_psi`, `ass: smooth`, `arxiv_main.tex:493-499, 1335-1358, 1507-1508, 1575, 1618-1623`)

* **Compiled claims**:
  - Assumption `ass: smooth_J` (`arxiv_main.tex:493-499`) assumes `ψ` is `C¹` on an open
    neighborhood `Γ₀ ⊇ Γ*` and square-integrable on `Γ`, with the bounding clause at line 498
    commented out (`%`); Theorem `thm: consistency_2` (`arxiv_main.tex:1618-1623`) asserts
    continuity of `ψ` gives the ULLN `sup_{γ ∈ Γ} ‖Ψ_n(γ) - ∇J(γ)‖ →p 0`.
  - Assumption `ass: reg_psi` (`arxiv_main.tex:1335-1341`) states only that `ψ` is continuous at
    each `γ ∈ Γ`, with the integrable envelope clause at lines 1339–1340 commented out (`%`);
    Theorem `thm: consistency` (`arxiv_main.tex:1507-1508`) claims `AssCompact` and `AssRegPsi`
    make `ψ` bounded for all `γ ∈ Γ` "by the extreme value theorem" to apply Lemma 2.4 of
    Newey–McFadden (1994).
  - Assumption `ass: smooth` (`arxiv_main.tex:1352-1358`) assumes `ψ` is `C¹` on open `Γ₀ ⊆ Γ` and
    `V₀ = 𝔼[∇_γ ψ(γ₀; ·)]` has full rank, with the integrable envelope clause at line 1356 commented
    out (`%`); Theorem `thm: normality` (`arxiv_main.tex:1575`) again invokes the extreme value
    theorem on `Γ₀` to claim `∇_γ ψ` is bounded in `Γ₀` and apply ULLN / differentiation under the
    expectation.
* **Discrepancy**: The score `ψ(γ; z)` and derivative `∇_γ ψ(γ; z)` depend jointly on `γ` and on
  the unbounded random observation `z` (`X_{≤L}`, latents, and auxiliary noise). Even `C^∞`
  smoothness in `γ` on compact `Γ` and pointwise `L²(μ)` integrability at every `γ` do not imply
  boundedness in `z`, existence of a uniform integrable / `L²(μ)` dominating envelope on `Γ` or any
  open `U ∋ γ₀`, continuity or differentiability of `∇J(γ) = 𝔼[ψ(γ; ·)]`, or the uniform law of
  large numbers `sup_{γ ∈ Γ} ‖Ψ_n(γ) - ∇J(γ)‖ →p 0`.
* **Verified counterexample (`Papers.«arxiv-2605.13284».erratum_regularity_envelope_counterexample`,
  `EnvelopeErrata.lean`)**: Realizes a normalized 1D product-Gaussian `ContinuousPerturbModel`
  (`d = 1, L = 2, K = 1, r = 1`, `envMean θ u := θ + Real.arctan (θ ^ 3 * Real.exp (4 * u ^ 2))`)
  with `Γ = Metric.closedBall 0 1`, `Γ₀ = Metric.ball 0 (1 / 2)`, and i.i.d. observations
  `(gpmP 1, gpmZ 1, gpmMu 1)` satisfying `HasPerturbedDGP` at `γ₀ = 0`, `AssCompact`, `AssIdentify`
  (`Γ* = {0}`), `AssFiniVar` (`Σ(0) = !![2]`), full-rank `V₀ = -id`, and everywhere pointwise `C¹`
  differentiability, measurability, and `L²(μ)`-integrability of both `ψ(γ; ·)` and `ψ'(γ; ·)` at
  every `γ`, yet along `γ_k = exp(-4 (k + 1)) • e₀1 → 0` inside `Γ₀`, `‖∇J(γ_k)‖ → ∞`. Hence
  `popGrad M μ` is discontinuous at `0` and on `Γ` and non-differentiable at `0`; `AssRegPsi`,
  `AssSmooth`, and `AssSmoothJ` all fail; no integrable uniform dominating envelope exists on `Γ` or
  on any open neighborhood `U ∋ 0`; and for every `n ≥ 1` and `ε > 0`,
  `P({ω | ∃ γ ∈ Γ, ε ≤ ‖Ψ_n(γ) - ∇J(γ)‖}) = 1`, directly refuting the ULLN step.
* **Sharp repairs (`IdentifiableAsymptotics.lean`, `OverparametrizedConsistency.lean`)**:
  - `AssRegPsi` adds `obs`-measurability (`∀ γ ∈ Γ, Measurable (sampleScoreDiff M γ)`) and an
    integrable uniform envelope `∃ D, Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖ψ(γ; z)‖ ≤ D z`.
  - `AssSmooth` adds `obs`-measurability of `ψ'` and an integrable uniform envelope
    `∃ D', Integrable D' μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ'(γ, z)‖ ≤ D' z` (allowing `differentiate_under_integral`
    and Newey–McFadden ULLN for `∇_γ ψ`).
  - `AssSmoothJ` adds `obs`-measurability of `ψ` and `ψ'`, an integrable uniform envelope `D` on `Γ`,
    and a square-integrable (`MemLp · 2 μ`) uniform envelope `D'` on `Γ₀` (supporting dominated
    parametric differentiation and Dudley `L²`-chaining).

---

### 6. Additional Formalization Notes

* **Appendix B.1 gradient scaling (`arxiv_main.tex:1238`)**: Line 1238 writes
  `ℒ(γ) = ∑_{i=1}^n ℓ(γ; X_{i,≤L})` and `Ψ(γ) = ∂ℒ(γ)/∂γ`. Because `Ψ(γ)` in Equation (2)
  (`eqn: def_estimate_eqn`, line 1231) includes the `1/n` factor `Ψ(γ) = n⁻¹ ∑_{i=1}^n ψ(γ; ·)`, the
  exact stop-gradient identity is `∇_{γ'} ℒ(γ, γ')|_{γ'=γ} = n • Ψ_n(γ)` (formalized for `n ≠ 0`
  in `gradVec_sampleLogLikDiffAt_eq_sampleScoreDiff`,
  `gradVec_corpusObjectiveAt_eq_nsmul_empiricalEstimatingEq`, and
  `gradVec_corpusObjectiveWithDebiasAt_true` in `Model.lean`).
* **Minor typographical slips in proofs**: `arxiv_main.tex:1433` writes `\gamma_2^2` for
  `\gamma_2^*`; `arxiv_main.tex:1451-1452` writes `\widehat{\gamma}` inside `d(\gamma, \Gamma^*)`;
  `arxiv_main.tex:1555` writes `\psi(\gamma; \dots)` inside `\sqrt{n}\Psi(\gamma_0)`. All three are
  treated as their clearly intended mathematical symbols in the formalization.
