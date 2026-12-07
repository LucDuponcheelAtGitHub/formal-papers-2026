# Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is preserved

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carles Rovira's preprint *Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is preserved* (`arXiv:2610.23347`).

All definitions, lemmas, propositions, and theorems in the paper are formalized completely with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems.

## Source & Attribution

- **Title**: *Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is preserved*
- **Author(s)**: Carles Rovira
- **Copyright**: Copyright © 2026 Carles Rovira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.23347 (`arXiv:2610.23347v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv-2610.23347.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv-2610.23347/Defs.lean`: Section 2:
  - `IsBrownianSheet`, `horizIncrementSheet`, `vertIncrementSheet`, and rectangular increment invariance.
  - Vertical strip decomposition (`stripCount`, `stripGridPoint`, `stripIncrement`, `rescaledStripBM`), telescoping sum `W(l / n^λ, t) = ∑_{k=1}^l W_k(t)`, and proof that `W̃_1, ..., W̃_L` are independent standard Brownian motions (`IsBrownianReal`, `iIndepFun`).
  - One-parameter Gorostiza–Griego rate `oneParamRate` (`r_n = n^{-1/2} (log n)^{5/2}`) and Equation (1) (`inv_le_oneParamRate`).
  - Explicit uniform transport process `uniformTransportProcess` (`X_n(t)`), change-of-variables identity (`uniformTransportProcess_eq_rescaled_integral`), and deterministic speed-`n` Lipschitz and amplitude bounds (`abs_uniformTransportProcess_sub_le`, `abs_uniformTransportProcess_le`).
  - Standing hypotheses `(H1)–(H3)` (`IsOneParamTransportApprox`) and two-parameter linearly interpolated approximation `sheetApprox` (`W_n(s, t)`).
- `Papers/arxiv-2610.23347/UniformTransport.lean`: Section 2 Poisson/Bernoulli uniform transport carrier:
  - Bridges `stdPoissonProcess` (`PaperLib.Probability.FunctionalLimit.PoissonLimit`) to `IsUnitPoissonProcess` (`PaperLib.Probability.LevyProcess.UnitPoissonProcess`).
  - Automatic interval integrability, continuity, measurability, amplitude `≤ n`, and speed-`n` Lipschitz bounds for `uniformTransportProcess` driven by any `IsUnitPoissonProcess`.
  - Canonical law `canonUniformTransport` under `canonTransportMeasure` (`Bernoulli(1/2)` × `stdExpSpace`), `HasUniformTransportLaw`, `IsUniformTransportGenerator.hasUniformTransportLaw`, and full Section 2 predicate `IsUniformTransportApprox`.
- `Papers/arxiv-2610.23347/PoissonThinning.lean`: Section 2 Poisson-thinning equivalence:
  - Defines `piecewiseTransport` with speed `n`, i.i.d. `Exp(2 n^2)` holding times, and i.i.d. symmetric signs (`fairBoolMeasure`).
  - Proves via XOR bijection and Poisson thinning that `piecewiseTransport` has the law of a speed-`n` uniform transport process (`HasUniformTransportLaw_piecewiseTransport`).
- `Papers/arxiv-2610.23347/SkorohodTransport.lean`: Section 2 Skorohod embedding construction:
  - Defines `skorohodTransport` by evaluating a standard Brownian motion `W` at cumulative sums of independent `Exp(2 n^2)` clocks `τ` (`evalCont` on dyadic grids).
  - Proves `(H2)` bounds (`|X_n(t)| ≤ n`, `n`-Lipschitz, zero mean), `(H1)` law-invariance (`identDistrib_pair_skorohodTransport`), and `HasUniformTransportLaw` via joint Laplace/characteristic-function factorization.
- `Papers/arxiv-2610.23347/OneParamRate.lean`: Section 2 `(H3)` one-parameter Gorostiza–Griego concentration rate:
  - Proves `prob_sup_abs_skorohodTransport_sub_gt_le` under standard Lean axioms (`P(sup_{t ∈ [0, 1]} |skorohodTransport n W τ t - W t| > α_q r_n) ≤ n^{-q}` for all `n ≥ n_q`), using exponential Chernoff/Doob bounds and Brownian running-maximum increment concentration.
- `Papers/arxiv-2610.23347/BorellTIS.lean`: Section 5, Lemma 5.1:
  - `unitSquareSupAbs` and measurability/continuity API on `[0, 1]^2`.
  - General Borell–TIS inequality for centered continuous Gaussian fields on compact separable spaces (`borell_tis_integrable_sup_abs`, `borell_tis_sup`, `borell_tis_inf`, `borell_tis_abs_sup`), proved from Gaussian log-Sobolev Lipschitz concentration under standard Lean axioms.
  - Specialization to Brownian sheets (`IsBrownianSheet.measureReal_unitSquareSupAbs_gt_le`) and law-invariance of `𝔼[sup_{[0,1]^2} |W|]` (`IsBrownianSheet.integral_unitSquareSupAbs_eq`).
- `Papers/arxiv-2610.23347/Tools.lean`: Section 5, Lemmas 5.2 and 5.3:
  - Lemma 5.2: Hoeffding inequality (`hoeffding_inequality_finset`, `hoeffding_inequality`).
  - Lemma 5.3: Process truncation lemma (`abs_truncatedCenteredProcess_le`, `integral_truncatedCenteredProcess_eq_zero`, `abs_truncatedMean_le`, `abs_truncatedMean_le_rpow`), countable-rational supremum transport (`IdentDistrib.truncatedMean_eq`, `iIndepFun_truncatedCenteredProcess`), and `L^2` maximal bound `𝔼[(n + sup_{t ∈ [0,1]} |W̃_k(t)|)^2] ≤ 10 n^2` (`IsBrownianSheet.integral_rescaledStripBM_majorant_sq_le`).
- `Papers/arxiv-2610.23347/Reduction.lean`: Sections 4.1–4.2:
  - `boundaryError` (`Δ_n(l, t)`), `stripOscillation` (`Z_l`), joint continuity of `sheetApprox`, and Lemma 4.1 (`abs_sheetApprox_sub_le`, `IsBrownianSheet.unitSquareSupAbs_sheetApprox_sub_le`).
  - Section 4.2 (`Study of (3)`): Equation (3) (`IsBrownianSheet.prob_max_stripOscillation_gt_le_four`, `IsBrownianSheet.prob_max_stripOscillation_gt_le`).
- `Papers/arxiv-2610.23347/DeltaBound.lean`: Section 4.3 (`Study of (4)`):
  - Equations (5)–(7) (`truncatedMean_bound_eq5`, `boundaryError_decomp_eq6`, `truncatedCenteredProcess_bound_eq7`).
  - Section 4.3.1: Equation (8) (`prob_grid_boundaryError_gt_le_eq8`).
  - Section 4.3.2: Between-grid estimate (`prob_max_boundaryError_gt_le_thirteen`) and Equation (4) (`IsBrownianSheet.prob_max_boundaryError_gt_le`).
- `Papers/arxiv-2610.23347/Witness.lean`:
  - Construction of a genuine non-trivial Brownian sheet (`exists_isBrownianSheet` with `Var[W(1, 1); P] = 1`) via Lévy–Ciesielski expansion of `gluedWienerProcess` and horizontal gluing.
  - Adjoining independent `Exp(2 n^2)` stopping clocks to any Brownian sheet to construct genuine Skorohod uniform transport processes satisfying `IsUniformTransportApprox` (`exists_isUniformTransportApprox_of_isBrownianSheet`, `exists_isBrownianSheet_and_isUniformTransportApprox`).
- `Papers/arxiv-2610.23347/MainResults.lean`: Section 3 and Remarks:
  - Theorem 3.1: `theorem_main_bound` (`IsUniformTransportApprox`), `exists_main_bound_of_isBrownianSheet` (unconditional from any Brownian sheet), and `theorem_main_bound_of_approx` (`(H1)–(H3)` form, Remark 4.1).
  - Theorem 3.2: `theorem_main_rate_tail`, `theorem_main_rate_ae_isBigO`, `theorem_main_rate_ae_tendsto`, combined `theorem_main_rate`, unconditional `exists_main_rate_of_isBrownianSheet`, and `*_of_approx` variants.
  - Remark 3.1: `rate_comparison_isLittleO`.
  - Remark 4.1 & joint non-vacuity: `exists_witness_satisfying_main_theorems`.

## Scope & Remarks

- Remark 3.2 is a brief prose remark describing the straightforward `$d$-parameter` generalization (`d ≥ 2`) without a formal theorem statement and is not stated as a separate theorem.
- Section 6 is an AI disclosure statement with no mathematical claims.
- See `## Formalization Notes` for source-discrepancy status (`None.`).

## Formalization Notes

None.
