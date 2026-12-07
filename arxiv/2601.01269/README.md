# Critical Volatility Threshold for Log-Normal to Power-Law Transition (`arXiv:2601.01269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Valerii Kremnev's preprint *"Critical volatility threshold for log-normal to power-law transition"* (`arXiv:2601.01269v1`).

## Source & Attribution

- **Title**: *Critical volatility threshold for log-normal to power-law transition*
- **Author(s)**: Valerii Kremnev
- **Copyright**: Copyright © 2026 Valerii Kremnev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01269 (`arXiv:2601.01269v1`); arXiv q-fin.MF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, closed-form formulas, convergence criteria, regime classifications, asymptotic limits, conditional expectations, and power-law identities in Sections 2–8 of `arXiv:2601.01269v1` are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

For the Monte Carlo simulation section (Section 7), the exact two-regime discrete-time state transition (`simulate_atv_model` in Section 7.1) and its multi-period high-risk survival law (`p^T`) are formalized analytically; empirical floating-point histogram counts and plots (Section 7.2, Table 1, Figures 3–4) are outside the scope of theorem proving. Two minor sign/convention discrepancies in the compiled source text are documented with compiling counterexamples and repairs under `## Formalization Notes` below.

## Module Map

- [Papers/arxiv_2601_01269.lean](Papers/arxiv_2601_01269/): root module re-exporting all submodules below.
- [BlackScholesAndRectification.lean](Papers/arxiv_2601_01269/BlackScholesAndRectification.lean):
  - Black–Scholes risk-neutral call expectation (`bsCallRiskNeutralFormula`) and ATM formulas at `r = 0` and `r → 0` (`dPlus_atm`, `dMinus_atm`, `callPrice_atm_zero_rate`, `tendsto_callPrice_atm_rate_zero`).
  - Rectified Gaussian expectation `𝔼[max(X, 0)]` and unnormalized gain function `g(z)` (`rectifiedGaussianExpectation`, `rectifiedGain`, `rectifiedGain_eq_stdNormal`, `integral_max_zero_eq_rectifiedGain`).
- [IteratedChainAndThreshold.lean](Papers/arxiv_2601_01269/IteratedChainAndThreshold.lean):
  - Unshifted iterated rectified expectations `μ_n` and normalized sequence `w_n = g(μ_n / σ_n)`, including the self-similar recursion `w_{n+1} = g(w_n)` when `σ_n = √(2π) σ_{n+1}` (`iteratedMean`, `iteratedGain`, `iteratedGain_selfSimilar`).
  - Recentered ATM option chain `μ_{n+1} = μ₁ (σ / √(2π))^n`, convergence iff `σ < √(2π)`, exact sum `μ₁ √(2π) / (√(2π) - σ)`, and supercritical divergence (`atmGeometricMean`, `atmChainMean`, `summable_atmChainMean_iff`, `tsum_atmChainMean_eq`, `tendsto_atmChainMean_atTop`, `not_summable_atmChainMean_of_le`).
- [VStarDistribution.lean](Papers/arxiv_2601_01269/VStarDistribution.lean):
  - Single-stage and `n`-stage survival probabilities `p = 1 - Φ(k_th / σ)` (`survivalProb`, `measureReal_survive_single`, `measureReal_survive_stages`).
  - Conditional expected growth `β_eff = σ λ(k_th / σ)` (`betaEff`, `condIntegral_div_wealth_eq_betaEff`, `condIntegral_rectified_div_wealth_eq_betaEff_of_nonneg`) and discontinuous drop of critical volatility from `σ* = √(2π)` to `σ_th^* = √(π / 2)` as `k_th → 0` (`criticalVolatilityThreshold`, `criticalVolatility_eq_two_mul_threshold`, `tendsto_betaEff_zero_threshold`).
  - Parametric critical curve `(σ_crit(z), k_{th,crit}(z))` (`criticalCurveSigma`, `criticalCurveKTh`, `betaEff_on_criticalCurve`, `criticalCurveKTh_lt_one`) and phase-space characterization (`strictMono_betaEff_right`, `one_lt_betaEff_iff_critSigma_lt`, `one_lt_betaEff_of_one_le_threshold`).
  - V* power-law exponent `α = -log(p) / log(β_eff)`, exact tail identity `p^(log v / log β_eff) = v^(-α)`, equivalence with `ProbabilityTheory.paretoMeasure 1 α` on `[1, ∞)`, and separation between unconditional divergence and power-law emergence (`vStarExponent`, `vStarTailProb`, `vStarTailProb_eq_rpow_neg_alpha`, `vStarTailProb_eq_pareto_survival`, `exists_supercritical_uncond_subcritical_vStar`, `exists_subcritical_uncond_supercritical_vStar`).
- [CriticalIntersectionAndExamples.lean](Papers/arxiv_2601_01269/CriticalIntersectionAndExamples.lean):
  - Critical intersection equation `1 - Φ(z*) = exp(-z*² / 2)` at `σ = √(2π)`, proof that no `z ≥ 0` solution exists, existence/uniqueness/localization `z* ∈ (-0.75, -0.70)`, and three-regime classification at `σ = √(2π)` (`criticalIntersectionEq`, `no_nonneg_criticalIntersectionEq`, `existsUnique_criticalIntersectionZ`, `criticalIntersectionZ`, `criticalIntersectionKTh`).
  - Two-regime ATV Markov transition kernel (`ATVState`, `atvStep`, `atvRun`, `measureReal_atvRun_survive_stages`).
  - Time-to-criticality formulas `T* = 2π / σ²` and `T_th^* = (π / 2) / σ²` with `T* = 4 T_th^*` (`timeToCritUncond`, `timeToCritThreshold`, `timeToCritUncond_eq_four_mul`).
  - Intended-domain joint non-vacuity witness on `MeasureTheory.Measure.infinitePi` (`vStarProcess_joint_nonvacuity_on_infinitePi`) and formalization-note counterexample theorems.
- Reusable probability library prerequisite: `PaperLib/Probability/Distributions/GaussianMillsRatio.lean` (`ProbabilityTheory.invMillsRatio`, reciprocity with `ProbabilityTheory.millsRatio` from `PaperLib.Probability.GaussianTail.MillsRatio`, derivative ODE, monotonicity, boundary limits, and truncated normal conditional expectations).

## Formalization Notes

Two minor sign/convention discrepancies were identified in `main.tex` (`arXiv:2601.01269v1`) and are verified with compiling counterexamples and repaired statements under standard Lean axioms:

1. **Sign of the critical intersection constant `z*` (Sections 6.7–6.8, `main.tex:869–872` and `main.tex:958–961`, `arXiv:2601.01269v1`)**:
   - Setting `β_eff = 1` at `σ = √(2π)` yields `M(z*) = √(2π)`, equivalently `1 - Φ(z*) = exp(-z*² / 2)` with `z = k_th / σ`. The compiled text states *"The solution is `z* ≈ 0.7286`, corresponding to `k_th^* = -z* √(2π) ≈ -1.83`"* and lists `z* ≈ 0.7286` (positive) in the Section 6.8 table.
   - In fact, every nonnegative `z ≥ 0` satisfies `1 - Φ(z) < exp(-z² / 2)` (proved in `Papers.arxiv_2601_01269.no_nonneg_criticalIntersectionEq` and `Papers.arxiv_2601_01269.errata_paper_zStar_sign_counterexample`), so `z = 0.7286` is not a root. The unique real root is negative, `z* ∈ (-0.75, -0.70)` (`z* ≈ -0.7286`), giving `k_th^* = z* √(2π) ≈ -1.83` directly (`Papers.arxiv_2601_01269.existsUnique_criticalIntersectionZ`, `criticalIntersectionZ`, `criticalIntersectionKTh`, `betaEff_criticalIntersection`).

2. **Linear return vs. rectified payoff for negative thresholds `k_th < 0` (Section 6.4, `main.tex:697` and `main.tex:712–713`, contrasted with Section 6.2 `main.tex:618`, `arXiv:2601.01269v1`)**:
   - Section 6.4 writes *"While the payoff remains `max(X, 0)`, the survival condition is evaluated on `X` itself"* while also describing linear loss exposure up to `|k_th| · w` and retaining `β_eff = σ φ(k_th / σ) / (1 - Φ(k_th / σ))`.
   - For `X ~ N(0, (σ w)²)` (`σ > 0`, `w > 0`), `β_eff` equals the conditional expectation of the **linear** return `𝔼[X / w | X ≥ k_th w]` for all `k_th ∈ ℝ` (`Papers.arxiv_2601_01269.condIntegral_div_wealth_eq_betaEff`), and agrees with the rectified return `𝔼[max(X, 0) / w | X ≥ k_th w]` for `k_th ≥ 0` (`Papers.arxiv_2601_01269.condIntegral_rectified_div_wealth_eq_betaEff_of_nonneg`). Whenever `k_th < 0`, truncating `X` at `0` strictly increases the conditional expectation to `(σ / √(2π)) / (1 - Φ(k_th / σ)) > β_eff` (`Papers.arxiv_2601_01269.errata_negative_threshold_rectified_gt_betaEff`).
