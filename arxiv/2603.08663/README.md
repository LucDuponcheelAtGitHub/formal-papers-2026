# Optimal Savings under Transition Uncertainty and Learning Dynamics (`arXiv:2603.08663v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimal Savings under Transition Uncertainty and Learning Dynamics*
- **Author(s)**: Qingyin Ma, Xinxin Zhang
- **Copyright**: Copyright © 2026 Qingyin Ma, Xinxin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08663 (`arXiv:2603.08663v1`); arXiv econ.TH (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, assumptions, existence/uniqueness/computability theorems, consumption-policy properties, Endogenous Grid Method (EGM) algorithm, and calibrated quantitative model setup from Qingyin Ma and Xinxin Zhang, *"Optimal Savings under Transition Uncertainty and Learning Dynamics"* (`arXiv:2603.08663v1`, compiled source `ifp_bayes.tex`, 2,017 lines).

- **Standard Lean axioms & standing regularity conditions**: All formal definitions and theorems compile `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). `UtilityFn` (Assumption 2.1) makes right-continuity `u(0) = lim_{c → 0⁺} u(c)` in `ℝ ∪ {-∞}` explicit (matching CRRA, log, and CARA preferences, with necessity witnessed by `discontAtZeroUtility` in [`Counterexamples.lean`](Papers/arxiv_2603_08663/Counterexamples.lean)), and `overtakes_of_unclampedEuler_of_transversality` (Proposition 2.1) states explicitly the trajectory positivity and integrability hypotheses from Toda (2024, Proposition 15.2 and Theorem 15.3), which are discharged automatically for every candidate policy `c ∈ 𝒞` in Proposition 2.2.
- **Discrepancies documented**: Four statement discrepancies in the compiled preprint—the `u'(0) = ∞` / unclamped-Euler condition needed for optimality sufficiency when `u'(0) < ∞`, the `u'(∞) < min{𝔼[β̂ R̂ (u' ∘ c)(Ŷ, Ẑ, θ̂)], u'(0)}` domain condition in Proposition 3.3, the Section 4.2 choice of `P* ∉ 𝒫` and pointwise vs. expected return monotonicity (requiring `ExpectedMonotoneAssump` for `ε^R ~ N(0, 1)`), and an exponent typo in the appendix proof of Proposition 3.5—are documented with compiling Lean 4 counterexamples and repaired statements in [Formalization Notes](#formalization-notes) and [`Counterexamples.lean`](Papers/arxiv_2603_08663/Counterexamples.lean).
- **Numerical figures boundary**: Numerical quadrature runs and Monte Carlo simulation plots (`Figures 1–4`, `optimal_policy.pdf`, `cons_path.pdf`, `savings_path.pdf`, `c_volatility_path.pdf`, lines 805–852) are empirical outputs outside the formal theorem scope; the mathematical definitions of the barycentric belief grid (Section 4.1.1), Algorithm 1 (Section 4.1.2), and exact continuous calibrated two-regime economy (Section 4.2) are fully formalized.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2603_08663.UtilityAndBeliefs`](Papers/arxiv_2603_08663/UtilityAndBeliefs.lean) | Assumption 2.1 (`UtilityFn`), concavity/marginal inequalities, CRRA/CARA utilities, `IsMonotoneMatrix`, `FOSD`, `subjectiveTransition`, `bayesUpdate` |
| [`Papers.arxiv_2603_08663.Model`](Papers/arxiv_2603_08663/Model.lean) | `SavingsModel`, Assumptions 2.2–2.3 (`FiniteExpectationAssump`, `ExpectedMonotoneAssump`, `UniformSpectralAssump`, `UniformSpectralAssumpInFamily`), `CandidatePolicy` `(𝒞, ρ)`, `ConjugateFn` `ℋ`, `timeIterRaw`, `pathLaw`, `Overtakes`, `EulerCondition`, `TransversalityCondition` |
| [`Papers.arxiv_2603_08663.SpectralStability`](Papers/arxiv_2603_08663/SpectralStability.lean) | Markov trajectory expectations, Proposition A.1 (`exists_common_upper_eigenvector`), Proposition A.2 (`exists_eventual_contraction_discountPower`), Lemma A.1 (`maxWealthPath` bounds) |
| [`Papers.arxiv_2603_08663.EndogenousGrid`](Papers/arxiv_2603_08663/EndogenousGrid.lean) | Section 4.1.1 barycentric grid + stars-and-bars count (`231` at `(N, H) = (3, 20)`), Section 4.1.2 Algorithm 1 (`egmStep`, `egmStep_properties`), Section 4.2 discrete `calibratedBayesianModel` (`Bool`) and continuous `calibratedContinuousBayesianModel` (`N(0, 1) × LN(0, 0.5395)`) |
| [`Papers.arxiv_2603_08663.TimeIteration`](Papers/arxiv_2603_08663/TimeIteration.lean) | Lemma B.1 (`clamp_*`), Lemmas A.2–A.7 (`CompleteSpace CandidatePolicy`, `timeIter` / `timeIterOfExpected`, conjugacy, monotonicity, eventual contraction), Theorem 2.1(1) & (3) (`optimalPolicy`, `tendsto_timeIter_iterate`) |
| [`Papers.arxiv_2603_08663.Optimality`](Papers/arxiv_2603_08663/Optimality.lean) | `UnclampedEulerCondition`, Proposition 2.1 (`overtakes_of_unclampedEuler_of_transversality`), Proposition 2.2 (`isOptimalPolicy_of_candidate_unclampedEuler`), Theorem 2.1(2) (`optimalPolicy_isOptimalPolicy`, `unique_optimal_candidatePolicy`, `unique_optimal_candidatePolicy_of_unclampedEuler`), calibrated non-vacuity |
| [`Papers.arxiv_2603_08663.ConsumptionProperties`](Papers/arxiv_2603_08663/ConsumptionProperties.lean) | Propositions 3.1–3.5 (`monotone_optimalPolicy_wealth`, `monotone_optimalSavings_wealth`, `optimalPolicy_le_of_income_le`, `bindingThreshold`, `optimalPolicy_eq_self_of_bindingThresholdMarginal_le`, `optimalPolicy_ge_one_sub_mul`, `concaveOn_optimalPolicy_wealth`, `tendsto_optimalPolicy_div_wealth`, plus `*_of_expected`), calibrated non-vacuity |
| [`Papers.arxiv_2603_08663.Counterexamples`](Papers/arxiv_2603_08663/Counterexamples.lean) | Genuine-carrier counterexamples for bounded `u'(0) < ∞` optimality (with `UniformSpectralAssumpInFamily`), Proposition 3.3 missing `u'(∞) = 0` guard, `UtilityFn.continuousWithinAt_zero` necessity (`discontAtZeroUtility`), Section 4.2 `P* ∉ 𝒫` / return volatility crossing, and Appendix B CRRA exponent slip |

Shared reusable inequality prerequisites (the generalized Minkowski / Hardy–Littlewood–Pólya reverse triangle inequality for negative exponents `p < 0` used in Proposition 3.5) live in `PaperLib.MeasureTheory.Integral.GeneralizedMinkowski`.

## Source Coverage

| Source Item (`ifp_bayes.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Assumption 2.1 (L364–367) | `UtilityFn`, `crraUtility`, `caraUtility` |
| Section 2.2 (L369–407) | `IsMonotoneMatrix`, `FOSD`, `subjectiveTransition`, `bayesUpdate` |
| Section 2.3 (L409–463) | `FeasiblePolicy`, `finiteHorizonUtility`, `Overtakes`, `EulerCondition`, `UnclampedEulerCondition`, `TransversalityCondition` |
| Proposition 2.1 (L469–473) | `SavingsModel.overtakes_of_unclampedEuler_of_transversality`, `SavingsModel.isOptimalPolicy_of_unclampedEuler_of_transversality`, `SavingsModel.isOptimalPolicy_of_euler_of_transversality_of_marginalAtZero_eq_top` |
| Assumption 2.2 (L481–490) | `SavingsModel.FiniteExpectationAssump`, `SavingsModel.ExpectedMonotoneAssump` |
| Assumption 2.3 (L554–556) | `SavingsModel.UniformSpectralAssump`, `SavingsModel.UniformSpectralAssumpInFamily` |
| Proposition 2.2 (L564–567) | `SavingsModel.CandidatePolicy.transversalityCondition`, `SavingsModel.isOptimalPolicy_of_candidate_unclampedEuler`, `SavingsModel.isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top` (and `*_of_expected`) |
| Theorem 2.1(1)–(3) (L572–583) | `SavingsModel.timeIter`, `SavingsModel.optimalPolicy`, `SavingsModel.unique_timeIter_fixedPoint`, `SavingsModel.optimalPolicy_isOptimalPolicy`, `SavingsModel.unique_optimal_candidatePolicy`, `SavingsModel.unique_optimal_candidatePolicy_of_unclampedEuler`, `SavingsModel.tendsto_timeIter_iterate` (and `*_of_expected`) |
| Proposition 3.1 (L594–598) | `SavingsModel.monotone_optimalPolicy_wealth`, `SavingsModel.monotone_optimalSavings_wealth` (and `*_of_expected`) |
| Proposition 3.2 (L600–606) | `SavingsModel.optimalPolicy_withIncome_le`, `SavingsModel.optimalPolicy_le_of_income_le` (and `*_of_expected`) |
| Proposition 3.3 (L612–626) | `SavingsModel.bindingThreshold`, `SavingsModel.timeIter_eq_self_iff`, `SavingsModel.optimalPolicy_eq_self_iff`, `SavingsModel.optimalPolicy_eq_self_of_bindingThresholdMarginal_le`, `SavingsModel.optimalPolicy_eq_self_iff_of_marginalInf_eq_zero` (and `*_of_expected`) |
| Proposition 3.4 and Eq. (11) (L632–642) | `SavingsModel.optimalPolicy_ge_one_sub_mul` (and `*_of_expected`) |
| Proposition 3.5 (L657–665) | `SavingsModel.concaveOn_optimalPolicy_wealth`, `SavingsModel.tendsto_optimalPolicy_div_wealth` (and `*_of_expected`) |
| Section 4.1.1 (L678–700) | `barycentricPoint`, `barycentricBeliefGrid`, `card_barycentricBeliefGrid`, `card_barycentricBeliefGrid_three_twenty` |
| Algorithm 1 (L712–753) | `SavingsGrid`, `projectBeliefToGrid`, `egmStep`, `egmIter`, `egmStep_properties`, `EgmConverged` |
| Section 4.2 (L755–804) | `MacroRegime`, `calibratedP1`, `calibratedP2`, `calibratedPStar`, `calibratedPortfolioReturn`, `calibratedBayesianModel`, `calibratedBayesianModel_finiteExpectationAssump`, `calibratedBayesianModel_uniformSpectralAssump`, `calibratedContinuousBayesianModel`, `calibratedContinuousBayesianModel_expectedMonotoneAssump`, `calibratedContinuousBayesianModel_uniformSpectralAssump` |
| Proposition A.1 (L1038–1041) | `SavingsModel.ExpectedMonotoneAssump.exists_common_upper_eigenvector`, `SavingsModel.FiniteExpectationAssump.exists_common_upper_eigenvector` |
| Proposition A.2 (L1091–1100) | `SavingsModel.exists_eventual_contraction_discountPower`, `SavingsModel.exists_tsum_discountPower_le` |
| Lemma A.1 (L1214–1230) | `SavingsModel.integrable_cumDiscount_mul_maxWealthPath`, `SavingsModel.tendsto_lintegral_cumDiscount_mul_maxWealthPath` |
| Lemma A.2 (L1343–1346) | `SavingsModel.instCompleteSpaceCandidatePolicy` |
| Lemma A.3 (L1353–1356) | `SavingsModel.timeIterRaw_spec`, `SavingsModel.timeIterRaw_unique` |
| Lemma A.4 (L1427–1430) | `SavingsModel.timeIter`, `SavingsModel.timeIterOfExpected` |
| Lemma A.5 (L1552–1556) | `SavingsModel.conjIter_toConjugate` |
| Lemma A.6 (L1595–1599) | `SavingsModel.conjIter_monotone` |
| Lemma A.7 (L1635–1642) | `SavingsModel.extConjIterStep_addConst_le`, `SavingsModel.conjIter_iterate_addConst_le` |
| Lemma B.1 (L1719–1728) | `clamp_eq_min_of_lt`, `clamp_eq_max_of_lt`, `clamp_eq_of_lt_of_lt` |

## Formalization Notes

All references below are to the compiled text of Qingyin Ma and Xinxin Zhang, *"Optimal Savings under Transition Uncertainty and Learning Dynamics"* (`arXiv:2603.08663v1`, `ifp_bayes.tex`). Every statement discrepancy below is witnessed by a compiling formal counterexample in [`Counterexamples.lean`](Papers/arxiv_2603_08663/Counterexamples.lean) or [`EndogenousGrid.lean`](Papers/arxiv_2603_08663/EndogenousGrid.lean) satisfying all standing assumptions of the relevant section.

### 1. Sufficiency of the Clamped First-Order Condition When `u'(0) < ∞`

- **Compiled locations**: Eq. (5) (lines 436–444, with footnote lines 452–453), Proposition 2.1 (lines 469–473), Proposition 2.2 (lines 564–567), and Theorem 2.1(2) (line 579).
- **Discrepancy**: Eq. (5) (`EulerCondition`) requires
  $$(u' \circ c)(w, z, \theta) = \min\Big\{\max\Big\{\mathbb{E}_{z,\theta}\big[\hat\beta \hat R (u' \circ c)(\hat w, \hat Z, \hat\theta)\big],\, u'(w)\Big\},\, u'(0)\Big\}.$$
  When `u'(0) < ∞` and `c(w, z, \theta) = 0`, the outer `min{·, u'(0)}` clamp allows `u'(0) < 𝔼_{z,θ}[β̂ R̂ (u' ∘ c)(ŵ, Ẑ, θ̂)]`. Because the standard Euler-plus-transversality overtaking inequality requires `𝔼_t[β_{t+1} R_{t+1} u'(c_{t+1})] ≤ u'(c_t)` when `c_t = 0` (`UnclampedEulerCondition`), the clamped equation Eq. (5) and transversality condition Eq. (7) do not imply overtaking optimality when `u'(0) < ∞`—even for the unique fixed point `c* ∈ 𝒞` of time iteration under Assumptions 2.1–2.3 (including the strict `P* ∈ 𝒫` form).
- **Formal counterexample (`Counterexamples.lean`)**:
  `boundedMarginalCounterexampleModel` uses CARA utility `u(c) = 1 - e^{-c}` (`u'(0) = 1 < ∞`), two exogenous states `Z = Bool`, `N = 1`, `P = [[99/100, 1/100], [9/10, 1/10]]`, `β = 3/4`, `R(false) = 1`, `R(true) = 10`, and `Y = 0`. It satisfies Assumption 2.1 (`UtilityFn`), Assumption 2.2 (`boundedMarginalCounterexampleModel_finiteExpectationAssump`), and the strict Assumption 2.3 (`boundedMarginalCounterexampleModel_uniformSpectralAssumpInFamily`, with `P* = P_0 ∈ 𝒫`, yielding `boundedMarginalCounterexampleModel_uniformSpectralAssump`). Its unique time-iteration fixed point `boundedMarginalOptimalPolicy` satisfies both `EulerCondition` (`boundedMarginalOptimalPolicy_euler`) and `TransversalityCondition` (`boundedMarginalOptimalPolicy_tvc`). However:
  - at `(w = 1/100, true, θ₀)`, `c* = 0` and `EulerCondition` holds while `u'(c_t) < 𝔼_t[β̂ R̂ u'(c_{t+1})]` (`boundedMarginalOptimalPolicy_euler_and_strict_unclamped_at_low_true`);
  - from `s₀ = (9/50, false, θ₀)`, the feasible policy `boundedMarginalAltPolicy` strictly dominates `c*` in finite-horizon utility for every `L ≥ 2` (`finiteHorizonUtility_boundedMarginalOptimalPolicy_lt_alt`), yielding `¬ Overtakes` (`boundedMarginalOptimalPolicy_not_overtakes_alt`) and `¬ IsOptimalPolicy` (`boundedMarginalOptimalPolicy_not_isOptimalPolicy`).
- **Lean repair (`Optimality.lean`)**:
  - `UnclampedEulerCondition` encodes `𝔼_{z,θ}[β̂ R̂ (u' ∘ c)(ŵ, Ẑ, θ̂)] ≤ u'(c(s))` everywhere with equality when `c(s) < w`.
  - When `u'(0) = ∞`, `EulerCondition` automatically implies `UnclampedEulerCondition` (`EulerCondition.toUnclampedEulerCondition_of_marginalAtZero_eq_top`).
  - `overtakes_of_unclampedEuler_of_transversality` / `isOptimalPolicy_of_euler_of_transversality_of_marginalAtZero_eq_top` (Proposition 2.1, also stating explicitly the trajectory integrability and positivity hypotheses from Toda 2024 Proposition 15.2 / Theorem 15.3), `isOptimalPolicy_of_candidate_unclampedEuler` / `isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top` (Proposition 2.2), and `optimalPolicy_isOptimalPolicy` / `unique_optimal_candidatePolicy` / `unique_optimal_candidatePolicy_of_unclampedEuler` (Theorem 2.1(2), together with `*_of_expected`) hold rigorously under these repaired hypotheses.

### 2. Omitted Domain Guard `u'(∞) < min{𝔼_{z,θ}[β̂ R̂ (u' ∘ c)(Ŷ, Ẑ, θ̂)], u'(0)}` in Proposition 3.3

- **Compiled locations**: Proposition 3.3 (lines 612–626, Appendix B lines 1799–1865).
- **Discrepancy**: Assumption 2.1 (lines 364–367) only requires `u'(c) < 1` as `c → ∞`, allowing `u'(∞) := lim_{c → ∞} u'(c) ∈ (0, 1)`. Whenever `min{𝔼_{z,θ}[β̂ R̂ (u' ∘ c)(Ŷ, Ẑ, θ̂)], u'(0)} ≤ u'(∞)`, that threshold argument lies strictly below the range of `u'` on `[0, ∞)`, `(u')⁻¹` is undefined in the classical inverse sense, and `(Tc)(w, z, θ) = w` for all `w ≥ 0`, so no finite threshold `w̄_c(z, θ) ∈ ℝ` satisfying `Tc(w, z, θ) = w ↔ w ≤ w̄_c(z, θ)` exists.
- **Formal counterexample (`Counterexamples.lean`)**:
  `positiveInfMarginalUtility` (`u(c) = c/2 - e^{-c}`, `u'(c) = 1/2 + e^{-c}`, `u'(∞) = 1/2 ∈ (0, 1)`) and `neverBindingModel` (`Z = Unit`, `N = 1`, `β = 1/10`, `R = 1`, `Y = 1`) satisfy Assumption 2.1, Assumption 2.2 (`neverBindingModel_finiteExpectationAssump`), and strict Assumption 2.3 (`neverBindingModel_uniformSpectralAssumpInFamily`, yielding `neverBindingModel_uniformSpectralAssump`). `neverBindingModel_threshold_rhs_lt_marginalInf` verifies `min{g_c(0), u'(0)} ≤ 3/20 < 1/2 = u'(∞)`, `neverBindingModel_timeIter_eq_wealth` proves `(Tc)(w, (), θ₀) = w` for every `c ∈ 𝒞` and `w ≥ 0`, and `neverBindingModel_not_exists_binding_threshold` / `neverBindingModel_optimalPolicy_not_exists_binding_threshold` prove that no finite `w̄ ∈ ℝ` exists.
- **Lean repair (`ConsumptionProperties.lean`)**:
  - `timeIter_eq_self_iff` and `optimalPolicy_eq_self_iff` (and `*_of_expected`) include the explicit condition `M.u.marginalInf < M.bindingThresholdMarginal c z θ` (discharged automatically whenever `u'(∞) = 0` in `timeIter_eq_self_iff_of_marginalInf_eq_zero` and `optimalPolicy_eq_self_iff_of_marginalInf_eq_zero`, e.g., CRRA or CARA utility).
  - `timeIter_eq_self_of_bindingThresholdMarginal_le` and `optimalPolicy_eq_self_of_bindingThresholdMarginal_le` (and `*_of_expected`) characterize the complementary always-binding regime where `c*(w, z, θ) = w` for all `w`.

### 3. Calibrated Section 4.2 Economy vs. Assumption 2.3 (`P* ∈ 𝒫`) and Pointwise `R(z, ε^R)` Monotonicity

- **Compiled locations**: Section 4.2 (lines 766–804) vs. Assumption 2.2 (line 486) and Assumption 2.3 (line 555).
- **Discrepancies**:
  1. **Dominating matrix `P*` outside `𝒫`**: Assumption 2.3 states *"There exists an irreducible and monotone element `P* ∈ 𝒫` such that `P_i ⪯ P*` for all `i = 1, ..., N`."* In the Section 4.2 calibration, `P_1` and `P_2` are FOSD-incomparable (`calibratedBayesianModel_not_uniformSpectralAssumpInFamily` and `calibratedContinuousBayesianModel_not_uniformSpectralAssumpInFamily` in `Counterexamples.lean`), and the entrywise dominating matrix `P*` constructed in lines 795–799 (`calibratedPStar`) satisfies `P* ∉ {P_1, P_2}` (`calibratedPStar_not_mem_candidates` in `EndogenousGrid.lean`). None of the proofs in Section 2, Section 3, or Appendix B require `P* ∈ 𝒫`; `UniformSpectralAssump` models only irreducibility, monotonicity, stochasticity, FOSD dominance `P_i ⪯ P*`, and `r(P* D_α) < 1` (while `UniformSpectralAssumpInFamily` records the stricter `P* ∈ 𝒫` predicate).
  2. **Pointwise vs. expected return monotonicity in `z`**: Section 4.2 specifies `R(z, ε^R) = 0.4 R_f exp(μ(z) + σ(z) ε^R) + 0.6 R_f` with `ε^R ~ N(0, 1)`, `μ(expansion) = 7.139 × 10⁻³ > -1.735 × 10⁻³ = μ(recession)`, and `σ(expansion) = 0.0391 < 0.0577 = σ(recession)`. For return shocks `ε^R > 8874 / 18600 ≈ 0.4771` (for example `ε^R = 1`), realized portfolio return in recession strictly exceeds that in expansion (`calibratedPortfolioReturn_recession_gt_expansion_at_one` in `EndogenousGrid.lean`; `calibratedGaussianReturn_not_monotone` and `calibratedContinuousBayesianModel_not_finiteExpectationAssump`), violating pointwise monotonicity of `z ↦ R(z, ε^R)` (Assumption 2.2(1)). However, expected returns under `ε^R ~ N(0, 1)` (`calibratedGaussianReturn_expected_recession_lt_expansion`) and expected discounted returns `D_α(z)` (`calibratedContinuousBayesianModel_diagEntry_mono`) remain monotone in `z`. Because Proposition A.1, Proposition A.2, Lemma A.1, the time-iteration contraction, Proposition 2.2, Theorem 2.1, and Propositions 3.1–3.5 only require monotonicity of `D_α(z)` (captured cleanly by `ExpectedMonotoneAssump`), the exact continuous `calibratedContinuousBayesianModel` (`ε^R ~ N(0, 1)`, `ε^Y ~ LN(0, 0.5395)`) satisfies `ExpectedMonotoneAssump` and `UniformSpectralAssump` and runs all optimality and consumption-property theorems (`calibratedContinuousBayesianModel_optimalPolicy_isOptimalPolicy`, `calibratedContinuousBayesianModel_optimalPolicy_monotone_wealth`, `calibratedContinuousBayesianModel_optimalPolicy_add_one_income_le`, `calibratedContinuousBayesianModel_optimalPolicy_bindingThreshold`, `calibratedContinuousBayesianModel_optimalPolicy_concave_and_asymptotic`), while `calibratedBayesianModel` provides the discrete `Bool` (`ε^R ∈ {-1/3, +1/3}`) calibration satisfying literal `FiniteExpectationAssump` and running the corresponding `calibratedBayesianModel_*` theorems.

### 4. Typographical Exponent Slip in Appendix B Proof of Proposition 3.5

- **Compiled location**: Appendix B proof of Proposition 3.5 (line 1985).
- **Discrepancy**: Line 1985 writes `𝔼_{z,θ}[h(ŵ_i, ν̂)]^{-γ} = ξ(w_i, z, θ)^{-1/γ}` where the right-hand exponent `-1/γ` is a typographical slip for `-γ` (equivalently, the left-hand side omits the outer `-1/γ` power `{𝔼_{z,θ}[h(ŵ_i, ν̂)]^{-γ}}^{-1/γ} = ξ(w_i, z, θ)`, which lines 2000–2005 apply correctly). Verified for all `γ > 0`, `γ ≠ 1`, `ξ ≠ 1` in `crra_invMarginal_marginal_eq` and `crra_reciprocal_exponent_ne` (`Counterexamples.lean`).
