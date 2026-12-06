module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2604_14924.DynamicConjugate
public import Papers.arxiv_2604_14924.OptimalReplication

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Dynamic Lagrange Multiplier Homogeneity and Optimal Feedback Representation

Formalizes Theorem 4.3(ii) (multiplicative
homogeneity of the dynamic Lagrange multiplier along the optimal wealth process, proved via the
paper's conditional-expectation uniqueness argument), the accompanying economic shadow-price
interpretation, Theorem 4.4 (terminal wealth, smooth-in-`ξ_t` dynamic conjugate
wealth representation, and deterministic feedback portfolio control `Π`), and their
Section 6 stochastic process specializations on `benchmarkUtility` and
`benchmarkMarket`, from `main.tex` (`arXiv:2604.14924v1`):

1. **Conditional-expectation uniqueness & Theorem 4.3(ii)**:
   - Uniqueness of the scaling parameter `a = b` from vanishing weighted difference
     `𝔼[Z_{t,T} (I(a Z_{t,T}) - I(b Z_{t,T}))] = 0`.
   - `σ(ξ_t)`-conditional-expectation identities Eq. (5.16) and Eq. (5.17),
     yielding the vanishing conditional difference
     `𝔼[Z_{t,T} (I(λ(0, x₀) ξ_t Z_{t,T}) - I(λ(t, X^*_t) Z_{t,T})) | σ(ξ_t)] = 0` a.s.
   - General-start `[t₀, T)` and `t₀ = 0` simultaneous-in-time multiplicative homogeneity:
     `λ(t, X^*_t) = λ(t₀, x₀) Z_{t₀, t}` and `λ(t, X^*_t) = λ(0, x₀) ξ_t` almost surely, on both
     `discountedDom L M` and the `L = 0` domain `dualDom 0 M`.
2. **Economic shadow-price interpretation (line 979)**:
   - `𝔼[U(X^*_T) | ℱ t] = dualValueFun M U t (X^*_t) = expectedRealVal M U t (λ(t, X^*_t))` a.s.,
     strictly decreasing in the shadow price `λ(t, X^*_t)`.
3. **Theorem 4.4 & deterministic feedback control `Π`**:
   - `feedbackPortfolioMap` defined directly from `dynConjDual` (`λ`) and `deriv (dynConjPoint)`
     (`∂_y i`), matching `dualOptimalPortfolio` on `discountedDom L M t` (with exact `-σ⁻¹ θ ...`
     coincidence under `M.vol.IsSymm`, including all `d = 1` markets).
   - Automatic `C^∞` smoothness of `ξ ↦ i(t, λ(0, x₀) ξ)` on `(0, ∞)` without extra hypotheses,
     terminal wealth `X^*_T = I(λ(0, x₀) ξ_T)`, dynamic conjugate wealth representation
     `X^*_t = i(t, λ(0, x₀) ξ_t) = i(t, λ(t, X^*_t))`, and feedback portfolio
     `π^*_t = Π(t, X^*_t)` on `[0, T)`.
4. **Section 6 stochastic process specialization**:
   - Closed-form dynamic multiplier homogeneity, optimal wealth `X^*_t`, and feedback portfolio
     `π^*_t` for `benchmarkUtility` and the concrete 1D market `benchmarkMarket`.

## Main declarations

* `eq_of_integral_pricingRatio_mul_conjPoint_sub_eq_zero`,
  `condExp_comap_pricingKernel_optimalWealthProcess_zero`,
  `condExp_comap_pricingKernel_optimalWealthProcess_dynConjDual`,
  `condExp_comap_pricingKernel_conjPoint_sub_eq_zero`.
* `dualMultiplier_optimalWealthProcess_ae`, `dynConjDual_optimalWealthProcess_ae`,
  `dynConjDual_optimalWealthProcess_zero_ae`,
  `dynConjDual_optimalWealthProcess_zero_simultaneous_ae`,
  `dynConjDual_optimalWealthProcess_zero_dualDom_ae`.
* `strictAntiOn_expectedRealVal`, `condExp_realVal_optimalWealthProcess_terminal`.
* `feedbackPortfolioMap`, `feedbackPortfolioMap_def`,
  `feedbackPortfolioMap_eq_inv_of_isSymm`, `feedbackPortfolioMap_eq_dualOptimalPortfolio`,
  `feedbackPortfolioMap_eq_dualOptimalPortfolio_dualDom_zero`,
  `contDiffOn_dynConjPoint_mul_pricingKernel`,
  `optimal_wealth_and_portfolio_representation`,
  `optimal_wealth_and_portfolio_representation_dualDom_zero`.
* `benchmarkUtility_optimalWealthProcess_ae`, `benchmarkUtility_feedbackPortfolioMap`,
  `benchmarkMarket_optimal_process_representation`.

## Source correspondence

* Theorem 4.3(ii), Eq. (5.16), Eq. (5.17):
  `eq_of_integral_pricingRatio_mul_conjPoint_sub_eq_zero`,
  `condExp_comap_pricingKernel_optimalWealthProcess_zero`,
  `condExp_comap_pricingKernel_optimalWealthProcess_dynConjDual`,
  `condExp_comap_pricingKernel_conjPoint_sub_eq_zero`,
  `dualMultiplier_optimalWealthProcess_ae`, `dynConjDual_optimalWealthProcess_ae`,
  `dynConjDual_optimalWealthProcess_zero_ae`,
  `dynConjDual_optimalWealthProcess_zero_simultaneous_ae`,
  `dynConjDual_optimalWealthProcess_zero_dualDom_ae`.
* Economic shadow-price remark (`main.tex`, line 979):
  `strictAntiOn_expectedRealVal`, `condExp_realVal_optimalWealthProcess_terminal`.
* Theorem 4.4 and deterministic feedback map `Π`:
  `feedbackPortfolioMap`, `feedbackPortfolioMap_eq_inv_of_isSymm`,
  `feedbackPortfolioMap_eq_dualOptimalPortfolio`,
  `contDiffOn_dynConjPoint_mul_pricingKernel`,
  `optimal_wealth_and_portfolio_representation`,
  `optimal_wealth_and_portfolio_representation_dualDom_zero`.
* Section 6 stochastic process specialization:
  `benchmarkUtility_optimalWealthProcess_ae`, `benchmarkUtility_feedbackPortfolioMap`,
  `benchmarkMarket_optimal_process_representation`.

## Formalization notes

See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

/-! ### Private Helpers -/

private lemma exists_measurable_eqOn_conjPoint_dm {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ z : ℝ, 0 < z → conjPoint U z = g z := by
  let hsub : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ conjPoint U x.1
  have hanti : Antitone hsub := fun x y hxy ↦ antitoneOn_conjPoint hU hInada x.2 y.2 hxy
  refine ⟨fun z ↦ if hz : z ∈ Set.Ioi (0 : ℝ) then hsub ⟨z, hz⟩ else 0,
    Measurable.dite hanti.measurable measurable_const measurableSet_Ioi, fun z hz ↦ ?_⟩
  simp [hsub, hz]

private lemma exists_measurable_eqOn_realVal_conjPoint_dm {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ z : ℝ, 0 < z → realVal U (conjPoint U z) = g z := by
  let hsub : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ concaveEnvReal U (conjPoint U x.1)
  have hanti : Antitone hsub := fun x y hxy ↦
    (strictMonoOn_concaveEnvReal hU).monotoneOn
      (conjPoint_mem_effDom hU hInada y.2) (conjPoint_mem_effDom hU hInada x.2)
      (antitoneOn_conjPoint hU hInada x.2 y.2 hxy)
  refine ⟨fun z ↦ if hz : z ∈ Set.Ioi (0 : ℝ) then hsub ⟨z, hz⟩ else 0,
    Measurable.dite hanti.measurable measurable_const measurableSet_Ioi, fun z hz ↦ ?_⟩
  simp only [Set.mem_Ioi, hz, ↓reduceDIte, hsub]
  exact (concaveEnvReal_conjPoint_eq hU hInada hz).symm

private lemma pricingRatio_zero_eq_pricingKernel_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, pricingRatio M W 0 s ω = pricingKernel M W s ω := by
  filter_upwards [pricingKernel_zero_ae_eq_one M hW] with ω h0 s
  rw [pricingRatio_apply, show pricingKernel M W 0 ω = 1 from h0, div_one]

private lemma pricingRatio_mul_pricingRatio_dm (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ t T : ℝ≥0) (ω : Ω) :
    pricingRatio M W t₀ t ω * pricingRatio M W t T ω = pricingRatio M W t₀ T ω := by
  simp only [pricingRatio_apply]
  field_simp [(pricingKernel_pos M W t ω).ne', (pricingKernel_pos M W t₀ ω).ne']

/-! ### 1. Conditional-Expectation Uniqueness and Multiplicative Homogeneity -/

section Homogeneity

/-- Uniqueness of the positive multiplier from a vanishing weighted dual difference: if `a, b > 0`
and `𝔼[Z_{t,T} (I(a Z_{t,T}) - I(b Z_{t,T}))] = 0` for `t < T = M.horizon`, then `a = b`. -/
theorem eq_of_integral_pricingRatio_mul_conjPoint_sub_eq_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hzero : ∫ ω, pricingRatio M W t T ω *
      (conjPoint U (a * pricingRatio M W t T ω) -
        conjPoint U (b * pricingRatio M W t T ω)) ∂P = 0) :
    a = b := by
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
  have hsub : (fun ω ↦ pricingRatio M W t T ω *
      (conjPoint U (a * pricingRatio M W t T ω) - conjPoint U (b * pricingRatio M W t T ω))) =
      fun ω ↦ pricingRatio M W t T ω * conjPoint U (a * pricingRatio M W t T ω) -
        pricingRatio M W t T ω * conjPoint U (b * pricingRatio M W t T ω) := by
    ext ω; ring
  rw [hsub, integral_sub
    (integrable_pricingRatio_mul_conjPoint M hW hU hInada hPoly ht.le ha)
    (integrable_pricingRatio_mul_conjPoint M hW hU hInada hPoly ht.le hb),
    integral_pricingRatio_mul_conjPoint_eq_dualExpectation M hW hθ hU hInada hT ht ha,
    integral_pricingRatio_mul_conjPoint_eq_dualExpectation M hW hθ hU hInada hT ht hb,
    sub_eq_zero] at hzero
  exact (strictAntiOn_dualExpectation M hU hInada hPoly hθ htH).injOn ha hb hzero

/-- General-start simultaneous multiplicative homogeneity of `dualMultiplier` (`Y`) along the
optimal wealth process: for `t₀ < T = M.horizon` and `x₀ ∈ discountedDom L M t₀`, simultaneously
for all `t ∈ [t₀, T)` almost surely, `X^*_t ∈ discountedDom L M t` and
`Y(t, X^*_t) = Y(t₀, x₀) Z_{t₀, t}`. -/
theorem dualMultiplier_optimalWealthProcess_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M (t₀ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico t₀ T,
      optimalWealthProcess M U hW hθ t₀ T x₀ t ω ∈ discountedDom L M (t : ℝ) ∧
        dualMultiplier M U (t : ℝ) (optimalWealthProcess M U hW hθ t₀ T x₀ t ω) =
          dualMultiplier M U (t₀ : ℝ) x₀ * pricingRatio M W t₀ t ω := by
  have ht₀H : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hy₀ : 0 < dualMultiplier M U (t₀ : ℝ) x₀ :=
    dualMultiplier_pos M hU hInada hPoly hθ ht₀H hx₀
  filter_upwards [optimalWealthProcess_eq_dualExpectation_ae M hW hc hθ hU hInada hPoly hT ht₀ hx₀]
    with ω hX t ht
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht.2)
  have hypos : 0 < dualMultiplier M U (t₀ : ℝ) x₀ * pricingRatio M W t₀ t ω :=
    mul_pos hy₀ (pricingRatio_pos M W t₀ t ω)
  rw [hX t ht]
  exact ⟨dualExpectation_mem_discountedDom M hU hInada hPoly hθ htH hypos,
    dualMultiplier_dualExpectation M hU hInada hPoly hθ htH hypos⟩

/-- General-start simultaneous multiplicative homogeneity of `dynConjDual` (`λ`) along the optimal
wealth process: for `t₀ < T = M.horizon`, `x₀ ∈ discountedDom L M t₀`, and any `u` agreeing with
`dualValueFun M U` on `discountedDom L M t` for all `t ∈ [t₀, T)`, simultaneously for all
`t ∈ [t₀, T)` almost surely, `X^*_t ∈ discountedDom L M t` and
`λ(t, X^*_t) = λ(t₀, x₀) Z_{t₀, t}`. -/
theorem dynConjDual_optimalWealthProcess_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {t₀ T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (ht₀ : t₀ < T)
    (hu : ∀ t ∈ Set.Ico t₀ T, Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ))
      (discountedDom L M (t : ℝ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M (t₀ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico t₀ T,
      optimalWealthProcess M U hW hθ t₀ T x₀ t ω ∈ discountedDom L M (t : ℝ) ∧
        dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ t₀ T x₀ t ω) =
          dynConjDual U M.horizon (discountedDom L M) u (t₀ : ℝ) x₀ *
            pricingRatio M W t₀ t ω := by
  have ht₀H : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u (t₀ : ℝ) x₀ =
      dualMultiplier M U (t₀ : ℝ) x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ ht₀H (hu t₀ ⟨le_rfl, ht₀⟩) hx₀
  filter_upwards [dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT ht₀ hx₀]
    with ω hω t ht
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht.2)
  obtain ⟨hmem, hYeq⟩ := hω t ht
  refine ⟨hmem, ?_⟩
  rw [dynConjDual_discountedDom M hU hInada hPoly hθ htH (hu t ht) hmem, hlam₀, hYeq]

/-- `σ(ξ_t)`-conditional-expectation representation of the optimal wealth process starting at
`t₀ = 0`: `X^*_t = 𝔼[Z_{t,T} I(λ(0, x₀) ξ_t Z_{t,T}) | σ(ξ_t)]` almost surely. -/
theorem condExp_comap_pricingKernel_optimalWealthProcess_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu₀ : Set.EqOn (u 0) (dualValueFun M U 0) (discountedDom L M 0))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T) :
    optimalWealthProcess M U hW hθ 0 T x₀ t =ᵐ[P]
      P[fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ *
          pricingKernel M W t ω * pricingRatio M W t T ω) |
        MeasurableSpace.comap (pricingKernel M W t) inferInstance] := by
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u 0 x₀ = dualMultiplier M U 0 x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ h0H hu₀ hx₀
  have hy₀ : 0 < dualMultiplier M U 0 x₀ := dualMultiplier_pos M hU hInada hPoly hθ h0H hx₀
  have hce := condExp_comap_pricingKernel_pricingRatio_mul_conjPoint M hW hθ hU hInada hPoly hT ht
    hy₀
  rw [hlam₀]
  filter_upwards [optimalWealthProcess_eq_dualExpectation_ae M hW hc hθ hU hInada hPoly hT hTpos
      hx₀, pricingRatio_zero_eq_pricingKernel_ae M hW, hce] with ω hX hZ0 hceω
  rw [hX t ⟨zero_le, ht⟩, NNReal.coe_zero, hZ0 t, ← hceω]

/-- `σ(ξ_t)`-conditional-expectation identity for the dynamic Lagrange multiplier along the optimal
wealth process: `X^*_t = 𝔼[Z_{t,T} I(λ(t, X^*_t) Z_{t,T}) | σ(ξ_t)]` almost surely. -/
theorem condExp_comap_pricingKernel_optimalWealthProcess_dynConjDual (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu₀ : Set.EqOn (u 0) (dualValueFun M U 0) (discountedDom L M 0))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T)
    (hut : Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ)) (discountedDom L M (t : ℝ))) :
    optimalWealthProcess M U hW hθ 0 T x₀ t =ᵐ[P]
      P[fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω) * pricingRatio M W t T ω) |
        MeasurableSpace.comap (pricingKernel M W t) inferInstance] := by
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u 0 x₀ = dualMultiplier M U 0 x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ h0H hu₀ hx₀
  have hae_lam : ∀ᵐ ω ∂P,
      dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω) =
        dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * pricingKernel M W t ω := by
    filter_upwards [dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀,
      pricingRatio_zero_eq_pricingKernel_ae M hW] with ω hω hZ0
    obtain ⟨hmem, hYeq⟩ := hω t ⟨zero_le, ht⟩
    rw [dynConjDual_discountedDom M hU hInada hPoly hθ htH hut hmem, hlam₀, hYeq, NNReal.coe_zero,
      hZ0 t]
  have hae_fn : (fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ *
          pricingKernel M W t ω * pricingRatio M W t T ω)) =ᵐ[P]
      fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω) * pricingRatio M W t T ω) := by
    filter_upwards [hae_lam] with ω hω
    rw [hω]
  exact (condExp_comap_pricingKernel_optimalWealthProcess_zero M hW hc hθ hU hInada hPoly hT hTpos
    hu₀ hx₀ ht).trans (condExp_congr_ae hae_fn)

/-- Vanishing `σ(ξ_t)`-conditional expectation of the weighted dual difference:
`𝔼[Z_{t,T} (I(λ(0, x₀) ξ_t Z_{t,T}) - I(λ(t, X^*_t) Z_{t,T})) | σ(ξ_t)] = 0` almost surely. -/
theorem condExp_comap_pricingKernel_conjPoint_sub_eq_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu₀ : Set.EqOn (u 0) (dualValueFun M U 0) (discountedDom L M 0))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T)
    (hut : Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ)) (discountedDom L M (t : ℝ))) :
    P[fun ω ↦ pricingRatio M W t T ω *
        (conjPoint U (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ *
            pricingKernel M W t ω * pricingRatio M W t T ω) -
          conjPoint U (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) * pricingRatio M W t T ω)) |
        MeasurableSpace.comap (pricingKernel M W t) inferInstance] =ᵐ[P] 0 := by
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u 0 x₀ = dualMultiplier M U 0 x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ h0H hu₀ hx₀
  have hzero : (fun ω ↦ pricingRatio M W t T ω *
        (conjPoint U (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ *
            pricingKernel M W t ω * pricingRatio M W t T ω) -
          conjPoint U (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) * pricingRatio M W t T ω))) =ᵐ[P] 0 := by
    filter_upwards [dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀,
      pricingRatio_zero_eq_pricingKernel_ae M hW] with ω hω hZ0
    obtain ⟨hmem, hYeq⟩ := hω t ⟨zero_le, ht⟩
    simp only [Pi.zero_apply]
    rw [dynConjDual_discountedDom M hU hInada hPoly hθ htH hut hmem, hlam₀, hYeq, NNReal.coe_zero,
      hZ0 t, sub_self, mul_zero]
  exact (condExp_congr_ae hzero).trans (by rw [condExp_zero])

/-- Simultaneous-in-time multiplicative homogeneity at `t₀ = 0`: for `0 < T = M.horizon` and
`x₀ ∈ discountedDom L M 0`, almost surely for all `t ∈ [0, T)`, `X^*_t ∈ discountedDom L M t` and
`λ(t, X^*_t) = λ(0, x₀) ξ_t`. -/
theorem dynConjDual_optimalWealthProcess_zero_simultaneous_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu : ∀ t ∈ Set.Ico (0 : ℝ≥0) T, Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ))
      (discountedDom L M (t : ℝ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalWealthProcess M U hW hθ 0 T x₀ t ω ∈ discountedDom L M (t : ℝ) ∧
        dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) =
          dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * pricingKernel M W t ω := by
  filter_upwards [dynConjDual_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hu hx₀,
    pricingRatio_zero_eq_pricingKernel_ae M hW] with ω hω hZ0 t ht
  obtain ⟨hmem, heq⟩ := hω t ht
  refine ⟨hmem, ?_⟩
  simpa only [NNReal.coe_zero, hZ0 t] using heq

/-- Fixed-time multiplicative homogeneity at `t₀ = 0`: for `0 < T = M.horizon`, `t < T`, and
`x₀ ∈ discountedDom L M 0`, `λ(t, X^*_t) = λ(0, x₀) ξ_t` almost surely. -/
theorem dynConjDual_optimalWealthProcess_zero_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu₀ : Set.EqOn (u 0) (dualValueFun M U 0) (discountedDom L M 0))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T)
    (hut : Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ)) (discountedDom L M (t : ℝ))) :
    ∀ᵐ ω ∂P,
      dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω) =
        dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * pricingKernel M W t ω := by
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u 0 x₀ = dualMultiplier M U 0 x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ h0H hu₀ hx₀
  filter_upwards [dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀,
    pricingRatio_zero_eq_pricingKernel_ae M hW] with ω hω hZ0
  obtain ⟨hmem, hYeq⟩ := hω t ⟨zero_le, ht⟩
  rw [dynConjDual_discountedDom M hU hInada hPoly hθ htH hut hmem, hlam₀, hYeq, NNReal.coe_zero,
    hZ0 t]

/-- Multiplicative homogeneity specialized to the `L = 0` domain `dualDom 0 M = (0, ∞)`:
simultaneously for all `t ∈ [0, T)` almost surely, `X^*_t ∈ dualDom 0 M` and
`λ(t, X^*_t) = λ(0, x₀) ξ_t`. -/
theorem dynConjDual_optimalWealthProcess_zero_dualDom_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu : ∀ t ∈ Set.Ico (0 : ℝ≥0) T, Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ))
      (dualDom 0 M))
    {x₀ : ℝ} (hx₀ : x₀ ∈ dualDom 0 M) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalWealthProcess M U hW hθ 0 T x₀ t ω ∈ dualDom 0 M ∧
        dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) =
          dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u 0 x₀ * pricingKernel M W t ω := by
  have hdom : discountedDom 0 M = fun _ ↦ dualDom 0 M := by
    ext t x
    rw [discountedDom_zero_eq_Ioi, dualDom_zero_eq_Ioi]
  have hu' : ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ)) (discountedDom 0 M (t : ℝ)) := by
    intro t ht; simpa only [hdom] using hu t ht
  have hx₀' : x₀ ∈ discountedDom 0 M 0 := by simpa only [hdom] using hx₀
  simpa only [hdom] using
    dynConjDual_optimalWealthProcess_zero_simultaneous_ae M hW hc hθ hU hInada hPoly hT hTpos hu'
      hx₀'

end Homogeneity

/-! ### 2. Economic Shadow-Price Interpretation -/

section ShadowPrice

/-- `y ↦ expectedRealVal M U t y` is strictly decreasing on `(0, ∞)` for `t < M.horizon`:
a higher shadow price `λ(t, X^*_t)` strictly lowers the conditional expected utility. -/
theorem strictAntiOn_expectedRealVal (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    StrictAntiOn (expectedRealVal M U t) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [expectedRealVal_eq_expectedConcaveEnv M hU hInada t hy₁,
    expectedRealVal_eq_expectedConcaveEnv M hU hInada t hy₂]
  have h1 : expectedConcaveEnv M U t y₁ = dualValueFun M U t (dualExpectation M U t y₁) := by
    rw [dualValueFun_def, dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy₁]
  have h2 : expectedConcaveEnv M U t y₂ = dualValueFun M U t (dualExpectation M U t y₂) := by
    rw [dualValueFun_def, dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy₂]
  rw [h1, h2]
  exact strictMonoOn_dualValueFun M hU hInada hPoly hθ ht
    (dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy₂)
    (dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy₁)
    (strictAntiOn_dualExpectation M hU hInada hPoly hθ ht hy₁ hy₂ hlt)

/-- Conditional expected optimal utility identity: for `t < T = M.horizon` and
`x₀ ∈ discountedDom L M 0`,
`𝔼[U(X^*_T) | ℱ t] = dualValueFun M U t (X^*_t) = expectedRealVal M U t (Y(t, X^*_t))` a.s. -/
theorem condExp_realVal_optimalWealthProcess_terminal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (hTpos : (0 : ℝ≥0) < T) {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T) :
    P[fun ω ↦ realVal U (optimalWealthProcess M U hW hθ 0 T x₀ T ω) | ℱ t] =ᵐ[P]
        (fun ω ↦ dualValueFun M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) ∧
      (fun ω ↦ dualValueFun M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) =ᵐ[P]
        (fun ω ↦ expectedRealVal M U (t : ℝ)
          (dualMultiplier M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω))) := by
  have := hW.isProbabilityMeasure
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
  set y₀ : ℝ := dualMultiplier M U 0 x₀
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ h0H hx₀
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_eqOn_realVal_conjPoint_dm hU hInada
  let f : ℝ × ℝ → ℝ := fun p ↦ g (y₀ * (p.1 * p.2))
  have hf_meas : Measurable f :=
    hgm.comp (measurable_const.mul (measurable_fst.mul measurable_snd))
  have hX : Measurable[ℱ t] (pricingRatio M W 0 t) :=
    measurable_pricingRatio_filtration M hW zero_le
  have hY : Measurable (pricingRatio M W t T) := by
    rw [pricingRatio_def]
    exact ((pricingKernel_measurable M hW T).mono (ℱ.le T) le_rfl).div
      ((pricingKernel_measurable M hW t).mono (ℱ.le t) le_rfl)
  have hae_term : (fun ω ↦ realVal U (optimalWealthProcess M U hW hθ 0 T x₀ T ω)) =ᵐ[P]
      fun ω ↦ f (pricingRatio M W 0 t ω, pricingRatio M W t T ω) := by
    filter_upwards [optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀]
      with ω hω
    dsimp only [f]
    rw [hω, NNReal.coe_zero, pricingRatio_mul_pricingRatio_dm,
      hgeq _ (mul_pos hy₀ (pricingRatio_pos M W 0 T ω))]
  have hint_f : Integrable (fun ω ↦ f (pricingRatio M W 0 t ω, pricingRatio M W t T ω)) P := by
    have heq_f : (fun ω ↦ f (pricingRatio M W 0 t ω, pricingRatio M W t T ω)) =
        fun ω ↦ realVal U (conjPoint U (y₀ * pricingRatio M W 0 T ω)) := by
      ext ω; dsimp only [f]
      rw [pricingRatio_mul_pricingRatio_dm,
        ← hgeq _ (mul_pos hy₀ (pricingRatio_pos M W 0 T ω))]
    rw [heq_f]
    exact integrable_realVal_conjPoint_pricingRatio M hW hU hInada hPoly hTpos.le hy₀
  have hce_f := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le t) hX hY
    (indep_pricingRatio M hW ht.le) hf_meas.stronglyMeasurable hint_f
  have hce1 : P[fun ω ↦ realVal U (optimalWealthProcess M U hW hθ 0 T x₀ T ω) | ℱ t] =ᵐ[P]
      fun ω ↦ dualValueFun M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω) := by
    refine (condExp_congr_ae hae_term).trans ?_
    filter_upwards [hce_f,
      dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀]
      with ω hceω hYω
    rw [hceω, integral_map hY.aemeasurable
      (show Measurable (fun z : ℝ ↦ f (pricingRatio M W 0 t ω, z)) from
        hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    have hZpos : 0 < pricingRatio M W 0 t ω := pricingRatio_pos M W 0 t ω
    have hypos : 0 < y₀ * pricingRatio M W 0 t ω := mul_pos hy₀ hZpos
    have hint_eq : ∫ ω', f (pricingRatio M W 0 t ω, pricingRatio M W t T ω') ∂P =
        expectedRealVal M U (t : ℝ) (y₀ * pricingRatio M W 0 t ω) := by
      calc ∫ ω', f (pricingRatio M W 0 t ω, pricingRatio M W t T ω') ∂P
          = ∫ ω', realVal U (conjPoint U
              ((y₀ * pricingRatio M W 0 t ω) * pricingRatio M W t T ω')) ∂P := by
            refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
            dsimp only [f]
            rw [← hgeq _ (mul_pos hy₀ (mul_pos hZpos (pricingRatio_pos M W t T ω'))), mul_assoc]
        _ = expectedRealVal M U (t : ℝ) (y₀ * pricingRatio M W 0 t ω) :=
            integral_realVal_conjPoint_eq_expectedRealVal M hW hθ hU hInada hT ht hypos
    rw [hint_eq, expectedRealVal_eq_expectedConcaveEnv M hU hInada (t : ℝ) hypos,
      dualValueFun_def, (hYω t ⟨zero_le, ht⟩).2, NNReal.coe_zero]
  have hce2 : (fun ω ↦ dualValueFun M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) =ᵐ[P]
      fun ω ↦ expectedRealVal M U (t : ℝ)
        (dualMultiplier M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) := by
    filter_upwards [dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀]
      with ω hYω
    have hypos : 0 < dualMultiplier M U (t : ℝ) (optimalWealthProcess M U hW hθ 0 T x₀ t ω) :=
      dualMultiplier_pos M hU hInada hPoly hθ htH (hYω t ⟨zero_le, ht⟩).1
    rw [dualValueFun_def, expectedRealVal_eq_expectedConcaveEnv M hU hInada (t : ℝ) hypos]
  exact ⟨hce1, hce2⟩

end ShadowPrice

/-! ### 3. Optimal Wealth Representation and Deterministic Feedback Control `\boldsymbol{\Pi}` -/

section FeedbackControl

/-- Deterministic feedback portfolio map
`\boldsymbol{\Pi}(t, x) = -(\sigma^\top)^{-1} \theta \lambda(t, x) \partial_y i(t, \lambda(t, x))`
defined directly in terms of `dynConjDual` (`λ`) and `dynConjPoint` (`i`), using `M.vol.transpose⁻¹`
for non-symmetric volatility matrices `σ`. -/
def feedbackPortfolioMap (M : BlackScholesMarket d) (U : ℝ → EReal)
    (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let lam := dynConjDual U M.horizon D u t x
  let di := deriv (dynConjPoint U M.horizon D u t) lam
  WithLp.toLp 2 (M.vol.transpose⁻¹.mulVec (-(lam * di) • M.marketPriceOfRisk.ofLp))

/-- Definitional unfolding of `feedbackPortfolioMap`. -/
theorem feedbackPortfolioMap_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    feedbackPortfolioMap M U D u t x =
      WithLp.toLp 2 (M.vol.transpose⁻¹.mulVec
        (-(dynConjDual U M.horizon D u t x *
          deriv (dynConjPoint U M.horizon D u t) (dynConjDual U M.horizon D u t x)) •
          M.marketPriceOfRisk.ofLp)) := by rfl

/-- When the volatility matrix `σ` is symmetric (in particular in every 1-dimensional market),
`feedbackPortfolioMap` coincides literally with `-σ⁻¹ θ λ(t, x) ∂_y i(t, λ(t, x))`. -/
theorem feedbackPortfolioMap_eq_inv_of_isSymm (M : BlackScholesMarket d) (hsym : M.vol.IsSymm)
    (U : ℝ → EReal) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    feedbackPortfolioMap M U D u t x =
      WithLp.toLp 2 (M.vol⁻¹.mulVec
        (-(dynConjDual U M.horizon D u t x *
          deriv (dynConjPoint U M.horizon D u t) (dynConjDual U M.horizon D u t x)) •
          M.marketPriceOfRisk.ofLp)) := by
  rw [feedbackPortfolioMap_def M, hsym.eq]

/-- On `discountedDom L M t`, the dynamic-conjugate feedback control `feedbackPortfolioMap` agrees
with `dualOptimalPortfolio`. -/
theorem feedbackPortfolioMap_eq_dualOptimalPortfolio (M : BlackScholesMarket d) {U : ℝ → EReal}
    {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hx : x ∈ discountedDom L M t) :
    feedbackPortfolioMap M U (discountedDom L M) u t x = dualOptimalPortfolio M U t x := by
  have hy : 0 < dualMultiplier M U t x := dualMultiplier_pos M hU hInada hPoly hθ ht hx
  have hlam : dynConjDual U M.horizon (discountedDom L M) u t x = dualMultiplier M U t x :=
    dynConjDual_discountedDom M hU hInada hPoly hθ ht hu hx
  have hderiv : deriv (dynConjPoint U M.horizon (discountedDom L M) u t) (dualMultiplier M U t x) =
      deriv (dualExpectation M U t) (dualMultiplier M U t x) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hy] with w hw
    exact dynConjPoint_discountedDom M hU hInada hPoly hθ ht hu hw
  rw [feedbackPortfolioMap_def, dualOptimalPortfolio_def, hlam, hderiv]

/-- Specialization of `feedbackPortfolioMap_eq_dualOptimalPortfolio` to the `L = 0` domain
`dualDom 0 M = (0, ∞)`. -/
theorem feedbackPortfolioMap_eq_dualOptimalPortfolio_dualDom_zero (M : BlackScholesMarket d)
    {U : ℝ → EReal} (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (dualDom 0 M))
    (hx : x ∈ dualDom 0 M) :
    feedbackPortfolioMap M U (fun _ ↦ dualDom 0 M) u t x = dualOptimalPortfolio M U t x := by
  have hdom : discountedDom 0 M = fun _ ↦ dualDom 0 M := by
    ext s z; rw [discountedDom_zero_eq_Ioi, dualDom_zero_eq_Ioi]
  rw [← hdom]
  exact feedbackPortfolioMap_eq_dualOptimalPortfolio M hU hInada hPoly hθ ht
    (by simpa only [hdom] using hu) (by simpa only [hdom] using hx)

/-- Automatic `C^∞` smoothness of `ξ ↦ i(t, λ(0, x₀) ξ)` on `(0, ∞)` for `t < M.horizon`
and `x₀ ∈ discountedDom L M 0`, removing any extra `C²`-in-`ξ_t` differentiability hypothesis. -/
theorem contDiffOn_dynConjPoint_mul_pricingKernel (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t x₀ : ℝ}
    (ht : t < M.horizon) (hu₀ : Set.EqOn (u 0) (dualValueFun M U 0) (discountedDom L M 0))
    (hut : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hx₀ : x₀ ∈ discountedDom L M 0) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ ↦ dynConjPoint U M.horizon (discountedDom L M) u t
        (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * ξ))
      (Set.Ioi 0) := by
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u 0 x₀ = dualMultiplier M U 0 x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ M.horizon_pos hu₀ hx₀
  have hy₀ : 0 < dualMultiplier M U 0 x₀ :=
    dualMultiplier_pos M hU hInada hPoly hθ M.horizon_pos hx₀
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ ↦ dualExpectation M U t (dualMultiplier M U 0 x₀ * ξ)) (Set.Ioi 0) :=
    (contDiffOn_dualExpectation M hU hInada hPoly hθ ht).comp
      (contDiffOn_const.mul contDiffOn_id) fun ξ hξ ↦ mul_pos hy₀ hξ
  refine hcd.congr fun ξ hξ ↦ ?_
  rw [hlam₀]
  exact dynConjPoint_discountedDom M hU hInada hPoly hθ ht hut (mul_pos hy₀ hξ)

/-- Optimal wealth and deterministic feedback portfolio representation on `discountedDom L M`
without extra differentiability assumptions: terminal wealth identity `X^*_T = I(λ(0, x₀) ξ_T)`,
automatic `C^∞` regularity of `ξ ↦ i(t, λ(0, x₀) ξ)` on `(0, ∞)`, simultaneous dynamic conjugate
wealth representation `X^*_t = i(t, λ(0, x₀) ξ_t) = i(t, λ(t, X^*_t))` on `[0, T)`, and
simultaneous deterministic feedback portfolio representation `π^*_t = Π(t, X^*_t)` on `[0, T)`. -/
theorem optimal_wealth_and_portfolio_representation (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu : ∀ t ∈ Set.Ico (0 : ℝ≥0) T, Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ))
      (discountedDom L M (t : ℝ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) :
    (optimalWealthProcess M U hW hθ 0 T x₀ T =ᵐ[P]
      fun ω ↦ conjPoint U (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ *
        pricingKernel M W T ω)) ∧
    (∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun ξ ↦ dynConjPoint U M.horizon (discountedDom L M) u (t : ℝ)
          (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * ξ))
        (Set.Ioi 0)) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalWealthProcess M U hW hθ 0 T x₀ t ω =
        dynConjPoint U M.horizon (discountedDom L M) u (t : ℝ)
          (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * pricingKernel M W t ω) ∧
      optimalWealthProcess M U hW hθ 0 T x₀ t ω =
        dynConjPoint U M.horizon (discountedDom L M) u (t : ℝ)
          (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω))) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalPortfolio M U W 0 T x₀ t ω =
        feedbackPortfolioMap M U (discountedDom L M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) := by
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have hu₀ : Set.EqOn (u 0) (dualValueFun M U 0) (discountedDom L M 0) :=
    by simpa only [NNReal.coe_zero] using hu 0 ⟨le_rfl, hTpos⟩
  have hlam₀ : dynConjDual U M.horizon (discountedDom L M) u 0 x₀ = dualMultiplier M U 0 x₀ :=
    dynConjDual_discountedDom M hU hInada hPoly hθ h0H hu₀ hx₀
  have hy₀ : 0 < dualMultiplier M U 0 x₀ := dualMultiplier_pos M hU hInada hPoly hθ h0H hx₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀,
      pricingRatio_zero_eq_pricingKernel_ae M hW] with ω hterm hZ0
    rw [hterm, NNReal.coe_zero, hlam₀, hZ0 T]
  · intro t ht
    have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht.2)
    exact contDiffOn_dynConjPoint_mul_pricingKernel M hU hInada hPoly hθ htH hu₀ (hu t ht) hx₀
  · filter_upwards [optimalWealthProcess_eq_dualExpectation_ae M hW hc hθ hU hInada hPoly hT hTpos
        hx₀,
      dynConjDual_optimalWealthProcess_zero_simultaneous_ae M hW hc hθ hU hInada hPoly hT hTpos hu
        hx₀,
      pricingRatio_zero_eq_pricingKernel_ae M hW] with ω hX hlam hZ0 t ht
    have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht.2)
    have hpos : 0 < dualMultiplier M U 0 x₀ * pricingKernel M W t ω :=
      mul_pos hy₀ (pricingKernel_pos M W t ω)
    have hXt : optimalWealthProcess M U hW hθ 0 T x₀ t ω =
        dynConjPoint U M.horizon (discountedDom L M) u (t : ℝ)
          (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * pricingKernel M W t ω) := by
      rw [hX t ht, NNReal.coe_zero, hZ0 t, hlam₀,
        dynConjPoint_discountedDom M hU hInada hPoly hθ htH (hu t ht) hpos]
    exact ⟨hXt, by rw [(hlam t ht).2]; exact hXt⟩
  · filter_upwards [optimalPortfolio_eq_feedback_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀,
      dualMultiplier_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT hTpos hx₀]
      with ω hπ hdom t ht
    have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht.2)
    rw [hπ t ht, feedbackPortfolioMap_eq_dualOptimalPortfolio M hU hInada hPoly hθ htH (hu t ht)
      (hdom t ht).1]

/-- Under symmetric volatility `M.vol.IsSymm` (in particular for `d = 1`), the optimal portfolio
satisfies the literal formula
`π^*_t = -σ⁻¹ θ λ(t, X^*_t) ∂_y i(t, λ(t, X^*_t))` simultaneously for all `t ∈ [0, T)` a.s. -/
theorem optimalPortfolio_eq_inv_vol_of_isSymm_ae (M : BlackScholesMarket d) (hsym : M.vol.IsSymm)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu : ∀ t ∈ Set.Ico (0 : ℝ≥0) T, Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ))
      (discountedDom L M (t : ℝ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalPortfolio M U W 0 T x₀ t ω =
        WithLp.toLp 2 (M.vol⁻¹.mulVec
          (-(dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
              (optimalWealthProcess M U hW hθ 0 T x₀ t ω) *
            deriv (dynConjPoint U M.horizon (discountedDom L M) u (t : ℝ))
              (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
                (optimalWealthProcess M U hW hθ 0 T x₀ t ω))) •
            M.marketPriceOfRisk.ofLp)) := by
  have hrep := (optimal_wealth_and_portfolio_representation M hW hc hθ hU hInada hPoly hT hTpos hu
    hx₀).2.2.2
  filter_upwards [hrep] with ω hω t ht
  rw [hω t ht, feedbackPortfolioMap_eq_inv_of_isSymm M hsym]

/-- Optimal wealth and deterministic feedback portfolio representation specialized to the `L = 0`
domain `dualDom 0 M = (0, ∞)`. -/
theorem optimal_wealth_and_portfolio_representation_dualDom_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {u : ℝ → ℝ → ℝ} {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    (hu : ∀ t ∈ Set.Ico (0 : ℝ≥0) T, Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ))
      (dualDom 0 M))
    {x₀ : ℝ} (hx₀ : x₀ ∈ dualDom 0 M) :
    (optimalWealthProcess M U hW hθ 0 T x₀ T =ᵐ[P]
      fun ω ↦ conjPoint U (dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u 0 x₀ *
        pricingKernel M W T ω)) ∧
    (∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun ξ ↦ dynConjPoint U M.horizon (fun _ ↦ dualDom 0 M) u (t : ℝ)
          (dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u 0 x₀ * ξ))
        (Set.Ioi 0)) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalWealthProcess M U hW hθ 0 T x₀ t ω =
        dynConjPoint U M.horizon (fun _ ↦ dualDom 0 M) u (t : ℝ)
          (dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u 0 x₀ * pricingKernel M W t ω) ∧
      optimalWealthProcess M U hW hθ 0 T x₀ t ω =
        dynConjPoint U M.horizon (fun _ ↦ dualDom 0 M) u (t : ℝ)
          (dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω))) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalPortfolio M U W 0 T x₀ t ω =
        feedbackPortfolioMap M U (fun _ ↦ dualDom 0 M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) := by
  have hdom : discountedDom 0 M = fun _ ↦ dualDom 0 M := by
    ext s z; rw [discountedDom_zero_eq_Ioi, dualDom_zero_eq_Ioi]
  have hu' : ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      Set.EqOn (u (t : ℝ)) (dualValueFun M U (t : ℝ)) (discountedDom 0 M (t : ℝ)) := by
    intro t ht; simpa only [hdom] using hu t ht
  have hx₀' : x₀ ∈ discountedDom 0 M 0 := by simpa only [hdom] using hx₀
  simpa only [hdom] using
    optimal_wealth_and_portfolio_representation M hW hc hθ hU hInada hPoly hT hTpos hu' hx₀'

end FeedbackControl

/-! ### 4. Benchmark Utility Stochastic Process Specialization -/

section BenchmarkProcess

/-- Explicit closed-form feedback portfolio map for `benchmarkUtility`:
`\Pi(t, x) = (\sigma^\top)^{-1} \theta \cdot \lambda(t, x)^{-1}
(1 - \Phi(d(t, \lambda(t, x))) + \Phi'(d(t, \lambda(t, x))) / (\|\theta\| \sqrt{T - t}))`. -/
theorem benchmarkUtility_feedbackPortfolioMap (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    feedbackPortfolioMap M benchmarkUtility (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t x =
      WithLp.toLp 2 (M.vol.transpose⁻¹.mulVec
        (((dualMultiplier M benchmarkUtility t x)⁻¹ *
          (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
            stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
              (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)))) •
          M.marketPriceOfRisk.ofLp)) := by
  have hx_dom : x ∈ dualDom 0 M := by rw [dualDom_zero_eq_Ioi]; exact hx
  have hy : 0 < dualMultiplier M benchmarkUtility t x :=
    dualMultiplier_pos M isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
      hasPolynomialDualGrowth_benchmarkUtility hθ ht (by rw [discountedDom_zero_eq_Ioi]; exact hx)
  rw [feedbackPortfolioMap_eq_dualOptimalPortfolio_dualDom_zero M
      isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
      hasPolynomialDualGrowth_benchmarkUtility hθ ht (Set.eqOn_refl _ _) hx_dom,
    dualOptimalPortfolio_def,
    (hasDerivAt_dualExpectation_benchmarkUtility M hθ ht hy).deriv]
  congr 2
  have hscalar :
      -(dualMultiplier M benchmarkUtility t x *
          (-((dualMultiplier M benchmarkUtility t x) ^ 2)⁻¹ *
            (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
              stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
                (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))))) =
        (dualMultiplier M benchmarkUtility t x)⁻¹ *
          (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
            stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
              (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) := by
    field_simp [hy.ne']
  exact congrArg (· • M.marketPriceOfRisk.ofLp) hscalar

/-- Closed-form optimal wealth process and multiplier homogeneity for `benchmarkUtility` in any
non-degenerate `d`-dimensional Black–Scholes market: simultaneously for all `t ∈ [0, T)` a.s.,
`λ(t, X^*_t) = λ(0, x₀) ξ_t` and
`X^*_t = (λ(0, x₀) ξ_t)⁻¹ (1 - Φ(d(t, λ(0, x₀) ξ_t)))`. -/
theorem benchmarkUtility_optimalWealthProcess_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
          (dualValueFun M benchmarkUtility) (t : ℝ)
          (optimalWealthProcess M benchmarkUtility hW hθ 0 T x₀ t ω) =
        dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
          (dualValueFun M benchmarkUtility) 0 x₀ * pricingKernel M W t ω ∧
      optimalWealthProcess M benchmarkUtility hW hθ 0 T x₀ t ω =
        (dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
            (dualValueFun M benchmarkUtility) 0 x₀ * pricingKernel M W t ω)⁻¹ *
          (1 - stdNormalCDF (benchmarkD M (t : ℝ)
            (dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
              (dualValueFun M benchmarkUtility) 0 x₀ * pricingKernel M W t ω))) := by
  have hx₀_dom : x₀ ∈ dualDom 0 M := by rw [dualDom_zero_eq_Ioi]; exact hx₀
  have h0H : (0 : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hTpos)
  have hlam₀_pos : 0 < dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
      (dualValueFun M benchmarkUtility) 0 x₀ := by
    rw [dynConjDual_benchmarkUtility_eq_dualMultiplier M hθ h0H hx₀]
    exact dualMultiplier_pos M isAdmissibleUtility_benchmarkUtility
      hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ h0H
      (by rw [discountedDom_zero_eq_Ioi]; exact hx₀)
  have hhom := dynConjDual_optimalWealthProcess_zero_dualDom_ae M hW hc hθ
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hT hTpos (fun _ _ ↦ Set.eqOn_refl _ _) hx₀_dom
  have hrep := (optimal_wealth_and_portfolio_representation_dualDom_zero M hW hc hθ
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hT hTpos (fun _ _ ↦ Set.eqOn_refl _ _) hx₀_dom).2.2.1
  filter_upwards [hhom, hrep] with ω hhomω hrepω t ht
  have htH : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht.2)
  refine ⟨(hhomω t ht).2, ?_⟩
  rw [(hrepω t ht).1,
    dynConjPoint_benchmarkUtility M hθ htH (mul_pos hlam₀_pos (pricingKernel_pos M W t ω))]

private lemma isSymm_benchmarkMarket_vol : benchmarkMarket.vol.IsSymm := by
  ext i j
  fin_cases i; fin_cases j; rfl

/-- Concrete `benchmarkMarket` (`T = 10, r = 0.05, μ = 0.086, σ = 0.3`, `θ = 0.12`) specialization
for `benchmarkUtility`: simultaneous multiplier homogeneity `λ(t, X^*_t) = λ(0, x₀) ξ_t`,
closed-form optimal wealth `X^*_t`, and explicit 1D optimal portfolio `π^*_t 0`. -/
theorem benchmarkMarket_optimal_process_representation {W1 : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W1 P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W1 i t ω)) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let hθ := benchmarkMarket_marketPriceOfRisk_ne_zero
    let T : ℝ≥0 := benchmarkMarket.horizonNNReal
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
          (dualValueFun benchmarkMarket benchmarkUtility) (t : ℝ)
          (optimalWealthProcess benchmarkMarket benchmarkUtility hW hθ 0 T x₀ t ω) =
        dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
          (dualValueFun benchmarkMarket benchmarkUtility) 0 x₀ *
          pricingKernel benchmarkMarket W1 t ω ∧
      optimalWealthProcess benchmarkMarket benchmarkUtility hW hθ 0 T x₀ t ω =
        (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
            (dualValueFun benchmarkMarket benchmarkUtility) 0 x₀ *
            pricingKernel benchmarkMarket W1 t ω)⁻¹ *
          (1 - stdNormalCDF (benchmarkD benchmarkMarket (t : ℝ)
            (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
              (dualValueFun benchmarkMarket benchmarkUtility) 0 x₀ *
              pricingKernel benchmarkMarket W1 t ω)))) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalPortfolio benchmarkMarket benchmarkUtility W1 0 T x₀ t ω 0 =
        (0.4 : ℝ) *
          (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
            (dualValueFun benchmarkMarket benchmarkUtility) (t : ℝ)
            (optimalWealthProcess benchmarkMarket benchmarkUtility hW hθ 0 T x₀ t ω))⁻¹ *
          (1 - stdNormalCDF (benchmarkD benchmarkMarket (t : ℝ)
            (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
              (dualValueFun benchmarkMarket benchmarkUtility) (t : ℝ)
              (optimalWealthProcess benchmarkMarket benchmarkUtility hW hθ 0 T x₀ t ω))) +
            stdNormalPDF (benchmarkD benchmarkMarket (t : ℝ)
              (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
                (dualValueFun benchmarkMarket benchmarkUtility) (t : ℝ)
                (optimalWealthProcess benchmarkMarket benchmarkUtility hW hθ 0 T x₀ t ω))) /
              (0.12 * Real.sqrt (10 - (t : ℝ))))) := by
  intro hθ T
  have hT : (T : ℝ) = benchmarkMarket.horizon := benchmarkMarket.coe_horizonNNReal
  have hTpos : (0 : ℝ≥0) < T := benchmarkMarket.horizonNNReal_pos
  have hx₀_dom : x₀ ∈ dualDom 0 benchmarkMarket := by rw [dualDom_zero_eq_Ioi]; exact hx₀
  have hinv00 : benchmarkMarket.vol.transpose⁻¹ 0 0 = (0.3 : ℝ)⁻¹ := by
    rw [isSymm_benchmarkMarket_vol.eq]
    have hmul := congrFun (congrFun benchmarkMarket.vol_mul_inv 0) 0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton] at hmul
    have hv00 : benchmarkMarket.vol 0 0 = 0.3 := rfl
    rw [hv00] at hmul
    linarith [show (0.3 : ℝ)⁻¹ * (0.3 * benchmarkMarket.vol⁻¹ 0 0) = benchmarkMarket.vol⁻¹ 0 0 by
      ring]
  refine ⟨by
      simpa only [benchmarkMarket_horizon] using
        benchmarkUtility_optimalWealthProcess_ae benchmarkMarket hW hc hθ hT hTpos hx₀, ?_⟩
  have hhom := dynConjDual_optimalWealthProcess_zero_dualDom_ae benchmarkMarket hW hc hθ
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hT hTpos (fun _ _ ↦ Set.eqOn_refl _ _) hx₀_dom
  have hrep := (optimal_wealth_and_portfolio_representation_dualDom_zero benchmarkMarket hW hc hθ
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hT hTpos (fun _ _ ↦ Set.eqOn_refl _ _) hx₀_dom).2.2.2
  filter_upwards [hhom, hrep] with ω hhomω hrepω t ht
  have htH : (t : ℝ) < benchmarkMarket.horizon := hT ▸ (by exact_mod_cast ht.2)
  have hXt_pos : 0 < optimalWealthProcess benchmarkMarket benchmarkUtility hW hθ 0 T x₀ t ω := by
    have hmem := (hhomω t ht).1
    rwa [dualDom_zero_eq_Ioi] at hmem
  rw [hrepω t ht, benchmarkUtility_feedbackPortfolioMap benchmarkMarket hθ htH hXt_pos]
  change (benchmarkMarket.vol.transpose⁻¹.mulVec _) 0 = _
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, hinv00,
    benchmarkMarket_marketPriceOfRisk_apply, norm_benchmarkMarket_marketPriceOfRisk,
    benchmarkMarket_horizon]
  rw [← dynConjDual_benchmarkUtility_eq_dualMultiplier benchmarkMarket hθ htH hXt_pos]
  simp only [benchmarkMarket_horizon]
  ring

end BenchmarkProcess

attribute [nolint defsWithUnderscore] feedbackPortfolioMap

end Papers.arxiv_2604_14924
