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

public import Papers.arxiv_2604_14924.ControlValueHJB
public import Papers.arxiv_2604_14924.DynamicConjugate
public import Papers.arxiv_2604_14924.DynamicMultiplier

/-!
# Primal Control Value Instantiations of Dynamic Duality, Homogeneity, and Feedback Control

Instantiates Theorems 4.2, 4.3, and 4.4 of `main.tex`
(`arXiv:2604.14924v1`) directly on the true stochastic control value functions
`fun t x ↦ discountedControlValue M U hW t.toNNReal T x` (for general `L`),
`fun t x ↦ pointwiseControlValue M U hW t.toNNReal T x` (for `L = 0`), and
`fun t x ↦ terminalProblemValue M U ℱ P W t.toNNReal T x`, without any abstract `(u, hu)`
value-function hypothesis binders.

## Main declarations

* `eqOn_discountedControlValue_dualValueFun`, `eqOn_pointwiseControlValue_dualValueFun`,
  `eqOn_terminalProblemValue_dualValueFun`.
* **Theorem 4.2 on primal control values**:
  `dynConjFun_discountedControlValue`, `dynConjPoint_discountedControlValue`,
  `hasDerivAt_dynConjFun_discountedControlValue`,
  `strictConvexOn_dynConjFun_discountedControlValue`,
  `dynConj_consistency_pointwiseControlValue`,
  `hasDerivAt_and_strictConvexOn_dynConjFun_pointwiseControlValue`,
  `dynConjFun_terminalProblemValue`, `dynConjPoint_terminalProblemValue`.
* **Theorem 4.3 on primal control values**:
  `dynConjDual_discountedControlValue`, `hasDerivAt_discountedControlValue`,
  `dynConj_duality_pointwiseControlValue`, `dynConjDual_terminalProblemValue`,
  `hasDerivAt_terminalProblemValue`,
  `dynConjDual_optimalWealthProcess_discountedControlValue_ae`,
  `dynConjDual_optimalWealthProcess_zero_discountedControlValue_ae`,
  `dynConjDual_optimalWealthProcess_zero_pointwiseControlValue_ae`,
  `condExp_comap_pricingKernel_optimalWealthProcess_discountedControlValue`,
  `condExp_comap_pricingKernel_conjPoint_sub_discountedControlValue`.
* **Theorem 4.4 on primal control values**:
  `contDiffOn_dynConjPoint_discountedControlValue`,
  `optimal_wealth_and_portfolio_representation_discountedControlValue`,
  `optimalPortfolio_eq_inv_vol_of_isSymm_discountedControlValue_ae`,
  `optimal_wealth_and_portfolio_representation_pointwiseControlValue`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

section PrimalValueBridge

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

/-- For `t ∈ [0, T)`, the primal discounted control value function
`x ↦ discountedControlValue M U hW t.toNNReal T x` agrees with `dualValueFun M U t` on
`discountedDom L M t`. -/
theorem eqOn_discountedControlValue_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) :
    Set.EqOn (fun x ↦ discountedControlValue M U hW t.toNNReal T x) (dualValueFun M U t)
      (discountedDom L M t) := by
  intro x hx
  dsimp only
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
  have hlt : t.toNNReal < T := by
    rw [← NNReal.coe_lt_coe, hcoe, hT]
    exact htT
  have hx' : x ∈ discountedDom L M (t.toNNReal : ℝ) := hcoe.symm ▸ hx
  rw [discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT hlt hx', hcoe]

/-- When `L = 0` and `t ∈ [0, T)`, the pointwise-admissible primal control value function
`x ↦ pointwiseControlValue M U hW t.toNNReal T x` agrees with `dualValueFun M U t` on
`dualDom 0 M = (0, ∞)`. -/
theorem eqOn_pointwiseControlValue_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) :
    Set.EqOn (fun x ↦ pointwiseControlValue M U hW t.toNNReal T x) (dualValueFun M U t)
      (dualDom 0 M) := by
  intro x hx
  dsimp only
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
  have hlt : t.toNNReal < T := by
    rw [← NNReal.coe_lt_coe, hcoe, hT]
    exact htT
  have hx' : x ∈ discountedDom 0 M (t.toNNReal : ℝ) := by
    rwa [discountedDom_zero_eq_Ioi, ← dualDom_zero_eq_Ioi]
  rw [pointwiseControlValue_eq_dualValueFun_of_L_zero M hW hc hθ hU hInada hPoly hT hlt hx', hcoe]

/-- For `t ∈ [0, T)`, the static budget-constrained terminal value function (Eq. (3.1))
`x ↦ terminalProblemValue M U ℱ P W t.toNNReal T x` agrees with `dualValueFun M U t` on
`discountedDom L M t`. -/
theorem eqOn_terminalProblemValue_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) :
    Set.EqOn (fun x ↦ terminalProblemValue M U ℱ P W t.toNNReal T x) (dualValueFun M U t)
      (discountedDom L M t) := by
  intro x hx
  dsimp only
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
  have hlt : t.toNNReal < T := by
    rw [← NNReal.coe_lt_coe, hcoe, hT]
    exact htT
  have hx' : x ∈ discountedDom L M (t.toNNReal : ℝ) := hcoe.symm ▸ hx
  rw [terminalProblemValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT hlt hx', hcoe]

private lemma eqOn_discountedControlValue_dualValueFun_Ico (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (t₀ : ℝ≥0) :
    ∀ t ∈ Set.Ico t₀ T,
      Set.EqOn (fun x ↦ discountedControlValue M U hW (t : ℝ).toNNReal T x)
        (dualValueFun M U (t : ℝ)) (discountedDom L M (t : ℝ)) := fun t ht ↦
  eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT t.coe_nonneg
    (hT ▸ (by exact_mod_cast ht.2))

private lemma eqOn_pointwiseControlValue_dualValueFun_Ico (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (t₀ : ℝ≥0) :
    ∀ t ∈ Set.Ico t₀ T,
      Set.EqOn (fun x ↦ pointwiseControlValue M U hW (t : ℝ).toNNReal T x)
        (dualValueFun M U (t : ℝ)) (dualDom 0 M) := fun t ht ↦
  eqOn_pointwiseControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT t.coe_nonneg
    (hT ▸ (by exact_mod_cast ht.2))

/-! ### 1. Theorem 4.2 on Primal Control Value Functions -/

/-- Consistency `v(t, y) = 𝔼[V(y Z_{t,T})]` (Theorem 4.2) for the
primal discounted control value function `u(t, x) =
  discountedControlValue M U hW t.toNNReal T x`. -/
theorem dynConjFun_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t y : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hy : 0 < y) :
    dynConjFun U M.horizon (discountedDom L M)
        (fun s x ↦ discountedControlValue M U hW s.toNNReal T x) t y =
      expectedUtilityConj M U t y :=
  dynConjFun_discountedDom M hU hInada hPoly hθ htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hy

/-- Consistency `i(t, y) = g(t, y)` (Theorem 4.2) for the primal
discounted control value function `u(t, x) = discountedControlValue M U hW t.toNNReal T x`. -/
theorem dynConjPoint_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t y : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hy : 0 < y) :
    dynConjPoint U M.horizon (discountedDom L M)
        (fun s x ↦ discountedControlValue M U hW s.toNNReal T x) t y =
      dualExpectation M U t y :=
  dynConjPoint_discountedDom M hU hInada hPoly hθ htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hy

/-- Derivative identity `\partial_y v(t, y) = -g(t, y)` (Eq. (5.13)) for the primal
discounted control value function. -/
theorem hasDerivAt_dynConjFun_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t y : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hy : 0 < y) :
    HasDerivAt
      (dynConjFun U M.horizon (discountedDom L M)
        (fun s x ↦ discountedControlValue M U hW s.toNNReal T x) t)
      (-dualExpectation M U t y) y :=
  hasDerivAt_dynConjFun_discountedDom M hU hInada hPoly hθ htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hy

/-- Strict convexity of `y ↦ v(t, y)` on `(0, ∞)` for the primal discounted
control value function. -/
theorem strictConvexOn_dynConjFun_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) :
    StrictConvexOn ℝ (Set.Ioi 0)
      (dynConjFun U M.horizon (discountedDom L M)
        (fun s x ↦ discountedControlValue M U hW s.toNNReal T x) t) :=
  strictConvexOn_dynConjFun_discountedDom M hU hInada hPoly hθ htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT)

/-- Theorem 4.2 (`v(t, y) = 𝔼[V(y Z_{t,T})] = 𝔼[U(I(y Z_{t,T}))] - y g(t, y)` and
`i(t, y) = g(t, y)`) instantiated directly on `pointwiseControlValue` for `L = 0` (`D_U = (0, ∞)`
and `D_I = (0, ∞)`). -/
theorem dynConj_consistency_pointwiseControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t y : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hy : y ∈ dualMultiplierRange M U 0) :
    let u := fun s x ↦ pointwiseControlValue M U hW s.toNNReal T x
    dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t y = expectedUtilityConj M U t y ∧
      dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t y =
        expectedRealVal M U t y - y * dualExpectation M U t y ∧
      dynConjPoint U M.horizon (fun _ ↦ dualDom 0 M) u t y = dualExpectation M U t y :=
  dynConj_consistency_dualDom_zero M hU hInada hPoly hθ htT
    (eqOn_pointwiseControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hy

/-- Eq. (5.13) (`\partial_y v(t, y) = -g(t, y)`) and strict convexity of `v(t, ·)`
instantiated directly on `pointwiseControlValue` for `L = 0`. -/
theorem hasDerivAt_and_strictConvexOn_dynConjFun_pointwiseControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) :
    let u := fun s x ↦ pointwiseControlValue M U hW s.toNNReal T x
    (∀ y ∈ dualMultiplierRange M U 0,
      HasDerivAt (dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t)
        (-dualExpectation M U t y) y) ∧
    StrictConvexOn ℝ (Set.Ioi 0) (dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t) :=
  hasDerivAt_and_strictConvexOn_dynConjFun_dualDom_zero M hU hInada hPoly hθ htT
    (eqOn_pointwiseControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT)

/-- Consistency `v(t, y) = 𝔼[V(y Z_{t,T})]` for the static budget-constrained
terminal value function `terminalProblemValue` (Eq. (3.1)). -/
theorem dynConjFun_terminalProblemValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t y : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hy : 0 < y) :
    dynConjFun U M.horizon (discountedDom L M)
        (fun s x ↦ terminalProblemValue M U ℱ P W s.toNNReal T x) t y =
      expectedUtilityConj M U t y :=
  dynConjFun_discountedDom M hU hInada hPoly hθ htT
    (eqOn_terminalProblemValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hy

/-- Consistency `i(t, y) = g(t, y)` for the static budget-constrained
terminal value function `terminalProblemValue` (Eq. (3.1)). -/
theorem dynConjPoint_terminalProblemValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t y : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hy : 0 < y) :
    dynConjPoint U M.horizon (discountedDom L M)
        (fun s x ↦ terminalProblemValue M U ℱ P W s.toNNReal T x) t y =
      dualExpectation M U t y :=
  dynConjPoint_discountedDom M hU hInada hPoly hθ htT
    (eqOn_terminalProblemValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hy

/-! ### 2. Theorem 4.3 -/

/-- Theorem 4.3(i) (`λ(t, x) = Y(t, x)`) instantiated directly on `discountedControlValue`. -/
theorem dynConjDual_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t x : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    dynConjDual U M.horizon (discountedDom L M)
        (fun s z ↦ discountedControlValue M U hW s.toNNReal T z) t x =
      dualMultiplier M U t x :=
  dynConjDual_discountedDom M hU hInada hPoly hθ htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hx

/-- Theorem 4.3(i) marginal value identity `\partial_x u(t, x) = λ(t, x)` instantiated directly on
`discountedControlValue`. -/
theorem hasDerivAt_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t x : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    HasDerivAt (fun z ↦ discountedControlValue M U hW t.toNNReal T z)
      (dynConjDual U M.horizon (discountedDom L M)
        (fun s z ↦ discountedControlValue M U hW s.toNNReal T z) t x)
      x :=
  hasDerivAt_valueFun_discountedDom M hU hInada hPoly hθ
    (u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z) htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hx

/-- Theorem 4.3(i) (`λ(t, x) = Y(t, x)` and `\partial_x u(t, x) = λ(t, x)`) instantiated
directly on `pointwiseControlValue` for `L = 0`. -/
theorem dynConj_duality_pointwiseControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t x : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hx : x ∈ dualDom 0 M) :
    let u := fun s z ↦ pointwiseControlValue M U hW s.toNNReal T z
    dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u t x = dualMultiplier M U t x ∧
      HasDerivAt (u t) (dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u t x) x :=
  dynConj_duality_dualDom_zero M hU hInada hPoly hθ htT
    (eqOn_pointwiseControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hx

/-- Theorem 4.3(i) (`λ(t, x) = Y(t, x)`) instantiated directly on `terminalProblemValue`
(Eq. (3.1)). -/
theorem dynConjDual_terminalProblemValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t x : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    dynConjDual U M.horizon (discountedDom L M)
        (fun s z ↦ terminalProblemValue M U ℱ P W s.toNNReal T z) t x =
      dualMultiplier M U t x :=
  dynConjDual_discountedDom M hU hInada hPoly hθ htT
    (eqOn_terminalProblemValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hx

/-- Theorem 4.3(i) marginal value identity `\partial_x u(t, x) = λ(t, x)` instantiated directly on
`terminalProblemValue`. -/
theorem hasDerivAt_terminalProblemValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t x : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    HasDerivAt (fun z ↦ terminalProblemValue M U ℱ P W t.toNNReal T z)
      (dynConjDual U M.horizon (discountedDom L M)
        (fun s z ↦ terminalProblemValue M U ℱ P W s.toNNReal T z) t x)
      x :=
  hasDerivAt_valueFun_discountedDom M hU hInada hPoly hθ
    (u := fun s z ↦ terminalProblemValue M U ℱ P W s.toNNReal T z) htT
    (eqOn_terminalProblemValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT) hx

/-- Theorem 4.3(ii) general-start `[t₀, T)` simultaneous multiplicative homogeneity
`λ(t, X^*_t) = λ(t₀, x₀) Z_{t₀, t}` instantiated directly on `discountedControlValue`. -/
theorem dynConjDual_optimalWealthProcess_discountedControlValue_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (ht₀ : t₀ < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M (t₀ : ℝ)) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico t₀ T,
      optimalWealthProcess M U hW hθ t₀ T x₀ t ω ∈ discountedDom L M (t : ℝ) ∧
        dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ t₀ T x₀ t ω) =
          dynConjDual U M.horizon (discountedDom L M) u (t₀ : ℝ) x₀ *
            pricingRatio M W t₀ t ω :=
  dynConjDual_optimalWealthProcess_ae M hW hc hθ hU hInada hPoly hT ht₀
    (eqOn_discountedControlValue_dualValueFun_Ico M hW hc hθ hU hInada hPoly hT t₀) hx₀

/-- Theorem 4.3(ii) simultaneous multiplicative homogeneity `λ(t, X^*_t) = λ(0, x₀) ξ_t` on
`[0, T)` instantiated directly on `discountedControlValue`. -/
theorem dynConjDual_optimalWealthProcess_zero_discountedControlValue_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalWealthProcess M U hW hθ 0 T x₀ t ω ∈ discountedDom L M (t : ℝ) ∧
        dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) =
          dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * pricingKernel M W t ω :=
  dynConjDual_optimalWealthProcess_zero_simultaneous_ae M hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_discountedControlValue_dualValueFun_Ico M hW hc hθ hU hInada hPoly hT 0) hx₀

/-- Theorem 4.3(ii) simultaneous multiplicative homogeneity `λ(t, X^*_t) = λ(0, x₀) ξ_t` on
`[0, T)` instantiated directly on `pointwiseControlValue` for `L = 0` (`dualDom 0 M = (0, ∞)`). -/
theorem dynConjDual_optimalWealthProcess_zero_pointwiseControlValue_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ dualDom 0 M) :
    let u := fun s z ↦ pointwiseControlValue M U hW s.toNNReal T z
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalWealthProcess M U hW hθ 0 T x₀ t ω ∈ dualDom 0 M ∧
        dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) =
          dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u 0 x₀ * pricingKernel M W t ω :=
  dynConjDual_optimalWealthProcess_zero_dualDom_ae M hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_pointwiseControlValue_dualValueFun_Ico M hW hc hθ hU hInada hPoly hT 0) hx₀

/-- Conditional expectation identity Eq. (5.17) (`X^*_t =
𝔼[Z_{t,T} I(λ(t, X^*_t) Z_{t,T}) | σ(ξ_t)]` a.s.) instantiated directly on
`discountedControlValue`. -/
theorem condExp_comap_pricingKernel_optimalWealthProcess_discountedControlValue
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω)) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
    optimalWealthProcess M U hW hθ 0 T x₀ t =ᵐ[P]
      P[fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω) * pricingRatio M W t T ω) |
        MeasurableSpace.comap (pricingKernel M W t) inferInstance] :=
  condExp_comap_pricingKernel_optimalWealthProcess_dynConjDual M hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT le_rfl
      (hT ▸ (by exact_mod_cast hTpos)))
    hx₀ ht
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT t.coe_nonneg
      (hT ▸ (by exact_mod_cast ht)))

/-- Vanishing `σ(ξ_t)`-conditional expectation of the weighted dual difference instantiated
directly on `discountedControlValue`. -/
theorem condExp_comap_pricingKernel_conjPoint_sub_discountedControlValue
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω)) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) {t : ℝ≥0} (ht : t < T) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
    P[fun ω ↦ pricingRatio M W t T ω *
        (conjPoint U (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ *
            pricingKernel M W t ω * pricingRatio M W t T ω) -
          conjPoint U (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
            (optimalWealthProcess M U hW hθ 0 T x₀ t ω) * pricingRatio M W t T ω)) |
        MeasurableSpace.comap (pricingKernel M W t) inferInstance] =ᵐ[P] 0 :=
  condExp_comap_pricingKernel_conjPoint_sub_eq_zero M hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT le_rfl
      (hT ▸ (by exact_mod_cast hTpos)))
    hx₀ ht
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT t.coe_nonneg
      (hT ▸ (by exact_mod_cast ht)))

/-! ### 3. Theorem 4.4 on Primal Control Value Functions -/

/-- Automatic `C^∞` smoothness of `ξ ↦ i(t, λ(0, x₀) ξ)` on `(0, ∞)` instantiated directly on
`discountedControlValue`. -/
theorem contDiffOn_dynConjPoint_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    {t x₀ : ℝ} (ht0 : 0 ≤ t) (htT : t < M.horizon) (hx₀ : x₀ ∈ discountedDom L M 0) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ ↦ dynConjPoint U M.horizon (discountedDom L M) u t
        (dynConjDual U M.horizon (discountedDom L M) u 0 x₀ * ξ))
      (Set.Ioi 0) :=
  contDiffOn_dynConjPoint_mul_pricingKernel M hU hInada hPoly hθ htT
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT le_rfl M.horizon_pos)
    (eqOn_discountedControlValue_dualValueFun M hW hc hθ hU hInada hPoly hT ht0 htT)
    hx₀

/-- Theorem 4.4 (terminal wealth `X^*_T = I(λ(0, x₀) ξ_T)`, automatic `C^∞`
regularity of `ξ ↦ i(t, λ(0, x₀) ξ)`, dynamic conjugate wealth representation
`X^*_t = i(t, λ(0, x₀) ξ_t) = i(t, λ(t, X^*_t))` on `[0, T)`, and deterministic feedback portfolio
`π^*_t = Π(t, X^*_t)` on `[0, T)`) instantiated directly on `discountedControlValue`. -/
theorem optimal_wealth_and_portfolio_representation_discountedControlValue
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω)) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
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
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) :=
  optimal_wealth_and_portfolio_representation M hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_discountedControlValue_dualValueFun_Ico M hW hc hθ hU hInada hPoly hT 0) hx₀

/-- Under symmetric volatility `M.vol.IsSymm` (in particular for `d = 1`), the literal formula
`π^*_t = -σ⁻¹ θ λ(t, X^*_t) ∂_y i(t, λ(t, X^*_t))` instantiated directly on
`discountedControlValue`. -/
theorem optimalPortfolio_eq_inv_vol_of_isSymm_discountedControlValue_ae
    (M : BlackScholesMarket d) (hsym : M.vol.IsSymm) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω)) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ discountedDom L M 0) :
    let u := fun s z ↦ discountedControlValue M U hW s.toNNReal T z
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico (0 : ℝ≥0) T,
      optimalPortfolio M U W 0 T x₀ t ω =
        WithLp.toLp 2 (M.vol⁻¹.mulVec
          (-(dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
              (optimalWealthProcess M U hW hθ 0 T x₀ t ω) *
            deriv (dynConjPoint U M.horizon (discountedDom L M) u (t : ℝ))
              (dynConjDual U M.horizon (discountedDom L M) u (t : ℝ)
                (optimalWealthProcess M U hW hθ 0 T x₀ t ω))) •
            M.marketPriceOfRisk.ofLp)) :=
  optimalPortfolio_eq_inv_vol_of_isSymm_ae M hsym hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_discountedControlValue_dualValueFun_Ico M hW hc hθ hU hInada hPoly hT 0) hx₀

/-- Theorem 4.4 instantiated directly on `pointwiseControlValue` for `L = 0`
(`dualDom 0 M = (0, ∞)`). -/
theorem optimal_wealth_and_portfolio_representation_pointwiseControlValue
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ W i s ω)) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {T : ℝ≥0}
    (hT : (T : ℝ) = M.horizon) (hTpos : (0 : ℝ≥0) < T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ dualDom 0 M) :
    let u := fun s z ↦ pointwiseControlValue M U hW s.toNNReal T z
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
          (optimalWealthProcess M U hW hθ 0 T x₀ t ω)) :=
  optimal_wealth_and_portfolio_representation_dualDom_zero M hW hc hθ hU hInada hPoly hT hTpos
    (eqOn_pointwiseControlValue_dualValueFun_Ico M hW hc hθ hU hInada hPoly hT 0) hx₀

end PrimalValueBridge

end Papers.arxiv_2604_14924
