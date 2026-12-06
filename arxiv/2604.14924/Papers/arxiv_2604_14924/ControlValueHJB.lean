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

public import Papers.arxiv_2604_14924.OptimalReplication

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.Independence.CondExp

/-!
# Primal Control Value Functions and Dynamic Programming Principle

Formalizes the primal stochastic control problems, martingale-duality optimality, concavification
equivalence, and dynamic programming principle in `main.tex`
(`arXiv:2604.14924v1`):

1. Quasi-integrable extended-real expectation `expectedPayoff` and utility expectation
   `expectedUtility`, free of Bochner junk values when the negative part diverges to `∞`.
2. Budget-feasible static problem (Eq. (3.1)), dynamic discounted-admissible and
   pointwise-admissible control problems (Eq. (1.1)), Fenchel–Young upper bound
   (Eq. (3.8)), exact identification with `dualValueFun`,
   concavification principle (Eq. (3.10)), direct control-linearity
   concavity, and strict monotonicity/concavity.
3. Dynamic programming principle (`dpp_discountedControlValueEReal`, `dpp_discountedControlValue`)
   proved via tower-property dual identities and boundary-safe Fenchel bounds.

## Main declarations

* `expectedPayoff`, `expectedUtility`, `expectedUtility_eq_coe_integral`,
  `expectedPayoff_le_coe_integral_of_ae_le`.
* `IsBudgetFeasibleTerminalWealth`, `terminalProblemValueEReal`, `terminalProblemValue`,
  `discountedControlValueEReal`, `discountedControlValue`, `pointwiseControlValueEReal`,
  `pointwiseControlValue`.
* `expectedUtility_le_expectedUtilityConj_add`, `discountedControlValue_eq_dualValueFun`,
  `terminalProblemValue_eq_dualValueFun`, `pointwiseControlValue_eq_dualValueFun_of_L_zero`,
  `discountedControlValue_eq_concaveEnv`, `concaveOn_discountedControlValue_via_control`,
  `strictMonoOn_discountedControlValue`, `strictConcaveOn_discountedControlValue`.
* `dpp_discountedControlValueEReal`, `dpp_discountedControlValue`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Extended-Real Expected Payoff and Utility -/

section ExtendedExpectation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Quasi-integrable extended-real expectation `𝔼[f⁺] - 𝔼[f⁻]` in `EReal`. When `f⁺` has finite
Lebesgue integral and `f⁻` has infinite Lebesgue integral, this evaluates cleanly to `⊥` (`-∞`)
rather than Bochner's default `0`. -/
def expectedPayoff (P : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P : ℝ≥0∞) : EReal)

theorem expectedPayoff_def (P : Measure Ω) (f : Ω → ℝ) :
    expectedPayoff P f =
      ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P : ℝ≥0∞) : EReal) := by
  rfl

/-- Extended-real expected utility `𝔼[U(ξ)]`, defined as `expectedPayoff P (realVal U ∘ ξ)` when
`ξ ∈ effDom U` almost surely and `⊥` otherwise. -/
def expectedUtility (U : ℝ → EReal) (P : Measure Ω) (ξ : Ω → ℝ) : EReal :=
  let _ := Classical.propDecidable (∀ᵐ ω ∂P, ξ ω ∈ effDom U)
  if ∀ᵐ ω ∂P, ξ ω ∈ effDom U then
    expectedPayoff P (fun ω ↦ realVal U (ξ ω))
  else ⊥

theorem expectedUtility_eq_of_ae_mem {U : ℝ → EReal} {P : Measure Ω} {ξ : Ω → ℝ}
    (hdom : ∀ᵐ ω ∂P, ξ ω ∈ effDom U) :
    expectedUtility U P ξ = expectedPayoff P (fun ω ↦ realVal U (ξ ω)) := by
  change (let _ := Classical.propDecidable (∀ᵐ ω ∂P, ξ ω ∈ effDom U)
    if ∀ᵐ ω ∂P, ξ ω ∈ effDom U then expectedPayoff P (fun ω ↦ realVal U (ξ ω)) else ⊥) = _
  rw [ite_eq_left hdom]

theorem expectedUtility_eq_bot_of_not_ae_mem {U : ℝ → EReal} {P : Measure Ω} {ξ : Ω → ℝ}
    (hdom : ¬ ∀ᵐ ω ∂P, ξ ω ∈ effDom U) :
    expectedUtility U P ξ = ⊥ := by
  change (let _ := Classical.propDecidable (∀ᵐ ω ∂P, ξ ω ∈ effDom U)
    if ∀ᵐ ω ∂P, ξ ω ∈ effDom U then expectedPayoff P (fun ω ↦ realVal U (ξ ω)) else ⊥) = _
  rw [ite_eq_right hdom]

private lemma ennreal_toEReal_sub_of_lt_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) = ((a.toReal - b.toReal : ℝ) : EReal) := by
  have ha' : (a : EReal) = (a.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal ha]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hb' : (b : EReal) = (b.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [ha', hb', EReal.coe_sub]

private lemma lintegral_ofReal_pos_part_lt_top {P : Measure Ω} {g : Ω → ℝ} (hg : Integrable g P) :
    ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P ≠ ⊤ := by
  have h1 : Integrable (fun ω ↦ max (g ω) 0) P := hg.pos_part
  have hlt : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P < ⊤ := by
    have hfin := h1.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal (le_max_right _ _)]
  exact hlt.ne

private lemma lintegral_ofReal_neg_part_lt_top {P : Measure Ω} {g : Ω → ℝ} (hg : Integrable g P) :
    ∫⁻ ω, ENNReal.ofReal (max (-g ω) 0) ∂P ≠ ⊤ :=
  lintegral_ofReal_pos_part_lt_top hg.neg

/-- `expectedPayoff` respects almost-everywhere equality. -/
theorem expectedPayoff_congr_ae {P : Measure Ω} {f g : Ω → ℝ} (h : f =ᵐ[P] g) :
    expectedPayoff P f = expectedPayoff P g := by
  rw [expectedPayoff_def, expectedPayoff_def]
  congr 1
  · congr 1; exact lintegral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])
  · congr 1; exact lintegral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])

/-- `expectedUtility` respects almost-everywhere equality. -/
theorem expectedUtility_congr_ae {U : ℝ → EReal} {P : Measure Ω} {ξ₁ ξ₂ : Ω → ℝ}
    (h : ξ₁ =ᵐ[P] ξ₂) : expectedUtility U P ξ₁ = expectedUtility U P ξ₂ := by
  have hdom : (∀ᵐ ω ∂P, ξ₁ ω ∈ effDom U) ↔ (∀ᵐ ω ∂P, ξ₂ ω ∈ effDom U) :=
    ⟨fun h1 ↦ (h1.and h).mono fun _ ⟨h1ω, hω⟩ ↦ hω ▸ h1ω,
     fun h2 ↦ (h2.and h).mono fun _ ⟨h2ω, hω⟩ ↦ hω.symm ▸ h2ω⟩
  by_cases h1 : ∀ᵐ ω ∂P, ξ₁ ω ∈ effDom U
  · rw [expectedUtility_eq_of_ae_mem h1, expectedUtility_eq_of_ae_mem (hdom.mp h1)]
    exact expectedPayoff_congr_ae (h.fun_comp (realVal U))
  · rw [expectedUtility_eq_bot_of_not_ae_mem h1,
      expectedUtility_eq_bot_of_not_ae_mem (mt hdom.mpr h1)]

/-- For an integrable function `f`, `expectedPayoff P f` coincides with the coerced Bochner
integral `(∫ f ∂P : EReal)`. -/
theorem expectedPayoff_eq_coe_integral {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    expectedPayoff P f = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [expectedPayoff_def,
    ennreal_toEReal_sub_of_lt_top (lintegral_ofReal_pos_part_lt_top hf)
      (lintegral_ofReal_neg_part_lt_top hf)]
  congr 1
  have hp : Integrable (fun ω ↦ max (f ω) 0) P := hf.pos_part
  have hn : Integrable (fun ω ↦ max (-f ω) 0) P := hf.neg.pos_part
  have hpos_eq : (∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P).toReal =
      ∫ ω, max (f ω) 0 ∂P :=
    (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ le_max_right _ _)
      hp.aestronglyMeasurable).symm
  have hneg_eq : (∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P).toReal =
      ∫ ω, max (-f ω) 0 ∂P :=
    (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ le_max_right _ _)
      hn.aestronglyMeasurable).symm
  rw [hpos_eq, hneg_eq, ← integral_sub hp hn]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  rcases le_total 0 (f ω) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- For a utility-integrable terminal wealth `ξ` in `effDom U` a.s., `expectedUtility U P ξ`
equals `((∫ ω, realVal U (ξ ω) ∂P : ℝ) : EReal)`. -/
theorem expectedUtility_eq_coe_integral {U : ℝ → EReal} {P : Measure Ω} {ξ : Ω → ℝ}
    (hdom : ∀ᵐ ω ∂P, ξ ω ∈ effDom U) (hint : Integrable (fun ω ↦ realVal U (ξ ω)) P) :
    expectedUtility U P ξ = ((∫ ω, realVal U (ξ ω) ∂P : ℝ) : EReal) := by
  rw [expectedUtility_eq_of_ae_mem hdom, expectedPayoff_eq_coe_integral hint]

/-- Upper comparison against an integrable dominating function `g`: if `f ≤ᵐ[P] g` and
`Integrable g P`, then `expectedPayoff P f ≤ ((∫ g ∂P : ℝ) : EReal)` without requiring
integrability or measurability of `f`. -/
theorem expectedPayoff_le_coe_integral_of_ae_le {P : Measure Ω} {f g : Ω → ℝ}
    (hle : f ≤ᵐ[P] g) (hg : Integrable g P) :
    expectedPayoff P f ≤ ((∫ ω, g ω ∂P : ℝ) : EReal) := by
  set af : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P
  set bf : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P
  set ag : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P
  set bg : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (-g ω) 0) ∂P
  have hag : ag ≠ ⊤ := lintegral_ofReal_pos_part_lt_top hg
  have hbg : bg ≠ ⊤ := lintegral_ofReal_neg_part_lt_top hg
  have haf_le : af ≤ ag := lintegral_mono_ae <| hle.mono fun ω hω ↦
    ENNReal.ofReal_le_ofReal (max_le_max hω le_rfl)
  have haf : af ≠ ⊤ := ne_top_of_le_ne_top hag haf_le
  by_cases hbf : bf = ⊤
  · rw [expectedPayoff_def]
    change (af : EReal) - (bf : EReal) ≤ _
    rw [hbf, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  · rw [expectedPayoff_def]
    change (af : EReal) - (bf : EReal) ≤ _
    rw [ennreal_toEReal_sub_of_lt_top haf hbf, ← expectedPayoff_eq_coe_integral hg,
      expectedPayoff_def]
    change ((af.toReal - bf.toReal : ℝ) : EReal) ≤ (ag : EReal) - (bg : EReal)
    rw [ennreal_toEReal_sub_of_lt_top hag hbg, EReal.coe_le_coe_iff]
    have hgm_pos : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (g ω) 0)) P :=
      hg.pos_part.aemeasurable.ennreal_ofReal
    have hgm_neg : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (-g ω) 0)) P :=
      hg.neg.pos_part.aemeasurable.ennreal_ofReal
    have hsum_le : af + bg ≤ ag + bf := by
      rw [← lintegral_add_right' _ hgm_neg, ← lintegral_add_left' hgm_pos]
      refine lintegral_mono_ae <| hle.mono fun ω hω ↦ ?_
      rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hf_id : max (f ω) 0 - max (-f ω) 0 = f ω := by
        rcases le_total 0 (f ω) with h | h
        · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      have hg_id : max (g ω) 0 - max (-g ω) 0 = g ω := by
        rcases le_total 0 (g ω) with h | h
        · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      linarith
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hag, hbf⟩) hsum_le
    rw [ENNReal.toReal_add haf hbg, ENNReal.toReal_add hag hbf] at htoReal
    linarith

/-- Monotonicity of `expectedPayoff` when the larger function has finite positive-part integral. -/
theorem expectedPayoff_mono_ae {P : Measure Ω} {f g : Ω → ℝ} (hle : f ≤ᵐ[P] g)
    (hag : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P ≠ ⊤) :
    expectedPayoff P f ≤ expectedPayoff P g := by
  set af : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P
  set bf : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P
  set ag : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P
  set bg : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (-g ω) 0) ∂P
  have haf_le : af ≤ ag := lintegral_mono_ae <| hle.mono fun ω hω ↦
    ENNReal.ofReal_le_ofReal (max_le_max hω le_rfl)
  have hbg_le : bg ≤ bf := lintegral_mono_ae <| hle.mono fun ω hω ↦
    ENNReal.ofReal_le_ofReal (max_le_max (neg_le_neg hω) le_rfl)
  have haf : af ≠ ⊤ := ne_top_of_le_ne_top hag haf_le
  rw [expectedPayoff_def, expectedPayoff_def]
  change (af : EReal) - (bf : EReal) ≤ (ag : EReal) - (bg : EReal)
  by_cases hbf : bf = ⊤
  · rw [hbf, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  · have hbg : bg ≠ ⊤ := ne_top_of_le_ne_top hbf hbg_le
    rw [ennreal_toEReal_sub_of_lt_top haf hbf, ennreal_toEReal_sub_of_lt_top hag hbg,
      EReal.coe_le_coe_iff]
    linarith [ENNReal.toReal_mono hag haf_le, ENNReal.toReal_mono hbf hbg_le]

end ExtendedExpectation

/-! ### 2. Primal Optimization Problems and Martingale-Duality Equivalence -/

section PrimalProblems

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

/-- Static budget-feasible terminal wealth (Eq. (3.1)): `ξ` is `ℱ T`-measurable,
takes values in `effDom U` almost surely, and satisfies `𝔼[Z_{t₀, T} ξ] ≤ x`. -/
def IsBudgetFeasibleTerminalWealth (M : BlackScholesMarket d) (U : ℝ → EReal)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (x : ℝ) (ξ : Ω → ℝ) : Prop :=
  Measurable[ℱ T] ξ ∧ (∀ᵐ ω ∂P, ξ ω ∈ effDom U) ∧
    Integrable (fun ω ↦ pricingRatio M W t₀ T ω * ξ ω) P ∧
    ∫ ω, pricingRatio M W t₀ T ω * ξ ω ∂P ≤ x

theorem isBudgetFeasibleTerminalWealth_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (x : ℝ) (ξ : Ω → ℝ) :
    IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ ↔
      Measurable[ℱ T] ξ ∧ (∀ᵐ ω ∂P, ξ ω ∈ effDom U) ∧
        Integrable (fun ω ↦ pricingRatio M W t₀ T ω * ξ ω) P ∧
        ∫ ω, pricingRatio M W t₀ T ω * ξ ω ∂P ≤ x := by rfl

/-- Risk-neutral budget identity: `𝔼_{ℚ_{t₀}}[e^{-r(T - t₀)} ξ] = 𝔼[Z_{t₀, T} ξ]`. -/
theorem integral_riskNeutral_eq_integral_pricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (ξ : Ω → ℝ) :
    ∫ ω, Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) * ξ ω ∂(riskNeutralMeasure M W t₀ T P) =
      ∫ ω, pricingRatio M W t₀ T ω * ξ ω ∂P := by
  have hZ_m : Measurable (pricingRatio M W t₀ T) := by
    rw [pricingRatio_def]
    exact ((pricingKernel_measurable M hW T).mono (ℱ.le T) le_rfl).div
      ((pricingKernel_measurable M hW t₀).mono (ℱ.le t₀) le_rfl)
  have hdens_m : Measurable (fun ω ↦ ENNReal.ofReal
      (Real.exp (M.rate * ((T : ℝ) - (t₀ : ℝ))) * pricingRatio M W t₀ T ω)) :=
    (measurable_const.mul hZ_m).ennreal_ofReal
  rw [riskNeutralMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_m
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (pricingRatio_pos ..).le),
    smul_eq_mul]
  have hexp : Real.exp (M.rate * ((T : ℝ) - (t₀ : ℝ))) *
      Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (pricingRatio M W t₀ T ω * ξ ω) * hexp

/-- Equivalent risk-neutral formulation of `IsBudgetFeasibleTerminalWealth`
(Eq. (3.1)). -/
theorem isBudgetFeasibleTerminalWealth_iff_riskNeutral (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) (ξ : Ω → ℝ) :
    IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ ↔
      Measurable[ℱ T] ξ ∧ (∀ᵐ ω ∂P, ξ ω ∈ effDom U) ∧
        Integrable (fun ω ↦ pricingRatio M W t₀ T ω * ξ ω) P ∧
        ∫ ω, Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) * ξ ω ∂(riskNeutralMeasure M W t₀ T P) ≤
          x := by
  rw [isBudgetFeasibleTerminalWealth_def, integral_riskNeutral_eq_integral_pricingRatio M hW t₀ T]

/-- Extended-real value of the static budget-constrained terminal wealth problem
Eq. (3.1). -/
def terminalProblemValueEReal (M : BlackScholesMarket d) (U : ℝ → EReal)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (x : ℝ) : EReal :=
  sSup {v : EReal | ∃ ξ, IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ ∧
    v = expectedUtility U P ξ}

theorem terminalProblemValueEReal_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (x : ℝ) :
    terminalProblemValueEReal M U ℱ P W t₀ T x =
      sSup {v : EReal | ∃ ξ, IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ ∧
        v = expectedUtility U P ξ} := by rfl

/-- Real-valued static terminal wealth value function. -/
def terminalProblemValue (M : BlackScholesMarket d) (U : ℝ → EReal)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (x : ℝ) : ℝ :=
  (terminalProblemValueEReal M U ℱ P W t₀ T x).toReal

theorem terminalProblemValue_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (x : ℝ) :
    terminalProblemValue M U ℱ P W t₀ T x =
      (terminalProblemValueEReal M U ℱ P W t₀ T x).toReal := by rfl

/-- Extended-real value of the dynamic stochastic control problem `(P_{t₀, x})` over
discounted-admissible wealth processes (Eq. (1.1)). -/
def discountedControlValueEReal (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) : EReal :=
  ⨆ (π) (X) (_ : IsDiscountedAdmissibleWealth M U hW t₀ T x π X), expectedUtility U P (X T)

theorem discountedControlValueEReal_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) :
    discountedControlValueEReal M U hW t₀ T x =
      ⨆ (π) (X) (_ : IsDiscountedAdmissibleWealth M U hW t₀ T x π X),
        expectedUtility U P (X T) := by rfl

/-- Real-valued dynamic control value function over discounted-admissible wealth processes. -/
def discountedControlValue (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) : ℝ :=
  (discountedControlValueEReal M U hW t₀ T x).toReal

theorem discountedControlValue_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) :
    discountedControlValue M U hW t₀ T x =
      (discountedControlValueEReal M U hW t₀ T x).toReal := by rfl

/-- Extended-real value of the dynamic stochastic control problem over pointwise-admissible wealth
processes (`X_s ∈ effDom U`). -/
def pointwiseControlValueEReal (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) : EReal :=
  ⨆ (π) (X) (_ : IsPointwiseAdmissibleWealth M U hW t₀ T x π X), expectedUtility U P (X T)

theorem pointwiseControlValueEReal_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) :
    pointwiseControlValueEReal M U hW t₀ T x =
      ⨆ (π) (X) (_ : IsPointwiseAdmissibleWealth M U hW t₀ T x π X),
        expectedUtility U P (X T) := by rfl

/-- Real-valued dynamic control value function over pointwise-admissible wealth processes. -/
def pointwiseControlValue (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) : ℝ :=
  (pointwiseControlValueEReal M U hW t₀ T x).toReal

theorem pointwiseControlValue_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ) :
    pointwiseControlValue M U hW t₀ T x =
      (pointwiseControlValueEReal M U hW t₀ T x).toReal := by rfl

/-- Every discounted-admissible wealth process has a budget-feasible terminal wealth `X_T`. -/
theorem isBudgetFeasibleTerminalWealth_of_discountedAdmissible (M : BlackScholesMarket d)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsDiscountedAdmissibleWealth M U hW t₀ T x π X) :
    IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x (X T) := by
  obtain ⟨hint, -, hle, -⟩ := budget_condExp_le_of_discountedAdmissible M hU hW hc ht₀T hX
  rw [isDiscountedAdmissibleWealth_def] at hX
  refine ⟨hX.1.adapted T, hX.2.mono fun ω hω ↦ ?_, hint, hle⟩
  simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hω T ⟨ht₀T, le_rfl⟩

/-- Every pointwise-admissible wealth process has a budget-feasible terminal wealth `X_T`. -/
theorem isBudgetFeasibleTerminalWealth_of_pointwiseAdmissible (M : BlackScholesMarket d)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPointwiseAdmissibleWealth M U hW t₀ T x π X) :
    IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x (X T) := by
  obtain ⟨hint, -, hle, -⟩ := budget_condExp_le_of_pointwiseAdmissible M hU hW hc ht₀T hX
  rw [isPointwiseAdmissibleWealth_def] at hX
  exact ⟨hX.1.adapted T, hX.2.mono fun ω hω ↦ hω T ⟨ht₀T, le_rfl⟩, hint, hle⟩

private lemma concaveEnvReal_le_utilityConjReal_add {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) {z y : ℝ}
    (hz : z ∈ effDom U) (hy : 0 < y) :
    concaveEnvReal U z ≤ utilityConjReal U y + y * z := by
  have hle := biInf_le (fun w ↦ utilityConj U w + ((z * w : ℝ) : EReal)) (Set.mem_Ioi.mpr hy)
  rw [← concaveEnv_def, ← coe_concaveEnvReal_eq hU hz, ← coe_utilityConjReal_eq hU hInada hy,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- Fenchel–Young duality upper bound (Eq. (3.8)) for the concave
envelope `U^{**}` on any budget-feasible terminal wealth `ξ` and multiplier `y > 0`. -/
theorem expectedUtility_concaveEnv_le_expectedUtilityConj_add (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x y : ℝ} (hy : 0 < y) {ξ : Ω → ℝ}
    (hξ : IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ) :
    expectedUtility (concaveEnv U) P ξ ≤
      ((expectedUtilityConj M U (t₀ : ℝ) y + x * y : ℝ) : EReal) := by
  have hdom' : ∀ᵐ ω ∂P, ξ ω ∈ effDom (concaveEnv U) := by
    simpa only [effDom_concaveEnv_eq hU] using hξ.2.1
  rw [expectedUtility_eq_of_ae_mem hdom']
  have hV_int := integrable_utilityConjReal_pricingRatio M hW hU hInada hPoly ht₀.le hy
  have hZX_int := hξ.2.2.1.const_mul y
  have hdom_le : (fun ω ↦ realVal (concaveEnv U) (ξ ω)) ≤ᵐ[P]
      fun ω ↦ utilityConjReal U (y * pricingRatio M W t₀ T ω) +
        y * (pricingRatio M W t₀ T ω * ξ ω) :=
    hξ.2.1.mono fun ω hω ↦ by
      dsimp only; rw [realVal_def, ← concaveEnvReal_def]
      linarith [concaveEnvReal_le_utilityConjReal_add hU hInada hω
        (mul_pos hy (pricingRatio_pos M W t₀ T ω))]
  refine (expectedPayoff_le_coe_integral_of_ae_le hdom_le (hV_int.add hZX_int)).trans ?_
  rw [EReal.coe_le_coe_iff, integral_add hV_int hZX_int, integral_const_mul,
    integral_utilityConjReal_eq_expectedUtilityConj M hW hθ hU hInada hT ht₀ hy]
  linarith [mul_le_mul_of_nonneg_left hξ.2.2.2 hy.le]

/-- Fenchel–Young duality upper bound (Eq. (3.8)) for `U` on any
budget-feasible terminal wealth `ξ` and multiplier `y > 0`. -/
theorem expectedUtility_le_expectedUtilityConj_add (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x y : ℝ} (hy : 0 < y) {ξ : Ω → ℝ}
    (hξ : IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ) :
    expectedUtility U P ξ ≤ ((expectedUtilityConj M U (t₀ : ℝ) y + x * y : ℝ) : EReal) := by
  have hdom' : ∀ᵐ ω ∂P, ξ ω ∈ effDom (concaveEnv U) := by
    simpa only [effDom_concaveEnv_eq hU] using hξ.2.1
  have hV_int := integrable_utilityConjReal_pricingRatio M hW hU hInada hPoly ht₀.le hy
  have hZX_int := hξ.2.2.1.const_mul y
  have hpos_c : ∫⁻ ω, ENNReal.ofReal (max (realVal (concaveEnv U) (ξ ω)) 0) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lintegral_ofReal_pos_part_lt_top (hV_int.add hZX_int))
      (lintegral_mono_ae <| hξ.2.1.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (max_le_max ?_ le_rfl))
    rw [realVal_def, ← concaveEnvReal_def]; simp only [Pi.add_apply]
    linarith [concaveEnvReal_le_utilityConjReal_add hU hInada hω
      (mul_pos hy (pricingRatio_pos M W t₀ T ω))]
  have hle_c : expectedUtility U P ξ ≤ expectedUtility (concaveEnv U) P ξ := by
    rw [expectedUtility_eq_of_ae_mem hξ.2.1, expectedUtility_eq_of_ae_mem hdom']
    exact expectedPayoff_mono_ae (hξ.2.1.mono fun ω hω ↦ by
      dsimp only; rw [realVal_def (concaveEnv U), ← concaveEnvReal_def]
      exact le_concaveEnvReal_of_mem hU hω)
      hpos_c
  exact hle_c.trans
    (expectedUtility_concaveEnv_le_expectedUtilityConj_add M hW hθ hU hInada hPoly hT ht₀ hy hξ)

/-- Martingale-duality upper bound: every budget-feasible terminal wealth `ξ` satisfies
`expectedUtility U P ξ ≤ dualValueFun M U t₀ x`. -/
theorem expectedUtility_le_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) {ξ : Ω → ℝ}
    (hξ : IsBudgetFeasibleTerminalWealth M U ℱ P W t₀ T x ξ) :
    expectedUtility U P ξ ≤ ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  rw [dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht₀' hx]
  exact expectedUtility_le_expectedUtilityConj_add M hW hθ hU hInada hPoly hT ht₀
    (dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx) hξ

/-- Attainment of `dualValueFun` by `optimalWealthProcess` in extended-real expected utility. -/
theorem expectedUtility_optimalWealthProcess_terminal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    expectedUtility U P (optimalWealthProcess M U hW hθ t₀ T x T) =
      ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  obtain ⟨hint, heq⟩ :=
    integral_realVal_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly hT ht₀ hx
  have hdom := (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le
    (isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx)).2.1
  rw [expectedUtility_eq_coe_integral hdom hint, heq]

/-- Attainment of `dualValueFun` by `optimalWealthProcess` under the concavified utility
`U^{**}`. -/
theorem expectedUtility_concaveEnv_optimalWealthProcess_terminal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    expectedUtility (concaveEnv U) P (optimalWealthProcess M U hW hθ t₀ T x T) =
      ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  have hy := dualMultiplier_pos M hU hInada hPoly hθ (hT ▸ (by exact_mod_cast ht₀)) hx
  obtain ⟨hint, heq⟩ :=
    integral_realVal_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly hT ht₀ hx
  have hdom : ∀ᵐ ω ∂P, optimalWealthProcess M U hW hθ t₀ T x T ω ∈ effDom (concaveEnv U) := by
    rw [effDom_concaveEnv_eq hU]
    exact (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le
      (isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx)).2.1
  have hae : (fun ω ↦ realVal (concaveEnv U) (optimalWealthProcess M U hW hθ t₀ T x T ω)) =ᵐ[P]
      fun ω ↦ realVal U (optimalWealthProcess M U hW hθ t₀ T x T ω) :=
    (optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT ht₀ hx).mono fun ω hω ↦ by
      dsimp only at hω ⊢
      rw [hω, realVal_def, ← concaveEnvReal_def]
      exact concaveEnvReal_conjPoint_eq hU hInada (mul_pos hy (pricingRatio_pos ..))
  rw [expectedUtility_eq_of_ae_mem hdom, expectedPayoff_congr_ae hae,
    expectedPayoff_eq_coe_integral hint, heq]

/-- Exact identification of the extended-real dynamic control value with `dualValueFun`
(Theorem 4.4, Eq. (3.10)). -/
theorem discountedControlValueEReal_eq_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    discountedControlValueEReal M U hW t₀ T x = ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [discountedControlValueEReal_def]
    refine iSup_le fun π ↦ iSup_le fun X ↦ iSup_le fun hX ↦
      expectedUtility_le_dualValueFun M hW hθ hU hInada hPoly hT ht₀ hx
        (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le hX)
  · rw [← expectedUtility_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly hT ht₀ hx,
      discountedControlValueEReal_def]
    exact le_iSup_of_le (optimalPortfolio M U W t₀ T x) <|
      le_iSup_of_le (optimalWealthProcess M U hW hθ t₀ T x) <|
        le_iSup_of_le (isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx)
          le_rfl

/-- Exact identification of the real-valued dynamic control value with `dualValueFun`. -/
theorem discountedControlValue_eq_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    discountedControlValue M U hW t₀ T x = dualValueFun M U (t₀ : ℝ) x := by
  rw [discountedControlValue_def,
    discountedControlValueEReal_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx,
    EReal.toReal_coe]

/-- Exact identification of the static budget-constrained terminal value (Eq. (3.1))
with `dualValueFun`. -/
theorem terminalProblemValueEReal_eq_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    terminalProblemValueEReal M U ℱ P W t₀ T x = ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [terminalProblemValueEReal_def]
    refine sSup_le ?_; rintro v ⟨ξ, hξ, rfl⟩
    exact expectedUtility_le_dualValueFun M hW hθ hU hInada hPoly hT ht₀ hx hξ
  · rw [← expectedUtility_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly hT ht₀ hx,
      terminalProblemValueEReal_def]
    exact le_sSup ⟨optimalWealthProcess M U hW hθ t₀ T x T,
      isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le
        (isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx), rfl⟩

/-- Real-valued static terminal wealth value equals `dualValueFun`. -/
theorem terminalProblemValue_eq_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    terminalProblemValue M U ℱ P W t₀ T x = dualValueFun M U (t₀ : ℝ) x := by
  rw [terminalProblemValue_def,
    terminalProblemValueEReal_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx,
    EReal.toReal_coe]

/-- When `L = 0`, the pointwise-admissible control value equals `dualValueFun` in `EReal`. -/
theorem pointwiseControlValueEReal_eq_dualValueFun_of_L_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom 0 M (t₀ : ℝ)) :
    pointwiseControlValueEReal M U hW t₀ T x = ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  have heq : pointwiseControlValueEReal M U hW t₀ T x =
      discountedControlValueEReal M U hW t₀ T x := by
    rw [pointwiseControlValueEReal_def, discountedControlValueEReal_def]
    refine iSup_congr fun π ↦ iSup_congr fun X ↦
      iSup_congr_Prop
        (isDiscountedAdmissibleWealth_iff_pointwise_of_L_zero M hU hW t₀ T x π X).symm
        fun _ ↦ rfl
  rw [heq]
  exact discountedControlValueEReal_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx

/-- When `L = 0`, the real-valued pointwise-admissible control value equals `dualValueFun`. -/
theorem pointwiseControlValue_eq_dualValueFun_of_L_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom 0 M (t₀ : ℝ)) :
    pointwiseControlValue M U hW t₀ T x = dualValueFun M U (t₀ : ℝ) x := by
  rw [pointwiseControlValue_def,
    pointwiseControlValueEReal_eq_dualValueFun_of_L_zero M hW hc hθ hU hInada hPoly hT ht₀ hx,
    EReal.toReal_coe]

/-- Concavification principle (Eq. (3.10)): the dynamic control value for
`concaveEnv U` equals `dualValueFun M U` in `EReal`. -/
theorem discountedControlValueEReal_concaveEnv_eq_dualValueFun (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    discountedControlValueEReal M (concaveEnv U) hW t₀ T x =
      ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hy := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  have hadm_iff : ∀ π X, IsDiscountedAdmissibleWealth M (concaveEnv U) hW t₀ T x π X ↔
      IsDiscountedAdmissibleWealth M U hW t₀ T x π X := fun π X ↦ by
    simp only [isDiscountedAdmissibleWealth_def, effDom_concaveEnv_eq hU]
  refine le_antisymm ?_ ?_
  · rw [discountedControlValueEReal_def]
    refine iSup_le fun π ↦ iSup_le fun X ↦ iSup_le fun hX ↦ ?_
    rw [dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht₀' hx]
    exact expectedUtility_concaveEnv_le_expectedUtilityConj_add M hW hθ hU hInada hPoly hT ht₀ hy
      (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le
        ((hadm_iff π X).mp hX))
  · rw [← expectedUtility_concaveEnv_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly
        hT ht₀ hx, discountedControlValueEReal_def]
    exact le_iSup_of_le (optimalPortfolio M U W t₀ T x) <|
      le_iSup_of_le (optimalWealthProcess M U hW hθ t₀ T x) <|
        le_iSup_of_le ((hadm_iff _ _).mpr
          (isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx)) le_rfl

/-- Concavification principle (Eq. (3.10) / line 1254): the primal control
value for `U` equals the primal control value for `concaveEnv U`. -/
theorem discountedControlValue_eq_concaveEnv (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    discountedControlValue M U hW t₀ T x =
      discountedControlValue M (concaveEnv U) hW t₀ T x := by
  rw [discountedControlValue_def, discountedControlValue_def,
    discountedControlValueEReal_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx,
    discountedControlValueEReal_concaveEnv_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx]

/-- Direct primal control-linearity proof of concavity of `x ↦ discountedControlValue M U hW t₀ T x`
via `IsWealthProcess.convexComb` and concavification (Lemma 5.2,
lines 1250–1283). -/
theorem concaveOn_discountedControlValue_via_control (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) :
    ConcaveOn ℝ (discountedDom L M (t₀ : ℝ)) (discountedControlValue M U hW t₀ T) := by
  refine ⟨by rw [discountedDom_def]; exact convex_Ioi _, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxab : a * x₁ + b * x₂ ∈ discountedDom L M (t₀ : ℝ) := by
    rw [discountedDom_def] at hx₁ hx₂ ⊢
    simpa only [smul_eq_mul] using
      convex_Ioi (L * Real.exp (-M.rate * (M.horizon - (t₀ : ℝ)))) hx₁ hx₂ ha hb hab
  let π₁ := optimalPortfolio M U W t₀ T x₁
  let X₁ := optimalWealthProcess M U hW hθ t₀ T x₁
  let π₂ := optimalPortfolio M U W t₀ T x₂
  let X₂ := optimalWealthProcess M U hW hθ t₀ T x₂
  have hopt₁ := isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx₁
  have hopt₂ := isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx₂
  let πab : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ a • π₁ s ω + b • π₂ s ω
  let Xab : ℝ≥0 → Ω → ℝ := fun s ω ↦ a * X₁ s ω + b * X₂ s ω
  have hXab_U : IsDiscountedAdmissibleWealth M U hW t₀ T (a * x₁ + b * x₂) πab Xab := by
    rw [isDiscountedAdmissibleWealth_def] at hopt₁ hopt₂ ⊢
    refine ⟨hopt₁.1.convexComb hc hopt₂.1 a b, ?_⟩
    filter_upwards [hopt₁.2, hopt₂.2] with ω h1 h2 s hs
    simpa only [Xab, smul_eq_mul, mul_add, mul_left_comm] using
      hU.convex_effDom (h1 s hs) (h2 s hs) ha hb hab
  have hXab_adm :
      IsDiscountedAdmissibleWealth M (concaveEnv U) hW t₀ T (a * x₁ + b * x₂) πab Xab := by
    simpa only [isDiscountedAdmissibleWealth_def, effDom_concaveEnv_eq hU] using hXab_U
  obtain ⟨hint₁, heq₁⟩ :=
    integral_realVal_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly hT ht₀ hx₁
  obtain ⟨hint₂, heq₂⟩ :=
    integral_realVal_optimalWealthProcess_terminal M hW hc hθ hU hInada hPoly hT ht₀ hx₂
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hconv₁ : (fun ω ↦ concaveEnvReal U (X₁ T ω)) =ᵐ[P] fun ω ↦ realVal U (X₁ T ω) :=
    (optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT ht₀ hx₁).mono fun ω hω ↦ by
      dsimp only [X₁] at hω ⊢
      rw [hω]; exact concaveEnvReal_conjPoint_eq hU hInada
        (mul_pos (dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx₁) (pricingRatio_pos ..))
  have hconv₂ : (fun ω ↦ concaveEnvReal U (X₂ T ω)) =ᵐ[P] fun ω ↦ realVal U (X₂ T ω) :=
    (optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT ht₀ hx₂).mono fun ω hω ↦ by
      dsimp only [X₂] at hω ⊢
      rw [hω]; exact concaveEnvReal_conjPoint_eq hU hInada
        (mul_pos (dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx₂) (pricingRatio_pos ..))
  have hint_c₁ := hint₁.congr hconv₁.symm
  have hint_c₂ := hint₂.congr hconv₂.symm
  have hdom₁ := (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le hopt₁).2.1
  have hdom₂ := (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le hopt₂).2.1
  have hXab_feas := isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc ht₀.le hXab_U
  have hdom_ab : ∀ᵐ ω ∂P, Xab T ω ∈ effDom (concaveEnv U) := by
    simpa only [effDom_concaveEnv_eq hU] using hXab_feas.2.1
  have hpt_le : (fun ω ↦ a * concaveEnvReal U (X₁ T ω) + b * concaveEnvReal U (X₂ T ω)) ≤ᵐ[P]
      fun ω ↦ realVal (concaveEnv U) (Xab T ω) := by
    filter_upwards [hdom₁, hdom₂] with ω h1 h2
    rw [realVal_def, ← concaveEnvReal_def]
    simpa only [smul_eq_mul] using (concaveOn_concaveEnvReal hU).2 h1 h2 ha hb hab
  have hy := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hxab
  have hV_int := integrable_utilityConjReal_pricingRatio M hW hU hInada hPoly ht₀.le hy
  let y_ab := dualMultiplier M U (t₀ : ℝ) (a * x₁ + b * x₂)
  have hpos_ne_top : ∫⁻ ω, ENNReal.ofReal (max (realVal (concaveEnv U) (Xab T ω)) 0) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (lintegral_ofReal_pos_part_lt_top (hV_int.add (hXab_feas.2.2.1.const_mul y_ab)))
      (lintegral_mono_ae <| hXab_feas.2.1.mono fun ω hω ↦
        ENNReal.ofReal_le_ofReal (max_le_max ?_ le_rfl))
    rw [realVal_def, ← concaveEnvReal_def]; simp only [Pi.add_apply]
    linarith [concaveEnvReal_le_utilityConjReal_add hU hInada hω
      (mul_pos hy (pricingRatio_pos M W t₀ T ω))]
  have hEReal_le : ((a * discountedControlValue M U hW t₀ T x₁ +
        b * discountedControlValue M U hW t₀ T x₂ : ℝ) : EReal) ≤
      discountedControlValueEReal M (concaveEnv U) hW t₀ T (a * x₁ + b * x₂) := by
    have hcomb_eq : a * discountedControlValue M U hW t₀ T x₁ +
        b * discountedControlValue M U hW t₀ T x₂ =
        ∫ ω, ((fun ω ↦ a * concaveEnvReal U (X₁ T ω)) +
          (fun ω ↦ b * concaveEnvReal U (X₂ T ω))) ω ∂P := by
      simp only [Pi.add_apply]
      rw [integral_add (hint_c₁.const_mul a) (hint_c₂.const_mul b), integral_const_mul,
        integral_const_mul, integral_congr_ae hconv₁, integral_congr_ae hconv₂, heq₁, heq₂,
        discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx₁,
        discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx₂]
    rw [hcomb_eq,
      ← expectedPayoff_eq_coe_integral ((hint_c₁.const_mul a).add (hint_c₂.const_mul b))]
    refine (expectedPayoff_mono_ae hpt_le hpos_ne_top).trans ?_
    rw [← expectedUtility_eq_of_ae_mem hdom_ab, discountedControlValueEReal_def]
    exact le_iSup_of_le πab (le_iSup_of_le Xab (le_iSup_of_le hXab_adm le_rfl))
  rw [discountedControlValueEReal_concaveEnv_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hxab,
    EReal.coe_le_coe_iff,
    ← discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hxab] at hEReal_le
  exact hEReal_le

/-- Strict monotonicity of the primal dynamic control value function in wealth (line 1336). -/
theorem strictMonoOn_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) :
    StrictMonoOn (discountedControlValue M U hW t₀ T) (discountedDom L M (t₀ : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx₁,
    discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx₂]
  exact strictMonoOn_dualValueFun M hU hInada hPoly hθ (hT ▸ (by exact_mod_cast ht₀)) hx₁ hx₂ hlt

/-- Strict concavity of the primal dynamic control value function in wealth. -/
theorem strictConcaveOn_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) :
    StrictConcaveOn ℝ (discountedDom L M (t₀ : ℝ)) (discountedControlValue M U hW t₀ T) := by
  refine ⟨by rw [discountedDom_def]; exact convex_Ioi _, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have hxab : a • x₁ + b • x₂ ∈ discountedDom L M (t₀ : ℝ) := by
    rw [discountedDom_def] at hx₁ hx₂ ⊢
    exact convex_Ioi (L * Real.exp (-M.rate * (M.horizon - (t₀ : ℝ)))) hx₁ hx₂ ha.le hb.le hab
  rw [discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx₁,
    discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hx₂,
    discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀ hxab]
  exact (strictConcaveOn_dualValueFun M hU hInada hPoly hθ
    (hT ▸ (by exact_mod_cast ht₀))).2 hx₁ hx₂ hne ha hb hab

end PrimalProblems

/-! ### 3. Dynamic Programming Principle -/

section DynamicProgramming

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

private lemma pricingRatio_mul_pricingRatio_dpp (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ s T : ℝ≥0) (ω : Ω) :
    pricingRatio M W t₀ s ω * pricingRatio M W s T ω = pricingRatio M W t₀ T ω := by
  simp only [pricingRatio_apply]
  field_simp [(pricingKernel_pos M W s ω).ne', (pricingKernel_pos M W t₀ ω).ne']

private lemma exists_measurable_eqOn_antitone {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ z : ℝ, 0 < z → f z = g z := by
  let hsub : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ f x.1
  have hanti : Antitone hsub := fun x y hxy ↦ hf x.2 y.2 hxy
  refine ⟨fun z ↦ if hz : z ∈ Set.Ioi (0 : ℝ) then hsub ⟨z, hz⟩ else 0,
    Measurable.dite hanti.measurable measurable_const measurableSet_Ioi, fun z hz ↦ ?_⟩
  simp [hsub, hz]

/-- Conditional expectation tower identity for `utilityConjReal`:
`𝔼[V(y Z_{t₀, T}) | ℱ s] = expectedUtilityConj M U s (y Z_{t₀, s})` almost surely. -/
theorem condExp_utilityConjReal_pricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {y : ℝ} (hy : 0 < y) :
    P[fun ω ↦ utilityConjReal U (y * pricingRatio M W t₀ T ω) | ℱ s] =ᵐ[P]
      fun ω ↦ expectedUtilityConj M U (s : ℝ) (y * pricingRatio M W t₀ s ω) := by
  have := hW.isProbabilityMeasure
  obtain ⟨gI, hgIm, hgIeq⟩ := exists_measurable_eqOn_antitone (antitoneOn_conjPoint hU hInada)
  have hanti_c : AntitoneOn (fun z ↦ concaveEnvReal U (conjPoint U z)) (Set.Ioi 0) :=
    fun y₁ hy₁ y₂ hy₂ hle ↦ monotoneOn_concaveEnvReal hU (conjPoint_mem_effDom hU hInada hy₂)
      (conjPoint_mem_effDom hU hInada hy₁) (antitoneOn_conjPoint hU hInada hy₁ hy₂ hle)
  obtain ⟨gU, hgUm, hgUeq⟩ := exists_measurable_eqOn_antitone hanti_c
  let f : ℝ × ℝ → ℝ := fun p ↦ gU (y * (p.1 * p.2)) - (y * (p.1 * p.2)) * gI (y * (p.1 * p.2))
  have hf_meas : Measurable f :=
    (hgUm.comp (measurable_const.mul (measurable_fst.mul measurable_snd))).sub
      ((measurable_const.mul (measurable_fst.mul measurable_snd)).mul
        (hgIm.comp (measurable_const.mul (measurable_fst.mul measurable_snd))))
  have hX : Measurable[ℱ s] (pricingRatio M W t₀ s) :=
    measurable_pricingRatio_filtration M hW ht₀s
  have hY : Measurable (pricingRatio M W s T) := by
    rw [pricingRatio_def]
    exact ((pricingKernel_measurable M hW T).mono (ℱ.le T) le_rfl).div
      ((pricingKernel_measurable M hW s).mono (ℱ.le s) le_rfl)
  have hval (z : ℝ) (hz : 0 < z) : utilityConjReal U z = gU z - z * gI z := by
    rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hz,
      ← concaveEnvReal_conjPoint_eq hU hInada hz, hgUeq z hz, hgIeq z hz]
  have heq : (fun ω ↦ utilityConjReal U (y * pricingRatio M W t₀ T ω)) =
      fun ω ↦ f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω) := by
    ext ω; dsimp only [f]
    rw [pricingRatio_mul_pricingRatio_dpp, hval _ (mul_pos hy (pricingRatio_pos M W t₀ T ω))]
  have hint : Integrable (fun ω ↦ f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω)) P :=
    heq ▸ integrable_utilityConjReal_pricingRatio M hW hU hInada hPoly (ht₀s.trans hsT.le) hy
  rw [heq]
  refine (condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) hX hY
    (indep_pricingRatio M hW hsT.le) hf_meas.stronglyMeasurable hint).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, integral_map hY.aemeasurable
    (show Measurable (fun z : ℝ ↦ f (pricingRatio M W t₀ s ω, z)) from
      hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  have hpos : 0 < pricingRatio M W t₀ s ω := pricingRatio_pos M W t₀ s ω
  calc ∫ ω', f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω') ∂P
      = ∫ ω', utilityConjReal U ((y * pricingRatio M W t₀ s ω) * pricingRatio M W s T ω') ∂P := by
        refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
        dsimp only [f]
        rw [← mul_assoc, hval _ (mul_pos (mul_pos hy hpos) (pricingRatio_pos M W s T ω'))]
    _ = expectedUtilityConj M U (s : ℝ) (y * pricingRatio M W t₀ s ω) :=
        integral_utilityConjReal_eq_expectedUtilityConj M hW hθ hU hInada hT hsT (mul_pos hy hpos)

/-- Tower-property integrability and expectation identity for `expectedUtilityConj`. -/
theorem integral_expectedUtilityConj_pricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ expectedUtilityConj M U (s : ℝ) (y * pricingRatio M W t₀ s ω)) P ∧
      ∫ ω, expectedUtilityConj M U (s : ℝ) (y * pricingRatio M W t₀ s ω) ∂P =
        expectedUtilityConj M U (t₀ : ℝ) y := by
  have := hW.isProbabilityMeasure
  have hce := condExp_utilityConjReal_pricingRatio M hW hθ hU hInada hPoly hT ht₀s hsT hy
  refine ⟨integrable_condExp.congr hce, ?_⟩
  rw [← integral_congr_ae hce, integral_condExp (ℱ.le s),
    integral_utilityConjReal_eq_expectedUtilityConj M hW hθ hU hInada hT
      (lt_of_le_of_lt ht₀s hsT) hy]

/-- Conditional expectation tower identity for `expectedConcaveEnv`:
`𝔼[U^{**}(I(y Z_{t₀, T})) | ℱ s] = expectedConcaveEnv M U s (y Z_{t₀, s})` almost surely. -/
theorem condExp_concaveEnvReal_conjPoint_pricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {y : ℝ} (hy : 0 < y) :
    P[fun ω ↦ concaveEnvReal U (conjPoint U (y * pricingRatio M W t₀ T ω)) | ℱ s] =ᵐ[P]
      fun ω ↦ expectedConcaveEnv M U (s : ℝ) (y * pricingRatio M W t₀ s ω) := by
  have := hW.isProbabilityMeasure
  have hanti_c : AntitoneOn (fun z ↦ concaveEnvReal U (conjPoint U z)) (Set.Ioi 0) :=
    fun y₁ hy₁ y₂ hy₂ hle ↦ monotoneOn_concaveEnvReal hU (conjPoint_mem_effDom hU hInada hy₂)
      (conjPoint_mem_effDom hU hInada hy₁) (antitoneOn_conjPoint hU hInada hy₁ hy₂ hle)
  obtain ⟨gU, hgUm, hgUeq⟩ := exists_measurable_eqOn_antitone hanti_c
  let f : ℝ × ℝ → ℝ := fun p ↦ gU (y * (p.1 * p.2))
  have hf_meas : Measurable f :=
    hgUm.comp (measurable_const.mul (measurable_fst.mul measurable_snd))
  have hX : Measurable[ℱ s] (pricingRatio M W t₀ s) :=
    measurable_pricingRatio_filtration M hW ht₀s
  have hY : Measurable (pricingRatio M W s T) := by
    rw [pricingRatio_def]
    exact ((pricingKernel_measurable M hW T).mono (ℱ.le T) le_rfl).div
      ((pricingKernel_measurable M hW s).mono (ℱ.le s) le_rfl)
  have heq : (fun ω ↦ concaveEnvReal U (conjPoint U (y * pricingRatio M W t₀ T ω))) =
      fun ω ↦ f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω) := by
    ext ω; dsimp only [f]
    rw [pricingRatio_mul_pricingRatio_dpp, hgUeq _ (mul_pos hy (pricingRatio_pos M W t₀ T ω))]
  have hint : Integrable (fun ω ↦ f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω)) P :=
    heq ▸ integrable_concaveEnvReal_conjPoint_pricingRatio M hW hU hInada hPoly
      (ht₀s.trans hsT.le) hy
  rw [heq]
  refine (condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) hX hY
    (indep_pricingRatio M hW hsT.le) hf_meas.stronglyMeasurable hint).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, integral_map hY.aemeasurable
    (show Measurable (fun z : ℝ ↦ f (pricingRatio M W t₀ s ω, z)) from
      hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  have hpos : 0 < pricingRatio M W t₀ s ω := pricingRatio_pos M W t₀ s ω
  calc ∫ ω', f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω') ∂P
      = ∫ ω', concaveEnvReal U
          (conjPoint U ((y * pricingRatio M W t₀ s ω) * pricingRatio M W s T ω')) ∂P := by
        refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
        dsimp only [f]
        rw [← mul_assoc, hgUeq _ (mul_pos (mul_pos hy hpos) (pricingRatio_pos M W s T ω'))]
    _ = expectedConcaveEnv M U (s : ℝ) (y * pricingRatio M W t₀ s ω) :=
        integral_concaveEnvReal_conjPoint_eq_expectedConcaveEnv M hW hθ hU hInada hT hsT
          (mul_pos hy hpos)

/-- Tower-property integrability and expectation identity for `expectedConcaveEnv`. -/
theorem integral_expectedConcaveEnv_pricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ expectedConcaveEnv M U (s : ℝ) (y * pricingRatio M W t₀ s ω)) P ∧
      ∫ ω, expectedConcaveEnv M U (s : ℝ) (y * pricingRatio M W t₀ s ω) ∂P =
        expectedConcaveEnv M U (t₀ : ℝ) y := by
  have := hW.isProbabilityMeasure
  have hce := condExp_concaveEnvReal_conjPoint_pricingRatio M hW hθ hU hInada hPoly hT ht₀s hsT hy
  refine ⟨integrable_condExp.congr hce, ?_⟩
  rw [← integral_congr_ae hce, integral_condExp (ℱ.le s),
    integral_concaveEnvReal_conjPoint_eq_expectedConcaveEnv M hW hθ hU hInada hT
      (lt_of_le_of_lt ht₀s hsT) hy]

/-- Boundary-safe Fenchel upper bound for `discountedControlValue`: holds for every wealth level
`w` with `e^{r (T - s)} w ∈ effDom U` (including the left boundary when `L ∈ effDom U`) and every
`y > 0`. -/
theorem discountedControlValue_le_expectedUtilityConj_add (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (hsT : s < T) {w y : ℝ} (hw : Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * w ∈ effDom U)
    (hy : 0 < y) :
    discountedControlValue M U hW s T w ≤ expectedUtilityConj M U (s : ℝ) y + w * y := by
  have := hW.isProbabilityMeasure
  have hupper : discountedControlValueEReal M U hW s T w ≤
      ((expectedUtilityConj M U (s : ℝ) y + w * y : ℝ) : EReal) := by
    rw [discountedControlValueEReal_def]
    refine iSup_le fun π ↦ iSup_le fun X ↦ iSup_le fun hX ↦ ?_
    exact expectedUtility_le_expectedUtilityConj_add M hW hθ hU hInada hPoly hT hsT hy
      (isBudgetFeasibleTerminalWealth_of_discountedAdmissible M hU hW hc hsT.le hX)
  let Xbond : ℝ≥0 → Ω → ℝ := fun u _ ↦ w * Real.exp (M.rate * ((u : ℝ) - (s : ℝ)))
  have hbond_adm : IsDiscountedAdmissibleWealth M U hW s T w 0 Xbond := by
    rw [isDiscountedAdmissibleWealth_def]
    refine ⟨IsWealthProcess.pureBond M hW hc s T w, .of_forall fun _ u _ ↦ ?_⟩
    have hexp : Real.exp (M.rate * ((T : ℝ) - (u : ℝ))) *
        (w * Real.exp (M.rate * ((u : ℝ) - (s : ℝ)))) =
        Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * w := by
      calc Real.exp (M.rate * ((T : ℝ) - (u : ℝ))) *
            (w * Real.exp (M.rate * ((u : ℝ) - (s : ℝ))))
          = (Real.exp (M.rate * ((T : ℝ) - (u : ℝ))) *
              Real.exp (M.rate * ((u : ℝ) - (s : ℝ)))) * w := by ring
        _ = Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * w := by
            rw [← Real.exp_add]; congr 2; ring
    simpa only [Xbond, hexp] using hw
  have hbond_val : expectedUtility U P (Xbond T) =
      ((realVal U (Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * w) : ℝ) : EReal) := by
    have heq : Xbond T = fun _ ↦ Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * w := by
      ext _; dsimp only [Xbond]; ring
    rw [heq, expectedUtility_eq_coe_integral (.of_forall fun _ ↦ hw) (integrable_const _)]
    simp
  have hlower : ((realVal U (Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * w) : ℝ) : EReal) ≤
      discountedControlValueEReal M U hW s T w := by
    rw [← hbond_val, discountedControlValueEReal_def]
    exact le_iSup_of_le 0 (le_iSup_of_le Xbond (le_iSup_of_le hbond_adm le_rfl))
  have hne_top : discountedControlValueEReal M U hW s T w ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper
  have hne_bot : discountedControlValueEReal M U hW s T w ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlower
  rw [discountedControlValue_def, ← EReal.coe_le_coe_iff,
    EReal.coe_toReal hne_top hne_bot]
  exact hupper

/-- **Dynamic Programming Principle** in `EReal` (Appendix proof of Lemma 5.3):
for `t₀ ≤ s < T = M.horizon` and `x ∈ discountedDom L M t₀`,
`u(t₀, x) = sup_{(π, X) admissible} 𝔼[u(s, X_s)]`. -/
theorem dpp_discountedControlValueEReal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    discountedControlValueEReal M U hW t₀ T x =
      ⨆ (π) (X) (_ : IsDiscountedAdmissibleWealth M U hW t₀ T x π X),
        expectedPayoff P (fun ω ↦ discountedControlValue M U hW s T (X s ω)) := by
  have ht₀T : t₀ < T := lt_of_le_of_lt ht₀s hsT
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀T)
  have hs' : (s : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hsT)
  set y₀ : ℝ := dualMultiplier M U (t₀ : ℝ) x
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  rw [discountedControlValueEReal_eq_dualValueFun M hW hc hθ hU hInada hPoly hT ht₀T hx]
  refine le_antisymm ?_ ?_
  · have hopt := isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀T hx
    have hae : (fun ω ↦ discountedControlValue M U hW s T
          (optimalWealthProcess M U hW hθ t₀ T x s ω)) =ᵐ[P]
        fun ω ↦ expectedConcaveEnv M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) := by
      filter_upwards [optimalWealthProcess_eq_dualExpectation_ae M hW hc hθ hU hInada hPoly hT
        ht₀T hx] with ω hω
      rw [hω s ⟨ht₀s, hsT⟩]
      have hyZ : 0 < y₀ * pricingRatio M W t₀ s ω := mul_pos hy₀ (pricingRatio_pos M W t₀ s ω)
      have hmem : dualExpectation M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) ∈
          discountedDom L M (s : ℝ) := by
        rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ hs']
        exact ⟨_, hyZ, rfl⟩
      rw [discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT hsT hmem,
        dualValueFun_def,
        dualMultiplier_dualExpectation M hU hInada hPoly hθ hs' hyZ]
    obtain ⟨hint_c, heq_c⟩ :=
      integral_expectedConcaveEnv_pricingRatio M hW hθ hU hInada hPoly hT ht₀s hsT hy₀
    have hval : expectedPayoff P
          (fun ω ↦ discountedControlValue M U hW s T
            (optimalWealthProcess M U hW hθ t₀ T x s ω)) =
        ((dualValueFun M U (t₀ : ℝ) x : ℝ) : EReal) := by
      rw [expectedPayoff_congr_ae hae, expectedPayoff_eq_coe_integral hint_c, heq_c,
        dualValueFun_def]
    rw [← hval]
    exact le_iSup_of_le (optimalPortfolio M U W t₀ T x) <|
      le_iSup_of_le (optimalWealthProcess M U hW hθ t₀ T x) <|
        le_iSup_of_le hopt le_rfl
  · refine iSup_le fun π ↦ iSup_le fun X ↦ iSup_le fun hX ↦ ?_
    rw [isDiscountedAdmissibleWealth_def] at hX
    have hX_sub : IsWealthProcess M hW t₀ s x π X :=
      ⟨hX.1.admissible_portfolio, hX.1.adapted, hX.1.ae_continuous,
        hX.1.sde.mono fun ω hω u hu ↦ hω u ⟨hu.1, hu.2.trans hsT.le⟩⟩
    obtain ⟨hZX_int, -, hZX_le, -⟩ := budget_condExp_le_of_lower_bound M hW hc ht₀s hX_sub
      ⟨L * Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))), hX.2.mono fun ω hω u hu ↦ by
        have hmul := mul_le_mul_of_nonneg_right
          (hU.effDom_subset_Ici (hω u ⟨hu.1, hu.2.trans hsT.le⟩))
          (Real.exp_pos (-M.rate * ((T : ℝ) - (t₀ : ℝ)))).le
        rwa [show Real.exp (M.rate * ((T : ℝ) - (u : ℝ))) * X u ω *
            Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) =
            Real.exp (-M.rate * ((u : ℝ) - (t₀ : ℝ))) * X u ω by
              rw [mul_right_comm, ← Real.exp_add]; congr 2; ring] at hmul⟩
    obtain ⟨hV_int, hV_eq⟩ :=
      integral_expectedUtilityConj_pricingRatio M hW hθ hU hInada hPoly hT ht₀s hsT hy₀
    have hdom_le : (fun ω ↦ discountedControlValue M U hW s T (X s ω)) ≤ᵐ[P]
        fun ω ↦ expectedUtilityConj M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) +
          y₀ * (pricingRatio M W t₀ s ω * X s ω) :=
      hX.2.mono fun ω hω ↦ by
        have h1 := discountedControlValue_le_expectedUtilityConj_add M hW hc hθ hU hInada hPoly
          hT hsT (hω s ⟨ht₀s, hsT.le⟩) (mul_pos hy₀ (pricingRatio_pos M W t₀ s ω))
        linarith
    refine (expectedPayoff_le_coe_integral_of_ae_le hdom_le
      (hV_int.add (hZX_int.const_mul y₀))).trans ?_
    rw [EReal.coe_le_coe_iff, integral_add hV_int (hZX_int.const_mul y₀), integral_const_mul,
      hV_eq, dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht₀' hx]
    have hmul := mul_le_mul_of_nonneg_left hZX_le hy₀.le
    dsimp only [y₀] at hmul ⊢
    linarith

/-- Real-valued Dynamic Programming Principle. -/
theorem dpp_discountedControlValue (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    discountedControlValue M U hW t₀ T x =
      (⨆ (π) (X) (_ : IsDiscountedAdmissibleWealth M U hW t₀ T x π X),
        expectedPayoff P (fun ω ↦ discountedControlValue M U hW s T (X s ω))).toReal := by
  rw [discountedControlValue_def,
    dpp_discountedControlValueEReal M hW hc hθ hU hInada hPoly hT ht₀s hsT hx]

end DynamicProgramming

attribute [nolint defsWithUnderscore]
  expectedPayoff expectedUtility IsBudgetFeasibleTerminalWealth discountedControlValueEReal
  discountedControlValue pointwiseControlValueEReal pointwiseControlValue

end Papers.arxiv_2604_14924
