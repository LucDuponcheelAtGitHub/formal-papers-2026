module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Order, Increasing Convex Order, and Martingale Couplings

This module formalizes the foundational stochastic order definitions and characterizations from
Sections 1.1–1.2 and Section 3 (Lemma 8) of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`):

1. **Extended expectations of convex functions**: `extendedExpectation` in `EReal`, finiteness of
   the negative part for convex functions of `L¹` random vectors via supporting hyperplanes, and
   agreement with Bochner expectation on integrable functions and `+∞` otherwise.
2. **Scalar increasing convex order**: `IncreasingConvexOrderRV`, equivalence with measure-level
   `ProbabilityTheory.IsIncreasingConvexOrder`, equivalence with strict-monotone convex test
   functions, stop-loss and nonnegative stop-loss characterizations, and upper quantile tail
   characterization.
3. **Scalar and multivariate convex order**: `ConvexOrderRV` on finite-dimensional real inner
   product Borel spaces, equivalence with `ProbabilityTheory.ConvexOrder`, Lipschitz convex test
   characterization, scalar stop-loss/put/absolute-deviation `List.TFAE` and lower quantile
   characterizations, Strassen martingale-coupling characterization, and the finite-support linear
   programming criterion.

## Main declarations

* `Papers.«arxiv-2610.07404».extendedExpectation`: extended expectation `𝔼[f⁺] - 𝔼[f⁻]` in `EReal`.
* `Papers.«arxiv-2610.07404».IncreasingConvexOrderRV`: increasing convex order `X ≲_icx Y` for
  real `L¹` random variables via extended expectations.
* `Papers.«arxiv-2610.07404».ConvexOrderRV`: convex order `X ≲_cx Y` for `L¹` random vectors in a
  finite-dimensional real inner product Borel space.
* `Papers.«arxiv-2610.07404».convexOrderRV_iff_forall_lipschitz`: Lipschitz convex test-function
  characterization of multivariate convex order.
* `Papers.«arxiv-2610.07404».tfae_convexOrderRV_real`: four-way scalar equivalence between convex
  order, stop-loss, put, and absolute-deviation tests.
* `Papers.«arxiv-2610.07404».convexOrderRV_iff_exists_martingaleCoupling`: Strassen's martingale
  coupling theorem in random-vector form.
* `Papers.«arxiv-2610.07404».convexOrder_dirac_sum_iff_exists_coupling_matrix`: finite-support
  linear-programming characterization of convex order.

## Source correspondence

* Section 1.1, Footnote 1: `extendedExpectation`,
  `lintegral_negPart_comp_lt_top_of_convexOn`, `extendedExpectation_comp_eq_coe_integral`,
  `extendedExpectation_comp_eq_top_of_not_integrable`, `extendedExpectation_convexOn_comp_eq_map`.
* Section 1.1, Footnote 2, Eq. (1), quantile and equal-mean characterizations, and Remark 1:
  `IncreasingConvexOrderRV`, `increasingConvexOrderRV_iff_isIncreasingConvexOrder_map`,
  `increasingConvexOrderRV_iff_forall_strictMono`, `increasingConvexOrderRV_iff_stopLoss`,
  `increasingConvexOrderRV_iff_stopLoss_nonneg`, `increasingConvexOrderRV_iff_quantile`,
  `convexOrderRV_iff_increasingConvexOrderRV_and_integral_eq`, `tfae_convexOrderRV_real`,
  `convexOrderRV_iff_quantile`.
* Section 1.1–1.2, Strassen's theorem, and finite-support LP criterion: `ConvexOrderRV`,
  `convexOrderRV_iff_convexOrder_map`, `convexOrderRV_iff_exists_martingaleCoupling`,
  `convexOrder_dirac_sum_iff_exists_coupling_matrix`.
* Section 3, Lemma 8: `convexOrderRV_iff_forall_lipschitz`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 1. Extended expectation and convex functions of `L¹` random vectors -/

section ExtendedExpectation

/-- Extended expectation `𝔼[f] = 𝔼[f⁺] - 𝔼[f⁻]` in `EReal` of a real-valued function `f` with
respect to a measure `ℙ`. -/
noncomputable def extendedExpectation {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂ℙ : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂ℙ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `extendedExpectation`. -/
lemma extendedExpectation_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (f : Ω → ℝ) :
    extendedExpectation ℙ f =
      ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂ℙ : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂ℙ : ℝ≥0∞) : EReal) := by
  rfl

@[simp, grind =]
lemma extendedExpectation_apply {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (f : Ω → ℝ) :
    extendedExpectation ℙ f =
      ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂ℙ : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂ℙ : ℝ≥0∞) : EReal) := by
  rfl

/-- Pushforward invariance of `extendedExpectation` along an a.e.-measurable random variable `X`
when `φ` is Borel measurable. -/
theorem extendedExpectation_comp_eq_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {ℙ : Measure Ω} {X : Ω → E} (hX : AEMeasurable X ℙ) {φ : E → ℝ} (hφ : Measurable φ) :
    extendedExpectation ℙ (fun ω ↦ φ (X ω)) = extendedExpectation (ℙ.map X) φ := by
  have hm₁ : AEMeasurable (fun x ↦ ENNReal.ofReal (max (φ x) 0)) (ℙ.map X) :=
    ((hφ.max measurable_const).ennreal_ofReal).aemeasurable
  have hm₂ : AEMeasurable (fun x ↦ ENNReal.ofReal (max (-φ x) 0)) (ℙ.map X) :=
    ((hφ.neg.max measurable_const).ennreal_ofReal).aemeasurable
  rw [extendedExpectation_def, extendedExpectation_def,
    lintegral_map' hm₁ hX, lintegral_map' hm₂ hX]

/-- When `f` is Bochner integrable under `ℙ`, `extendedExpectation ℙ f` agrees with the coerced
Bochner integral `((∫ ω, f ω ∂ℙ : ℝ) : EReal)`. -/
theorem extendedExpectation_eq_coe_integral {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f ℙ) :
    extendedExpectation ℙ f = ((∫ ω, f ω ∂ℙ : ℝ) : EReal) := by
  have hpos : Integrable (fun ω ↦ max (f ω) 0) ℙ := hf.pos_part
  have hneg : Integrable (fun ω ↦ max (-f ω) 0) ℙ := hf.neg_part
  have hsplit : f = fun ω ↦ max (f ω) 0 - max (-f ω) 0 := funext fun ω ↦ by
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hl₁ : (∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂ℙ) =
      ENNReal.ofReal (∫ ω, max (f ω) 0 ∂ℙ) :=
    (ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  have hl₂ : (∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂ℙ) =
      ENNReal.ofReal (∫ ω, max (-f ω) 0 ∂ℙ) :=
    (ofReal_integral_eq_lintegral_ofReal hneg (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  rw [extendedExpectation_def, hl₁, hl₂, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg fun _ : Ω ↦ le_max_right _ (0 : ℝ)),
    max_eq_left (integral_nonneg fun _ : Ω ↦ le_max_right _ (0 : ℝ)), ← EReal.coe_sub,
    ← integral_sub hpos hneg]
  congr 2
  exact hsplit.symm

/-- For an `L¹` random vector `X : Ω → E` on a probability space with values in a
finite-dimensional real inner product Borel space and any convex function `φ : E → ℝ`, the negative
part `ω ↦ max (-φ (X ω)) 0` is Bochner integrable. -/
theorem integrable_negPart_comp_of_convexOn {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : Ω → E} (hX : Integrable X ℙ)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Integrable (fun ω ↦ max (-φ (X ω)) 0) ℙ := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨p, hp⟩ := hφ.exists_forall_add_inner_le isOpen_univ (mem_univ (0 : E))
  have hdom : Integrable (fun ω ↦ |φ 0| + ‖p‖ * ‖X ω‖) ℙ :=
    (integrable_const |φ 0|).add (hX.norm.const_mul ‖p‖)
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (-φ (X ω)) 0) ℙ :=
    ((hφ_cont.neg.max continuous_const).measurable.comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all ℙ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hsupp := hp (X ω) (mem_univ _)
  rw [sub_zero] at hsupp
  have hinner : -⟪X ω, p⟫ ≤ ‖p‖ * ‖X ω‖ := by
    calc -⟪X ω, p⟫ ≤ |⟪X ω, p⟫| := neg_le_abs _
      _ ≤ ‖X ω‖ * ‖p‖ := abs_real_inner_le_norm _ _
      _ = ‖p‖ * ‖X ω‖ := mul_comm _ _
  refine max_le ?_ (add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  linarith [neg_abs_le (φ 0)]

/-- For an `L¹` random vector `X : Ω → E` on a probability space and any convex function
`φ : E → ℝ`, the negative part of `φ ∘ X` has finite lower Lebesgue integral (`< ⊤`). -/
theorem lintegral_negPart_comp_lt_top_of_convexOn {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : Ω → E} (hX : Integrable X ℙ)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    (∫⁻ ω, ENNReal.ofReal (max (-φ (X ω)) 0) ∂ℙ) < ⊤ := by
  have hint := integrable_negPart_comp_of_convexOn hX hφ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _)]
  exact ENNReal.ofReal_lt_top

/-- When `φ ∘ X` is Bochner integrable, `extendedExpectation ℙ (φ ∘ X)` equals the coerced Bochner
integral `((∫ ω, φ (X ω) ∂ℙ : ℝ) : EReal)`. -/
theorem extendedExpectation_comp_eq_coe_integral {Ω E : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {X : Ω → E} {φ : E → ℝ} (hφX : Integrable (fun ω ↦ φ (X ω)) ℙ) :
    extendedExpectation ℙ (fun ω ↦ φ (X ω)) = ((∫ ω, φ (X ω) ∂ℙ : ℝ) : EReal) :=
  extendedExpectation_eq_coe_integral hφX

/-- When `X` is in `L¹(ℙ)`, `φ` is convex on `E`, and `φ ∘ X` is not Bochner integrable, its
extended expectation equals `⊤` (`+∞`). -/
theorem extendedExpectation_comp_eq_top_of_not_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : Ω → E} (hX : Integrable X ℙ)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hnot : ¬ Integrable (fun ω ↦ φ (X ω)) ℙ) :
    extendedExpectation ℙ (fun ω ↦ φ (X ω)) = ⊤ := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have hneg_int : Integrable (fun ω ↦ max (-φ (X ω)) 0) ℙ :=
    integrable_negPart_comp_of_convexOn hX hφ
  have hneg_lt : (∫⁻ ω, ENNReal.ofReal (max (-φ (X ω)) 0) ∂ℙ) < ⊤ :=
    lintegral_negPart_comp_lt_top_of_convexOn hX hφ
  have hpos_top : (∫⁻ ω, ENNReal.ofReal (max (φ (X ω)) 0) ∂ℙ) = ⊤ := by
    by_contra hlt
    have hpos_meas : AEStronglyMeasurable (fun ω ↦ max (φ (X ω)) 0) ℙ :=
      ((hφ_cont.max continuous_const).measurable.comp_aemeasurable
        hX.aemeasurable).aestronglyMeasurable
    have hpos_nn : 0 ≤ᵐ[ℙ] (fun ω ↦ max (φ (X ω)) 0) :=
      ae_of_all _ fun _ ↦ le_max_right _ _
    have hpos_int : Integrable (fun ω ↦ max (φ (X ω)) 0) ℙ :=
      ⟨hpos_meas, (hasFiniteIntegral_iff_ofReal hpos_nn).mpr (lt_top_iff_ne_top.mpr hlt)⟩
    apply hnot
    have heq : (fun ω ↦ φ (X ω)) = fun ω ↦ max (φ (X ω)) 0 - max (-φ (X ω)) 0 := funext fun ω ↦ by
      rcases le_total 0 (φ (X ω)) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [heq]
    exact hpos_int.sub hneg_int
  rw [extendedExpectation_def, hpos_top, EReal.coe_ennreal_top]
  exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_lt.ne)

/-- For an `L¹` random vector `X : Ω → E` and convex `φ : E → ℝ`, the extended expectation of
`φ ∘ X` under `ℙ` equals the extended expectation of `φ` under the law `ℙ.map X`. -/
theorem extendedExpectation_convexOn_comp_eq_map {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} {X : Ω → E} (hX : Integrable X ℙ)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    extendedExpectation ℙ (fun ω ↦ φ (X ω)) = extendedExpectation (ℙ.map X) φ :=
  extendedExpectation_comp_eq_map hX.aemeasurable
    (continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).measurable

private lemma extendedExpectation_add_integrable_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {h g : Ω → ℝ} (hh_nn : ∀ ω, 0 ≤ h ω)
    (hh_meas : AEMeasurable h ℙ) (hg : Integrable g ℙ) :
    extendedExpectation ℙ (fun ω ↦ h ω + g ω) =
      ((∫⁻ ω, ENNReal.ofReal (h ω) ∂ℙ : ℝ≥0∞) : EReal) + ((∫ ω, g ω ∂ℙ : ℝ) : EReal) := by
  by_cases hh_int : Integrable h ℙ
  · have hsum : Integrable (fun ω ↦ h ω + g ω) ℙ := hh_int.add hg
    rw [extendedExpectation_eq_coe_integral hsum, integral_add hh_int hg, EReal.coe_add]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn), EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg hh_nn)]
  · have hl_top : (∫⁻ ω, ENNReal.ofReal (h ω) ∂ℙ) = ⊤ := by
      by_contra hne
      apply hh_int
      have hnn_ae : 0 ≤ᵐ[ℙ] h := ae_of_all _ hh_nn
      exact ⟨hh_meas.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hnn_ae).mpr (lt_top_iff_ne_top.mpr hne)⟩
    have hneg_le : ∀ ω, max (-(h ω + g ω)) 0 ≤ max (-g ω) 0 := fun ω ↦
      max_le_max_right 0 (by linarith [hh_nn ω])
    have hneg_int : Integrable (fun ω ↦ max (-(h ω + g ω)) 0) ℙ := by
      refine hg.neg_part.mono' ?_ (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact hneg_le ω)
      exact (((hh_meas.add hg.aemeasurable).neg).max aemeasurable_const).aestronglyMeasurable
    have hpos_top : (∫⁻ ω, ENNReal.ofReal (max (h ω + g ω) 0) ∂ℙ) = ⊤ := by
      by_contra hne
      have hpos_nn : 0 ≤ᵐ[ℙ] (fun ω ↦ max (h ω + g ω) 0) :=
        ae_of_all _ fun _ ↦ le_max_right _ _
      have hpos_int : Integrable (fun ω ↦ max (h ω + g ω) 0) ℙ :=
        ⟨(((hh_meas.add hg.aemeasurable)).max aemeasurable_const).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hpos_nn).mpr (lt_top_iff_ne_top.mpr hne)⟩
      have hsum_int : Integrable (fun ω ↦ h ω + g ω) ℙ := by
        have heq : (fun ω ↦ h ω + g ω) =
            fun ω ↦ max (h ω + g ω) 0 - max (-(h ω + g ω)) 0 := funext fun ω ↦ by
          rcases le_total 0 (h ω + g ω) with hw | hw
          · rw [max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), sub_zero]
          · rw [max_eq_right hw, max_eq_left (neg_nonneg.mpr hw), zero_sub, neg_neg]
        rw [heq]; exact hpos_int.sub hneg_int
      exact hh_int ((hsum_int.sub hg).congr (ae_of_all _ fun ω ↦ add_sub_cancel_right (h ω) (g ω)))
    have hneg_lt : (∫⁻ ω, ENNReal.ofReal (max (-(h ω + g ω)) 0) ∂ℙ) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
      exact ENNReal.ofReal_lt_top
    rw [extendedExpectation_def, hpos_top, hl_top, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_lt.ne), EReal.top_add_coe]

end ExtendedExpectation

/-! ### 2. Scalar increasing convex order (`IncreasingConvexOrderRV`) -/

section IncreasingConvexOrderRV

private lemma monotone_affine_of_le_monotone {f : ℝ → ℝ} (hf_mono : Monotone f)
    {L : ℝ →L[ℝ] ℝ} {u : ℝ} (hle : ∀ x : ℝ, L x + u ≤ f x) :
    Monotone (fun x : ℝ ↦ u + L x) := by
  have hL_eq (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  have hL_nn : 0 ≤ L 1 := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := min 0 ((f 0 - u + 1) / L 1)
    linarith [hle t, hf_mono (min_le_left 0 ((f 0 - u + 1) / L 1)), hL_eq t,
      (le_div_iff_of_neg hlt).mp (min_le_right 0 ((f 0 - u + 1) / L 1))]
  intro x y hxy
  dsimp only
  rw [hL_eq x, hL_eq y]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hxy hL_nn) u

private lemma extendedExpectation_le_of_isIncreasingConvexOrder {μ ν : Measure ℝ}
    (h : ProbabilityTheory.IsIncreasingConvexOrder μ ν) {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_conv : ConvexOn ℝ Set.univ φ) :
    extendedExpectation μ φ ≤ extendedExpectation ν φ := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ : Integrable (id : ℝ → ℝ) μ := h.hasFiniteFirstMoment_left.integrable_id
  have hν : Integrable (id : ℝ → ℝ) ν := h.hasFiniteFirstMoment_right.integrable_id
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  obtain ⟨L, U, hle, hsup⟩ := hφ_conv.real_univ_sSup_of_nat_affine_eq hφ_cont.lowerSemicontinuous
  let g : ℕ → ℝ → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_mono (N : ℕ) : Monotone (g N) := fun _ y hxy ↦
    (Finset.sup'_le_iff _ _).mpr fun i hi ↦
      (monotone_affine_of_le_monotone hφ_mono (hle i) hxy).trans
        (Finset.le_sup' (fun j ↦ U j + L j y) hi)
  have hg_conv (N : ℕ) : ConvexOn ℝ Set.univ (g N) :=
    ProbabilityTheory.convexOn_finset_sup'_affine _ _ U L
  have hg_lip (N : ℕ) : LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    ProbabilityTheory.lipschitzWith_finset_sup'_affine _ _ U L
  have hg_le (N : ℕ) (x : ℝ) : g N x ≤ φ x :=
    (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by
      have hix : L i x + U i ≤ φ x := hle i x
      linarith
  have hg_seq_mono (x : ℝ) : Monotone (fun N ↦ g N x) := fun _ _ hMN ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  have hg_tendsto (x : ℝ) : Tendsto (fun N ↦ g N x) atTop (𝓝 (φ x)) :=
    tendsto_atTop_isLUB (hg_seq_mono x)
      ⟨by rintro _ ⟨N, rfl⟩; exact hg_le N x, fun _ hc ↦ by
        have hx : (⨆ i, U i + L i x) = φ x := by
          simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using
            congrFun hsup x
        rw [← hx]
        exact ciSup_le fun i ↦
          (Finset.le_sup' (fun j ↦ U j + L j x)
            (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hc (Set.mem_range_self i))⟩
  have hg0_le (x : ℝ) : g 0 x ≤ φ x := hg_le 0 x
  have hg0_N (N : ℕ) (x : ℝ) : g 0 x ≤ g N x := hg_seq_mono x (Nat.zero_le N)
  have hg0_μ : Integrable (g 0) μ :=
    ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hμ (hg_lip 0)
  have hg0_ν : Integrable (g 0) ν :=
    ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hν (hg_lip 0)
  have hsplit_φ : φ = fun x ↦ (φ x - g 0 x) + g 0 x := funext fun x ↦ (sub_add_cancel _ _).symm
  have hφ_sub_nn (x : ℝ) : 0 ≤ φ x - g 0 x := sub_nonneg.mpr (hg0_le x)
  have hφ_sub_meas : Measurable (fun x ↦ φ x - g 0 x) :=
    hφ_cont.measurable.sub (hg_lip 0).continuous.measurable
  have hext_μ : extendedExpectation μ φ =
      ((∫⁻ x, ENNReal.ofReal (φ x - g 0 x) ∂μ : ℝ≥0∞) : EReal) +
        ((∫ x, g 0 x ∂μ : ℝ) : EReal) := by
    conv_lhs => rw [hsplit_φ]
    exact extendedExpectation_add_integrable_of_nonneg hφ_sub_nn hφ_sub_meas.aemeasurable hg0_μ
  have hext_ν : extendedExpectation ν φ =
      ((∫⁻ x, ENNReal.ofReal (φ x - g 0 x) ∂ν : ℝ≥0∞) : EReal) +
        ((∫ x, g 0 x ∂ν : ℝ) : EReal) := by
    conv_lhs => rw [hsplit_φ]
    exact extendedExpectation_add_integrable_of_nonneg hφ_sub_nn hφ_sub_meas.aemeasurable hg0_ν
  let F_seq : ℕ → ℝ → ℝ≥0∞ := fun N x ↦ ENNReal.ofReal (g N x - g 0 x)
  let F_lim : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x - g 0 x)
  have hF_meas (N : ℕ) : Measurable (F_seq N) :=
    ((hg_lip N).continuous.sub (hg_lip 0).continuous).measurable.ennreal_ofReal
  have hF_mono (x : ℝ) : Monotone (fun N ↦ F_seq N x) := fun _ _ hMN ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_seq_mono x hMN) _)
  have hF_tend (x : ℝ) : Tendsto (fun N ↦ F_seq N x) atTop (𝓝 (F_lim x)) :=
    ENNReal.tendsto_ofReal ((hg_tendsto x).sub tendsto_const_nhds)
  have hlin_tend (ξ : Measure ℝ) :
      Tendsto (fun N ↦ ∫⁻ x, F_seq N x ∂ξ) atTop (𝓝 (∫⁻ x, F_lim x ∂ξ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun N ↦ (hF_meas N).aemeasurable)
      (ae_of_all _ hF_mono) (ae_of_all _ hF_tend)
  have hN_le (N : ℕ) :
      ((∫⁻ x, F_seq N x ∂μ : ℝ≥0∞) : EReal) + ((∫ x, g 0 x ∂μ : ℝ) : EReal) ≤
        ((∫⁻ x, F_seq N x ∂ν : ℝ≥0∞) : EReal) + ((∫ x, g 0 x ∂ν : ℝ) : EReal) := by
    have hgN_μ : Integrable (g N) μ :=
      ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hμ (hg_lip N)
    have hgN_ν : Integrable (g N) ν :=
      ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hν (hg_lip N)
    have hsub_nn (x : ℝ) : 0 ≤ g N x - g 0 x := sub_nonneg.mpr (hg0_N N x)
    have hl_μ : (∫⁻ x, F_seq N x ∂μ) = ENNReal.ofReal (∫ x, (g N x - g 0 x) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hgN_μ.sub hg0_μ) (ae_of_all _ hsub_nn)).symm
    have hl_ν : (∫⁻ x, F_seq N x ∂ν) = ENNReal.ofReal (∫ x, (g N x - g 0 x) ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal (hgN_ν.sub hg0_ν) (ae_of_all _ hsub_nn)).symm
    rw [hl_μ, hl_ν, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg hsub_nn), max_eq_left (integral_nonneg hsub_nn),
      ← EReal.coe_add, ← EReal.coe_add, integral_sub hgN_μ hg0_μ, integral_sub hgN_ν hg0_ν,
      sub_add_cancel, sub_add_cancel]
    exact EReal.coe_le_coe_iff.mpr (h.integral_le (hg_mono N) (hg_conv N) hgN_μ hgN_ν)
  rw [hext_μ, hext_ν]
  have h_ereal_tend {a : ℝ≥0∞} {f : ℕ → ℝ≥0∞} (ht : Tendsto f atTop (𝓝 a)) (c : ℝ) :
      Tendsto (fun N ↦ ((f N : ℝ≥0∞) : EReal) + (c : EReal)) atTop
        (𝓝 (((a : ℝ≥0∞) : EReal) + (c : EReal))) := by
    have hcont_coe : Continuous ((↑) : ℝ≥0∞ → EReal) := continuous_coe_ennreal_ereal
    have hprod : Tendsto (fun N ↦ (((f N : ℝ≥0∞) : EReal), (c : EReal))) atTop
        (𝓝 (((a : ℝ≥0∞) : EReal), (c : EReal))) :=
      (hcont_coe.continuousAt.tendsto.comp ht).prodMk_nhds tendsto_const_nhds
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot c))
      (.inr (EReal.coe_ne_top c))).tendsto.comp hprod
  exact le_of_tendsto_of_tendsto (h_ereal_tend (hlin_tend μ) _) (h_ereal_tend (hlin_tend ν) _)
    (Eventually.of_forall hN_le)

/-- **Increasing convex order (`IncreasingConvexOrderRV`)** between real-valued random variables
`X : Ω₁ → ℝ` under `ℙ₁` and `Y : Ω₂ → ℝ` under `ℙ₂`: both random variables belong to `L¹` and
`𝔼[φ(X)] ≤ 𝔼[φ(Y)]` in `EReal` for every nondecreasing convex function `φ : ℝ → ℝ`. -/
def IncreasingConvexOrderRV {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ℙ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (ℙ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
    ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ →
      extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω))

/-- Definitional unfolding of `IncreasingConvexOrderRV`. -/
lemma increasingConvexOrderRV_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ℙ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (ℙ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y =
      (Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ →
          extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω))) := by
  rfl

@[simp, grind =]
lemma increasingConvexOrderRV_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → ℝ} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → ℝ} :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ →
          extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω)) := by
  rfl

lemma IncreasingConvexOrderRV.integrable_left {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → ℝ} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → ℝ}
    (h : IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y) : Integrable X ℙ₁ :=
  h.1

lemma IncreasingConvexOrderRV.integrable_right {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → ℝ} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → ℝ}
    (h : IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y) : Integrable Y ℙ₂ :=
  h.2.1

lemma IncreasingConvexOrderRV.extendedExpectation_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → ℝ} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → ℝ}
    (h : IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y) {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_conv : ConvexOn ℝ Set.univ φ) :
    extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω)) :=
  h.2.2 φ hφ_mono hφ_conv

/-- Reflexivity of `IncreasingConvexOrderRV` for any `L¹` real random variable. -/
lemma IncreasingConvexOrderRV.refl {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {X : Ω → ℝ} (hX : Integrable X ℙ) :
    IncreasingConvexOrderRV ℙ X ℙ X :=
  ⟨hX, hX, fun _ _ _ ↦ le_rfl⟩

/-- Transitivity of `IncreasingConvexOrderRV`. -/
theorem IncreasingConvexOrderRV.trans {Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → ℝ} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → ℝ}
    {ℙ₃ : Measure Ω₃} {Z : Ω₃ → ℝ}
    (h₁ : IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y) (h₂ : IncreasingConvexOrderRV ℙ₂ Y ℙ₃ Z) :
    IncreasingConvexOrderRV ℙ₁ X ℙ₃ Z :=
  ⟨h₁.integrable_left, h₂.integrable_right, fun _ hmono hconv ↦
    (h₁.extendedExpectation_le hmono hconv).trans (h₂.extendedExpectation_le hmono hconv)⟩

private lemma isProbabilityMeasure_map_of_integrable {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : Ω → E} (hX : Integrable X ℙ) :
    IsProbabilityMeasure (ℙ.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance

private lemma integrable_id_map_real {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {X : Ω → ℝ} (hX : Integrable X ℙ) :
    Integrable (id : ℝ → ℝ) (ℙ.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

/-- Bridge between random-variable `IncreasingConvexOrderRV` (using extended expectations over all
monotone convex functions) and measure-level `ProbabilityTheory.IsIncreasingConvexOrder` on
pushforward laws. -/
theorem increasingConvexOrderRV_iff_isIncreasingConvexOrder_map {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ProbabilityTheory.IsIncreasingConvexOrder (ℙ₁.map X) (ℙ₂.map Y) := by
  refine ⟨fun ⟨hX, hY, hle⟩ ↦ ⟨hX, hY, ?_⟩,
    fun ⟨hX, hY, hicx⟩ ↦ ⟨hX, hY, fun φ hmono hconv ↦ ?_⟩⟩
  · have hμ_prob := isProbabilityMeasure_map_of_integrable hX
    have hν_prob := isProbabilityMeasure_map_of_integrable hY
    have hμ_int := integrable_id_map_real hX
    have hν_int := integrable_id_map_real hY
    rw [ProbabilityTheory.isIncreasingConvexOrder_iff, ProbabilityTheory.hasFiniteFirstMoment_iff,
      ProbabilityTheory.hasFiniteFirstMoment_iff]
    refine ⟨⟨hμ_prob, hμ_int⟩, ⟨hν_prob, hν_int⟩, fun f hf_mono hf_conv hfμ hfν ↦ ?_⟩
    have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
    have hfX : Integrable (fun ω ↦ f (X ω)) ℙ₁ :=
      (integrable_map_measure hfc.aestronglyMeasurable hX.aemeasurable).mp hfμ
    have hfY : Integrable (fun ω ↦ f (Y ω)) ℙ₂ :=
      (integrable_map_measure hfc.aestronglyMeasurable hY.aemeasurable).mp hfν
    have hext := hle f hf_mono hf_conv
    rw [extendedExpectation_comp_eq_coe_integral hfX,
      extendedExpectation_comp_eq_coe_integral hfY, EReal.coe_le_coe_iff] at hext
    rwa [integral_map hX.aemeasurable hfc.aestronglyMeasurable,
      integral_map hY.aemeasurable hfc.aestronglyMeasurable]
  · rw [extendedExpectation_convexOn_comp_eq_map hX hconv,
      extendedExpectation_convexOn_comp_eq_map hY hconv]
    exact extendedExpectation_le_of_isIncreasingConvexOrder hicx hmono hconv

/-- Invariance of `IncreasingConvexOrderRV` under `IdentDistrib`. -/
theorem IdentDistrib.increasingConvexOrderRV_iff {Ω₁ Ω₁' Ω₂ Ω₂' : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂] [MeasurableSpace Ω₂']
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ}
    {ℙ₁' : Measure Ω₁'} [IsProbabilityMeasure ℙ₁'] {X' : Ω₁' → ℝ}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ}
    {ℙ₂' : Measure Ω₂'} [IsProbabilityMeasure ℙ₂'] {Y' : Ω₂' → ℝ}
    (hX : ProbabilityTheory.IdentDistrib X X' ℙ₁ ℙ₁')
    (hY : ProbabilityTheory.IdentDistrib Y Y' ℙ₂ ℙ₂') :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔ IncreasingConvexOrderRV ℙ₁' X' ℙ₂' Y' := by
  rw [increasingConvexOrderRV_iff_isIncreasingConvexOrder_map,
    increasingConvexOrderRV_iff_isIncreasingConvexOrder_map,
    hX.integrable_iff, hY.integrable_iff, hX.map_eq, hY.map_eq]

/-- Replacing `Monotone φ` with `StrictMono φ` yields the same increasing convex order (via
`x ↦ φ x + ε * x` as `ε ↓ 0`). -/
theorem increasingConvexOrderRV_iff_forall_strictMono {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} (hY : Integrable Y ℙ₂) :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ φ : ℝ → ℝ, StrictMono φ → ConvexOn ℝ Set.univ φ →
        extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω)) := by
  refine ⟨fun h φ hstrict hconv ↦ h.extendedExpectation_le hstrict.monotone hconv, fun hstrict ↦ ?_⟩
  rw [increasingConvexOrderRV_iff_isIncreasingConvexOrder_map]
  have hμ_prob := isProbabilityMeasure_map_of_integrable hX
  have hν_prob := isProbabilityMeasure_map_of_integrable hY
  have htfae := (ProbabilityTheory.tfae_isIncreasingConvexOrder_real
    (integrable_id_map_real hX) (integrable_id_map_real hY)).out 1 3
  refine ⟨hX, hY, htfae.mpr fun t ↦ ?_⟩
  rw [ProbabilityTheory.callPriceMeasure_apply, ProbabilityTheory.callPriceMeasure_apply,
    integral_map hX.aemeasurable
      (ProbabilityTheory.lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable,
    integral_map hY.aemeasurable
      (ProbabilityTheory.lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable]
  simp only [ProbabilityTheory.callPayoff_apply]
  let φ_n : ℕ → ℝ → ℝ := fun n x ↦ max (x - t) 0 + (1 / ((n : ℝ) + 1)) * x
  have h_le_n (n : ℕ) :
      ∫ ω, max (X ω - t) 0 ∂ℙ₁ + (1 / ((n : ℝ) + 1)) * ∫ ω, X ω ∂ℙ₁ ≤
        ∫ ω, max (Y ω - t) 0 ∂ℙ₂ + (1 / ((n : ℝ) + 1)) * ∫ ω, Y ω ∂ℙ₂ := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsm : StrictMono (φ_n n) := fun x y hxy ↦
      add_lt_add_of_le_of_lt (max_le_max_right 0 (sub_le_sub_right hxy.le t))
        (mul_lt_mul_of_pos_left hxy hpos)
    have hcv : ConvexOn ℝ Set.univ (φ_n n) := by
      have hcv' := (ProbabilityTheory.convexOn_callPayoff_right t).add
        ((convexOn_id convex_univ).smul hpos.le)
      convert hcv' using 1
      ext x; simp [φ_n, ProbabilityTheory.callPayoff_apply]
    have hpX : Integrable (fun ω ↦ max (X ω - t) 0) ℙ₁ := (hX.sub (integrable_const t)).pos_part
    have hpY : Integrable (fun ω ↦ max (Y ω - t) 0) ℙ₂ := (hY.sub (integrable_const t)).pos_part
    have hintX : Integrable (fun ω ↦ φ_n n (X ω)) ℙ₁ := hpX.add (hX.const_mul _)
    have hintY : Integrable (fun ω ↦ φ_n n (Y ω)) ℙ₂ := hpY.add (hY.const_mul _)
    have hext := hstrict (φ_n n) hsm hcv
    rw [extendedExpectation_comp_eq_coe_integral hintX,
      extendedExpectation_comp_eq_coe_integral hintY, EReal.coe_le_coe_iff] at hext
    dsimp only [φ_n] at hext
    rw [integral_add hpX (hX.const_mul _), integral_add hpY (hY.const_mul _),
      integral_const_mul, integral_const_mul] at hext
    exact hext
  have htend0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht₁ : Tendsto (fun n : ℕ ↦ ∫ ω, max (X ω - t) 0 ∂ℙ₁ + (1 / ((n : ℝ) + 1)) * ∫ ω, X ω ∂ℙ₁)
      atTop (𝓝 (∫ ω, max (X ω - t) 0 ∂ℙ₁ + 0 * ∫ ω, X ω ∂ℙ₁)) :=
    tendsto_const_nhds.add (htend0.mul tendsto_const_nhds)
  have ht₂ : Tendsto (fun n : ℕ ↦ ∫ ω, max (Y ω - t) 0 ∂ℙ₂ + (1 / ((n : ℝ) + 1)) * ∫ ω, Y ω ∂ℙ₂)
      atTop (𝓝 (∫ ω, max (Y ω - t) 0 ∂ℙ₂ + 0 * ∫ ω, Y ω ∂ℙ₂)) :=
    tendsto_const_nhds.add (htend0.mul tendsto_const_nhds)
  have hlim := le_of_tendsto_of_tendsto ht₁ ht₂ (Eventually.of_forall h_le_n)
  simpa using hlim

/-- Stop-loss characterization of `IncreasingConvexOrderRV`: for real `L¹` random variables `X` and
`Y`, `X ≲_icx Y` holds if and only if `𝔼[(X - t)₊] ≤ 𝔼[(Y - t)₊]` for all `t : ℝ`. -/
theorem increasingConvexOrderRV_iff_stopLoss {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} (hY : Integrable Y ℙ₂) :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ t : ℝ, ∫ ω, max (X ω - t) 0 ∂ℙ₁ ≤ ∫ ω, max (Y ω - t) 0 ∂ℙ₂ := by
  have hμ_prob := isProbabilityMeasure_map_of_integrable hX
  have hν_prob := isProbabilityMeasure_map_of_integrable hY
  have htfae := (ProbabilityTheory.tfae_isIncreasingConvexOrder_real
    (integrable_id_map_real hX) (integrable_id_map_real hY)).out 1 3
  rw [increasingConvexOrderRV_iff_isIncreasingConvexOrder_map, and_iff_right hX, and_iff_right hY,
    htfae]
  refine forall_congr' fun t ↦ ?_
  rw [ProbabilityTheory.callPriceMeasure_apply, ProbabilityTheory.callPriceMeasure_apply,
    integral_map hX.aemeasurable
      (ProbabilityTheory.lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable,
    integral_map hY.aemeasurable
      (ProbabilityTheory.lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable]
  simp only [ProbabilityTheory.callPayoff_apply]

/-- Nonnegative-threshold stop-loss characterization: when `X ≥ 0` a.s. and `Y ≥ 0` a.s. in `L¹`,
`X ≲_icx Y` holds if and only if `𝔼[(X - t)₊] ≤ 𝔼[(Y - t)₊]` for all `t ≥ 0`. -/
theorem increasingConvexOrderRV_iff_stopLoss_nonneg {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} (hY : Integrable Y ℙ₂)
    (hX_nn : ∀ᵐ ω ∂ℙ₁, 0 ≤ X ω) (hY_nn : ∀ᵐ ω ∂ℙ₂, 0 ≤ Y ω) :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ t : ℝ, 0 ≤ t → ∫ ω, max (X ω - t) 0 ∂ℙ₁ ≤ ∫ ω, max (Y ω - t) 0 ∂ℙ₂ := by
  rw [increasingConvexOrderRV_iff_stopLoss hX hY]
  refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · exact h t ht
  · have h0 := h 0 le_rfl
    have heqX : ∫ ω, max (X ω - t) 0 ∂ℙ₁ = (∫ ω, X ω ∂ℙ₁) - t := by
      have hae : (fun ω ↦ max (X ω - t) 0) =ᵐ[ℙ₁] fun ω ↦ X ω - t :=
        hX_nn.mono fun ω hω ↦ max_eq_left (by linarith)
      rw [integral_congr_ae hae, integral_sub hX (integrable_const t), integral_const,
        probReal_univ, one_smul]
    have heqY : ∫ ω, max (Y ω - t) 0 ∂ℙ₂ = (∫ ω, Y ω ∂ℙ₂) - t := by
      have hae : (fun ω ↦ max (Y ω - t) 0) =ᵐ[ℙ₂] fun ω ↦ Y ω - t :=
        hY_nn.mono fun ω hω ↦ max_eq_left (by linarith)
      rw [integral_congr_ae hae, integral_sub hY (integrable_const t), integral_const,
        probReal_univ, one_smul]
    have hmeanX : ∫ ω, max (X ω - 0) 0 ∂ℙ₁ = ∫ ω, X ω ∂ℙ₁ :=
      integral_congr_ae (hX_nn.mono fun ω hω ↦ by dsimp only; rw [sub_zero, max_eq_left hω])
    have hmeanY : ∫ ω, max (Y ω - 0) 0 ∂ℙ₂ = ∫ ω, Y ω ∂ℙ₂ :=
      integral_congr_ae (hY_nn.mono fun ω hω ↦ by dsimp only; rw [sub_zero, max_eq_left hω])
    linarith

private lemma setIntegral_quantile_Ioo_upper_eq_survivalQuantile (μ : Measure ℝ) (u : ℝ) :
    (∫ s in Set.Ioo u 1, μ.quantile s) =
      ∫ s in Set.Ioo 0 (1 - u), ProbabilityTheory.survivalQuantile μ s := by
  have hmeas : Measurable (fun s : ℝ ↦ 1 - s) := by fun_prop
  have hmp : MeasurePreserving (fun s : ℝ ↦ 1 - s) volume volume :=
    volume.measurePreserving_sub_left 1
  have hpre : (fun s : ℝ ↦ 1 - s) ⁻¹' Set.Ioo u 1 = Set.Ioo 0 (1 - u) := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmap_res :
      (volume.restrict (Set.Ioo 0 (1 - u))).map (fun s : ℝ ↦ 1 - s) =
        volume.restrict (Set.Ioo u 1) := by
    ext A hA
    rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA), Measure.restrict_apply hA,
      ← hpre, ← Set.preimage_inter, ← Measure.map_apply hmeas (hA.inter measurableSet_Ioo),
      hmp.map_eq]
  rw [← hmap_res,
    integral_map hmeas.aemeasurable (Measure.measurable_quantile μ).aestronglyMeasurable]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
    (ProbabilityTheory.survivalQuantile_apply μ s).symm

/-- Upper-quantile (expected shortfall) characterization of `IncreasingConvexOrderRV`: for real
`L¹` random variables `X` and `Y`, `X ≲_icx Y` holds if and only if
`∫ s in Ioo u 1, F_X⁻¹(s) ds ≤ ∫ s in Ioo u 1, F_Y⁻¹(s) ds` for every `u ∈ (0, 1)`. -/
theorem increasingConvexOrderRV_iff_quantile {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} (hY : Integrable Y ℙ₂) :
    IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ∫ s in Set.Ioo u 1, (ℙ₁.map X).quantile s ≤
          ∫ s in Set.Ioo u 1, (ℙ₂.map Y).quantile s := by
  have hμ_prob := isProbabilityMeasure_map_of_integrable hX
  have hν_prob := isProbabilityMeasure_map_of_integrable hY
  have htfae := (ProbabilityTheory.tfae_isIncreasingConvexOrder_real
    (integrable_id_map_real hX) (integrable_id_map_real hY)).out 1 5
  rw [increasingConvexOrderRV_iff_isIncreasingConvexOrder_map, and_iff_right hX, and_iff_right hY,
    htfae]
  refine ⟨fun h u hu ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [setIntegral_quantile_Ioo_upper_eq_survivalQuantile _ u,
      setIntegral_quantile_Ioo_upper_eq_survivalQuantile _ u]
    exact h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · have hu : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h1 := h (1 - p) hu
    rw [setIntegral_quantile_Ioo_upper_eq_survivalQuantile _ (1 - p),
      setIntegral_quantile_Ioo_upper_eq_survivalQuantile _ (1 - p), sub_sub_cancel] at h1
    exact h1

end IncreasingConvexOrderRV

/-! ### 3. Scalar and multivariate convex order (`ConvexOrderRV`) -/

section ConvexOrderRV

private lemma extendedExpectation_le_of_convexOrder {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} (h : ProbabilityTheory.ConvexOrder μ ν) {φ : E → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) :
    extendedExpectation μ φ ≤ extendedExpectation ν φ := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ : Integrable (id : E → E) μ := h.hasFiniteFirstMoment_left.integrable_id
  have hν : Integrable (id : E → E) ν := h.hasFiniteFirstMoment_right.integrable_id
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  obtain ⟨L, U, hle, hsup⟩ := hφ_conv.real_univ_sSup_of_nat_affine_eq hφ_cont.lowerSemicontinuous
  let g : ℕ → E → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_conv (N : ℕ) : ConvexOn ℝ Set.univ (g N) :=
    ProbabilityTheory.convexOn_finset_sup'_affine _ _ U L
  have hg_lip (N : ℕ) : LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    ProbabilityTheory.lipschitzWith_finset_sup'_affine _ _ U L
  have hg_le (N : ℕ) (x : E) : g N x ≤ φ x :=
    (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by
      have hix : L i x + U i ≤ φ x := hle i x
      linarith
  have hg_seq_mono (x : E) : Monotone (fun N ↦ g N x) := fun _ _ hMN ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  have hg_tendsto (x : E) : Tendsto (fun N ↦ g N x) atTop (𝓝 (φ x)) :=
    tendsto_atTop_isLUB (hg_seq_mono x)
      ⟨by rintro _ ⟨N, rfl⟩; exact hg_le N x, fun _ hc ↦ by
        have hx : (⨆ i, U i + L i x) = φ x := by
          simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using
            congrFun hsup x
        rw [← hx]
        exact ciSup_le fun i ↦
          (Finset.le_sup' (fun j ↦ U j + L j x)
            (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hc (Set.mem_range_self i))⟩
  have hg0_le (x : E) : g 0 x ≤ φ x := hg_le 0 x
  have hg0_N (N : ℕ) (x : E) : g 0 x ≤ g N x := hg_seq_mono x (Nat.zero_le N)
  have hg0_μ : Integrable (g 0) μ :=
    ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hμ (hg_lip 0)
  have hg0_ν : Integrable (g 0) ν :=
    ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hν (hg_lip 0)
  have hsplit_φ : φ = fun x ↦ (φ x - g 0 x) + g 0 x := funext fun x ↦ (sub_add_cancel _ _).symm
  have hφ_sub_nn (x : E) : 0 ≤ φ x - g 0 x := sub_nonneg.mpr (hg0_le x)
  have hφ_sub_meas : Measurable (fun x ↦ φ x - g 0 x) :=
    hφ_cont.measurable.sub (hg_lip 0).continuous.measurable
  have hext_μ : extendedExpectation μ φ =
      ((∫⁻ x, ENNReal.ofReal (φ x - g 0 x) ∂μ : ℝ≥0∞) : EReal) +
        ((∫ x, g 0 x ∂μ : ℝ) : EReal) := by
    conv_lhs => rw [hsplit_φ]
    exact extendedExpectation_add_integrable_of_nonneg hφ_sub_nn hφ_sub_meas.aemeasurable hg0_μ
  have hext_ν : extendedExpectation ν φ =
      ((∫⁻ x, ENNReal.ofReal (φ x - g 0 x) ∂ν : ℝ≥0∞) : EReal) +
        ((∫ x, g 0 x ∂ν : ℝ) : EReal) := by
    conv_lhs => rw [hsplit_φ]
    exact extendedExpectation_add_integrable_of_nonneg hφ_sub_nn hφ_sub_meas.aemeasurable hg0_ν
  let F_seq : ℕ → E → ℝ≥0∞ := fun N x ↦ ENNReal.ofReal (g N x - g 0 x)
  let F_lim : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x - g 0 x)
  have hF_meas (N : ℕ) : Measurable (F_seq N) :=
    ((hg_lip N).continuous.sub (hg_lip 0).continuous).measurable.ennreal_ofReal
  have hF_mono (x : E) : Monotone (fun N ↦ F_seq N x) := fun _ _ hMN ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_seq_mono x hMN) _)
  have hF_tend (x : E) : Tendsto (fun N ↦ F_seq N x) atTop (𝓝 (F_lim x)) :=
    ENNReal.tendsto_ofReal ((hg_tendsto x).sub tendsto_const_nhds)
  have hlin_tend (ξ : Measure E) :
      Tendsto (fun N ↦ ∫⁻ x, F_seq N x ∂ξ) atTop (𝓝 (∫⁻ x, F_lim x ∂ξ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun N ↦ (hF_meas N).aemeasurable)
      (ae_of_all _ hF_mono) (ae_of_all _ hF_tend)
  have hN_le (N : ℕ) :
      ((∫⁻ x, F_seq N x ∂μ : ℝ≥0∞) : EReal) + ((∫ x, g 0 x ∂μ : ℝ) : EReal) ≤
        ((∫⁻ x, F_seq N x ∂ν : ℝ≥0∞) : EReal) + ((∫ x, g 0 x ∂ν : ℝ) : EReal) := by
    have hgN_μ : Integrable (g N) μ :=
      ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hμ (hg_lip N)
    have hgN_ν : Integrable (g N) ν :=
      ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id hν (hg_lip N)
    have hsub_nn (x : E) : 0 ≤ g N x - g 0 x := sub_nonneg.mpr (hg0_N N x)
    have hl_μ : (∫⁻ x, F_seq N x ∂μ) = ENNReal.ofReal (∫ x, (g N x - g 0 x) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hgN_μ.sub hg0_μ) (ae_of_all _ hsub_nn)).symm
    have hl_ν : (∫⁻ x, F_seq N x ∂ν) = ENNReal.ofReal (∫ x, (g N x - g 0 x) ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal (hgN_ν.sub hg0_ν) (ae_of_all _ hsub_nn)).symm
    rw [hl_μ, hl_ν, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg hsub_nn), max_eq_left (integral_nonneg hsub_nn),
      ← EReal.coe_add, ← EReal.coe_add, integral_sub hgN_μ hg0_μ, integral_sub hgN_ν hg0_ν,
      sub_add_cancel, sub_add_cancel]
    exact EReal.coe_le_coe_iff.mpr
      (h.integral_le (hg_conv N) (hg_lip N).continuous hgN_μ hgN_ν)
  rw [hext_μ, hext_ν]
  have h_ereal_tend {a : ℝ≥0∞} {f : ℕ → ℝ≥0∞} (ht : Tendsto f atTop (𝓝 a)) (c : ℝ) :
      Tendsto (fun N ↦ ((f N : ℝ≥0∞) : EReal) + (c : EReal)) atTop
        (𝓝 (((a : ℝ≥0∞) : EReal) + (c : EReal))) := by
    have hcont_coe : Continuous ((↑) : ℝ≥0∞ → EReal) := continuous_coe_ennreal_ereal
    have hprod : Tendsto (fun N ↦ (((f N : ℝ≥0∞) : EReal), (c : EReal))) atTop
        (𝓝 (((a : ℝ≥0∞) : EReal), (c : EReal))) :=
      (hcont_coe.continuousAt.tendsto.comp ht).prodMk_nhds tendsto_const_nhds
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot c))
      (.inr (EReal.coe_ne_top c))).tendsto.comp hprod
  exact le_of_tendsto_of_tendsto (h_ereal_tend (hlin_tend μ) _) (h_ereal_tend (hlin_tend ν) _)
    (Eventually.of_forall hN_le)

/-- **Convex order (`ConvexOrderRV`)** between `E`-valued random vectors `X : Ω₁ → E` under `ℙ₁`
and `Y : Ω₂ → E` under `ℙ₂`: both belong to `L¹` and `𝔼[φ(X)] ≤ 𝔼[φ(Y)]` in `EReal` for every
convex function `φ : E → ℝ`. -/
def ConvexOrderRV {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ₁ : Measure Ω₁) (X : Ω₁ → E) (ℙ₂ : Measure Ω₂) (Y : Ω₂ → E) : Prop :=
  Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
    ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ →
      extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω))

/-- Definitional unfolding of `ConvexOrderRV`. -/
lemma convexOrderRV_def {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ₁ : Measure Ω₁) (X : Ω₁ → E) (ℙ₂ : Measure Ω₂) (Y : Ω₂ → E) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y =
      (Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ →
          extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω))) := by
  rfl

@[simp, grind =]
lemma convexOrderRV_iff {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E} :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ →
          extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω)) := by
  rfl

lemma ConvexOrderRV.integrable_left {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) : Integrable X ℙ₁ :=
  h.1

lemma ConvexOrderRV.integrable_right {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) : Integrable Y ℙ₂ :=
  h.2.1

lemma ConvexOrderRV.extendedExpectation_le {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    extendedExpectation ℙ₁ (fun ω ↦ φ (X ω)) ≤ extendedExpectation ℙ₂ (fun ω ↦ φ (Y ω)) :=
  h.2.2 φ hφ

/-- Reflexivity of `ConvexOrderRV` for any `L¹` random vector. -/
lemma ConvexOrderRV.refl {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ : Measure Ω} {X : Ω → E} (hX : Integrable X ℙ) :
    ConvexOrderRV ℙ X ℙ X :=
  ⟨hX, hX, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `ConvexOrderRV`. -/
theorem ConvexOrderRV.trans {Ω₁ Ω₂ Ω₃ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    {ℙ₃ : Measure Ω₃} {Z : Ω₃ → E}
    (h₁ : ConvexOrderRV ℙ₁ X ℙ₂ Y) (h₂ : ConvexOrderRV ℙ₂ Y ℙ₃ Z) :
    ConvexOrderRV ℙ₁ X ℙ₃ Z :=
  ⟨h₁.integrable_left, h₂.integrable_right, fun _ hconv ↦
    (h₁.extendedExpectation_le hconv).trans (h₂.extendedExpectation_le hconv)⟩

/-- Bridge between random-variable `ConvexOrderRV` (using extended expectations over all convex
functions) and measure-level `ProbabilityTheory.ConvexOrder` on pushforward laws in any
finite-dimensional real inner product Borel space. -/
theorem convexOrderRV_iff_convexOrder_map {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧ ProbabilityTheory.ConvexOrder (ℙ₁.map X) (ℙ₂.map Y) := by
  refine ⟨fun ⟨hX, hY, hle⟩ ↦ ⟨hX, hY, ?_⟩,
    fun ⟨hX, hY, hcx⟩ ↦ ⟨hX, hY, fun φ hconv ↦ ?_⟩⟩
  · have hμ_prob : IsProbabilityMeasure (ℙ₁.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
    have hν_prob : IsProbabilityMeasure (ℙ₂.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    have hμ_int : Integrable (id : E → E) (ℙ₁.map X) :=
      (integrable_map_measure hX.aestronglyMeasurable.aestronglyMeasurable_id_map
        hX.aemeasurable).mpr hX
    have hν_int : Integrable (id : E → E) (ℙ₂.map Y) :=
      (integrable_map_measure hY.aestronglyMeasurable.aestronglyMeasurable_id_map
        hY.aemeasurable).mpr hY
    rw [ProbabilityTheory.convexOrder_iff, ProbabilityTheory.hasFiniteFirstMoment_iff,
      ProbabilityTheory.hasFiniteFirstMoment_iff]
    refine ⟨⟨hμ_prob, hμ_int⟩, ⟨hν_prob, hν_int⟩, fun f hf hfc hfμ hfν ↦ ?_⟩
    have hfX : Integrable (fun ω ↦ f (X ω)) ℙ₁ :=
      (integrable_map_measure hfc.aestronglyMeasurable hX.aemeasurable).mp hfμ
    have hfY : Integrable (fun ω ↦ f (Y ω)) ℙ₂ :=
      (integrable_map_measure hfc.aestronglyMeasurable hY.aemeasurable).mp hfν
    have hext := hle f hf
    rw [extendedExpectation_comp_eq_coe_integral hfX,
      extendedExpectation_comp_eq_coe_integral hfY, EReal.coe_le_coe_iff] at hext
    rwa [integral_map hX.aemeasurable hfc.aestronglyMeasurable,
      integral_map hY.aemeasurable hfc.aestronglyMeasurable]
  · rw [extendedExpectation_convexOn_comp_eq_map hX hconv,
      extendedExpectation_convexOn_comp_eq_map hY hconv]
    exact extendedExpectation_le_of_convexOrder hcx hconv

/-- Invariance of `ConvexOrderRV` under `IdentDistrib` on a finite-dimensional real inner product
Borel space. -/
theorem IdentDistrib.convexOrderRV_iff {Ω₁ Ω₁' Ω₂ Ω₂' E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂] [MeasurableSpace Ω₂']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₁' : Measure Ω₁'} [IsProbabilityMeasure ℙ₁'] {X' : Ω₁' → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    {ℙ₂' : Measure Ω₂'} [IsProbabilityMeasure ℙ₂'] {Y' : Ω₂' → E}
    (hX : ProbabilityTheory.IdentDistrib X X' ℙ₁ ℙ₁')
    (hY : ProbabilityTheory.IdentDistrib Y Y' ℙ₂ ℙ₂') :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔ ConvexOrderRV ℙ₁' X' ℙ₂' Y' := by
  rw [convexOrderRV_iff_convexOrder_map, convexOrderRV_iff_convexOrder_map,
    hX.integrable_iff, hY.integrable_iff, hX.map_eq, hY.map_eq]

/-- Bochner integral equality `𝔼[X] = 𝔼[Y]` under `ConvexOrderRV ℙ₁ X ℙ₂ Y`. -/
theorem ConvexOrderRV.integral_eq {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) :
    ∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂ := by
  obtain ⟨hX, hY, hcx⟩ := convexOrderRV_iff_convexOrder_map.mp h
  have hmean := hcx.integral_id_eq
  rwa [integral_map (f := fun x : E ↦ x) hX.aemeasurable continuous_id.aestronglyMeasurable,
    integral_map (f := fun y : E ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable] at hmean

/-- Bochner integral dominance `𝔼[φ(X)] ≤ 𝔼[φ(Y)]` for integrable convex test functions under
`ConvexOrderRV`. -/
theorem ConvexOrderRV.integral_convexOn_le {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hφX : Integrable (fun ω ↦ φ (X ω)) ℙ₁) (hφY : Integrable (fun ω ↦ φ (Y ω)) ℙ₂) :
    ∫ ω, φ (X ω) ∂ℙ₁ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ := by
  have hext := h.extendedExpectation_le hφ
  rwa [extendedExpectation_comp_eq_coe_integral hφX,
    extendedExpectation_comp_eq_coe_integral hφY, EReal.coe_le_coe_iff] at hext

/-- **Lipschitz convex test-function characterization**: for `L¹` random vectors `X` and `Y` in a
finite-dimensional real inner product Borel space `E`, `X ≲_cx Y` holds if and only if
`𝔼[φ(X)] ≤ 𝔼[φ(Y)]` for every Lipschitz convex function `φ : E → ℝ`. -/
theorem convexOrderRV_iff_forall_lipschitz {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} (hY : Integrable Y ℙ₂) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ (K : ℝ≥0) (φ : E → ℝ), ConvexOn ℝ Set.univ φ → LipschitzWith K φ →
        ∫ ω, φ (X ω) ∂ℙ₁ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ := by
  have hμ_prob : IsProbabilityMeasure (ℙ₁.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hν_prob : IsProbabilityMeasure (ℙ₂.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hμ_int : Integrable (id : E → E) (ℙ₁.map X) :=
    (integrable_map_measure hX.aestronglyMeasurable.aestronglyMeasurable_id_map
      hX.aemeasurable).mpr hX
  have hν_int : Integrable (id : E → E) (ℙ₂.map Y) :=
    (integrable_map_measure hY.aestronglyMeasurable.aestronglyMeasurable_id_map
      hY.aemeasurable).mpr hY
  have hμ_fm : ProbabilityTheory.HasFiniteFirstMoment (ℙ₁.map X) :=
    ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hμ_prob, hμ_int⟩
  have hν_fm : ProbabilityTheory.HasFiniteFirstMoment (ℙ₂.map Y) :=
    ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_int⟩
  rw [convexOrderRV_iff_convexOrder_map, and_iff_right hX, and_iff_right hY,
    ProbabilityTheory.convexOrder_iff_forall_lipschitz, and_iff_right hμ_fm, and_iff_right hν_fm]
  refine forall₂_congr fun K φ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlip ↦ ?_
  rw [integral_map hX.aemeasurable hlip.continuous.aestronglyMeasurable,
    integral_map hY.aemeasurable hlip.continuous.aestronglyMeasurable]

/-- Stability of `ConvexOrderRV` under affine maps `x ↦ L x + c` between finite-dimensional real
inner product Borel spaces. -/
theorem ConvexOrderRV.map_affine {Ω₁ Ω₂ E F : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) (L : E →L[ℝ] F) (c : F) :
    ConvexOrderRV ℙ₁ (fun ω ↦ L (X ω) + c) ℙ₂ (fun ω ↦ L (Y ω) + c) := by
  have hLX : Integrable (fun ω ↦ L (X ω) + c) ℙ₁ :=
    (L.integrable_comp h.integrable_left).add (integrable_const c)
  have hLY : Integrable (fun ω ↦ L (Y ω) + c) ℙ₂ :=
    (L.integrable_comp h.integrable_right).add (integrable_const c)
  rw [convexOrderRV_iff_forall_lipschitz hLX hLY]
  intro K φ hφ_conv hφ_lip
  let ψ : E → ℝ := fun x ↦ φ (L x + c)
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : L (a • x + b • y) + c = a • (L x + c) + b • (L y + c) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hab,
        one_smul]
    dsimp only [ψ]
    rw [hlin]
    exact hφ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hL_lip : LipschitzWith ‖L‖₊ (fun x : E ↦ L x + c) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact L.le_opNorm (x - y)
  have hψ_lip : LipschitzWith (K * ‖L‖₊) ψ := hφ_lip.comp hL_lip
  exact (convexOrderRV_iff_forall_lipschitz h.integrable_left h.integrable_right).mp h
    (K * ‖L‖₊) ψ hψ_conv hψ_lip

/-- Jensen lower bound for `ConvexOrderRV`: every `L¹` random vector `Y` dominates the constant
random vector equal to its expectation `𝔼[Y]`. -/
theorem convexOrderRV_const_integral {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Y : Ω → E} (hY : Integrable Y ℙ) :
    ConvexOrderRV ℙ (fun _ ↦ ∫ ω, Y ω ∂ℙ) ℙ Y := by
  rw [convexOrderRV_iff_convexOrder_map]
  have hν_prob : IsProbabilityMeasure (ℙ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hν_int : Integrable (id : E → E) (ℙ.map Y) :=
    (integrable_map_measure hY.aestronglyMeasurable.aestronglyMeasurable_id_map
      hY.aemeasurable).mpr hY
  refine ⟨integrable_const _, hY, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  refine ProbabilityTheory.convexOrder_dirac_of_integral_id_eq
    (ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_int⟩) ?_
  rw [integral_map (f := fun y : E ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable]

/-- Scalar equivalence: for real-valued random variables `X` and `Y` in `L¹`, `X ≲_cx Y` holds if
and only if `X ≲_icx Y` and `𝔼[X] = 𝔼[Y]`. -/
theorem convexOrderRV_iff_increasingConvexOrderRV_and_integral_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      IncreasingConvexOrderRV ℙ₁ X ℙ₂ Y ∧ ∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂ := by
  rw [convexOrderRV_iff_convexOrder_map, increasingConvexOrderRV_iff_isIncreasingConvexOrder_map]
  refine ⟨fun ⟨hX, hY, hcx⟩ ↦ ⟨⟨hX, hY, hcx.isIncreasingConvexOrder⟩, ?_⟩,
    fun ⟨⟨hX, hY, hicx⟩, hmean⟩ ↦ ⟨hX, hY, ?_⟩⟩
  · have hm := hcx.integral_id_eq
    rwa [integral_map (f := fun x : ℝ ↦ x) hX.aemeasurable continuous_id.aestronglyMeasurable,
      integral_map (f := fun y : ℝ ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable] at hm
  · rw [← ProbabilityTheory.isIncreasingConvexOrder_and_integral_eq_iff_convexOrder]
    refine ⟨hicx, ?_⟩
    rwa [integral_map (f := fun x : ℝ ↦ x) hX.aemeasurable continuous_id.aestronglyMeasurable,
      integral_map (f := fun y : ℝ ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable]

private lemma integral_put_eq_call {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → ℝ} (hZ : Integrable Z ℙ) (t : ℝ) :
    ∫ ω, max (t - Z ω) 0 ∂ℙ = ∫ ω, max (Z ω - t) 0 ∂ℙ + t - ∫ ω, Z ω ∂ℙ := by
  have hpt (ω : Ω) : max (t - Z ω) 0 = max (Z ω - t) 0 + (t - Z ω) := by
    rcases le_total t (Z ω) with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), zero_add]
  have hpZ : Integrable (fun ω ↦ max (Z ω - t) 0) ℙ := (hZ.sub (integrable_const t)).pos_part
  have hsubZ : Integrable (fun ω ↦ t - Z ω) ℙ := (integrable_const t).sub hZ
  simp_rw [hpt]
  rw [integral_add hpZ hsubZ, integral_sub (integrable_const t) hZ, integral_const,
    probReal_univ, one_smul]
  ring

private lemma integral_abs_sub_eq_call {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → ℝ} (hZ : Integrable Z ℙ) (t : ℝ) :
    ∫ ω, |Z ω - t| ∂ℙ = 2 * ∫ ω, max (Z ω - t) 0 ∂ℙ + t - ∫ ω, Z ω ∂ℙ := by
  have hpt (ω : Ω) : |Z ω - t| = 2 * max (Z ω - t) 0 + (t - Z ω) := by
    rcases le_total t (Z ω) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
  have hpZ : Integrable (fun ω ↦ 2 * max (Z ω - t) 0) ℙ :=
    ((hZ.sub (integrable_const t)).pos_part).const_mul 2
  have hsubZ : Integrable (fun ω ↦ t - Z ω) ℙ := (integrable_const t).sub hZ
  simp_rw [hpt]
  rw [integral_add hpZ hsubZ, integral_const_mul, integral_sub (integrable_const t) hZ,
    integral_const, probReal_univ, one_smul]
  ring

private lemma tendsto_integral_call_atTop {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Z : Ω → ℝ} (hZ : Integrable Z ℙ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, max (Z ω - (n : ℝ)) 0 ∂ℙ) atTop (𝓝 0) := by
  have hbound (n : ℕ) (ω : Ω) : ‖max (Z ω - (n : ℝ)) 0‖ ≤ ‖Z ω‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (Z ω), Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg _)
  have hlim (ω : Ω) : Tendsto (fun n : ℕ ↦ max (Z ω - (n : ℝ)) 0) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (Z ω)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle : Z ω ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    exact (max_eq_right (sub_nonpos.mpr hle)).symm
  simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z ω‖)
    (fun n ↦ (((hZ.aemeasurable.sub_const _).max aemeasurable_const).aestronglyMeasurable))
    hZ.norm (fun n ↦ ae_of_all _ (hbound n)) (ae_of_all _ hlim)

/-- **Four-way scalar characterization of convex order (`List.TFAE`)**: for real-valued `L¹` random
variables `X` and `Y`, the following are equivalent:
1. `ConvexOrderRV ℙ₁ X ℙ₂ Y` (`X ≲_cx Y`);
2. Equal means `𝔼[X] = 𝔼[Y]` and stop-loss dominance `𝔼[(X - t)₊] ≤ 𝔼[(Y - t)₊]` for all `t : ℝ`;
3. Equal means `𝔼[X] = 𝔼[Y]` and put-payoff dominance `𝔼[(t - X)₊] ≤ 𝔼[(t - Y)₊]` for all `t : ℝ`;
4. Absolute-deviation dominance `𝔼[|X - t|] ≤ 𝔼[|Y - t|]` for all `t : ℝ` (with no separate
   equal-mean assumption required). -/
theorem tfae_convexOrderRV_real {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} (hY : Integrable Y ℙ₂) :
    List.TFAE [
      ConvexOrderRV ℙ₁ X ℙ₂ Y,
      (∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂) ∧
        ∀ t : ℝ, ∫ ω, max (X ω - t) 0 ∂ℙ₁ ≤ ∫ ω, max (Y ω - t) 0 ∂ℙ₂,
      (∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂) ∧
        ∀ t : ℝ, ∫ ω, max (t - X ω) 0 ∂ℙ₁ ≤ ∫ ω, max (t - Y ω) 0 ∂ℙ₂,
      ∀ t : ℝ, ∫ ω, |X ω - t| ∂ℙ₁ ≤ ∫ ω, |Y ω - t| ∂ℙ₂] := by
  tfae_have 1 ↔ 2 := by
    rw [convexOrderRV_iff_increasingConvexOrderRV_and_integral_eq,
      increasingConvexOrderRV_iff_stopLoss hX hY, and_comm]
  tfae_have 2 ↔ 3 := by
    refine and_congr_right fun hmean ↦ forall_congr' fun t ↦ ?_
    rw [integral_put_eq_call hX t, integral_put_eq_call hY t, hmean]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  tfae_have 2 → 4 := fun ⟨hmean, hcall⟩ t ↦ by
    rw [integral_abs_sub_eq_call hX t, integral_abs_sub_eq_call hY t, hmean]
    linarith [hcall t]
  tfae_have 4 → 2 := by
    intro habs
    have h_put_tendX : Tendsto (fun n : ℕ ↦ ∫ ω, max (-(n : ℝ) - X ω) 0 ∂ℙ₁) atTop (𝓝 0) := by
      have heq (n : ℕ) : (fun ω ↦ max (-(n : ℝ) - X ω) 0) = fun ω ↦ max (-X ω - (n : ℝ)) 0 :=
        funext fun ω ↦ by ring_nf
      simp_rw [heq]
      exact tendsto_integral_call_atTop hX.neg
    have h_put_tendY : Tendsto (fun n : ℕ ↦ ∫ ω, max (-(n : ℝ) - Y ω) 0 ∂ℙ₂) atTop (𝓝 0) := by
      have heq (n : ℕ) : (fun ω ↦ max (-(n : ℝ) - Y ω) 0) = fun ω ↦ max (-Y ω - (n : ℝ)) 0 :=
        funext fun ω ↦ by ring_nf
      simp_rw [heq]
      exact tendsto_integral_call_atTop hY.neg
    have hmean_ge : ∫ ω, Y ω ∂ℙ₂ ≤ ∫ ω, X ω ∂ℙ₁ := by
      have h_ineq (n : ℕ) :
          2 * ∫ ω, max (X ω - (n : ℝ)) 0 ∂ℙ₁ - ∫ ω, X ω ∂ℙ₁ ≤
            2 * ∫ ω, max (Y ω - (n : ℝ)) 0 ∂ℙ₂ - ∫ ω, Y ω ∂ℙ₂ := by
        have hn := habs (n : ℝ)
        rw [integral_abs_sub_eq_call hX (n : ℝ), integral_abs_sub_eq_call hY (n : ℝ)] at hn
        linarith
      have htX := ((tendsto_integral_call_atTop hX).const_mul 2).sub_const (∫ ω, X ω ∂ℙ₁)
      have htY := ((tendsto_integral_call_atTop hY).const_mul 2).sub_const (∫ ω, Y ω ∂ℙ₂)
      have hlim := le_of_tendsto_of_tendsto htX htY (Eventually.of_forall h_ineq)
      linarith
    have hmean_le : ∫ ω, X ω ∂ℙ₁ ≤ ∫ ω, Y ω ∂ℙ₂ := by
      have h_ineq (n : ℕ) :
          2 * ∫ ω, max (-(n : ℝ) - X ω) 0 ∂ℙ₁ + ∫ ω, X ω ∂ℙ₁ ≤
            2 * ∫ ω, max (-(n : ℝ) - Y ω) 0 ∂ℙ₂ + ∫ ω, Y ω ∂ℙ₂ := by
        have hn := habs (-(n : ℝ))
        have hidX := integral_put_eq_call hX (-(n : ℝ))
        have hidY := integral_put_eq_call hY (-(n : ℝ))
        rw [integral_abs_sub_eq_call hX (-(n : ℝ)), integral_abs_sub_eq_call hY (-(n : ℝ))] at hn
        linarith
      have htX := (h_put_tendX.const_mul 2).add_const (∫ ω, X ω ∂ℙ₁)
      have htY := (h_put_tendY.const_mul 2).add_const (∫ ω, Y ω ∂ℙ₂)
      have hlim := le_of_tendsto_of_tendsto htX htY (Eventually.of_forall h_ineq)
      linarith
    have hmean : ∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂ := le_antisymm hmean_le hmean_ge
    refine ⟨hmean, fun t ↦ ?_⟩
    have ht := habs t
    rw [integral_abs_sub_eq_call hX t, integral_abs_sub_eq_call hY t, hmean] at ht
    linarith
  tfae_finish

/-- Lower-quantile (dual expected-shortfall) characterization of `ConvexOrderRV`: for real `L¹`
random variables `X` and `Y`, `X ≲_cx Y` holds if and only if `𝔼[X] = 𝔼[Y]` and
`∫ s in Ioo 0 u, F_Y⁻¹(s) ds ≤ ∫ s in Ioo 0 u, F_X⁻¹(s) ds` for every `u ∈ (0, 1)`. -/
theorem convexOrderRV_iff_quantile {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → ℝ} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → ℝ} (hY : Integrable Y ℙ₂) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      (∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂) ∧
        ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          ∫ s in Set.Ioo 0 u, (ℙ₂.map Y).quantile s ≤
            ∫ s in Set.Ioo 0 u, (ℙ₁.map X).quantile s := by
  have hμ_prob : IsProbabilityMeasure (ℙ₁.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hν_prob : IsProbabilityMeasure (ℙ₂.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hμ_int : Integrable (id : ℝ → ℝ) (ℙ₁.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hν_int : Integrable (id : ℝ → ℝ) (ℙ₂.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  have hsplit_q (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (hξ : Integrable (id : ℝ → ℝ) ξ)
      {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      (∫ s in Set.Ioo 0 u, ξ.quantile s) + (∫ s in Set.Ioo u 1, ξ.quantile s) = ∫ x, x ∂ξ := by
    have hq_int : IntegrableOn ξ.quantile (Set.Ioo 0 1) :=
      (Measure.integrableOn_quantile_iff ξ).mpr hξ
    have hunion : Set.Ioo (0 : ℝ) u ∪ Set.Ico u 1 = Set.Ioo 0 1 := by
      ext s; simp only [mem_union, mem_Ioo, mem_Ico]
      constructor
      · rintro (⟨h0, hsu⟩ | ⟨hsu, hs1⟩)
        · exact ⟨h0, hsu.trans hu.2⟩
        · exact ⟨hu.1.trans_le hsu, hs1⟩
      · rintro ⟨h0, hs1⟩
        rcases lt_or_ge s u with hlt | hge
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr ⟨hge, hs1⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) u) (Set.Ico u 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hq_Ico : IntegrableOn ξ.quantile (Set.Ico u 1) :=
      (hq_int.mono_set (Ioo_subset_Ioo_left hu.1.le)).congr_set_ae
        Ioo_ae_eq_Ico.symm
    have hsum := setIntegral_union hdisj measurableSet_Ico
      (hq_int.mono_set (Ioo_subset_Ioo_right hu.2.le)) hq_Ico
    rw [integral_Ico_eq_integral_Ioo] at hsum
    rw [← hsum, hunion, Measure.setIntegral_quantile_eq_integral]
  rw [convexOrderRV_iff_increasingConvexOrderRV_and_integral_eq, and_comm,
    increasingConvexOrderRV_iff_quantile hX hY]
  refine and_congr_right fun hmean ↦ forall₂_congr fun u hu ↦ ?_
  have hsX := hsplit_q (ℙ₁.map X) hμ_int hu
  have hsY := hsplit_q (ℙ₂.map Y) hν_int hu
  rw [integral_map (f := fun x : ℝ ↦ x) hX.aemeasurable continuous_id.aestronglyMeasurable] at hsX
  rw [integral_map (f := fun y : ℝ ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable,
    ← hmean] at hsY
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Strassen's martingale coupling theorem for `ConvexOrderRV`**: on a finite-dimensional real
inner product Borel space `E`, `X ≲_cx Y` holds if and only if both `X` and `Y` belong to `L¹` and
there exists a one-step martingale coupling measure `π` between `ℙ₁.map X` and `ℙ₂.map Y`. -/
theorem convexOrderRV_iff_exists_martingaleCoupling {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∃ π : Measure (E × E),
          ProbabilityTheory.IsMartingaleCouplingMeasure π (ℙ₁.map X) (ℙ₂.map Y) := by
  rw [convexOrderRV_iff_convexOrder_map]
  refine and_congr_right fun hX ↦ and_congr_right fun _ ↦ ?_
  have : IsProbabilityMeasure (ℙ₁.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  exact (ProbabilityTheory.exists_isMartingaleCouplingMeasure_iff_convexOrder (μ := ℙ₁.map X)
    (ν := ℙ₂.map Y)).symm

/-- **Finite-support linear programming characterization of convex order**: for finitely supported
probability distributions `μ = ∑ᵢ pᵢ δ_{xᵢ}` (with distinct support points `x : Fin m → E` and
nonnegative weights `p` summing to `1`) and `ν = ∑ⱼ qⱼ δ_{yⱼ}` (with distinct support points
`y : Fin n → E` and nonnegative weights `q` summing to `1`) on a finite-dimensional real inner
product Borel space `E`, `ConvexOrder μ ν` holds if and only if there exists a coupling weight
matrix `W : Fin m → Fin n → ℝ` with nonnegative entries, row sums `pᵢ`, column sums `qⱼ`, and
barycentric balance `∑ⱼ Wᵢⱼ • yⱼ = pᵢ • xᵢ` for every `i`. -/
theorem convexOrder_dirac_sum_iff_exists_coupling_matrix {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {m n : ℕ} {x : Fin m → E} (hx_inj : Function.Injective x)
    {p : Fin m → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {y : Fin n → E} (hy_inj : Function.Injective y)
    {q : Fin n → ℝ} (hq_nn : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ProbabilityTheory.ConvexOrder
        (∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i))
        (∑ j : Fin n, ENNReal.ofReal (q j) • Measure.dirac (y j)) ↔
      ∃ W : Fin m → Fin n → ℝ,
        (∀ i j, 0 ≤ W i j) ∧
        (∀ i, ∑ j, W i j = p i) ∧
        (∀ j, ∑ i, W i j = q j) ∧
        (∀ i, ∑ j, W i j • y j = p i • x i) := by
  classical
  set μ : Measure E := ∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i)
  set ν : Measure E := ∑ j : Fin n, ENNReal.ofReal (q j) • Measure.dirac (y j)
  have hμ_apply (s : Set E) (hs : MeasurableSet s) :
      μ s = ∑ i : Fin m, ENNReal.ofReal (p i) * (Measure.dirac (x i)) s := by
    dsimp only [μ]
    rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
    rfl
  have hν_apply (s : Set E) (hs : MeasurableSet s) :
      ν s = ∑ j : Fin n, ENNReal.ofReal (q j) * (Measure.dirac (y j)) s := by
    dsimp only [ν]
    rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
    rfl
  have hμ_univ : μ Set.univ = 1 := by
    rw [hμ_apply _ MeasurableSet.univ]
    simp_rw [Measure.dirac_apply_of_mem (mem_univ _), mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i), hp_sum, ENNReal.ofReal_one]
  have hν_univ : ν Set.univ = 1 := by
    rw [hν_apply _ MeasurableSet.univ]
    simp_rw [Measure.dirac_apply_of_mem (mem_univ _), mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hq_nn j), hq_sum, ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hμ_int_id : Integrable (id : E → E) μ :=
    integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hν_int_id : Integrable (id : E → E) ν :=
    integrable_finsetSum_measure.mpr fun j _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hμ_int_eq (f : E → ℝ) : ∫ z, f z ∂μ = ∑ i, p i * f (x i) := by
    rw [integral_finsetSum_measure fun i _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp_nn i), smul_eq_mul]
  have hν_int_eq (f : E → ℝ) : ∫ z, f z ∂ν = ∑ j, q j * f (y j) := by
    rw [integral_finsetSum_measure fun j _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq_nn j), smul_eq_mul]
  refine ⟨fun hcx ↦ ?_, fun ⟨W, hW_nn, hW_row, hW_col, hW_bary⟩ ↦ ?_⟩
  · obtain ⟨π, hπ⟩ := ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder hcx
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    let W : Fin m → Fin n → ℝ := fun i j ↦ π.real {(x i, y j)}
    have hμ_compl : μ ((Set.range x)ᶜ) = 0 := by
      rw [hμ_apply _ (MeasurableSet.compl (Set.finite_range x).measurableSet),
        Finset.sum_eq_zero_iff]
      intro i _
      rw [Measure.dirac_apply' _ (MeasurableSet.compl (Set.finite_range x).measurableSet)]
      simp [Set.mem_range_self i]
    have hν_compl : ν ((Set.range y)ᶜ) = 0 := by
      rw [hν_apply _ (MeasurableSet.compl (Set.finite_range y).measurableSet),
        Finset.sum_eq_zero_iff]
      intro j _
      rw [Measure.dirac_apply' _ (MeasurableSet.compl (Set.finite_range y).measurableSet)]
      simp [Set.mem_range_self j]
    have hπ_fst_compl : π (((Set.range x)ᶜ) ×ˢ Set.univ) = 0 := by
      rw [hπ.isCoupling.measure_prod_univ (MeasurableSet.compl (Set.finite_range x).measurableSet),
        hμ_compl]
    have hπ_snd_compl : π (Set.univ ×ˢ ((Set.range y)ᶜ)) = 0 := by
      rw [hπ.isCoupling.measure_univ_prod (MeasurableSet.compl (Set.finite_range y).measurableSet),
        hν_compl]
    have hμ_singleton (i : Fin m) : μ.real {x i} = p i := by
      have hval : μ {x i} = ENNReal.ofReal (p i) := by
        rw [hμ_apply _ (measurableSet_singleton (x i)), Finset.sum_eq_single i]
        · rw [Measure.dirac_apply' _ (measurableSet_singleton (x i))]
          simp
        · intro k _ hki
          have hne : x i ≠ x k := fun heq ↦ hki (hx_inj heq.symm)
          rw [Measure.dirac_apply' _ (measurableSet_singleton (x i))]
          simp [hne]
        · simp
      rw [measureReal_def, hval, ENNReal.toReal_ofReal (hp_nn i)]
    have hν_singleton (j : Fin n) : ν.real {y j} = q j := by
      have hval : ν {y j} = ENNReal.ofReal (q j) := by
        rw [hν_apply _ (measurableSet_singleton (y j)), Finset.sum_eq_single j]
        · rw [Measure.dirac_apply' _ (measurableSet_singleton (y j))]
          simp
        · intro k _ hkj
          have hne : y j ≠ y k := fun heq ↦ hkj (hy_inj heq.symm)
          rw [Measure.dirac_apply' _ (measurableSet_singleton (y j))]
          simp [hne]
        · simp
      rw [measureReal_def, hval, ENNReal.toReal_ofReal (hq_nn j)]
    refine ⟨W, fun i j ↦ measureReal_nonneg, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hdisj : Pairwise fun j₁ j₂ : Fin n ↦
          Disjoint ({(x i, y j₁)} : Set (E × E)) {(x i, y j₂)} := fun j₁ j₂ hj ↦
        Set.disjoint_singleton.mpr fun h ↦ hj (hy_inj (Prod.mk.inj h).2)
      have hunion_eq :
          (⋃ j : Fin n, ({(x i, y j)} : Set (E × E))) = {x i} ×ˢ Set.range y := by
        ext ⟨z₁, z₂⟩
        simp only [mem_iUnion, mem_singleton_iff, Prod.mk.injEq, mem_prod, mem_range]
        exact ⟨fun ⟨j, hi, hj⟩ ↦ ⟨hi, j, hj.symm⟩, fun ⟨hi, j, hj⟩ ↦ ⟨j, hi, hj.symm⟩⟩
      have hdiff_null : π (({x i} ×ˢ Set.univ) \ ({x i} ×ˢ Set.range y)) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hπ_snd_compl
        refine ⟨trivial, ?_⟩
        intro hyr
        exact hz.2 ⟨hz.1.1, hyr⟩
      have hsub_empty : ({x i} ×ˢ Set.range y) \ ({x i} ×ˢ Set.univ) ⊆ (∅ : Set (E × E)) :=
        fun z hz ↦ (hz.2 ⟨hz.1.1, trivial⟩).elim
      have hπ_eq : π ({x i} ×ˢ Set.range y) = μ {x i} := by
        calc π ({x i} ×ˢ Set.range y)
            = π ({x i} ×ˢ Set.univ) :=
                measure_congr (ae_eq_set.mpr
                  ⟨measure_mono_null hsub_empty (measure_empty (μ := π)), hdiff_null⟩)
          _ = μ {x i} := hπ.isCoupling.measure_prod_univ (measurableSet_singleton (x i))
      have hsum_real : ∑ j : Fin n, W i j = π.real (⋃ j : Fin n, {(x i, y j)}) := by
        dsimp only [W]
        rw [measureReal_iUnion_fintype hdisj (fun j ↦ measurableSet_singleton _)]
      rw [hsum_real, hunion_eq, measureReal_def, hπ_eq, ← measureReal_def, hμ_singleton]
    · have hdisj : Pairwise fun i₁ i₂ : Fin m ↦
          Disjoint ({(x i₁, y j)} : Set (E × E)) {(x i₂, y j)} := fun i₁ i₂ hi ↦
        Set.disjoint_singleton.mpr fun h ↦ hi (hx_inj (Prod.mk.inj h).1)
      have hunion_eq :
          (⋃ i : Fin m, ({(x i, y j)} : Set (E × E))) = Set.range x ×ˢ {y j} := by
        ext ⟨z₁, z₂⟩
        simp only [mem_iUnion, mem_singleton_iff, Prod.mk.injEq, mem_prod, mem_range]
        exact ⟨fun ⟨i, hi, hj⟩ ↦ ⟨⟨i, hi.symm⟩, hj⟩, fun ⟨⟨i, hi⟩, hj⟩ ↦ ⟨i, hi.symm, hj⟩⟩
      have hdiff_null : π ((Set.univ ×ˢ {y j}) \ (Set.range x ×ˢ {y j})) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hπ_fst_compl
        refine ⟨?_, trivial⟩
        intro hxr
        exact hz.2 ⟨hxr, hz.1.2⟩
      have hsub_empty : (Set.range x ×ˢ {y j}) \ (Set.univ ×ˢ {y j}) ⊆ (∅ : Set (E × E)) :=
        fun z hz ↦ (hz.2 ⟨trivial, hz.1.2⟩).elim
      have hπ_eq : π (Set.range x ×ˢ {y j}) = ν {y j} := by
        calc π (Set.range x ×ˢ {y j})
            = π (Set.univ ×ˢ {y j}) :=
                measure_congr (ae_eq_set.mpr
                  ⟨measure_mono_null hsub_empty (measure_empty (μ := π)), hdiff_null⟩)
          _ = ν {y j} := hπ.isCoupling.measure_univ_prod (measurableSet_singleton (y j))
      have hsum_real : ∑ i : Fin m, W i j = π.real (⋃ i : Fin m, {(x i, y j)}) := by
        dsimp only [W]
        rw [measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton _)]
      rw [hsum_real, hunion_eq, measureReal_def, hπ_eq, ← measureReal_def, hν_singleton]
    · have hmart :=
        (ProbabilityTheory.isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp hπ).2.2.2.2
          {x i} (measurableSet_singleton (x i))
      have hrhs : ∫ z in ({x i} : Set E), z ∂μ = p i • x i := by
        rw [integral_singleton (fun z : E ↦ z) (x i), hμ_singleton]
      have hdiff_null : π (({x i} ×ˢ Set.univ) \ (⋃ j : Fin n, {(x i, y j)})) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hπ_snd_compl
        refine ⟨trivial, ?_⟩
        rintro ⟨j, hj⟩
        have hzx : z.1 = x i := by simpa using hz.1.1
        exact hz.2 (Set.mem_iUnion.mpr ⟨j, Prod.ext hzx hj.symm⟩)
      have hsub_empty :
          (⋃ j : Fin n, ({(x i, y j)} : Set (E × E))) \ ({x i} ×ˢ Set.univ) ⊆ (∅ : Set (E × E)) :=
        fun z hz ↦ by
          rcases Set.mem_iUnion.mp hz.1 with ⟨j, hzj⟩
          rw [mem_singleton_iff] at hzj
          exact hz.2 ⟨congrArg Prod.fst hzj, trivial⟩
      have hae_set : (⋃ j : Fin n, ({(x i, y j)} : Set (E × E))) =ᵐ[π] ({x i} ×ˢ Set.univ) :=
        ae_eq_set.mpr ⟨measure_mono_null hsub_empty (measure_empty (μ := π)), hdiff_null⟩
      have hdisj :
          Pairwise (Function.onFun Disjoint fun j : Fin n ↦ ({(x i, y j)} : Set (E × E))) :=
        fun j₁ j₂ hj ↦ Set.disjoint_singleton.mpr fun h ↦ hj (hy_inj (Prod.mk.inj h).2)
      have hlhs : ∫ z in ({x i} : Set E) ×ˢ Set.univ, z.2 ∂π = ∑ j : Fin n, W i j • y j := by
        rw [← setIntegral_congr_set hae_set,
          integral_iUnion_fintype (fun j ↦ measurableSet_singleton _) hdisj
            (fun j ↦ hπ.integrable_snd.integrableOn)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact integral_singleton (fun z : E × E ↦ z.2) (x i, y j)
      rw [← hlhs, hmart, hrhs]
  · rw [ProbabilityTheory.convexOrder_iff, ProbabilityTheory.hasFiniteFirstMoment_iff,
      ProbabilityTheory.hasFiniteFirstMoment_iff]
    refine ⟨⟨hμ_prob, hμ_int_id⟩, ⟨hν_prob, hν_int_id⟩, fun f hf _ _ _ ↦ ?_⟩
    rw [hμ_int_eq f, hν_int_eq f]
    have hrow_jensen (i : Fin m) : p i * f (x i) ≤ ∑ j : Fin n, W i j * f (y j) := by
      rcases eq_or_lt_of_le (hp_nn i) with hpi0 | hpi_pos
      · have hW0 (j : Fin n) : W i j = 0 :=
          le_antisymm (by
            have hle : W i j ≤ ∑ k : Fin n, W i k :=
              Finset.single_le_sum (fun k _ ↦ hW_nn i k) (Finset.mem_univ j)
            linarith [hW_row i]) (hW_nn i j)
        simp [← hpi0, hW0]
      · have hw_nn (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) : 0 ≤ W i j / p i :=
          div_nonneg (hW_nn i j) hpi_pos.le
        have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin n)), W i j / p i = 1 := by
          rw [← Finset.sum_div, hW_row i, div_self hpi_pos.ne']
        have hxi_eq : ∑ j ∈ (Finset.univ : Finset (Fin n)), (W i j / p i) • y j = x i := by
          have hb := congrArg ((p i)⁻¹ • ·) (hW_bary i)
          rw [Finset.smul_sum, inv_smul_smul₀ hpi_pos.ne'] at hb
          simpa only [div_eq_inv_mul, mul_smul] using hb
        have hj := hf.map_sum_le hw_nn hw_sum (fun j _ ↦ mem_univ (y j))
        rw [hxi_eq] at hj
        have hj' := mul_le_mul_of_nonneg_left hj hpi_pos.le
        rw [Finset.mul_sum] at hj'
        refine hj'.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp only [smul_eq_mul]
        field_simp [hpi_pos.ne']
    calc ∑ i : Fin m, p i * f (x i)
        ≤ ∑ i : Fin m, ∑ j : Fin n, W i j * f (y j) := Finset.sum_le_sum fun i _ ↦ hrow_jensen i
      _ = ∑ j : Fin n, (∑ i : Fin m, W i j) * f (y j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin n, q j * f (y j) := by simp_rw [hW_col]

end ConvexOrderRV


end Papers.arxiv_2610_07404
