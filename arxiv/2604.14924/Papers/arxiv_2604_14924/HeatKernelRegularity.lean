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

public import Papers.arxiv_2604_14924.DualExpectationCalculus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gaussian Heat-Kernel Calculus and Dual Expectation Regularity

This module develops 1D Gaussian heat-kernel calculus (`heatTransform`), proving integrability,
joint `C²` regularity, spatial and variance derivatives, the 1D heat equation, and strict
negativity of the spatial derivative for antitone non-constant inputs, and applies it to derive
exact heat-kernel representations, strict antitonicity, boundary limits, and exact range
surjectivity for `dualExpectation` (`g(t, y)`) and `expectedUtilityConj` (`v(t, y)`) from
`main.tex`.

## Main declarations

* `heatTransform`, `heatTransform_def`, `integrable_pow_sub_mul_heatKernel`,
  `contDiffOn_heatTransform`, `hasDerivAt_heatTransform_a`, `hasDerivAt_deriv_heatTransform_a`,
  `hasDerivAt_heatTransform_v`, `heatEquation_heatTransform`, `deriv_heatTransform_a_neg`.
* `exp_growth_conjPoint`, `antitone_conjPoint_exp`, `measurable_utilityConjReal_exp`,
  `exp_growth_utilityConjReal`.
* `dualExpectation_eq_heatTransform`, `expectedUtilityConj_eq_heatTransform`,
  `deriv_dualExpectation_neg`, `strictAntiOn_dualExpectation`,
  `tendsto_dualExpectation_zero_atTop`, `tendsto_dualExpectation_atTop`,
  `image_dualExpectation_Ioi`.

## Source correspondence

* Section 3 (Eq. (3.5), Eq. (3.6)): strict antitonicity of
  `y ↦ g(t, y)` on `(0, ∞)`, boundary limits `\lim_{y \downarrow 0} g(t, y) = +\infty` and
  `\lim_{y \uparrow \infty} g(t, y) = L e^{-r(T - t)}`, and exact range
  `dualExpectation M U t '' (0, ∞) = discountedDom L M t`.
* Section 5.1 and Lemma 5.3: Gaussian heat-kernel
  representations and regularity for `dualExpectation` and `expectedUtilityConj`.

## Formalization notes

See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Set Topology
open scoped SchwartzMap

/-! ### 1. Gaussian Heat-Kernel Calculus -/

section HeatKernel

/-- The 1D Gaussian heat-kernel transform
`(a, v) ↦ ∫ s, h s * (1 / √(2 π v)) * exp(-(s - a)² / (2 v))`. -/
def heatTransform (h : ℝ → ℝ) (a v : ℝ) : ℝ :=
  ∫ s : ℝ, h s * (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(s - a) ^ 2 / (2 * v))

theorem heatTransform_def (h : ℝ → ℝ) (a v : ℝ) :
    heatTransform h a v =
      ∫ s : ℝ, h s * (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(s - a) ^ 2 / (2 * v)) :=
  by rfl

private def heatMoment (h : ℝ → ℝ) (k : ℕ) (a v : ℝ) : ℝ :=
  ∫ s : ℝ, h s * (s - a) ^ k * Real.exp (-(s - a) ^ 2 / (2 * v))

private lemma heatTransform_eq_mul_heatMoment (h : ℝ → ℝ) (a v : ℝ) :
    heatTransform h a v = (1 / Real.sqrt (2 * Real.pi * v)) * heatMoment h 0 a v := by
  rw [heatTransform_def, heatMoment, ← integral_const_mul]
  congr 1; ext s; ring

private lemma integrable_pow_abs_add_mul_exp {c M R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (m : ℕ) :
    Integrable (fun s : ℝ ↦ (|s| + R) ^ m * Real.exp (M * |s| - c * s ^ 2)) := by
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (|s| + R) ^ m * Real.exp (M * |s| - c * s ^ 2)) volume :=
    ((((continuous_abs.add continuous_const).pow m).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).sub
        (continuous_const.mul (continuous_pow 2)))))).aestronglyMeasurable
  let K : ℝ := Real.exp (m * R + (M + m) ^ 2 / (2 * c))
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul K).mono' hmeas
    (Eventually.of_forall fun s ↦ ?_)
  have hnn : 0 ≤ |s| + R := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (|s| + R) ^ m ≤ Real.exp (m * (|s| + R)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp (|s| + R)]) m
  have hquad : (M + m) * |s| - (c / 2) * s ^ 2 ≤ (M + m) ^ 2 / (2 * c) := by
    rw [le_div_iff₀ (by positivity), ← sq_abs s]
    nlinarith [sq_nonneg (c * |s| - (M + m))]
  calc (|s| + R) ^ m * Real.exp (M * |s| - c * s ^ 2)
      ≤ Real.exp (m * (|s| + R)) * Real.exp (M * |s| - c * s ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (m * R + ((M + m) * |s| - (c / 2) * s ^ 2) + -(c / 2) * s ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (m * R + (M + m) ^ 2 / (2 * c) + -(c / 2) * s ^ 2) :=
          Real.exp_le_exp.2 (by linarith)
    _ = K * Real.exp (-(c / 2) * s ^ 2) := by rw [Real.exp_add]

private lemma heatMoment_term_bound {h : ℝ → ℝ} {C M : ℝ}
    (hbd : ∀ s, |h s| ≤ C * Real.exp (M * |s|)) {s a a₀ v v₀ : ℝ}
    (ha : |a - a₀| ≤ 1) (hv0 : 0 < v₀) (hv : 0 < v) (hv2 : v ≤ 2 * v₀) (m : ℕ) :
    |h s| * |s - a| ^ m * Real.exp (-(s - a) ^ 2 / (2 * v)) ≤
      (C * Real.exp ((|a₀| + 1) ^ 2 / (4 * v₀))) *
        ((|s| + (|a₀| + 1)) ^ m * Real.exp (M * |s| - (1 / (8 * v₀)) * s ^ 2)) := by
  have ha_abs : |a| ≤ |a₀| + 1 := by
    calc |a| = |(a - a₀) + a₀| := by ring_nf
      _ ≤ |a - a₀| + |a₀| := abs_add_le _ _
      _ ≤ |a₀| + 1 := by linarith
  have ha_sq : a ^ 2 ≤ (|a₀| + 1) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha_abs 2
  have hsa : |s - a| ^ m ≤ (|s| + (|a₀| + 1)) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) ((abs_sub s a).trans (by linarith)) m
  have hexp_le : -(s - a) ^ 2 / (2 * v) ≤ (|a₀| + 1) ^ 2 / (4 * v₀) - (1 / (8 * v₀)) * s ^ 2 := by
    have h1 : -(s - a) ^ 2 / (2 * v) ≤ -(s - a) ^ 2 / (4 * v₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (s - a)]
    have h2 : -(s - a) ^ 2 ≤ -s ^ 2 / 2 + (|a₀| + 1) ^ 2 := by
      nlinarith [sq_nonneg (s - 2 * a)]
    have h3 : -(s - a) ^ 2 / (4 * v₀) ≤ (-s ^ 2 / 2 + (|a₀| + 1) ^ 2) / (4 * v₀) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    linarith [show (-s ^ 2 / 2 + (|a₀| + 1) ^ 2) / (4 * v₀) =
      (|a₀| + 1) ^ 2 / (4 * v₀) - (1 / (8 * v₀)) * s ^ 2 by ring]
  have hC : 0 ≤ C := by
    have := hbd 0; simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact le_trans (abs_nonneg _) this
  calc |h s| * |s - a| ^ m * Real.exp (-(s - a) ^ 2 / (2 * v))
      ≤ (C * Real.exp (M * |s|)) * (|s| + (|a₀| + 1)) ^ m *
          Real.exp ((|a₀| + 1) ^ 2 / (4 * v₀) - (1 / (8 * v₀)) * s ^ 2) :=
        mul_le_mul (mul_le_mul (hbd s) hsa (by positivity) (by positivity))
          (Real.exp_le_exp.2 hexp_le) (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp ((|a₀| + 1) ^ 2 / (4 * v₀)) *
          ((|s| + (|a₀| + 1)) ^ m * Real.exp (M * |s| - (1 / (8 * v₀)) * s ^ 2)) := by
        have : Real.exp (M * |s|) * Real.exp ((|a₀| + 1) ^ 2 / (4 * v₀) - (1 / (8 * v₀)) * s ^ 2) =
            Real.exp ((|a₀| + 1) ^ 2 / (4 * v₀)) * Real.exp (M * |s| - (1 / (8 * v₀)) * s ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination C * (|s| + (|a₀| + 1)) ^ m * this

private lemma integrable_heatMoment_integrand {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (k : ℕ) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun s : ℝ ↦ h s * (s - a) ^ k * Real.exp (-(s - a) ^ 2 / (2 * v))) := by
  obtain ⟨C, M, _, _, hbd⟩ := hgrow
  have haes : AEStronglyMeasurable
      (fun s : ℝ ↦ h s * (s - a) ^ k * Real.exp (-(s - a) ^ 2 / (2 * v))) volume := by
    have hm1 : Measurable (fun s : ℝ ↦ (s - a) ^ k) :=
      (continuous_id.sub continuous_const).pow k |>.measurable
    have hm2 : Measurable (fun s : ℝ ↦ Real.exp (-(s - a) ^ 2 / (2 * v))) :=
      (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const
        (2 * v))).measurable
    exact ((hm.mul hm1).mul hm2).aestronglyMeasurable
  refine ((integrable_pow_abs_add_mul_exp (c := 1 / (8 * v)) (M := M) (R := |a| + 1)
    (by positivity) (by positivity) k).const_mul (C * Real.exp ((|a| + 1) ^ 2 / (4 * v)))).mono'
    haes (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact heatMoment_term_bound hbd (by simp) hv hv (by linarith) k

/-- Integrability of `(s - a)^k * h s * (1 / √(2 π v)) * exp(-(s - a)² / (2 v))` for measurable
`h` of at most exponential growth, any `k : ℕ`, `a : ℝ`, and `v > 0`. -/
theorem integrable_pow_sub_mul_heatKernel {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (k : ℕ) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun s : ℝ ↦ (s - a) ^ k * h s * (1 / Real.sqrt (2 * Real.pi * v)) *
      Real.exp (-(s - a) ^ 2 / (2 * v))) :=
  ((integrable_heatMoment_integrand hm hgrow k a hv).const_mul
    (1 / Real.sqrt (2 * Real.pi * v))).congr (Eventually.of_forall fun _ ↦ by ring)

private lemma hasFDerivAt_heatMoment_kernel (k : ℕ) (s : ℝ) {a v : ℝ} (hv : 0 < v) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ (s - p.1) ^ k * Real.exp (-(s - p.1) ^ 2 / (2 * p.2)))
      (((-(k : ℝ) * (s - a) ^ (k - 1) + v⁻¹ * (s - a) ^ (k + 1)) *
          Real.exp (-(s - a) ^ 2 / (2 * v))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((2 * v ^ 2)⁻¹ * (s - a) ^ (k + 2) * Real.exp (-(s - a) ^ 2 / (2 * v))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (a, v) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ s - p.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (a, v) :=
    ((hasFDerivAt_const s (a, v)).sub (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hpow : HasFDerivAt (fun p : ℝ × ℝ ↦ (s - p.1) ^ k)
      ((-(k : ℝ) * (s - a) ^ (k - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, v) :=
    ((hasDerivAt_pow k (s - a)).comp_hasFDerivAt (a, v) h1).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hsq0 := ((hasDerivAt_pow 2 (s - a)).comp_hasFDerivAt (a, v) h1).neg
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ -(s - p.1) ^ 2)
      ((2 * (s - a)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, v) :=
    hsq0.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ (2 * p.2)⁻¹)
      ((-(2 * v ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, v) :=
    ((hasDerivAt_inv (by positivity : 2 * v ≠ 0)).comp_hasFDerivAt (a, v)
      ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul (2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, y⟩ ↦ by simp; field_simp [hv.ne'])
  have hquot : HasFDerivAt (fun p : ℝ × ℝ ↦ -(s - p.1) ^ 2 / (2 * p.2))
      ((v⁻¹ * (s - a)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((2 * v ^ 2)⁻¹ * (s - a) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, v) := by
    have hq := (hsq.mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
    refine hq.congr_fderiv (ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
    simp; field_simp [hv.ne']; ring
  refine (hpow.mul hquot.exp).congr_fderiv (ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
  simp [pow_succ]; ring

private lemma hasFDerivAt_heatMoment {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (k : ℕ) {a v : ℝ} (hv : 0 < v) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ heatMoment h k p.1 p.2)
      ((-(k : ℝ) * heatMoment h (k - 1) a v + v⁻¹ * heatMoment h (k + 1) a v) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((2 * v ^ 2)⁻¹ * heatMoment h (k + 2) a v) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (a, v) := by
  have ⟨C, M, _, _, hbd⟩ := hgrow
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ h s * (s - p.1) ^ k * Real.exp (-(s - p.1) ^ 2 / (2 * p.2))
  let c₁ : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦
    h s * (-(k : ℝ) * (s - p.1) ^ (k - 1) + p.2⁻¹ * (s - p.1) ^ (k + 1)) *
      Real.exp (-(s - p.1) ^ 2 / (2 * p.2))
  let c₂ : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦
    h s * ((2 * p.2 ^ 2)⁻¹ * (s - p.1) ^ (k + 2)) * Real.exp (-(s - p.1) ^ 2 / (2 * p.2))
  let F' : (ℝ × ℝ) → ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p s ↦
    c₁ p s • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ p s • ContinuousLinearMap.snd ℝ ℝ ℝ
  let U : Set (ℝ × ℝ) := Set.Ioo (a - 1) (a + 1) ×ˢ Set.Ioo (v / 2) (2 * v)
  have hU : U ∈ 𝓝 (a, v) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF_meas : ∀ᶠ p in 𝓝 (a, v), AEStronglyMeasurable (F p) volume := by
    filter_upwards [hU] with p hp
    exact (integrable_heatMoment_integrand hm hgrow k p.1
      (lt_trans (half_pos hv) hp.2.1)).aestronglyMeasurable
  have hint1 : Integrable (c₁ (a, v)) volume :=
    (((integrable_heatMoment_integrand hm hgrow (k - 1) a hv).const_mul (-(k : ℝ))).add
      ((integrable_heatMoment_integrand hm hgrow (k + 1) a hv).const_mul v⁻¹)).congr
      (Eventually.of_forall fun s ↦ by simp only [Pi.add_apply, c₁]; ring)
  have hint2 : Integrable (c₂ (a, v)) volume :=
    ((integrable_heatMoment_integrand hm hgrow (k + 2) a hv).const_mul (2 * v ^ 2)⁻¹).congr
      (Eventually.of_forall fun s ↦ by simp only [c₂]; ring)
  let K₀ : ℝ := C * Real.exp ((|a| + 1) ^ 2 / (4 * v))
  let g : ℕ → ℝ → ℝ := fun m s ↦
    (|s| + (|a| + 1)) ^ m * Real.exp (M * |s| - (1 / (8 * v)) * s ^ 2)
  let bound : ℝ → ℝ := fun s ↦
    (K₀ * (k : ℝ)) * g (k - 1) s + (K₀ * (2 / v)) * g (k + 1) s + (K₀ * (2 / v ^ 2)) * g (k + 2) s
  have hbound_int : Integrable bound volume :=
    (((integrable_pow_abs_add_mul_exp (c := 1 / (8 * v)) (M := M) (R := |a| + 1) (by positivity)
        (by positivity) (k - 1)).const_mul _).add
      ((integrable_pow_abs_add_mul_exp (c := 1 / (8 * v)) (M := M) (R := |a| + 1) (by positivity)
        (by positivity) (k + 1)).const_mul _)).add
      ((integrable_pow_abs_add_mul_exp (c := 1 / (8 * v)) (M := M) (R := |a| + 1) (by positivity)
        (by positivity) (k + 2)).const_mul _)
  have h_bound : ∀ᵐ s ∂volume, ∀ p ∈ U, ‖F' p s‖ ≤ bound s := by
    refine Eventually.of_forall fun s p hp ↦ ?_
    have hp1 : |p.1 - a| ≤ 1 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hpv : 0 < p.2 := lt_trans (half_pos hv) hp.2.1
    have hpv_inv : p.2⁻¹ ≤ 2 / v := by
      rw [inv_eq_one_div, div_le_div_iff₀ hpv hv]; linarith [hp.2.1]
    have hpv2_inv : (2 * p.2 ^ 2)⁻¹ ≤ 2 / v ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hp.2.1]
    have hb := fun m ↦ heatMoment_term_bound hbd (s := s) hp1 hv hpv hp.2.2.le m
    have hc1_le : |c₁ p s| ≤ (K₀ * (k : ℝ)) * g (k - 1) s + (K₀ * (2 / v)) * g (k + 1) s := by
      have h1 : |c₁ p s| ≤ ((k : ℝ) * (|h s| * |s - p.1| ^ (k - 1) *
            Real.exp (-(s - p.1) ^ 2 / (2 * p.2)))) +
          p.2⁻¹ * (|h s| * |s - p.1| ^ (k + 1) * Real.exp (-(s - p.1) ^ 2 / (2 * p.2))) := by
        simp only [c₁, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |-(k : ℝ) * (s - p.1) ^ (k - 1) + p.2⁻¹ * (s - p.1) ^ (k + 1)| ≤
            (k : ℝ) * |s - p.1| ^ (k - 1) + p.2⁻¹ * |s - p.1| ^ (k + 1) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), abs_pow, abs_mul,
            abs_of_pos (inv_pos.2 hpv), abs_pow]
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htri (abs_nonneg (h s)))
          (Real.exp_pos (-(s - p.1) ^ 2 / (2 * p.2))).le
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hb (k - 1)) (Nat.cast_nonneg k)
      have h3 := mul_le_mul hpv_inv (hb (k + 1)) (by positivity) (by positivity)
      dsimp only [K₀, g]; linarith
    have hc2_le : |c₂ p s| ≤ (K₀ * (2 / v ^ 2)) * g (k + 2) s := by
      have h1 : |c₂ p s| = (2 * p.2 ^ 2)⁻¹ *
          (|h s| * |s - p.1| ^ (k + 2) * Real.exp (-(s - p.1) ^ 2 / (2 * p.2))) := by
        simp only [c₂, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : 0 < (2 * p.2 ^ 2)⁻¹)]; ring
      rw [h1]
      have h2 := mul_le_mul hpv2_inv (hb (k + 2)) (by positivity) (by positivity)
      dsimp only [K₀, g]; linarith
    have hbd_nn : 0 ≤ bound s :=
      le_trans (add_nonneg (abs_nonneg (c₁ p s)) (abs_nonneg (c₂ p s)))
        (by dsimp only [bound]; linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ hbd_nn fun q ↦ ?_
    simp only [F', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
    have hq1 : |q.1| ≤ ‖q‖ := le_max_left _ _
    have hq2 : |q.2| ≤ ‖q‖ := le_max_right _ _
    calc |c₁ p s * q.1 + c₂ p s * q.2|
        ≤ |c₁ p s| * |q.1| + |c₂ p s| * |q.2| := by
            simpa only [abs_mul] using abs_add_le (c₁ p s * q.1) (c₂ p s * q.2)
      _ ≤ (|c₁ p s| + |c₂ p s|) * ‖q‖ := by
            have := mul_le_mul_of_nonneg_left hq1 (abs_nonneg (c₁ p s))
            have := mul_le_mul_of_nonneg_left hq2 (abs_nonneg (c₂ p s))
            linarith
      _ ≤ bound s * ‖q‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [bound]; linarith) (norm_nonneg q)
  have h_diff : ∀ᵐ s ∂volume, ∀ p ∈ U, HasFDerivAt (fun q ↦ F q s) (F' p s) p :=
    Eventually.of_forall fun s p hp ↦
      (((hasFDerivAt_heatMoment_kernel k s (a := p.1)
          (lt_trans (half_pos hv) hp.2.1)).const_mul (h s)).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp only [F]; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [F', c₁, c₂]; ring)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le hU hF_meas
    (integrable_heatMoment_integrand hm hgrow k a hv)
    ((hint1.aestronglyMeasurable.smul_const _).add (hint2.aestronglyMeasurable.smul_const _))
    h_bound hbound_int h_diff
  refine hfd.congr_fderiv ?_
  rw [integral_add (hint1.smul_const _) (hint2.smul_const _), integral_smul_const,
    integral_smul_const]
  congr 2
  · have hlin := integral_add
      ((integrable_heatMoment_integrand hm hgrow (k - 1) a hv).const_mul (-(k : ℝ)))
      ((integrable_heatMoment_integrand hm hgrow (k + 1) a hv).const_mul v⁻¹)
    rw [integral_const_mul, integral_const_mul] at hlin
    simp only [heatMoment, ← hlin]
    congr 1; ext s; simp only [c₁]; ring
  · rw [heatMoment, ← integral_const_mul]; congr 1; ext s; simp only [c₂]; ring

private lemma contDiffOn_heatMoment_nat {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|)) :
    ∀ (n k : ℕ), ContDiffOn ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ heatMoment h k p.1 p.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp ↦ (hasFDerivAt_heatMoment hm hgrow k hp.2).continuousAt.continuousWithinAt
  | succ n ih =>
    intro k
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi)]
    refine ⟨fun p hp ↦
      (hasFDerivAt_heatMoment hm hgrow k hp.2).differentiableAt.differentiableWithinAt,
      fun hω ↦ by simp at hω, ?_⟩
    have hcd_inv : ContDiffOn ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ p.2⁻¹) (Set.univ ×ˢ Set.Ioi 0) :=
      contDiffOn_snd.inv fun p hp ↦ ne_of_gt hp.2
    have hcd_inv2 : ContDiffOn ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ (2 * p.2 ^ 2)⁻¹)
        (Set.univ ×ˢ Set.Ioi 0) :=
      (contDiffOn_const.mul (contDiffOn_snd.pow 2)).inv fun p hp ↦ by
        have hv : 0 < p.2 := hp.2; positivity
    exact ((((contDiffOn_const.mul (ih (k - 1))).add (hcd_inv.mul (ih (k + 1)))).smul
      contDiffOn_const).add ((hcd_inv2.mul (ih (k + 2))).smul contDiffOn_const)).congr
      fun p hp ↦ (hasFDerivAt_heatMoment hm hgrow k hp.2).fderiv

/-- Joint `C²` regularity of `heatTransform h` on `ℝ × (0, ∞)` for measurable `h` with
exponential growth. -/
theorem contDiffOn_heatTransform {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|)) :
    ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ heatTransform h p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hsqrt : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ 1 / Real.sqrt (2 * Real.pi * p.2))
      (Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_const.div
      ((contDiffOn_const.mul contDiffOn_snd).sqrt fun p hp ↦ (mul_pos (by positivity) hp.2).ne')
      fun p hp ↦ (Real.sqrt_pos.2 (mul_pos (by positivity) hp.2)).ne'
  exact (hsqrt.mul (contDiffOn_heatMoment_nat hm hgrow 2 0)).congr fun p _ ↦
    heatTransform_eq_mul_heatMoment h p.1 p.2

/-- First spatial derivative `\partial_a (heatTransform h)(a, v)`. -/
theorem hasDerivAt_heatTransform_a {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u ↦ heatTransform h u v)
      ((1 / Real.sqrt (2 * Real.pi * v)) * v⁻¹ *
        ∫ s : ℝ, h s * (s - a) * Real.exp (-(s - a) ^ 2 / (2 * v))) a := by
  have hline : HasDerivAt (fun u : ℝ ↦ (u, v)) (1, (0 : ℝ)) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a v)
  have hmul := ((hasFDerivAt_heatMoment hm hgrow 0 hv).comp_hasDerivAt a hline).const_mul
    (1 / Real.sqrt (2 * Real.pi * v))
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    heatTransform_eq_mul_heatMoment h u v)).congr_deriv ?_
  simp [heatMoment]; ring

/-- Second spatial derivative `\partial_{aa} (heatTransform h)(a, v)`. -/
theorem hasDerivAt_deriv_heatTransform_a {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u ↦ deriv (fun u' ↦ heatTransform h u' v) u)
      (-v⁻¹ * heatTransform h a v +
        (1 / Real.sqrt (2 * Real.pi * v)) * v⁻¹ ^ 2 *
          ∫ s : ℝ, h s * (s - a) ^ 2 * Real.exp (-(s - a) ^ 2 / (2 * v))) a := by
  have hline : HasDerivAt (fun u : ℝ ↦ (u, v)) (1, (0 : ℝ)) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a v)
  have hmul := ((hasFDerivAt_heatMoment hm hgrow 1 hv).comp_hasDerivAt a hline).const_mul
    ((1 / Real.sqrt (2 * Real.pi * v)) * v⁻¹)
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · rw [(hasDerivAt_heatTransform_a hm hgrow u hv).deriv]; simp [heatMoment]
  · rw [heatTransform_eq_mul_heatMoment]; simp [heatMoment]; ring

/-- Variance derivative `\partial_v (heatTransform h)(a, v)`. -/
theorem hasDerivAt_heatTransform_v {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun w ↦ heatTransform h a w)
      (-(2 * v)⁻¹ * heatTransform h a v +
        (1 / Real.sqrt (2 * Real.pi * v)) * (2 * v ^ 2)⁻¹ *
          ∫ s : ℝ, h s * (s - a) ^ 2 * Real.exp (-(s - a) ^ 2 / (2 * v))) v := by
  have hline : HasDerivAt (fun w : ℝ ↦ (a, w)) ((0 : ℝ), 1) v :=
    HasDerivAt.prodMk (hasDerivAt_const v a) (hasDerivAt_id v)
  have hM0 := (hasFDerivAt_heatMoment hm hgrow 0 hv).comp_hasDerivAt v hline
  have h2piv : 0 < 2 * Real.pi * v := mul_pos (by positivity) hv
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt (2 * Real.pi * w))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * v))) v :=
    (((hasDerivAt_id v).const_mul (2 * Real.pi)).sqrt h2piv.ne').congr_deriv
      (by simp only [id_eq]; ring)
  have hfac : HasDerivAt (fun w : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * w))
      (-(2 * v)⁻¹ * (1 / Real.sqrt (2 * Real.pi * v))) v := by
    refine ((hasDerivAt_const v (1 : ℝ)).div hsqrt (Real.sqrt_pos.2 h2piv).ne').congr_deriv ?_
    have hsq : Real.sqrt (2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt h2piv.le
    have hrt_ne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.2 h2piv).ne'
    field_simp [hv.ne', hrt_ne]; nlinarith [hsq]
  refine ((hfac.mul hM0).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    heatTransform_eq_mul_heatMoment h a w)).congr_deriv ?_
  rw [heatTransform_eq_mul_heatMoment]; simp [heatMoment]; ring

/-- The 1D heat equation `\partial_v H = \frac{1}{2} \partial_{aa} H` for `heatTransform h`. -/
theorem heatEquation_heatTransform {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    {a v : ℝ} (hv : 0 < v) :
    deriv (fun w ↦ heatTransform h a w) v =
      (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ heatTransform h u' v) u) a := by
  rw [(hasDerivAt_heatTransform_v hm hgrow a hv).deriv,
    (hasDerivAt_deriv_heatTransform_a hm hgrow a hv).deriv]
  field_simp [hv.ne']

/-- If `h : ℝ → ℝ` is antitone, exponentially bounded, and non-constant (`∃ s₁ < s₂, h s₂ < h s₁`),
then `\partial_a (heatTransform h)(a, v) < 0` for all `a : ℝ` and `v > 0`. -/
theorem deriv_heatTransform_a_neg {h : ℝ → ℝ} (hanti : Antitone h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    (hnc : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ h s₂ < h s₁) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    deriv (fun u ↦ heatTransform h u v) a < 0 := by
  have hm : Measurable h := hanti.measurable
  rw [(hasDerivAt_heatTransform_a hm hgrow a hv).deriv]
  set σ : ℝ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.2 hv
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hint_s : Integrable (fun s : ℝ ↦ h s * (s - a) * Real.exp (-(s - a) ^ 2 / (2 * v))) := by
    simpa only [pow_one] using integrable_heatMoment_integrand hm hgrow 1 a hv
  let g : ℝ → ℝ := fun w ↦ h (a + σ * w) * w * Real.exp (-w ^ 2 / 2)
  have harg : ∀ w : ℝ, -(σ * w) ^ 2 / (2 * v) = -w ^ 2 / 2 := fun w ↦ by
    rw [mul_pow, hσ2]; field_simp [hv.ne']
  have hcov_int : Integrable g := by
    have h1 := ((hint_s.comp_add_left a).comp_mul_left' hσ.ne').const_mul σ⁻¹
    refine h1.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [add_sub_cancel_left, harg w, g]; field_simp [hσ.ne']
  have hcov_eq : ∫ s : ℝ, h s * (s - a) * Real.exp (-(s - a) ^ 2 / (2 * v)) = v * ∫ w : ℝ, g w := by
    have h1 : ∫ s : ℝ, h s * (s - a) * Real.exp (-(s - a) ^ 2 / (2 * v)) =
        ∫ u : ℝ, h (a + u) * u * Real.exp (-u ^ 2 / (2 * v)) := by
      rw [← integral_add_left_eq_self
        (fun s ↦ h s * (s - a) * Real.exp (-(s - a) ^ 2 / (2 * v))) a]
      congr 1; ext u; simp only [add_sub_cancel_left]
    have h2 := Measure.integral_comp_mul_left
      (fun u ↦ h (a + u) * u * Real.exp (-u ^ 2 / (2 * v))) σ
    rw [smul_eq_mul, abs_of_pos (inv_pos.2 hσ)] at h2
    have h3 : (∫ w : ℝ, h (a + σ * w) * (σ * w) * Real.exp (-(σ * w) ^ 2 / (2 * v))) =
        σ * ∫ w : ℝ, g w := by
      rw [← integral_const_mul]; congr 1; ext w; simp only [g, harg w]; ring
    rw [h3] at h2
    have h4 : ∫ u : ℝ, h (a + u) * u * Real.exp (-u ^ 2 / (2 * v)) = σ ^ 2 * ∫ w : ℝ, g w := by
      calc ∫ u : ℝ, h (a + u) * u * Real.exp (-u ^ 2 / (2 * v))
          = σ * (σ⁻¹ * ∫ u : ℝ, h (a + u) * u * Real.exp (-u ^ 2 / (2 * v))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
        _ = σ * (σ * ∫ w : ℝ, g w) := by rw [← h2]
        _ = σ ^ 2 * ∫ w : ℝ, g w := by ring
    rw [h1, h4, hσ2]
  let ψ : ℝ → ℝ := fun w ↦ (h (a - σ * w) - h (a + σ * w)) * w * Real.exp (-w ^ 2 / 2)
  have hneg_int : IntegrableOn (fun w ↦ h (a - σ * w) * w * Real.exp (-w ^ 2 / 2)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hcov_int.comp_neg.neg).integrableOn
      (fun w _ ↦ by simp only [Pi.neg_apply, g, mul_neg, neg_sq]; ring_nf) measurableSet_Ioi
  have hψ_int : IntegrableOn ψ (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hneg_int.sub hcov_int.integrableOn)
      (fun w _ ↦ by simp only [Pi.sub_apply, ψ, g]; ring) measurableSet_Ioi
  have hsplit : ∫ w : ℝ, g w = -(∫ w in Set.Ioi 0, ψ w) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hcov_int.integrableOn hcov_int.integrableOn]
    have hneg : ∫ w in Set.Iic (0 : ℝ), g w =
        -(∫ w in Set.Ioi 0, h (a - σ * w) * w * Real.exp (-w ^ 2 / 2)) := by
      have h0 : ∫ w in Set.Ioi (0 : ℝ), g (-w) = ∫ w in Set.Iic (0 : ℝ), g w := by
        simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) g
      rw [← h0, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        simp only [g, mul_neg, neg_sq]; ring_nf
    rw [hneg, show -(∫ w in Set.Ioi 0, h (a - σ * w) * w * Real.exp (-w ^ 2 / 2)) +
        ∫ w in Set.Ioi 0, g w =
      -((∫ w in Set.Ioi 0, h (a - σ * w) * w * Real.exp (-w ^ 2 / 2)) -
        ∫ w in Set.Ioi 0, g w) by ring,
      ← integral_sub hneg_int hcov_int.integrableOn]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      simp only [ψ, g]; ring
  obtain ⟨s₁, s₂, _, hlt⟩ := hnc
  let W : ℝ := max (|s₁ - a|) (|s₂ - a|) / σ + 1
  have hW_pos : 0 < W := by
    have : 0 ≤ max (|s₁ - a|) (|s₂ - a|) / σ := by positivity
    dsimp only [W]; linarith
  have hsub : Set.Ioo W (W + 1) ⊆ Set.Ioi 0 := fun w hw ↦ lt_trans hW_pos hw.1
  let c : ℝ := (h s₁ - h s₂) * W * Real.exp (-(W + 1) ^ 2 / 2)
  have hc_pos : 0 < c := mul_pos (mul_pos (sub_pos.2 hlt) hW_pos) (Real.exp_pos _)
  have hint_pos : 0 < ∫ w in Set.Ioi 0, ψ w := by
    have h1 : c = ∫ _ in Set.Ioo W (W + 1), c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        show W + 1 - W = 1 by ring, ENNReal.toReal_ofReal zero_le_one, one_mul]
    have h2 : ∫ _ in Set.Ioo W (W + 1), c ≤ ∫ w in Set.Ioo W (W + 1), ψ w := by
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
        (hψ_int.mono_set hsub) measurableSet_Ioo fun w hw ↦ ?_
      have hσw : max (|s₁ - a|) (|s₂ - a|) < σ * w := by
        have : max (|s₁ - a|) (|s₂ - a|) / σ < w := by dsimp only [W] at hw; linarith [hw.1]
        exact ((div_lt_iff₀ hσ).1 this).trans_eq (mul_comm w σ)
      have hh_ge : h s₁ - h s₂ ≤ h (a - σ * w) - h (a + σ * w) :=
        sub_le_sub (hanti (by linarith [(abs_lt.1 (lt_of_le_of_lt (le_max_left _ _) hσw)).1]))
          (hanti (by linarith [(abs_lt.1 (lt_of_le_of_lt (le_max_right _ _) hσw)).2]))
      have hexp_ge : Real.exp (-(W + 1) ^ 2 / 2) ≤ Real.exp (-w ^ 2 / 2) :=
        Real.exp_le_exp.2 (by
          have := pow_le_pow_left₀ (lt_trans hW_pos hw.1).le hw.2.le 2; linarith)
      exact mul_le_mul (mul_le_mul hh_ge hw.1.le hW_pos.le (le_trans (sub_pos.2 hlt).le hh_ge))
        hexp_ge (Real.exp_pos _).le (mul_nonneg (le_trans (sub_pos.2 hlt).le hh_ge)
          (lt_trans hW_pos hw.1).le)
    have h3 : ∫ w in Set.Ioo W (W + 1), ψ w ≤ ∫ w in Set.Ioi 0, ψ w :=
      setIntegral_mono_set hψ_int
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w (hw : 0 < w) ↦
          mul_nonneg (mul_nonneg (sub_nonneg.2 (hanti (by nlinarith))) hw.le)
            (Real.exp_pos _).le))
        (Eventually.of_forall hsub)
    linarith
  rw [hcov_eq, hsplit]
  have hfac_pos : 0 < 1 / Real.sqrt (2 * Real.pi * v) * v⁻¹ * v := by
    have : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (mul_pos (by positivity) hv)
    positivity
  nlinarith

end HeatKernel

/-! ### 2. Heat-Kernel Identities, Strict Monotonicity, Limits & Range of `dualExpectation` -/

section DualExpectationProperties

variable {d : ℕ}

/-- Exponential growth bound for `s ↦ conjPoint U (exp s)` under polynomial dual growth. -/
theorem exp_growth_conjPoint {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hPoly : HasPolynomialDualGrowth U L) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s : ℝ, |conjPoint U (Real.exp s)| ≤ C * Real.exp (M * |s|) := by
  rw [hasPolynomialDualGrowth_def] at hPoly
  obtain ⟨δ, C₀, K, hδ, hC₀, hK, hbI, _⟩ := hPoly
  obtain ⟨C, hC, hbdd⟩ := global_conjPoint_poly_bound hU hInada hδ hC₀ hK hbI
  refine ⟨|L| + 2 * C, (K : ℝ), by positivity, Nat.cast_nonneg K, fun s ↦ ?_⟩
  have hpow : (Real.exp s) ^ (-(K : ℤ)) ≤ Real.exp ((K : ℝ) * |s|) := by
    rw [zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith [neg_le_abs s, Nat.cast_nonneg (α := ℝ) K])
  have hone : (1 : ℝ) ≤ Real.exp ((K : ℝ) * |s|) := Real.one_le_exp (by positivity)
  have h1 := (hbdd (Real.exp s) (Real.exp_pos s)).1
  have h2 := (hbdd (Real.exp s) (Real.exp_pos s)).2
  exact abs_le.2 ⟨by nlinarith [neg_abs_le L, abs_nonneg L],
    by nlinarith [abs_nonneg L]⟩

/-- Antitonicity of `s ↦ conjPoint U (exp s)` on `ℝ`. -/
theorem antitone_conjPoint_exp {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) : Antitone (fun s : ℝ ↦ conjPoint U (Real.exp s)) :=
  fun _ _ hle ↦ antitoneOn_conjPoint hU hInada (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_le_exp.2 hle)

private lemma exists_conjPoint_exp_lt {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) :
    ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ conjPoint U (Real.exp s₂) < conjPoint U (Real.exp s₁) := by
  obtain ⟨y₁, y₂, hy₁, hy₂, hlt⟩ := exists_conjPoint_lt_of_pos hU hInada
  have hy12 : y₁ < y₂ := by
    by_contra! hle; exact not_lt.2 (antitoneOn_conjPoint hU hInada hy₂ hy₁ hle) hlt
  refine ⟨Real.log y₁, Real.log y₂, Real.log_lt_log hy₁ hy12, ?_⟩
  rwa [Real.exp_log hy₁, Real.exp_log hy₂]

/-- Measurability of `s ↦ utilityConjReal U (exp s)` on `ℝ`. -/
theorem measurable_utilityConjReal_exp {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    Measurable (fun s : ℝ ↦ utilityConjReal U (Real.exp s)) := by
  have hanti : Antitone (fun s : ℝ ↦ concaveEnvReal U (conjPoint U (Real.exp s))) :=
    fun _ _ hle ↦ monotoneOn_concaveEnvReal hU (conjPoint_mem_effDom hU hInada (Real.exp_pos _))
      (conjPoint_mem_effDom hU hInada (Real.exp_pos _)) (antitone_conjPoint_exp hU hInada hle)
  have heq : (fun s : ℝ ↦ utilityConjReal U (Real.exp s)) =
      fun s : ℝ ↦ concaveEnvReal U (conjPoint U (Real.exp s)) -
        Real.exp s * conjPoint U (Real.exp s) := by
    ext s
    rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada (Real.exp_pos s),
      concaveEnvReal_conjPoint_eq hU hInada (Real.exp_pos s)]
  rw [heq]
  exact hanti.measurable.sub (Real.measurable_exp.mul (antitone_conjPoint_exp hU hInada).measurable)

/-- Exponential growth bound for `s ↦ utilityConjReal U (exp s)` under polynomial dual growth. -/
theorem exp_growth_utilityConjReal {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hPoly : HasPolynomialDualGrowth U L) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ s : ℝ, |utilityConjReal U (Real.exp s)| ≤ C * Real.exp (M * |s|) := by
  obtain ⟨K, hK, N, _, hbdd⟩ := global_utilityConj_poly_bound hU hInada hPoly
  refine ⟨3 * K, (N : ℝ), by positivity, Nat.cast_nonneg N, fun s ↦ ?_⟩
  have hone : (1 : ℝ) ≤ Real.exp ((N : ℝ) * |s|) := Real.one_le_exp (by positivity)
  have hpos : (Real.exp s) ^ (N : ℤ) ≤ Real.exp ((N : ℝ) * |s|) := by
    rw [zpow_natCast, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self s) (Nat.cast_nonneg N))
  have hneg : (Real.exp s) ^ (-(N : ℤ)) ≤ Real.exp ((N : ℝ) * |s|) := by
    rw [zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith [neg_le_abs s, Nat.cast_nonneg (α := ℝ) N])
  exact (hbdd (Real.exp s) (Real.exp_pos s)).trans (by nlinarith)

private lemma pricingRatioPDF_exp_mul (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t : ℝ} (ht : t < M.horizon) (u : ℝ) :
    Real.exp u * pricingRatioPDF M t (Real.exp u) =
      (1 / Real.sqrt (2 * Real.pi * (‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)))) *
        Real.exp (-(u - -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) ^ 2 /
          (2 * (‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)))) := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.2 hθ) (Real.sqrt_pos.2 (sub_pos.2 ht))
  have hv_eq : ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t) = σ ^ 2 := by
    simp only [σ, mul_pow, Real.sq_sqrt (sub_nonneg.2 ht.le)]
  have hrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hdhat : dHat M t (Real.exp u) =
      -(u - -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) / σ := by
    rw [dHat_def]; simp only [Real.log_exp, σ]; field_simp [hσ.ne']; ring
  rw [pricingRatioPDF_def, stdNormalPDF_def, ProbabilityTheory.gaussianPDFReal]
  simp only [Real.exp_pos, ↓reduceIte, NNReal.coe_one, mul_one, sub_zero, hv_eq, hrt, hdhat]
  have hmulσ : Real.exp u * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) =
      Real.exp u * σ := by simp only [σ]; ring
  rw [hmulσ, show -((-(u - -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) / σ) ^ 2) /
      2 = -(u - -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) ^ 2 / (2 * σ ^ 2) by
    field_simp [hσ.ne']]
  field_simp [hσ.ne', (Real.exp_pos u).ne']

/-- Heat-kernel representation of `dualExpectation M U t y` (`g(t, y)`). -/
theorem dualExpectation_eq_heatTransform (M : BlackScholesMarket d) {U : ℝ → EReal}
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    dualExpectation M U t y =
      Real.exp (-M.rate * (M.horizon - t)) *
        heatTransform (fun s ↦ conjPoint U (Real.exp s))
          (Real.log y + (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t))
          (‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)) := by
  set v : ℝ := ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)
  have hv : 0 < v := mul_pos (sq_pos_of_pos (norm_pos_iff.2 hθ)) (sub_pos.2 ht)
  set m : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  rw [dualExpectation_def, ← integral_comp_exp, heatTransform_def, ← integral_const_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ (Real.log y)]
  congr 1; ext u
  have hexp_id : Real.exp (-(u - m) ^ 2 / (2 * v)) * Real.exp u =
      Real.exp (-M.rate * (M.horizon - t)) * Real.exp (-(u - (m + v)) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hmv : m + v / 2 = -M.rate * (M.horizon - t) := by simp only [m, v]; ring
    rw [← hmv]; field_simp [hv.ne']; ring
  have hshift : Real.log y + u -
      (Real.log y + (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) =
      u - (m + v) := by simp only [m, v]; ring
  rw [smul_eq_mul, Real.exp_add, Real.exp_log hy, hshift, weightedPricingRatioPDF_def]
  have hp := pricingRatioPDF_exp_mul M hθ ht u
  calc Real.exp u * (conjPoint U (y * Real.exp u) * (Real.exp u * pricingRatioPDF M t (Real.exp u)))
      = conjPoint U (y * Real.exp u) * (1 / Real.sqrt (2 * Real.pi * v)) *
          (Real.exp (-(u - m) ^ 2 / (2 * v)) * Real.exp u) := by rw [hp]; ring
    _ = _ := by rw [hexp_id]; ring

/-- Heat-kernel representation of `expectedUtilityConj M U t y` (`v(t, y)`). -/
theorem expectedUtilityConj_eq_heatTransform (M : BlackScholesMarket d) {U : ℝ → EReal}
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    expectedUtilityConj M U t y =
      heatTransform (fun s ↦ utilityConjReal U (Real.exp s))
        (Real.log y - (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t))
        (‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)) := by
  rw [expectedUtilityConj_def, ← integral_comp_exp, heatTransform_def]
  conv_rhs => rw [← integral_add_left_eq_self _ (Real.log y)]
  congr 1; ext u
  have hshift : Real.log y + u -
      (Real.log y - (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) =
      u - -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t) := by ring
  rw [smul_eq_mul, Real.exp_add, Real.exp_log hy, hshift]
  have hp := pricingRatioPDF_exp_mul M hθ ht u
  calc Real.exp u * (utilityConjReal U (y * Real.exp u) * pricingRatioPDF M t (Real.exp u))
      = utilityConjReal U (y * Real.exp u) * (Real.exp u * pricingRatioPDF M t (Real.exp u)) := by
        ring
    _ = _ := by rw [hp]; ring

/-- Strictly negative derivative `\partial_y g(t, y) < 0` for `t < M.horizon` and `y > 0`. -/
theorem deriv_dualExpectation_neg (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) {y : ℝ} (hy : 0 < y) :
    deriv (dualExpectation M U t) y < 0 := by
  let h : ℝ → ℝ := fun s ↦ conjPoint U (Real.exp s)
  have hanti : Antitone h := antitone_conjPoint_exp hU hInada
  have hgrow := exp_growth_conjPoint hU hInada hPoly
  set b : ℝ := (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  set v : ℝ := ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)
  have hv : 0 < v := mul_pos (sq_pos_of_pos (norm_pos_iff.2 hθ)) (sub_pos.2 ht)
  have hdH := hasDerivAt_heatTransform_a hanti.measurable hgrow (Real.log y + b) hv
  have hcomp := (((hdH.congr_deriv hdH.deriv.symm).comp y
    ((Real.hasDerivAt_log hy.ne').add_const b)).const_mul (Real.exp (-M.rate * (M.horizon - t))))
  have heq : dualExpectation M U t =ᶠ[𝓝 y] fun w ↦
      Real.exp (-M.rate * (M.horizon - t)) * heatTransform h (Real.log w + b) v := by
    filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
    exact dualExpectation_eq_heatTransform M hθ ht hw
  rw [(hcomp.congr_of_eventuallyEq heq).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos
    (deriv_heatTransform_a_neg hanti hgrow (exists_conjPoint_exp_lt hU hInada) (Real.log y + b) hv)
    (inv_pos.2 hy))

/-- Strict antitonicity of `y ↦ g(t, y)` on `(0, ∞)`. -/
theorem strictAntiOn_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    StrictAntiOn (dualExpectation M U t) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (contDiffOn_dualExpectation M hU hInada hPoly hθ ht).continuousOn
    fun y hy ↦ deriv_dualExpectation_neg M hU hInada hPoly hθ ht (by rwa [interior_Ioi] at hy)

/-- Boundary limit `\lim_{y \downarrow 0} g(t, y) = +\infty`. -/
theorem tendsto_dualExpectation_zero_atTop (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    Tendsto (dualExpectation M U t) (𝓝[>] 0) atTop := by
  let ψ : ℝ → ℝ := weightedPricingRatioPDF M t
  have hψ_eq : ψ = ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) :=
    funext fun z ↦ (weightedPricingRatioSchwartz_apply M hθ ht z).symm
  have hψ_cont : Continuous ψ := hψ_eq ▸ SchwartzMap.continuous _
  have hint_ψ : IntegrableOn ψ (Set.Ioi 0) := hψ_eq ▸ (SchwartzMap.integrable _).integrableOn
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMinOn
    ⟨(1 : ℝ), by norm_num⟩ hψ_cont.continuousOn
  have hψ_min_pos : 0 < ψ z₀ := by
    simp only [ψ, weightedPricingRatioPDF_def]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hz₀.1)
      (pricingRatioPDF_pos M hθ ht (lt_of_lt_of_le zero_lt_one hz₀.1))
  set c : ℝ := ∫ z in Set.Ioo (1 : ℝ) 2, ψ z
  have hc_pos : 0 < c := by
    have h1 : ψ z₀ = ∫ _ in Set.Ioo (1 : ℝ) 2, ψ z₀ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one, one_mul]
    have h2 := setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      (hψ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      fun z hz ↦ hmin (Ioo_subset_Icc_self hz)
    linarith
  have h2y : Tendsto (fun y : ℝ ↦ 2 * y) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have hc : Continuous (fun y : ℝ ↦ (2 : ℝ) * y) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ hy ↦ mul_pos two_pos hy⟩
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((((tendsto_conjPoint_zero_atTop hU hInada).comp h2y).atTop_add
      (tendsto_const_nhds (x := -L)) |>.atTop_mul_const hc_pos).atTop_add
      (tendsto_const_nhds (x := L * Real.exp (-M.rate * (M.horizon - t)))))
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hint_g : IntegrableOn (fun z ↦ conjPoint U (y * z) * ψ z) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (HasHalfLineTemperedGrowth.integrableOn_mul_scale
      (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
      (weightedPricingRatioSchwartz M hθ ht) hy).1
      (fun z _ ↦ by simp [ψ, weightedPricingRatioSchwartz_apply]) measurableSet_Ioi
  have hdiff_int : IntegrableOn (fun z ↦ (conjPoint U (y * z) - L) * ψ z) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_g.sub (hint_ψ.const_mul L))
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsub_eq : dualExpectation M U t y - L * Real.exp (-M.rate * (M.horizon - t)) =
      ∫ z in Set.Ioi 0, (conjPoint U (y * z) - L) * ψ z := by
    rw [dualExpectation_def, ← integral_weightedPricingRatioPDF M hθ ht, ← integral_const_mul,
      ← integral_sub hint_g (hint_ψ.const_mul L)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [ψ]; ring
  have hIoo_sub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hz ↦ lt_trans zero_lt_one hz.1
  have hmono1 : (conjPoint U (2 * y) - L) * c ≤
      ∫ z in Set.Ioo (1 : ℝ) 2, (conjPoint U (y * z) - L) * ψ z := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint_ψ.mono_set hIoo_sub).const_mul _)
      (hdiff_int.mono_set hIoo_sub) measurableSet_Ioo fun z hz ↦
        mul_le_mul_of_nonneg_right (sub_le_sub_right
          (antitoneOn_conjPoint hU hInada (mul_pos hy (hIoo_sub hz)) (mul_pos two_pos hy)
            (by nlinarith [hz.2])) L)
          (by simp only [ψ, weightedPricingRatioPDF_def]
              exact mul_nonneg (hIoo_sub hz).le (pricingRatioPDF_nonneg M t z))
  have hmono2 : ∫ z in Set.Ioo (1 : ℝ) 2, (conjPoint U (y * z) - L) * ψ z ≤
      ∫ z in Set.Ioi 0, (conjPoint U (y * z) - L) * ψ z :=
    setIntegral_mono_set hdiff_int ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun z (hz : 0 < z) ↦ mul_nonneg (sub_nonneg.2 (L_le_conjPoint hU hInada (mul_pos hy hz)))
        (by simp only [ψ, weightedPricingRatioPDF_def]
            exact mul_nonneg hz.le (pricingRatioPDF_nonneg M t z))))
      (Eventually.of_forall hIoo_sub)
  dsimp only [Function.comp_apply]
  linarith

/-- Boundary limit `\lim_{y \to \infty} g(t, y) = L e^{-r(T - t)}`. -/
theorem tendsto_dualExpectation_atTop (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    Tendsto (dualExpectation M U t) atTop (𝓝 (L * Real.exp (-M.rate * (M.horizon - t)))) := by
  let ψ : ℝ → ℝ := weightedPricingRatioPDF M t
  have hψ_eq : ψ = ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) :=
    funext fun z ↦ (weightedPricingRatioSchwartz_apply M hθ ht z).symm
  have hint_ψ : IntegrableOn ψ (Set.Ioi 0) := hψ_eq ▸ (SchwartzMap.integrable _).integrableOn
  have hint_1 : IntegrableOn (fun z ↦ conjPoint U z * ψ z) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (HasHalfLineTemperedGrowth.integrableOn_mul_scale
      (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
      (weightedPricingRatioSchwartz M hθ ht) zero_lt_one).1
      (fun z _ ↦ by simp [ψ, weightedPricingRatioSchwartz_apply]) measurableSet_Ioi
  rw [show dualExpectation M U t = fun y ↦ ∫ z in Set.Ioi 0, conjPoint U (y * z) * ψ z from
        funext fun y ↦ dualExpectation_def M U t y,
      show L * Real.exp (-M.rate * (M.horizon - t)) = ∫ z in Set.Ioi 0, L * ψ z by
        rw [integral_const_mul, integral_weightedPricingRatioPDF M hθ ht]]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun z ↦ (|L| + |conjPoint U z|) * ψ z) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hI : IntegrableOn (fun z ↦ conjPoint U (y * z) * ψ z) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (HasHalfLineTemperedGrowth.integrableOn_mul_scale
        (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
        (weightedPricingRatioSchwartz M hθ ht) hy).1
        (fun z _ ↦ by simp [ψ, weightedPricingRatioSchwartz_apply]) measurableSet_Ioi
    exact hI.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z (hz : 0 < z) ↦ ?_)
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have hψ_nn : 0 ≤ ψ z := by
      simp only [ψ, weightedPricingRatioPDF_def]
      exact mul_nonneg hz.le (pricingRatioPDF_nonneg M t z)
    have h1 := L_le_conjPoint hU hInada (mul_pos hy0 hz)
    have h2 := antitoneOn_conjPoint hU hInada hz (mul_pos hy0 hz) (le_mul_of_one_le_left hz.le hy)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ_nn]
    exact mul_le_mul_of_nonneg_right
      (abs_le.2 ⟨by linarith [neg_abs_le L, abs_nonneg (conjPoint U z)],
        by linarith [le_abs_self (conjPoint U z), abs_nonneg L]⟩) hψ_nn
  · have hint_abs : IntegrableOn (fun z ↦ |conjPoint U z| * ψ z) (Set.Ioi 0) :=
      IntegrableOn.congr_fun hint_1.norm (fun z (hz : 0 < z) ↦ by
        have hψ_nn : 0 ≤ ψ z := by
          simp only [ψ, weightedPricingRatioPDF_def]
          exact mul_nonneg hz.le (pricingRatioPDF_nonneg M t z)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ_nn]) measurableSet_Ioi
    exact IntegrableOn.congr_fun ((hint_ψ.const_mul |L|).add hint_abs)
      (fun _ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z (hz : 0 < z) ↦
      ((tendsto_conjPoint_atTop hU hInada).comp (tendsto_id.atTop_mul_const hz)).mul_const (ψ z))

/-- Exact range `dualExpectation M U t '' (0, ∞) = discountedDom L M t`. -/
theorem image_dualExpectation_Ioi (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    dualExpectation M U t '' Set.Ioi 0 = discountedDom L M t := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : 0 < y := hy
    have hanti := strictAntiOn_dualExpectation M hU hInada hPoly hθ ht
    have hle : L * Real.exp (-M.rate * (M.horizon - t)) ≤ dualExpectation M U t (y + 1) :=
      le_of_tendsto (tendsto_dualExpectation_atTop M hU hInada hPoly hθ ht) (by
        filter_upwards [eventually_ge_atTop (y + 1)] with w hw
        exact hanti.antitoneOn (show 0 < y + 1 by linarith) (show 0 < w by linarith) hw)
    rw [mem_discountedDom_iff]
    exact lt_of_le_of_lt hle (hanti hy0 (show 0 < y + 1 by linarith) (by linarith))
  · intro hx
    rw [mem_discountedDom_iff] at hx
    obtain ⟨y₁, hy₁_gt, hy₁_pos⟩ :=
      (((tendsto_dualExpectation_zero_atTop M hU hInada hPoly hθ ht).eventually
        (Ioi_mem_atTop x)).and self_mem_nhdsWithin).exists
    obtain ⟨y₂, hy₂_lt, hy₂_ge⟩ :=
      (((tendsto_dualExpectation_atTop M hU hInada hPoly hθ ht).eventually
        (Iio_mem_nhds hx)).and (eventually_ge_atTop y₁)).exists
    have hcont : ContinuousOn (dualExpectation M U t) (Set.Icc y₁ y₂) :=
      (contDiffOn_dualExpectation M hU hInada hPoly hθ ht).continuousOn.mono
        fun _ hw ↦ lt_of_lt_of_le hy₁_pos hw.1
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hy₂_ge hcont ⟨hy₂_lt.le, hy₁_gt.le⟩
    exact ⟨y, lt_of_lt_of_le hy₁_pos hy_mem.1, hy_eq⟩

end DualExpectationProperties

attribute [nolint defsWithUnderscore] heatTransform

end Papers.arxiv_2604_14924

end
