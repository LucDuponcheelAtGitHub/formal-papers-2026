module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.ContourShift

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Steen–Bessel Specializations and Abscissa Invariance of Koshliakov's Integral

This module establishes vertical integrability, uniform decay in `x`, and abscissa invariance for
Koshliakov's Mellin–Barnes integral $\tilde{Z}_{r_1, r_2}(x)$, together with its explicit
specializations via the Steen function $V(x \mid a, b)$:

* $\tilde{Z}_{1, 0}(x) = 2 e^{-x^2}$;
* $V(x \mid a, b) = 2 x^{(a + b) / 2} K_{a - b}(2\sqrt{x})$ for $x > 0$ and $c > \max(-a, -b)$;
* $\tilde{Z}_{2, 0}(x) = 4 K_0(2 x)$ for $x > 0$ and $c > 0$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21800.integrable_koshliakovZ_vertical`
* `Papers.arxiv_2610_21800.exists_norm_koshliakovZ_le`
* `Papers.arxiv_2610_21800.koshliakovZ_indep_abscissa`
* `Papers.arxiv_2610_21800.koshliakovZ_one_zero_eq_exp`
* `Papers.arxiv_2610_21800.steenFunction_pair_eq_besselK`
* `Papers.arxiv_2610_21800.koshliakovZ_two_zero_eq_besselK`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Eq. (1.18) (`...:245–247`): `steenFunction_pair_eq_besselK`
  - Eq. (1.19) (`...:252`) and its contour abscissa invariance / decay estimates:
    `integrable_koshliakovZ_vertical`, `exists_norm_koshliakovZ_le`, `koshliakovZ_indep_abscissa`
  - Specializations to $K = \mathbb{Q}$ for $k = 1, 2$: `koshliakovZ_one_zero_eq_exp`,
    `koshliakovZ_two_zero_eq_besselK`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Vertical Integrability, Uniform Decay, and Abscissa Invariance -/

private lemma ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma real_ne_neg_nat_of_pos {σ : ℝ} (hσ : 0 < σ) (m : ℕ) : σ ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuous_Gamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hre : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  exact (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hre)).continuousAt.comp
    (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) hline.continuousAt

private lemma continuous_Gamma_half_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2)) := by
  have heq : (fun t : ℝ ↦ Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2)) =
      fun t : ℝ ↦ Complex.Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
    funext t
    congr 1
    push_cast
    ring
  rw [heq]
  exact (continuous_Gamma_vertical (half_pos hσ)).comp (continuous_id.div_const 2)

private lemma integrable_Gamma_half_pow_mul_Gamma_pow {r₁ r₂ : ℕ} (hr : 0 < r₁ + r₂)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦
      Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂) := by
  have hcont : Continuous (fun t : ℝ ↦
      Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂) :=
    ((continuous_Gamma_half_vertical hc).pow r₁).mul ((continuous_Gamma_vertical hc).pow r₂)
  have hG1 : ∀ t : ℝ, ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖ ≤ Real.Gamma (c / 2) := by
    intro t
    have hre : (((c : ℂ) + (t : ℂ) * I) / 2).re = c / 2 := by simp
    have hle := Complex.norm_Gamma_le_Gamma_re (s := ((c : ℂ) + (t : ℂ) * I) / 2)
      (by rw [hre]; exact half_pos hc)
    rwa [hre] at hle
  have hG2 : ∀ t : ℝ, ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ Real.Gamma c := by
    intro t
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    have hle := Complex.norm_Gamma_le_Gamma_re (s := (c : ℂ) + (t : ℂ) * I)
      (by rw [hre]; exact hc)
    rwa [hre] at hle
  have hG1_nn : 0 ≤ Real.Gamma (c / 2) := (Real.Gamma_pos_of_pos (half_pos hc)).le
  have hG2_nn : 0 ≤ Real.Gamma c := (Real.Gamma_pos_of_pos hc).le
  rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₁ ≠ 0)
    obtain ⟨C, hC⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
      (real_ne_neg_nat_of_pos (half_pos hc)) 1
    refine (integrable_inv_one_add_sq.const_mul
      (4 * max C 0 * Real.Gamma (c / 2) ^ k)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    simp only [pow_zero, mul_one, pow_succ]
    rw [norm_mul, norm_pow]
    have harg : ((c : ℂ) + (t : ℂ) * I) / 2 = ((c / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    have hlast : ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖ ≤
        4 * max C 0 * (1 + t ^ 2)⁻¹ := by
      rw [harg]
      have h1 := hC (t / 2)
      simp only [pow_one] at h1
      have hden : (1 + (t / 2) ^ 2)⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ := by
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg t]
      calc ‖Complex.Gamma (((c / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖
          ≤ C * (1 + (t / 2) ^ 2)⁻¹ := h1
        _ ≤ max C 0 * (1 + (t / 2) ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (4 * (1 + t ^ 2)⁻¹) := by gcongr
        _ = 4 * max C 0 * (1 + t ^ 2)⁻¹ := by ring
    have hpow : ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖ ^ k ≤ Real.Gamma (c / 2) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (hG1 t) k
    calc ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖ ^ k *
          ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖
        ≤ Real.Gamma (c / 2) ^ k * (4 * max C 0 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul hpow hlast (norm_nonneg _) (pow_nonneg hG1_nn k)
      _ = 4 * max C 0 * Real.Gamma (c / 2) ^ k * (1 + t ^ 2)⁻¹ := by ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr₂.ne'
    obtain ⟨C, hC⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
      (real_ne_neg_nat_of_pos hc) 1
    refine (integrable_inv_one_add_sq.const_mul
      (max C 0 * Real.Gamma (c / 2) ^ r₁ * Real.Gamma c ^ k)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_pow, norm_pow, pow_succ]
    have h1 : ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖ ^ r₁ ≤ Real.Gamma (c / 2) ^ r₁ :=
      pow_le_pow_left₀ (norm_nonneg _) (hG1 t) r₁
    have h2 : ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ^ k ≤ Real.Gamma c ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (hG2 t) k
    have h3 : ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ max C 0 * (1 + t ^ 2)⁻¹ := by
      have hle := hC t
      simp only [pow_one] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2)‖ ^ r₁ *
          (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ^ k *
            ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖)
        ≤ Real.Gamma (c / 2) ^ r₁ * (Real.Gamma c ^ k * (max C 0 * (1 + t ^ 2)⁻¹)) := by
          gcongr
      _ = max C 0 * Real.Gamma (c / 2) ^ r₁ * Real.Gamma c ^ k * (1 + t ^ 2)⁻¹ := by ring

/-- The vertical-line integrand defining $\tilde{Z}_{r_1, r_2}(x)$ is integrable on $\mathbb{R}$
whenever $r_1 + r_2 > 0$, $x > 0$, and $c > 0$. -/
theorem integrable_koshliakovZ_vertical {r₁ r₂ : ℕ} (hr : 0 < r₁ + r₂) {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c) :
    Integrable (fun t : ℝ ↦
      Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂ *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) := by
  have hint := integrable_Gamma_half_pow_mul_Gamma_pow hr hc
  have hcont_pow : Continuous (fun t : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) := by
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hlin : Continuous (fun t : ℝ ↦ -((c : ℂ) + (t : ℂ) * I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
    exact continuous_iff_continuousAt.mpr fun t ↦
      ((differentiableAt_id.const_cpow (Or.inl hx0)).continuousAt).comp hlin.continuousAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂ *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) volume :=
    hint.aestronglyMeasurable.mul hcont_pow.aestronglyMeasurable
  refine (hint.norm.mul_const (x ^ (-c))).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- Uniform power decay of Koshliakov's integral in `x > 0`: for any `r₁ + r₂ > 0` and abscissa
`c > 0`, there is a constant `C > 0` independent of `x` such that
`‖koshliakovZ r₁ r₂ (x : ℂ) c‖ ≤ C * x ^ (-c)` for all `x > 0`. -/
theorem exists_norm_koshliakovZ_le {r₁ r₂ : ℕ} (hr : 0 < r₁ + r₂) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖koshliakovZ r₁ r₂ (x : ℂ) c‖ ≤ C * x ^ (-c) := by
  have hint := integrable_Gamma_half_pow_mul_Gamma_pow hr hc
  let I₀ : ℝ := ∫ t : ℝ, ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
    Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨(1 / (2 * Real.pi)) * I₀ + 1, by positivity, fun x hx ↦ ?_⟩
  rw [koshliakovZ_def, verticalLineIntegral_def, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hnorm_int : ‖∫ t : ℝ, Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂ *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))‖ ≤ I₀ * x ^ (-c) := by
    calc ‖∫ t : ℝ, Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
            Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂ *
            (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))‖
        ≤ ∫ t : ℝ, ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
            Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂ *
            (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
            Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂‖ * x ^ (-c) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
          simp
      _ = I₀ * x ^ (-c) := integral_mul_const _ _
  have h1 : (1 / (2 * Real.pi)) * ‖∫ t : ℝ, Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ r₂ *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))‖ ≤
      (1 / (2 * Real.pi)) * (I₀ * x ^ (-c)) :=
    mul_le_mul_of_nonneg_left hnorm_int (by positivity)
  have hxpow : 0 < x ^ (-c) := Real.rpow_pos_of_pos hx (-c)
  nlinarith

private lemma rpow_mul_exp_neg_le_div_one_add_sq (M : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 1 ≤ y →
      y ^ M * Real.exp (-α * y) ≤ K / (1 + y ^ 2) := by
  let N : ℕ := Nat.ceil M + 2
  refine ⟨2 * (N ! : ℝ) / α ^ N, by positivity, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hMN : M + 2 ≤ (N : ℝ) := by
    have : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    dsimp only [N]
    push_cast
    linarith
  have h1 : y ^ M * (1 + y ^ 2) ≤ 2 * y ^ N := by
    have hsq : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
    calc y ^ M * (1 + y ^ 2) ≤ y ^ M * (2 * y ^ 2) := by gcongr
      _ = 2 * (y ^ M * y ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = 2 * y ^ (M + 2) := by rw [← Real.rpow_add hy_pos]
      _ ≤ 2 * y ^ (N : ℝ) := by gcongr
      _ = 2 * y ^ N := by rw [Real.rpow_natCast]
  have h2 : y ^ N * Real.exp (-α * y) ≤ (N ! : ℝ) / α ^ N := by
    have hexp := Real.pow_div_factorial_le_exp (α * y) (mul_nonneg hα.le hy_pos.le) N
    rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (N ! : ℝ))] at hexp
    rw [le_div_iff₀ (pow_pos hα N)]
    have hmul : y ^ N * Real.exp (-α * y) * α ^ N = α ^ N * y ^ N * Real.exp (-α * y) := by ring
    rw [hmul]
    calc α ^ N * y ^ N * Real.exp (-α * y)
        ≤ Real.exp (α * y) * (N ! : ℝ) * Real.exp (-α * y) := by
          exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = (N ! : ℝ) * (Real.exp (α * y) * Real.exp (-α * y)) := by ring
      _ = (N ! : ℝ) := by
          rw [← Real.exp_add, show α * y + -α * y = 0 by ring, Real.exp_zero, mul_one]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
  calc y ^ M * Real.exp (-α * y) * (1 + y ^ 2)
      = (y ^ M * (1 + y ^ 2)) * Real.exp (-α * y) := by ring
    _ ≤ (2 * y ^ N) * Real.exp (-α * y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * (y ^ N * Real.exp (-α * y)) := by ring
    _ ≤ 2 * ((N ! : ℝ) / α ^ N) := by gcongr
    _ = 2 * (N ! : ℝ) / α ^ N := by ring

private lemma koshliakovZ_indep_abscissa_of_lt {r₁ r₂ : ℕ} (hr : 0 < r₁ + r₂)
    {x c₁ c₂ : ℝ} (hx : 0 < x) (hc₁ : 0 < c₁) (h12 : c₁ < c₂) :
    koshliakovZ r₁ r₂ (x : ℂ) c₁ = koshliakovZ r₁ r₂ (x : ℂ) c₂ := by
  let f : ℂ → ℂ := fun s ↦ Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * (x : ℂ) ^ (-s)
  have hf_diff : DifferentiableOn ℂ f {s : ℂ | c₁ - c₁ / 2 < s.re ∧ s.re < c₂ + c₁ / 2} := by
    intro s hs
    have hs_re : 0 < s.re := by linarith [hs.1]
    have hs2_re : 0 < (s / 2).re := by simp; linarith
    have hG1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) s :=
      (Complex.differentiableAt_Gamma (s / 2) (ne_neg_nat_of_re_pos hs2_re)).comp s
        (differentiableAt_id.div_const 2)
    have hG2 : DifferentiableAt ℂ Complex.Gamma s :=
      Complex.differentiableAt_Gamma s (ne_neg_nat_of_re_pos hs_re)
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (-w)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    exact (((hG1.pow r₁).mul (hG2.pow r₂)).mul hpow).differentiableWithinAt
  obtain ⟨_, C₁, _, hC₁, hstrip1⟩ := Complex.exists_vertical_strip_Gamma_bounds (c₁ / 2) (c₂ / 2)
  obtain ⟨_, C₂, _, hC₂, hstrip2⟩ := Complex.exists_vertical_strip_Gamma_bounds c₁ c₂
  let M₁ : ℝ := max 0 (c₂ / 2 - 1 / 2)
  let M₂ : ℝ := max 0 (c₂ - 1 / 2)
  let M : ℝ := (r₁ : ℝ) * M₁ + (r₂ : ℝ) * M₂
  obtain ⟨K, hK, hKbound⟩ :=
    rpow_mul_exp_neg_le_div_one_add_sq M (by positivity : 0 < Real.pi / 4)
  let Bx : ℝ := max (x ^ (-c₁)) (x ^ (-c₂))
  have hBx_pos : 0 < Bx := lt_of_lt_of_le (Real.rpow_pos_of_pos hx (-c₁)) (le_max_left _ _)
  have hdecay : ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Icc c₁ c₂ → T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2) := by
    refine ⟨C₁ ^ r₁ * C₂ ^ r₂ * K * Bx, 2, by positivity, by norm_num, fun σ t hσ ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := by linarith
    have ht2 : 1 ≤ |t / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hσ2 : σ / 2 ∈ Icc (c₁ / 2) (c₂ / 2) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hb1 : ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2)‖ ≤
        C₁ * |t| ^ M₁ * Real.exp (-(Real.pi / 4) * |t|) := by
      have harg : ((σ : ℂ) + (t : ℂ) * I) / 2 = ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg]
      have hle := (hstrip1 (σ / 2) hσ2 (t / 2) ht2).2
      have habs : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs] at hle
      have hrp1 : (|t| / 2) ^ (σ / 2 - 1 / 2) ≤ (|t| / 2) ^ M₁ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (le_trans (by linarith [hσ.2]) (le_max_right 0 _))
      have hrp2 : (|t| / 2) ^ M₁ ≤ |t| ^ M₁ :=
        Real.rpow_le_rpow (by positivity) (by linarith) (le_max_left 0 _)
      have hexp_eq : -Real.pi * (|t| / 2) / 2 = -(Real.pi / 4) * |t| := by ring
      rw [hexp_eq] at hle
      calc ‖Complex.Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖
          ≤ C₁ * (|t| / 2) ^ (σ / 2 - 1 / 2) * Real.exp (-(Real.pi / 4) * |t|) := hle
        _ ≤ C₁ * |t| ^ M₁ * Real.exp (-(Real.pi / 4) * |t|) := by
          gcongr
          exact hrp1.trans hrp2
    have hb2 : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C₂ * |t| ^ M₂ * Real.exp (-(Real.pi / 4) * |t|) := by
      have hle := (hstrip2 σ hσ t ht1).2
      have hrp : |t| ^ (σ - 1 / 2) ≤ |t| ^ M₂ :=
        Real.rpow_le_rpow_of_exponent_le ht1 (le_trans (by linarith [hσ.2]) (le_max_right 0 _))
      have hexp : Real.exp (-Real.pi * |t| / 2) ≤ Real.exp (-(Real.pi / 4) * |t|) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
      calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ C₂ * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := hle
        _ ≤ C₂ * |t| ^ M₂ * Real.exp (-(Real.pi / 4) * |t|) := by gcongr
    have hpow_x : ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ Bx := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1])).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hσ.2])).trans
          (le_max_right _ _)
    have hprod : ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) ^ r₂‖ ≤
        C₁ ^ r₁ * C₂ ^ r₂ * (|t| ^ M * Real.exp (-(Real.pi / 4) * |t|)) := by
      rw [norm_mul, norm_pow, norm_pow]
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) hb1 r₁
      have hp2 := pow_le_pow_left₀ (norm_nonneg _) hb2 r₂
      have ht_pos : 0 < |t| := by linarith
      have hrp_comb : (|t| ^ M₁) ^ r₁ * (|t| ^ M₂) ^ r₂ = |t| ^ M := by
        rw [← Real.rpow_natCast (|t| ^ M₁), ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_natCast (|t| ^ M₂), ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_add ht_pos]
        congr 1
        dsimp only [M]
        ring
      have hexp_comb : Real.exp (-(Real.pi / 4) * |t|) ^ r₁ *
            Real.exp (-(Real.pi / 4) * |t|) ^ r₂ ≤ Real.exp (-(Real.pi / 4) * |t|) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hr_ge : (1 : ℝ) ≤ (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hr
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.pi / 4 by positivity) (abs_nonneg t)]
      calc ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2)‖ ^ r₁ *
            ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ^ r₂
          ≤ (C₁ * |t| ^ M₁ * Real.exp (-(Real.pi / 4) * |t|)) ^ r₁ *
            (C₂ * |t| ^ M₂ * Real.exp (-(Real.pi / 4) * |t|)) ^ r₂ := by gcongr
        _ = C₁ ^ r₁ * C₂ ^ r₂ * ((|t| ^ M₁) ^ r₁ * (|t| ^ M₂) ^ r₂) *
            (Real.exp (-(Real.pi / 4) * |t|) ^ r₁ * Real.exp (-(Real.pi / 4) * |t|) ^ r₂) := by
          ring
        _ = C₁ ^ r₁ * C₂ ^ r₂ * |t| ^ M *
            (Real.exp (-(Real.pi / 4) * |t|) ^ r₁ * Real.exp (-(Real.pi / 4) * |t|) ^ r₂) := by
          rw [hrp_comb]
        _ ≤ C₁ ^ r₁ * C₂ ^ r₂ * |t| ^ M * Real.exp (-(Real.pi / 4) * |t|) := by
          gcongr
        _ = C₁ ^ r₁ * C₂ ^ r₂ * (|t| ^ M * Real.exp (-(Real.pi / 4) * |t|)) := by ring
    have hK_le : |t| ^ M * Real.exp (-(Real.pi / 4) * |t|) ≤ K / (1 + t ^ 2) := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      simpa [hsq] using hKbound |t| ht1
    dsimp only [f]
    rw [norm_mul]
    calc ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
            Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) ^ r₂‖ *
          ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖
        ≤ (C₁ ^ r₁ * C₂ ^ r₂ * (|t| ^ M * Real.exp (-(Real.pi / 4) * |t|))) * Bx := by gcongr
      _ ≤ (C₁ ^ r₁ * C₂ ^ r₂ * (K / (1 + t ^ 2))) * Bx := by gcongr
      _ = C₁ ^ r₁ * C₂ ^ r₂ * K * Bx / (1 + t ^ 2) := by ring
  have hshift := (vertical_contour_shift_holomorphic (half_pos hc₁) h12 hf_diff hdecay).2.2
  rw [koshliakovZ_def, koshliakovZ_def]
  exact hshift.symm

/-- Abscissa invariance of Koshliakov's integral: for $r_1 + r_2 > 0$, $x > 0$, and any
$c_1, c_2 > 0$, the vertical contour integral $\tilde{Z}_{r_1, r_2}(x)$ is independent of the
contour abscissa. -/
theorem koshliakovZ_indep_abscissa {r₁ r₂ : ℕ} (hr : 0 < r₁ + r₂) {x c₁ c₂ : ℝ}
    (hx : 0 < x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    koshliakovZ r₁ r₂ (x : ℂ) c₁ = koshliakovZ r₁ r₂ (x : ℂ) c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact koshliakovZ_indep_abscissa_of_lt hr hx hc₁ hlt
  · rfl
  · exact (koshliakovZ_indep_abscissa_of_lt hr hx hc₂ hgt).symm

/-! ### 2. Exponential Specialization $\tilde{Z}_{1, 0}(x) = 2 e^{-x^2}$ -/

/-- Exponential specialization of Koshliakov's integral: $\tilde{Z}_{1, 0}(x) = 2 e^{-x^2}$ for
$x > 0$ and $c > 0$. -/
theorem koshliakovZ_one_zero_eq_exp {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    koshliakovZ 1 0 (x : ℂ) c = ((2 * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
  rw [koshliakovZ_zero_right 1 hx c]
  simp only [List.replicate_one]
  rw [← Complex.ofReal_pow, steenFunction_singleton_zero (sq_pos_of_pos hx) (half_pos hc)]
  push_cast
  ring

/-! ### 3. Mellin Transform of $K_\nu$ and the Steen–Bessel Formula -/

private lemma besselK_isBigO_exp_neg_atTop (ν : ℝ) :
    (fun v : ℝ ↦ (Real.besselK ν v : ℂ)) =O[atTop] (fun v : ℝ ↦ Real.exp (-1 * v)) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp 1 * Real.besselK ν 1) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
  have hv_pos : 0 < v := by linarith
  have hK_pos : 0 < Real.besselK ν v := Real.besselK_pos ν hv_pos
  have hle : Real.besselK ν v ≤ Real.exp (1 - v) * Real.besselK ν 1 := by
    rw [Real.besselK_def, Real.besselK_def, ← integral_const_mul]
    refine setIntegral_mono (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν hv_pos)
      ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν one_pos).const_mul _) fun t ↦ ?_
    have hcosh : 1 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    have hcosh_nn : 0 ≤ Real.cosh (ν * t) := (Real.cosh_pos _).le
    have hexp_le : Real.exp (-v * Real.cosh t) ≤
        Real.exp (1 - v) * Real.exp (-1 * Real.cosh t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc Real.exp (-v * Real.cosh t) * Real.cosh (ν * t)
        ≤ (Real.exp (1 - v) * Real.exp (-1 * Real.cosh t)) * Real.cosh (ν * t) :=
          mul_le_mul_of_nonneg_right hexp_le hcosh_nn
      _ = Real.exp (1 - v) * (Real.exp (-1 * Real.cosh t) * Real.cosh (ν * t)) := by ring
  rw [Complex.norm_real, Real.norm_of_nonneg hK_pos.le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.besselK ν v ≤ Real.exp (1 - v) * Real.besselK ν 1 := hle
    _ = Real.exp 1 * Real.besselK ν 1 * Real.exp (-1 * v) := by
      rw [show (1 - v : ℝ) = 1 + (-1 * v) by ring, Real.exp_add]
      ring

private lemma besselK_isBigO_rpow_nhdsGT (ν : ℝ) {β : ℝ} (hβ : |ν| < β) :
    (fun v : ℝ ↦ (Real.besselK ν v : ℂ)) =O[𝓝[>] 0] (fun v : ℝ ↦ v ^ (-β)) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (abs_nonneg ν) hβ
  let L : ℝ := (2 : ℝ) ^ (β - 1) * Real.Gamma β
  have htend := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hβ_pos
  have hev_le : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ^ β * Real.besselK β v ≤ L + 1 :=
    (htend.eventually (gt_mem_nhds (lt_add_one L))).mono fun _ hv ↦ hv.le
  refine Asymptotics.IsBigO.of_bound (L + 1) ?_
  filter_upwards [self_mem_nhdsWithin, hev_le] with v hv hbound
  have hv_pos : 0 < v := hv
  have hK_pos : 0 < Real.besselK ν v := Real.besselK_pos ν hv_pos
  have hK_abs : Real.besselK ν v = Real.besselK |ν| v := by
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · rw [abs_of_neg hν, Real.besselK_neg_left]
  have hK_mono : Real.besselK ν v ≤ Real.besselK β v := by
    rw [hK_abs]
    exact Real.besselK_mono_left hv_pos (abs_nonneg ν) hβ.le
  have hrpow_pos : 0 < v ^ (-β) := Real.rpow_pos_of_pos hv_pos (-β)
  rw [Complex.norm_real, Real.norm_of_nonneg hK_pos.le, Real.norm_of_nonneg hrpow_pos.le]
  calc Real.besselK ν v ≤ Real.besselK β v := hK_mono
    _ = (v ^ β * Real.besselK β v) * v ^ (-β) := by
      rw [mul_assoc, mul_comm (Real.besselK β v), ← mul_assoc, ← Real.rpow_add hv_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (L + 1) * v ^ (-β) := mul_le_mul_of_nonneg_right hbound hrpow_pos.le

private lemma mellinConvergent_besselK (ν : ℝ) {z : ℂ} (hz : |ν| < z.re) :
    MellinConvergent (fun v : ℝ ↦ (Real.besselK ν v : ℂ)) z := by
  have hloc : LocallyIntegrableOn (fun v : ℝ ↦ (Real.besselK ν v : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Real.contDiffOn_besselK_Ioi ν).continuousOn).locallyIntegrableOn measurableSet_Ioi
  exact mellinConvergent_of_isBigO_rpow_exp one_pos hloc (besselK_isBigO_exp_neg_atTop ν)
    (besselK_isBigO_rpow_nhdsGT ν (β := (|ν| + z.re) / 2) (by linarith)) (by linarith)

private lemma mellin_besselK_eq (ν : ℝ) {z : ℂ} (hz : |ν| < z.re) :
    mellin (fun v : ℝ ↦ (Real.besselK ν v : ℂ)) z =
      (2 : ℂ) ^ (z - 2) * Complex.Gamma ((z - (ν : ℂ)) / 2) *
        Complex.Gamma ((z + (ν : ℂ)) / 2) := by
  let U : Set ℂ := {w : ℂ | |ν| < w.re}
  let F : ℂ → ℂ := mellin (fun v : ℝ ↦ (Real.besselK ν v : ℂ))
  let G : ℂ → ℂ := fun w ↦
    (2 : ℂ) ^ (w - 2) * Complex.Gamma ((w - (ν : ℂ)) / 2) * Complex.Gamma ((w + (ν : ℂ)) / 2)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [U, mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hw₁ hw₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hw₂
    · have h1 : a * |ν| < a * w₁.re := mul_lt_mul_of_pos_left hw₁ ha_pos
      have h2 : b * |ν| ≤ b * w₂.re := mul_le_mul_of_nonneg_left hw₂.le hb
      have h3 : (a + b) * |ν| < a * w₁.re + b * w₂.re := by linarith
      rwa [hab, one_mul] at h3
  have hloc : LocallyIntegrableOn (fun v : ℝ ↦ (Real.besselK ν v : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Real.contDiffOn_besselK_Ioi ν).continuousOn).locallyIntegrableOn measurableSet_Ioi
  have hF_an : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have hw_gt : |ν| < w.re := hw
    exact (mellin_differentiableAt_of_isBigO_rpow_exp one_pos hloc
      (besselK_isBigO_exp_neg_atTop ν)
      (besselK_isBigO_rpow_nhdsGT ν (β := (|ν| + w.re) / 2) (by linarith))
      (by linarith)).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have hw_gt : |ν| < w.re := hw
    have hre1 : 0 < ((w - (ν : ℂ)) / 2).re := by
      simp only [div_ofNat_re, sub_re, ofReal_re]
      linarith [le_abs_self ν]
    have hre2 : 0 < ((w + (ν : ℂ)) / 2).re := by
      simp only [div_ofNat_re, add_re, ofReal_re]
      linarith [neg_le_abs ν]
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ (2 : ℂ) ^ (u - 2)) w :=
      (differentiableAt_id.sub (differentiableAt_const 2)).const_cpow (Or.inl (by norm_num))
    have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((u - (ν : ℂ)) / 2)) w :=
      (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hre1)).comp w
        ((differentiableAt_id.sub (differentiableAt_const _)).div_const 2)
    have h3 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((u + (ν : ℂ)) / 2)) w :=
      (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hre2)).comp w
        ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  have hreal (t : ℝ) (ht : |ν| < t) : F (t : ℂ) = G (t : ℂ) := by
    dsimp only [F, G, mellin]
    have hcongr : ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((t : ℂ) - 1) • (Real.besselK ν v : ℂ) =
        ∫ v in Ioi (0 : ℝ), ((v ^ (t - 1) * Real.besselK ν v : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hv),
        Complex.ofReal_sub, Complex.ofReal_one]
    have hofR : ∫ v in Ioi (0 : ℝ), ((v ^ (t - 1) * Real.besselK ν v : ℝ) : ℂ) =
        ((∫ v in Ioi (0 : ℝ), v ^ (t - 1) * Real.besselK ν v : ℝ) : ℂ) := integral_ofReal
    rw [hcongr, hofR, Real.integral_rpow_mul_besselK ht]
    push_cast
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal]
    push_cast
    rfl
  let w₀ : ℂ := ((|ν| + 1 : ℝ) : ℂ)
  have hw₀ : w₀ ∈ U := by simp [U, w₀]
  let seq : ℕ → ℂ := fun n ↦ ((|ν| + 1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝 w₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal_tend : Tendsto (fun n : ℕ ↦ |ν| + 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (|ν| + 1)) := by
      simpa using tendsto_const_nhds.add hinv
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_tend
  have hmem_cl : w₀ ∈ closure ({w : ℂ | F w = G w} \ {w₀}) := by
    refine mem_closure_of_tendsto hseq_tend (Eventually.of_forall fun n ↦ ⟨?_, ?_⟩)
    · have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      exact hreal (|ν| + 1 + ((n : ℝ) + 1)⁻¹) (by linarith)
    · intro h
      have hre := congrArg Complex.re h
      simp only [seq, w₀, ofReal_re] at hre
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  exact hF_an.eqOn_of_preconnected_of_mem_closure hG_an hU_conv.isPreconnected hw₀ hmem_cl hz

/-- The two-parameter Steen–Bessel evaluation:
$V(x \mid a, b) = 2 x^{(a + b) / 2} K_{a - b}(2 \sqrt{x})$ for $x > 0$ and $c > \max(-a, -b)$. -/
theorem steenFunction_pair_eq_besselK {a b x c : ℝ} (hx : 0 < x) (hc : max (-a) (-b) < c) :
    steenFunction (x : ℂ) [(a : ℂ), (b : ℂ)] c =
      ((2 * x ^ ((a + b) / 2) * Real.besselK (a - b) (2 * Real.sqrt x) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun u ↦
    ((2 * u ^ ((a + b) / 2) * Real.besselK (a - b) (2 * Real.sqrt u) : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun u ↦
    (2 : ℂ) • ((u : ℂ) ^ (((a + b) / 2 : ℝ) : ℂ) •
      (Real.besselK (a - b) (2 * u ^ (1 / 2 : ℝ)) : ℂ))
  have hfeq : EqOn f f' (Ioi 0) := by
    intro u hu
    have hu_pos : 0 < u := hu
    dsimp only [f, f']
    rw [Real.sqrt_eq_rpow, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_cpow hu_pos.le]
    push_cast
    ring
  have hmellin_eq (s : ℂ) (hs : max (-a) (-b) < s.re) :
      mellin f s = Complex.Gamma (s + (a : ℂ)) * Complex.Gamma (s + (b : ℂ)) := by
    have hcongr : mellin f s = mellin f' s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [hfeq hu]
    rw [hcongr]
    have hstep1 : mellin f' s =
        (2 : ℂ) * (2 : ℂ) * (2 : ℂ) ^ (-(2 * s + (a : ℂ) + (b : ℂ))) *
          mellin (fun v : ℝ ↦ (Real.besselK (a - b) v : ℂ)) (2 * s + (a : ℂ) + (b : ℂ)) := by
      dsimp only [f']
      rw [mellin_const_smul, mellin_cpow_smul]
      have harg : (s + (((a + b) / 2 : ℝ) : ℂ)) / ((1 / 2 : ℝ) : ℂ) =
          2 * s + (a : ℂ) + (b : ℂ) := by
        push_cast
        ring
      have hrp := mellin_comp_rpow (fun t : ℝ ↦ (Real.besselK (a - b) (2 * t) : ℂ))
        (s + (((a + b) / 2 : ℝ) : ℂ)) (1 / 2 : ℝ)
      rw [hrp, harg, mellin_comp_mul_left (f := fun v : ℝ ↦ (Real.besselK (a - b) v : ℂ)) _
        (by norm_num : (0 : ℝ) < 2)]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, inv_inv, Complex.real_smul]
      simp only [smul_eq_mul, Complex.ofReal_ofNat]
      ring
    rw [hstep1]
    have habs : |a - b| < (2 * s + (a : ℂ) + (b : ℂ)).re := by
      rw [add_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re, ofReal_re,
        abs_lt]
      have h1 : -a < s.re := lt_of_le_of_lt (le_max_left _ _) hs
      have h2 : -b < s.re := lt_of_le_of_lt (le_max_right _ _) hs
      constructor <;> linarith
    rw [mellin_besselK_eq (a - b) habs]
    have h2pow : (2 : ℂ) * (2 : ℂ) * (2 : ℂ) ^ (-(2 * s + (a : ℂ) + (b : ℂ))) *
        (2 : ℂ) ^ (2 * s + (a : ℂ) + (b : ℂ) - 2) = 1 := by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have h4 : (2 : ℂ) * (2 : ℂ) = (2 : ℂ) ^ (2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; ring
      rw [h4, mul_assoc, ← Complex.cpow_add _ _ h2ne, ← Complex.cpow_add _ _ h2ne]
      have hexp : (2 : ℂ) + (-(2 * s + (a : ℂ) + (b : ℂ)) +
          (2 * s + (a : ℂ) + (b : ℂ) - 2)) = 0 := by ring
      rw [hexp, Complex.cpow_zero]
    have hG1 : (2 * s + (a : ℂ) + (b : ℂ) - ((a - b : ℝ) : ℂ)) / 2 = s + (b : ℂ) := by
      push_cast; ring
    have hG2 : (2 * s + (a : ℂ) + (b : ℂ) + ((a - b : ℝ) : ℂ)) / 2 = s + (a : ℂ) := by
      push_cast; ring
    rw [hG1, hG2]
    calc (2 : ℂ) * (2 : ℂ) * (2 : ℂ) ^ (-(2 * s + (a : ℂ) + (b : ℂ))) *
          ((2 : ℂ) ^ (2 * s + (a : ℂ) + (b : ℂ) - 2) *
            Complex.Gamma (s + (b : ℂ)) * Complex.Gamma (s + (a : ℂ)))
        = ((2 : ℂ) * (2 : ℂ) * (2 : ℂ) ^ (-(2 * s + (a : ℂ) + (b : ℂ))) *
            (2 : ℂ) ^ (2 * s + (a : ℂ) + (b : ℂ) - 2)) *
          (Complex.Gamma (s + (a : ℂ)) * Complex.Gamma (s + (b : ℂ))) := by ring
      _ = Complex.Gamma (s + (a : ℂ)) * Complex.Gamma (s + (b : ℂ)) := by rw [h2pow, one_mul]
  have hmc : MellinConvergent f (c : ℂ) := by
    have hiff : MellinConvergent f (c : ℂ) ↔ MellinConvergent f' (c : ℂ) :=
      integrableOn_congr_fun (fun u hu ↦ by rw [hfeq hu]) measurableSet_Ioi
    rw [hiff]
    dsimp only [f']
    refine MellinConvergent.const_smul ?_ (2 : ℂ)
    rw [MellinConvergent.cpow_smul]
    rw [MellinConvergent.comp_rpow (f := fun t : ℝ ↦ (Real.besselK (a - b) (2 * t) : ℂ))
      (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [MellinConvergent.comp_mul_left (f := fun v : ℝ ↦ (Real.besselK (a - b) v : ℂ))
      (by norm_num : (0 : ℝ) < 2)]
    refine mellinConvergent_besselK (a - b) ?_
    have hre : (((c : ℂ) + (((a + b) / 2 : ℝ) : ℂ)) / ((1 / 2 : ℝ) : ℂ)).re =
        2 * c + a + b := by
      have harg : ((c : ℂ) + (((a + b) / 2 : ℝ) : ℂ)) / ((1 / 2 : ℝ) : ℂ) =
          ((2 * c + a + b : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, ofReal_re]
    rw [hre, abs_lt]
    have h1 : -a < c := lt_of_le_of_lt (le_max_left _ _) hc
    have h2 : -b < c := lt_of_le_of_lt (le_max_right _ _) hc
    constructor <;> linarith
  have hvi : VerticalIntegrable (mellin f) c := by
    have hca : 0 < c + a := by linarith [le_max_left (-a) (-b)]
    have hcb : 0 < c + b := by linarith [le_max_right (-a) (-b)]
    have hfun : (fun t : ℝ ↦ mellin f ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ Complex.Gamma (((c + a : ℝ) : ℂ) + (t : ℂ) * I) *
          Complex.Gamma (((c + b : ℝ) : ℂ) + (t : ℂ) * I) := by
      funext t
      rw [hmellin_eq _ (by simpa using hc)]
      congr 2 <;> (push_cast; ring)
    rw [VerticalIntegrable, hfun]
    have hcont : Continuous (fun t : ℝ ↦
        Complex.Gamma (((c + a : ℝ) : ℂ) + (t : ℂ) * I) *
          Complex.Gamma (((c + b : ℝ) : ℂ) + (t : ℂ) * I)) :=
      (continuous_Gamma_vertical hca).mul (continuous_Gamma_vertical hcb)
    obtain ⟨C, hC⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
      (real_ne_neg_nat_of_pos hca) 1
    refine (integrable_inv_one_add_sq.const_mul
      (max C 0 * Real.Gamma (c + b))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.Gamma (((c + a : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        max C 0 * (1 + t ^ 2)⁻¹ := by
      have hle := hC t
      simp only [pow_one] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : ‖Complex.Gamma (((c + b : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.Gamma (c + b) := by
      have hre : (((c + b : ℝ) : ℂ) + (t : ℂ) * I).re = c + b := by simp
      have hle := Complex.norm_Gamma_le_Gamma_re (s := ((c + b : ℝ) : ℂ) + (t : ℂ) * I)
        (by rw [hre]; exact hcb)
      rwa [hre] at hle
    calc ‖Complex.Gamma (((c + a : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖Complex.Gamma (((c + b : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ (max C 0 * (1 + t ^ 2)⁻¹) * Real.Gamma (c + b) := by gcongr
      _ = max C 0 * Real.Gamma (c + b) * (1 + t ^ 2)⁻¹ := by ring
  have hcont_x : ContinuousAt f x := by
    have hK_at : ContinuousAt (Real.besselK (a - b)) (2 * Real.sqrt x) :=
      ((Real.contDiffOn_besselK_Ioi (a - b)).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (by positivity : (0 : ℝ) < 2 * Real.sqrt x)))
    have h1 : ContinuousAt (fun u : ℝ ↦ 2 * u ^ ((a + b) / 2)) x :=
      continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hx.ne'))
    have h2 : ContinuousAt (fun u : ℝ ↦ Real.besselK (a - b) (2 * Real.sqrt u)) x :=
      hK_at.comp (f := fun u : ℝ ↦ 2 * Real.sqrt u)
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
    exact Complex.continuous_ofReal.continuousAt.comp (h1.mul h2)
  have hinv := mellinInv_mellin_eq c f hx hmc hvi hcont_x
  change steenFunction (x : ℂ) [(a : ℂ), (b : ℂ)] c = f x
  rw [← hinv, steenFunction_def, verticalLineIntegral_def, mellinInv, Complex.real_smul]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hmellin_eq _ (by simpa using hc), mul_comm]

/-! ### 4. Modified Bessel Specialization $\tilde{Z}_{2, 0}(x) = 4 K_0(2 x)$ -/

/-- Modified Bessel specialization of Koshliakov's integral: $\tilde{Z}_{2, 0}(x) = 4 K_0(2 x)$ for
$x > 0$ and $c > 0$. -/
theorem koshliakovZ_two_zero_eq_besselK {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    koshliakovZ 2 0 (x : ℂ) c = ((4 * Real.besselK 0 (2 * x) : ℝ) : ℂ) := by
  rw [koshliakovZ_zero_right 2 hx c]
  have hrep : List.replicate 2 (0 : ℂ) = [((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by simp
  rw [hrep, ← Complex.ofReal_pow,
    steenFunction_pair_eq_besselK (sq_pos_of_pos hx) (by simpa using half_pos hc)]
  simp only [add_zero, zero_div, Real.rpow_zero, mul_one, sub_zero, Real.sqrt_sq hx.le]
  push_cast
  ring

end Papers.arxiv_2610_21800
