module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2603_28235.BesselCutoff

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fresnel Bounds and High- and Transition-Momentum Estimates for Lemma 1 (Steps 2–3)

Formalizes the Fresnel integral bounds, improper oscillatory Fresnel evaluation (Eq. (55)),
shared auxiliary inequalities, and Steps 2–3 of Lemma 1 from Section 4.3
(`35-eng.tex` lines 688–696 and 758–810) of A. V. Ivanov and I. V. Korenev,
*Quasi-local probability averaging in the context of cutoff regularization*
(`arXiv:2603.28235v1`), under standard Lean axioms.

## Main declarations

* `abs_fresnelC_sub_half_le`, `abs_fresnelS_sub_half_le`, `abs_fresnelC_le`, `abs_fresnelS_le`:
  global boundedness and `O(r⁻¹)` large-argument decay of the Fresnel integrals `C(r)` and `S(r)`.
* `intervalIntegral_rpow_neg_half_mul_cos_add_eq`, `tendsto_integral_rpow_neg_half_mul_cos_add`:
  finite and improper oscillatory Fresnel evaluation `∫_{α/2}^∞ s^(-1/2) cos(c s + φ) ds`
  (Eq. (55)).
* `half_le_kappa2D_of_large`, `abs_pow_two_mul_add_two_sub_le_of_ibp`: shared lower bound on
  `κ_α` and polynomial difference bound reused in Steps 4–5.
* `lemma_1_step2`, `lemma_1_step3`: asymptotic bounds for `θ_{j,1}^α` (high-momentum region
  `t ∈ (1, ∞)`) and `θ_{j,2}^α` (transition region `t ∈ [1/2, 1]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Fresnel integral bounds and improper oscillatory formula (Eq. (55)) -/

private lemma sqrt_pi_div_two_gt_one : (1 : ℝ) < √(Real.pi / 2) := by
  rw [Real.lt_sqrt zero_le_one, one_pow]; linarith [Real.pi_gt_three]

private lemma sqrt_pi_div_two_mul_sqrt_two_div_pi :
    √(Real.pi / 2) * √(2 / Real.pi) = 1 := by
  rw [← Real.sqrt_mul (by positivity),
    show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

private lemma norm_fresnelTail_le {a : ℝ} (ha : 1 ≤ a) :
    ‖(Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)‖ ≤ 1 / a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
  let w : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
  have hw : ‖w‖ = 1 / (2 * a) := by
    dsimp [w]
    rw [norm_div, norm_neg,
      show Complex.I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have ha3 : 2 * a ≤ 2 * a ^ 3 := by nlinarith [sq_nonneg (a - 1)]
  have hdiv3 : 1 / (2 * a ^ 3) ≤ 1 / (2 * a) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) ha3
  have htri := norm_sub_norm_le z w
  rw [hw] at htri
  linarith [htri, Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha0,
    show 1 / (2 * a) + 1 / (2 * a) = 1 / a by ring]

/-- Large-argument decay `|C(r) - 1 / 2| ≤ 1 / r` for `r ≥ 1`. -/
theorem abs_fresnelC_sub_half_le {r : ℝ} (hr : 1 ≤ r) : |Real.fresnelC r - 1 / 2| ≤ 1 / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hsq_gt := sqrt_pi_div_two_gt_one
  set a : ℝ := r * √(Real.pi / 2)
  have ha1 : 1 ≤ a := by dsimp [a]; nlinarith
  have har : a * √(2 / Real.pi) = r := by
    dsimp [a]; rw [mul_assoc, sqrt_pi_div_two_mul_sqrt_two_div_pi, mul_one]
  let z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
  have htail : √(Real.pi / 2) * |Real.fresnelC r - 1 / 2| ≤ 1 / a := by
    rw [← abs_sub_comm, ← abs_of_pos (zero_lt_one.trans hsq_gt), ← abs_mul,
      ← har, ← Real.fresnelCosTail_def, show Real.fresnelCosTail a = z.re by simp [z]]
    exact (Complex.abs_re_le_norm z).trans (norm_fresnelTail_le ha1)
  calc |Real.fresnelC r - 1 / 2|
      ≤ 1 * |Real.fresnelC r - 1 / 2| := (one_mul _).symm.le
    _ ≤ √(Real.pi / 2) * |Real.fresnelC r - 1 / 2| :=
        mul_le_mul_of_nonneg_right hsq_gt.le (abs_nonneg _)
    _ ≤ 1 / a := htail
    _ ≤ 1 / r := div_le_div_of_nonneg_left zero_le_one hr0 (by dsimp [a]; nlinarith)

/-- Large-argument decay `|S(r) - 1 / 2| ≤ 1 / r` for `r ≥ 1`. -/
theorem abs_fresnelS_sub_half_le {r : ℝ} (hr : 1 ≤ r) : |Real.fresnelS r - 1 / 2| ≤ 1 / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hsq_gt := sqrt_pi_div_two_gt_one
  set a : ℝ := r * √(Real.pi / 2)
  have ha1 : 1 ≤ a := by dsimp [a]; nlinarith
  have har : a * √(2 / Real.pi) = r := by
    dsimp [a]; rw [mul_assoc, sqrt_pi_div_two_mul_sqrt_two_div_pi, mul_one]
  let z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
  have htail : √(Real.pi / 2) * |Real.fresnelS r - 1 / 2| ≤ 1 / a := by
    rw [← abs_sub_comm, ← abs_of_pos (zero_lt_one.trans hsq_gt), ← abs_mul,
      ← har, ← Real.fresnelSinTail_def, show Real.fresnelSinTail a = z.im by simp [z]]
    exact (Complex.abs_im_le_norm z).trans (norm_fresnelTail_le ha1)
  calc |Real.fresnelS r - 1 / 2|
      ≤ 1 * |Real.fresnelS r - 1 / 2| := (one_mul _).symm.le
    _ ≤ √(Real.pi / 2) * |Real.fresnelS r - 1 / 2| :=
        mul_le_mul_of_nonneg_right hsq_gt.le (abs_nonneg _)
    _ ≤ 1 / a := htail
    _ ≤ 1 / r := div_le_div_of_nonneg_left zero_le_one hr0 (by dsimp [a]; nlinarith)

/-- Global uniform bound `|C(r)| ≤ 3 / 2` for every `r : ℝ`. -/
theorem abs_fresnelC_le (r : ℝ) : |Real.fresnelC r| ≤ 3 / 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → |Real.fresnelC x| ≤ 3 / 2 := fun x hx ↦ by
    rcases le_or_gt 1 x with hx1 | hx1
    · have h1 := (abs_fresnelC_sub_half_le hx1).trans (div_le_self zero_le_one hx1)
      linarith [abs_sub_abs_le_abs_sub (Real.fresnelC x) (1 / 2),
        show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    · rw [Real.fresnelC_def]
      refine ((intervalIntegral.abs_integral_le_integral_abs hx).trans
        ((intervalIntegral.integral_mono_on hx
          ((by fun_prop : Continuous fun t : ℝ ↦
              |Real.cos (Real.pi / 2 * t ^ 2)|).intervalIntegrable 0 x)
          (intervalIntegrable_const (c := (1 : ℝ))) fun t _ ↦ Real.abs_cos_le_one _).trans_eq
          (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]))).trans
        (by linarith)
  rcases le_or_gt 0 r with hr | hr
  · exact hnonneg r hr
  · rw [show r = -(-r) by ring, Real.fresnelC_neg, abs_neg]; exact hnonneg (-r) (by linarith)

/-- Global uniform bound `|S(r)| ≤ 3 / 2` for every `r : ℝ`. -/
theorem abs_fresnelS_le (r : ℝ) : |Real.fresnelS r| ≤ 3 / 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → |Real.fresnelS x| ≤ 3 / 2 := fun x hx ↦ by
    rcases le_or_gt 1 x with hx1 | hx1
    · have h1 := (abs_fresnelS_sub_half_le hx1).trans (div_le_self zero_le_one hx1)
      linarith [abs_sub_abs_le_abs_sub (Real.fresnelS x) (1 / 2),
        show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    · rw [Real.fresnelS_def]
      refine ((intervalIntegral.abs_integral_le_integral_abs hx).trans
        ((intervalIntegral.integral_mono_on hx
          ((by fun_prop : Continuous fun t : ℝ ↦
              |Real.sin (Real.pi / 2 * t ^ 2)|).intervalIntegrable 0 x)
          (intervalIntegrable_const (c := (1 : ℝ))) fun t _ ↦ Real.abs_sin_le_one _).trans_eq
          (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]))).trans
        (by linarith)
  rcases le_or_gt 0 r with hr | hr
  · exact hnonneg r hr
  · rw [show r = -(-r) by ring, Real.fresnelS_neg, abs_neg]; exact hnonneg (-r) (by linarith)

/-- Finite oscillatory Fresnel integral formula for `∫_{α/2}^R s^(-1/2) cos(c s + φ) ds`
(`c > 0`, `α > 0`, `α / 2 ≤ R`). -/
theorem intervalIntegral_rpow_neg_half_mul_cos_add_eq {c α R : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hR : α / 2 ≤ R) (φ : ℝ) :
    ∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ) =
      √(2 * Real.pi / c) *
        (Real.cos φ *
            (Real.fresnelC (√(2 * R * c / Real.pi)) - Real.fresnelC (√(α * c / Real.pi))) -
          Real.sin φ *
            (Real.fresnelS (√(2 * R * c / Real.pi)) - Real.fresnelS (√(α * c / Real.pi)))) := by
  set β : ℝ := c / Real.pi
  have hβ : 0 < β := div_pos hc Real.pi_pos
  let F : ℝ → ℝ := fun s ↦ √(2 / β) *
    (Real.cos φ * Real.fresnelC (√(2 * β * s)) - Real.sin φ * Real.fresnelS (√(2 * β * s)))
  have hderiv : ∀ s ∈ uIcc (α / 2) R,
      HasDerivAt F (s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ)) s := fun s hs ↦ by
    rw [uIcc_of_le hR] at hs
    have hs0 : 0 < s := (half_pos hα).trans_le hs.1
    have h2βs : 0 < 2 * β * s := by positivity
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * β * x) (2 * β) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * β)
    have hsq : HasDerivAt (fun x : ℝ ↦ √(2 * β * x)) (β / √(2 * β * s)) s := by
      refine ((Real.hasDerivAt_sqrt h2βs.ne').comp s hlin).congr_deriv ?_; ring
    have hC := (Real.hasDerivAt_fresnelC (√(2 * β * s))).comp s hsq
    have hS := (Real.hasDerivAt_fresnelS (√(2 * β * s))).comp s hsq
    refine (((hC.const_mul (Real.cos φ)).sub (hS.const_mul (Real.sin φ))).const_mul
      (√(2 / β))).congr_deriv ?_
    have harg : Real.pi / 2 * (√(2 * β * s)) ^ 2 = c * s := by
      rw [Real.sq_sqrt h2βs.le]; dsimp [β]; field_simp [Real.pi_ne_zero]
    rw [harg, Real.cos_add, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr hs0).ne']
    rw [Real.sq_sqrt hβ.le]
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ)) volume (α / 2) R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact (continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α / 2) R) ↦
      Or.inl ((half_pos hα).trans_le hs.1).ne').mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, β]
  have heq0 : 2 * (c / Real.pi) * (α / 2) = α * c / Real.pi := by
    field_simp [Real.pi_ne_zero]
  have heq1 : 2 * (c / Real.pi) * R = 2 * R * c / Real.pi := by ring
  have heqβ : 2 / (c / Real.pi) = 2 * Real.pi / c := by field_simp [Real.pi_ne_zero, hc.ne']
  rw [heq0, heq1, heqβ]; ring

/-- Improper oscillatory Fresnel evaluation (Eq. (55) for `φ = π / 4` and general phase
`φ`): `lim_{R → ∞} ∫_{α/2}^R s^(-1/2) cos(c s + φ) ds` in terms of `C` and `S`. -/
theorem tendsto_integral_rpow_neg_half_mul_cos_add {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (φ : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ)) atTop
      (𝓝 (√(2 * Real.pi / c) *
        (Real.cos φ * (1 / 2 - Real.fresnelC (√(α * c / Real.pi))) -
          Real.sin φ * (1 / 2 - Real.fresnelS (√(α * c / Real.pi)))))) := by
  have hscale : Tendsto (fun R : ℝ ↦ √(2 * R * c / Real.pi)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max 0 (B ^ 2 * Real.pi / (2 * c)) + 1, fun R hR ↦ by
      have hR1 : B ^ 2 * Real.pi / (2 * c) < R := by
        linarith [le_max_right (0 : ℝ) (B ^ 2 * Real.pi / (2 * c))]
      have hB2 : B ^ 2 ≤ 2 * R * c / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; have := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mp hR1
        linarith
      exact (le_abs_self B).trans (Real.abs_le_sqrt hB2)⟩
  have hlim : Tendsto (fun R : ℝ ↦ √(2 * Real.pi / c) *
      (Real.cos φ *
          (Real.fresnelC (√(2 * R * c / Real.pi)) - Real.fresnelC (√(α * c / Real.pi))) -
        Real.sin φ *
          (Real.fresnelS (√(2 * R * c / Real.pi)) - Real.fresnelS (√(α * c / Real.pi)))))
      atTop (𝓝 (√(2 * Real.pi / c) *
        (Real.cos φ * (1 / 2 - Real.fresnelC (√(α * c / Real.pi))) -
          Real.sin φ * (1 / 2 - Real.fresnelS (√(α * c / Real.pi)))))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul
          ((Real.tendsto_fresnelC_atTop.comp hscale).sub tendsto_const_nhds)).sub
        (tendsto_const_nhds.mul
          ((Real.tendsto_fresnelS_atTop.comp hscale).sub tendsto_const_nhds)))
  exact hlim.congr' ((eventually_ge_atTop (α / 2)).mono fun R hR ↦
    (intervalIntegral_rpow_neg_half_mul_cos_add_eq hc hα hR φ).symm)

/-! ### 2. Shared auxiliary bounds for Steps 2–5 -/

/-- For sufficiently large `α`, the two-dimensional normalization `κ_α = 1 - J_0(α / 2)`
satisfies `1 / 2 ≤ κ_α` and `κ_α⁻¹ ≤ 2`. -/
theorem half_le_kappa2D_of_large :
    ∃ N₀ > (1 : ℝ), ∀ α > N₀, (1 / 2 : ℝ) ≤ kappa2D α ∧ (kappa2D α)⁻¹ ≤ 2 := by
  obtain ⟨N₁, _, _, _, hH⟩ := exists_besselJ_asymptotic_zero_one
  refine ⟨max (2 * N₁) 8, by linarith [le_max_right (2 * N₁) 8], fun α hα ↦ ?_⟩
  have hN₁_lt : N₁ < α / 2 := by linarith [le_max_left (2 * N₁) 8]
  have h8_lt : 8 < α := by linarith [le_max_right (2 * N₁) 8]
  have hJ0 : |Real.besselJ 0 (α / 2)| ≤ 1 / 2 := by
    refine (hH (α / 2) hN₁_lt).1.trans ?_
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_eq_one_div]
    have hsq2 : (2 : ℝ) ≤ √(α / 2) :=
      (Real.le_sqrt zero_le_two (by positivity)).mpr (by linarith)
    exact one_div_le_one_div_of_le two_pos hsq2
  have hκ_ge : (1 / 2 : ℝ) ≤ kappa2D α := by
    rw [kappa2D_def]; linarith [(abs_le.mp hJ0).2]
  exact ⟨hκ_ge, (inv_le_comm₀ (by positivity) two_pos).mpr (by linarith)⟩

private lemma integral_abs_siTail_le {M : ℝ} (hM : 1 ≤ M) :
    ∫ u in (0 : ℝ)..M, |siTail u| ≤ (Real.pi + 2) + 2 * Real.log M := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_siTail.abs.intervalIntegrable 0 1)
    (continuous_siTail.abs.intervalIntegrable 1 M)]
  have h1 : ∫ u in (0 : ℝ)..1, |siTail u| ≤ Real.pi + 2 :=
    (intervalIntegral.integral_mono_on zero_le_one (continuous_siTail.abs.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := Real.pi + 2)) fun u _ ↦ abs_siTail_le u).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul])
  have h2 : ∫ u in (1 : ℝ)..M, |siTail u| ≤ 2 * Real.log M := by
    have hinv : IntervalIntegrable (fun u : ℝ ↦ 2 * u⁻¹) volume 1 M :=
      (ContinuousOn.const_mul (continuousOn_inv₀.mono fun u hu ↦ by
        rw [uIcc_of_le hM] at hu; exact (zero_lt_one.trans_le hu.1).ne') 2).intervalIntegrable
    refine (intervalIntegral.integral_mono_on hM (continuous_siTail.abs.intervalIntegrable 1 M)
      hinv fun u hu ↦ ?_).trans_eq ?_
    · exact (abs_siTail_le_two_div (zero_lt_one.trans_le hu.1)).trans_eq (div_eq_mul_inv 2 u)
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
        div_one]
  linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  calc Real.log x = Real.log (√x ^ 2) := by rw [Real.sq_sqrt hx.le]
    _ = 2 * Real.log (√x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (√x - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    _ ≤ 2 * √x := by linarith

private lemma abs_pow_two_mul_add_two_sub_le_of_zero {j : ℕ} (hj : 1 ≤ j)
    {κ u V : ℝ} (hκ_lo : 1 / 2 ≤ κ) (hV : |κ * u| ≤ V) :
    |u ^ (2 * j + 2) - u ^ (2 * j)| ≤
      2 ^ (2 * j + 2) * V ^ (2 * j - 1) * (V + 2) ^ 2 * |κ * u| := by
  have hκ0 : 0 < κ := by linarith
  have hκ_inv : κ⁻¹ ≤ 2 := (inv_le_comm₀ hκ0 two_pos).mpr (by linarith)
  have hu_le : |u| ≤ 2 * V := by
    rw [show u = κ⁻¹ * (κ * u) by field_simp [hκ0.ne'], abs_mul, abs_of_pos (inv_pos.mpr hκ0)]
    exact mul_le_mul hκ_inv hV (abs_nonneg _) zero_le_two
  have h2j : 2 * j = (2 * j - 1) + 1 := by omega
  have hfac : |u ^ (2 * j + 2) - u ^ (2 * j)| =
      |u| ^ (2 * j - 1) * |u| * (|u + 1| * |u - 1|) := by
    rw [show u ^ (2 * j + 2) - u ^ (2 * j) = u ^ (2 * j) * (u + 1) * (u - 1) by ring]
    conv_lhs => rw [h2j]
    rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_pow]
    simp only [mul_assoc]
  have hu1 : |u + 1| ≤ 2 * (V + 2) := (abs_add_le u 1).trans (by rw [abs_one]; linarith)
  have hu2 : |u - 1| ≤ 2 * (V + 2) := (abs_sub u 1).trans (by rw [abs_one]; linarith)
  have hprod12 : |u + 1| * |u - 1| ≤ 4 * (V + 2) ^ 2 := by
    nlinarith [abs_nonneg (u + 1), abs_nonneg (u - 1), abs_nonneg (κ * u)]
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  have hpow2 : (2 : ℝ) ^ (2 * j - 1) * 4 * 2 = 2 ^ (2 * j + 2) := by
    have : 2 * j + 2 = (2 * j - 1) + 3 := by omega
    rw [this, pow_add]; ring
  calc |u ^ (2 * j + 2) - u ^ (2 * j)|
      = |u| ^ (2 * j - 1) * |u| * (|u + 1| * |u - 1|) := hfac
    _ ≤ (2 * V) ^ (2 * j - 1) * (2 * |κ * u|) * (4 * (V + 2) ^ 2) := by
        have hku : |u| ≤ 2 * |κ * u| := by
          have heq : |u| = κ⁻¹ * |κ * u| := by
            conv_lhs => rw [show u = κ⁻¹ * (κ * u) by field_simp [hκ0.ne']]
            rw [abs_mul, abs_of_pos (inv_pos.mpr hκ0)]
          rw [heq]
          exact mul_le_mul_of_nonneg_right hκ_inv (abs_nonneg (κ * u))
        gcongr
    _ = ((2 : ℝ) ^ (2 * j - 1) * 4 * 2) * V ^ (2 * j - 1) * (V + 2) ^ 2 * |κ * u| := by
        rw [mul_pow]; ring
    _ = 2 ^ (2 * j + 2) * V ^ (2 * j - 1) * (V + 2) ^ 2 * |κ * u| := by rw [hpow2]

private lemma abs_pow_two_mul_add_two_sub_le_of_one
    {j : ℕ} {κ u V : ℝ} (hκ_lo : 1 / 2 ≤ κ) (hV : |1 - κ * u| ≤ V) :
    |u ^ (2 * j + 2) - u ^ (2 * j)| ≤
      2 ^ (2 * j + 2) * (V + 1) ^ (2 * j) * (V + 3) * (|1 - κ * u| + |1 - κ|) := by
  have hκ0 : 0 < κ := by linarith
  have hκ_inv : κ⁻¹ ≤ 2 := (inv_le_comm₀ hκ0 two_pos).mpr (by linarith)
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  have hku_le : |κ * u| ≤ V + 1 := by
    have hsub := abs_sub_abs_le_abs_sub (κ * u) 1
    rw [abs_one, abs_sub_comm] at hsub
    linarith [hsub, hV]
  have hu_le : |u| ≤ 2 * (V + 1) := by
    rw [show u = κ⁻¹ * (κ * u) by field_simp [hκ0.ne'], abs_mul, abs_of_pos (inv_pos.mpr hκ0)]
    exact mul_le_mul hκ_inv hku_le (abs_nonneg _) zero_le_two
  have hdiff : |u - 1| ≤ 2 * (|1 - κ * u| + |1 - κ|) := by
    have heq : |u - 1| = κ⁻¹ * |(1 - κ * u) - (1 - κ)| := by
      conv_lhs =>
        rw [show u - 1 = (-κ⁻¹) * ((1 - κ * u) - (1 - κ)) by field_simp [hκ0.ne']; ring]
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hκ0)]
    rw [heq]
    exact mul_le_mul hκ_inv (abs_sub _ _) (abs_nonneg _) zero_le_two
  have hu1 : |u + 1| ≤ 2 * (V + 3) := (abs_add_le u 1).trans (by rw [abs_one]; linarith)
  have hpow2 : (2 : ℝ) ^ (2 * j) * 2 * 2 = 2 ^ (2 * j + 2) := by rw [pow_add]; ring
  calc |u ^ (2 * j + 2) - u ^ (2 * j)|
      = |u| ^ (2 * j) * |u + 1| * |u - 1| := by
        rw [show u ^ (2 * j + 2) - u ^ (2 * j) = u ^ (2 * j) * (u + 1) * (u - 1) by ring,
          abs_mul, abs_mul, abs_pow]
    _ ≤ (2 * (V + 1)) ^ (2 * j) * (2 * (V + 3)) * (2 * (|1 - κ * u| + |1 - κ|)) := by gcongr
    _ = ((2 : ℝ) ^ (2 * j) * 2 * 2) * (V + 1) ^ (2 * j) * (V + 3) * (|1 - κ * u| + |1 - κ|) := by
        rw [mul_pow]; ring
    _ = 2 ^ (2 * j + 2) * (V + 1) ^ (2 * j) * (V + 3) * (|1 - κ * u| + |1 - κ|) := by rw [hpow2]

/-- Polynomial difference bound tailored to integration by parts: if `1 / 2 ≤ κ` and
`|1 - κ * u| ≤ V`, then
`|u^(2j + 2) - u^(2j)| ≤ 2^(2j + 2) (V + 1)^(2j) (V + 3) |(1 - κ u) - (1 - κ)|`. -/
theorem abs_pow_two_mul_add_two_sub_le_of_ibp
    {j : ℕ} {κ u V : ℝ} (hκ_lo : 1 / 2 ≤ κ) (hV : |1 - κ * u| ≤ V) :
    |u ^ (2 * j + 2) - u ^ (2 * j)| ≤
      2 ^ (2 * j + 2) * (V + 1) ^ (2 * j) * (V + 3) * |(1 - κ * u) - (1 - κ)| := by
  have hκ0 : 0 < κ := by linarith
  have hκ_inv : κ⁻¹ ≤ 2 := (inv_le_comm₀ hκ0 two_pos).mpr (by linarith)
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  have hku_le : |κ * u| ≤ V + 1 := by
    have hsub := abs_sub_abs_le_abs_sub (κ * u) 1
    rw [abs_one, abs_sub_comm] at hsub
    linarith [hsub, hV]
  have hu_le : |u| ≤ 2 * (V + 1) := by
    rw [show u = κ⁻¹ * (κ * u) by field_simp [hκ0.ne'], abs_mul, abs_of_pos (inv_pos.mpr hκ0)]
    exact mul_le_mul hκ_inv hku_le (abs_nonneg _) zero_le_two
  have hdiff : |u - 1| ≤ 2 * |(1 - κ * u) - (1 - κ)| := by
    have heq : |u - 1| = κ⁻¹ * |(1 - κ * u) - (1 - κ)| := by
      conv_lhs =>
        rw [show u - 1 = (-κ⁻¹) * ((1 - κ * u) - (1 - κ)) by field_simp [hκ0.ne']; ring]
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hκ0)]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hκ_inv (abs_nonneg _)
  have hu1 : |u + 1| ≤ 2 * (V + 3) := (abs_add_le u 1).trans (by rw [abs_one]; linarith)
  have hpow2 : (2 : ℝ) ^ (2 * j) * 2 * 2 = 2 ^ (2 * j + 2) := by rw [pow_add]; ring
  calc |u ^ (2 * j + 2) - u ^ (2 * j)|
      = |u| ^ (2 * j) * |u + 1| * |u - 1| := by
        rw [show u ^ (2 * j + 2) - u ^ (2 * j) = u ^ (2 * j) * (u + 1) * (u - 1) by ring,
          abs_mul, abs_mul, abs_pow]
    _ ≤ (2 * (V + 1)) ^ (2 * j) * (2 * (V + 3)) * (2 * |(1 - κ * u) - (1 - κ)|) := by gcongr
    _ = ((2 : ℝ) ^ (2 * j) * 2 * 2) * (V + 1) ^ (2 * j) * (V + 3) *
          |(1 - κ * u) - (1 - κ)| := by rw [mul_pow]; ring
    _ = 2 ^ (2 * j + 2) * (V + 1) ^ (2 * j) * (V + 3) * |(1 - κ * u) - (1 - κ)| := by rw [hpow2]

/-! ### 3. Step 2: high-momentum region `t ∈ (1, ∞)` -/

/-- **Step 2 of Lemma 1**: `|θ_{j,1}^α| ≤ Θ₁ ln(α) / α` for sufficiently large `α > N`. -/
theorem lemma_1_step2 {j : ℕ} (hj : 1 ≤ j) :
    ∃ N > (1 : ℝ), ∃ Θ₁ > (0 : ℝ), ∀ α > N, |theta2DPart1 j α| ≤ Θ₁ * Real.log α / α := by
  obtain ⟨N₀, _, hκ_bd⟩ := half_le_kappa2D_of_large
  obtain ⟨N₁, _, C, hC, V₁, hV₁, hstep1⟩ := lemma_1_step1
  set N : ℝ := max (max N₀ N₁) 4
  have hN : 1 < N := by linarith [le_max_right (max N₀ N₁) 4]
  set K₁ : ℝ := 2 ^ (2 * j + 2) * V₁ ^ (2 * j - 1) * (V₁ + 2) ^ 2 * Real.pi⁻¹
  set Θ₁ : ℝ := 2 * Real.pi * K₁ * (2 * Real.pi * C + (2 * Real.pi + 24) + 8)
  refine ⟨N, hN, Θ₁, by positivity, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans (hN.trans hα)
  have hα4 : 4 < α := by linarith [le_max_right (max N₀ N₁) 4]
  have hlog1 : 1 ≤ Real.log α := by
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) (he4.trans hα4.le)
  obtain ⟨hκ_lo, _⟩ := hκ_bd α (lt_of_le_of_lt ((le_max_left N₀ N₁).trans (le_max_left _ 4)) hα)
  have hα_N₁ : N₁ < α := lt_of_le_of_lt ((le_max_right N₀ N₁).trans (le_max_left _ 4)) hα
  let g : ℝ → ℝ := fun t ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))
  have hg_int : IntegrableOn g (Ioi (1 : ℝ)) volume :=
    (integrableOn_theta2D_integrand hj hα0).mono_set (Ioi_subset_Ioi zero_le_one)
  let dom : ℝ → ℝ := fun t ↦ K₁ * (t ^ (-(3 / 2 : ℝ)) *
    (Real.pi * C / α + |siTail (α * (t - 1) / 2)| + |Real.cosineIntegral (α * (1 + t) / 2)|))
  have hpt : ∀ t ∈ Ioi (1 : ℝ), |g t| ≤ dom t := fun t (ht : 1 < t) ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht
    obtain ⟨h1, h2⟩ := hstep1 α hα_N₁ t (by linarith)
    rw [upsilonHatInf_of_one_lt ht] at h1 h2
    rw [zero_sub, abs_neg, abs_sub_comm 1 t, abs_of_pos (by linarith : 0 < t - 1)] at h1
    rw [zero_sub, abs_neg] at h2
    dsimp only [g, dom]
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    have hfac := abs_pow_two_mul_add_two_sub_le_of_zero hj hκ_lo h2
    have htr : t⁻¹ * (Real.pi * √t)⁻¹ = Real.pi⁻¹ * t ^ (-(3 / 2 : ℝ)) := by
      rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add ht0,
        Real.rpow_neg_one, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      field_simp [Real.pi_ne_zero, ht0.ne', (Real.sqrt_pos.mpr ht0).ne']
    calc t⁻¹ * |upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)|
        ≤ t⁻¹ * (2 ^ (2 * j + 2) * V₁ ^ (2 * j - 1) * (V₁ + 2) ^ 2 *
            |kappa2D α * upsilonHat α t|) :=
          mul_le_mul_of_nonneg_left hfac (inv_nonneg.mpr ht0.le)
      _ ≤ t⁻¹ * (2 ^ (2 * j + 2) * V₁ ^ (2 * j - 1) * (V₁ + 2) ^ 2 *
            ((Real.pi * √t)⁻¹ * (Real.pi * C / α + |siTail (α * (t - 1) / 2)| +
              |Real.cosineIntegral (α * (1 + t) / 2)|))) := by gcongr
      _ = 2 ^ (2 * j + 2) * V₁ ^ (2 * j - 1) * (V₁ + 2) ^ 2 * (t⁻¹ * (Real.pi * √t)⁻¹) *
            (Real.pi * C / α + |siTail (α * (t - 1) / 2)| +
              |Real.cosineIntegral (α * (1 + t) / 2)|) := by ring
      _ = K₁ * (t ^ (-(3 / 2 : ℝ)) *
            (Real.pi * C / α + |siTail (α * (t - 1) / 2)| +
              |Real.cosineIntegral (α * (1 + t) / 2)|)) := by
          rw [htr]; dsimp [K₁]; ring
  have hr32_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hr32_val : ∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  have hsi_13_le : ∫ t in (1 : ℝ)..3, |siTail (α * (t - 1) / 2)| ≤
      (2 * Real.pi + 8) * Real.log α / α := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := 1) (b := 3)
      (fun u : ℝ ↦ |siTail u|) (half_pos hα0).ne' (-(α / 2))
    simp only [smul_eq_mul] at hcomp
    have heq : ∫ t in (1 : ℝ)..3, |siTail (α * (t - 1) / 2)| =
        (2 / α) * ∫ u in (0 : ℝ)..α, |siTail u| := by
      have harg : (fun t : ℝ ↦ |siTail (α * (t - 1) / 2)|) =
          fun t : ℝ ↦ |siTail ((α / 2) * t + -(α / 2))| :=
        funext fun t ↦ congrArg (fun x ↦ |siTail x|) (by ring)
      rw [harg, hcomp, show α / 2 * 1 + -(α / 2) = 0 by ring,
        show α / 2 * 3 + -(α / 2) = α by ring]; field_simp [hα0.ne']
    rw [heq]
    calc (2 / α) * ∫ u in (0 : ℝ)..α, |siTail u|
        ≤ (2 / α) * ((Real.pi + 2) + 2 * Real.log α) := by
          gcongr; exact integral_abs_siTail_le (by linarith)
      _ ≤ (2 / α) * ((Real.pi + 2) * Real.log α + 2 * Real.log α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [Real.pi_pos, hlog1]
      _ = (2 * Real.pi + 8) * Real.log α / α := by ring
  have hsi_3inf_bd : ∀ t ∈ Ioi (3 : ℝ),
      t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)| ≤ (8 / α) * t ^ (-(3 / 2 : ℝ)) := by
    intro t (ht : 3 < t)
    have ht0 : 0 < t := by linarith
    have harg_pos : 0 < α * (t - 1) / 2 := mul_pos (mul_pos hα0 (by linarith)) (by norm_num)
    have hsi_le : |siTail (α * (t - 1) / 2)| ≤ 8 / α := by
      refine (abs_siTail_le_two_div harg_pos).trans ?_
      rw [div_le_div_iff₀ harg_pos hα0]; nlinarith
    exact (mul_le_mul_of_nonneg_left hsi_le (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)
  have hci_bd : ∀ t ∈ Ioi (1 : ℝ),
      t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)| ≤
        (4 / α) * t ^ (-(3 / 2 : ℝ)) := by
    intro t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have harg_ge : 2 ≤ α * (1 + t) / 2 := by nlinarith
    have hci_le : |Real.cosineIntegral (α * (1 + t) / 2)| ≤ 4 / α := by
      refine (abs_cosineIntegral_le_two_div harg_ge).trans ?_
      rw [div_le_div_iff₀ (by linarith) hα0]; nlinarith
    exact (mul_le_mul_of_nonneg_left hci_le (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)
  have hsi_cont : ContinuousOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|) (Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
      Or.inl (mem_Ioi.mp ht).ne').mul (continuous_siTail.abs.comp (by fun_prop)).continuousOn
  have hsi_13_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|) volume 1 3 :=
    (hsi_cont.mono fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; exact zero_lt_one.trans_le ht.1).intervalIntegrable
  have hsi_3inf_int : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|) (Ioi (3 : ℝ)) volume :=
    (hr32_int.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 3)) |>.const_mul (8 / α)).mono'
      ((hsi_cont.mono (Ioi_subset_Ioi zero_le_three)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
          (abs_nonneg _))]
        exact hsi_3inf_bd t ht)
  have hsi_int : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|) (Ioi (1 : ℝ)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 3)]
    exact hsi_13_int.1.union hsi_3inf_int
  have hci_comp_cont : ContinuousOn (fun t : ℝ ↦ |Real.cosineIntegral (α * (1 + t) / 2)|)
      (Ioi (0 : ℝ)) :=
    (Real.continuousOn_cosineIntegral_Ioi.comp (by fun_prop : Continuous fun t : ℝ ↦
      α * (1 + t) / 2).continuousOn fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
        show (0 : ℝ) < α * (1 + t) / 2 from
          mul_pos (mul_pos hα0 (by linarith [mem_Ioi.mp ht])) (by norm_num)).abs
  have hci_cont : ContinuousOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|) (Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
      Or.inl (mem_Ioi.mp ht).ne').mul hci_comp_cont
  have hci_int : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|)
      (Ioi (1 : ℝ)) volume :=
    (hr32_int.const_mul (4 / α)).mono'
      ((hci_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
          (abs_nonneg _))]
        exact hci_bd t ht)
  have hdom_int : IntegrableOn dom (Ioi (1 : ℝ)) volume := by
    have hrew : dom = fun t : ℝ ↦ K₁ * ((Real.pi * C / α) * t ^ (-(3 / 2 : ℝ)) +
        t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)| +
        t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|) :=
      funext fun t ↦ by dsimp [dom]; ring
    rw [hrew]
    exact (((hr32_int.const_mul (Real.pi * C / α)).add hsi_int).add hci_int).const_mul K₁
  have hsi_total : ∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)| ≤
      (2 * Real.pi + 24) * Real.log α / α := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 3),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hsi_13_int.1 hsi_3inf_int,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    have h13 : ∫ t in (1 : ℝ)..3, t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)| ≤
        (2 * Real.pi + 8) * Real.log α / α := by
      refine (intervalIntegral.integral_mono_on (by norm_num) hsi_13_int
        ((continuous_siTail.abs.comp (by fun_prop)).intervalIntegrable 1 3) fun t ht ↦ ?_).trans
        hsi_13_le
      have hr1 : t ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.1 (by norm_num)
      calc t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|
          ≤ 1 * |siTail (α * (t - 1) / 2)| := by gcongr
        _ = |siTail (α * (t - 1) / 2)| := one_mul _
    have h3i : ∫ t in Ioi (3 : ℝ), t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)| ≤
        16 * Real.log α / α := by
      have hmono := setIntegral_mono_on hsi_3inf_int
        (hr32_int.mono_set (Ioi_subset_Ioi (by norm_num)) |>.const_mul (8 / α))
        measurableSet_Ioi hsi_3inf_bd
      rw [integral_const_mul] at hmono
      have hsub : ∫ t in Ioi (3 : ℝ), t ^ (-(3 / 2 : ℝ)) ≤ 2 := by
        calc ∫ t in Ioi (3 : ℝ), t ^ (-(3 / 2 : ℝ))
            ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) :=
              setIntegral_mono_set hr32_int
                ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦
                  Real.rpow_nonneg (zero_lt_one.trans ht).le _)
                (ae_of_all _ fun t ht ↦ Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 3) ht)
          _ = 2 := hr32_val
      calc ∫ t in Ioi (3 : ℝ), t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|
          ≤ (8 / α) * 2 := hmono.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ = 16 * 1 / α := by ring
        _ ≤ 16 * Real.log α / α := by gcongr
    linarith [show (2 * Real.pi + 8) * Real.log α / α + 16 * Real.log α / α =
      (2 * Real.pi + 24) * Real.log α / α by ring]
  have hci_total : ∫ t in Ioi (1 : ℝ),
      t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)| ≤ 8 * Real.log α / α := by
    have hmono := setIntegral_mono_on hci_int
      (hr32_int.const_mul (4 / α)) measurableSet_Ioi hci_bd
    rw [integral_const_mul, hr32_val] at hmono
    calc ∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|
        ≤ 8 * 1 / α := hmono.trans_eq (by ring)
      _ ≤ 8 * Real.log α / α := by gcongr
  rw [theta2DPart1_def, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have h1 := ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans
    (setIntegral_mono_on hg_int.norm hdom_int measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hpt t ht)
  have hdom_eval : ∫ t in Ioi (1 : ℝ), dom t =
      K₁ * ((Real.pi * C / α) * 2 +
        (∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|) +
        (∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|)) := by
    have hrew : dom = fun t : ℝ ↦ K₁ * ((Real.pi * C / α) * t ^ (-(3 / 2 : ℝ)) +
        t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)| +
        t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|) :=
      funext fun t ↦ by dsimp [dom]; ring
    conv_lhs => rw [hrew]
    rw [integral_const_mul]
    congr 1
    have hadd1 := integral_add ((hr32_int.const_mul (Real.pi * C / α)).add hsi_int) hci_int
    have hadd2 := integral_add (hr32_int.const_mul (Real.pi * C / α)) hsi_int
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, hr32_val]
  rw [hdom_eval] at h1
  have hpiC : (Real.pi * C / α) * 2 ≤ (2 * Real.pi * C) * Real.log α / α := by
    calc (Real.pi * C / α) * 2 = (2 * Real.pi * C) * 1 / α := by ring
      _ ≤ (2 * Real.pi * C) * Real.log α / α := by gcongr
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  dsimp [Θ₁]
  calc 2 * Real.pi * (K₁ * ((Real.pi * C / α) * 2 +
            (∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) * |siTail (α * (t - 1) / 2)|) +
            (∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) * |Real.cosineIntegral (α * (1 + t) / 2)|)))
      ≤ 2 * Real.pi * (K₁ * ((2 * Real.pi * C) * Real.log α / α +
            (2 * Real.pi + 24) * Real.log α / α + 8 * Real.log α / α)) := by gcongr
    _ = 2 * Real.pi * K₁ * (2 * Real.pi * C + (2 * Real.pi + 24) + 8) * Real.log α / α := by ring

/-! ### 4. Step 3: transition region `t ∈ [1/2, 1]` -/

/-- **Step 3 of Lemma 1**: `|θ_{j,2}^α| ≤ Θ₂ / √α` for sufficiently large `α > N`. -/
theorem lemma_1_step3 {j : ℕ} (hj : 1 ≤ j) :
    ∃ N > (1 : ℝ), ∃ Θ₂ > (0 : ℝ), ∀ α > N, |theta2DPart2 j α| ≤ Θ₂ / √α := by
  obtain ⟨N₀, _, hκ_bd⟩ := half_le_kappa2D_of_large
  obtain ⟨N₁, _, C, hC, V₁, hV₁, hstep1⟩ := lemma_1_step1
  obtain ⟨N₂, _, _, _, hH⟩ := exists_besselJ_asymptotic_zero_one
  set N : ℝ := max (max N₀ N₁) (max (2 * N₂) 4)
  have hN : 1 < N := by
    linarith [le_max_right (2 * N₂) 4, le_max_right (max N₀ N₁) (max (2 * N₂) 4)]
  set K₂ : ℝ := 2 * (2 ^ (2 * j + 2) * (V₁ + 1) ^ (2 * j) * (V₁ + 3))
  set B₂ : ℝ := (Real.pi * √(1 / 2))⁻¹
  set Θ₂ : ℝ := 2 * Real.pi * K₂ * (B₂ * (Real.pi * C + (2 * Real.pi + 12) + 4) + √2)
  refine ⟨N, hN, Θ₂, by positivity, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans (hN.trans hα)
  have hα4 : 4 < α := by
    linarith [le_max_right (2 * N₂) 4, le_max_right (max N₀ N₁) (max (2 * N₂) 4)]
  have hsq_ge1 : (1 : ℝ) ≤ √α := Real.one_le_sqrt.mpr (by linarith)
  have hinv_le : 1 / α ≤ 1 / √α :=
    div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hα0)
      (Real.sqrt_le_iff.mpr ⟨hα0.le, by nlinarith⟩)
  have hlog_div : Real.log α / α ≤ 2 / √α := by
    calc Real.log α / α ≤ (2 * √α) / α :=
          div_le_div_of_nonneg_right (log_le_two_mul_sqrt hα0) hα0.le
      _ = (2 * √α) / (√α * √α) := by rw [Real.mul_self_sqrt hα0.le]
      _ = 2 / √α := by field_simp [(Real.sqrt_pos.mpr hα0).ne']
  obtain ⟨hκ_lo, _⟩ := hκ_bd α
    (lt_of_le_of_lt ((le_max_left N₀ N₁).trans (le_max_left _ _)) hα)
  have hα_N₁ : N₁ < α := lt_of_le_of_lt ((le_max_right N₀ N₁).trans (le_max_left _ _)) hα
  have hα_N₂ : N₂ < α / 2 := by
    linarith [le_max_left (2 * N₂) 4, le_max_right (max N₀ N₁) (max (2 * N₂) 4)]
  have h1κ_le : |1 - kappa2D α| ≤ √2 / √α := by
    have hsub : 1 - kappa2D α = Real.besselJ 0 (α / 2) := by rw [kappa2D_def]; ring
    rw [hsub]
    refine (hH (α / 2) hα_N₂).1.trans_eq ?_
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), inv_div]
  let g : ℝ → ℝ := fun t ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))
  have hg_int : IntervalIntegrable g volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mpr
      ((integrableOn_theta2D_integrand hj hα0).mono_set
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
  let dom : ℝ → ℝ := fun t ↦ K₂ * (B₂ * (Real.pi * C / α + |siTail (α * (1 - t) / 2)| +
    |Real.cosineIntegral (α * (1 + t) / 2)|) + √2 / √α)
  have hci_i : IntervalIntegrable
      (fun t : ℝ ↦ |Real.cosineIntegral (α * (1 + t) / 2)|) volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact (Real.continuousOn_cosineIntegral_Ioi.comp
      (by fun_prop : Continuous fun t : ℝ ↦ α * (1 + t) / 2).continuousOn
      fun t (ht : t ∈ Icc (1 / 2 : ℝ) 1) ↦ mul_pos (mul_pos hα0 (by linarith [ht.1]))
        (by norm_num)).abs
  have hsi_i : IntervalIntegrable (fun t : ℝ ↦ |siTail (α * (1 - t) / 2)|) volume (1 / 2) 1 :=
    (continuous_siTail.abs.comp (by fun_prop)).intervalIntegrable (1 / 2) 1
  have hdom_int : IntervalIntegrable dom volume (1 / 2) 1 := by
    dsimp [dom]
    exact ((((intervalIntegrable_const (c := Real.pi * C / α)).add hsi_i).add hci_i).const_mul B₂
      |>.add (intervalIntegrable_const (c := √2 / √α)) |>.const_mul K₂)
  rw [theta2DPart2_def, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  have hpt : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, |g t| ≤ dom t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    obtain ⟨h1, h2⟩ := hstep1 α hα_N₁ t ht.1.le
    rw [upsilonHatInf_of_lt_one ht.2] at h1 h2
    rw [abs_of_pos (by linarith [ht.2] : 0 < 1 - t)] at h1
    have hsqt : (Real.pi * √t)⁻¹ ≤ B₂ :=
      inv_anti₀ (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1.le) Real.pi_pos.le)
    have hfac := abs_pow_two_mul_add_two_sub_le_of_one (j := j) hκ_lo h2
    dsimp only [g, dom]
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    calc t⁻¹ * |upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)|
        ≤ 2 * (2 ^ (2 * j + 2) * (V₁ + 1) ^ (2 * j) * (V₁ + 3) *
            (|1 - kappa2D α * upsilonHat α t| + |1 - kappa2D α|)) := by
          have htinv : t⁻¹ ≤ 2 := (inv_le_comm₀ ht0 two_pos).mpr (by linarith [ht.1])
          gcongr
      _ = K₂ * (|1 - kappa2D α * upsilonHat α t| + |1 - kappa2D α|) := by dsimp [K₂]; ring
      _ ≤ K₂ * (B₂ * (Real.pi * C / α + |siTail (α * (1 - t) / 2)| +
            |Real.cosineIntegral (α * (1 + t) / 2)|) + √2 / √α) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right hsqt (by positivity))
  have h1 : |∫ t in Ioo (1 / 2 : ℝ) 1, g t| ≤ ∫ t in (1 / 2 : ℝ)..1, dom t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    exact ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans
      (setIntegral_mono_on (hg_int.norm.1.mono_set Ioo_subset_Ioc_self)
        (hdom_int.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hpt t ht)
  have hsi_int : ∫ t in (1 / 2 : ℝ)..1, |siTail (α * (1 - t) / 2)| ≤
      (2 * Real.pi + 12) / √α := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := 1 / 2) (b := 1)
      (fun u : ℝ ↦ |siTail u|) (neg_ne_zero.mpr (half_pos hα0).ne') (α / 2)
    simp only [smul_eq_mul] at hcomp
    have heq : ∫ t in (1 / 2 : ℝ)..1, |siTail (α * (1 - t) / 2)| =
        (2 / α) * ∫ u in (0 : ℝ)..(α / 4), |siTail u| := by
      have harg : (fun t : ℝ ↦ |siTail (α * (1 - t) / 2)|) =
          fun t : ℝ ↦ |siTail (-(α / 2) * t + α / 2)| :=
        funext fun t ↦ congrArg (fun x ↦ |siTail x|) (by ring)
      rw [harg, hcomp, show -(α / 2) * (1 / 2) + α / 2 = α / 4 by ring,
        show -(α / 2) * 1 + α / 2 = 0 by ring, intervalIntegral.integral_symm]
      field_simp [hα0.ne']
    rw [heq]
    have hlog4 : Real.log (α / 4) ≤ Real.log α :=
      Real.log_le_log (by positivity) (by linarith)
    calc (2 / α) * ∫ u in (0 : ℝ)..(α / 4), |siTail u|
        ≤ (2 / α) * ((Real.pi + 2) + 2 * Real.log (α / 4)) := by
          gcongr; exact integral_abs_siTail_le (by linarith)
      _ ≤ (2 / α) * ((Real.pi + 2) + 2 * Real.log α) := by gcongr
      _ = 2 * (Real.pi + 2) * (1 / α) + 4 * (Real.log α / α) := by ring
      _ ≤ 2 * (Real.pi + 2) * (1 / √α) + 4 * (2 / √α) := by gcongr
      _ = (2 * Real.pi + 12) / √α := by ring
  have hci_int : ∫ t in (1 / 2 : ℝ)..1, |Real.cosineIntegral (α * (1 + t) / 2)| ≤ 4 / √α := by
    refine (intervalIntegral.integral_mono_on (by norm_num) hci_i
      (intervalIntegrable_const (c := 4 / α)) fun t ht ↦ ?_).trans ?_
    · have harg_ge : 2 ≤ α * (1 + t) / 2 := by nlinarith [ht.1]
      refine (abs_cosineIntegral_le_two_div harg_ge).trans ?_
      rw [div_le_div_iff₀ (by linarith) hα0]; nlinarith [ht.1]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      calc (1 - 1 / 2 : ℝ) * (4 / α) ≤ 1 * (4 / α) := by gcongr; norm_num
        _ = 4 * (1 / α) := by ring
        _ ≤ 4 * (1 / √α) := by gcongr
        _ = 4 / √α := by ring
  have hdom_le : ∫ t in (1 / 2 : ℝ)..1, dom t ≤
      K₂ * (B₂ * (Real.pi * C + (2 * Real.pi + 12) + 4) + √2) / √α := by
    dsimp [dom]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((((intervalIntegrable_const (c := Real.pi * C / α)).add hsi_i).add hci_i).const_mul B₂)
        (intervalIntegrable_const (c := √2 / √α)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((intervalIntegrable_const (c := Real.pi * C / α)).add hsi_i)
        hci_i,
      intervalIntegral.integral_add (intervalIntegrable_const (c := Real.pi * C / α)) hsi_i,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    have hconst1 : (1 - 1 / 2 : ℝ) * (Real.pi * C / α) ≤ Real.pi * C / √α := by
      calc (1 - 1 / 2 : ℝ) * (Real.pi * C / α) ≤ 1 * (Real.pi * C / α) := by gcongr; norm_num
        _ = Real.pi * C * (1 / α) := by ring
        _ ≤ Real.pi * C * (1 / √α) := by gcongr
        _ = Real.pi * C / √α := by ring
    have hconst2 : (1 - 1 / 2 : ℝ) * (√2 / √α) ≤ √2 / √α := by
      calc (1 - 1 / 2 : ℝ) * (√2 / √α) ≤ 1 * (√2 / √α) := by gcongr; norm_num
        _ = √2 / √α := one_mul _
    calc K₂ * (B₂ * ((1 - 1 / 2) * (Real.pi * C / α) +
            (∫ t in (1 / 2 : ℝ)..1, |siTail (α * (1 - t) / 2)|) +
            (∫ t in (1 / 2 : ℝ)..1, |Real.cosineIntegral (α * (1 + t) / 2)|)) +
          (1 - 1 / 2) * (√2 / √α))
        ≤ K₂ * (B₂ * (Real.pi * C / √α + (2 * Real.pi + 12) / √α + 4 / √α) + √2 / √α) := by
          gcongr
      _ = K₂ * (B₂ * (Real.pi * C + (2 * Real.pi + 12) + 4) + √2) / √α := by ring
  refine (mul_le_mul_of_nonneg_left (h1.trans hdom_le) (by positivity)).trans_eq ?_
  dsimp [Θ₂]; ring

end Papers.arxiv_2603_28235
