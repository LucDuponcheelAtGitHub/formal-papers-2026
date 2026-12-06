module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Repaired Convolution Decomposition and Bessel Tail Asymptotics

Formalizes the first part of Section 2.3 (`paper.tex:394-421`) of `arXiv:2608.05338v1`
(*"Transparent boundary conditions for the spatially discrete Schrödinger equation: Reflectionless
quantum transport in 1D lattices"*):

1. **First-order Hankel asymptotic bound for $J_1$** (`exists_abs_besselJ_one_sub_hankel_le`):
   derives the explicit $O(u^{-3/2})$ bound for
   $|J_1(u) - \sqrt{2 / (\pi u)} \cos(u - 3\pi / 4)|$ on $u \ge 1$ from
   `Real.exists_abs_besselJ_sub_hankelCosApprox_le`.
2. **Repaired `\eqref{I2}` decomposition** (`tbcConv_eq_subtracted_add_tail`): subtracting
   $\psi(t)$ isolates the Laplace boundary value $-\mathrm{i}\psi(t)$ plus a Bessel tail
   integral over $(t / h^2, \infty)$ and a subtracted convolution integral over $(0, t)$.
3. **Bessel tail continuum limit** (`tendsto_bessel_tail_nhdsGT_zero`): shows via one
   oscillatory integration by parts (`norm_integral_Ioi_cexp_neg_two_I_mul_rpow_le`) that
   $-(\mathrm{i} / h)\psi(t) \int_{t/h^2}^\infty \mathrm{e}^{-\mathrm{i} u} J_1(u)/u\,
   \mathrm{d}u \to -\sqrt{2/\pi}\,\mathrm{e}^{-\mathrm{i}\pi/4}\psi(t)/\sqrt{t}$ as $h \to 0^+$.

## Main declarations

- `Papers.arxiv_2608_05338.exists_abs_besselJ_one_sub_hankel_le`
- `Papers.arxiv_2608_05338.tbcConv_eq_subtracted_add_tail`
- `Papers.arxiv_2608_05338.tendsto_bessel_tail_nhdsGT_zero`

## Source correspondence

- Repaired `\eqref{I2}` (`paper.tex:394-410`): `tbcConv_eq_subtracted_add_tail`
- Hankel approximation and Bessel tail limit (`paper.tex:412-421`):
  `exists_abs_besselJ_one_sub_hankel_le`, `tendsto_bessel_tail_nhdsGT_zero`

## Formalization Notes

See `README.md#formalization-notes` (Erratum #3). The unsubtracted equation `\eqref{I2}`
in `paper.tex:399-403` is repaired in `tbcConv_eq_subtracted_add_tail`.
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Trigonometric, Hankel, and oscillatory tail helpers -/

private lemma cexp_neg_I_three_pi_div_four :
    Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hexp_half : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
        ring,
      Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  rw [show -Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) =
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) + (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) by
        push_cast; ring,
    Complex.exp_add, hexp_half]

private lemma neg_I_mul_cexp_neg_I_three_pi_div_four :
    -Complex.I * Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [cexp_neg_I_three_pi_div_four]
  linear_combination Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * Complex.I_sq

private lemma cexp_neg_I_mul_cos_sub_three_pi_div_four (a : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ)) * (Real.cos (a - 3 * Real.pi / 4) : ℂ) =
      (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (a : ℂ))) / 2 := by
  have hcos : (Real.cos (a - 3 * Real.pi / 4) : ℂ) =
      (Complex.exp (Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 2 <;> ring
  rw [hcos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  · push_cast; ring
  · push_cast; ring

/-- First-order large-argument Hankel asymptotic remainder bound for `Real.besselJ 1`:
there exists `C ≥ 0` such that for all `u ≥ 1`,
`|J_1(u) - sqrt(2 / (π * u)) * cos(u - 3π / 4)| ≤ C * u ^ (-(3 / 2 : ℝ))`. -/
theorem exists_abs_besselJ_one_sub_hankel_le :
    ∃ C ≥ 0, ∀ u : ℝ, 1 ≤ u →
      |Real.besselJ 1 u - Real.sqrt (2 / (Real.pi * u)) * Real.cos (u - 3 * Real.pi / 4)| ≤
        C * u ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ :=
    Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := 1) (N := 1) (by norm_num)
  refine ⟨C₁ + Real.sqrt (2 / Real.pi) * (3 / 8), by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hcos_approx : Real.hankelCosApprox 1 1 u -
      Real.sqrt (2 / (Real.pi * u)) * Real.cos (u - 3 * Real.pi / 4) =
      -(Real.sqrt (2 / (Real.pi * u)) * Real.sin (u - 3 * Real.pi / 4) *
        ((3 / 8 : ℝ) * u⁻¹)) := by
    rw [Real.hankelCosApprox_def, Real.hankelPhase_def,
      show u - 1 * Real.pi / 2 - Real.pi / 4 = u - 3 * Real.pi / 4 by ring,
      Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero, zero_add, pow_zero, one_mul,
      Real.hankelCoeff_zero, pow_zero, inv_one, mul_one,
      Real.hankelOddPoly_succ, Real.hankelOddPoly_zero, zero_add, pow_zero, one_mul,
      Real.hankelCoeff_one]
    norm_num
    ring
  have hsqrt :
      Real.sqrt (2 / (Real.pi * u)) = Real.sqrt (2 / Real.pi) * u ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (Real.pi * u) = (2 / Real.pi) * u⁻¹ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_inv, Real.rpow_neg hu0.le, Real.sqrt_eq_rpow u]
  have hsin_le : |Real.hankelCosApprox 1 1 u -
      Real.sqrt (2 / (Real.pi * u)) * Real.cos (u - 3 * Real.pi / 4)| ≤
      Real.sqrt (2 / Real.pi) * (3 / 8) * u ^ (-(3 / 2 : ℝ)) := by
    rw [hcos_approx, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8), abs_of_pos (inv_pos.mpr hu0),
      hsqrt, ← Real.rpow_neg_one u]
    have hpow : u ^ (-(1 / 2 : ℝ)) * u ^ (-1 : ℝ) = u ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hu0]; congr 1; norm_num
    calc Real.sqrt (2 / Real.pi) * u ^ (-(1 / 2 : ℝ)) * |Real.sin (u - 3 * Real.pi / 4)| *
          ((3 / 8 : ℝ) * u ^ (-1 : ℝ))
        ≤ Real.sqrt (2 / Real.pi) * u ^ (-(1 / 2 : ℝ)) * 1 *
            ((3 / 8 : ℝ) * u ^ (-1 : ℝ)) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = Real.sqrt (2 / Real.pi) * (3 / 8) * (u ^ (-(1 / 2 : ℝ)) * u ^ (-1 : ℝ)) := by ring
      _ = Real.sqrt (2 / Real.pi) * (3 / 8) * u ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  have hrem_le : |Real.besselJ 1 u - Real.hankelCosApprox 1 1 u| ≤ C₁ * u ^ (-(3 / 2 : ℝ)) := by
    have h1 := hbd u hu
    rw [show -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(5 / 2 : ℝ) by norm_num] at h1
    have hpow : u ^ (-(5 / 2 : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hC₁)
  calc |Real.besselJ 1 u - Real.sqrt (2 / (Real.pi * u)) * Real.cos (u - 3 * Real.pi / 4)|
      ≤ |Real.besselJ 1 u - Real.hankelCosApprox 1 1 u| +
          |Real.hankelCosApprox 1 1 u -
            Real.sqrt (2 / (Real.pi * u)) * Real.cos (u - 3 * Real.pi / 4)| := abs_sub_le _ _ _
    _ ≤ C₁ * u ^ (-(3 / 2 : ℝ)) +
          Real.sqrt (2 / Real.pi) * (3 / 8) * u ^ (-(3 / 2 : ℝ)) := add_le_add hrem_le hsin_le
    _ = (C₁ + Real.sqrt (2 / Real.pi) * (3 / 8)) * u ^ (-(3 / 2 : ℝ)) := by ring

private lemma integral_Ioi_rpow_neg_three_halves {R : ℝ} (hR : 0 < R) :
    ∫ u in Ioi R, u ^ (-(3 / 2 : ℝ)) = 2 * R ^ (-(1 / 2 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hR, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
  ring

private lemma integral_Ioi_rpow_neg_five_halves {R : ℝ} (hR : 0 < R) :
    ∫ u in Ioi R, u ^ (-(5 / 2 : ℝ)) = 2 / 3 * R ^ (-(3 / 2 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hR, show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma norm_integral_Ioi_cexp_neg_two_I_mul_rpow_le {R : ℝ} (hR : 0 < R) :
    ‖∫ u in Ioi R,
        Complex.exp (-2 * Complex.I * (u : ℂ)) * ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
      R ^ (-(3 / 2 : ℝ)) := by
  let f : ℝ → ℂ := fun u ↦
    Complex.exp (-2 * Complex.I * (u : ℂ)) * ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
  have hf_int : IntegrableOn f (Ioi R) := by
    have hcont : ContinuousOn f (Ioi R) := by
      refine (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (-2 * Complex.I * (u : ℂ))).continuousOn.mul ?_
      exact Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Ioi R) ↦
          Or.inl (hR.trans hu).ne')
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hR.trans hu
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, show (-2 * Complex.I * (u : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
  have hlim := intervalIntegral_tendsto_integral_Ioi R hf_int tendsto_id
  have hbound : ∀ᶠ B in atTop,
      ‖∫ u in R..B, f u‖ ≤ (1 / 2 : ℝ) * B ^ (-(3 / 2 : ℝ)) + R ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop R] with B hRB
    let ufn : ℝ → ℂ := fun x ↦ ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
    let ufn' : ℝ → ℂ := fun x ↦ ((-(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ)
    let vfn : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Complex.I * (x : ℂ)) / (-2 * Complex.I)
    let vfn' : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Complex.I * (x : ℂ))
    have hu_cont : ContinuousOn ufn [[R, B]] := by
      rw [uIcc_of_le hRB]
      exact Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Icc R B) ↦
          Or.inl (hR.trans_le hx.1).ne')
    have hv_cont : ContinuousOn vfn [[R, B]] := by dsimp only [vfn]; fun_prop
    have hu_deriv : ∀ x ∈ Ioo (min R B) (max R B), HasDerivAt ufn (ufn' x) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := (hR.trans (min_eq_left hRB ▸ hx).1).ne'
      exact (Real.hasDerivAt_rpow_const (Or.inl hx0)).ofReal_comp.congr_deriv (by
        dsimp only [ufn', Function.comp_apply]
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num])
    have hv_deriv : ∀ x ∈ Ioo (min R B) (max R B), HasDerivAt vfn (vfn' x) x := fun x _ ↦
      (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 * Complex.I)).congr_deriv
        (by simp)).cexp.div_const (-2 * Complex.I) |>.congr_deriv
        (mul_div_cancel_right₀ _ (by norm_num))
    have hu'_int : IntervalIntegrable ufn' volume R B := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hRB]
      have hpow : ContinuousOn (fun x : ℝ ↦ -(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) (Icc R B) :=
        continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Icc R B) ↦
            Or.inl (hR.trans_le hx.1).ne')
      exact (Complex.continuous_ofReal.comp_continuousOn hpow).integrableOn_Icc
    have hv'_int : IntervalIntegrable vfn' volume R B := by
      dsimp only [vfn']; exact (by fun_prop : Continuous vfn').intervalIntegrable R B
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hcongr : ∫ x in R..B, f x = ∫ x in R..B, ufn x * vfn' x :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [f, ufn, vfn']; ring
    have hv_norm : ∀ x : ℝ, ‖vfn x‖ = 1 / 2 := fun x ↦ by
      dsimp only [vfn]
      rw [norm_div, Complex.norm_exp, show (-2 * Complex.I * (x : ℂ)).re = 0 by simp,
        Real.exp_zero, show (-2 * Complex.I : ℂ) = ((-2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos two_pos, one_div]
    have hB0 : 0 < B := hR.trans_le hRB
    have hufn_norm : ∀ x : ℝ, 0 < x → ‖ufn x‖ = x ^ (-(3 / 2 : ℝ)) := fun x hx0 ↦ by
      simp [ufn, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hint_rem : ‖∫ x in R..B, ufn' x * vfn x‖ ≤ (1 / 2 : ℝ) * R ^ (-(3 / 2 : ℝ)) := by
      have hdom : ∀ᵐ x : ℝ, x ∈ Ioc R B →
          ‖ufn' x * vfn x‖ ≤ (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
        refine ae_of_all _ fun x hx ↦ ?_
        have hx0 : 0 < x := hR.trans hx.1
        rw [norm_mul, hv_norm]
        dsimp only [ufn']
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
          abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        linarith
      have hpow_int :
          IntervalIntegrable (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ))) volume R B := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hRB]
        exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun x (hx : x ∈ Icc R B) ↦ Or.inl (hR.trans_le hx.1).ne')).integrableOn_Icc
      have hle := intervalIntegral.norm_integral_le_of_norm_le hRB hdom hpow_int
      have heval : ∫ x in R..B, (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) =
          (1 / 2 : ℝ) * R ^ (-(3 / 2 : ℝ)) - (1 / 2 : ℝ) * B ^ (-(3 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by norm_num, fun hmem ↦ by
            rw [uIcc_of_le hRB] at hmem; linarith [hmem.1]⟩),
          show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num]
        ring
      rw [heval] at hle
      linarith [Real.rpow_nonneg hB0.le (-(3 / 2 : ℝ))]
    rw [hcongr, hibp]
    calc ‖ufn B * vfn B - ufn R * vfn R - ∫ x in R..B, ufn' x * vfn x‖
        ≤ ‖ufn B * vfn B‖ + ‖ufn R * vfn R‖ + ‖∫ x in R..B, ufn' x * vfn x‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = B ^ (-(3 / 2 : ℝ)) * (1 / 2) + R ^ (-(3 / 2 : ℝ)) * (1 / 2) +
            ‖∫ x in R..B, ufn' x * vfn x‖ := by
          rw [norm_mul, norm_mul, hufn_norm B hB0, hufn_norm R hR, hv_norm, hv_norm]
      _ ≤ B ^ (-(3 / 2 : ℝ)) * (1 / 2) + R ^ (-(3 / 2 : ℝ)) * (1 / 2) +
            (1 / 2 : ℝ) * R ^ (-(3 / 2 : ℝ)) := add_le_add le_rfl hint_rem
      _ = (1 / 2 : ℝ) * B ^ (-(3 / 2 : ℝ)) + R ^ (-(3 / 2 : ℝ)) := by ring
  have hlim_rhs :
      Tendsto (fun B : ℝ ↦ (1 / 2 : ℝ) * B ^ (-(3 / 2 : ℝ)) + R ^ (-(3 / 2 : ℝ)))
        atTop (𝓝 (R ^ (-(3 / 2 : ℝ)))) := by
    simpa [mul_zero, zero_add] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (1 / 2 : ℝ)).add
        tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim.norm hlim_rhs hbound

/-! ### Repaired convolution decomposition and Bessel tail continuum limit -/

/-- Repaired causal convolution decomposition: for `0 < h`, `0 < t`, and `ψ` continuous on
`[0, t]`, subtracting `ψ t` splits `tbcConv h ψ t` into the boundary term `-i * ψ t`, the
Bessel tail integral over `(t / h ^ 2, ∞)`, and the subtracted convolution integral over
`(0, t)`. -/
theorem tbcConv_eq_subtracted_add_tail {h t : ℝ} {ψ : ℝ → ℂ} (hh : 0 < h) (ht : 0 < t)
    (hψ : ContinuousOn ψ (Icc 0 t)) :
    tbcConv h ψ t =
      ψ t * (-Complex.I) -
        ψ t * (∫ u in Ioi (t / h ^ 2),
          Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) +
        ∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hmaps : MapsTo (fun v : ℝ ↦ t - v) (Icc 0 t) (Icc 0 t) := fun v hv ↦
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hk_cont : Continuous (tbcKernel h) := continuous_tbcKernel h
  have hsub_cont : ContinuousOn (fun v : ℝ ↦ tbcKernel h v * (ψ (t - v) - ψ t)) (Icc 0 t) :=
    hk_cont.continuousOn.mul
      ((hψ.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub continuousOn_const)
  have hk_int : IntegrableOn (tbcKernel h) (Ioo 0 t) :=
    (hk_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsub_int : IntegrableOn (fun v : ℝ ↦ tbcKernel h v * (ψ (t - v) - ψ t)) (Ioo 0 t) :=
    hsub_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hconv_sub : tbcConv h ψ t = ∫ v in Ioo (0 : ℝ) t, tbcKernel h v * ψ (t - v) := by
    rw [tbcConv_def, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ tbcKernel h v * ψ (t - v)) t
        (a := (0 : ℝ)) (b := t)
    simpa only [sub_self, sub_zero, sub_sub_cancel] using hcomp
  have hsplit : tbcConv h ψ t =
      ψ t * (∫ v in Ioo (0 : ℝ) t, tbcKernel h v) +
        ∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t) := by
    rw [hconv_sub]
    have hsum : ∫ v in Ioo (0 : ℝ) t, tbcKernel h v * ψ (t - v) =
        ∫ v in Ioo (0 : ℝ) t, (tbcKernel h v * ψ t + tbcKernel h v * (ψ (t - v) - ψ t)) :=
      setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by ring
    rw [hsum, integral_add (hk_int.mul_const _) hsub_int, integral_mul_const, mul_comm _ (ψ t)]
  let G : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJOneDiv 1 u : ℂ)
  have hG_int : IntegrableOn G (Ioi 0) :=
    LaplaceTransform.integrableOn_cexp_neg_mul_besselJOneDiv one_pos (by simp)
  have hth2 : 0 < t / h ^ 2 := div_pos ht hh2
  have hG_split : ∫ u in Ioi (0 : ℝ), G u =
      (∫ u in Ioc (0 : ℝ) (t / h ^ 2), G u) + ∫ u in Ioi (t / h ^ 2), G u := by
    have h1 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hG_int.mono_set Ioc_subset_Ioi_self)
      (hG_int.mono_set (Ioi_subset_Ioi hth2.le))
    rwa [Ioc_union_Ioi_eq_Ioi hth2.le] at h1
  have hG_full : ∫ u in Ioi (0 : ℝ), G u = -Complex.I := by
    rw [← LaplaceTransform.integral_cexp_neg_I_mul_besselJ_one_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [G]
    rw [Real.besselJOneDiv_of_ne_zero 1 (mem_Ioi.mp hu).ne', one_mul, Complex.ofReal_div]
  have hG_tail : ∫ u in Ioi (t / h ^ 2), G u =
      ∫ u in Ioi (t / h ^ 2),
        Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [G]
    rw [Real.besselJOneDiv_of_ne_zero 1 (hth2.trans (mem_Ioi.mp hu)).ne', one_mul,
      Complex.ofReal_div]
  have hK_eq_G : ∫ v in Ioo (0 : ℝ) t, tbcKernel h v = ∫ u in Ioc (0 : ℝ) (t / h ^ 2), G u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← intervalIntegral.integral_of_le hth2.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (tbcKernel h) hh2.ne'
      (a := (0 : ℝ)) (b := t / h ^ 2)
    rw [mul_zero, mul_div_cancel₀ _ hh2.ne', Complex.real_smul] at hcomp
    have hc2 : ((h ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh2.ne'
    have hK_eq_int : (∫ v in (0 : ℝ)..t, tbcKernel h v) =
        ((h ^ 2 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..(t / h ^ 2), tbcKernel h (h ^ 2 * u) := by
      rw [hcomp, Complex.ofReal_inv]
      field_simp [hc2]
    rw [hK_eq_int, ← Complex.real_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu0 hu
    rw [uIoc_of_le hth2.le] at hu
    dsimp only [G]
    rw [Complex.real_smul, tbcKernel_of_ne_zero h (mul_ne_zero hh2.ne' hu0),
      Real.besselJOneDiv_of_ne_zero 1 hu0, one_mul, Complex.ofReal_div]
    have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have harg : -Complex.I * ((h ^ 2 * u : ℝ) : ℂ) / (h : ℂ) ^ 2 = -Complex.I * (u : ℂ) := by
      push_cast; field_simp [hc]
    rw [mul_div_cancel_left₀ _ hh2.ne', harg]
    push_cast
    field_simp [hc]
  have hK_val : ∫ v in Ioo (0 : ℝ) t, tbcKernel h v = -Complex.I -
      ∫ u in Ioi (t / h ^ 2),
        Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) := by
    rw [hK_eq_G, ← hG_tail]
    linear_combination -hG_split + hG_full
  rw [hsplit, hK_val, mul_sub]

/-- Bessel tail continuum limit: as `h → 0⁺` for fixed `0 < t`,
`-(i / h) * ψ t * ∫ u in Ioi (t / h ^ 2), exp (-i * u) * (J_1(u) / u)` converges to
`-sqrt(2 / π) * exp (-i * π / 4) * (ψ t / sqrt t)`. -/
theorem tendsto_bessel_tail_nhdsGT_zero (ψ : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h : ℝ ↦ -(Complex.I / (h : ℂ)) * ψ t *
        ∫ u in Ioi (t / h ^ 2),
          Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ))
      (𝓝[>] 0)
      (𝓝 (-((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        (ψ t / ((Real.sqrt t : ℝ) : ℂ)))) := by
  obtain ⟨C₀, hC₀, hhankel⟩ := exists_abs_besselJ_one_sub_hankel_le
  let c₀ : ℂ := ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)
  let L : ℂ :=
    -c₀ * Complex.exp (-Complex.I * (Real.pi / 4)) * (ψ t / ((Real.sqrt t : ℝ) : ℂ))
  let C_rem : ℝ := C₀ * (2 / 3) + Real.sqrt (2 / Real.pi) / 2
  have hC_rem : 0 ≤ C_rem := by positivity
  have htail_bound : ∀ R : ℝ, 1 ≤ R →
      ‖(∫ u in Ioi R, Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) -
        c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
          ((2 * R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        C_rem * R ^ (-(3 / 2 : ℝ)) := by
    intro R hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    let main : ℝ → ℂ := fun u ↦ c₀ *
      (Complex.exp (-Complex.I * (u : ℂ)) * (Real.cos (u - 3 * Real.pi / 4) : ℂ)) *
      ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
    have hfull_int : IntegrableOn
        (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ))
        (Ioi R) := by
      have hG := (LaplaceTransform.integrableOn_cexp_neg_mul_besselJOneDiv (s := Complex.I)
        one_pos (by simp)).mono_set (Ioi_subset_Ioi hR0.le)
      refine hG.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Real.besselJOneDiv_of_ne_zero 1 (hR0.trans hu).ne', one_mul, Complex.ofReal_div]
    have hpow32_int : IntegrableOn (fun u : ℝ ↦ ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hR0).ofReal (𝕜 := ℂ)
    have hosc_int : IntegrableOn (fun u : ℝ ↦
        Complex.exp (-2 * Complex.I * (u : ℂ)) * ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi R) := by
      have hcont : ContinuousOn (fun u : ℝ ↦
          Complex.exp (-2 * Complex.I * (u : ℂ)) *
            ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi R) :=
        (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-2 * Complex.I * (u : ℂ))).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const continuousOn_id
            fun u (hu : u ∈ Ioi R) ↦ Or.inl (hR0.trans hu).ne'))
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR0).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_exp, show (-2 * Complex.I * (u : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (hR0.trans hu) _)]
    have hmain_split : ∀ u : ℝ, main u =
        (c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)) *
          ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) +
        (c₀ * (Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)) *
          (Complex.exp (-2 * Complex.I * (u : ℂ)) * ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) :=
      fun u ↦ by
        dsimp only [main]
        rw [cexp_neg_I_mul_cos_sub_three_pi_div_four u]
        ring
    have hmain_int : IntegrableOn main (Ioi R) :=
      IntegrableOn.congr_fun ((hpow32_int.const_mul _).add (hosc_int.const_mul _))
        (fun u _ ↦ (hmain_split u).symm) measurableSet_Ioi
    have hmain_eval : ∫ u in Ioi R, main u =
        c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
          ((2 * R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
        (c₀ * (Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)) *
          ∫ u in Ioi R, Complex.exp (-2 * Complex.I * (u : ℂ)) *
            ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hmain_split u,
        integral_add (hpow32_int.const_mul _) (hosc_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_complex_ofReal,
        integral_Ioi_rpow_neg_three_halves hR0]
    have hrem_bound : ‖∫ u in Ioi R,
        (Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) - main u)‖ ≤
        C₀ * (2 / 3) * R ^ (-(3 / 2 : ℝ)) := by
      have hdom : IntegrableOn (fun u : ℝ ↦ C₀ * u ^ (-(5 / 2 : ℝ))) (Ioi R) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hR0).const_mul C₀
      have hpt : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi R)),
          ‖Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) - main u‖ ≤
            C₀ * u ^ (-(5 / 2 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu1 : 1 ≤ u := hR.trans (mem_Ioi.mp hu).le
        have hu0 : 0 < u := zero_lt_one.trans_le hu1
        have hsqrt : Real.sqrt (2 / (Real.pi * u)) / u =
            Real.sqrt (2 / Real.pi) * u ^ (-(3 / 2 : ℝ)) := by
          rw [show 2 / (Real.pi * u) = (2 / Real.pi) * u⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow u,
            div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hu0.le, ← Real.rpow_neg_one u,
            ← Real.rpow_add hu0]
          congr 2; norm_num
        have hsqrt_c : ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
            ((Real.sqrt (2 / (Real.pi * u)) : ℝ) : ℂ) / (u : ℂ) := by
          rw [← Complex.ofReal_mul, ← hsqrt, Complex.ofReal_div]
        have hfac : Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) - main u =
            Complex.exp (-Complex.I * (u : ℂ)) *
              (((Real.besselJ 1 u - Real.sqrt (2 / (Real.pi * u)) *
                Real.cos (u - 3 * Real.pi / 4)) / u : ℝ) : ℂ) := by
          dsimp only [main, c₀]
          rw [show ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * (u : ℂ)) *
                  (Real.cos (u - 3 * Real.pi / 4) : ℂ)) *
                ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
              Complex.exp (-Complex.I * (u : ℂ)) * (Real.cos (u - 3 * Real.pi / 4) : ℂ) *
                (((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
                  ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) by ring, hsqrt_c]
          push_cast; ring
        rw [hfac, norm_mul, Complex.norm_exp, show (-Complex.I * (u : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hu0]
        have hpow : u ^ (-(3 / 2 : ℝ)) / u = u ^ (-(5 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu0]; congr 1; norm_num
        calc |Real.besselJ 1 u - Real.sqrt (2 / (Real.pi * u)) * Real.cos (u - 3 * Real.pi / 4)| /
              u
            ≤ (C₀ * u ^ (-(3 / 2 : ℝ))) / u :=
              div_le_div_of_nonneg_right (hhankel u hu1) hu0.le
          _ = C₀ * u ^ (-(5 / 2 : ℝ)) := by rw [← hpow]; ring
      calc ‖∫ u in Ioi R,
              (Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) - main u)‖
          ≤ ∫ u in Ioi R, C₀ * u ^ (-(5 / 2 : ℝ)) := norm_integral_le_of_norm_le hdom hpt
        _ = C₀ * (2 / 3) * R ^ (-(3 / 2 : ℝ)) := by
            rw [integral_const_mul, integral_Ioi_rpow_neg_five_halves hR0]; ring
    have hosc_bound :
        ‖(c₀ * (Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)) *
          ∫ u in Ioi R, Complex.exp (-2 * Complex.I * (u : ℂ)) *
            ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
          Real.sqrt (2 / Real.pi) / 2 * R ^ (-(3 / 2 : ℝ)) := by
      have hc_norm : ‖c₀ * (Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)‖ =
          Real.sqrt (2 / Real.pi) / 2 := by
        dsimp only [c₀]
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
          show (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero,
          Complex.norm_ofNat]
        ring
      rw [norm_mul, hc_norm]
      exact mul_le_mul_of_nonneg_left (norm_integral_Ioi_cexp_neg_two_I_mul_rpow_le hR0)
        (by positivity)
    rw [integral_sub hfull_int hmain_int] at hrem_bound
    rw [show (∫ u in Ioi R, Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) -
          c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
            ((2 * R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((∫ u in Ioi R, Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) -
          ∫ u in Ioi R, main u) +
        (c₀ * (Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)) *
          ∫ u in Ioi R, Complex.exp (-2 * Complex.I * (u : ℂ)) *
            ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) by rw [hmain_eval]; ring]
    calc ‖_‖ ≤ ‖(∫ u in Ioi R, Complex.exp (-Complex.I * (u : ℂ)) *
            (Real.besselJ 1 u / u : ℂ)) - ∫ u in Ioi R, main u‖ +
          ‖(c₀ * (Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2)) *
            ∫ u in Ioi R, Complex.exp (-2 * Complex.I * (u : ℂ)) *
              ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ C₀ * (2 / 3) * R ^ (-(3 / 2 : ℝ)) +
            Real.sqrt (2 / Real.pi) / 2 * R ^ (-(3 / 2 : ℝ)) := add_le_add hrem_bound hosc_bound
      _ = C_rem * R ^ (-(3 / 2 : ℝ)) := by dsimp only [C_rem]; ring
  have hL_ev : ∀ᶠ (h : ℝ) in 𝓝[>] 0,
      ‖-(Complex.I / (h : ℂ)) * ψ t * (∫ (u : ℝ) in Ioi (t / h ^ 2),
          Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) - L‖ ≤
        (‖ψ t‖ * C_rem / t ^ (3 / 2 : ℝ)) * h ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr ht)] with h hh
    have hh0 : 0 < h := hh.1
    have hh2_lt : h ^ 2 < t := by
      have h1 := pow_lt_pow_left₀ hh.2 hh0.le two_ne_zero
      rwa [Real.sq_sqrt ht.le] at h1
    have hR1 : 1 ≤ t / h ^ 2 := (one_le_div (sq_pos_of_pos hh0)).mpr hh2_lt.le
    have hrpow_half : (t / h ^ 2) ^ (-(1 / 2 : ℝ)) = h / Real.sqrt t := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div ht.le,
        Real.sqrt_sq hh0.le, inv_div]
    have hrpow_three_halves : (t / h ^ 2) ^ (-(3 / 2 : ℝ)) = h ^ 3 / t ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow ht.le (sq_pos_of_pos hh0).le, inv_div,
        ← Real.rpow_natCast h 2, ← Real.rpow_mul hh0.le,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmain_L : -(Complex.I / (h : ℂ)) * ψ t *
        (c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
          ((2 * (t / h ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) = L := by
      rw [hrpow_half]
      have hst : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      dsimp only [L]
      rw [show -(Complex.I / (h : ℂ)) * ψ t *
            (c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
              ((2 * (h / Real.sqrt t) : ℝ) : ℂ)) =
          (-Complex.I * Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))) *
            c₀ * (ψ t / ((Real.sqrt t : ℝ) : ℂ)) by push_cast; field_simp [hc, hst],
        neg_I_mul_cexp_neg_I_three_pi_div_four, Complex.ofReal_div]
      push_cast
      ring
    have hdiff : -(Complex.I / (h : ℂ)) * ψ t * (∫ u in Ioi (t / h ^ 2),
          Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) - L =
        (-(Complex.I / (h : ℂ)) * ψ t) *
          ((∫ u in Ioi (t / h ^ 2),
              Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) -
            c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
              ((2 * (t / h ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
      rw [mul_sub, hmain_L]
    have hpre_norm : ‖-(Complex.I / (h : ℂ)) * ψ t‖ = ‖ψ t‖ / h := by
      simp [abs_of_pos hh0, div_eq_mul_inv, mul_comm]
    rw [hdiff, norm_mul, hpre_norm]
    calc (‖ψ t‖ / h) * ‖(∫ u in Ioi (t / h ^ 2),
            Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) -
            c₀ * (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) / 2) *
              ((2 * (t / h ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖
        ≤ (‖ψ t‖ / h) * (C_rem * (t / h ^ 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (htail_bound (t / h ^ 2) hR1) (by positivity)
      _ = (‖ψ t‖ / h) * (C_rem * (h ^ 3 / t ^ (3 / 2 : ℝ))) := by rw [hrpow_three_halves]
      _ = (‖ψ t‖ * C_rem / t ^ (3 / 2 : ℝ)) * h ^ 2 := by field_simp [hh0.ne']
  have hzero : Tendsto (fun h : ℝ ↦ (‖ψ t‖ * C_rem / t ^ (3 / 2 : ℝ)) * h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun h : ℝ ↦ (‖ψ t‖ * C_rem / t ^ (3 / 2 : ℝ)) * h ^ 2 := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hL_ev hzero

end Papers.arxiv_2608_05338

end
