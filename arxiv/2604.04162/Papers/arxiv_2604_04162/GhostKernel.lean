module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.GhostConstruction

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ghost Transition Determining Kernel `ghostDiff` and `ghostKernel`

This module defines and analyzes the contour-integral determining difference function from Theorem
`thm:ghost` (Section 6, L1049–1101) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- `ghostDiff` and `ghostKernel`: the contour integral determining difference
  $f(t) = \frac{1}{2\pi i}\int_{\gamma_M^{\mathrm{CCW}}} e^{e^{-\zeta^2}} e^{\zeta t}\,d\zeta$,
- `ghostDiff_eq_of_pos` and `ghostKernel_eq_ghostDiff`: contour-parameter independence in $M > 0$,
- `norm_ghostKernel_le`: sub-exponential growth $|f(t)| \le C_\varepsilon e^{\varepsilon |t|}$
  for every $\varepsilon > 0$,
- `contDiff_ghostKernel`, `continuous_ghostKernel`, and `iteratedDeriv_ghostKernel`: smoothness
  of `ghostKernel` and the contour-integral formula for all derivatives $f^{(n)}(t)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Theorem 6.4 (L1049–1101): `ghostDiff`, `ghostKernel`, `ghostDiff_eq_of_pos`,
    `ghostKernel_eq_ghostDiff`, `norm_ghostKernel_le`, `contDiff_ghostKernel`,
    `continuous_ghostKernel`, `iteratedDeriv_ghostKernel`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

/-! ### Determining Difference `ghostDiff` and `ghostKernel` -/

/-- Contour-integral determining difference along the counterclockwise hyperbolic contour
$\gamma_M^{\mathrm{CCW}}$:
`ghostDiff M t = (2πi)⁻¹ ∫_{γ_M^CCW} e^{e^{-ζ²}} e^{ζ t} dζ`. -/
noncomputable def ghostDiff (M t : ℝ) : ℂ :=
  ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ * Complex.exp (ζ * t))

/-- Function-level unfolding of `ghostDiff`. -/
theorem ghostDiff_def (M : ℝ) :
    ghostDiff M =
      fun t : ℝ ↦ ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ * Complex.exp (ζ * t)) := by
  unfold ghostDiff; rfl

/-- Pointwise unfolding of `ghostDiff`. -/
theorem ghostDiff_apply (M t : ℝ) :
    ghostDiff M t =
      ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ * Complex.exp (ζ * t)) := by
  unfold ghostDiff; rfl

/-- The canonical ghost transition kernel `ghostKernel t = ghostDiff 1 t` (`thm:ghost`). -/
noncomputable def ghostKernel (t : ℝ) : ℂ :=
  ghostDiff 1 t

/-- Function-level unfolding of `ghostKernel`. -/
theorem ghostKernel_def : ghostKernel = fun t : ℝ ↦ ghostDiff 1 t := by
  unfold ghostKernel; rfl

/-- Pointwise unfolding of `ghostKernel`. -/
theorem ghostKernel_apply (t : ℝ) : ghostKernel t = ghostDiff 1 t := by
  unfold ghostKernel; rfl

private lemma complex_mul_ofReal_re (w : ℂ) (t : ℝ) : (w * (t : ℂ)).re = w.re * t := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma neg_pi_div_two_mul_le {M : ℝ} (hM : 0 < M) :
    -Real.pi / (2 * M) ≤ Real.pi / (2 * M) := by
  have hp : 0 ≤ Real.pi / (2 * M) := div_nonneg Real.pi_pos.le (by positivity)
  rw [neg_div]; linarith

private lemma norm_inv_two_pi_I : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]

/-- Uniform bound on `|(ghostRightCurve τ).re|` for `τ ≥ M > 0`. -/
theorem ghostRightCurve_re_abs_le {M τ : ℝ} (hM : 0 < M) (hτ : M ≤ τ) :
    |(ghostRightCurve τ).re| ≤ Real.pi / (2 * M) := by
  rw [ghostRightCurve_re, abs_of_pos (div_pos Real.pi_pos (by linarith))]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

/-- Uniform bound on `|(ghostLeftCurve τ).re|` for `τ ≥ M > 0`. -/
theorem ghostLeftCurve_re_abs_le {M τ : ℝ} (hM : 0 < M) (hτ : M ≤ τ) :
    |(ghostLeftCurve τ).re| ≤ Real.pi / (2 * M) := by
  rw [ghostLeftCurve_re, neg_div, abs_neg, abs_of_pos (div_pos Real.pi_pos (by linarith))]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

/-- Norm bound along a branch of $\gamma_M$ for `τ ≥ M > 0`. -/
theorem norm_ghostCurve_le {M τ : ℝ} (hM : 0 < M) (hτ : M ≤ τ) {ζ : ℂ}
    (hre : |ζ.re| ≤ Real.pi / (2 * M)) (him : ζ.im = τ) :
    ‖ζ‖ ≤ Real.pi / (2 * M) + τ := by
  calc
    ‖ζ‖ = ‖(ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im ζ]
    _ ≤ ‖(ζ.re : ℂ)‖ + ‖(ζ.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |ζ.re| + |ζ.im| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ Real.pi / (2 * M) + τ := by
        gcongr
        rw [him, abs_of_pos (hM.trans_le hτ)]

private lemma norm_cexp_mul_ofReal_le {ζ : ℂ} {t ε : ℝ} (hζ : |ζ.re| ≤ ε) :
    ‖Complex.exp (ζ * (t : ℂ))‖ ≤ Real.exp (ε * |t|) := by
  rw [Complex.norm_exp, complex_mul_ofReal_re, Real.exp_le_exp]
  calc
    ζ.re * t ≤ |ζ.re * t| := le_abs_self _
    _ = |ζ.re| * |t| := abs_mul _ _
    _ ≤ ε * |t| := mul_le_mul_of_nonneg_right hζ (abs_nonneg t)

/-- Absolute integrability of `ghostRightDeriv τ * ghostExp (ghostRightCurve τ)` on `(M, ∞)`. -/
theorem integrableOn_ghostRight_norm {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun τ : ℝ ↦ ‖ghostRightDeriv τ * ghostExp (ghostRightCurve τ)‖) (Ioi M) :=
  ((integrableOn_ghostRight_of_exp_bound hM (G := fun _ ↦ (1 : ℂ)) continuousOn_const
    (A := 0) (B := 1) fun _ _ ↦ by simp).congr_fun
    (fun _ _ ↦ by rw [mul_one]) measurableSet_Ioi).norm

/-- Absolute integrability of `ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)` on `(M, ∞)`. -/
theorem integrableOn_ghostLeft_norm {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun τ : ℝ ↦ ‖ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)‖) (Ioi M) :=
  ((integrableOn_ghostLeft_of_exp_bound hM (G := fun _ ↦ (1 : ℂ)) continuousOn_const
    (A := 0) (B := 1) fun _ _ ↦ by simp).congr_fun
    (fun _ _ ↦ by rw [mul_one]) measurableSet_Ioi).norm

private lemma ghostDiff_eq_of_le {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₁₂ : M₁ ≤ M₂) (t : ℝ) :
    ghostDiff M₁ t = ghostDiff M₂ t := by
  let H : ℂ → ℂ := fun ζ ↦ ghostExp ζ * Complex.exp (ζ * t)
  have hH : DifferentiableOn ℂ H univ :=
    (ghostExp_differentiable.mul ((differentiable_id.mul_const (t : ℂ)).cexp)).differentiableOn
  have hR_cont : ContinuousOn (fun τ : ℝ ↦ Complex.exp (ghostRightCurve τ * t)) (Ici M₁) :=
    fun τ hτ ↦ ((hasDerivAt_ghostRightCurve (h₁.trans_le hτ).ne').continuousAt.mul
      continuousAt_const).cexp.continuousWithinAt
  have hL_cont : ContinuousOn (fun τ : ℝ ↦ Complex.exp (ghostLeftCurve τ * t)) (Ici M₁) :=
    fun τ hτ ↦ ((hasDerivAt_ghostLeftCurve (h₁.trans_le hτ).ne').continuousAt.mul
      continuousAt_const).cexp.continuousWithinAt
  have hR_int : IntegrableOn (fun τ ↦ ghostRightDeriv τ * H (ghostRightCurve τ)) (Ioi M₁) :=
    integrableOn_ghostRight_of_exp_bound h₁ (G := fun ζ : ℂ ↦ Complex.exp (ζ * t)) hR_cont
      (A := 0) (B := Real.exp (Real.pi / (2 * M₁) * |t|)) fun τ hτ ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact norm_cexp_mul_ofReal_le (ghostRightCurve_re_abs_le h₁ hτ)
  have hL_int : IntegrableOn (fun τ ↦ ghostLeftDeriv τ * H (ghostLeftCurve τ)) (Ioi M₁) :=
    integrableOn_ghostLeft_of_exp_bound h₁ (G := fun ζ : ℂ ↦ Complex.exp (ζ * t)) hL_cont
      (A := 0) (B := Real.exp (Real.pi / (2 * M₁) * |t|)) fun τ hτ ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact norm_cexp_mul_ofReal_le (ghostLeftCurve_re_abs_le h₁ hτ)
  exact ghostContourIntegralCCW_eq_of_differentiableOn isOpen_univ hH h₁ h₁₂
    (fun _ _ _ _ ↦ trivial) hR_int hL_int

/-- Independence of `ghostDiff M t` on the contour parameter `M > 0` (`thm:ghost`). -/
theorem ghostDiff_eq_of_pos {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (t : ℝ) :
    ghostDiff M₁ t = ghostDiff M₂ t := by
  rcases le_total M₁ M₂ with hle | hle
  · exact ghostDiff_eq_of_le h₁ hle t
  · exact (ghostDiff_eq_of_le h₂ hle t).symm

/-- For every `M > 0`, `ghostKernel t = ghostDiff M t`. -/
theorem ghostKernel_eq_ghostDiff {M : ℝ} (hM : 0 < M) (t : ℝ) :
    ghostKernel t = ghostDiff M t :=
  ghostDiff_eq_of_pos zero_lt_one hM t

/-! ### Exponential Growth Bound and Real-Analytic Smoothness of `ghostKernel` -/

private lemma norm_integral_ghostBranch_cexp_le {M : ℝ} (curve deriv : ℝ → ℂ)
    (hre : ∀ τ, M ≤ τ → |(curve τ).re| ≤ Real.pi / (2 * M))
    (hint : IntegrableOn (fun τ : ℝ ↦ ‖deriv τ * ghostExp (curve τ)‖) (Ioi M))
    {ε : ℝ} (hM_eps : Real.pi / (2 * M) ≤ ε) (t : ℝ) :
    ‖∫ τ in Ioi M, deriv τ * (ghostExp (curve τ) * Complex.exp (curve τ * t))‖ ≤
      (∫ τ in Ioi M, ‖deriv τ * ghostExp (curve τ)‖) * Real.exp (ε * |t|) := by
  calc
    ‖∫ τ in Ioi M, deriv τ * (ghostExp (curve τ) * Complex.exp (curve τ * t))‖
      ≤ ∫ τ in Ioi M, ‖deriv τ * (ghostExp (curve τ) * Complex.exp (curve τ * t))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioi M, ‖deriv τ * ghostExp (curve τ)‖ * Real.exp (ε * |t|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hint.mul_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ)
        rw [← mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_cexp_mul_ofReal_le ((hre τ hτ.le).trans hM_eps)) (norm_nonneg _)
    _ = (∫ τ in Ioi M, ‖deriv τ * ghostExp (curve τ)‖) * Real.exp (ε * |t|) :=
        integral_mul_const _ _

/-- For every `ε > 0`, `‖ghostKernel t‖ ≤ C * Real.exp (ε * |t|)` for all `t : ℝ`. -/
theorem norm_ghostKernel_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, ‖ghostKernel t‖ ≤ C * Real.exp (ε * |t|) := by
  let M : ℝ := max 1 (Real.pi / (2 * ε) + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_eps : Real.pi / (2 * M) ≤ ε := by
    have h1 : Real.pi / (2 * ε) < M := by
      have : Real.pi / (2 * ε) + 1 ≤ M := le_max_right _ _
      linarith
    have h2 : Real.pi < M * (2 * ε) := (div_lt_iff₀ (by positivity)).1 h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hab := neg_pi_div_two_mul_le hM
  let I_bot : ℝ := ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
    ‖ghostExp (ghostBottomPoint M σ)‖
  let I_R : ℝ := ∫ τ in Ioi M, ‖ghostRightDeriv τ * ghostExp (ghostRightCurve τ)‖
  let I_L : ℝ := ∫ τ in Ioi M, ‖ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)‖
  have hI_bot_nonneg : 0 ≤ I_bot := intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  have hI_R_nonneg : 0 ≤ I_R := integral_nonneg fun _ ↦ norm_nonneg _
  have hI_L_nonneg : 0 ≤ I_L := integral_nonneg fun _ ↦ norm_nonneg _
  let C : ℝ := (2 * Real.pi)⁻¹ * (I_bot + I_R + I_L) + 1
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  rw [ghostKernel_eq_ghostDiff hM t, ghostDiff_apply, ghostContourIntegralCCW_def,
    ghostRawContourCCW_def]
  have hn_bot : ‖∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
      ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)‖ ≤
      I_bot * Real.exp (ε * |t|) := by
    have hc1 : ContinuousOn (fun σ : ℝ ↦
        ‖ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)‖)
        (Icc (-Real.pi / (2 * M)) (Real.pi / (2 * M))) :=
      (((ghostExp_continuous.comp (continuous_ghostBottomPoint M)).mul
        (((continuous_ghostBottomPoint M).mul continuous_const).cexp)).norm).continuousOn
    have hc2 : ContinuousOn (fun σ : ℝ ↦
        ‖ghostExp (ghostBottomPoint M σ)‖ * Real.exp (ε * |t|))
        (Icc (-Real.pi / (2 * M)) (Real.pi / (2 * M))) :=
      (((ghostExp_continuous.comp (continuous_ghostBottomPoint M)).norm).mul
        continuous_const).continuousOn
    calc
      ‖∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
          ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)‖
        ≤ ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
            ‖ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
            ‖ghostExp (ghostBottomPoint M σ)‖ * Real.exp (ε * |t|) := by
          refine intervalIntegral.integral_mono_on hab
            (hc1.mono (by rw [uIcc_of_le hab])).intervalIntegrable
            (hc2.mono (by rw [uIcc_of_le hab])).intervalIntegrable fun σ hσ ↦ ?_
          rw [norm_mul]
          have hσ_abs : |(ghostBottomPoint M σ).re| ≤ ε := by
            rw [ghostBottomPoint_re]
            exact (abs_le.2 ⟨by rw [neg_div] at hσ; exact hσ.1, hσ.2⟩).trans hM_eps
          exact mul_le_mul_of_nonneg_left (norm_cexp_mul_ofReal_le hσ_abs) (norm_nonneg _)
      _ = I_bot * Real.exp (ε * |t|) := intervalIntegral.integral_mul_const _ _
  have hn_R := norm_integral_ghostBranch_cexp_le ghostRightCurve ghostRightDeriv
    (fun _ hτ ↦ ghostRightCurve_re_abs_le hM hτ) (integrableOn_ghostRight_norm hM) hM_eps t
  have hn_L := norm_integral_ghostBranch_cexp_le ghostLeftCurve ghostLeftDeriv
    (fun _ hτ ↦ ghostLeftCurve_re_abs_le hM hτ) (integrableOn_ghostLeft_norm hM) hM_eps t
  rw [norm_mul, norm_inv_two_pi_I]
  calc
    (2 * Real.pi)⁻¹ * ‖(∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
        ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)) +
        (∫ τ in Ioi M, ghostRightDeriv τ *
          (ghostExp (ghostRightCurve τ) * Complex.exp (ghostRightCurve τ * t))) -
        (∫ τ in Ioi M, ghostLeftDeriv τ *
          (ghostExp (ghostLeftCurve τ) * Complex.exp (ghostLeftCurve τ * t)))‖
      ≤ (2 * Real.pi)⁻¹ * (I_bot * Real.exp (ε * |t|) + I_R * Real.exp (ε * |t|) +
          I_L * Real.exp (ε * |t|)) := by
          gcongr
          calc
            ‖_ + _ - _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_sub_le _ _
            _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
            _ ≤ (I_bot * Real.exp (ε * |t|) + I_R * Real.exp (ε * |t|)) +
                I_L * Real.exp (ε * |t|) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * (I_bot + I_R + I_L)) * Real.exp (ε * |t|) := by ring
    _ ≤ C * Real.exp (ε * |t|) := by dsimp [C]; nlinarith [Real.exp_pos (ε * |t|)]

private noncomputable def ghostMomentC (M : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ * ζ ^ n * Complex.exp (ζ * z))

private lemma norm_pow_mul_cexp_le {M τ : ℝ} (hM : 0 < M) (hτ : M ≤ τ) {ζ z₀ z : ℂ}
    (hζ : ‖ζ‖ ≤ Real.pi / (2 * M) + τ) (n : ℕ) (hz : z ∈ Metric.ball z₀ 1) :
    ‖ζ ^ n * Complex.exp (ζ * z)‖ ≤
      ((Real.pi / (2 * M) + 1) ^ n * Real.exp ((Real.pi / (2 * M)) * (‖z₀‖ + 1))) *
        Real.exp (((n : ℝ) + (‖z₀‖ + 1)) * τ) := by
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h2 := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at h2
    linarith
  have hτ_pos : 0 < τ := hM.trans_le hτ
  have h1_le_exp : (1 : ℝ) ≤ Real.exp τ := Real.one_le_exp hτ_pos.le
  have hτ_le_exp : τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
  have hcur_exp : ‖ζ‖ ≤ (Real.pi / (2 * M) + 1) * Real.exp τ := by
    calc
      ‖ζ‖ ≤ Real.pi / (2 * M) + τ := hζ
      _ ≤ (Real.pi / (2 * M)) * Real.exp τ + 1 * Real.exp τ := by
          gcongr
          · exact le_mul_of_one_le_right (by positivity) h1_le_exp
          · simpa using hτ_le_exp
      _ = (Real.pi / (2 * M) + 1) * Real.exp τ := by ring
  have hpow : ‖ζ‖ ^ n ≤ (Real.pi / (2 * M) + 1) ^ n * Real.exp ((n : ℝ) * τ) := by
    calc
      ‖ζ‖ ^ n ≤ ((Real.pi / (2 * M) + 1) * Real.exp τ) ^ n := by gcongr
      _ = (Real.pi / (2 * M) + 1) ^ n * (Real.exp τ) ^ n := mul_pow _ _ _
      _ = (Real.pi / (2 * M) + 1) ^ n * Real.exp ((n : ℝ) * τ) := by rw [← Real.exp_nat_mul]
  have hexp : ‖Complex.exp (ζ * z)‖ ≤
      Real.exp ((Real.pi / (2 * M)) * (‖z₀‖ + 1)) * Real.exp ((‖z₀‖ + 1) * τ) := by
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    calc
      (ζ * z).re ≤ ‖ζ * z‖ := Complex.re_le_norm _
      _ = ‖ζ‖ * ‖z‖ := norm_mul _ _
      _ ≤ (Real.pi / (2 * M) + τ) * (‖z₀‖ + 1) := by gcongr
      _ = (Real.pi / (2 * M)) * (‖z₀‖ + 1) + (‖z₀‖ + 1) * τ := by ring
  rw [norm_mul, norm_pow]
  calc
    ‖ζ‖ ^ n * ‖Complex.exp (ζ * z)‖
      ≤ ((Real.pi / (2 * M) + 1) ^ n * Real.exp ((n : ℝ) * τ)) *
          (Real.exp ((Real.pi / (2 * M)) * (‖z₀‖ + 1)) * Real.exp ((‖z₀‖ + 1) * τ)) := by gcongr
    _ = ((Real.pi / (2 * M) + 1) ^ n * Real.exp ((Real.pi / (2 * M)) * (‖z₀‖ + 1))) *
          Real.exp (((n : ℝ) + (‖z₀‖ + 1)) * τ) := by
        rw [mul_assoc, mul_left_comm (Real.exp ((n : ℝ) * τ)), ← mul_assoc _ (Real.exp _),
          ← Real.exp_add]
        ring_nf

/-- Integrability of `deriv τ * ghostExp (curve τ) * (curve τ)^n * exp (curve τ * z)` along a
branch of `γ_M`. -/
theorem integrableOn_ghostBranch_pow_cexp {M : ℝ} (hM : 0 < M) (curve deriv : ℝ → ℂ)
    (hcur_cont : ∀ τ ∈ Ici M, ContinuousAt curve τ)
    (hnorm : ∀ τ, M ≤ τ → ‖curve τ‖ ≤ Real.pi / (2 * M) + τ)
    (hint : ∀ (G : ℂ → ℂ) (A B : ℝ),
      ContinuousOn (fun τ ↦ G (curve τ)) (Ici M) →
      (∀ τ ∈ Ici M, ‖G (curve τ)‖ ≤ B * Real.exp (A * τ)) →
      IntegrableOn (fun τ ↦ deriv τ * (ghostExp (curve τ) * G (curve τ))) (Ioi M))
    (n : ℕ) (z : ℂ) :
    IntegrableOn (fun τ : ℝ ↦
      deriv τ * (ghostExp (curve τ) * (curve τ) ^ n * Complex.exp (curve τ * z))) (Ioi M) := by
  let A : ℝ := (n : ℝ) + (‖z‖ + 1)
  let B : ℝ := (Real.pi / (2 * M) + 1) ^ n * Real.exp ((Real.pi / (2 * M)) * (‖z‖ + 1))
  have hcont : ContinuousOn (fun τ : ℝ ↦ (curve τ) ^ n * Complex.exp (curve τ * z)) (Ici M) :=
    fun τ hτ ↦ (((hcur_cont τ hτ).pow n).mul
      (((hcur_cont τ hτ).mul continuousAt_const).cexp)).continuousWithinAt
  have h := hint (fun ζ : ℂ ↦ ζ ^ n * Complex.exp (ζ * z)) A B hcont fun τ hτ ↦
    norm_pow_mul_cexp_le hM hτ (hnorm τ hτ) n (Metric.mem_ball_self zero_lt_one)
  exact h.congr_fun (fun τ _ ↦ by ring) measurableSet_Ioi

private lemma hasDerivAt_ghostBranchMoment {M : ℝ} (hM : 0 < M) (curve deriv : ℝ → ℂ)
    (hcur_cont : ∀ τ ∈ Ici M, ContinuousAt curve τ)
    (hnorm : ∀ τ, M ≤ τ → ‖curve τ‖ ≤ Real.pi / (2 * M) + τ)
    (him : ∀ τ, (curve τ).im = τ)
    (hint : ∀ (G : ℂ → ℂ) (A B : ℝ),
      ContinuousOn (fun τ ↦ G (curve τ)) (Ici M) →
      (∀ τ ∈ Ici M, ‖G (curve τ)‖ ≤ B * Real.exp (A * τ)) →
      IntegrableOn (fun τ ↦ deriv τ * (ghostExp (curve τ) * G (curve τ))) (Ioi M))
    (n : ℕ) (z₀ : ℂ) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ τ in Ioi M,
        deriv τ * (ghostExp (curve τ) * (curve τ) ^ n * Complex.exp (curve τ * z)))
      (∫ τ in Ioi M,
        deriv τ * (ghostExp (curve τ) * (curve τ) ^ (n + 1) * Complex.exp (curve τ * z₀)))
      z₀ := by
  have hball_nhds : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  let F : ℂ → ℝ → ℂ := fun z τ ↦
    deriv τ * (ghostExp (curve τ) * (curve τ) ^ n * Complex.exp (curve τ * z))
  let F' : ℂ → ℝ → ℂ := fun z τ ↦
    deriv τ * (ghostExp (curve τ) * (curve τ) ^ (n + 1) * Complex.exp (curve τ * z))
  let A_bd : ℝ := ((n + 1 : ℕ) : ℝ) + (‖z₀‖ + 1)
  let B_bd : ℝ := (Real.pi / (2 * M) + 1) ^ (n + 1) *
    Real.exp ((Real.pi / (2 * M)) * (‖z₀‖ + 1))
  have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi M)) := by
    filter_upwards [hball_nhds] with z _
    exact (integrableOn_ghostBranch_pow_cexp hM curve deriv hcur_cont hnorm hint n
      z).aestronglyMeasurable
  have hint0 : Integrable (F z₀) (volume.restrict (Ioi M)) :=
    integrableOn_ghostBranch_pow_cexp hM curve deriv hcur_cont hnorm hint n z₀
  have hmeas' : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi M)) :=
    (integrableOn_ghostBranch_pow_cexp hM curve deriv hcur_cont hnorm hint (n + 1)
      z₀).aestronglyMeasurable
  have hbd_norm : Integrable (fun τ : ℝ ↦
      ‖deriv τ * (ghostExp (curve τ) *
        ((B_bd : ℂ) * Complex.exp ((A_bd : ℂ) * (curve τ).im)))‖)
      (volume.restrict (Ioi M)) := by
    have hcont : ContinuousOn (fun τ : ℝ ↦
        (B_bd : ℂ) * Complex.exp ((A_bd : ℂ) * (curve τ).im)) (Ici M) := by
      have hc : Continuous fun τ : ℝ ↦ (B_bd : ℂ) * Complex.exp ((A_bd : ℂ) * (curve τ).im) := by
        simp only [him]
        exact continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
      exact hc.continuousOn
    exact (hint (fun ζ : ℂ ↦ (B_bd : ℂ) * Complex.exp ((A_bd : ℂ) * ζ.im)) A_bd B_bd hcont
      fun τ _ ↦ by
        rw [him, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_exp, complex_mul_ofReal_re, Complex.ofReal_re]).norm
  have hbd : ∀ᵐ τ ∂(volume.restrict (Ioi M)), ∀ z ∈ Metric.ball z₀ 1,
      ‖F' z τ‖ ≤ ‖deriv τ * (ghostExp (curve τ) *
        ((B_bd : ℂ) * Complex.exp ((A_bd : ℂ) * (curve τ).im)))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ) z hz
    have hpow := norm_pow_mul_cexp_le hM hτ.le (hnorm τ hτ.le) (n + 1) hz
    dsimp [F']
    rw [mul_assoc (ghostExp (curve τ))]
    calc
      ‖deriv τ * (ghostExp (curve τ) * (curve τ ^ (n + 1) * Complex.exp (curve τ * z)))‖
        = ‖deriv τ‖ * (‖ghostExp (curve τ)‖ *
            ‖curve τ ^ (n + 1) * Complex.exp (curve τ * z)‖) := by rw [norm_mul, norm_mul]
      _ ≤ ‖deriv τ‖ * (‖ghostExp (curve τ)‖ * (B_bd * Real.exp (A_bd * τ))) := by gcongr
      _ = ‖deriv τ * (ghostExp (curve τ) *
            ((B_bd : ℂ) * Complex.exp ((A_bd : ℂ) * (curve τ).im)))‖ := by
          rw [norm_mul, norm_mul, him, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), Complex.norm_exp, complex_mul_ofReal_re,
            Complex.ofReal_re]
  have hdiff : ∀ᵐ τ ∂(volume.restrict (Ioi M)), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w : ℂ ↦ F w τ) (F' z τ) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ z _
    have hexp := (((hasDerivAt_id z).const_mul (curve τ)).cexp).const_mul
      (deriv τ * (ghostExp (curve τ) * (curve τ) ^ n))
    convert hexp using 1
    · ext w; dsimp [F]; ring
    · dsimp [F']; rw [pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hmeas hint0 hmeas' hbd
    hbd_norm hdiff).2

private lemma hasDerivAt_ghostMomentC {M : ℝ} (hM : 0 < M) (n : ℕ) (z₀ : ℂ) :
    HasDerivAt (ghostMomentC M n) (ghostMomentC M (n + 1) z₀) z₀ := by
  have hball_nhds : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  let a : ℝ := -Real.pi / (2 * M)
  let b : ℝ := Real.pi / (2 * M)
  have hab : a ≤ b := neg_pi_div_two_mul_le hM
  let F_bot : ℂ → ℝ → ℂ := fun z σ ↦
    ghostExp (ghostBottomPoint M σ) * (ghostBottomPoint M σ) ^ n *
      Complex.exp (ghostBottomPoint M σ * z)
  let F_bot' : ℂ → ℝ → ℂ := fun z σ ↦
    ghostExp (ghostBottomPoint M σ) * (ghostBottomPoint M σ) ^ (n + 1) *
      Complex.exp (ghostBottomPoint M σ * z)
  have hbot_cont' : ContinuousOn (fun σ : ℝ ↦
      ‖ghostExp (ghostBottomPoint M σ) * (ghostBottomPoint M σ) ^ (n + 1)‖ *
        Real.exp (‖ghostBottomPoint M σ‖ * (‖z₀‖ + 1))) (Icc a b) :=
    (((ghostExp_continuous.comp (continuous_ghostBottomPoint M)).mul
      ((continuous_ghostBottomPoint M).pow (n + 1))).norm.mul
      ((((continuous_ghostBottomPoint M).norm).mul continuous_const).rexp)).continuousOn
  obtain ⟨B_bot, hB_bot⟩ := isCompact_Icc.bddAbove_image hbot_cont'
  have hbot_deriv : HasDerivAt (fun z : ℂ ↦ ∫ σ in a..b, F_bot z σ)
      (∫ σ in a..b, F_bot' z₀ σ) z₀ := by
    have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F_bot z) (volume.restrict (Ioc a b)) := by
      filter_upwards [hball_nhds] with z _
      have hc : Continuous (F_bot z) :=
        ((ghostExp_continuous.comp (continuous_ghostBottomPoint M)).mul
          ((continuous_ghostBottomPoint M).pow n)).mul
          (((continuous_ghostBottomPoint M).mul continuous_const).cexp)
      exact hc.aestronglyMeasurable
    have hint0 : Integrable (F_bot z₀) (volume.restrict (Ioc a b)) := by
      have hc : Continuous (F_bot z₀) :=
        ((ghostExp_continuous.comp (continuous_ghostBottomPoint M)).mul
          ((continuous_ghostBottomPoint M).pow n)).mul
          (((continuous_ghostBottomPoint M).mul continuous_const).cexp)
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmeas' : AEStronglyMeasurable (F_bot' z₀) (volume.restrict (Ioc a b)) := by
      have hc : Continuous (F_bot' z₀) :=
        ((ghostExp_continuous.comp (continuous_ghostBottomPoint M)).mul
          ((continuous_ghostBottomPoint M).pow (n + 1))).mul
          (((continuous_ghostBottomPoint M).mul continuous_const).cexp)
      exact hc.aestronglyMeasurable
    have hbd : ∀ᵐ σ ∂(volume.restrict (Ioc a b)), ∀ z ∈ Metric.ball z₀ 1,
        ‖F_bot' z σ‖ ≤ max B_bot 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ z hz
      have hσIcc : σ ∈ Icc a b := Ioc_subset_Icc_self hσ
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at h2
        linarith
      have hle : ‖F_bot' z σ‖ ≤ ‖ghostExp (ghostBottomPoint M σ) *
          (ghostBottomPoint M σ) ^ (n + 1)‖ *
          Real.exp (‖ghostBottomPoint M σ‖ * (‖z₀‖ + 1)) := by
        dsimp [F_bot']
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        calc
          (ghostBottomPoint M σ * z).re ≤ ‖ghostBottomPoint M σ * z‖ := Complex.re_le_norm _
          _ = ‖ghostBottomPoint M σ‖ * ‖z‖ := norm_mul _ _
          _ ≤ ‖ghostBottomPoint M σ‖ * (‖z₀‖ + 1) :=
              mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
      exact hle.trans ((hB_bot ⟨σ, hσIcc, rfl⟩).trans (le_max_left _ _))
    have hdiff : ∀ᵐ σ ∂(volume.restrict (Ioc a b)), ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w : ℂ ↦ F_bot w σ) (F_bot' z σ) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ _ z _
      have hexp := (((hasDerivAt_id z).const_mul (ghostBottomPoint M σ)).cexp).const_mul
        (ghostExp (ghostBottomPoint M σ) * (ghostBottomPoint M σ) ^ n)
      convert hexp using 1
      · ext w; dsimp [F_bot]
      · dsimp [F_bot']; rw [pow_succ]; ring
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hmeas hint0 hmeas'
      hbd (integrable_const (max B_bot 0)) hdiff).2
    have heq_int : (fun z : ℂ ↦ ∫ σ in a..b, F_bot z σ) =
        fun z : ℂ ↦ ∫ σ in Ioc a b, F_bot z σ := by
      ext z; exact intervalIntegral.integral_of_le hab
    rw [heq_int, intervalIntegral.integral_of_le hab]
    exact hpar
  have hR_deriv := hasDerivAt_ghostBranchMoment hM ghostRightCurve ghostRightDeriv
    (fun τ hτ ↦ (hasDerivAt_ghostRightCurve (hM.trans_le hτ).ne').continuousAt)
    (fun τ hτ ↦ norm_ghostCurve_le hM hτ (ghostRightCurve_re_abs_le hM hτ)
      (ghostRightCurve_im τ))
    ghostRightCurve_im
    (fun _ _ _ hc hb ↦ integrableOn_ghostRight_of_exp_bound hM hc hb) n z₀
  have hL_deriv := hasDerivAt_ghostBranchMoment hM ghostLeftCurve ghostLeftDeriv
    (fun τ hτ ↦ (hasDerivAt_ghostLeftCurve (hM.trans_le hτ).ne').continuousAt)
    (fun τ hτ ↦ norm_ghostCurve_le hM hτ (ghostLeftCurve_re_abs_le hM hτ)
      (ghostLeftCurve_im τ))
    ghostLeftCurve_im
    (fun _ _ _ hc hb ↦ integrableOn_ghostLeft_of_exp_bound hM hc hb) n z₀
  convert ((hbot_deriv.add hR_deriv).sub hL_deriv).const_mul (2 * Real.pi * Complex.I)⁻¹ using 1
  · ext z
    simp only [ghostMomentC, ghostContourIntegralCCW_def, ghostRawContourCCW_def, a, b, F_bot]
    rfl
  · simp only [ghostMomentC, ghostContourIntegralCCW_def, ghostRawContourCCW_def, a, b, F_bot']

/-- `ghostKernel` is real-analytic (`ContDiff ℝ ⊤ ghostKernel`, hence smooth `C^∞`). -/
theorem contDiff_ghostKernel : ContDiff ℝ ⊤ ghostKernel := by
  have hdiffC : Differentiable ℂ (ghostMomentC 1 0) :=
    fun z ↦ (hasDerivAt_ghostMomentC zero_lt_one 0 z).differentiableAt
  have hcontC : ContDiff ℂ ⊤ (ghostMomentC 1 0) :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hdiffC.analyticAt z).contDiffAt (n := ⊤)
  have hcomp : ContDiff ℝ ⊤ (fun t : ℝ ↦ ghostMomentC 1 0 (t : ℂ)) :=
    (hcontC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have heq : ghostKernel = fun t : ℝ ↦ ghostMomentC 1 0 (t : ℂ) := by
    ext t
    simp [ghostKernel_apply, ghostDiff_apply, ghostMomentC]
  rwa [heq]

/-- `ghostKernel` is continuous on `ℝ`. -/
theorem continuous_ghostKernel : Continuous ghostKernel :=
  contDiff_ghostKernel.continuous

/-- For every `M > 0`, `n : ℕ`, and `t : ℝ`, the `n`-th derivative of `ghostKernel` is given by
`iteratedDeriv n ghostKernel t = (2πi)⁻¹ ∫_{γ_M^CCW} e^{e^{-ζ²}} ζⁿ e^{ζ t} dζ` (`thm:ghost`). -/
theorem iteratedDeriv_ghostKernel {M : ℝ} (hM : 0 < M) (n : ℕ) (t : ℝ) :
    iteratedDeriv n ghostKernel t =
      ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ * ζ ^ n * Complex.exp (ζ * t)) := by
  have heq0 : ghostKernel = fun x : ℝ ↦ ghostMomentC M 0 (x : ℂ) := by
    ext x
    rw [ghostKernel_eq_ghostDiff hM x, ghostDiff_apply]
    simp [ghostMomentC]
  suffices h : ∀ m : ℕ, iteratedDeriv m ghostKernel = fun x : ℝ ↦ ghostMomentC M m (x : ℂ) by
    simpa [ghostMomentC] using congrFun (h n) t
  intro m
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using heq0
  | succ m ih =>
    ext x
    rw [iteratedDeriv_succ, ih]
    exact ((hasDerivAt_ghostMomentC hM m (x : ℂ)).comp_ofReal).deriv

end Papers.arxiv_2604_04162
