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

public import Papers.arxiv_2604_04162.GhostTransition
public import Papers.arxiv_2604_04162.HeatEquationCore

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Inversion

/-!
# Ghost Nulltemperature Solution (`thm:moraldahistoria`)

This module formalizes Chung's nontrivial nulltemperature solution `ghostHeatSolution` built from
`ghostKernel` (Section 6, `eq:nulltempexample`, `eq:heatnonunique`, `thm:moraldahistoria`,
L1128–1143) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Eq. (29) (L1107–1108): `IsNulltemperature` (in `HeatEquationCore`).
  - Theorem 6.5 (L1114–1122): `thm_Harper` (in `HarperTheorem`).
  - Theorem 6.6 and Eq. (31) / unnumbered display
    (L1128–1143): `ghostHeatSolution`,
    `integrable_gaussian_mul_ghostKernel`, `ghostHeatSolution_eq_contour`,
    `ghostHeatSolution_eq_rotated_contour`, `contDiff_ghostHeatSolution`,
    `isNulltemperature_ghostHeatSolution`, `exists_pos_ghostHeatSolution_ne_zero`,
    `not_integrable_ghostKernel`, `thm_moraldahistoria`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

/-- The ghost nulltemperature function constructed from `ghostKernel` (`eq:nulltempexample`,
L1131–1134):
$H(x, t) = \int_{-\infty}^{+\infty} e^{-t \lambda^2 + i x \lambda} f(\lambda)\,d\lambda$
for $t > 0$, extended by $0$ for $t \le 0$. -/
noncomputable def ghostHeatSolution (x t : ℝ) : ℂ :=
  if t ≤ 0 then 0
  else ∫ lam : ℝ,
    Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) * ghostKernel lam

/-- Function-level unfolding of `ghostHeatSolution`. -/
theorem ghostHeatSolution_def :
    ghostHeatSolution = fun x t : ℝ ↦
      if t ≤ 0 then 0
      else ∫ lam : ℝ,
        Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
          ghostKernel lam := by
  unfold ghostHeatSolution; rfl

/-- Pointwise unfolding of `ghostHeatSolution`. -/
@[simp, grind =]
theorem ghostHeatSolution_apply (x t : ℝ) :
    ghostHeatSolution x t =
      if t ≤ 0 then 0
      else ∫ lam : ℝ,
        Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
          ghostKernel lam := by
  unfold ghostHeatSolution; rfl

private lemma ghostHeatSolution_of_nonpos {x t : ℝ} (ht : t ≤ 0) : ghostHeatSolution x t = 0 := by
  rw [ghostHeatSolution_apply, ite_eq_left_iff]; exact fun h ↦ absurd ht h

private lemma ghostHeatSolution_of_pos {x t : ℝ} (ht : 0 < t) :
    ghostHeatSolution x t = ∫ lam : ℝ,
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        ghostKernel lam := by
  rw [ghostHeatSolution_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.2 ht)

private lemma integrable_gaussian_shift {t ε : ℝ} (ht : 0 < t) :
    Integrable (fun lam : ℝ ↦ Real.exp (-t * lam ^ 2 + ε * |lam|)) volume := by
  refine ((integrable_exp_neg_mul_sq (half_pos ht)).const_mul
    (Real.exp (ε ^ 2 / (2 * t)))).mono' ((by fun_prop : Continuous fun lam : ℝ ↦
      Real.exp (-t * lam ^ 2 + ε * |lam|)).aestronglyMeasurable) (ae_of_all _ fun lam ↦ ?_)
  have hsq : ε * |lam| ≤ t / 2 * lam ^ 2 + ε ^ 2 / (2 * t) := by
    rw [← sub_nonneg, show t / 2 * lam ^ 2 + ε ^ 2 / (2 * t) - ε * |lam| =
      (t * |lam| - ε) ^ 2 / (2 * t) by rw [sub_sq, mul_pow, sq_abs]; field_simp [ht.ne']; ring]
    positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]; linarith

/-- For every `t > 0` and `x : ℝ`, the Gaussian-weighted `ghostKernel` integrand is integrable on
`ℝ`. -/
theorem integrable_gaussian_mul_ghostKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun lam : ℝ ↦
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        ghostKernel lam) volume := by
  obtain ⟨C, _, hbd⟩ := norm_ghostKernel_le zero_lt_one
  refine ((integrable_gaussian_shift ht (ε := 1)).const_mul C).mono'
    (((by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ))).mul
      continuous_ghostKernel).aestronglyMeasurable) (ae_of_all _ fun lam ↦ ?_)
  rw [norm_mul, Complex.norm_exp,
    show (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)).re = -t * lam ^ 2 by
      simp [sq]]
  exact (mul_le_mul_of_nonneg_left (hbd lam) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add])

private lemma two_pi_I_inv_mul_pi_div_cpow {t : ℝ} (ht : 0 < t) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((Real.pi : ℂ) / -(-(t : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * Real.pi * t) * Complex.I)⁻¹ := by
  have hcpow : ((Real.pi : ℂ) / -(-(t : ℂ))) ^ (1 / 2 : ℂ) =
      ((2 * Real.pi / Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ht.le), ← Real.sqrt_eq_rpow]
    congr 1; rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp [Real.sqrt_pos.2 Real.pi_pos, Real.sqrt_pos.2 ht]; rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hcpow]; push_cast
  field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero, Complex.ofReal_ne_zero.2 ht.ne',
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne', Complex.I_ne_zero]

private lemma ghostHeatSolution_contour_fubini {μ : Measure ℝ} [SFinite μ] {ε : ℝ}
    {w curve : ℝ → ℂ} (hw_int : Integrable (fun τ ↦ ‖w τ‖) μ)
    (hw_meas : AEStronglyMeasurable w μ) (hcur_meas : AEStronglyMeasurable curve μ)
    (hre_le : ∀ᵐ τ ∂μ, |(curve τ).re| ≤ ε) {x t : ℝ} (ht : 0 < t) :
    (∫ lam : ℝ, Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        ∫ τ : ℝ, w τ * Complex.exp (curve τ * lam) ∂μ) =
      ((Real.pi : ℂ) / -(-(t : ℂ))) ^ (1 / 2 : ℂ) * ∫ τ : ℝ, w τ *
        Complex.exp (-((x : ℂ) - Complex.I * curve τ) ^ 2 / (4 * (t : ℂ))) ∂μ ∧
    Integrable (fun lam : ℝ ↦
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        ∫ τ : ℝ, w τ * Complex.exp (curve τ * lam) ∂μ) volume := by
  have hint_prod : Integrable (Function.uncurry fun lam τ : ℝ ↦ w τ * Complex.exp
      (-(t : ℂ) * (lam : ℂ) ^ 2 + (curve τ + Complex.I * (x : ℂ)) * (lam : ℂ)))
      (volume.prod μ) := by
    refine ((integrable_gaussian_shift ht (ε := ε)).mul_prod hw_int).mono'
      (hw_meas.comp_snd.mul (Complex.continuous_exp.comp_aestronglyMeasurable
        (((by fun_prop : Continuous fun lam : ℝ ↦
          -(t : ℂ) * (lam : ℂ) ^ 2).aestronglyMeasurable.comp_fst).add
          ((hcur_meas.comp_snd.add aestronglyMeasurable_const).mul
            (Complex.continuous_ofReal.aestronglyMeasurable.comp_fst))))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hre_le] with ⟨lam, τ⟩ hτ
    rw [Function.uncurry_apply_pair, norm_mul, mul_comm (Real.exp _), Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have hre_e : (-(t : ℂ) * (lam : ℂ) ^ 2 + (curve τ + Complex.I * (x : ℂ)) * (lam : ℂ)).re =
        -t * lam ^ 2 + (curve τ).re * lam := by simp [sq]
    have h_re_lam : (curve τ).re * lam ≤ ε * |lam| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hτ (abs_nonneg _)))
    linarith [hre_e, h_re_lam]
  have hrew (lam : ℝ) : Complex.exp
      (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        ∫ τ : ℝ, w τ * Complex.exp (curve τ * lam) ∂μ = ∫ τ : ℝ, w τ * Complex.exp
          (-(t : ℂ) * (lam : ℂ) ^ 2 + (curve τ + Complex.I * (x : ℂ)) * (lam : ℂ)) ∂μ := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  refine ⟨?_, hint_prod.integral_prod_left.congr (ae_of_all _ fun lam ↦ (hrew lam).symm)⟩
  rw [integral_congr_ae (ae_of_all _ hrew), integral_integral_swap hint_prod, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hq := integral_cexp_quadratic (b := -(t : ℂ)) (by simpa using ht)
    (curve τ + Complex.I * (x : ℂ)) 0
  simp only [add_zero, zero_sub] at hq
  dsimp only; rw [integral_const_mul, hq, mul_left_comm]
  congr 2; rw [mul_comm Complex.I (x : ℂ), ← neg_sq_sub_I_mul_eq, mul_neg, div_neg, neg_neg]

private lemma continuousOn_ghostRightCurve {M : ℝ} (hM : 0 < M) :
    ContinuousOn ghostRightCurve (Ioi M) := fun _ (hτ : M < _) ↦
  (hasDerivAt_ghostRightCurve (hM.trans hτ).ne').continuousAt.continuousWithinAt

private lemma continuousOn_ghostLeftCurve {M : ℝ} (hM : 0 < M) :
    ContinuousOn ghostLeftCurve (Ioi M) := fun _ (hτ : M < _) ↦
  (hasDerivAt_ghostLeftCurve (hM.trans hτ).ne').continuousAt.continuousWithinAt

private lemma continuousOn_ghostRightDeriv {M : ℝ} (hM : 0 < M) :
    ContinuousOn ghostRightDeriv (Ioi M) := fun _ (hτ : M < _) ↦
  (continuousAt_ghostRightDeriv (hM.trans hτ).ne').continuousWithinAt

private lemma continuousOn_ghostLeftDeriv {M : ℝ} (hM : 0 < M) :
    ContinuousOn ghostLeftDeriv (Ioi M) := fun _ (hτ : M < _) ↦
  (continuousAt_ghostLeftDeriv (hM.trans hτ).ne').continuousWithinAt

/-- Contour integral representation of `ghostHeatSolution` (`eq:heatnonunique`, L1140). -/
theorem ghostHeatSolution_eq_contour {M : ℝ} (hM : 0 < M) {x t : ℝ} (ht : 0 < t) :
    ghostHeatSolution x t =
      (Real.sqrt (4 * Real.pi * t) * Complex.I)⁻¹ *
        ghostRawContourCCW M (fun ζ : ℂ ↦
          ghostExp ζ * Complex.exp (-((x : ℂ) - Complex.I * ζ) ^ 2 / (4 * (t : ℂ)))) := by
  let ε : ℝ := Real.pi / (2 * M); let a : ℝ := -Real.pi / (2 * M)
  have hab : a ≤ ε := by
    dsimp [a, ε]; rw [neg_div]; linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * M)]
  have hbotc : Continuous fun σ ↦ ghostExp (ghostBottomPoint M σ) :=
    ghostExp_continuous.comp (continuous_ghostBottomPoint M)
  obtain ⟨hbot_fub, hb1⟩ := ghostHeatSolution_contour_fubini (μ := volume.restrict (Ioc a ε))
    (ε := ε) (hbotc.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable
    hbotc.aestronglyMeasurable (continuous_ghostBottomPoint M).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ by
      have hIcc := Ioc_subset_Icc_self hσ
      dsimp [a, ε] at hIcc; rw [neg_div] at hIcc; rw [ghostBottomPoint_re]; exact abs_le.2 hIcc)
    (x := x) ht
  obtain ⟨hR_fub, hb2⟩ := ghostHeatSolution_contour_fubini (μ := volume.restrict (Ioi M))
    (ε := ε) (integrableOn_ghostRight_norm hM).integrable
    (((continuousOn_ghostRightDeriv hM).mul (ghostExp_continuous.comp_continuousOn
      (continuousOn_ghostRightCurve hM))).aestronglyMeasurable measurableSet_Ioi)
    ((continuousOn_ghostRightCurve hM).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ (hτ : M < _) ↦
      ghostRightCurve_re_abs_le hM hτ.le) (x := x) ht
  obtain ⟨hL_fub, hb3⟩ := ghostHeatSolution_contour_fubini (μ := volume.restrict (Ioi M))
    (ε := ε) (integrableOn_ghostLeft_norm hM).integrable
    (((continuousOn_ghostLeftDeriv hM).mul (ghostExp_continuous.comp_continuousOn
      (continuousOn_ghostLeftCurve hM))).aestronglyMeasurable measurableSet_Ioi)
    ((continuousOn_ghostLeftCurve hM).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ (hτ : M < _) ↦
      ghostLeftCurve_re_abs_le hM hτ.le) (x := x) ht
  rw [ghostHeatSolution_of_pos ht]
  let E : ℝ → ℂ := fun lam ↦
    Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ))
  let b1 : ℝ → ℂ := fun lam ↦ E lam *
    ∫ σ in Ioc a ε, ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * lam)
  let b2 : ℝ → ℂ := fun lam ↦ E lam * ∫ τ in Ioi M,
    (ghostRightDeriv τ * ghostExp (ghostRightCurve τ)) * Complex.exp (ghostRightCurve τ * lam)
  let b3 : ℝ → ℂ := fun lam ↦ E lam * ∫ τ in Ioi M,
    (ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)) * Complex.exp (ghostLeftCurve τ * lam)
  have hk_rew : (fun lam : ℝ ↦ E lam * ghostKernel lam) =
      fun lam : ℝ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((b1 lam + b2 lam) - b3 lam) := by
    ext lam; rw [ghostKernel_eq_ghostDiff hM, ghostDiff_apply, ghostContourIntegralCCW_def,
      ghostRawContourCCW_def, intervalIntegral.integral_of_le hab]
    dsimp only [a, ε, b1, b2, b3, E]; simp_rw [mul_assoc]; ring
  have hb12 : Integrable (fun lam ↦ b1 lam + b2 lam) volume := hb1.add hb2
  rw [hk_rew, integral_const_mul, integral_sub hb12 hb3, integral_add hb1 hb2,
    hbot_fub, hR_fub, hL_fub, ghostRawContourCCW_def, intervalIntegral.integral_of_le hab]
  dsimp only [a, ε]; simp_rw [mul_assoc (ghostRightDeriv _) _, mul_assoc (ghostLeftDeriv _) _]
  rw [← mul_add, ← mul_sub, ← mul_assoc, two_pi_I_inv_mul_pi_div_cpow ht]

/-- Chung's rotated contour formula (`thm:moraldahistoria`, L1141–1143) obtained via
$\omega = i \zeta$. -/
theorem ghostHeatSolution_eq_rotated_contour {M : ℝ} (hM : 0 < M) {x t : ℝ} (ht : 0 < t) :
    ghostHeatSolution x t =
      (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ *
        ((∫ σ in (Real.pi / (2 * M))..(-Real.pi / (2 * M)),
            Complex.I *
              (Complex.exp (Complex.exp ((Complex.I * ghostBottomPoint M σ) ^ 2)) *
                Complex.exp (-((x : ℂ) - Complex.I * ghostBottomPoint M σ) ^ 2 /
                  (4 * (t : ℂ))))) +
          (∫ τ in Ioi M,
            (Complex.I * ghostLeftDeriv τ) *
              (Complex.exp (Complex.exp ((Complex.I * ghostLeftCurve τ) ^ 2)) *
                Complex.exp (-((x : ℂ) - Complex.I * ghostLeftCurve τ) ^ 2 /
                  (4 * (t : ℂ))))) -
          (∫ τ in Ioi M,
            (Complex.I * ghostRightDeriv τ) *
              (Complex.exp (Complex.exp ((Complex.I * ghostRightCurve τ) ^ 2)) *
                Complex.exp (-((x : ℂ) - Complex.I * ghostRightCurve τ) ^ 2 /
                  (4 * (t : ℂ)))))) := by
  have hexp_eq : ∀ ζ : ℂ, Complex.exp (Complex.exp ((Complex.I * ζ) ^ 2)) = ghostExp ζ :=
    fun ζ ↦ by rw [ghostExp_def, mul_pow, Complex.I_sq, neg_one_mul]
  rw [ghostHeatSolution_eq_contour hM ht, ghostRawContourCCW_def,
    intervalIntegral.integral_symm (Real.pi / (2 * M)) (-Real.pi / (2 * M))]
  simp_rw [hexp_eq, mul_assoc (Complex.I : ℂ), intervalIntegral.integral_const_mul,
    integral_const_mul, show (Real.sqrt (4 * Real.pi * t) * Complex.I : ℂ)⁻¹ =
      (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ * (-Complex.I) by rw [mul_inv, Complex.inv_I, mul_comm]]
  ring

private lemma ghostHeatSolution_local_family (x₀ : ℝ) :
    ∃ Hloc : ℕ → ℝ → ℝ → ℂ,
      (∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t : ℝ, Hloc 0 x t = ghostHeatSolution x t) ∧
      IsLocalHeatFamily x₀ Hloc := by
  let M : ℝ := |x₀| + 4; have hM : 0 < M := by positivity
  let b : ℝ := Real.pi / (2 * M); let a : ℝ := -Real.pi / (2 * M)
  have hab : a ≤ b := by
    dsimp [a, b]; rw [neg_div]; linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * M)]
  have hpiM : b ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Real.pi_lt_four, abs_nonneg x₀])
  have hquad_re : ∀ ζ : ℂ, |ζ.re| ≤ b → M ≤ ζ.im →
      ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ((ζ + (x : ℂ) * Complex.I) ^ 2).re ≤ -(1 : ℝ) := by
    intro ζ hζre hζim x hx; rw [re_sq_add_mul_I]
    nlinarith [abs_le.1 (hζre.trans hpiM), (by linarith [hx.1, neg_abs_le x₀] : 3 ≤ x + ζ.im)]
  have hbotc : Continuous fun σ ↦ (-Complex.I) * ghostExp (ghostBottomPoint M σ) :=
    continuous_const.mul (ghostExp_continuous.comp (continuous_ghostBottomPoint M))
  have h1 := isLocalHeatFamily_of_norm (μ := volume.restrict (Ioc a b))
    (w := fun σ ↦ (-Complex.I) * ghostExp (ghostBottomPoint M σ)) (s := ghostBottomPoint M)
    one_pos zero_le_one hbotc.aestronglyMeasurable
    (continuous_ghostBottomPoint M).aestronglyMeasurable
    (hbotc.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable
    ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ by
      have hIcc := Ioc_subset_Icc_self hσ
      dsimp [a, b] at hIcc; rw [neg_div] at hIcc
      exact ⟨by rw [ghostBottomPoint_re]; exact (abs_le.2 hIcc).trans hpiM,
        hquad_re _ (by rw [ghostBottomPoint_re]; exact abs_le.2 hIcc)
          (by rw [ghostBottomPoint_im])⟩)
  have hside (c : ℂ) (cur der : ℝ → ℂ) (hcur : ContinuousOn cur (Ioi M))
      (hder : ContinuousOn der (Ioi M))
      (hint : IntegrableOn (fun τ ↦ ‖der τ * ghostExp (cur τ)‖) (Ioi M))
      (hre : ∀ τ, M ≤ τ → |(cur τ).re| ≤ b) (him : ∀ τ, (cur τ).im = τ) :
      IsLocalHeatFamily x₀ (fun m x t ↦ if t ≤ 0 then 0 else
        ∫ τ in Ioi M, (c * (der τ * ghostExp (cur τ))) * heatKernelK m (cur τ) x t) :=
    isLocalHeatFamily_of_norm (μ := volume.restrict (Ioi M)) one_pos zero_le_one
      ((continuous_const.continuousOn.mul (hder.mul (ghostExp_continuous.comp_continuousOn
        hcur))).aestronglyMeasurable measurableSet_Ioi)
      (hcur.aestronglyMeasurable measurableSet_Ioi)
      ((hint.integrable.const_mul ‖c‖).congr (ae_of_all _ fun _ ↦ (norm_mul _ _).symm))
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : M < τ) ↦
        ⟨(hre τ hτ.le).trans hpiM, hquad_re _ (hre τ hτ.le) (by rw [him τ]; exact hτ.le)⟩)
  have h2 := hside (-Complex.I) _ _ (continuousOn_ghostRightCurve hM)
    (continuousOn_ghostRightDeriv hM) (integrableOn_ghostRight_norm hM)
    (fun _ ↦ ghostRightCurve_re_abs_le hM) fun τ ↦ by rw [ghostRightCurve_im]
  have h3 := hside Complex.I _ _ (continuousOn_ghostLeftCurve hM)
    (continuousOn_ghostLeftDeriv hM) (integrableOn_ghostLeft_norm hM)
    (fun _ ↦ ghostLeftCurve_re_abs_le hM) fun τ ↦ by rw [ghostLeftCurve_im]
  refine ⟨_, fun x _ t ↦ ?_, (h1.add h2).add h3⟩
  by_cases ht0 : t ≤ 0
  · simp [ht0]
  have ht : 0 < t := lt_of_not_ge ht0
  have hpull {μ : Measure ℝ} {c r : ℂ} {g h : ℝ → ℂ} :
      (∫ u : ℝ, (c * g u) * (r * h u) ∂μ) = (c * r) * ∫ u : ℝ, g u * h u ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [ghostHeatSolution_eq_contour hM ht, ghostRawContourCCW_def,
    intervalIntegral.integral_of_le hab]
  simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, heatKernelK_zero, hpull,
    mul_assoc (ghostRightDeriv _), mul_assoc (ghostLeftDeriv _),
    show (Real.sqrt (4 * Real.pi * t) * Complex.I : ℂ)⁻¹ =
      (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ * (-Complex.I) by rw [mul_inv, Complex.inv_I, mul_comm]]
  dsimp only [a, b]; ring

/-- `ghostHeatSolution` is $C^\infty$-smooth on `ℝ × ℝ` (`thm:moraldahistoria`). -/
theorem contDiff_ghostHeatSolution :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ghostHeatSolution p.1 p.2) :=
  contDiff_of_local_heat_family ghostHeatSolution_local_family

/-- `ghostHeatSolution` is a nulltemperature function (`thm:moraldahistoria`). -/
theorem isNulltemperature_ghostHeatSolution : IsNulltemperature ghostHeatSolution :=
  isNulltemperature_of_local_heat_family (fun _ _ ↦ ghostHeatSolution_of_nonpos)
    ghostHeatSolution_local_family

/-- `ghostHeatSolution` is non-trivial on `ℝ × (0, ∞)` (`thm:moraldahistoria`). -/
theorem exists_pos_ghostHeatSolution_ne_zero :
    ∃ x t : ℝ, 0 < t ∧ ghostHeatSolution x t ≠ 0 := by
  by_contra hzero; push Not at hzero
  let g : ℝ → ℂ := fun lam : ℝ ↦ Complex.exp (-(lam : ℂ) ^ 2) * ghostKernel lam
  have hFg : 𝓕 g = 0 := by
    ext w; rw [Pi.zero_apply, Real.fourier_real_eq_integral_exp_smul]
    have hval := hzero (-2 * Real.pi * w) 1 zero_lt_one
    rw [ghostHeatSolution_of_pos zero_lt_one] at hval
    refine hval.symm ▸ integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
    dsimp only [g]; rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun lam : ℝ ↦ Complex.exp (-(lam : ℂ) ^ 2)).mul
      continuous_ghostKernel
  have hg_int : Integrable g volume := by
    simpa [g] using integrable_gaussian_mul_ghostKernel zero_lt_one 0
  have hg0 : g = 0 := hg_cont.eq_zero_of_fourier_eq_zero hg_int hFg
  exact iteratedDeriv_three_ghostKernel_zero_ne_zero (by
    rw [show ghostKernel = 0 from funext fun lam ↦
      (mul_eq_zero.1 (congrFun hg0 lam)).resolve_left (Complex.exp_ne_zero _)]; simp)

/-- `ghostKernel` is not Lebesgue integrable on `ℝ`, showing why the boundary value
`ghostHeatSolution x 0 = 0` must be understood via the contour-integral limit $t \to 0^+$ rather
than direct dominated convergence at $t = 0$. -/
theorem not_integrable_ghostKernel : ¬ Integrable ghostKernel volume := by
  intro hk_int
  have hbound (y : ℝ) : ‖ghostEntire ((y : ℂ) * Complex.I)‖ ≤ ∫ t : ℝ, ‖ghostKernel t‖ := by
    have hle (x : ℝ) (hx : 0 < x) (t : ℝ) :
        ‖Complex.exp (-((x : ℂ) + (y : ℂ) * Complex.I) * t) * ghostRightFn t‖ ≤
          ‖ghostKernel t‖ := by
      by_cases ht : 0 ≤ t
      · rw [ghostRightFn_of_nonneg ht, norm_mul, Complex.norm_exp,
          show (-((x : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -x * t by simp [Complex.mul_re]]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
      · rw [ghostRightFn_of_neg (lt_of_not_ge ht), mul_zero, norm_zero]; exact norm_nonneg _
    have hx_eq (x : ℝ) (hx : 0 < x) :
        ‖ghostEntire ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ∫ t : ℝ, ‖ghostKernel t‖ := by
      have hx_int : Integrable (fun t : ℝ ↦
          Complex.exp (-((x : ℂ) + (y : ℂ) * Complex.I) * t) * ghostRightFn t) volume :=
        hk_int.norm.mono' ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-((x : ℂ) + (y : ℂ) * Complex.I) * t)).aestronglyMeasurable.mul
          locallyIntegrable_ghostRightFn.aestronglyMeasurable) (ae_of_all _ (hle x hx))
      rw [tendsto_nhds_unique (ghostEntire_hasBilateralLaplace_right (by simpa using hx))
        ((hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_ghostRightFn _ _).1
          (hasBilateralLaplace_absContPrimitive_of_integrable locallyIntegrable_ghostRightFn
            hx_int))]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hx_int.norm hk_int.norm (hle x hx))
    have h0 := (((differentiable_ghostEntire.continuous.comp (Complex.continuous_ofReal.add
      (continuous_const (y := (y : ℂ) * Complex.I)))).norm).continuousAt
      (x := (0 : ℝ))).tendsto
    simp only [Function.comp_apply, Pi.add_apply, Complex.ofReal_zero, zero_add] at h0
    exact le_of_tendsto (h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun x (hx : x ∈ Ioi 0) ↦ hx_eq x hx))
  obtain ⟨y, hy⟩ := ((tendsto_ghostEntire_growth zero_lt_one zero_lt_one).eventually
    (eventually_gt_atTop (∫ t : ℝ, ‖ghostKernel t‖))).exists
  have hle : ‖ghostEntire ((y : ℂ) * Complex.I)‖ / Real.exp (1 * Real.exp (y / 1)) ≤
      ‖ghostEntire ((y : ℂ) * Complex.I)‖ :=
    div_le_self (norm_nonneg _) (Real.one_le_exp (by positivity))
  linarith [hbound y]

/-- **Ghost Nulltemperature Theorem** (`thm:moraldahistoria`, L1128–1143): `ghostHeatSolution` is
a non-trivial nulltemperature solution on $\mathbb{R} \times [0, +\infty)$. -/
theorem thm_moraldahistoria :
    IsNulltemperature ghostHeatSolution ∧ ∃ x t : ℝ, 0 < t ∧ ghostHeatSolution x t ≠ 0 :=
  ⟨isNulltemperature_ghostHeatSolution, exists_pos_ghostHeatSolution_ne_zero⟩

end Papers.arxiv_2604_04162
