module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Truncated Gaussian Bessel–Plancherel Inequality and Logarithmic-Phase Moment Bounds

This module proves the truncated Gaussian Bessel–Plancherel inequality on $[-R, R]$, the polar
logarithmic/arctangent phase decomposition of $(g (N^{-1} - 2\pi i \beta))^{-(\sigma + i t)}$,
and the dyadic change-of-variables Bessel bound with phase $\frac{1}{2} \log(1 + u^2)$.

## Main declarations

- `Papers.arxiv_2609_03961.setIntegral_Icc_norm_fourier_sq_le`
- `Papers.arxiv_2609_03961.logPhase`
- `Papers.arxiv_2609_03961.cpow_div_sub_two_pi_mul_I_eq`
- `Papers.arxiv_2609_03961.setIntegral_Icc_fourier_logPhase_le`

## Source correspondence

Section 6 (`sec:three`, harmonic-analytic Plancherel step for `\eqref{eq:BP-lemma4}`) of
`arXiv:2609.03961`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2609_03961

section GaussianPlancherel

/-- Continuity of the raw oscillatory integral $\xi \mapsto \int_{\mathbb{R}} h(t) e^{-i t \xi}\,dt$
for $h \in L^1(\mathbb{R})$. -/
theorem continuous_fourierTransform_raw {h : ℝ → ℂ} (hh : Integrable h) :
    Continuous fun ξ : ℝ ↦ ∫ t : ℝ, h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) := by
  refine MeasureTheory.continuous_of_dominated
    (fun _ ↦ hh.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun ξ ↦ Eventually.of_forall fun t ↦ ?_) hh.norm (Eventually.of_forall fun _ ↦ by fun_prop)
  have hre : (-Complex.I * (t : ℂ) * (ξ : ℂ)).re = 0 := by simp [mul_assoc]
  change ‖h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))‖ ≤ ‖h t‖
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]

/-- Truncated Gaussian Bessel–Plancherel inequality: for
$h \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and $R \ge 1$, the $L^2([-R, R])$ integral of
$\xi \mapsto \int_{\mathbb{R}} h(t) e^{-i t \xi}\,dt$ is bounded by
$2 \pi e \int_{\mathbb{R}} \|h(t)\|^2\,dt$. -/
theorem setIntegral_Icc_norm_fourier_sq_le {h : ℝ → ℂ} (hh1 : Integrable h)
    (hh2 : Integrable fun t : ℝ ↦ ‖h t‖ ^ 2) {R : ℝ} (hR : 1 ≤ R) :
    ∫ ξ in Set.Icc (-R) R,
        ‖∫ t : ℝ, h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))‖ ^ 2 ≤
      2 * Real.pi * Real.exp 1 * ∫ t : ℝ, ‖h t‖ ^ 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  set a : ℝ := 1 / R ^ 2 with ha_def; have ha_pos : 0 < a := by positivity
  let F : ℝ → ℂ := fun ξ ↦ ∫ t : ℝ, h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))
  have hF_cont : Continuous F := continuous_fourierTransform_raw hh1
  have hF_bdd : ∀ ξ : ℝ, ‖F ξ‖ ≤ ∫ t : ℝ, ‖h t‖ := fun ξ ↦
    (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <| Eventually.of_forall
      fun t ↦ by
        have hre : (-Complex.I * (t : ℂ) * (ξ : ℂ)).re = 0 := by simp [mul_assoc]
        change ‖h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))‖ = ‖h t‖
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hint_gauss : Integrable fun ξ : ℝ ↦ Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 :=
    ((integrable_exp_neg_mul_sq ha_pos).mul_const ((∫ t : ℝ, ‖h t‖) ^ 2)).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hF_cont.norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ (Real.norm_of_nonneg (by positivity)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_bdd ξ) 2)
          (Real.exp_pos _).le))
  have hstep1 : ∫ ξ in Set.Icc (-R) R, ‖F ξ‖ ^ 2 ≤
      Real.exp 1 * ∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 := by
    refine (setIntegral_mono_on (Continuous.pow hF_cont.norm 2).continuousOn.integrableOn_Icc
      (hint_gauss.const_mul (Real.exp 1)).integrableOn measurableSet_Icc fun ξ hξ ↦ ?_).trans
      ((MeasureTheory.integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        (MeasureTheory.setIntegral_le_integral hint_gauss
          (Eventually.of_forall fun _ ↦ by positivity)) (Real.exp_pos _).le))
    have hξ_sq : a * ξ ^ 2 ≤ 1 := by
      rw [ha_def, one_div_mul_eq_div, div_le_one (by positivity)]
      exact sq_le_sq.mpr (by rw [abs_of_pos hR_pos]; exact abs_le.mpr hξ)
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-a * ξ ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    change ‖F ξ‖ ^ 2 ≤ Real.exp 1 * (Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right hexp (sq_nonneg ‖F ξ‖)]
  let Φ : ℝ × ℝ → ℝ → ℂ := fun p ξ ↦ h p.1 * star (h p.2) *
    (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2))
  have hmeas_p : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖h p.1‖ * ‖h p.2‖) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (hh1.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hh1.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hΦ_int : Integrable (Function.uncurry Φ) := by
    have hmeas1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 * star (h q.1.2)) volume := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.volume_eq_prod ℝ ℝ]
      exact (hh1.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)).mul
        ((hh1.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)).star)
    refine ((hh1.norm.mul_prod hh1.norm).mul_prod (integrable_exp_neg_mul_sq ha_pos)).mono'
      (hmeas1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun q ↦ ?_)
    change ‖h q.1.1 * star (h q.1.2) *
      (Complex.exp (Complex.I * ((q.1.2 - q.1.1 : ℝ) : ℂ) * (q.2 : ℂ)) *
        Complex.exp (-(a : ℂ) * (q.2 : ℂ) ^ 2))‖ ≤ (‖h q.1.1‖ * ‖h q.1.2‖) * Real.exp (-a * q.2 ^ 2)
    have hre1 : (Complex.I * ((q.1.2 - q.1.1 : ℝ) : ℂ) * (q.2 : ℂ)).re = 0 := by simp [mul_assoc]
    have hre2 : (-(a : ℂ) * (q.2 : ℂ) ^ 2).re = -a * q.2 ^ 2 := by
      rw [show -(a : ℂ) * (q.2 : ℂ) ^ 2 = ((-a * q.2 ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    rw [norm_mul, norm_mul, norm_star, norm_mul, Complex.norm_exp, hre1, Real.exp_zero, one_mul,
      Complex.norm_exp, hre2]
  have hξ_eq : ∀ ξ : ℝ, ((Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ) = ∫ p : ℝ × ℝ, Φ p ξ :=
    fun ξ ↦ by
      have hstar : starRingEnd ℂ (F ξ) =
          ∫ s : ℝ, star (h s) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)) := by
        dsimp [F]; rw [← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        change starRingEnd ℂ (h s * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))) =
          star (h s) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))
        rw [map_mul, ← Complex.exp_conj]; congr 1; congr 1; simp
      have hint1 : Integrable fun t : ℝ ↦ h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) :=
        hh1.norm.mono' (hh1.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop)))
          (Eventually.of_forall fun t ↦ by
            have hre : (-Complex.I * (t : ℂ) * (ξ : ℂ)).re = 0 := by simp [mul_assoc]
            change ‖h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))‖ ≤ ‖h t‖
            rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one])
      have hint2 : Integrable fun s : ℝ ↦
          star (h s) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)) :=
        hh1.norm.mono' (hh1.aestronglyMeasurable.star.mul
          (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun s ↦ by
            have hre : (Complex.I * (s : ℂ) * (ξ : ℂ)).re = 0 := by simp [mul_assoc]
            change ‖star (h s) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))‖ ≤ ‖h s‖
            rw [norm_mul, norm_star, Complex.norm_exp, hre, Real.exp_zero, mul_one])
      have hprod_int := hint1.mul_prod hint2
      rw [Complex.ofReal_mul, Complex.ofReal_pow, (Complex.mul_conj' (F ξ)).symm, hstar]
      dsimp only [F]
      have hmul_in : (∫ t : ℝ, h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))) *
          (∫ s : ℝ, star (h s) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) =
          ∫ p : ℝ × ℝ, (h p.1 * Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ))) *
            (star (h p.2) * Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ))) := by
        rw [← integral_mul_const, integral_congr_ae (Eventually.of_forall fun t ↦
          (integral_const_mul (h t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))) _).symm)]
        rw [Measure.volume_eq_prod ℝ ℝ]
        exact (MeasureTheory.integral_prod _ hprod_int).symm
      rw [hmul_in, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp [Φ]; rw [Complex.ofReal_exp,
        show ((-a * ξ ^ 2 : ℝ) : ℂ) = -(a : ℂ) * (ξ : ℂ) ^ 2 by push_cast; ring]
      calc Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2) *
            ((h p.1 * Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ))) *
              (star (h p.2) * Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ))))
          = h p.1 * star (h p.2) * ((Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ)) *
              Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ))) *
                Complex.exp (-(a : ℂ) * (ξ : ℂ) ^ 2)) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 3; push_cast; ring
  have hinner_ξ : ∀ p : ℝ × ℝ, ‖∫ ξ : ℝ, Φ p ξ‖ ≤
      ‖h p.1‖ * ‖h p.2‖ * (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2)) :=
    fun p ↦ by
      dsimp only [Φ]; rw [integral_const_mul,
        fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha_pos) ((p.2 - p.1 : ℝ) : ℂ)]
      have hpa : (Real.pi : ℂ) / (a : ℂ) = ((Real.pi * R ^ 2 : ℝ) : ℂ) := by
        dsimp [a]; push_cast; field_simp [hR_pos.ne']
      have hpow_eq : ((Real.pi * R ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          ((Real.sqrt Real.pi * R : ℝ) : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR_pos.le]
      have hexp_eq : -((p.2 - p.1 : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ)) =
          ((-(R ^ 2 / 4) * (p.2 - p.1) ^ 2 : ℝ) : ℂ) := by
        dsimp [a]; push_cast; field_simp [hR_pos.ne']
      rw [hpa, hpow_eq, hexp_eq, norm_mul, norm_mul, norm_star, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_exp, ofReal_re]
  have hswap : ∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 ≤
      ∫ p : ℝ × ℝ, ‖h p.1‖ * ‖h p.2‖ *
        (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2)) := by
    have hnn : 0 ≤ ∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    have hC : ((∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, ∫ ξ : ℝ, Φ p ξ := by
      have hofR : ((∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ) =
          ∫ ξ : ℝ, ((Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ) :=
        (_root_.integral_ofReal (𝕜 := ℂ)).symm
      rw [hofR, integral_congr_ae (Eventually.of_forall hξ_eq)]
      have hi := hΦ_int; rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ] at hi
      exact (MeasureTheory.integral_integral_swap hi).symm
    have hdom_p : Integrable fun p : ℝ × ℝ ↦ ‖h p.1‖ * ‖h p.2‖ *
        (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2)) := by
      refine ((hh1.norm.mul_prod hh1.norm).mul_const (Real.sqrt Real.pi * R)).mono'
        (hmeas_p.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun p ↦ ?_)
      change ‖‖h p.1‖ * ‖h p.2‖ *
          (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2))‖ ≤
        (‖h p.1‖ * ‖h p.2‖) * (Real.sqrt Real.pi * R)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p.2 - p.1), sq_nonneg R])))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hΦ_left : Integrable (fun p : ℝ × ℝ ↦ ‖∫ ξ : ℝ, Φ p ξ‖) := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ] at hΦ_int; exact hΦ_int.integral_prod_left.norm
    calc ∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2
        = ‖((∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∫ p : ℝ × ℝ, ∫ ξ : ℝ, Φ p ξ‖ := by rw [hC]
      _ ≤ ∫ p : ℝ × ℝ, ‖∫ ξ : ℝ, Φ p ξ‖ := norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono_ae hΦ_left hdom_p (Eventually.of_forall hinner_ξ)
  have hgauss_s : ∀ t : ℝ,
      ∫ s : ℝ, Real.exp (-(R ^ 2 / 4) * (s - t) ^ 2) = 2 * Real.sqrt Real.pi / R := fun t ↦ by
    rw [MeasureTheory.integral_sub_right_eq_self (fun s : ℝ ↦ Real.exp (-(R ^ 2 / 4) * s ^ 2)) t,
      integral_gaussian (R ^ 2 / 4),
      show Real.pi / (R ^ 2 / 4) = Real.pi * (2 / R) ^ 2 by field_simp [hR_pos.ne']; ring,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]; ring
  have hgauss_t : ∀ s : ℝ,
      ∫ t : ℝ, Real.exp (-(R ^ 2 / 4) * (s - t) ^ 2) = 2 * Real.sqrt Real.pi / R := fun s ↦ by
    rw [← hgauss_s s]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp; congr 2; ring)
  let H₁ : ℝ × ℝ → ℝ := fun p ↦
    (‖h p.1‖ ^ 2 / 2) * (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2))
  let H₂ : ℝ × ℝ → ℝ := fun p ↦
    (‖h p.2‖ ^ 2 / 2) * (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2))
  have hint_half1 : Integrable H₁ := by
    rw [Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun t ↦ ((integrable_exp_neg_mul_sq
          (by positivity : 0 < R ^ 2 / 4)).comp_sub_right t
          |>.const_mul (Real.sqrt Real.pi * R)).const_mul (‖h t‖ ^ 2 / 2), ?_⟩
      refine (hh2.const_mul Real.pi).congr (Eventually.of_forall fun t ↦ ?_)
      change Real.pi * ‖h t‖ ^ 2 = ∫ y : ℝ, ‖H₁ (t, y)‖
      rw [show (fun y : ℝ ↦ ‖H₁ (t, y)‖) = fun y ↦ H₁ (t, y) from funext fun y ↦
        Real.norm_of_nonneg (by dsimp [H₁]; positivity)]
      dsimp [H₁]; rw [integral_const_mul, integral_const_mul, hgauss_s t]
      field_simp [hR_pos.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring
    · exact (((hh2.div_const 2).aestronglyMeasurable).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hint_half2 : Integrable H₂ := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hint_half1 ⊢
    exact hint_half1.swap.congr (Eventually.of_forall fun p ↦ by dsimp [H₁, H₂]; congr 3; ring)
  have halg_pi : ∀ x : ℝ, (x / 2) * (Real.sqrt Real.pi * R * (2 * Real.sqrt Real.pi / R)) =
      Real.pi * x := fun x ↦ by
    have h1 : Real.sqrt Real.pi * R * (2 * Real.sqrt Real.pi / R) = 2 * Real.pi := by
      field_simp [hR_pos.ne']; exact Real.sq_sqrt Real.pi_pos.le
    rw [h1]; ring
  have heval1 : ∫ p : ℝ × ℝ, H₁ p = Real.pi * ∫ t : ℝ, ‖h t‖ ^ 2 := by
    have hi := hint_half1; rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
    rw [MeasureTheory.integral_prod _ hi]; dsimp [H₁]
    simp_rw [integral_const_mul, hgauss_s, halg_pi]; exact integral_const_mul _ _
  have heval2 : ∫ p : ℝ × ℝ, H₂ p = Real.pi * ∫ t : ℝ, ‖h t‖ ^ 2 := by
    have hi := hint_half2; rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
    rw [MeasureTheory.integral_prod_symm _ hi]; dsimp [H₂]
    simp_rw [integral_const_mul, hgauss_t, halg_pi]; exact integral_const_mul _ _
  have hstep2 : ∫ p : ℝ × ℝ, ‖h p.1‖ * ‖h p.2‖ *
      (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2)) ≤
      2 * Real.pi * ∫ t : ℝ, ‖h t‖ ^ 2 := by
    have hpt_amgm : ∀ p : ℝ × ℝ, ‖h p.1‖ * ‖h p.2‖ *
        (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2)) ≤ H₁ p + H₂ p :=
      fun p ↦ by
        dsimp [H₁, H₂]; rw [← add_mul]
        exact mul_le_mul_of_nonneg_right
          (by linarith [sq_nonneg (‖h p.1‖ - ‖h p.2‖)]) (by positivity)
    have hdom_p : Integrable fun p : ℝ × ℝ ↦ ‖h p.1‖ * ‖h p.2‖ *
        (Real.sqrt Real.pi * R * Real.exp (-(R ^ 2 / 4) * (p.2 - p.1) ^ 2)) :=
      (hint_half1.add hint_half2).mono'
        (hmeas_p.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hpt_amgm p))
    exact (integral_mono_ae hdom_p (hint_half1.add hint_half2)
      (Eventually.of_forall hpt_amgm)).trans_eq
      ((integral_add (f := H₁) (g := H₂) hint_half1 hint_half2).trans
        (by rw [heval1, heval2]; ring))
  calc ∫ ξ in Set.Icc (-R) R, ‖F ξ‖ ^ 2
      ≤ Real.exp 1 * ∫ ξ : ℝ, Real.exp (-a * ξ ^ 2) * ‖F ξ‖ ^ 2 := hstep1
    _ ≤ Real.exp 1 * (2 * Real.pi * ∫ t : ℝ, ‖h t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hswap.trans hstep2) (Real.exp_pos _).le
    _ = 2 * Real.pi * Real.exp 1 * ∫ t : ℝ, ‖h t‖ ^ 2 := by ring

end GaussianPlancherel

section LogPhasePreliminaries

/-- Logarithmic phase $\frac{1}{2} \log(1 + u^2)$ arising from the modulus of $1 - i u$. -/
noncomputable def logPhase (u : ℝ) : ℝ := 1 / 2 * Real.log (1 + u ^ 2)

/-- Definitional unfolding lemma for `logPhase`. -/
theorem logPhase_def (u : ℝ) : logPhase u = 1 / 2 * Real.log (1 + u ^ 2) := by rfl

/-- Evenness `logPhase (-u) = logPhase u`. -/
@[simp]
theorem logPhase_neg (u : ℝ) : logPhase (-u) = logPhase u := by simp [logPhase_def]

/-- Continuity of `logPhase` on $\mathbb{R}$. -/
theorem continuous_logPhase : Continuous logPhase :=
  continuous_const.mul ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).log
    fun x ↦ ne_of_gt (by positivity))

/-- Continuity of $u \mapsto (1 + u^2)^p$ on $\mathbb{R}$ for every real exponent $p$. -/
theorem continuous_one_add_sq_rpow (p : ℝ) : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ p :=
  (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).rpow continuous_const
    fun x ↦ Or.inl (ne_of_gt (by positivity))

private lemma hasDerivAt_logPhase (u : ℝ) : HasDerivAt logPhase (u / (1 + u ^ 2)) u := by
  have h1p : 0 < 1 + u ^ 2 := by positivity
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u :=
    ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)).congr_deriv (by simp)
  exact ((hd.log h1p.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [h1p.ne'])

private lemma div_one_add_sq_le_arctan {y : ℝ} (hy : 0 ≤ y) :
    y / (1 + y ^ 2) ≤ Real.arctan y := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan x - x / (1 + x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have h1p : (1 : ℝ) + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).congr_deriv (by simp)
    exact (Real.hasDerivAt_arctan x |>.sub ((hasDerivAt_id x).div hd_den h1p)).congr_deriv
      (by dsimp; field_simp [h1p]; ring)
  have h0 : f 0 ≤ f y := monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
    (fun x ↦ by rw [(hderiv x).deriv]; positivity) hy
  dsimp [f] at h0; rw [Real.arctan_zero] at h0; norm_num at h0; linarith

/-- Dyadic Stirling–arctangent envelope bound: for $V \ge 1$ and $v \in [V, 2V]$,
$e^{-t \arctan v} e^{-\pi |t| / 2} \le e^{-|t| / (3 V)}$. -/
theorem exp_arctan_stirling_le {V : ℝ} (hV : 1 ≤ V) {v : ℝ} (hv : v ∈ Set.Icc V (2 * V))
    (t : ℝ) :
    Real.exp (-t * Real.arctan v) * Real.exp (-Real.pi * |t| / 2) ≤
      Real.exp (-|t| / (3 * V)) := by
  have hV_pos : 0 < V := zero_lt_one.trans_le hV
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, show -t / (3 * V) = -(1 / (3 * V)) * t by ring,
      show -Real.pi * t / 2 = -(Real.pi / 2) * t by ring]
    have harc_nn : 0 ≤ Real.arctan v := Real.arctan_nonneg.mpr (by linarith [hv.1])
    have hcoef : 1 / (3 * V) ≤ Real.pi / 2 :=
      ((div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3)
        (by linarith : (3 : ℝ) ≤ 3 * V))).trans (by linarith [Real.two_le_pi])
    nlinarith [mul_le_mul_of_nonneg_right hcoef ht, mul_nonneg ht harc_nn]
  · push Not at ht
    rw [abs_of_neg ht, show -(-t) / (3 * V) = -(1 / (3 * V)) * (-t) by ring]
    have hgap : 1 / (3 * V) ≤ Real.pi / 2 - Real.arctan v := by
      have hmono : Real.arctan v ≤ Real.arctan (2 * V) := Real.arctan_mono hv.2
      have hinv := Real.arctan_inv_of_pos (by positivity : 0 < 2 * V)
      have hy := div_one_add_sq_le_arctan (by positivity : 0 ≤ (2 * V)⁻¹)
      have hrat : 1 / (3 * V) ≤ (2 * V)⁻¹ / (1 + (2 * V)⁻¹ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (2 * V)⁻¹ * (3 * V) = 3 / 2 := by field_simp [hV_pos.ne']
        have h2 : (2 * V)⁻¹ ^ 2 ≤ 1 / 4 := by
          rw [inv_pow, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
        linarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ -t)]

/-- Cauchy–Schwarz inequality on a compact interval $[a, b]$ for continuous real functions. -/
theorem setIntegral_Icc_sq_le {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    (∫ v in Set.Icc a b, φ v) ^ 2 ≤ (b - a) * ∫ v in Set.Icc a b, (φ v) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hlt
    set I₁ : ℝ := ∫ v in Set.Icc a b, φ v
    have hint1 : IntegrableOn φ (Set.Icc a b) := hφ.integrableOn_Icc
    have hint2 : IntegrableOn (fun v ↦ φ v ^ 2) (Set.Icc a b) := (hφ.pow 2).integrableOn_Icc
    have hint_m : IntegrableOn (fun v ↦ (2 * (I₁ / L)) * φ v) (Set.Icc a b) := hint1.const_mul _
    have hint_c : IntegrableOn (fun _ : ℝ ↦ (I₁ / L) ^ 2) (Set.Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hnn : 0 ≤ ∫ v in Set.Icc a b, (φ v - I₁ / L) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have heval : ∫ v in Set.Icc a b, (φ v - I₁ / L) ^ 2 =
        (∫ v in Set.Icc a b, φ v ^ 2) - I₁ ^ 2 / L := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun v _ ↦ show (φ v - I₁ / L) ^ 2 =
          (φ v ^ 2 - (2 * (I₁ / L)) * φ v) + (I₁ / L) ^ 2 by ring),
        MeasureTheory.integral_add (f := fun v ↦ φ v ^ 2 - (2 * (I₁ / L)) * φ v)
          (g := fun _ ↦ (I₁ / L) ^ 2) (Integrable.sub hint2 hint_m) hint_c,
        MeasureTheory.integral_sub (f := fun v ↦ φ v ^ 2)
          (g := fun v ↦ (2 * (I₁ / L)) * φ v) hint2 hint_m,
        MeasureTheory.integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le hab,
        smul_eq_mul]
      field_simp [hL.ne']; ring
    rw [heval, sub_nonneg, div_le_iff₀ hL] at hnn; linarith

/-- Polar-phase factorization of $(g (N^{-1} - 2\pi i \beta))^{-(\sigma + i t)}$ into
$(g / N)^{-(\sigma + i t)}$, $\exp(-t \arctan(2\pi N \beta))$, and the logarithmic Fourier phase. -/
theorem cpow_div_sub_two_pi_mul_I_eq {g : ℕ} (hg : 1 ≤ g) {N : ℝ} (hN : 0 < N)
    (β σ t : ℝ) :
    ((((g : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)))) ^
        (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
      Complex.exp (((-σ * logPhase (2 * Real.pi * N * β) : ℝ) : ℂ) +
          Complex.I * (σ : ℂ) * (Real.arctan (2 * Real.pi * N * β) : ℂ)) *
        ((((g : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
          (Real.exp (-t * Real.arctan (2 * Real.pi * N * β)) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (logPhase (2 * Real.pi * N * β) : ℂ))) := by
  set u : ℝ := 2 * Real.pi * N * β; set r : ℝ := (g : ℝ) / N
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hg) hN
  set w : ℂ := 1 - (u : ℂ) * Complex.I
  have hw_re : w.re = 1 := by simp [w]
  have hw_im : w.im = -u := by simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw_re; exact zero_ne_one hw_re
  have hz_eq : (g : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)) = (r : ℂ) * w := by
    dsimp [r, w, u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hN.ne']
  have hw_norm : ‖w‖ = Real.sqrt (1 + u ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      hw_re, hw_im]; congr 1; ring
  have hw_arg : w.arg = -Real.arctan u := by
    rw [Complex.arg_of_re_nonneg (by linarith : 0 ≤ w.re), hw_im, hw_norm,
      show -u / Real.sqrt (1 + u ^ 2) = Real.sin (Real.arctan (-u)) by rw [Real.sin_arctan, neg_sq],
      Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le,
      Real.arctan_neg]
  have hlog_rw : Complex.log ((r : ℂ) * w) = (Real.log r : ℂ) +
      ((logPhase u : ℂ) - (Real.arctan u : ℂ) * Complex.I) := by
    rw [Complex.log, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.arg_real_mul w hr_pos, hw_norm, hw_arg,
      Real.log_mul hr_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity), logPhase]; push_cast; ring
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  rw [hz_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hw_ne),
    Complex.cpow_def_of_ne_zero hr_ne, hlog_rw, (Complex.ofReal_log hr_pos.le).symm,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; linear_combination (Real.arctan u : ℂ) * (t : ℂ) * Complex.I_sq

/-- Integrability of $t \mapsto (|t| + 8)^a e^{-b |t|}$ on $\mathbb{R}$ for $a \ge 0$ and
$b > 0$. -/
theorem integrable_abs_pow_mul_exp_neg {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) :
    Integrable fun t : ℝ ↦ (|t| + 8) ^ a * Real.exp (-b * |t|) := by
  set m : ℕ := ⌈a⌉₊; set K : ℝ := (2 / b) ^ m * (m.factorial : ℝ) * Real.exp (4 * b)
  have hexp_int : Integrable fun t : ℝ ↦ Real.exp (-(b / 2) * |t|) := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(b / 2) * |t|)) (Set.Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (half_pos hb)).congr_fun
        (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
    have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp (-(b / 2) * |-t|)) (Set.Ici (0 : ℝ)) :=
      (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp
        (hIoi.congr_fun (fun t _ ↦ by simp [abs_neg]) measurableSet_Ioi)
    have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-(b / 2) * |t|)) (Set.Iic (0 : ℝ)) := by
      have h1 := hIci.comp_neg
      rw [neg_Ici, neg_zero] at h1
      exact h1.congr_fun (fun t _ ↦ by dsimp; rw [neg_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  refine (hexp_int.const_mul K).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hfac := Real.pow_div_factorial_le_exp ((b / 2) * (|t| + 8)) (by positivity) m
  have hpow_eq : ((b / 2) * (|t| + 8)) ^ m = (|t| + 8) ^ m / (2 / b) ^ m := by
    rw [eq_div_iff (by positivity), ← mul_pow]; congr 1; field_simp [hb.ne']
  rw [hpow_eq, div_div, div_le_iff₀ (by positivity)] at hfac
  have hm : (|t| + 8) ^ a ≤ (|t| + 8) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil a)
  calc (|t| + 8) ^ a * Real.exp (-b * |t|)
      ≤ (Real.exp ((b / 2) * (|t| + 8)) * ((2 / b) ^ m * (m.factorial : ℝ))) *
          Real.exp (-b * |t|) :=
        mul_le_mul_of_nonneg_right (hm.trans hfac) (Real.exp_pos _).le
    _ = ((2 / b) ^ m * (m.factorial : ℝ)) * Real.exp (4 * b + (-(b / 2) * |t|)) := by
        calc _ = ((2 / b) ^ m * (m.factorial : ℝ)) *
              (Real.exp ((b / 2) * (|t| + 8)) * Real.exp (-b * |t|)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
    _ = K * Real.exp (-(b / 2) * |t|) := by dsimp [K]; rw [Real.exp_add]; ring

/-- Scaling moment bound $\int_{\mathbb{R}} |t|^j (|t| + 8)^{4\eta} e^{-2|t|/(3V)}\,dt
\ll_{j,\eta} V^{j + 1 + 4\eta}$ for $V \ge 1$. -/
theorem integral_pow_mul_abs_rpow_exp_le {η : ℝ} (hη : 0 < η) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : ℝ}, 1 ≤ V →
      Integrable (fun t : ℝ ↦ |t| ^ j * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))) ∧
        ∫ t : ℝ, |t| ^ j * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V)) ≤
          C * V ^ ((j : ℝ) + 1 + 4 * η) := by
  have hj_int : IntegrableOn
      (fun w : ℝ ↦ w ^ j * (w + 8) ^ (4 * η) * Real.exp (-(2 / 3) * w)) (Set.Ioi (0 : ℝ)) := by
    refine ((integrable_abs_pow_mul_exp_neg (by positivity : 0 ≤ 4 * η + j)
      (by norm_num : (0 : ℝ) < 2 / 3)).integrableOn (s := Set.Ioi (0 : ℝ))).mono'
      (ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    change ‖w ^ j * (w + 8) ^ (4 * η) * Real.exp (-(2 / 3) * w)‖ ≤
      (|w| + 8) ^ (4 * η + j) * Real.exp (-(2 / 3) * |w|)
    rw [abs_of_pos hw0, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc w ^ j * (w + 8) ^ (4 * η) ≤ (w + 8) ^ (j : ℝ) * (w + 8) ^ (4 * η) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0.le (by linarith) j) (by positivity)
      _ = (w + 8) ^ (4 * η + j) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  set C₀ : ℝ := max 1 (∫ w in Set.Ioi (0 : ℝ), w ^ j * (w + 8) ^ (4 * η) * Real.exp (-(2 / 3) * w))
  refine ⟨2 * C₀, by positivity, fun {V} hV ↦ ?_⟩
  have hV_pos : 0 < V := zero_lt_one.trans_le hV
  let g (t : ℝ) : ℝ := |t| ^ j * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))
  have hg_int : Integrable g := by
    refine (integrable_abs_pow_mul_exp_neg (by positivity : 0 ≤ 4 * η + j)
      (by positivity : 0 < 2 / (3 * V))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t ↦ ?_)
    change ‖g t‖ ≤ (|t| + 8) ^ (4 * η + j) * Real.exp (-(2 / (3 * V)) * |t|)
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]; dsimp [g]
    rw [show -(2 / (3 * V)) * |t| = -2 * |t| / (3 * V) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc |t| ^ j * (|t| + 8) ^ (4 * η) ≤ (|t| + 8) ^ (j : ℝ) * (|t| + 8) ^ (4 * η) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) (by linarith) j)
            (by positivity)
      _ = (|t| + 8) ^ (4 * η + j) := by
          rw [← Real.rpow_add (by linarith [abs_nonneg t])]; congr 1; ring
  refine ⟨hg_int, ?_⟩
  have himg : (fun w : ℝ ↦ V * w) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ mul_pos hV_pos hw,
      fun ht ↦ ⟨t / V, div_pos ht hV_pos, mul_div_cancel₀ t hV_pos.ne'⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi (fun w _ ↦ ((hasDerivAt_id w).const_mul V).hasDerivWithinAt)
    (mul_right_injective₀ hV_pos.ne').injOn g
  simp only [himg, id_eq, mul_one, abs_of_pos hV_pos, smul_eq_mul] at hsub
  have hsplit : ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hg_int.integrableOn hg_int.integrableOn]
    have hneg : ∫ t in Set.Iic (0 : ℝ), g t = ∫ t in Set.Ioi (0 : ℝ), g t := by
      rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self,
        show (fun t : ℝ ↦ Set.indicator (Set.Iic 0) g (-t)) = Set.indicator (Set.Ici 0) g from
          funext fun t ↦ by
            by_cases ht : 0 ≤ t
            · simp [Set.indicator_of_mem, Set.mem_Iic.mpr (neg_nonpos.mpr ht),
                Set.mem_Ici.mpr ht, g, abs_neg]
            · simp [Set.indicator_of_notMem, ht, show ¬ -t ≤ 0 by linarith],
        integral_indicator measurableSet_Ici]
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hneg]; ring
  have hpt : ∀ w ∈ Set.Ioi (0 : ℝ), V * g (V * w) ≤
      V ^ ((j : ℝ) + 1 + 4 * η) * (w ^ j * (w + 8) ^ (4 * η) * Real.exp (-(2 / 3) * w)) :=
    fun w hw ↦ by
      have hw0 : 0 < w := hw
      dsimp [g]; rw [abs_of_pos (mul_pos hV_pos hw0), mul_pow,
        show -2 * (V * w) / (3 * V) = -(2 / 3) * w by field_simp [hV_pos.ne']]
      have hvw : (V * w + 8) ^ (4 * η) ≤ V ^ (4 * η) * (w + 8) ^ (4 * η) := by
        rw [← Real.mul_rpow hV_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      have hv_exp : V * V ^ j * V ^ (4 * η) = V ^ ((j : ℝ) + 1 + 4 * η) := by
        conv_lhs =>
          rw [show V * V ^ j = V ^ (1 : ℝ) * V ^ (j : ℝ) by rw [Real.rpow_one, Real.rpow_natCast]]
        rw [← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]; congr 1; ring
      calc V * (V ^ j * w ^ j * (V * w + 8) ^ (4 * η) * Real.exp (-(2 / 3) * w))
          ≤ V * (V ^ j * w ^ j * (V ^ (4 * η) * (w + 8) ^ (4 * η)) * Real.exp (-(2 / 3) * w)) := by
            gcongr
        _ = (V * V ^ j * V ^ (4 * η)) * (w ^ j * (w + 8) ^ (4 * η) * Real.exp (-(2 / 3) * w)) := by
            ring
        _ = _ := by rw [hv_exp]
  have hVg_int : IntegrableOn (fun w : ℝ ↦ V * g (V * w)) (Set.Ioi (0 : ℝ)) := by
    refine (hj_int.const_mul (V ^ ((j : ℝ) + 1 + 4 * η))).mono'
      (Continuous.aestronglyMeasurable (by dsimp [g]; fun_prop)).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    change ‖V * g (V * w)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hV_pos.le (by dsimp [g]; positivity))]; exact hpt w hw
  have hIoi_bd : ∫ w in Set.Ioi (0 : ℝ), V * g (V * w) ≤ C₀ * V ^ ((j : ℝ) + 1 + 4 * η) :=
    (setIntegral_mono_on hVg_int (hj_int.const_mul _) measurableSet_Ioi hpt).trans
      ((MeasureTheory.integral_const_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans_eq (mul_comm _ _)))
  change ∫ t : ℝ, g t ≤ _; rw [hsplit, hsub]; linarith

/-- Dyadic logarithmic-phase Bessel bound on $[V, 2V]$ ($V \ge 1$) via the substitution
$\xi = \frac{1}{2} \log(1 + u^2)$ and `setIntegral_Icc_norm_fourier_sq_le`. -/
theorem setIntegral_Icc_fourier_logPhase_le {V : ℝ} (hV : 1 ≤ V) {h : ℝ → ℂ}
    (hh1 : Integrable h) (hh2 : Integrable fun t : ℝ ↦ ‖h t‖ ^ 2) :
    ∫ u in Set.Icc V (2 * V),
        ‖∫ t : ℝ, h t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2 ≤
      10 * Real.pi * Real.exp 1 * V * ∫ t : ℝ, ‖h t‖ ^ 2 := by
  have hV_pos : 0 < V := zero_lt_one.trans_le hV
  let F (y : ℝ) : ℂ := ∫ t : ℝ, h t * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))
  have hF_c : Continuous F := continuous_fourierTransform_raw hh1
  set R : ℝ := max 1 (logPhase (2 * V))
  have hξ_inj : Set.InjOn logPhase (Set.Icc V (2 * V)) :=
    StrictMonoOn.injOn fun a ha b hb hab ↦ by
      dsimp [logPhase]
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity)
        (by nlinarith [ha.1, hb.1])) (by norm_num)
  have hcont_rhs : Continuous fun u : ℝ ↦ |u / (1 + u ^ 2)| * ‖F (logPhase u)‖ ^ 2 :=
    (Continuous.abs (continuous_id.div (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2)
      fun u ↦ ne_of_gt (by positivity))).mul
      (Continuous.pow (hF_c.comp continuous_logPhase).norm 2)
  have h1 : ∫ u in Set.Icc V (2 * V), ‖F (logPhase u)‖ ^ 2 ≤
      5 * V * ∫ u in Set.Icc V (2 * V), |u / (1 + u ^ 2)| * ‖F (logPhase u)‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on
      (Continuous.pow (hF_c.comp continuous_logPhase).norm 2).continuousOn.integrableOn_Icc
      (hcont_rhs.const_mul (5 * V)).continuousOn.integrableOn_Icc measurableSet_Icc fun u hu ↦ ?_
    have h1p : 0 < 1 + u ^ 2 := by positivity
    have hfac : 1 ≤ 5 * V * (u / (1 + u ^ 2)) := by
      rw [mul_div_assoc', one_le_div h1p]; nlinarith [hu.1, hu.2]
    change ‖F (logPhase u)‖ ^ 2 ≤ 5 * V * (|u / (1 + u ^ 2)| * ‖F (logPhase u)‖ ^ 2)
    rw [abs_of_pos (div_pos (hV_pos.trans_le hu.1) h1p)]
    nlinarith [mul_le_mul_of_nonneg_right hfac (sq_nonneg ‖F (logPhase u)‖)]
  have himg_eq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun u _ ↦ (hasDerivAt_logPhase u).hasDerivWithinAt) hξ_inj (fun y : ℝ ↦ ‖F y‖ ^ 2)
  simp only [smul_eq_mul] at himg_eq
  have himg_sub : logPhase '' Set.Icc V (2 * V) ⊆ Set.Icc (-R) R := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(neg_nonpos.mpr (zero_le_one.trans (le_max_left _ _))).trans
        (mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith))),
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by nlinarith [hu.1, hu.2])) (by norm_num)).trans (le_max_right _ _)⟩
  calc ∫ u in Set.Icc V (2 * V), ‖F (logPhase u)‖ ^ 2
      ≤ 5 * V * ∫ y in logPhase '' Set.Icc V (2 * V), ‖F y‖ ^ 2 := by rw [himg_eq]; exact h1
    _ ≤ 5 * V * ∫ y in Set.Icc (-R) R, ‖F y‖ ^ 2 := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (Continuous.pow hF_c.norm 2).continuousOn.integrableOn_Icc
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall himg_sub))
        (by positivity)
    _ ≤ 5 * V * (2 * Real.pi * Real.exp 1 * ∫ t : ℝ, ‖h t‖ ^ 2) := mul_le_mul_of_nonneg_left
        (setIntegral_Icc_norm_fourier_sq_le hh1 hh2 (le_max_left _ _)) (by positivity)
    _ = 10 * Real.pi * Real.exp 1 * V * ∫ t : ℝ, ‖h t‖ ^ 2 := by ring

end LogPhasePreliminaries

end Papers.arxiv_2609_03961
