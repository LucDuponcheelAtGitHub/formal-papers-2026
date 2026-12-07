module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_19782.IntegralAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cauchy-Circle Residue Representation and Asymptotics of $b_n$

This module derives the Cauchy-circle integral representation for the simple-pole residue
$A_0(n)$ around $z = -17$ passing through the positive saddle point $-\sqrt{y_3}$ and proves
the asymptotic growth rates $|b_n|^{1/n} \to N_3$ and $\frac{\log |b_n|}{n} \to \log N_3$ for
$b_n = 2 A_0(n)$ from Proposition 2 (lines 368--383) of Yufei Bai, *The irrationality measure
of $\arctan(1/2)$ is at most $8.585166$* (`arXiv:2608.19782v1`).

## Main declarations

- `Papers.arxiv_2608_19782.coeffA_zero_eq_circle_integral`: Cauchy-circle contour integral
  representation of $A_0(n)$ along `saddleCirclePt θ`.
- `Papers.arxiv_2608_19782.eventually_arctanCoeffB_ne_zero`: eventual nonvanishing $b_n \ne 0$.
- `Papers.arxiv_2608_19782.tendsto_abs_arctanCoeffB_rpow`,
  `Papers.arxiv_2608_19782.tendsto_log_abs_arctanCoeffB_div`: root and logarithmic asymptotic
  rates $|b_n|^{1/n} \to N_3$ and $\frac{\log |b_n|}{n} \to \log N_3$.

## Source correspondence

- `main.tex`, lines 368, 380--382, Proposition 2 (part 2): `coeffA_zero_eq_circle_integral`,
  `eventually_arctanCoeffB_ne_zero`, `tendsto_abs_arctanCoeffB_rpow`,
  `tendsto_log_abs_arctanCoeffB_div`.

## Formalization Notes

- Statement discrepancy in Proposition 2 (`arXiv:2608.19782v1`, lines 368 and 370): the preprint
  displays $|N_3| = 2621725.228\dots$, whereas `saddleExtremum3 = |saddleFunReal saddleRoot3|`
  evaluates to $2621724.542431\dots < 2621725$ (`saddleExtremum3_bounds`,
  `saddleExtremum3_lt_printed`). Both `tendsto_abs_arctanCoeffB_rpow` and
  `tendsto_log_abs_arctanCoeffB_div` converge to the exact value `saddleExtremum3`.
-/

public section

namespace Papers.arxiv_2608_19782

open Complex Filter MeasureTheory Polynomial

private lemma periodic_integral_deriv_eq_zero {F : ℝ → ℂ} {f : ℝ → ℂ}
    (hper : F Real.pi = F (-Real.pi))
    (hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt F (f θ) θ)
    (hf : Continuous f) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.intervalIntegrable _ _),
    hper, sub_self]

private lemma hasDerivAt_inv_pow_add' {c : ℂ} {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : c + z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -1 / ((j : ℂ) * (c + w) ^ j)) (1 / (c + z) ^ (j + 1)) z := by
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : HasDerivAt (fun w : ℂ ↦ (c + w) ^ j) ((j : ℂ) * (c + z) ^ (j - 1) * 1) z :=
    HasDerivAt.pow ((hasDerivAt_id z).const_add c) j
  have hinv : HasDerivAt (fun w : ℂ ↦ ((c + w) ^ j)⁻¹)
      (-((j : ℂ) * (c + z) ^ (j - 1) * 1) / ((c + z) ^ j) ^ 2) z :=
    hp.inv (pow_ne_zero j hz)
  refine ((hinv.const_mul (-1 / (j : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv]; ring)).congr_deriv ?_
  have hpow1 : (c + z) ^ j = (c + z) ^ (j - 1) * (c + z) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hne1 : (c + z) ^ (j - 1) ≠ 0 := pow_ne_zero _ hz
  have hne2 : (c + z) ^ j ≠ 0 := pow_ne_zero _ hz
  have hne3 : (c + z) ^ (j + 1) ≠ 0 := pow_ne_zero _ hz
  rw [pow_succ (c + z) j, hpow1]; field_simp

private lemma hasDerivAt_inv_pow_sub' {c : ℂ} {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : c - z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ 1 / ((j : ℂ) * (c - w) ^ j)) (1 / (c - z) ^ (j + 1)) z := by
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : HasDerivAt (fun w : ℂ ↦ (c - w) ^ j) ((j : ℂ) * (c - z) ^ (j - 1) * (-1)) z :=
    HasDerivAt.pow ((hasDerivAt_id z).const_sub c) j
  have hinv : HasDerivAt (fun w : ℂ ↦ ((c - w) ^ j)⁻¹)
      (-((j : ℂ) * (c - z) ^ (j - 1) * (-1)) / ((c - z) ^ j) ^ 2) z :=
    hp.inv (pow_ne_zero j hz)
  refine ((hinv.const_mul (1 / (j : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv]; ring)).congr_deriv ?_
  have hpow1 : (c - z) ^ j = (c - z) ^ (j - 1) * (c - z) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hne1 : (c - z) ^ (j - 1) ≠ 0 := pow_ne_zero _ hz
  have hne2 : (c - z) ^ j ≠ 0 := pow_ne_zero _ hz
  have hne3 : (c - z) ^ (j + 1) ≠ 0 := pow_ne_zero _ hz
  rw [pow_succ (c - z) j, hpow1]; field_simp

private lemma saddleCirclePt_re (θ : ℝ) :
    (saddleCirclePt θ).re = -17 - saddleCircleRadius * Real.cos θ := by
  rw [saddleCirclePt_def, Complex.exp_ofReal_mul_I]
  simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re,
    Complex.ofReal_re, Complex.add_re, Complex.ofReal_im, Complex.I_im, mul_one, mul_zero,
    sub_zero, Complex.I_re, zero_mul, add_zero]

private lemma saddleCirclePt_add_seventeen_ne_zero (θ : ℝ) :
    17 + saddleCirclePt θ ≠ 0 := fun h0 ↦ by
  have hn := norm_saddleCirclePt_add_seventeen θ
  rw [add_comm, h0, norm_zero] at hn
  linarith [saddleCircleRadius_pos]

private lemma seventeen_sub_saddleCirclePt_mem_slitPlane (θ : ℝ) :
    17 - saddleCirclePt θ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  rw [Complex.sub_re, Complex.re_ofNat, saddleCirclePt_re]
  have hR_b := saddleCircleRadius_bounds
  nlinarith [hR_b.1, hR_b.2, Real.neg_one_le_cos θ]

private lemma seventeen_sub_saddleCirclePt_ne_zero (θ : ℝ) :
    17 - saddleCirclePt θ ≠ 0 :=
  Complex.slitPlane_ne_zero (seventeen_sub_saddleCirclePt_mem_slitPlane θ)

private lemma continuous_saddleCirclePt : Continuous saddleCirclePt := by
  have hfn : saddleCirclePt =
      fun θ : ℝ ↦ -17 - (saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    ext θ; exact saddleCirclePt_def θ
  rw [hfn]; fun_prop

private lemma hasDerivAt_saddleCirclePt (θ : ℝ) :
    HasDerivAt saddleCirclePt
      (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I))
      (I * Complex.exp ((θ : ℂ) * I)) θ := by
    have harg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const I
    exact ((Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp θ harg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hmul := hexp.const_mul (-(saddleCircleRadius : ℂ))
  have hadd := (hasDerivAt_const θ (-17 : ℂ)).add hmul
  refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv (by ring)
  rw [saddleCirclePt_def]; dsimp; rw [sub_eq_add_neg]; ring_nf

/-- Contour integral representation of the simple-pole residue $A_0(n)$ around $-17$ along the
Cauchy circle `saddleCirclePt θ` through $-\sqrt{y_3}$:
$A_0(n) = \frac{1}{2\pi} \int_{-\pi}^{\pi} R_n(z(\theta)) (-R e^{i\theta})\,d\theta$. -/
theorem coeffA_zero_eq_circle_integral (n : ℕ) :
    (coeffA n 0 : ℂ) = (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi,
        integrandR n (saddleCirclePt θ) *
          (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let R : ℝ := saddleCircleRadius
  let z : ℝ → ℂ := saddleCirclePt
  let dz : ℝ → ℂ := fun θ ↦ -(R : ℂ) * Complex.exp ((θ : ℂ) * I) * I
  let w : ℝ → ℂ := fun θ ↦ -(R : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hR_pos : 0 < R := saddleCircleRadius_pos
  have hz_deriv : ∀ θ : ℝ, HasDerivAt z (dz θ) θ := hasDerivAt_saddleCirclePt
  have hz_per : ∀ (G : ℂ → ℂ), G (z Real.pi) = G (z (-Real.pi)) := by
    intro G; congr 1; dsimp [z]
    rw [saddleCirclePt_def, saddleCirclePt_def]
    simp only [Complex.ofReal_neg, neg_mul, Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I]
  have h17p_ne : ∀ θ : ℝ, 17 + z θ ≠ 0 := saddleCirclePt_add_seventeen_ne_zero
  have h17m_slit : ∀ θ : ℝ, 17 - z θ ∈ Complex.slitPlane :=
    seventeen_sub_saddleCirclePt_mem_slitPlane
  have h17m_ne : ∀ θ : ℝ, 17 - z θ ≠ 0 := seventeen_sub_saddleCirclePt_ne_zero
  have hz_cont : Continuous z := continuous_saddleCirclePt
  have hpoly_zero : ∫ θ in (-Real.pi)..Real.pi,
      Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ = 0 := by
    let polyPrim : ℂ → ℂ := fun w ↦
      ∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
        ((quotPoly n).coeff m : ℂ) * w ^ (m + 1) / (m + 1 : ℂ)
    let Fp : ℝ → ℂ := fun θ ↦ polyPrim (z θ)
    have hF_deriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt Fp
        (Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ) θ := by
      intro θ _
      have hpoly : HasDerivAt polyPrim
          (Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n)) (z θ) := by
        have hsum : HasDerivAt polyPrim
            (∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
              ((quotPoly n).coeff m : ℂ) * (z θ) ^ m) (z θ) := by
          refine HasDerivAt.fun_sum fun m _ ↦ ?_
          have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          refine (((hasDerivAt_pow (m + 1) (z θ)).const_mul
            ((quotPoly n).coeff m : ℂ)).div_const (m + 1 : ℂ)).congr_deriv ?_
          push_cast; field_simp
        refine hsum.congr_deriv ?_
        rw [Polynomial.eval₂_eq_sum_range]; rfl
      exact ((hpoly.scomp θ (hz_deriv θ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hf_cont : Continuous (fun θ : ℝ ↦
        Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ) := by
      have hev : (fun θ : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ) =
          fun θ : ℝ ↦ Polynomial.eval (z θ) ((quotPoly n).map (Int.castRingHom ℂ)) * dz θ := by
        ext θ; simp [Polynomial.eval_map]
      rw [hev]
      exact ((((quotPoly n).map (Int.castRingHom ℂ)).continuous.comp hz_cont).mul
        (by dsimp [dz]; fun_prop))
    exact periodic_integral_deriv_eq_zero (hz_per (fun w ↦ polyPrim w)) hF_deriv hf_cont
  have hlogm_zero : ∫ θ in (-Real.pi)..Real.pi, (1 / (17 - z θ)) * dz θ = 0 := by
    let Fm : ℝ → ℂ := fun θ ↦ -Complex.log (17 - z θ)
    have hF_deriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt Fm ((1 / (17 - z θ)) * dz θ) θ := by
      intro θ _
      have hsub : HasDerivAt (fun t : ℝ ↦ 17 - z t) (-dz θ) θ :=
        ((hasDerivAt_const θ (17 : ℂ)).sub (hz_deriv θ)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hclog : HasDerivAt (fun t : ℝ ↦ Complex.log (17 - z t))
          ((17 - z θ)⁻¹ * (-dz θ)) θ :=
        ((Complex.hasDerivAt_log (h17m_slit θ)).comp θ hsub).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact (hclog.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hf_cont : Continuous (fun θ : ℝ ↦ (1 / (17 - z θ)) * dz θ) :=
      (Continuous.div continuous_const (continuous_const.sub hz_cont) h17m_ne).mul
        (by dsimp [dz]; fun_prop)
    exact periodic_integral_deriv_eq_zero (hz_per (fun w ↦ -Complex.log (17 - w))) hF_deriv hf_cont
  have hhi_zero : ∀ j : ℕ, 1 ≤ j →
      ∫ θ in (-Real.pi)..Real.pi,
        (1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ = 0 := by
    intro j hj
    let Fh : ℝ → ℂ := fun θ ↦
      -1 / ((j : ℂ) * (17 + z θ) ^ j) + 1 / ((j : ℂ) * (17 - z θ) ^ j)
    have hF_deriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt Fh ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ) θ := by
      intro θ _
      have hd1 := (hasDerivAt_inv_pow_add' hj (h17p_ne θ)).scomp θ (hz_deriv θ)
      have hd2 := (hasDerivAt_inv_pow_sub' hj (h17m_ne θ)).scomp θ (hz_deriv θ)
      exact (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
        (by simp [smul_eq_mul]; ring)
    have hf_cont : Continuous
        (fun θ : ℝ ↦ (1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ) :=
      ((Continuous.div continuous_const ((continuous_const.add hz_cont).pow (j + 1))
          fun θ ↦ pow_ne_zero _ (h17p_ne θ)).add
        (Continuous.div continuous_const ((continuous_const.sub hz_cont).pow (j + 1))
          fun θ ↦ pow_ne_zero _ (h17m_ne θ))).mul (by dsimp [dz]; fun_prop)
    exact periodic_integral_deriv_eq_zero
      (hz_per (fun w ↦ -1 / ((j : ℂ) * (17 + w) ^ j) + 1 / ((j : ℂ) * (17 - w) ^ j)))
      hF_deriv hf_cont
  have hj0_val : ∫ θ in (-Real.pi)..Real.pi, (1 / (17 + z θ)) * dz θ =
      (2 * Real.pi : ℂ) * Complex.I := by
    have hpt : ∀ θ : ℝ, (1 / (17 + z θ)) * dz θ = I := by
      intro θ
      have h17 : 17 + z θ = -(R : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        dsimp [z, R]; rw [saddleCirclePt_def]; ring
      rw [h17]; dsimp [dz]
      have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hexp_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      have hden_ne : -(R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hR_c) hexp_ne
      rw [one_div, inv_mul_eq_div, div_eq_iff hden_ne]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, real_smul]
    push_cast; ring
  have hpf_int : ∫ θ in (-Real.pi)..Real.pi, integrandR n (z θ) * dz θ =
      (coeffA n 0 : ℂ) * (2 * Real.pi : ℂ) * Complex.I := by
    have hcongr : ∀ θ : ℝ, integrandR n (z θ) * dz θ =
        Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ +
          ∑ j ∈ Finset.range (3 * n + 1), (coeffA n (j : ℤ) : ℂ) *
            ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ) := by
      intro θ
      rw [integrandR_eq_partial_fractions n (h17p_ne θ) (h17m_ne θ), add_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hpoly_int : IntervalIntegrable
        (fun θ : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ)
        volume (-Real.pi) Real.pi := by
      have hev : (fun θ : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℂ) (z θ) (quotPoly n) * dz θ) =
          fun θ : ℝ ↦ Polynomial.eval (z θ) ((quotPoly n).map (Int.castRingHom ℂ)) * dz θ := by
        ext θ; simp [Polynomial.eval_map]
      rw [hev]
      exact ((((quotPoly n).map (Int.castRingHom ℂ)).continuous.comp hz_cont).mul
        (by dsimp [dz]; fun_prop)).intervalIntegrable _ _
    have hterm_int : ∀ j : ℕ, IntervalIntegrable
        (fun θ : ℝ ↦ (coeffA n (j : ℤ) : ℂ) *
          ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ))
        volume (-Real.pi) Real.pi := fun j ↦
      (continuous_const.mul (((Continuous.div continuous_const
          ((continuous_const.add hz_cont).pow (j + 1)) fun θ ↦ pow_ne_zero _ (h17p_ne θ)).add
        (Continuous.div continuous_const ((continuous_const.sub hz_cont).pow (j + 1))
          fun θ ↦ pow_ne_zero _ (h17m_ne θ))).mul (by dsimp [dz]; fun_prop))).intervalIntegrable
        (-Real.pi) Real.pi
    have hsum_int : IntervalIntegrable
        (fun θ : ℝ ↦ ∑ j ∈ Finset.range (3 * n + 1), (coeffA n (j : ℤ) : ℂ) *
          ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ))
        volume (-Real.pi) Real.pi := by
      have hfn : (fun θ : ℝ ↦ ∑ j ∈ Finset.range (3 * n + 1), (coeffA n (j : ℤ) : ℂ) *
          ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ)) =
          ∑ j ∈ Finset.range (3 * n + 1), fun θ : ℝ ↦ (coeffA n (j : ℤ) : ℂ) *
            ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ) := by ext θ; simp
      exact hfn ▸ IntervalIntegrable.sum _ fun j _ ↦ hterm_int j
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add hpoly_int hsum_int, hpoly_zero, zero_add,
      intervalIntegral.integral_finsetSum (fun j _ ↦ hterm_int j)]
    have hrange : Finset.range (3 * n + 1) = insert 0 (Finset.Icc 1 (3 * n)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hhi_sum : ∑ j ∈ Finset.Icc 1 (3 * n), ∫ θ in (-Real.pi)..Real.pi,
        (coeffA n (j : ℤ) : ℂ) *
          ((1 / (17 + z θ) ^ (j + 1) + 1 / (17 - z θ) ^ (j + 1)) * dz θ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [intervalIntegral.integral_const_mul, hhi_zero j hj.1, mul_zero]
    rw [hhi_sum, add_zero]
    simp only [Nat.cast_zero, zero_add, pow_one]
    have hp0_int : IntervalIntegrable (fun θ : ℝ ↦ (1 / (17 + z θ)) * dz θ)
        volume (-Real.pi) Real.pi :=
      ((Continuous.div continuous_const (continuous_const.add hz_cont) h17p_ne).mul
        (by dsimp [dz]; fun_prop)).intervalIntegrable _ _
    have hm0_int : IntervalIntegrable (fun θ : ℝ ↦ (1 / (17 - z θ)) * dz θ)
        volume (-Real.pi) Real.pi :=
      ((Continuous.div continuous_const (continuous_const.sub hz_cont) h17m_ne).mul
        (by dsimp [dz]; fun_prop)).intervalIntegrable _ _
    have hsplit : (fun θ : ℝ ↦ (coeffA n 0 : ℂ) * ((1 / (17 + z θ) + 1 / (17 - z θ)) * dz θ)) =
        fun θ : ℝ ↦ (coeffA n 0 : ℂ) * ((1 / (17 + z θ)) * dz θ + (1 / (17 - z θ)) * dz θ) := by
      ext θ; ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hp0_int hm0_int,
      hj0_val, hlogm_zero, add_zero]; ring
  have hdz_eq : (fun θ : ℝ ↦ integrandR n (z θ) * dz θ) =
      fun θ : ℝ ↦ I * (integrandR n (z θ) * w θ) := by
    ext θ; dsimp [dz, w]; ring
  rw [hdz_eq, intervalIntegral.integral_const_mul] at hpf_int
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcancel : ∫ θ in (-Real.pi)..Real.pi, integrandR n (z θ) * w θ =
      (coeffA n 0 : ℂ) * (2 * Real.pi : ℂ) := by
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hpf_int)
  rw [show (fun θ : ℝ ↦ integrandR n (saddleCirclePt θ) *
        (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I))) =
      fun θ : ℝ ↦ integrandR n (z θ) * w θ from rfl, hcancel]
  field_simp

private lemma saddleCirclePt_sub_seventeen_ne_zero (θ : ℝ) :
    saddleCirclePt θ - 17 ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  rw [Complex.sub_re, Complex.re_ofNat, Complex.zero_re, saddleCirclePt_re] at hre
  have hR_b := saddleCircleRadius_bounds
  nlinarith [hR_b.2, Real.neg_one_le_cos θ]

private lemma circle_weight_bounds (θ : ℝ) :
    ‖(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
        (saddleCirclePt θ ^ 2 - 289)‖ ≤ 1 / 10 := by
  let R : ℝ := saddleCircleRadius
  have hR_b := saddleCircleRadius_bounds
  have hR_pos : 0 < R := saddleCircleRadius_pos
  have hp_ge : (10 : ℝ) ≤ ‖saddleCirclePt θ + 17‖ := by
    rw [norm_saddleCirclePt_add_seventeen]; linarith [hR_b.1]
  have hm_ge : (23 : ℝ) ≤ ‖saddleCirclePt θ - 17‖ := by
    have hre : (saddleCirclePt θ - 17).re ≤ -23 := by
      rw [Complex.sub_re, Complex.re_ofNat, saddleCirclePt_re]
      nlinarith [hR_b.1, hR_b.2, Real.neg_one_le_cos θ]
    calc (23 : ℝ) ≤ |(saddleCirclePt θ - 17).re| := by rw [abs_of_nonpos (by linarith)]; linarith
      _ ≤ ‖saddleCirclePt θ - 17‖ := Complex.abs_re_le_norm _
  have hnum : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden : (230 : ℝ) ≤ ‖saddleCirclePt θ ^ 2 - 289‖ := by
    rw [show saddleCirclePt θ ^ 2 - 289 = (saddleCirclePt θ + 17) * (saddleCirclePt θ - 17) by ring,
      norm_mul]
    nlinarith
  rw [norm_div, hnum, div_le_iff₀ (by positivity)]
  nlinarith [hR_b.2]

private noncomputable def circleWeight (θ : ℝ) : ℂ :=
  (saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (saddleCirclePt θ ^ 2 - 289)

private noncomputable def saddleCircleRatio (θ : ℝ) : ℂ :=
  saddleFunComplex (saddleCirclePt θ ^ 2) / (saddleExtremum3 : ℂ)

private lemma continuous_circleWeight : Continuous circleWeight := by
  unfold circleWeight
  refine Continuous.div (by fun_prop) ((continuous_saddleCirclePt.pow 2).sub continuous_const)
    fun θ ↦ ?_
  rw [show saddleCirclePt θ ^ 2 - 289 = (saddleCirclePt θ + 17) * (saddleCirclePt θ - 17) by ring]
  exact mul_ne_zero (by rw [add_comm]; exact saddleCirclePt_add_seventeen_ne_zero θ)
    (saddleCirclePt_sub_seventeen_ne_zero θ)

private lemma continuous_saddleCircleRatio : Continuous saddleCircleRatio := by
  unfold saddleCircleRatio
  refine Continuous.div ?_ continuous_const
    (fun _ ↦ Complex.ofReal_ne_zero.mpr saddleExtremum3_pos.ne')
  have hq_fn : (fun θ : ℝ ↦ saddleFunComplex (saddleCirclePt θ ^ 2)) =
      fun θ : ℝ ↦ saddleCirclePt θ ^ 2 *
        ((saddleCirclePt θ ^ 2) ^ 2 + 30 * saddleCirclePt θ ^ 2 + 289) ^ 2 /
        (saddleCirclePt θ ^ 2 - 289) ^ 3 := by
    ext θ; exact saddleFunComplex_def _
  have hz_cont : Continuous saddleCirclePt := continuous_saddleCirclePt
  refine Continuous.div ?_ (((hz_cont.pow 2).sub continuous_const).pow 3)
    fun θ ↦ pow_ne_zero 3 ?_
  · fun_prop
  · rw [show saddleCirclePt θ ^ 2 - 289 = (saddleCirclePt θ + 17) * (saddleCirclePt θ - 17) by ring]
    exact mul_ne_zero (by rw [add_comm]; exact saddleCirclePt_add_seventeen_ne_zero θ)
      (saddleCirclePt_sub_seventeen_ne_zero θ)

private lemma circle_weight_re_lower :
    ∃ δw > 0, ∀ θ : ℝ, |θ| ≤ δw → (1 / 1000 : ℝ) ≤ (circleWeight θ).re := by
  have hW0 : circleWeight 0 = ((saddleCircleRadius / (saddleRoot3 - 289) : ℝ) : ℂ) := by
    unfold circleWeight
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, saddleCirclePt_zero_sq]
    push_cast; rfl
  have hy3 := saddleRoot3_bounds
  have hR_b := saddleCircleRadius_bounds
  have hW0_lo : (1 / 50 : ℝ) < (circleWeight 0).re := by
    rw [hW0, Complex.ofReal_re, lt_div_iff₀ (by linarith [hy3.1])]
    nlinarith [hR_b.1, hy3.2]
  have hW_cont : Continuous (fun θ : ℝ ↦ (circleWeight θ).re) :=
    Complex.continuous_re.comp continuous_circleWeight
  obtain ⟨δw, hδw_pos, hδw⟩ := Metric.continuousAt_iff.mp hW_cont.continuousAt (1 / 100 : ℝ)
    (by norm_num)
  refine ⟨δw / 2, by positivity, fun θ hθ ↦ ?_⟩
  have hdist : dist θ 0 < δw := by
    rw [Real.dist_eq, sub_zero]
    linarith [hδw_pos]
  have hval := hδw hdist
  rw [Real.dist_eq, abs_lt] at hval
  linarith [hW0_lo, hval.1]

private lemma norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + (u - v) * v ^ n := by ring
    calc ‖u ^ (n + 1) - v ^ (n + 1)‖
        ≤ ‖u * (u ^ n - v ^ n)‖ + ‖(u - v) * v ^ n‖ := by rw [hid]; exact norm_add_le _ _
      _ = ‖u‖ * ‖u ^ n - v ^ n‖ + ‖u - v‖ * ‖v‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((n : ℝ) * ‖u - v‖) + ‖u - v‖ * 1 ^ n := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring

private lemma norm_arctanCoeffB_le_const (n : ℕ) :
    |(arctanCoeffB n : ℝ)| ≤ (1 / 5 : ℝ) * saddleExtremum3 ^ n := by
  rw [arctanCoeffB_def]
  have hc := coeffA_zero_eq_circle_integral n
  have hpt : ∀ θ : ℝ,
      ‖integrandR n (saddleCirclePt θ) * (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
        (1 / 10 : ℝ) * saddleExtremum3 ^ n := by
    intro θ
    rw [integrandR_eq_saddleFunComplex_pow]
    have h289 : (1 : ℂ) / (289 - saddleCirclePt θ ^ 2) = -((saddleCirclePt θ ^ 2 - 289)⁻¹) := by
      rw [one_div, ← inv_neg]; congr 1; ring
    have heq : (1 / (289 - saddleCirclePt θ ^ 2)) * (-saddleFunComplex (saddleCirclePt θ ^ 2)) ^ n *
          (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        circleWeight θ * (-saddleFunComplex (saddleCirclePt θ ^ 2)) ^ n := by
      unfold circleWeight
      rw [h289, div_eq_mul_inv]
      ring
    rw [heq, norm_mul, norm_pow, norm_neg]
    exact mul_le_mul (circle_weight_bounds θ)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_saddleFunComplex_saddleCirclePt_le θ) n)
      (by positivity) (by norm_num)
  have hnorm : ‖(coeffA n 0 : ℂ)‖ ≤ (1 / 10 : ℝ) * saddleExtremum3 ^ n := by
    rw [hc, norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ ↦ integrandR n (saddleCirclePt θ) *
        (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I)))
      (a := -Real.pi) (b := Real.pi) (C := (1 / 10 : ℝ) * saddleExtremum3 ^ n)
      (fun θ _ ↦ hpt θ)
    have hpi : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
    rw [hpi] at hint
    calc (1 / (2 * Real.pi)) *
          ‖∫ θ in (-Real.pi)..Real.pi, integrandR n (saddleCirclePt θ) *
            (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I))‖
        ≤ (1 / (2 * Real.pi)) * ((1 / 10 : ℝ) * saddleExtremum3 ^ n * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = (1 / 10 : ℝ) * saddleExtremum3 ^ n := by field_simp
  push_cast
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoeff : |(coeffA n 0 : ℝ)| ≤ (1 / 10 : ℝ) * saddleExtremum3 ^ n := by
    simpa [Complex.norm_real] using hnorm
  linarith

private lemma saddleCircleDecay_le_two : saddleCircleDecay ≤ 2 := by
  have hR := saddleCircleRadius_bounds
  have hy3 := saddleRoot3_bounds
  rw [saddleCircleDecay_def]
  have hQ : (570000 : ℝ) < saddleRoot3 ^ 2 + 30 * saddleRoot3 + 289 := by nlinarith [hy3.1]
  have hD : (451 : ℝ) < saddleRoot3 - 289 := by linarith [hy3.1]
  have hdc : 6 * saddleRoot3 ^ 2 - 2890 * saddleRoot3 - 26588 < 1130000 := by
    nlinarith [hy3.1, hy3.2]
  rw [div_le_iff₀ (mul_pos (quad_factor_pos _) (by linarith [hy3.1]))]
  have hR2 : saddleCircleRadius ^ 2 < 121 := by nlinarith [hR.1, hR.2]
  nlinarith [hdc, hR2, hQ, hD]

private lemma coeffA_zero_abs_rep (n : ℕ) :
    |((-1 : ℝ) ^ n * (coeffA n 0 : ℝ)) / saddleExtremum3 ^ n| =
      |(1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re| := by
  have hN3_pos : 0 < saddleExtremum3 := saddleExtremum3_pos
  have hc := coeffA_zero_eq_circle_integral n
  have hpt : ∀ θ : ℝ, integrandR n (saddleCirclePt θ) *
        (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      ((-1 : ℝ) ^ n : ℂ) * (saddleExtremum3 : ℂ) ^ n *
        (circleWeight θ * saddleCircleRatio θ ^ n) := by
    intro θ
    rw [integrandR_eq_saddleFunComplex_pow]
    have hsq : (-saddleFunComplex (saddleCirclePt θ ^ 2)) ^ n =
        ((-1 : ℝ) ^ n : ℂ) * (saddleExtremum3 : ℂ) ^ n * saddleCircleRatio θ ^ n := by
      unfold saddleCircleRatio
      have hN3_c : (saddleExtremum3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN3_pos.ne'
      rw [show -saddleFunComplex (saddleCirclePt θ ^ 2) =
          (-1 : ℂ) * (saddleExtremum3 : ℂ) *
            (saddleFunComplex (saddleCirclePt θ ^ 2) / (saddleExtremum3 : ℂ)) by field_simp]
      simp only [mul_pow, ← Complex.ofReal_pow]
      push_cast; ring
    rw [hsq]
    have h289 :
        (289 - saddleCirclePt θ ^ 2)⁻¹ * (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          (saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I) / (saddleCirclePt θ ^ 2 - 289) := by
      have hne : saddleCirclePt θ ^ 2 - 289 ≠ 0 := by
        rw [show saddleCirclePt θ ^ 2 - 289 =
            (saddleCirclePt θ + 17) * (saddleCirclePt θ - 17) by ring]
        exact mul_ne_zero (by rw [add_comm]; exact saddleCirclePt_add_seventeen_ne_zero θ)
          (saddleCirclePt_sub_seventeen_ne_zero θ)
      have hne2 : 289 - saddleCirclePt θ ^ 2 ≠ 0 := fun h0 ↦ hne (by linear_combination -h0)
      rw [eq_div_iff hne, mul_assoc, inv_mul_eq_iff_eq_mul₀ hne2]; ring
    unfold circleWeight
    rw [one_div]
    calc (289 - saddleCirclePt θ ^ 2)⁻¹ *
          (((-1 : ℝ) ^ n : ℂ) * (saddleExtremum3 : ℂ) ^ n * saddleCircleRatio θ ^ n) *
          (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I))
        = (((-1 : ℝ) ^ n : ℂ) * (saddleExtremum3 : ℂ) ^ n) *
            ((289 - saddleCirclePt θ ^ 2)⁻¹ *
              (-(saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I)) *
              saddleCircleRatio θ ^ n) := by ring
      _ = (((-1 : ℝ) ^ n : ℂ) * (saddleExtremum3 : ℂ) ^ n) *
            ((saddleCircleRadius : ℂ) * Complex.exp ((θ : ℂ) * I) / (saddleCirclePt θ ^ 2 - 289) *
              saddleCircleRatio θ ^ n) := by rw [h289]
  have hWQ_int : IntervalIntegrable
      (fun θ : ℝ ↦ circleWeight θ * saddleCircleRatio θ ^ n) volume (-Real.pi) Real.pi :=
    (continuous_circleWeight.mul (continuous_saddleCircleRatio.pow n)).intervalIntegrable _ _
  have hc_re : (coeffA n 0 : ℂ) =
      (((-1 : ℝ) ^ n * saddleExtremum3 ^ n / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ θ in (-Real.pi)..Real.pi, circleWeight θ * saddleCircleRatio θ ^ n) := by
    rw [hc]; simp_rw [hpt, intervalIntegral.integral_const_mul]
    push_cast; ring
  have hc_real : (coeffA n 0 : ℝ) =
      (-1 : ℝ) ^ n * saddleExtremum3 ^ n / (2 * Real.pi) *
        (∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re) := by
    have hr := congrArg Complex.re hc_re
    rw [Complex.ratCast_re] at hr
    have hre_int : (∫ θ in (-Real.pi)..Real.pi, circleWeight θ * saddleCircleRatio θ ^ n).re =
        ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re :=
      (intervalIntegral.intervalIntegral_re hWQ_int).symm
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_int] at hr
    exact hr
  have hsign_sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [show ((-1 : ℝ) ^ n * (coeffA n 0 : ℝ)) / saddleExtremum3 ^ n =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re by
    rw [hc_real, show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * saddleExtremum3 ^ n / (2 * Real.pi) *
        (∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re)) /
        saddleExtremum3 ^ n =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (saddleExtremum3 ^ n / saddleExtremum3 ^ n) *
        ((1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re) by ring,
      hsign_sq, div_self (pow_ne_zero n hN3_pos.ne')]; ring]

private lemma circle_integrand_away_bound (n : ℕ) {θ : ℝ} (h1 : 1 / 2 ≤ |θ|) (h2 : |θ| ≤ Real.pi) :
    |(circleWeight θ * saddleCircleRatio θ ^ n).re| ≤ (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n := by
  have hN3_pos : 0 < saddleExtremum3 := saddleExtremum3_pos
  have hq_le : ‖saddleCircleRatio θ‖ ≤ 99 / 100 := by
    unfold saddleCircleRatio
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN3_pos.le, div_le_iff₀ hN3_pos]
    exact norm_saddleFunComplex_saddleCirclePt_le_away h1 h2
  calc |(circleWeight θ * saddleCircleRatio θ ^ n).re|
      ≤ ‖circleWeight θ * saddleCircleRatio θ ^ n‖ := Complex.abs_re_le_norm _
    _ = ‖circleWeight θ‖ * ‖saddleCircleRatio θ‖ ^ n := by rw [norm_mul, norm_pow]
    _ ≤ (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n :=
        mul_le_mul (circle_weight_bounds θ) (pow_le_pow_left₀ (norm_nonneg _) hq_le n)
          (by positivity) (by norm_num)

private lemma circle_integrand_mid_bound {n : ℕ} (hn1 : 1 ≤ n)
    (h_half : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ 1 / 2)
    {θ : ℝ} (h1 : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ |θ|) (h2 : |θ| ≤ 1 / 2) :
    |(circleWeight θ * saddleCircleRatio θ ^ n).re| ≤
      (1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  have hN3_pos : 0 < saddleExtremum3 := saddleExtremum3_pos
  have hδn_pos : 0 < δn := by positivity
  have hq_quad : ‖saddleCircleRatio θ‖ ≤ 1 - 1 / 20 * θ ^ 2 := by
    unfold saddleCircleRatio
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN3_pos.le, div_le_iff₀ hN3_pos]
    simpa [mul_comm] using norm_saddleFunComplex_saddleCirclePt_le_quad h2
  have hδn_sq : δn ^ 2 ≤ θ ^ 2 := by nlinarith [sq_abs θ, h1, hδn_pos]
  have hq_δ : ‖saddleCircleRatio θ‖ ≤ 1 - (1 / 20) * δn ^ 2 := hq_quad.trans (by linarith)
  have hq_exp : (1 - (1 / 20) * δn ^ 2) ^ n ≤
      Real.exp (-(1 / 20) * (n : ℝ) * δn ^ 2) := by
    have hexp := Real.one_sub_div_pow_le_exp_neg (n := n) (t := (1 / 20) * (n : ℝ) * δn ^ 2)
      (by nlinarith [show δn ^ 2 ≤ 1 by nlinarith [h_half]])
    have heq : (1 - (1 / 20) * (n : ℝ) * δn ^ 2 / n) ^ n = (1 - (1 / 20) * δn ^ 2) ^ n := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [heq, show -((1 / 20 : ℝ) * (n : ℝ) * δn ^ 2) = -(1 / 20 : ℝ) * (n : ℝ) * δn ^ 2 by ring]
      at hexp
    exact hexp
  have hpow_exp : -(1 / 20 : ℝ) * (n : ℝ) * δn ^ 2 ≤
      -(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_half : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by linarith
    have hδn2 : ((n : ℝ) + 1) * δn ^ 2 = ((n : ℝ) + 1) ^ (1 / 5 : ℝ) := by
      dsimp [δn]
      have hpow1 : (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) ^ 2 =
          ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ) * 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hn1_pos.le]
      have hpow2 : ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ) * 2) =
          ((n : ℝ) + 1) ^ (1 + -(2 / 5 : ℝ) * 2) :=
        (Real.rpow_add hn1_pos _ _).symm
      rw [Real.rpow_one] at hpow2
      rw [hpow1, hpow2]; norm_num
    have hmul : (1 / 20 : ℝ) * (((n : ℝ) + 1) / 2) * δn ^ 2 ≤
        (1 / 20 : ℝ) * (n : ℝ) * δn ^ 2 := by
      have hsq : 0 ≤ δn ^ 2 := sq_nonneg δn
      nlinarith [hn_half]
    have hmid : (1 / 20 : ℝ) * (((n : ℝ) + 1) / 2) * δn ^ 2 =
        (1 / 40 : ℝ) * (((n : ℝ) + 1) * δn ^ 2) := by ring
    rw [hmid, hδn2] at hmul
    linarith
  calc |(circleWeight θ * saddleCircleRatio θ ^ n).re|
      ≤ ‖circleWeight θ * saddleCircleRatio θ ^ n‖ := Complex.abs_re_le_norm _
    _ = ‖circleWeight θ‖ * ‖saddleCircleRatio θ‖ ^ n := by rw [norm_mul, norm_pow]
    _ ≤ (1 / 10 : ℝ) * (1 - (1 / 20) * δn ^ 2) ^ n :=
        mul_le_mul (circle_weight_bounds θ) (pow_le_pow_left₀ (norm_nonneg _) hq_δ n)
          (by positivity) (by norm_num)
    _ ≤ (1 / 10 : ℝ) * Real.exp (-(1 / 20) * (n : ℝ) * δn ^ 2) :=
        mul_le_mul_of_nonneg_left hq_exp (by norm_num)
    _ ≤ (1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by gcongr

private lemma circle_core_err_bound {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hq_tay : ∀ θ : ℝ, |θ| ≤ 1 / 4 →
      ‖saddleCircleRatio θ - (1 - (saddleCircleDecay : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C₀ * |θ| ^ 3)
    (n : ℕ) (h_q : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ 1 / 4)
    (h_a : saddleCircleDecay * (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) ^ 2 ≤ 1 / 2) :
    |(∫ θ in (-((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))..(((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))),
        (circleWeight θ * saddleCircleRatio θ ^ n).re) -
      ∫ θ in (-((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))..(((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))),
        (circleWeight θ).re * (1 - saddleCircleDecay * θ ^ 2) ^ n| ≤
      (1 / 5 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)) := by
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  let α : ℝ := saddleCircleDecay
  let f : ℝ → ℝ := fun θ ↦ (circleWeight θ * saddleCircleRatio θ ^ n).re
  let g_core : ℝ → ℝ := fun θ ↦ (circleWeight θ).re * (1 - α * θ ^ 2) ^ n
  have hδn_pos : 0 < δn := by positivity
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_circleWeight.mul (continuous_saddleCircleRatio.pow n))
  have hg_cont : Continuous g_core :=
    (Complex.continuous_re.comp continuous_circleWeight).mul (by fun_prop)
  have hnorm_q : ∀ θ : ℝ, ‖saddleCircleRatio θ‖ ≤ 1 := fun θ ↦ by
    unfold saddleCircleRatio
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg saddleExtremum3_pos.le,
      div_le_one saddleExtremum3_pos]
    exact norm_saddleFunComplex_saddleCirclePt_le θ
  have hsub_int :
      (∫ θ in (-δn)..δn, f θ) - ∫ θ in (-δn)..δn, g_core θ =
        ∫ θ in (-δn)..δn, (f θ - g_core θ) :=
    (intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _)).symm
  change |(∫ θ in (-δn)..δn, f θ) - ∫ θ in (-δn)..δn, g_core θ| ≤ _
  rw [hsub_int]
  have hpt_err : ∀ θ ∈ Set.Ioc (-δn) δn,
      |f θ - g_core θ| ≤ (1 / 10 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
    intro θ hθ
    have hθ_abs : |θ| ≤ δn := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hθ_q : |θ| ≤ 1 / 4 := hθ_abs.trans h_q
    have hv_nn : 0 ≤ 1 - α * θ ^ 2 := by
      have hsq : θ ^ 2 ≤ δn ^ 2 := by
        rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
      have hα_nn : 0 ≤ α := saddleCircleDecay_pos.le
      nlinarith [h_a]
    have hv_le : ‖((1 - α * θ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hv_nn]
      have hα_nn : 0 ≤ α := saddleCircleDecay_pos.le
      nlinarith [sq_nonneg θ]
    have hdiff_pow : ‖saddleCircleRatio θ ^ n - ((1 - α * θ ^ 2 : ℝ) : ℂ) ^ n‖ ≤
        (n : ℝ) * (C₀ * |θ| ^ 3) := by
      refine (norm_pow_sub_pow_le (hnorm_q θ) hv_le n).trans ?_
      have htay : ‖saddleCircleRatio θ - ((1 - α * θ ^ 2 : ℝ) : ℂ)‖ ≤ C₀ * |θ| ^ 3 := by
        simpa [α] using hq_tay θ hθ_q
      exact mul_le_mul_of_nonneg_left htay (by positivity)
    have hθ3 : |θ| ^ 3 ≤ δn ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 3
    have hn_δ3 : (n : ℝ) * δn ^ 3 ≤ ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hid : ((n : ℝ) + 1) * δn ^ 3 = ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
        dsimp [δn]
        have h1 : (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) ^ 3 =
            ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ) * 3) := by
          rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) 3,
            ← Real.rpow_mul hn1_pos.le]
          push_cast; rfl
        have h2 : ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ) * 3) =
            ((n : ℝ) + 1) ^ (1 + -(2 / 5 : ℝ) * 3) :=
          (Real.rpow_add hn1_pos _ _).symm
        rw [Real.rpow_one] at h2
        rw [h1, h2]; norm_num
      nlinarith [pow_nonneg hδn_pos.le 3]
    have hfg_eq : f θ - g_core θ =
        (circleWeight θ * (saddleCircleRatio θ ^ n - ((1 - α * θ ^ 2 : ℝ) : ℂ) ^ n)).re := by
      dsimp [f, g_core]
      have hre_c : (circleWeight θ * (((1 - α * θ ^ 2 : ℝ) : ℂ) ^ n)).re =
          (circleWeight θ).re * (1 - α * θ ^ 2) ^ n := by
        rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      rw [mul_sub, Complex.sub_re, hre_c]
    calc |f θ - g_core θ|
        ≤ ‖circleWeight θ * (saddleCircleRatio θ ^ n - ((1 - α * θ ^ 2 : ℝ) : ℂ) ^ n)‖ := by
          rw [hfg_eq]; exact Complex.abs_re_le_norm _
      _ = ‖circleWeight θ‖ * ‖saddleCircleRatio θ ^ n - ((1 - α * θ ^ 2 : ℝ) : ℂ) ^ n‖ :=
          norm_mul _ _
      _ ≤ (1 / 10 : ℝ) * ((n : ℝ) * (C₀ * δn ^ 3)) :=
          mul_le_mul (circle_weight_bounds θ)
            (hdiff_pow.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hθ3 hC₀_pos.le) (by positivity)))
            (norm_nonneg _) (by norm_num)
      _ ≤ (1 / 10 : ℝ) * (C₀ * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) := by
          have h1 : (n : ℝ) * (C₀ * δn ^ 3) ≤ C₀ * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
            rw [show (n : ℝ) * (C₀ * δn ^ 3) = C₀ * ((n : ℝ) * δn ^ 3) by ring]
            exact mul_le_mul_of_nonneg_left hn_δ3 hC₀_pos.le
          linarith
      _ = (1 / 10 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ : ℝ ↦ f θ - g_core θ) (a := -δn) (b := δn)
    (C := (1 / 10 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)))
    (fun θ hθ ↦ by rw [Set.uIoc_of_le (by linarith)] at hθ; exact hpt_err θ hθ)
  have hlen : |δn - -δn| = 2 * δn := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  have hprod : ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) * δn = ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [δn]; rw [← Real.rpow_add hn1_pos]; norm_num
  rw [hlen] at hint_le
  calc |∫ θ in (-δn)..δn, f θ - g_core θ|
      ≤ ((1 / 10 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) * (2 * δn) := hint_le
    _ = (1 / 5 : ℝ) * C₀ * (((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) * δn) := by ring
    _ = (1 / 5 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)) := by rw [hprod]

private lemma circle_core_lower_bound {δw : ℝ}
    (hW_re : ∀ θ : ℝ, |θ| ≤ δw → (1 / 1000 : ℝ) ≤ (circleWeight θ).re)
    (n : ℕ) (h1 : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))
    (h_dw : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ δw)
    (h_a : saddleCircleDecay * (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) ^ 2 ≤ 1 / 2)
    (h_div : saddleCircleDecay / ((n : ℝ) + 1) ≤ 1 / 2) :
    (1 / 500 : ℝ) * Real.exp (-2 * saddleCircleDecay) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
      ∫ θ in (-((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))..(((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))),
        (circleWeight θ).re * (1 - saddleCircleDecay * θ ^ 2) ^ n := by
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  let ηn : ℝ := ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  let α : ℝ := saddleCircleDecay
  let g_core : ℝ → ℝ := fun θ ↦ (circleWeight θ).re * (1 - α * θ ^ 2) ^ n
  have hδn_pos : 0 < δn := by positivity
  have hηn_pos : 0 < ηn := by positivity
  have hα_pos : 0 < α := saddleCircleDecay_pos
  have hα_le : α ≤ 2 := saddleCircleDecay_le_two
  have hg_cont : Continuous g_core :=
    (Complex.continuous_re.comp continuous_circleWeight).mul (by fun_prop)
  have hg_nn : ∀ θ ∈ Set.Icc (-δn) δn, 0 ≤ g_core θ := by
    intro θ hθ
    have hθ_abs : |θ| ≤ δn := abs_le.mpr hθ
    have hW_pos : 0 ≤ (circleWeight θ).re :=
      (by norm_num : (0 : ℝ) ≤ 1 / 1000).trans (hW_re θ (hθ_abs.trans h_dw))
    have hv_nn : 0 ≤ 1 - α * θ ^ 2 := by
      have hsq : θ ^ 2 ≤ δn ^ 2 := by
        rw [← sq_abs θ]
        exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
      nlinarith [h_a]
    exact mul_nonneg hW_pos (pow_nonneg hv_nn n)
  have hsub_int : ∫ θ in (-ηn)..ηn, g_core θ ≤ ∫ θ in (-δn)..δn, g_core θ :=
    intervalIntegral.integral_mono_interval (by linarith [h1]) (by linarith [hηn_pos])
      (by linarith [h1])
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
        hg_nn θ ⟨by linarith [hθ.1], hθ.2⟩)
      (hg_cont.intervalIntegrable _ _)
  have hηn_sq : ηn ^ 2 = 1 / ((n : ℝ) + 1) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [ηn]
    rw [← Real.rpow_two, ← Real.rpow_mul hn1_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have h_exp_lo : Real.exp (-2 * α) ≤ (1 - α / ((n : ℝ) + 1)) ^ n := by
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
    have hbase_le1 : 1 - α / ((n : ℝ) + 1) ≤ 1 := by
      have : 0 ≤ α / ((n : ℝ) + 1) := by positivity
      linarith
    have hbase_le : (1 - α / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) ≤
        (1 - α / ((n : ℝ) + 1)) ^ n := by
      have hbase_nn : 0 ≤ 1 - α / ((n : ℝ) + 1) := by linarith [h_div]
      calc (1 - α / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1)
          = (1 - α / ((n : ℝ) + 1)) ^ (((n + 1 : ℕ) : ℝ)) := by push_cast; rfl
        _ = (1 - α / ((n : ℝ) + 1)) ^ (n + 1) := Real.rpow_natCast _ (n + 1)
        _ = (1 - α / ((n : ℝ) + 1)) ^ n * (1 - α / ((n : ℝ) + 1)) := pow_succ _ n
        _ ≤ (1 - α / ((n : ℝ) + 1)) ^ n * 1 :=
            mul_le_mul_of_nonneg_left hbase_le1 (pow_nonneg hbase_nn n)
        _ = (1 - α / ((n : ℝ) + 1)) ^ n := mul_one _
    have h_exp_ge : Real.exp (-2 * α) ≤ (1 - α / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) := by
      have hax_le : α / ((n : ℝ) + 1) ≤ 1 / 2 := h_div
      have hax : 0 < 1 - α / ((n : ℝ) + 1) := by linarith
      rw [Real.rpow_def_of_pos hax, Real.exp_le_exp]
      have hlog : -2 * (α / ((n : ℝ) + 1)) ≤ Real.log (1 - α / ((n : ℝ) + 1)) := by
        have h1 : 1 - (1 - α / ((n : ℝ) + 1))⁻¹ ≤ Real.log (1 - α / ((n : ℝ) + 1)) :=
          Real.one_sub_inv_le_log_of_pos hax
        have h2 : -2 * (α / ((n : ℝ) + 1)) ≤ 1 - (1 - α / ((n : ℝ) + 1))⁻¹ := by
          have hle : (1 - α / ((n : ℝ) + 1))⁻¹ ≤ 1 + 2 * (α / ((n : ℝ) + 1)) := by
            have hmul_le : 1 ≤ (1 - α / ((n : ℝ) + 1)) * (1 + 2 * (α / ((n : ℝ) + 1))) := by
              nlinarith [hax_le]
            have hinv_le := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hax.le)
            rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hax.ne', one_mul] at hinv_le
            exact hinv_le
          linarith
        linarith
      calc -2 * α = (-2 * (α / ((n : ℝ) + 1))) * ((n : ℝ) + 1) := by
            have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
        _ ≤ Real.log (1 - α / ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
    exact h_exp_ge.trans hbase_le
  have hpt_core : ∀ θ ∈ Set.Icc (-ηn) ηn,
      (1 / 1000 : ℝ) * Real.exp (-2 * α) ≤ g_core θ := by
    intro θ hθ
    have hθ_abs : |θ| ≤ ηn := abs_le.mpr hθ
    have hW_lo : (1 / 1000 : ℝ) ≤ (circleWeight θ).re :=
      hW_re θ ((hθ_abs.trans h1).trans h_dw)
    have hθ_sq : θ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
      have hsq_le : θ ^ 2 ≤ ηn ^ 2 := by
        rw [← sq_abs θ]
        exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
      linarith [hηn_sq]
    have hbase_lo : 1 - α / ((n : ℝ) + 1) ≤ 1 - α * θ ^ 2 := by
      have : α * θ ^ 2 ≤ α * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hθ_sq hα_pos.le
      linarith [show α * (1 / ((n : ℝ) + 1)) = α / ((n : ℝ) + 1) by ring]
    have hpow_lo : Real.exp (-2 * α) ≤ (1 - α * θ ^ 2) ^ n :=
      h_exp_lo.trans (pow_le_pow_left₀ (by linarith [h_div]) hbase_lo n)
    exact mul_le_mul hW_lo hpow_lo (by positivity) (by linarith [hW_lo])
  have hconst_int : ∫ _θ in (-ηn)..ηn, ((1 / 1000 : ℝ) * Real.exp (-2 * α)) =
      (1 / 500 : ℝ) * Real.exp (-2 * α) * ηn := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hconst_i : IntervalIntegrable (fun _ : ℝ ↦ (1 / 1000 : ℝ) * Real.exp (-2 * α))
      volume (-ηn) ηn := continuous_const.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (a := -ηn) (b := ηn) (by linarith [hηn_pos])
    hconst_i (hg_cont.intervalIntegrable _ _) hpt_core
  exact hconst_int ▸ (hmono.trans hsub_int)

private lemma arctanCoeffB_lower_core_thresholds (δw : ℝ) (hδw_pos : 0 < δw) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ∧
        ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ min (1 / 4) δw ∧
        saddleCircleDecay * (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) ^ 2 ≤ 1 / 2 ∧
        saddleCircleDecay / ((n : ℝ) + 1) ≤ 1 / 2 := by
  have hα_le : saddleCircleDecay ≤ 2 := saddleCircleDecay_le_two
  have hlim25 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_div : Tendsto (fun n : ℕ ↦ saddleCircleDecay / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmin_pos : 0 < min (1 / 4) δw := lt_min (by norm_num) hδw_pos
  filter_upwards [eventually_ge_atTop 1,
    hlim25.eventually (gt_mem_nhds hmin_pos),
    hlim_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 h25 hdiv
  have hn1_pos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn1_pos (by norm_num), h25.le, ?_, hdiv.le⟩
  have h25_le : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ 1 / 4 := h25.le.trans (min_le_left _ _)
  have h25_nn : 0 ≤ ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) := by positivity
  have h25_sq : (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h25_nn h25_le 2
  nlinarith [hα_le, h25_sq]

private lemma arctanCoeffB_lower_err_threshold {C₀ : ℝ} (hC₀_pos : 0 < C₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 5 : ℝ) * C₀ * ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)) ≤
        (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hlim10 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htarg : (0 : ℝ) <
      (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) / ((1 / 5 : ℝ) * C₀) := by positivity
  filter_upwards [hlim10.eventually (gt_mem_nhds htarg)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsplit : ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)) =
      ((n : ℝ) + 1) ^ (-(1 / 10 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by rw [lt_div_iff₀ (by positivity)] at hn; linarith) (by positivity)

private lemma arctanCoeffB_lower_tail1_threshold :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) ≤
        (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hlim_exp : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
        Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ))) atTop (nhds 0) := by
    have hsub := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2 : ℝ) (1 / 40)
      (by norm_num)).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [Function.comp_def]
    rw [← Real.rpow_mul hn_pos.le, show (1 / 5 : ℝ) * (5 / 2) = 1 / 2 by norm_num, neg_mul]
  have htarg : (0 : ℝ) < (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) / (1 / 10) := by
    positivity
  filter_upwards [hlim_exp.eventually (gt_mem_nhds htarg)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
  have hid : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
      Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) *
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
      Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by
    rw [mul_comm (((n : ℝ) + 1) ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add hn_pos]
    norm_num
  rw [hid] at hmul
  calc (1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ))
      ≤ (1 / 10 : ℝ) *
          (((1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) / (1 / 10)) *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        field_simp

private lemma arctanCoeffB_lower_tail2_threshold :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.pi / 5 : ℝ) * (99 / 100 : ℝ) ^ n ≤
        (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hlim_pow : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (99 / 100 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
    have h99 : Real.exp (-Real.log (100 / 99)) = (99 / 100 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hsub := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (Real.log (100 / 99))
      (Real.log_pos (by norm_num))).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [Function.comp_def]
    rw [neg_mul, show -(Real.log (100 / 99) * ((n : ℝ) + 1)) =
        (-Real.log (100 / 99)) * ((n : ℝ) + 1) by ring,
      Real.exp_mul, h99, ← Real.rpow_natCast (99 / 100 : ℝ) (n + 1)]
    push_cast; rfl
  have htarg : (0 : ℝ) <
      (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) / (Real.pi / 5 * (100 / 99)) := by
    positivity
  filter_upwards [hlim_pow.eventually (gt_mem_nhds htarg)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow_le : (99 / 100 : ℝ) ^ n = (100 / 99 : ℝ) * (99 / 100 : ℝ) ^ (n + 1) := by
    rw [pow_succ']; ring
  have hmul := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
  have hid : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (99 / 100 : ℝ) ^ (n + 1) *
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (99 / 100 : ℝ) ^ (n + 1) := by
    rw [mul_comm (((n : ℝ) + 1) ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add hn_pos]
    norm_num
  rw [hid] at hmul
  calc (Real.pi / 5 : ℝ) * (99 / 100 : ℝ) ^ n
      = (Real.pi / 5 * (100 / 99)) * (99 / 100 : ℝ) ^ (n + 1) := by rw [hpow_le]; ring
    _ ≤ (Real.pi / 5 * (100 / 99)) *
          (((1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) / (Real.pi / 5 * (100 / 99))) *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / 2000 : ℝ) * Real.exp (-2 * saddleCircleDecay) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        field_simp

private lemma circle_split_integral_eq (n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re =
      (∫ θ in (-Real.pi)..(-(1 / 2 : ℝ)), (circleWeight θ * saddleCircleRatio θ ^ n).re) +
        (∫ θ in (-(1 / 2 : ℝ))..(-((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))),
          (circleWeight θ * saddleCircleRatio θ ^ n).re) +
        (∫ θ in (-((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))..(((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))),
          (circleWeight θ * saddleCircleRatio θ ^ n).re) +
        (∫ θ in (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))..(1 / 2 : ℝ),
          (circleWeight θ * saddleCircleRatio θ ^ n).re) +
        (∫ θ in (1 / 2 : ℝ)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re) := by
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  let f : ℝ → ℝ := fun θ ↦ (circleWeight θ * saddleCircleRatio θ ^ n).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_circleWeight.mul (continuous_saddleCircleRatio.pow n))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-Real.pi) (-(1 / 2 : ℝ)) (μ := volume))
    (hf_cont.intervalIntegrable (-(1 / 2 : ℝ)) Real.pi (μ := volume))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-(1 / 2 : ℝ)) (-δn) (μ := volume))
    (hf_cont.intervalIntegrable (-δn) Real.pi (μ := volume))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-δn) δn (μ := volume))
    (hf_cont.intervalIntegrable δn Real.pi (μ := volume))
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable δn (1 / 2 : ℝ) (μ := volume))
    (hf_cont.intervalIntegrable (1 / 2 : ℝ) Real.pi (μ := volume))
  change (∫ θ in (-Real.pi)..Real.pi, f θ) =
    (∫ θ in (-Real.pi)..(-(1 / 2 : ℝ)), f θ) + (∫ θ in (-(1 / 2 : ℝ))..(-δn), f θ) +
    (∫ θ in (-δn)..δn, f θ) + (∫ θ in δn..(1 / 2 : ℝ), f θ) +
    (∫ θ in (1 / 2 : ℝ)..Real.pi, f θ)
  linarith [h1, h2, h3, h4]

private lemma circle_away_left_bound (n : ℕ) :
    |∫ θ in (-Real.pi)..(-(1 / 2 : ℝ)), (circleWeight θ * saddleCircleRatio θ ^ n).re| ≤
      (Real.pi / 10 : ℝ) * (99 / 100 : ℝ) ^ n := by
  have hlen : |-(1 / 2 : ℝ) - (-Real.pi)| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith [Real.two_le_pi])]; linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ ↦ (circleWeight θ * saddleCircleRatio θ ^ n).re)
    (a := -Real.pi) (b := -(1 / 2 : ℝ))
    (C := (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n) fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.two_le_pi])] at hθ
      exact circle_integrand_away_bound n
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
  calc |∫ θ in (-Real.pi)..(-(1 / 2 : ℝ)), (circleWeight θ * saddleCircleRatio θ ^ n).re|
      ≤ ((1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n) * |-(1 / 2 : ℝ) - (-Real.pi)| := hint
    _ ≤ ((1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n) * Real.pi :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (Real.pi / 10 : ℝ) * (99 / 100 : ℝ) ^ n := by ring

private lemma circle_away_right_bound (n : ℕ) :
    |∫ θ in (1 / 2 : ℝ)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re| ≤
      (Real.pi / 10 : ℝ) * (99 / 100 : ℝ) ^ n := by
  have hlen : |Real.pi - (1 / 2 : ℝ)| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith [Real.two_le_pi])]; linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ ↦ (circleWeight θ * saddleCircleRatio θ ^ n).re)
    (a := (1 / 2 : ℝ)) (b := Real.pi)
    (C := (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n) fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.two_le_pi])] at hθ
      exact circle_integrand_away_bound n
        (by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1])
        (by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2])
  calc |∫ θ in (1 / 2 : ℝ)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re|
      ≤ ((1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n) * |Real.pi - (1 / 2 : ℝ)| := hint
    _ ≤ ((1 / 10 : ℝ) * (99 / 100 : ℝ) ^ n) * Real.pi :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (Real.pi / 10 : ℝ) * (99 / 100 : ℝ) ^ n := by ring

private lemma circle_mid_left_bound {n : ℕ} (hn1 : 1 ≤ n)
    (h_half : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ 1 / 2) :
    |∫ θ in (-(1 / 2 : ℝ))..(-((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))),
        (circleWeight θ * saddleCircleRatio θ ^ n).re| ≤
      (1 / 20 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  have hδn_pos : 0 < δn := by positivity
  have hlen : |-δn - (-(1 / 2 : ℝ))| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith [h_half])]; linarith [hδn_pos]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ ↦ (circleWeight θ * saddleCircleRatio θ ^ n).re)
    (a := -(1 / 2 : ℝ)) (b := -δn)
    (C := (1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)))
    fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [h_half])] at hθ
      exact circle_integrand_mid_bound hn1 h_half
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
  calc |∫ θ in (-(1 / 2 : ℝ))..(-δn), (circleWeight θ * saddleCircleRatio θ ^ n).re|
      ≤ ((1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ))) *
          |-δn - (-(1 / 2 : ℝ))| := hint
    _ ≤ ((1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ))) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (1 / 20 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by ring

private lemma circle_mid_right_bound {n : ℕ} (hn1 : 1 ≤ n)
    (h_half : ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) ≤ 1 / 2) :
    |∫ θ in (((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)))..(1 / 2 : ℝ),
        (circleWeight θ * saddleCircleRatio θ ^ n).re| ≤
      (1 / 20 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  have hδn_pos : 0 < δn := by positivity
  have hlen : |(1 / 2 : ℝ) - δn| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith [h_half])]; linarith [hδn_pos]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ ↦ (circleWeight θ * saddleCircleRatio θ ^ n).re)
    (a := δn) (b := (1 / 2 : ℝ))
    (C := (1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)))
    fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [h_half])] at hθ
      exact circle_integrand_mid_bound hn1 h_half
        (by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1])
        (by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2])
  calc |∫ θ in δn..(1 / 2 : ℝ), (circleWeight θ * saddleCircleRatio θ ^ n).re|
      ≤ ((1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ))) *
          |(1 / 2 : ℝ) - δn| := hint
    _ ≤ ((1 / 10 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ))) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (1 / 20 : ℝ) * Real.exp (-(1 / 40 : ℝ) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) := by ring

private lemma arctanCoeffB_lower_bound :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * saddleExtremum3 ^ n ≤ |(arctanCoeffB n : ℝ)| := by
  let α : ℝ := saddleCircleDecay
  obtain ⟨C₀, hC₀_pos, hq_tay⟩ := exists_norm_saddleFunComplex_saddleCirclePt_div_sub_le
  obtain ⟨δw, hδw_pos, hW_re⟩ := circle_weight_re_lower
  have hN3_pos : 0 < saddleExtremum3 := saddleExtremum3_pos
  let c₀ : ℝ := Real.exp (-2 * α) / (4000 * Real.pi)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, arctanCoeffB_lower_core_thresholds δw hδw_pos,
    arctanCoeffB_lower_err_threshold hC₀_pos, arctanCoeffB_lower_tail1_threshold,
    arctanCoeffB_lower_tail2_threshold] with
      n hn1 ⟨hcore1, hcore2, hcore3, hcore4⟩ herr htail1 htail2
  let δn : ℝ := ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  let ηn : ℝ := ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  have hδn_le_half : δn ≤ 1 / 2 := hcore2.trans (min_le_left _ _) |>.trans (by norm_num)
  have hδn_le_quarter : δn ≤ 1 / 4 := hcore2.trans (min_le_left _ _)
  have hδn_le_dw : δn ≤ δw := hcore2.trans (min_le_right _ _)
  have h_split := circle_split_integral_eq n
  have h_away_left := circle_away_left_bound n
  have h_away_right := circle_away_right_bound n
  have h_mid_left := circle_mid_left_bound hn1 hδn_le_half
  have h_mid_right := circle_mid_right_bound hn1 hδn_le_half
  have h_core_err := circle_core_err_bound hC₀_pos hq_tay n hδn_le_quarter hcore3
  have h_core_lo := circle_core_lower_bound hW_re n hcore1 hδn_le_dw hcore3 hcore4
  have h_sum_core : (1 / 2000 : ℝ) * Real.exp (-2 * α) * ηn ≤
      ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re := by
    have h_fcore : (3 / 2000 : ℝ) * Real.exp (-2 * α) * ηn ≤
        ∫ θ in (-δn)..δn, (circleWeight θ * saddleCircleRatio θ ^ n).re := by
      have hsub_le := (abs_le.mp h_core_err).1
      linarith [h_core_lo, herr]
    have h1 := (abs_le.mp h_away_left).1
    have h2 := (abs_le.mp h_away_right).1
    have h3 := (abs_le.mp h_mid_left).1
    have h4 := (abs_le.mp h_mid_right).1
    have h_away_comb : -(2 * ((Real.pi / 10 : ℝ) * (99 / 100 : ℝ) ^ n)) ≤
        (∫ θ in (-Real.pi)..(-(1 / 2 : ℝ)), (circleWeight θ * saddleCircleRatio θ ^ n).re) +
          ∫ θ in (1 / 2 : ℝ)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re := by
      linarith [h1, h2]
    have h_tail2' : (2 * ((Real.pi / 10 : ℝ) * (99 / 100 : ℝ) ^ n)) ≤
        (1 / 2000 : ℝ) * Real.exp (-2 * α) * ηn := by
      linarith [htail2]
    linarith [h_split, h_fcore, h_away_comb, h_tail2', h3, h4, htail1]
  have h_total : c₀ * ηn ≤ |((-1 : ℝ) ^ n * (coeffA n 0 : ℝ)) / saddleExtremum3 ^ n| := by
    have hsum_nn : 0 ≤
        ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re := by
      have hprod_nn : 0 ≤ (1 / 2000 : ℝ) * Real.exp (-2 * α) * ηn := by positivity
      linarith [h_sum_core]
    rw [coeffA_zero_abs_rep n, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
      abs_of_nonneg hsum_nn]
    dsimp [c₀]
    calc Real.exp (-2 * α) / (4000 * Real.pi) * ηn
        = (1 / (2 * Real.pi)) * ((1 / 2000 : ℝ) * Real.exp (-2 * α) * ηn) := by ring
      _ ≤ (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi, (circleWeight θ * saddleCircleRatio θ ^ n).re :=
          mul_le_mul_of_nonneg_left h_sum_core (by positivity)
  have h_total' : c₀ * ηn ≤ |(coeffA n 0 : ℝ)| / saddleExtremum3 ^ n := by
    rwa [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hN3_pos n)] at h_total
  have h_total'' : c₀ * ηn * saddleExtremum3 ^ n ≤ |(coeffA n 0 : ℝ)| :=
    (le_div_iff₀ (pow_pos hN3_pos n)).mp h_total'
  rw [arctanCoeffB_def]
  push_cast
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoeff_nn : 0 ≤ |(coeffA n 0 : ℝ)| := abs_nonneg _
  linarith [h_total'']

/-- For all sufficiently large $n$, $b_n \ne 0$. -/
theorem eventually_arctanCoeffB_ne_zero :
    ∀ᶠ n : ℕ in Filter.atTop, arctanCoeffB n ≠ 0 := by
  obtain ⟨c, hc_pos, hlo⟩ := arctanCoeffB_lower_bound
  filter_upwards [hlo] with n hn h0
  rw [h0, Rat.cast_zero, abs_zero] at hn
  have hpos : 0 < c * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * saddleExtremum3 ^ n :=
    mul_pos (mul_pos hc_pos (by positivity)) (pow_pos saddleExtremum3_pos n)
  linarith

/-- Exact asymptotic growth rate $\lim_{n \to \infty} |b_n|^{1/n} = N_3$. -/
theorem tendsto_abs_arctanCoeffB_rpow :
    Filter.Tendsto (fun n : ℕ ↦ |(arctanCoeffB n : ℝ)| ^ (1 / (n : ℝ)))
      Filter.atTop (nhds saddleExtremum3) := by
  obtain ⟨c, hc_pos, hlo⟩ := arctanCoeffB_lower_bound
  have hN3_pos : 0 < saddleExtremum3 := saddleExtremum3_pos
  have htend_hi : Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa using (tendsto_const_nhds (x := (1 / 5 : ℝ))).rpow h1 (Or.inl (by norm_num))
  have htend_c : Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa using (tendsto_const_nhds (x := c)).rpow h1 (Or.inl hc_pos.ne')
  have htend_root :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ))))) atTop (nhds 1) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ -(1 / 2 : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (nhds 0) := by
        have hcomp : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
          Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        have hshift := hcomp.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hratio : Tendsto (fun x : ℝ ↦ (x + 1) / x) atTop (nhds 1) := by
          have : (fun x : ℝ ↦ (x + 1) / x) =ᶠ[atTop] fun x ↦ 1 + 1 / x := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp
          refine Tendsto.congr' this.symm ?_
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_id)
        have hmul := hshift.mul hratio
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hx1 : x + 1 ≠ 0 := by linarith
        dsimp [Function.comp_def]; field_simp
      have hnat := h0.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hnat
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_div
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp [Function.comp_def]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    congr 1; ring
  have hupper_lim : Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) ^ (1 / (n : ℝ)) * saddleExtremum3)
      atTop (nhds saddleExtremum3) := by
    simpa using htend_hi.mul tendsto_const_nhds
  have hlower_lim : Tendsto
      (fun n : ℕ ↦ c ^ (1 / (n : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ)))) * saddleExtremum3)
      atTop (nhds saddleExtremum3) := by
    simpa using ((htend_c.mul htend_root).mul tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [hlo, eventually_ge_atTop 1] with n hn hn1
    have hn_ne : n ≠ 0 := by omega
    have hrpow_lo : (c * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * saddleExtremum3 ^ n) ^ (1 / (n : ℝ)) ≤
        |(arctanCoeffB n : ℝ)| ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hn (by positivity)
    have hsplit : (c * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * saddleExtremum3 ^ n) ^ (1 / (n : ℝ)) =
        c ^ (1 / (n : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ)))) * saddleExtremum3 := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hN3_pos.le n),
        Real.mul_rpow hc_pos.le (by positivity),
        show (1 / (n : ℝ)) = (n : ℝ)⁻¹ from one_div (n : ℝ),
        Real.pow_rpow_inv_natCast hN3_pos.le hn_ne,
        ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1), one_div]
      congr 2; congr 1; ring
    rwa [hsplit] at hrpow_lo
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : n ≠ 0 := by omega
    calc |(arctanCoeffB n : ℝ)| ^ (1 / (n : ℝ))
        ≤ ((1 / 5 : ℝ) * saddleExtremum3 ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) (norm_arctanCoeffB_le_const n) (by positivity)
      _ = (1 / 5 : ℝ) ^ (1 / (n : ℝ)) * (saddleExtremum3 ^ n) ^ (1 / (n : ℝ)) :=
          Real.mul_rpow (by norm_num) (pow_nonneg hN3_pos.le n)
      _ = (1 / 5 : ℝ) ^ (1 / (n : ℝ)) * saddleExtremum3 := by
          rw [show (1 / (n : ℝ)) = (n : ℝ)⁻¹ from one_div (n : ℝ),
            Real.pow_rpow_inv_natCast hN3_pos.le hn_ne, one_div]

/-- Logarithmic asymptotic rate $\lim_{n \to \infty} \frac{\log |b_n|}{n} = \log N_3$. -/
theorem tendsto_log_abs_arctanCoeffB_div :
    Filter.Tendsto (fun n : ℕ ↦ Real.log |(arctanCoeffB n : ℝ)| / (n : ℝ))
      Filter.atTop (nhds (Real.log saddleExtremum3)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (|(arctanCoeffB n : ℝ)| ^ (1 / (n : ℝ))))
      atTop (nhds (Real.log saddleExtremum3)) :=
    (Real.continuousAt_log saddleExtremum3_pos.ne').tendsto.comp
      tendsto_abs_arctanCoeffB_rpow
  refine hlog.congr' ?_
  filter_upwards [eventually_arctanCoeffB_ne_zero, eventually_ge_atTop 1] with n hn0 hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : (arctanCoeffB n : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hn0
  rw [Real.log_rpow (abs_pos.mpr hne), mul_comm, mul_one_div]

end Papers.arxiv_2608_19782
