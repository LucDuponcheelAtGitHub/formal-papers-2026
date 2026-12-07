module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.BreveHolder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Basic.Real.Basic

/-!
# Compactified Hölder Regularity of $\log \widetilde{G}$

This module formalizes Lemma 3.4 of Jules Flin, *Stationary Distribution of Brownian
Motion in the Half-Plane with Two-sided Reflections* (`arXiv:2604.27951v2`), proving that the
continuous determination $\log \widetilde{G}$ of the logarithm of the corrected boundary
coefficient belongs to $\breve{H}^1$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 3. Compactified Hölder Regularity of $\log \widetilde{G}$ (Lemma 3.4) -/

section LogGTildeBreveHolder

private def deltaComplex (mu1 mu2 t : ℝ) : ℂ :=
  (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2

private lemma deltaComplex_mem_slitPlane {mu1 mu2 : ℝ} (hmu2 : mu2 ≠ 0) (t : ℝ) :
    deltaComplex mu1 mu2 t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (deltaComplex mu1 mu2 t).re = mu2 ^ 2 + t ^ 2 := by
    simp [deltaComplex, pow_two]
  rw [hre]
  nlinarith [sq_pos_of_ne_zero hmu2, sq_nonneg t]

private def auxRatio (mu1 mu2 t : ℝ) : ℂ :=
  (2 * Complex.I * (mu1 : ℂ) - (t : ℂ)) / (-(mu2 : ℂ) + Complex.sqrt (deltaComplex mu1 mu2 t))

private lemma neg_mu2_add_sqrt_deltaComplex_ne_zero {mu1 mu2 : ℝ} (hmu2 : mu2 < 0) (t : ℝ) :
    -(mu2 : ℂ) + Complex.sqrt (deltaComplex mu1 mu2 t) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have hsq : Complex.sqrt (deltaComplex mu1 mu2 t) =
      (sqrtDeltaRe mu1 mu2 t : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 t : ℂ) :=
    complex_sqrt_delta_eq mu1 mu2 t
  rw [hsq] at hre
  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero,
    zero_mul, add_zero, zero_re] at hre
  have := sqrtDeltaRe_ge_abs_mu2 mu1 mu2 t
  rw [abs_of_neg hmu2] at this
  linarith

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt_eq_real_add_ite]
  set s : ℝ := if 0 ≤ z.im then 1 else -1
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hnorm_ge : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by have := neg_abs_le z.re; linarith
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by have := le_abs_self z.re; linarith
  set a : ℝ := Real.sqrt ((‖z‖ + z.re) / 2)
  set b : ℝ := Real.sqrt ((‖z‖ - z.re) / 2)
  have hprod_sq : (2 * a * (s * b)) ^ 2 = z.im ^ 2 := by
    calc (2 * a * (s * b)) ^ 2
      _ = 4 * s ^ 2 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * 1 * ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) := by
          rw [hs2, Real.sq_sqrt h1, Real.sq_sqrt h2]
      _ = ‖z‖ ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]; ring
  have hprod : 2 * a * (s * b) = z.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
    · exact hpos
    · by_cases him : 0 ≤ z.im
      · have hs : s = 1 := ite_eq_left him
        have hnonneg : 0 ≤ 2 * a * (s * b) := by rw [hs]; positivity
        linarith
      · have hlt : z.im < 0 := not_le.mp him
        have hs : s = -1 := ite_eq_right him
        have hab : 0 ≤ a * b := by positivity
        have hnonpos : 2 * a * (s * b) ≤ 0 := by rw [hs]; nlinarith
        linarith
  have hsq_expand : ((a : ℂ) + (s : ℂ) * (b : ℂ) * Complex.I) ^ 2 =
      ((a ^ 2 - s ^ 2 * b ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * (s * b) : ℝ) : ℂ) := by
    push_cast
    calc ((a : ℂ) + (s : ℂ) * (b : ℂ) * Complex.I) ^ 2
      _ = (a : ℂ) ^ 2 + (s : ℂ) ^ 2 * (b : ℂ) ^ 2 * Complex.I ^ 2 +
            Complex.I * (2 * (a : ℂ) * ((s : ℂ) * (b : ℂ))) := by ring
      _ = (a : ℂ) ^ 2 + (s : ℂ) ^ 2 * (b : ℂ) ^ 2 * (-1) +
            Complex.I * (2 * (a : ℂ) * ((s : ℂ) * (b : ℂ))) := by rw [Complex.I_sq]
      _ = (a : ℂ) ^ 2 - (s : ℂ) ^ 2 * (b : ℂ) ^ 2 +
            Complex.I * (2 * (a : ℂ) * ((s : ℂ) * (b : ℂ))) := by ring
  have hs_ite : (if 0 ≤ z.im then (1 : ℂ) else -1) = (s : ℂ) := by
    dsimp [s]; split_ifs <;> simp
  rw [hs_ite, hsq_expand, hprod]
  have hre_eq : a ^ 2 - s ^ 2 * b ^ 2 = z.re := by
    calc a ^ 2 - s ^ 2 * b ^ 2
      _ = (‖z‖ + z.re) / 2 - 1 * ((‖z‖ - z.re) / 2) := by
          rw [hs2, Real.sq_sqrt h1, Real.sq_sqrt h2]
      _ = z.re := by ring
  rw [hre_eq, mul_comm Complex.I _, Complex.re_add_im]

private lemma complex_sqrt_re_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hre : ((Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
      (if 0 ≤ z.im then (1 : ℂ) else -1) *
        (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * Complex.I).re =
      Real.sqrt ((‖z‖ + z.re) / 2) := by
    split_ifs <;> simp
  rw [hre]
  exact Real.sqrt_nonneg _

private lemma complex_sqrt_eq_of_re_pos {z w : ℂ} (hre : 0 < w.re) (hsq : w ^ 2 = z) :
    Complex.sqrt z = w := by
  have h1 : (Complex.sqrt z - w) * (Complex.sqrt z + w) = 0 := by
    calc (Complex.sqrt z - w) * (Complex.sqrt z + w)
      _ = Complex.sqrt z ^ 2 - w ^ 2 := by ring
      _ = z - z := by rw [complex_sq_sqrt, hsq]
      _ = 0 := sub_self z
  rcases mul_eq_zero.mp h1 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre0 := congrArg Complex.re hadd
    simp only [add_re, zero_re] at hre0
    linarith [complex_sqrt_re_nonneg z]

private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : ∀ᶠ h : ℝ in 𝓝[≠] 0, h⁻¹ • (((t + h : ℝ) : ℂ) - (t : ℂ)) = (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [Complex.real_smul, Complex.ofReal_add, add_sub_cancel_left, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hh, Complex.ofReal_one]
  exact tendsto_const_nhds.congr' (h.mono fun _ hh ↦ hh.symm)

private lemma bvpCoeffG_eq_auxRatio {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    (t : ℝ) :
    bvpCoeffG rPos rNeg mu1 mu2 t =
      -(((rNeg : ℂ) * Complex.I + auxRatio mu1 mu2 t) /
        ((rPos : ℂ) * Complex.I + auxRatio mu1 mu2 t)) := by
  have hden1 := neg_mu2_add_sqrt_deltaComplex_ne_zero (mu1 := mu1) hrec.1 t
  by_cases ht : t = 0
  · subst ht
    have hsqrt0 : Complex.sqrt (deltaComplex mu1 mu2 0) = (-mu2 : ℝ) := by
      have h1 : Complex.sqrt (deltaComplex mu1 mu2 0) =
          (sqrtDeltaRe mu1 mu2 0 : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 0 : ℂ) :=
        complex_sqrt_delta_eq mu1 mu2 0
      have hu0 : sqrtDeltaRe mu1 mu2 0 = -mu2 := by
        rw [sqrtDeltaRe_def]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        rw [Real.sqrt_sq (sq_nonneg mu2), show (mu2 ^ 2 + mu2 ^ 2) / 2 = mu2 ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_of_neg hrec.1]
      have hv0 : sqrtDeltaIm mu1 mu2 0 = 0 := by rw [sqrtDeltaIm_def]; simp
      rw [h1, hu0, hv0]; simp
    rw [bvpCoeffG_def]
    simp only [↓reduceIte, auxRatio, hsqrt0, Complex.ofReal_zero]
    have hmu2 : (mu2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrec.1.ne
    have h1 : (rPos : ℂ) - (mu1 : ℂ) / (mu2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith [hrec.2.1])
    have h2 : (mu1 : ℂ) - (rPos : ℂ) * (mu2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith [hrec.rPos_mul_mu2_sub_mu1_pos])
    have haux0 : (2 * Complex.I * (mu1 : ℂ) - 0) /
        (-(mu2 : ℂ) + ((-mu2 : ℝ) : ℂ)) = -Complex.I * ((mu1 : ℂ) / (mu2 : ℂ)) := by
      push_cast; field_simp [hmu2]; ring
    rw [haux0]
    have hnum_f : (rNeg : ℂ) * Complex.I + -Complex.I * ((mu1 : ℂ) / (mu2 : ℂ)) =
        Complex.I * ((rNeg : ℂ) - (mu1 : ℂ) / (mu2 : ℂ)) := by ring
    have hden_f : (rPos : ℂ) * Complex.I + -Complex.I * ((mu1 : ℂ) / (mu2 : ℂ)) =
        Complex.I * ((rPos : ℂ) - (mu1 : ℂ) / (mu2 : ℂ)) := by ring
    rw [hnum_f, hden_f, mul_div_mul_left _ _ Complex.I_ne_zero]
    congr 1
    push_cast
    rw [div_eq_div_iff h2 h1]
    field_simp [hmu2]
    ring
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hsq : Complex.sqrt (deltaComplex mu1 mu2 t) ^ 2 = deltaComplex mu1 mu2 t :=
      complex_sq_sqrt _
    have hmul_aux : (t : ℂ) * auxRatio mu1 mu2 t =
        -(mu2 : ℂ) - Complex.sqrt (deltaComplex mu1 mu2 t) := by
      dsimp [auxRatio]
      rw [mul_div_assoc', div_eq_iff hden1]
      have h1 : (-(mu2 : ℂ) - Complex.sqrt (deltaComplex mu1 mu2 t)) *
          (-(mu2 : ℂ) + Complex.sqrt (deltaComplex mu1 mu2 t)) =
          (mu2 : ℂ) ^ 2 - Complex.sqrt (deltaComplex mu1 mu2 t) ^ 2 := by ring
      rw [h1, hsq]
      dsimp [deltaComplex]; rw [mul_pow, Complex.I_sq]; ring
    have hk : kernelRootNeg mu1 mu2 (Complex.I * (t : ℂ)) = (t : ℂ) * auxRatio mu1 mu2 t := by
      rw [hmul_aux, kernelRootNeg_def,
        show (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (t : ℂ)) - (Complex.I * (t : ℂ)) ^ 2 =
          deltaComplex mu1 mu2 t by dsimp [deltaComplex]]
    rw [bvpCoeffG_def, boundaryPolyNeg_def, boundaryPolyPos_def]
    simp only [ite_eq_right ht, hk]
    congr 1
    have hrhs : ((rNeg : ℂ) * Complex.I + auxRatio mu1 mu2 t) /
        ((rPos : ℂ) * Complex.I + auxRatio mu1 mu2 t) =
        ((t : ℂ) * ((rNeg : ℂ) * Complex.I + auxRatio mu1 mu2 t)) /
        ((t : ℂ) * ((rPos : ℂ) * Complex.I + auxRatio mu1 mu2 t)) :=
      (mul_div_mul_left _ _ htc).symm
    rw [hrhs]
    congr 1 <;> ring

private def deltaInvComplex (mu1 mu2 s : ℝ) : ℂ :=
  (mu2 : ℂ) ^ 2 * (s : ℂ) ^ 2 - 2 * (mu1 : ℂ) * Complex.I * (s : ℂ) + 1

private lemma deltaInvComplex_re_pos (mu1 mu2 s : ℝ) :
    0 < (deltaInvComplex mu1 mu2 s).re := by
  have hre : (deltaInvComplex mu1 mu2 s).re = mu2 ^ 2 * s ^ 2 + 1 := by
    simp [deltaInvComplex, pow_two]
  rw [hre]
  nlinarith [sq_nonneg (mu2 * s)]

private lemma deltaInvComplex_mem_slitPlane (mu1 mu2 s : ℝ) :
    deltaInvComplex mu1 mu2 s ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (deltaInvComplex_re_pos mu1 mu2 s))

private lemma sqrt_deltaInvComplex_re_pos (mu1 mu2 s : ℝ) :
    0 < (Complex.sqrt (deltaInvComplex mu1 mu2 s)).re := by
  have h1 := complex_sqrt_re_nonneg (deltaInvComplex mu1 mu2 s)
  by_contra hle
  have h0 : (Complex.sqrt (deltaInvComplex mu1 mu2 s)).re = 0 := le_antisymm (not_lt.mp hle) h1
  have hsq : Complex.sqrt (deltaInvComplex mu1 mu2 s) *
      Complex.sqrt (deltaInvComplex mu1 mu2 s) = deltaInvComplex mu1 mu2 s := by
    rw [← sq]; exact complex_sq_sqrt _
  have hsq_re := congrArg Complex.re hsq
  simp only [mul_re, h0, zero_mul, zero_sub] at hsq_re
  have hpos := deltaInvComplex_re_pos mu1 mu2 s
  nlinarith [sq_nonneg (Complex.sqrt (deltaInvComplex mu1 mu2 s)).im]

private lemma sq_mul_deltaComplex_inv (mu1 mu2 : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (s : ℂ) ^ 2 * deltaComplex mu1 mu2 s⁻¹ = deltaInvComplex mu1 mu2 s := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [deltaComplex, deltaInvComplex, Complex.ofReal_inv]
  calc (s : ℂ) ^ 2 * ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (s : ℂ)⁻¹) -
        (Complex.I * (s : ℂ)⁻¹) ^ 2)
    _ = (mu2 : ℂ) ^ 2 * (s : ℂ) ^ 2 -
          2 * (mu1 : ℂ) * Complex.I * (s : ℂ) * ((s : ℂ) * (s : ℂ)⁻¹) -
          Complex.I ^ 2 * ((s : ℂ) * (s : ℂ)⁻¹) ^ 2 := by ring
    _ = (mu2 : ℂ) ^ 2 * (s : ℂ) ^ 2 - 2 * (mu1 : ℂ) * Complex.I * (s : ℂ) + 1 := by
        rw [mul_inv_cancel₀ hsc, Complex.I_sq]; ring

private def gInvPos (rPos rNeg mu1 mu2 s : ℝ) : ℂ :=
  -(((rNeg : ℂ) * Complex.I - (mu2 : ℂ) * s - Complex.sqrt (deltaInvComplex mu1 mu2 s)) /
    ((rPos : ℂ) * Complex.I - (mu2 : ℂ) * s - Complex.sqrt (deltaInvComplex mu1 mu2 s)))

private def gInvNeg (rPos rNeg mu1 mu2 s : ℝ) : ℂ :=
  -(((rNeg : ℂ) * Complex.I - (mu2 : ℂ) * s + Complex.sqrt (deltaInvComplex mu1 mu2 s)) /
    ((rPos : ℂ) * Complex.I - (mu2 : ℂ) * s + Complex.sqrt (deltaInvComplex mu1 mu2 s)))

private lemma sqrt_deltaComplex_inv_of_pos {mu1 mu2 s : ℝ} (hs : 0 < s) :
    Complex.sqrt (deltaComplex mu1 mu2 s⁻¹) =
      (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine complex_sqrt_eq_of_re_pos ?_ ?_
  · rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr hs) (sqrt_deltaInvComplex_re_pos mu1 mu2 s)
  · calc ((s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s)) ^ 2
      _ = ((s : ℂ)⁻¹) ^ 2 * Complex.sqrt (deltaInvComplex mu1 mu2 s) ^ 2 := by ring
      _ = ((s : ℂ)⁻¹) ^ 2 * ((s : ℂ) ^ 2 * deltaComplex mu1 mu2 s⁻¹) := by
          rw [complex_sq_sqrt, sq_mul_deltaComplex_inv mu1 mu2 hs.ne']
      _ = ((s : ℂ)⁻¹ * (s : ℂ)) ^ 2 * deltaComplex mu1 mu2 s⁻¹ := by ring
      _ = deltaComplex mu1 mu2 s⁻¹ := by rw [inv_mul_cancel₀ hsc, one_pow, one_mul]

private lemma sqrt_deltaComplex_inv_of_neg {mu1 mu2 s : ℝ} (hs : s < 0) :
    Complex.sqrt (deltaComplex mu1 mu2 s⁻¹) =
      -(s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  refine complex_sqrt_eq_of_re_pos ?_ ?_
  · rw [show -(s : ℂ)⁻¹ = ((-s)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (neg_pos.mpr hs)) (sqrt_deltaInvComplex_re_pos mu1 mu2 s)
  · calc (-(s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s)) ^ 2
      _ = ((s : ℂ)⁻¹) ^ 2 * Complex.sqrt (deltaInvComplex mu1 mu2 s) ^ 2 := by ring
      _ = ((s : ℂ)⁻¹) ^ 2 * ((s : ℂ) ^ 2 * deltaComplex mu1 mu2 s⁻¹) := by
          rw [complex_sq_sqrt, sq_mul_deltaComplex_inv mu1 mu2 hs.ne]
      _ = ((s : ℂ)⁻¹ * (s : ℂ)) ^ 2 * deltaComplex mu1 mu2 s⁻¹ := by ring
      _ = deltaComplex mu1 mu2 s⁻¹ := by rw [inv_mul_cancel₀ hsc, one_pow, one_mul]

private lemma bvpCoeffG_inv_of_pos (rPos rNeg mu1 mu2 : ℝ) {s : ℝ} (hs : 0 < s) :
    bvpCoeffG rPos rNeg mu1 mu2 s⁻¹ = gInvPos rPos rNeg mu1 mu2 s := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hk : kernelRootNeg mu1 mu2 (Complex.I * (s⁻¹ : ℝ)) =
      -(mu2 : ℂ) - (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s) := by
    rw [kernelRootNeg_def,
      show (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (s⁻¹ : ℝ)) - (Complex.I * (s⁻¹ : ℝ)) ^ 2 =
        deltaComplex mu1 mu2 s⁻¹ by dsimp [deltaComplex],
      sqrt_deltaComplex_inv_of_pos hs]
  rw [bvpCoeffG_def, boundaryPolyNeg_def, boundaryPolyPos_def]
  simp only [ite_eq_right (inv_ne_zero hs.ne'), hk, gInvPos]
  congr 1
  rw [← mul_div_mul_left _ _ hsc]
  congr 1
  · simp only [Complex.ofReal_inv]
    calc (s : ℂ) * ((rNeg : ℂ) * (Complex.I * (s : ℂ)⁻¹) +
          (-(mu2 : ℂ) - (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s)))
      _ = ((s : ℂ) * (s : ℂ)⁻¹) *
            ((rNeg : ℂ) * Complex.I - Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by ring
      _ = 1 * ((rNeg : ℂ) * Complex.I - Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by rw [mul_inv_cancel₀ hsc]
      _ = (rNeg : ℂ) * Complex.I - (mu2 : ℂ) * (s : ℂ) -
            Complex.sqrt (deltaInvComplex mu1 mu2 s) := by ring
  · simp only [Complex.ofReal_inv]
    calc (s : ℂ) * ((rPos : ℂ) * (Complex.I * (s : ℂ)⁻¹) +
          (-(mu2 : ℂ) - (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s)))
      _ = ((s : ℂ) * (s : ℂ)⁻¹) *
            ((rPos : ℂ) * Complex.I - Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by ring
      _ = 1 * ((rPos : ℂ) * Complex.I - Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by rw [mul_inv_cancel₀ hsc]
      _ = (rPos : ℂ) * Complex.I - (mu2 : ℂ) * (s : ℂ) -
            Complex.sqrt (deltaInvComplex mu1 mu2 s) := by ring

private lemma bvpCoeffG_inv_of_neg (rPos rNeg mu1 mu2 : ℝ) {s : ℝ} (hs : s < 0) :
    bvpCoeffG rPos rNeg mu1 mu2 s⁻¹ = gInvNeg rPos rNeg mu1 mu2 s := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have hk : kernelRootNeg mu1 mu2 (Complex.I * (s⁻¹ : ℝ)) =
      -(mu2 : ℂ) + (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s) := by
    rw [kernelRootNeg_def,
      show (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (s⁻¹ : ℝ)) - (Complex.I * (s⁻¹ : ℝ)) ^ 2 =
        deltaComplex mu1 mu2 s⁻¹ by dsimp [deltaComplex],
      sqrt_deltaComplex_inv_of_neg hs]; ring
  rw [bvpCoeffG_def, boundaryPolyNeg_def, boundaryPolyPos_def]
  simp only [ite_eq_right (inv_ne_zero hs.ne), hk, gInvNeg]
  congr 1
  rw [← mul_div_mul_left _ _ hsc]
  congr 1
  · simp only [Complex.ofReal_inv]
    calc (s : ℂ) * ((rNeg : ℂ) * (Complex.I * (s : ℂ)⁻¹) +
          (-(mu2 : ℂ) + (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s)))
      _ = ((s : ℂ) * (s : ℂ)⁻¹) *
            ((rNeg : ℂ) * Complex.I + Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by ring
      _ = 1 * ((rNeg : ℂ) * Complex.I + Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by rw [mul_inv_cancel₀ hsc]
      _ = (rNeg : ℂ) * Complex.I - (mu2 : ℂ) * (s : ℂ) +
            Complex.sqrt (deltaInvComplex mu1 mu2 s) := by ring
  · simp only [Complex.ofReal_inv]
    calc (s : ℂ) * ((rPos : ℂ) * (Complex.I * (s : ℂ)⁻¹) +
          (-(mu2 : ℂ) + (s : ℂ)⁻¹ * Complex.sqrt (deltaInvComplex mu1 mu2 s)))
      _ = ((s : ℂ) * (s : ℂ)⁻¹) *
            ((rPos : ℂ) * Complex.I + Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by ring
      _ = 1 * ((rPos : ℂ) * Complex.I + Complex.sqrt (deltaInvComplex mu1 mu2 s)) -
            (mu2 : ℂ) * (s : ℂ) := by rw [mul_inv_cancel₀ hsc]
      _ = (rPos : ℂ) * Complex.I - (mu2 : ℂ) * (s : ℂ) +
            Complex.sqrt (deltaInvComplex mu1 mu2 s) := by ring

private lemma gInvPos_zero (rPos rNeg mu1 mu2 : ℝ) :
    gInvPos rPos rNeg mu1 mu2 0 = bvpCoeffGAtTop rPos rNeg := by
  have h1 : deltaInvComplex mu1 mu2 0 = 1 := by simp [deltaInvComplex]
  have hd1 : (rPos : ℂ) * Complex.I - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hd2 : (rPos : ℂ) + Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  rw [bvpCoeffGAtTop_def]
  simp only [gInvPos, h1, Complex.sqrt_one, Complex.ofReal_zero, mul_zero, sub_zero]
  congr 1
  rw [div_eq_div_iff hd1 hd2]
  calc ((rNeg : ℂ) * Complex.I - 1) * ((rPos : ℂ) + Complex.I)
    _ = ((rNeg : ℂ) + Complex.I) * ((rPos : ℂ) * Complex.I - 1) +
          ((rNeg : ℂ) - (rPos : ℂ)) * (Complex.I ^ 2 + 1) := by ring
    _ = ((rNeg : ℂ) + Complex.I) * ((rPos : ℂ) * Complex.I - 1) := by
        rw [Complex.I_sq]; ring

private lemma gInvNeg_zero (rPos rNeg mu1 mu2 : ℝ) :
    gInvNeg rPos rNeg mu1 mu2 0 = bvpCoeffGAtBot rPos rNeg := by
  have h1 : deltaInvComplex mu1 mu2 0 = 1 := by simp [deltaInvComplex]
  have hd1 : (rPos : ℂ) * Complex.I + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hd2 : (rPos : ℂ) - Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  rw [bvpCoeffGAtBot_def]
  simp only [gInvNeg, h1, Complex.sqrt_one, Complex.ofReal_zero, mul_zero, sub_zero]
  congr 1
  rw [div_eq_div_iff hd1 hd2]
  calc ((rNeg : ℂ) * Complex.I + 1) * ((rPos : ℂ) - Complex.I)
    _ = ((rNeg : ℂ) - Complex.I) * ((rPos : ℂ) * Complex.I + 1) -
          ((rNeg : ℂ) - (rPos : ℂ)) * (Complex.I ^ 2 + 1) := by ring
    _ = ((rNeg : ℂ) - Complex.I) * ((rPos : ℂ) * Complex.I + 1) := by
        rw [Complex.I_sq]; ring

private lemma lipschitzOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    ∃ κ > (0 : ℝ), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f s - f t‖ ≤ κ * |s - t| := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf'
  refine ⟨max M₀ 1, by positivity, fun s hs t ht ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hf x hx).hasDerivWithinAt)
    (fun x hx ↦ le_trans (hM₀ x hx) (le_max_left _ _)) ht hs

private lemma hasDerivAt_deltaComplex (mu1 mu2 t : ℝ) :
    HasDerivAt (deltaComplex mu1 mu2)
      (-2 * (mu1 : ℂ) * Complex.I - 2 * (Complex.I * (t : ℂ)) * Complex.I) t := by
  unfold deltaComplex
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := hasDerivAt_ofReal t
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (mu1 : ℂ) * (Complex.I * (s : ℂ)))
      (2 * (mu1 : ℂ) * (Complex.I * 1)) t :=
    (hid.const_mul Complex.I).const_mul (2 * (mu1 : ℂ))
  have hmul := (hid.const_mul Complex.I).mul (hid.const_mul Complex.I)
  simp only [← sq] at hmul
  exact (((hasDerivAt_const t ((mu2 : ℂ) ^ 2)).sub hlin).sub hmul).congr_deriv (by ring)

private lemma hasDerivAt_deltaInvComplex (mu1 mu2 s : ℝ) :
    HasDerivAt (deltaInvComplex mu1 mu2)
      (2 * (mu2 : ℂ) ^ 2 * (s : ℂ) - 2 * (mu1 : ℂ) * Complex.I) s := by
  unfold deltaInvComplex
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := hasDerivAt_ofReal s
  have hmul := hid.mul hid
  simp only [← sq] at hmul
  have hsq := hmul.const_mul ((mu2 : ℂ) ^ 2)
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (mu1 : ℂ) * Complex.I * (u : ℂ))
      (2 * (mu1 : ℂ) * Complex.I * 1) s :=
    hid.const_mul (2 * (mu1 : ℂ) * Complex.I)
  exact ((hsq.sub hlin).add_const (1 : ℂ)).congr_deriv (by ring)

private lemma gInvPos_mem_slitPlane {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gInvPos rPos rNeg mu1 mu2 s ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [gInvPos_zero]
    exact bvpCoeffGAtTop_mem_slitPlane hrec.rPos_lt_rNeg
  · rw [← bvpCoeffG_inv_of_pos rPos rNeg mu1 mu2 hs_pos]
    exact bvpCoeffG_mem_slitPlane hrec s⁻¹

private lemma gInvNeg_mem_slitPlane {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    gInvNeg rPos rNeg mu1 mu2 s ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs_neg
  · rw [gInvNeg_zero]
    exact bvpCoeffGAtBot_mem_slitPlane hrec.rPos_lt_rNeg
  · rw [← bvpCoeffG_inv_of_neg rPos rNeg mu1 mu2 hs_neg]
    exact bvpCoeffG_mem_slitPlane hrec s⁻¹

/-- Lemma 3.4: $\log \widetilde{G}$ satisfies the compactified Hölder condition
$\breve{H}^1$. -/
theorem continuousLogGTilde_isBreveHolder {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    IsBreveHolder 1 (continuousLogGTilde rPos rNeg mu1 mu2) := by
  refine ⟨continuous_continuousLogGTilde hrec, -1, 1, by norm_num, by norm_num, ?_, ?_⟩
  -- Part (i): Lipschitz (`1`-Hölder) on `Icc (-1 - 1) (1 + 1)`
  · have h_eq_log : ∀ t : ℝ,
        continuousLogGTilde rPos rNeg mu1 mu2 t =
          Complex.log (bvpCoeffG rPos rNeg mu1 mu2 t) +
            Complex.I * ((correctionFactorArg (vwAlpha rPos rNeg) t : ℝ) : ℂ) := by
      intro t
      rw [continuousLogGTilde_def]
      simp only [Complex.log, Complex.ofReal_add]
      ring
    let Δ' : ℝ → ℂ := fun t ↦
      -2 * (mu1 : ℂ) * Complex.I - 2 * (Complex.I * (t : ℂ)) * Complex.I
    let sqΔ : ℝ → ℂ := fun t ↦ Complex.sqrt (deltaComplex mu1 mu2 t)
    let sqΔ' : ℝ → ℂ := fun t ↦ (deltaComplex mu1 mu2 t ^ (-1 / 2 : ℂ) / 2) * Δ' t
    have hsqΔ_deriv : ∀ t : ℝ, HasDerivAt sqΔ (sqΔ' t) t := fun t ↦
      (Complex.hasDerivAt_sqrt (deltaComplex_mem_slitPlane hrec.1.ne t)).comp t
        (hasDerivAt_deltaComplex mu1 mu2 t)
    have hsqΔ_cont : Continuous sqΔ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hsqΔ_deriv t).continuousAt
    have hsqΔ'_cont : Continuous sqΔ' := by
      dsimp [sqΔ', Δ', deltaComplex]
      refine Continuous.mul ?_ (by fun_prop)
      refine Continuous.div_const (Continuous.cpow ?_ continuous_const ?_) 2
      · fun_prop
      · intro t; exact deltaComplex_mem_slitPlane hrec.1.ne t
    let den1 : ℝ → ℂ := fun t ↦ -(mu2 : ℂ) + sqΔ t
    let num1 : ℝ → ℂ := fun t ↦ 2 * Complex.I * (mu1 : ℂ) - (t : ℂ)
    have hden1_ne : ∀ t : ℝ, den1 t ≠ 0 := neg_mu2_add_sqrt_deltaComplex_ne_zero hrec.1
    have hnum1_deriv : ∀ t : ℝ, HasDerivAt num1 (-1) t := fun t ↦ by
      convert (hasDerivAt_const t (2 * Complex.I * (mu1 : ℂ))).sub (hasDerivAt_ofReal t) using 1
      ring
    let aux' : ℝ → ℂ := fun t ↦ (-1 * den1 t - num1 t * sqΔ' t) / den1 t ^ 2
    have haux_deriv : ∀ t : ℝ, HasDerivAt (auxRatio mu1 mu2) (aux' t) t := fun t ↦
      (hnum1_deriv t).div ((hsqΔ_deriv t).const_add (-(mu2 : ℂ))) (hden1_ne t)
    let num2 : ℝ → ℂ := fun t ↦ (rNeg : ℂ) * Complex.I + auxRatio mu1 mu2 t
    let den2 : ℝ → ℂ := fun t ↦ (rPos : ℂ) * Complex.I + auxRatio mu1 mu2 t
    have hden2_ne : ∀ t : ℝ, den2 t ≠ 0 := by
      intro t h0
      have hG0 := bvpCoeffG_eq_auxRatio hrec t
      change bvpCoeffG rPos rNeg mu1 mu2 t = -(num2 t / den2 t) at hG0
      rw [h0, div_zero, neg_zero] at hG0
      exact Complex.slitPlane_ne_zero (bvpCoeffG_mem_slitPlane hrec t) hG0
    let G' : ℝ → ℂ := fun t ↦ -((aux' t * den2 t - num2 t * aux' t) / den2 t ^ 2)
    have hG_deriv : ∀ t : ℝ, HasDerivAt (bvpCoeffG rPos rNeg mu1 mu2) (G' t) t := by
      intro t
      have hG_eq : bvpCoeffG rPos rNeg mu1 mu2 = fun s : ℝ ↦ -(num2 s / den2 s) :=
        funext (bvpCoeffG_eq_auxRatio hrec)
      rw [hG_eq]
      exact (((haux_deriv t).const_add ((rNeg : ℂ) * Complex.I)).div
        ((haux_deriv t).const_add ((rPos : ℂ) * Complex.I)) (hden2_ne t)).neg
    let f' : ℝ → ℂ := fun t ↦
      (bvpCoeffG rPos rNeg mu1 mu2 t)⁻¹ * G' t +
        Complex.I * (((vwAlpha rPos rNeg - 1) * (2 * (1 + t ^ 2)⁻¹) : ℝ) : ℂ)
    have hf_deriv : ∀ t : ℝ, HasDerivAt (continuousLogGTilde rPos rNeg mu1 mu2) (f' t) t := by
      intro t
      rw [funext h_eq_log]
      have hd1 := (Complex.hasDerivAt_log (bvpCoeffG_mem_slitPlane hrec t)).scomp t (hG_deriv t)
      have ha1 : HasDerivAt (fun s : ℝ ↦ (vwAlpha rPos rNeg - 1) * (2 * Real.arctan s + Real.pi))
          ((vwAlpha rPos rNeg - 1) * (2 * (1 + t ^ 2)⁻¹)) t := by
        simpa using ((Real.hasDerivAt_arctan t).const_mul 2 |>.add_const Real.pi).const_mul
          (vwAlpha rPos rNeg - 1)
      have hcast : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1
          ((vwAlpha rPos rNeg - 1) * (2 * Real.arctan t + Real.pi)) := hasDerivAt_ofReal _
      have hd2 : HasDerivAt
          (fun s : ℝ ↦ Complex.I * ((correctionFactorArg (vwAlpha rPos rNeg) s : ℝ) : ℂ))
          (Complex.I * (((vwAlpha rPos rNeg - 1) * (2 * (1 + t ^ 2)⁻¹) : ℝ) : ℂ)) t := by
        simp_rw [correctionFactorArg_def]
        have hcomp : HasDerivAt
            ((fun x : ℝ ↦ (x : ℂ)) ∘ fun s : ℝ ↦
              (vwAlpha rPos rNeg - 1) * (2 * Real.arctan s + Real.pi))
            (((vwAlpha rPos rNeg - 1) * (2 * (1 + t ^ 2)⁻¹)) • (1 : ℂ)) t :=
          hcast.scomp t ha1
        exact (hcomp.const_mul Complex.I).congr_deriv (by simp [Complex.real_smul])
      exact (hd1.add hd2).congr_deriv (by simp [f', mul_comm])
    have hf'_cont : Continuous f' := by
      have hden1_cont : Continuous den1 := continuous_const.add hsqΔ_cont
      have hnum1_cont : Continuous num1 := by dsimp [num1]; fun_prop
      have haux'_cont : Continuous aux' :=
        ((continuous_const.mul hden1_cont).sub (hnum1_cont.mul hsqΔ'_cont)).div
          (hden1_cont.pow 2) (fun t ↦ pow_ne_zero 2 (hden1_ne t))
      have haux_cont : Continuous (auxRatio mu1 mu2) := hnum1_cont.div hden1_cont hden1_ne
      have hnum2_cont : Continuous num2 := continuous_const.add haux_cont
      have hden2_cont : Continuous den2 := continuous_const.add haux_cont
      have hG'_cont : Continuous G' :=
        (((haux'_cont.mul hden2_cont).sub (hnum2_cont.mul haux'_cont)).div
          (hden2_cont.pow 2) (fun t ↦ pow_ne_zero 2 (hden2_ne t))).neg
      refine ((continuous_bvpCoeffG hrec).inv₀
        (fun t ↦ Complex.slitPlane_ne_zero (bvpCoeffG_mem_slitPlane hrec t)) |>.mul hG'_cont).add ?_
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
          (fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')))))
    obtain ⟨κ, hκ, hlip⟩ := lipschitzOn_Icc_of_hasDerivAt (a := -1 - 1) (b := 1 + 1)
      (fun t _ ↦ hf_deriv t) hf'_cont.continuousOn
    refine ⟨κ, hκ, fun s hs t ht ↦ ?_⟩
    rw [Real.rpow_one]
    exact hlip s hs t ht
  -- Part (ii): Lipschitz in `1/t` outside `Icc (-1) 1` via `s = 1/t ∈ [-1, 0) ∪ (0, 1]`
  · let Δi' : ℝ → ℂ := fun s ↦ 2 * (mu2 : ℂ) ^ 2 * (s : ℂ) - 2 * (mu1 : ℂ) * Complex.I
    let sqΔi : ℝ → ℂ := fun s ↦ Complex.sqrt (deltaInvComplex mu1 mu2 s)
    let sqΔi' : ℝ → ℂ := fun s ↦ (deltaInvComplex mu1 mu2 s ^ (-1 / 2 : ℂ) / 2) * Δi' s
    have hsqΔi_deriv : ∀ s : ℝ, HasDerivAt sqΔi (sqΔi' s) s := fun s ↦
      (Complex.hasDerivAt_sqrt (deltaInvComplex_mem_slitPlane mu1 mu2 s)).comp s
        (hasDerivAt_deltaInvComplex mu1 mu2 s)
    have hsqΔi_cont : Continuous sqΔi :=
      continuous_iff_continuousAt.mpr fun s ↦ (hsqΔi_deriv s).continuousAt
    have hsqΔi'_cont : Continuous sqΔi' := by
      dsimp [sqΔi', Δi', deltaInvComplex]
      refine Continuous.mul ?_ (by fun_prop)
      refine Continuous.div_const (Continuous.cpow ?_ continuous_const ?_) 2
      · fun_prop
      · intro s; exact deltaInvComplex_mem_slitPlane mu1 mu2 s
    -- Right branch `s ∈ Icc 0 1`
    let hPos : ℝ → ℂ := fun s ↦
      Complex.log (gInvPos rPos rNeg mu1 mu2 s) +
        Complex.I *
          (((vwAlpha rPos rNeg - 1) * (2 * (Real.pi / 2 - Real.arctan s) + Real.pi) : ℝ) : ℂ)
    have hhPos_0 : hPos 0 = logGTildeLimit rPos rNeg := by
      dsimp [hPos]
      rw [logGTildeLimit_def, gInvPos_zero, Complex.log, norm_bvpCoeffGAtTop,
        arg_bvpCoeffGAtTop hrec.rPos_lt_rNeg,
        mul_comm _ Complex.I, add_assoc, ← mul_add, ← Complex.ofReal_add]
      apply congrArg (fun x : ℝ ↦
        (Real.log (Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2)) : ℂ) +
          Complex.I * (x : ℂ))
      simp only [Real.arctan_zero]
      ring
    have hhPos_eq : ∀ s : ℝ, 0 < s →
        hPos s = continuousLogGTilde rPos rNeg mu1 mu2 s⁻¹ := by
      intro s hs
      dsimp [hPos]
      rw [continuousLogGTilde_def, correctionFactorArg_def,
        ← bvpCoeffG_inv_of_pos rPos rNeg mu1 mu2 hs, Complex.log, Real.arctan_inv_of_pos hs,
        Complex.ofReal_add]
      ring
    let numP : ℝ → ℂ := fun s ↦ (rNeg : ℂ) * Complex.I - (mu2 : ℂ) * s - sqΔi s
    let denP : ℝ → ℂ := fun s ↦ (rPos : ℂ) * Complex.I - (mu2 : ℂ) * s - sqΔi s
    let dP : ℝ → ℂ := fun s ↦ -(mu2 : ℂ) - sqΔi' s
    have hdenP_ne : ∀ s ∈ Icc (0 : ℝ) 1, denP s ≠ 0 := by
      intro s hs h0
      have hg0 : gInvPos rPos rNeg mu1 mu2 s = 0 := by
        change -(numP s / denP s) = 0; rw [h0, div_zero, neg_zero]
      exact Complex.slitPlane_ne_zero (gInvPos_mem_slitPlane hrec hs) hg0
    let gP' : ℝ → ℂ := fun s ↦ -((dP s * denP s - numP s * dP s) / denP s ^ 2)
    have hgP_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (gInvPos rPos rNeg mu1 mu2) (gP' s) s := by
      intro s hs
      have hd_n : HasDerivAt numP (dP s) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (rNeg : ℂ) * Complex.I - (mu2 : ℂ) * (u : ℂ))
            (-(mu2 : ℂ)) s := by
          convert (hasDerivAt_const s ((rNeg : ℂ) * Complex.I)).sub
            ((hasDerivAt_ofReal s).const_mul (mu2 : ℂ)) using 1
          ring
        exact h1.sub (hsqΔi_deriv s)
      have hd_d : HasDerivAt denP (dP s) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (rPos : ℂ) * Complex.I - (mu2 : ℂ) * (u : ℂ))
            (-(mu2 : ℂ)) s := by
          convert (hasDerivAt_const s ((rPos : ℂ) * Complex.I)).sub
            ((hasDerivAt_ofReal s).const_mul (mu2 : ℂ)) using 1
          ring
        exact h1.sub (hsqΔi_deriv s)
      exact (hd_n.div hd_d (hdenP_ne s hs)).neg
    let hPos' : ℝ → ℂ := fun s ↦
      (gInvPos rPos rNeg mu1 mu2 s)⁻¹ * gP' s +
        Complex.I * (((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹) : ℝ) : ℂ)
    have hhPos_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt hPos (hPos' s) s := by
      intro s hs
      have hd1 := (Complex.hasDerivAt_log (gInvPos_mem_slitPlane hrec hs)).scomp s (hgP_deriv s hs)
      have ha1 : HasDerivAt
          (fun u : ℝ ↦ (vwAlpha rPos rNeg - 1) * (2 * (Real.pi / 2 - Real.arctan u) + Real.pi))
          ((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹)) s := by
        have hsub : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 - Real.arctan u) (-(1 + s ^ 2)⁻¹) s := by
          convert (hasDerivAt_const s (Real.pi / 2)).sub (Real.hasDerivAt_arctan s) using 1
          ring
        convert ((hsub.const_mul 2).add_const Real.pi).const_mul (vwAlpha rPos rNeg - 1) using 1
        ring
      have hcast : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1
          ((vwAlpha rPos rNeg - 1) * (2 * (Real.pi / 2 - Real.arctan s) + Real.pi)) :=
        hasDerivAt_ofReal _
      have hd2 : HasDerivAt
          (fun u : ℝ ↦ Complex.I *
            (((vwAlpha rPos rNeg - 1) * (2 * (Real.pi / 2 - Real.arctan u) + Real.pi) : ℝ) : ℂ))
          (Complex.I * (((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹) : ℝ) : ℂ)) s := by
        have hcomp : HasDerivAt
            ((fun x : ℝ ↦ (x : ℂ)) ∘ fun u : ℝ ↦
              (vwAlpha rPos rNeg - 1) * (2 * (Real.pi / 2 - Real.arctan u) + Real.pi))
            (((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹)) • (1 : ℂ)) s :=
          hcast.scomp s ha1
        exact (hcomp.const_mul Complex.I).congr_deriv (by simp [Complex.real_smul])
      exact (hd1.add hd2).congr_deriv (by simp [hPos', mul_comm])
    have hhPos'_cont : ContinuousOn hPos' (Icc (0 : ℝ) 1) := by
      have hnumP_cont : Continuous numP :=
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).sub hsqΔi_cont
      have hdenP_cont : Continuous denP :=
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).sub hsqΔi_cont
      have hdP_cont : Continuous dP := continuous_const.sub hsqΔi'_cont
      have hgP_cont : ContinuousOn (gInvPos rPos rNeg mu1 mu2) (Icc (0 : ℝ) 1) :=
        (hnumP_cont.continuousOn.div hdenP_cont.continuousOn hdenP_ne).neg
      have hgP'_cont : ContinuousOn gP' (Icc (0 : ℝ) 1) :=
        (((hdP_cont.mul hdenP_cont).sub (hnumP_cont.mul hdP_cont)).continuousOn.div
          (hdenP_cont.pow 2).continuousOn (fun s hs ↦ pow_ne_zero 2 (hdenP_ne s hs))).neg
      refine ((hgP_cont.inv₀ (fun s hs ↦
        Complex.slitPlane_ne_zero (gInvPos_mem_slitPlane hrec hs))).mul hgP'_cont).add ?_
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
          (fun s ↦ (by positivity : (0 : ℝ) < 1 + s ^ 2).ne')))))).continuousOn
    obtain ⟨κPos, hκPos, hlipPos⟩ := lipschitzOn_Icc_of_hasDerivAt hhPos_deriv hhPos'_cont
    -- Left branch `s ∈ Icc (-1) 0`
    let hNeg : ℝ → ℂ := fun s ↦
      Complex.log (gInvNeg rPos rNeg mu1 mu2 s) +
        Complex.I *
          (((vwAlpha rPos rNeg - 1) * (2 * (-(Real.pi / 2) - Real.arctan s) + Real.pi) : ℝ) : ℂ)
    have hhNeg_0 : hNeg 0 = logGTildeLimit rPos rNeg := by
      dsimp [hNeg]
      rw [logGTildeLimit_def, gInvNeg_zero, Complex.log, arg_bvpCoeffGAtBot hrec.rPos_lt_rNeg]
      have hnorm_bot : ‖bvpCoeffGAtBot rPos rNeg‖ =
          Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2) := by
        have hconj : bvpCoeffGAtBot rPos rNeg = starRingEnd ℂ (bvpCoeffGAtTop rPos rNeg) := by
          rw [bvpCoeffGAtBot_def, bvpCoeffGAtTop_def]
          simp [sub_eq_add_neg]
        rw [hconj, Complex.norm_conj, norm_bvpCoeffGAtTop]
      rw [hnorm_bot, mul_comm _ Complex.I, add_assoc, ← mul_add, ← Complex.ofReal_add]
      apply congrArg (fun x : ℝ ↦
        (Real.log (Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2)) : ℂ) +
          Complex.I * (x : ℂ))
      simp only [Real.arctan_zero]
      ring
    have hhNeg_eq : ∀ s : ℝ, s < 0 →
        hNeg s = continuousLogGTilde rPos rNeg mu1 mu2 s⁻¹ := by
      intro s hs
      dsimp [hNeg]
      rw [continuousLogGTilde_def, correctionFactorArg_def,
        ← bvpCoeffG_inv_of_neg rPos rNeg mu1 mu2 hs, Complex.log, Real.arctan_inv_of_neg hs,
        Complex.ofReal_add]
      ring
    let numN : ℝ → ℂ := fun s ↦ (rNeg : ℂ) * Complex.I - (mu2 : ℂ) * s + sqΔi s
    let denN : ℝ → ℂ := fun s ↦ (rPos : ℂ) * Complex.I - (mu2 : ℂ) * s + sqΔi s
    let dN : ℝ → ℂ := fun s ↦ -(mu2 : ℂ) + sqΔi' s
    have hdenN_ne : ∀ s ∈ Icc (-1 : ℝ) 0, denN s ≠ 0 := by
      intro s hs h0
      have hg0 : gInvNeg rPos rNeg mu1 mu2 s = 0 := by
        change -(numN s / denN s) = 0; rw [h0, div_zero, neg_zero]
      exact Complex.slitPlane_ne_zero (gInvNeg_mem_slitPlane hrec hs) hg0
    let gN' : ℝ → ℂ := fun s ↦ -((dN s * denN s - numN s * dN s) / denN s ^ 2)
    have hgN_deriv : ∀ s ∈ Icc (-1 : ℝ) 0, HasDerivAt (gInvNeg rPos rNeg mu1 mu2) (gN' s) s := by
      intro s hs
      have hd_n : HasDerivAt numN (dN s) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (rNeg : ℂ) * Complex.I - (mu2 : ℂ) * (u : ℂ))
            (-(mu2 : ℂ)) s := by
          convert (hasDerivAt_const s ((rNeg : ℂ) * Complex.I)).sub
            ((hasDerivAt_ofReal s).const_mul (mu2 : ℂ)) using 1
          ring
        exact h1.add (hsqΔi_deriv s)
      have hd_d : HasDerivAt denN (dN s) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (rPos : ℂ) * Complex.I - (mu2 : ℂ) * (u : ℂ))
            (-(mu2 : ℂ)) s := by
          convert (hasDerivAt_const s ((rPos : ℂ) * Complex.I)).sub
            ((hasDerivAt_ofReal s).const_mul (mu2 : ℂ)) using 1
          ring
        exact h1.add (hsqΔi_deriv s)
      exact (hd_n.div hd_d (hdenN_ne s hs)).neg
    let hNeg' : ℝ → ℂ := fun s ↦
      (gInvNeg rPos rNeg mu1 mu2 s)⁻¹ * gN' s +
        Complex.I * (((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹) : ℝ) : ℂ)
    have hhNeg_deriv : ∀ s ∈ Icc (-1 : ℝ) 0, HasDerivAt hNeg (hNeg' s) s := by
      intro s hs
      have hd1 := (Complex.hasDerivAt_log (gInvNeg_mem_slitPlane hrec hs)).scomp s (hgN_deriv s hs)
      have ha1 : HasDerivAt
          (fun u : ℝ ↦ (vwAlpha rPos rNeg - 1) * (2 * (-(Real.pi / 2) - Real.arctan u) + Real.pi))
          ((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹)) s := by
        have hsub : HasDerivAt (fun u : ℝ ↦ -(Real.pi / 2) - Real.arctan u) (-(1 + s ^ 2)⁻¹) s := by
          convert (hasDerivAt_const s (-(Real.pi / 2))).sub (Real.hasDerivAt_arctan s) using 1
          ring
        convert ((hsub.const_mul 2).add_const Real.pi).const_mul (vwAlpha rPos rNeg - 1) using 1
        ring
      have hcast : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1
          ((vwAlpha rPos rNeg - 1) * (2 * (-(Real.pi / 2) - Real.arctan s) + Real.pi)) :=
        hasDerivAt_ofReal _
      have hd2 : HasDerivAt
          (fun u : ℝ ↦ Complex.I *
            (((vwAlpha rPos rNeg - 1) * (2 * (-(Real.pi / 2) - Real.arctan u) + Real.pi) : ℝ) : ℂ))
          (Complex.I * (((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹) : ℝ) : ℂ)) s := by
        have hcomp : HasDerivAt
            ((fun x : ℝ ↦ (x : ℂ)) ∘ fun u : ℝ ↦
              (vwAlpha rPos rNeg - 1) * (2 * (-(Real.pi / 2) - Real.arctan u) + Real.pi))
            (((vwAlpha rPos rNeg - 1) * (-2 * (1 + s ^ 2)⁻¹)) • (1 : ℂ)) s :=
          hcast.scomp s ha1
        exact (hcomp.const_mul Complex.I).congr_deriv (by simp [Complex.real_smul])
      exact (hd1.add hd2).congr_deriv (by simp [hNeg', mul_comm])
    have hhNeg'_cont : ContinuousOn hNeg' (Icc (-1 : ℝ) 0) := by
      have hnumN_cont : Continuous numN :=
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).add hsqΔi_cont
      have hdenN_cont : Continuous denN :=
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).add hsqΔi_cont
      have hdN_cont : Continuous dN := continuous_const.add hsqΔi'_cont
      have hgN_cont : ContinuousOn (gInvNeg rPos rNeg mu1 mu2) (Icc (-1 : ℝ) 0) :=
        (hnumN_cont.continuousOn.div hdenN_cont.continuousOn hdenN_ne).neg
      have hgN'_cont : ContinuousOn gN' (Icc (-1 : ℝ) 0) :=
        (((hdN_cont.mul hdenN_cont).sub (hnumN_cont.mul hdN_cont)).continuousOn.div
          (hdenN_cont.pow 2).continuousOn (fun s hs ↦ pow_ne_zero 2 (hdenN_ne s hs))).neg
      refine ((hgN_cont.inv₀ (fun s hs ↦
        Complex.slitPlane_ne_zero (gInvNeg_mem_slitPlane hrec hs))).mul hgN'_cont).add ?_
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
          (fun s ↦ (by positivity : (0 : ℝ) < 1 + s ^ 2).ne')))))).continuousOn
    obtain ⟨κNeg, hκNeg, hlipNeg⟩ := lipschitzOn_Icc_of_hasDerivAt hhNeg_deriv hhNeg'_cont
    let κ' : ℝ := max κPos κNeg
    refine ⟨κ', lt_of_lt_of_le hκPos (le_max_left _ _), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [Real.rpow_one]
    rw [mem_Icc, not_and_or, not_le, not_le] at ht₁ ht₂
    have hinv_mem : ∀ t : ℝ, t < -1 ∨ 1 < t →
        (t < -1 ∧ t⁻¹ ∈ Icc (-1 : ℝ) 0) ∨ (1 < t ∧ t⁻¹ ∈ Icc (0 : ℝ) 1) := by
      intro t ht
      rcases ht with hlt | hgt
      · left; refine ⟨hlt, ?_, (inv_lt_zero.mpr (by linarith)).le⟩
        have hneg_inv : (-t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [inv_neg] at hneg_inv
        linarith
      · right; refine ⟨hgt, (inv_pos.mpr (by linarith)).le, ?_⟩
        exact inv_le_one_of_one_le₀ (by linarith)
    have h0_pos : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_neg : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    rcases hinv_mem t₁ ht₁ with ⟨ht₁_neg, hs₁_mem⟩ | ⟨ht₁_pos, hs₁_mem⟩ <;>
    rcases hinv_mem t₂ ht₂ with ⟨ht₂_neg, hs₂_mem⟩ | ⟨ht₂_pos, hs₂_mem⟩
    · rw [← inv_inv t₁, ← inv_inv t₂, ← hhNeg_eq _ (inv_lt_zero.mpr (by linarith)),
        ← hhNeg_eq _ (inv_lt_zero.mpr (by linarith)), inv_inv, inv_inv]
      exact le_trans (hlipNeg _ hs₁_mem _ hs₂_mem)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    · rw [← inv_inv t₁, ← inv_inv t₂, ← hhNeg_eq _ (inv_lt_zero.mpr (by linarith)),
        ← hhPos_eq _ (inv_pos.mpr (by linarith)), inv_inv, inv_inv]
      have h1 := hlipNeg _ hs₁_mem 0 h0_neg
      have h2 := hlipPos 0 h0_pos _ hs₂_mem
      have habs : |t₁⁻¹ - 0| + |0 - t₂⁻¹| = |t₁⁻¹ - t₂⁻¹| := by
        rw [sub_zero, zero_sub, abs_neg, abs_of_neg (inv_lt_zero.mpr (by linarith)),
          abs_of_pos (inv_pos.mpr (by linarith)),
          abs_of_nonpos (by
            have h1' : t₁⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
            have h2' : 0 < t₂⁻¹ := inv_pos.mpr (by linarith)
            linarith)]
        ring
      calc ‖hNeg t₁⁻¹ - hPos t₂⁻¹‖
        _ ≤ ‖hNeg t₁⁻¹ - hNeg 0‖ + ‖hPos 0 - hPos t₂⁻¹‖ := by
            rw [hhNeg_0, ← hhPos_0]
            simpa [sub_add_sub_cancel] using norm_add_le (hNeg t₁⁻¹ - hPos 0) (hPos 0 - hPos t₂⁻¹)
        _ ≤ κNeg * |t₁⁻¹ - 0| + κPos * |0 - t₂⁻¹| := add_le_add h1 h2
        _ ≤ κ' * |t₁⁻¹ - 0| + κ' * |0 - t₂⁻¹| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        _ = κ' * |t₁⁻¹ - t₂⁻¹| := by linear_combination κ' * habs
    · rw [← inv_inv t₁, ← inv_inv t₂, ← hhPos_eq _ (inv_pos.mpr (by linarith)),
        ← hhNeg_eq _ (inv_lt_zero.mpr (by linarith)), inv_inv, inv_inv]
      have h1 := hlipPos _ hs₁_mem 0 h0_pos
      have h2 := hlipNeg 0 h0_neg _ hs₂_mem
      have habs : |t₁⁻¹ - 0| + |0 - t₂⁻¹| = |t₁⁻¹ - t₂⁻¹| := by
        rw [sub_zero, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr (by linarith)),
          abs_of_neg (inv_lt_zero.mpr (by linarith)),
          abs_of_nonneg (by
            have h1' : 0 < t₁⁻¹ := inv_pos.mpr (by linarith)
            have h2' : t₂⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
            linarith)]
        ring
      calc ‖hPos t₁⁻¹ - hNeg t₂⁻¹‖
        _ ≤ ‖hPos t₁⁻¹ - hPos 0‖ + ‖hNeg 0 - hNeg t₂⁻¹‖ := by
            rw [hhPos_0, ← hhNeg_0]
            simpa [sub_add_sub_cancel] using norm_add_le (hPos t₁⁻¹ - hNeg 0) (hNeg 0 - hNeg t₂⁻¹)
        _ ≤ κPos * |t₁⁻¹ - 0| + κNeg * |0 - t₂⁻¹| := add_le_add h1 h2
        _ ≤ κ' * |t₁⁻¹ - 0| + κ' * |0 - t₂⁻¹| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
        _ = κ' * |t₁⁻¹ - t₂⁻¹| := by linear_combination κ' * habs
    · rw [← inv_inv t₁, ← inv_inv t₂, ← hhPos_eq _ (inv_pos.mpr (by linarith)),
        ← hhPos_eq _ (inv_pos.mpr (by linarith)), inv_inv, inv_inv]
      exact le_trans (hlipPos _ hs₁_mem _ hs₂_mem)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

end LogGTildeBreveHolder

end Papers.arxiv_2604_27951
