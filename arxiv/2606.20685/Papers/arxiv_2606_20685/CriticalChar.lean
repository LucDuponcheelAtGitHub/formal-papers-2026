/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.CommonDelay
public import Papers.arxiv_2606_20685.Duhamel
public import Papers.arxiv_2606_20685.LaplaceResolvent

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Critical-Delay Characteristic Strip and Pole-Subtracted Resolvent Extension

Defines the scalar delayed logistic model $\dot{x}(\tau) = x(\tau)(1 - x(\tau - \pi/2))$ at the
Hopf boundary $\delta = \pi / 2$ (`arXiv:2606.20685`, analysis of
`\label{thm:common-delay-spectral}`), proves that $f(s) = s + e^{-s \pi/2}$ has no roots in
$\{\mathrm{Re}\,s \ge -1/3\} \setminus \{i, -i\}$, and constructs the `dslope`-based holomorphic
extension `critGExt` of $(f(s))^{-1} - \alpha/(s - i) - \bar\alpha/(s + i)$ together with its
$O(1/(1 + \mathrm{Im}(s)^2))$ decay bound on vertical strips.

## Main declarations

* `Papers.arxiv_2606_20685.critDelay`, `Papers.arxiv_2606_20685.critAlpha`,
  `Papers.arxiv_2606_20685.critBeta`, `Papers.arxiv_2606_20685.critA`,
  `Papers.arxiv_2606_20685.critR`, `Papers.arxiv_2606_20685.critXStar`,
  `Papers.arxiv_2606_20685.critDelayMat`, `Papers.arxiv_2606_20685.critFundY`,
  `Papers.arxiv_2606_20685.critTildeY`, `Papers.arxiv_2606_20685.critF`,
  `Papers.arxiv_2606_20685.critGExt`.
* `Papers.arxiv_2606_20685.scalarCriticalChar_ne_zero_of_re_ge`,
  `Papers.arxiv_2606_20685.critGExt_analytic`,
  `Papers.arxiv_2606_20685.critGExt_eq_of_ne`,
  `Papers.arxiv_2606_20685.exists_critGExt_sub_bound`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix

/-! ### 1. Critical Scalar Logistic Constants and Pole-Free Strip -/

section CriticalConstants

/-- Critical Hopf delay $\delta_c = \pi / 2$ for the scalar delayed logistic equation. -/
@[expose]
noncomputable def critDelay : ℝ := Real.pi / 2

/-- Definitional unfolding of `critDelay`. -/
theorem critDelay_def : critDelay = Real.pi / 2 := rfl

/-- Strict positivity of `critDelay`. -/
theorem critDelay_pos : 0 < critDelay := by
  dsimp [critDelay]
  positivity

/-- Residue weight $\alpha = (1 + i \pi / 2)^{-1}$ of the simple pole at $\lambda = i$. -/
@[expose]
noncomputable def critAlpha : ℂ := (1 + Complex.I * (critDelay : ℂ))⁻¹

/-- Definitional unfolding of `critAlpha`. -/
theorem critAlpha_def : critAlpha = (1 + Complex.I * (critDelay : ℂ))⁻¹ := rfl

/-- Real principal jump weight $\beta_0 = 1 - 2\mathrm{Re}(\alpha)$. -/
@[expose]
noncomputable def critBeta : ℝ := 1 - 2 * critAlpha.re

/-- Definitional unfolding of `critBeta`. -/
theorem critBeta_def : critBeta = 1 - 2 * critAlpha.re := rfl

/-- Scalar $1 \times 1$ interaction matrix $A_c = [-1]$. -/
@[expose]
def critA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1

/-- Entrywise evaluation of `critA`. -/
theorem critA_apply (i j : Fin 1) : critA i j = -1 := rfl

/-- Scalar intrinsic growth rate $r_c = (1)$. -/
@[expose]
def critR : Fin 1 → ℝ := fun _ ↦ 1

/-- Entrywise evaluation of `critR`. -/
theorem critR_apply (i : Fin 1) : critR i = 1 := rfl

/-- Scalar interior equilibrium $x^\ast_c = (1)$. -/
@[expose]
def critXStar : Fin 1 → ℝ := fun _ ↦ 1

/-- Entrywise evaluation of `critXStar`. -/
theorem critXStar_apply (i : Fin 1) : critXStar i = 1 := rfl

/-- Common-delay matrix $\delta_{00} = \pi / 2$ on `Fin 1`. -/
@[expose]
noncomputable def critDelayMat : Fin 1 → Fin 1 → ℝ := commonDelay (Fin 1) critDelay

/-- Entrywise evaluation of `critDelayMat`. -/
theorem critDelayMat_apply (i j : Fin 1) : critDelayMat i j = critDelay := rfl

/-- Fundamental scalar kernel $Y_{00}(t)$ at the critical delay $\pi / 2$. -/
noncomputable def critFundY (t : ℝ) : ℝ :=
  fundamentalMatrix critA critDelayMat critXStar t 0 0

/-- Definitional unfolding of `critFundY`. -/
theorem critFundY_def (t : ℝ) :
    critFundY t = fundamentalMatrix critA critDelayMat critXStar t 0 0 := by rfl

/-- Exponentially decaying remainder kernel $\tilde{Y}(t) = Y(t) - 2\mathrm{Re}(\alpha e^{it})$.
-/
noncomputable def critTildeY (t : ℝ) : ℝ :=
  critFundY t - 2 * (critAlpha * Complex.exp (Complex.I * (t : ℂ))).re

/-- Definitional unfolding of `critTildeY`. -/
theorem critTildeY_def (t : ℝ) :
    critTildeY t = critFundY t - 2 * (critAlpha * Complex.exp (Complex.I * (t : ℂ))).re := by
  rfl

/-- Characteristic function $f(s) = s + e^{-s \pi/2}$ at the critical delay. -/
@[expose]
noncomputable def critF (s : ℂ) : ℂ :=
  s + Complex.exp (-s * (critDelay : ℂ))

/-- Interaction-delay proof for `critDelayMat`. -/
theorem isInteractionDelay_critDelayMat : IsInteractionDelay critDelayMat :=
  isInteractionDelay_commonDelay critDelay_pos.le

/-- `maxDelay critDelayMat = critDelay`. -/
@[simp]
theorem maxDelay_critDelayMat : maxDelay critDelayMat = critDelay :=
  maxDelay_commonDelay critDelay

/-- Equilibrium condition `critR + critA *ᵥ critXStar = 0`. -/
theorem critR_add_critA_mulVec : critR + critA *ᵥ critXStar = 0 := by
  ext i
  fin_cases i
  simp [critR, critA, critXStar, Matrix.mulVec, dotProduct]

/-- Nonvanishing of $1 + i\pi/2$. -/
theorem one_add_I_mul_critDelay_ne_zero : (1 + Complex.I * (critDelay : ℂ)) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add, Complex.zero_im] at him
  linarith [critDelay_pos]

/-- Nonvanishing of `critAlpha`. -/
theorem critAlpha_ne_zero : critAlpha ≠ 0 :=
  inv_ne_zero one_add_I_mul_critDelay_ne_zero

/-- Multiplicative inverse identity `critAlpha⁻¹ = 1 + I * critDelay`. -/
theorem critAlpha_inv : critAlpha⁻¹ = 1 + Complex.I * (critDelay : ℂ) := by
  rw [critAlpha, inv_inv]

/-- Complex form of `critBeta`: `((critBeta : ℝ) : ℂ) = 1 - critAlpha - starRingEnd ℂ critAlpha`.
-/
theorem critBeta_ofReal_eq :
    ((critBeta : ℝ) : ℂ) = 1 - critAlpha - starRingEnd ℂ critAlpha := by
  rw [critBeta]
  have hre : 2 * (critAlpha.re : ℂ) = critAlpha + starRingEnd ℂ critAlpha := by
    apply Complex.ext <;> simp [two_mul]
  push_cast
  rw [hre]
  ring

/-- Entire differentiability of `critF`. -/
theorem differentiable_critF : Differentiable ℂ critF :=
  differentiable_id.add
    ((differentiable_id.neg.mul (differentiable_const _)).cexp)

/-- Identification of `charDet` at the critical scalar parameters with `critF`. -/
theorem critF_eq_charDet (s : ℂ) :
    charDet critA critDelayMat critXStar s = critF s := by
  rw [charDet_def, Matrix.det_fin_one]
  simp [Matrix.sub_apply, Matrix.smul_apply, charMatrix_apply, critA, critDelayMat, critXStar,
    commonDelay_apply, critF, sub_neg_eq_add]

/-- Exact evaluation $e^{-i \pi/2} = -i$. -/
theorem exp_neg_I_mul_critDelay :
    Complex.exp (-Complex.I * (critDelay : ℂ)) = -Complex.I := by
  have h : -Complex.I * (critDelay : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp [critDelay]; push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one]
  ring

/-- Exact evaluation $e^{i \pi/2} = i$. -/
theorem exp_I_mul_critDelay :
    Complex.exp (Complex.I * (critDelay : ℂ)) = Complex.I := by
  have h : Complex.I * (critDelay : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [critDelay]; push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one]
  ring

private lemma critF_I : critF Complex.I = 0 := by
  rw [critF, exp_neg_I_mul_critDelay]
  ring

private lemma critF_neg_I : critF (-Complex.I) = 0 := by
  rw [critF, neg_neg, exp_I_mul_critDelay]
  ring

private lemma deriv_critF_eq (s : ℂ) :
    deriv critF s = 1 - (critDelay : ℂ) * Complex.exp (-s * (critDelay : ℂ)) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ -z * (critDelay : ℂ)) (-(critDelay : ℂ)) s := by
    simpa using (hasDerivAt_id s).neg.mul_const (critDelay : ℂ)
  have hd : HasDerivAt (fun z : ℂ ↦ z + Complex.exp (-z * (critDelay : ℂ)))
      (1 + Complex.exp (-s * (critDelay : ℂ)) * (-(critDelay : ℂ))) s :=
    (hasDerivAt_id s).add h1.cexp
  change HasDerivAt critF _ s at hd
  exact hd.deriv.trans (by ring)

private lemma deriv_critF_I : deriv critF Complex.I = critAlpha⁻¹ := by
  rw [deriv_critF_eq, exp_neg_I_mul_critDelay, critAlpha_inv]
  ring

private lemma deriv_critF_neg_I :
    deriv critF (-Complex.I) = (starRingEnd ℂ critAlpha)⁻¹ := by
  rw [deriv_critF_eq, neg_neg, exp_I_mul_critDelay, ← map_inv₀, critAlpha_inv]
  simp only [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma exp_two_thirds_lt_two : Real.exp (2 / 3 : ℝ) < 2 := by
  have h3 : Real.exp (2 / 3 : ℝ) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have h2 : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 : ℝ)]
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h3

/-- **Pole-free strip**: $s + e^{-s \pi/2} \ne 0$ for every $s \in \mathbb{C}$ with
$\mathrm{Re}\,s \ge -1/3$ and $s \notin \{i, -i\}$. -/
theorem scalarCriticalChar_ne_zero_of_re_ge {s : ℂ} (hs : -1 / 3 ≤ s.re)
    (h1 : s ≠ Complex.I) (h2 : s ≠ -Complex.I) :
    s + Complex.exp (-s * (critDelay : ℂ)) ≠ 0 := by
  intro hroot
  have hs_eq : s = -Complex.exp (-s * (critDelay : ℂ)) := by linear_combination hroot
  have harg_re : (-s * (critDelay : ℂ)).re = -s.re * critDelay := by
    simp [Complex.neg_re, Complex.mul_re]
  have harg_im : (-s * (critDelay : ℂ)).im = -(s.im * critDelay) := by
    simp [Complex.neg_im, Complex.mul_im]
  have hnorm_eq : ‖s‖ = Real.exp (-s.re * critDelay) := by
    conv_lhs => rw [hs_eq]
    rw [norm_neg, Complex.norm_exp, harg_re]
  have hre_eq : s.re = -Real.exp (-s.re * critDelay) * Real.cos (s.im * critDelay) := by
    conv_lhs => rw [hs_eq]
    rw [Complex.neg_re, Complex.exp_re, harg_re, harg_im, Real.cos_neg]
    ring
  have him_eq : s.im = Real.exp (-s.re * critDelay) * Real.sin (s.im * critDelay) := by
    conv_lhs => rw [hs_eq]
    rw [Complex.neg_im, Complex.exp_im, harg_re, harg_im, Real.sin_neg]
    ring
  rcases le_or_gt 0 s.re with hs_nn | hs_neg
  · have hnorm_le : ‖s‖ ≤ 1 := by
      rw [hnorm_eq, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) critDelay_pos.le
    have him_le : |s.im| ≤ 1 := (Complex.abs_im_le_norm s).trans hnorm_le
    have hang_le : |s.im * critDelay| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos critDelay_pos, critDelay]
      nlinarith [abs_le.mp him_le, Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (s.im * critDelay) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp hang_le],
        by linarith [abs_le.mp hang_le]⟩
    have hs_re0 : s.re = 0 := by
      nlinarith [Real.exp_pos (-s.re * critDelay), hcos_nn]
    have hns : s.im ^ 2 = 1 := by
      have h1_sq : ‖s‖ = 1 := by rw [hnorm_eq, hs_re0, neg_zero, zero_mul, Real.exp_zero]
      have hsq : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hs_re0, h1_sq] at hsq; linarith
    rcases sq_eq_one_iff.mp hns with him1 | him_neg1
    · exact h1 (Complex.ext hs_re0 him1)
    · exact h2 (Complex.ext (by simpa using hs_re0) (by simpa using him_neg1))
  · have hnorm_lt2 : ‖s‖ < 2 := by
      rw [hnorm_eq]
      have hexp_arg : -s.re * critDelay < 2 / 3 := by
        dsimp [critDelay]
        nlinarith [Real.pi_lt_four]
      exact (Real.exp_lt_exp.mpr hexp_arg).trans exp_two_thirds_lt_two
    have him_lt2 : |s.im| < 2 := (Complex.abs_im_le_norm s).trans_lt hnorm_lt2
    have hang_lt_pi : |s.im * critDelay| < Real.pi := by
      rw [abs_mul, abs_of_pos critDelay_pos, critDelay]
      calc |s.im| * (Real.pi / 2) < 2 * (Real.pi / 2) :=
            mul_lt_mul_of_pos_right him_lt2 (by positivity)
        _ = Real.pi := by ring
    have hcos_pos : 0 < Real.cos (s.im * critDelay) := by
      by_contra hle
      push Not at hle
      have hneg_exp : -Real.exp (-s.re * critDelay) < 0 :=
        neg_lt_zero.mpr (Real.exp_pos _)
      linarith [mul_nonneg_of_nonpos_of_nonpos hneg_exp.le hle]
    have hang_lt_half : |s.im * critDelay| < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hmem : Real.pi - |s.im * critDelay| ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, abs_lt.mp hang_lt_pi], by linarith⟩
      have hcos_neg : Real.cos (s.im * critDelay) ≤ 0 := by
        rw [← Real.cos_abs (s.im * critDelay),
          show |s.im * critDelay| = Real.pi - (Real.pi - |s.im * critDelay|) by ring,
          Real.cos_pi_sub]
        exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc hmem)
      linarith
    have him_lt1 : |s.im| < 1 := by
      rw [abs_mul, abs_of_pos critDelay_pos, critDelay] at hang_lt_half
      exact lt_of_mul_lt_mul_right (by linarith [Real.pi_pos] :
        |s.im| * (Real.pi / 2) < 1 * (Real.pi / 2)) (by positivity)
    have hexp_gt1 : 1 < Real.exp (-s.re * critDelay) :=
      Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hs_neg) critDelay_pos)
    rcases lt_trichotomy s.im 0 with him_n | him0 | him_p
    · have hp : 0 < -s.im := neg_pos.mpr him_n
      have hp1 : -s.im < 1 := by rwa [abs_of_neg him_n] at him_lt1
      have hsin := Real.lt_sin_mul hp hp1
      have hsin_eq : Real.sin (Real.pi / 2 * -s.im) = -Real.sin (s.im * critDelay) := by
        rw [critDelay, ← Real.sin_neg]; congr 1; ring
      rw [hsin_eq] at hsin
      nlinarith [hexp_gt1]
    · have hsr : s.re + Real.exp (-s.re * critDelay) = 0 := by
        have := congrArg Complex.re hroot
        simp only [Complex.add_re, Complex.exp_re, harg_re, harg_im, him0, zero_mul, neg_zero,
          Real.cos_zero, mul_one, Complex.zero_re] at this
        exact this
      linarith
    · have hp1 : s.im < 1 := by rwa [abs_of_pos him_p] at him_lt1
      have hsin := Real.lt_sin_mul him_p hp1
      have hsin_eq : Real.sin (Real.pi / 2 * s.im) = Real.sin (s.im * critDelay) := by
        rw [critDelay]; ring_nf
      rw [hsin_eq] at hsin
      nlinarith [hexp_gt1]

end CriticalConstants

/-! ### 2. `dslope` Pole Subtraction and Holomorphic Strip Extension -/

section HolomorphicExtension

private noncomputable def critF1 : ℂ → ℂ := dslope critF Complex.I
private noncomputable def critF2 : ℂ → ℂ := dslope critF1 (-Complex.I)

private lemma critF1_analytic : AnalyticOnNhd ℂ critF1 Set.univ :=
  (Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_critF).dslope Complex.I

private lemma critF2_analytic : AnalyticOnNhd ℂ critF2 Set.univ :=
  critF1_analytic.dslope (-Complex.I)

private lemma critF1_eq_mul (s : ℂ) : (s - Complex.I) * critF1 s = critF s := by
  simpa [critF1, smul_eq_mul] using sub_smul_dslope_of_zero critF_I s

private lemma critF1_neg_I : critF1 (-Complex.I) = 0 := by
  have h := critF1_eq_mul (-Complex.I)
  rw [critF_neg_I] at h
  have hne : (-Complex.I - Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.zero_im] at him
    norm_num at him
  exact (mul_eq_zero.mp h).resolve_left hne

private lemma critF2_eq_mul (s : ℂ) : (s + Complex.I) * critF2 s = critF1 s := by
  simpa [critF2, sub_neg_eq_add, smul_eq_mul] using sub_smul_dslope_of_zero critF1_neg_I s

private lemma critF_eq_mul_critF2 (s : ℂ) :
    (s - Complex.I) * (s + Complex.I) * critF2 s = critF s := by
  rw [mul_assoc, critF2_eq_mul, critF1_eq_mul]

private lemma critF2_I : critF2 Complex.I = (2 * Complex.I * critAlpha)⁻¹ := by
  have h : (Complex.I + Complex.I) * critF2 Complex.I = critF1 Complex.I := critF2_eq_mul Complex.I
  rw [critF1, dslope_same, deriv_critF_I] at h
  have h2i : Complex.I + Complex.I = 2 * Complex.I := by ring
  have hne : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [h2i] at h
  refine eq_inv_of_mul_eq_one_right ?_
  calc (2 * Complex.I * critAlpha) * critF2 Complex.I
      = critAlpha * (2 * Complex.I * critF2 Complex.I) := by ring
    _ = critAlpha * critAlpha⁻¹ := by rw [h]
    _ = 1 := mul_inv_cancel₀ critAlpha_ne_zero

private lemma critF2_neg_I :
    critF2 (-Complex.I) = (-2 * Complex.I * starRingEnd ℂ critAlpha)⁻¹ := by
  have hdiff : DifferentiableAt ℂ critF1 (-Complex.I) :=
    (critF1_analytic (-Complex.I) (Set.mem_univ _)).differentiableAt
  have hd_prod : HasDerivAt (fun s : ℂ ↦ (s - Complex.I) * critF1 s)
      (1 * critF1 (-Complex.I) + (-Complex.I - Complex.I) * deriv critF1 (-Complex.I))
      (-Complex.I) :=
    ((hasDerivAt_id (-Complex.I)).sub_const Complex.I).mul hdiff.hasDerivAt
  have hd_critF : HasDerivAt critF
      (1 * critF1 (-Complex.I) + (-Complex.I - Complex.I) * deriv critF1 (-Complex.I))
      (-Complex.I) :=
    hd_prod.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (critF1_eq_mul x).symm)
  have hderiv_eq : deriv critF (-Complex.I) = (-2 * Complex.I) * critF2 (-Complex.I) := by
    rw [hd_critF.deriv, critF1_neg_I, critF2, dslope_same]
    ring
  rw [deriv_critF_neg_I] at hderiv_eq
  refine eq_inv_of_mul_eq_one_right ?_
  calc (-2 * Complex.I * starRingEnd ℂ critAlpha) * critF2 (-Complex.I)
      = starRingEnd ℂ critAlpha * ((-2 * Complex.I) * critF2 (-Complex.I)) := by ring
    _ = starRingEnd ℂ critAlpha * (starRingEnd ℂ critAlpha)⁻¹ := by rw [← hderiv_eq]
    _ = 1 := mul_inv_cancel₀ (star_ne_zero.mpr critAlpha_ne_zero)

private lemma critF2_ne_zero {s : ℂ} (hs : -1 / 3 ≤ s.re) : critF2 s ≠ 0 := by
  by_cases h1 : s = Complex.I
  · subst h1; rw [critF2_I]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) critAlpha_ne_zero)
  · by_cases h2 : s = -Complex.I
    · subst h2; rw [critF2_neg_I]
      exact inv_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (star_ne_zero.mpr critAlpha_ne_zero))
    · intro h0
      have hF0 : critF s = 0 := by rw [← critF_eq_mul_critF2 s, h0, mul_zero]
      exact scalarCriticalChar_ne_zero_of_re_ge hs h1 h2 hF0

private noncomputable def critN (s : ℂ) : ℂ :=
  (critF2 s)⁻¹ - critAlpha * (s + Complex.I) - starRingEnd ℂ critAlpha * (s - Complex.I)

private lemma critN_I : critN Complex.I = 0 := by
  rw [critN, critF2_I, inv_inv]
  ring

private lemma critN_neg_I : critN (-Complex.I) = 0 := by
  rw [critN, critF2_neg_I, inv_inv]
  ring

/-- Holomorphic extension of $(s + e^{-s\pi/2})^{-1} - \alpha/(s - i) - \bar\alpha/(s + i)$
across the simple poles $\pm i$ onto the half-plane $\{\mathrm{Re}\,s > -1/3\}$. -/
noncomputable def critGExt : ℂ → ℂ := dslope (dslope critN Complex.I) (-Complex.I)

/-- `critGExt` is complex-analytic on the open half-plane $\{\mathrm{Re}\,s > -1/3\}$. -/
theorem critGExt_analytic :
    AnalyticOnNhd ℂ critGExt {s : ℂ | -1 / 3 < s.re} := by
  let U : Set ℂ := {s : ℂ | -1 / 3 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hN_diff : DifferentiableOn ℂ critN U := by
    intro s hs
    have hf2 : DifferentiableAt ℂ critF2 s :=
      (critF2_analytic s (Set.mem_univ _)).differentiableAt
    have hinv : DifferentiableAt ℂ (fun z : ℂ ↦ (critF2 z)⁻¹) s :=
      hf2.inv (critF2_ne_zero (le_of_lt hs))
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦
        critAlpha * (z + Complex.I) + starRingEnd ℂ critAlpha * (z - Complex.I)) s := by
      fun_prop
    have heq : critN = fun z : ℂ ↦
        (critF2 z)⁻¹ - (critAlpha * (z + Complex.I) + starRingEnd ℂ critAlpha * (z - Complex.I)) :=
      funext fun z ↦ by dsimp [critN]; ring
    rw [heq]
    exact (hinv.sub hlin).differentiableWithinAt
  exact ((hN_diff.analyticOnNhd hU_open).dslope Complex.I).dslope (-Complex.I)

/-- Away from $\pm i$ and characteristic roots, `critGExt` agrees with the pole-subtracted
resolvent. -/
theorem critGExt_eq_of_ne {s : ℂ} (h1 : s ≠ Complex.I) (h2 : s ≠ -Complex.I)
    (hF : critF s ≠ 0) :
    critGExt s = (critF s)⁻¹ - critAlpha / (s - Complex.I) -
      starRingEnd ℂ critAlpha / (s + Complex.I) := by
  have hd_negI : dslope critN Complex.I (-Complex.I) = 0 := by
    have h := sub_smul_dslope_of_zero critN_I (-Complex.I)
    rw [critN_neg_I, smul_eq_mul] at h
    have hne : (-Complex.I - Complex.I) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.zero_im] at him
      norm_num at him
    exact (mul_eq_zero.mp h).resolve_left hne
  have h1_mul : (s + Complex.I) * critGExt s = dslope critN Complex.I s := by
    simpa [critGExt, sub_neg_eq_add, smul_eq_mul] using sub_smul_dslope_of_zero hd_negI s
  have h2_mul : (s - Complex.I) * (s + Complex.I) * critGExt s = critN s := by
    rw [mul_assoc, h1_mul]
    simpa [smul_eq_mul] using sub_smul_dslope_of_zero critN_I s
  have hs1 : s - Complex.I ≠ 0 := sub_ne_zero.mpr h1
  have hs2 : s + Complex.I ≠ 0 := fun h0 ↦ h2 (eq_neg_of_add_eq_zero_left h0)
  have hf2 : critF2 s ≠ 0 := by
    intro h0
    rw [← critF_eq_mul_critF2 s, h0, mul_zero] at hF
    exact hF rfl
  have hprod : (s - Complex.I) * (s + Complex.I) ≠ 0 := mul_ne_zero hs1 hs2
  calc critGExt s = critN s / ((s - Complex.I) * (s + Complex.I)) :=
        eq_div_of_mul_eq hprod (by linear_combination h2_mul)
    _ = ((critF2 s)⁻¹ - critAlpha * (s + Complex.I) - starRingEnd ℂ critAlpha * (s - Complex.I)) /
          ((s - Complex.I) * (s + Complex.I)) := rfl
    _ = (critF s)⁻¹ - critAlpha / (s - Complex.I) -
          starRingEnd ℂ critAlpha / (s + Complex.I) := by
        rw [← critF_eq_mul_critF2 s]
        field_simp [hs1, hs2, hf2]

/-- Uniform vertical-strip $O(1 / (1 + \mathrm{Im}(s)^2))$ bound on
`critGExt s - critBeta / (s + 5/4)`. -/
theorem exists_critGExt_sub_bound (σ₀ : ℝ) :
    ∃ C_R ≥ (0 : ℝ), ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ σ₀ →
      ‖critGExt s - (critBeta : ℂ) / (s - ((-5 / 4 : ℝ) : ℂ))‖ ≤ C_R / (1 + s.im ^ 2) := by
  let c₀ : ℝ := -5 / 4
  let R₀ : ℝ := 8
  let K_set : Set ℂ := {s : ℂ | -1 / 4 ≤ s.re ∧ s.re ≤ σ₀ ∧ ‖s‖ ≤ R₀}
  have hK_compact : IsCompact K_set := by
    have hclosed : IsClosed K_set :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_norm continuous_const))
    exact (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hclosed fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hs.2.2
  let g_cont : ℂ → ℝ := fun s ↦
    ‖critGExt s - (critBeta : ℂ) / (s - (c₀ : ℂ))‖ * (1 + s.im ^ 2)
  have hg_cont : ContinuousOn g_cont K_set := by
    intro s hs
    have hsU : -1 / 3 < s.re := by linarith [hs.1]
    have hsc : s - (c₀ : ℂ) ≠ 0 := by
      intro h0
      have hre : (s - (c₀ : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.sub_re, Complex.ofReal_re, c₀] at hre
      linarith [hs.1]
    have hdiff_G : DifferentiableAt ℂ critGExt s :=
      (critGExt_analytic s hsU).differentiableAt
    have hdiff_P : DifferentiableAt ℂ (fun z : ℂ ↦ (critBeta : ℂ) / (z - (c₀ : ℂ))) s :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hsc
    exact (((hdiff_G.sub hdiff_P).continuousAt.norm).mul (by fun_prop)).continuousWithinAt
  let C_far : ℝ := 2 * (4 + 2 * ‖critAlpha‖ + 2 * ‖critAlpha‖ + 5 * |critBeta| / 2)
  have hC_far_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  obtain ⟨K₀, _, hK₀⟩ : ∃ K₀ ≥ (0 : ℝ), ∀ s ∈ K_set, g_cont s ≤ K₀ := by
    rcases K_set.eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨0, le_rfl, fun s hs ↦ by rw [hEmp] at hs; exact False.elim hs⟩
    · obtain ⟨s₀, _, hs₀⟩ := hK_compact.exists_isMaxOn hNe hg_cont
      refine ⟨max (g_cont s₀) 0, le_max_right _ _, fun s hs ↦ (hs₀ hs).trans (le_max_left _ _)⟩
  refine ⟨max K₀ C_far, le_trans hC_far_nn (le_max_right _ _), fun s hs_ge hs_le ↦ ?_⟩
  have h1im : 0 < 1 + s.im ^ 2 := by positivity
  by_cases hs_norm : ‖s‖ ≤ R₀
  · rw [le_div_iff₀ h1im]
    exact (hK₀ s ⟨hs_ge, hs_le, hs_norm⟩).trans (le_max_left _ _)
  · push Not at hs_norm
    have hs_ge8 : (8 : ℝ) ≤ ‖s‖ := hs_norm.le
    have hs_ne0 : s ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hs_ge8; linarith
    have h1 : s ≠ Complex.I := fun h0 ↦ by rw [h0, Complex.norm_I] at hs_ge8; linarith
    have h2 : s ≠ -Complex.I := fun h0 ↦ by
      rw [h0, norm_neg, Complex.norm_I] at hs_ge8; linarith
    have hF_ne : critF s ≠ 0 :=
      scalarCriticalChar_ne_zero_of_re_ge (by linarith) h1 h2
    have hG_eq := critGExt_eq_of_ne h1 h2 hF_ne
    have hexp_le : ‖Complex.exp (-s * (critDelay : ℂ))‖ ≤ 2 := by
      rw [Complex.norm_exp, show (-s * (critDelay : ℂ)).re = -s.re * critDelay by
        simp [Complex.neg_re, Complex.mul_re]]
      have harg1 : -s.re * critDelay ≤ (1 / 4) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by dsimp [critDelay]; positivity)
      have harg : -s.re * critDelay < 2 / 3 := by linarith [Real.pi_lt_four]
      exact (Real.exp_lt_exp.mpr harg).le.trans exp_two_thirds_lt_two.le
    have hF_low : ‖s‖ / 2 ≤ ‖critF s‖ := by
      have htri := norm_sub_norm_le s (-Complex.exp (-s * (critDelay : ℂ)))
      rw [sub_neg_eq_add, norm_neg] at htri
      change ‖s‖ - ‖Complex.exp (-s * (critDelay : ℂ))‖ ≤ ‖critF s‖ at htri
      linarith
    have hsI_low : ‖s‖ / 2 ≤ ‖s - Complex.I‖ := by
      have htri := norm_sub_norm_le s Complex.I
      rw [Complex.norm_I] at htri; linarith
    have hspI_low : ‖s‖ / 2 ≤ ‖s + Complex.I‖ := by
      have htri := norm_sub_norm_le s (-Complex.I)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_I] at htri; linarith
    have hsc_low : ‖s‖ / 2 ≤ ‖s - (c₀ : ℂ)‖ := by
      have htri := norm_sub_norm_le s (c₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      have habs : |c₀| = 5 / 4 := by dsimp [c₀]; norm_num
      calc ‖s‖ / 2 ≤ ‖s‖ - 5 / 4 := by linarith
        _ = ‖s‖ - |c₀| := by rw [habs]
        _ ≤ ‖s - (c₀ : ℂ)‖ := htri
    have hsc_ne : s - (c₀ : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsc_low; linarith
    have hsI_ne : s - Complex.I ≠ 0 := sub_ne_zero.mpr h1
    have hspI_ne : s + Complex.I ≠ 0 := fun h0 ↦ h2 (eq_neg_of_add_eq_zero_left h0)
    have hsplit : critGExt s - (critBeta : ℂ) / (s - (c₀ : ℂ)) =
        ((critF s)⁻¹ - s⁻¹) + critAlpha * (s⁻¹ - (s - Complex.I)⁻¹) +
          starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹) +
          (critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹) := by
      rw [hG_eq, critBeta_ofReal_eq]
      ring
    have hterm1 : ‖(critF s)⁻¹ - s⁻¹‖ ≤ 4 / ‖s‖ ^ 2 := by
      have hid : (critF s)⁻¹ - s⁻¹ = -Complex.exp (-s * (critDelay : ℂ)) / (s * critF s) := by
        calc (critF s)⁻¹ - s⁻¹ = (s - critF s) / (s * critF s) := by
              field_simp [hs_ne0, hF_ne]
          _ = -Complex.exp (-s * (critDelay : ℂ)) / (s * critF s) := by rw [critF]; ring
      rw [hid, norm_div, norm_neg, norm_mul]
      calc ‖Complex.exp (-s * (critDelay : ℂ))‖ / (‖s‖ * ‖critF s‖)
          ≤ 2 / (‖s‖ * (‖s‖ / 2)) :=
            div_le_div₀ (by positivity) hexp_le (by positivity)
              (mul_le_mul_of_nonneg_left hF_low (norm_nonneg _))
        _ = 4 / ‖s‖ ^ 2 := by ring
    have hterm2 : ‖critAlpha * (s⁻¹ - (s - Complex.I)⁻¹)‖ ≤ 2 * ‖critAlpha‖ / ‖s‖ ^ 2 := by
      have hid : s⁻¹ - (s - Complex.I)⁻¹ = -Complex.I / (s * (s - Complex.I)) := by
        field_simp [hs_ne0, hsI_ne]; ring
      rw [norm_mul, hid, norm_div, norm_neg, Complex.norm_I, norm_mul]
      calc ‖critAlpha‖ * (1 / (‖s‖ * ‖s - Complex.I‖))
          ≤ ‖critAlpha‖ * (1 / (‖s‖ * (‖s‖ / 2))) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one le_rfl (by positivity)
              (mul_le_mul_of_nonneg_left hsI_low (norm_nonneg _))) (norm_nonneg _)
        _ = 2 * ‖critAlpha‖ / ‖s‖ ^ 2 := by ring
    have hterm3 :
        ‖starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹)‖ ≤ 2 * ‖critAlpha‖ / ‖s‖ ^ 2 := by
      have hid : s⁻¹ - (s + Complex.I)⁻¹ = Complex.I / (s * (s + Complex.I)) := by
        field_simp [hs_ne0, hspI_ne]; ring
      rw [norm_mul, hid, norm_div, Complex.norm_I, norm_mul, Complex.norm_conj]
      calc ‖critAlpha‖ * (1 / (‖s‖ * ‖s + Complex.I‖))
          ≤ ‖critAlpha‖ * (1 / (‖s‖ * (‖s‖ / 2))) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one le_rfl (by positivity)
              (mul_le_mul_of_nonneg_left hspI_low (norm_nonneg _))) (norm_nonneg _)
        _ = 2 * ‖critAlpha‖ / ‖s‖ ^ 2 := by ring
    have hterm4 :
        ‖(critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖ ≤ (5 * |critBeta| / 2) / ‖s‖ ^ 2 := by
      have hid : s⁻¹ - (s - (c₀ : ℂ))⁻¹ = -(c₀ : ℂ) / (s * (s - (c₀ : ℂ))) := by
        field_simp [hs_ne0, hsc_ne]; ring
      have habs : |c₀| = 5 / 4 := by dsimp [c₀]; norm_num
      rw [norm_mul, hid, norm_div, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, norm_mul, habs]
      calc |critBeta| * ((5 / 4) / (‖s‖ * ‖s - (c₀ : ℂ)‖))
          ≤ |critBeta| * ((5 / 4) / (‖s‖ * (‖s‖ / 2))) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) le_rfl (by positivity)
              (mul_le_mul_of_nonneg_left hsc_low (norm_nonneg _))) (abs_nonneg _)
        _ = (5 * |critBeta| / 2) / ‖s‖ ^ 2 := by ring
    have hsum_le :
        ‖critGExt s - (critBeta : ℂ) / (s - (c₀ : ℂ))‖ ≤ (C_far / 2) / ‖s‖ ^ 2 := by
      rw [hsplit]
      have htri : ‖((critF s)⁻¹ - s⁻¹) + critAlpha * (s⁻¹ - (s - Complex.I)⁻¹) +
            starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹) +
            (critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖ ≤
          ‖(critF s)⁻¹ - s⁻¹‖ + ‖critAlpha * (s⁻¹ - (s - Complex.I)⁻¹)‖ +
            ‖starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹)‖ +
            ‖(critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖ := by
        calc ‖((critF s)⁻¹ - s⁻¹) + critAlpha * (s⁻¹ - (s - Complex.I)⁻¹) +
              starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹) +
              (critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖
            ≤ ‖((critF s)⁻¹ - s⁻¹) + critAlpha * (s⁻¹ - (s - Complex.I)⁻¹) +
                starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹)‖ +
                ‖(critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖ := norm_add_le _ _
          _ ≤ (‖((critF s)⁻¹ - s⁻¹) + critAlpha * (s⁻¹ - (s - Complex.I)⁻¹)‖ +
                ‖starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹)‖) +
                ‖(critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖(critF s)⁻¹ - s⁻¹‖ + ‖critAlpha * (s⁻¹ - (s - Complex.I)⁻¹)‖) +
                ‖starRingEnd ℂ critAlpha * (s⁻¹ - (s + Complex.I)⁻¹)‖) +
                ‖(critBeta : ℂ) * (s⁻¹ - (s - (c₀ : ℂ))⁻¹)‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      calc ‖_‖ ≤ 4 / ‖s‖ ^ 2 + 2 * ‖critAlpha‖ / ‖s‖ ^ 2 + 2 * ‖critAlpha‖ / ‖s‖ ^ 2 +
            (5 * |critBeta| / 2) / ‖s‖ ^ 2 :=
          htri.trans (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4)
        _ = (C_far / 2) / ‖s‖ ^ 2 := by dsimp [C_far]; ring
    have hnorm_sq : 1 + s.im ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
      have h1_sq : (1 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
      have h2_sq : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
        have hns : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [sq_nonneg s.re]
      linarith
    have hmain : ‖critGExt s - (critBeta : ℂ) / (s - (c₀ : ℂ))‖ ≤ C_far / (1 + s.im ^ 2) := by
      calc ‖critGExt s - (critBeta : ℂ) / (s - (c₀ : ℂ))‖
          ≤ (C_far / 2) / ‖s‖ ^ 2 := hsum_le
        _ ≤ (C_far / 2) / ((1 + s.im ^ 2) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = C_far / (1 + s.im ^ 2) := by field_simp
    exact hmain.trans (div_le_div_of_nonneg_right (le_max_right _ _) h1im.le)

end HolomorphicExtension

end Papers.arxiv_2606_20685
