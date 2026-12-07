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

public import Papers.arxiv_2604_27951.SymmetricCase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Origin Radial Behavior and Laplace Scaling

This module formalizes Section 4.1 (Theorem 4.1, Remark 4.2, and Example 4.3) of Jules
Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951v2`):

1. **Laplace transform scaling**:
   * Two-sided power-law bounds $C_1 \lambda^{\alpha - 1} \le \|\phi_\pm(\lambda x)\| \le
     C_2 \lambda^{\alpha - 1}$ as $\lambda \to +\infty$ for $\mp\mathrm{Re}(x) > 0$,
     derived from Theorem 3.6 (a).
   * Bivariate scaling $\|\phi(\lambda it, \lambda y)\| \le C \lambda^{\alpha - 2}$ along rays
     $t \ne 0, y < -|t|$, derived from the kernel functional equation and
     Theorem 3.6 (b).
2. **ADN system and polar oblique-Laplace profile**:
   * Polar-coordinate identities reducing $\Delta(c(\theta) r^{-\alpha}) = 0$ and
     $(\partial_v - r_\pm \partial_u)(c(\theta) r^{-\alpha}) = 0$ on $\pm u > 0$ to the angular
     problem $c''(\theta) + \alpha^2 c(\theta) = 0$ with $c'(0) + \alpha r_+ c(0) = 0$ and
     $c'(\pi) + \alpha r_- c(\pi) = 0$.
   * Uniqueness, existence, and strict positivity of
     $c(\theta) \propto \sin(\delta_+ - \alpha\theta)$ on $[0, \pi]$, integrability of
     $r^{-\alpha}$ near $0$, equivalence with Varadhan--Williams' driftless angular profile
     $\cos(\alpha\theta - \theta_1)$, and verification on the explicit symmetric density
     (Proposition 3.7).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Origin Laplace Scaling -/

section OriginLaplaceScaling

private lemma norm_cpow_ofReal_of_ne_zero {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖z ^ ((r : ℝ) : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-- Scaling behavior of $\phi_+(\lambda x)$ as $\lambda \to +\infty$ for fixed $\mathrm{Re}(x)
< 0$ (`main.tex`, lines 521--523): there exist constants $0 < C_1 \le C_2$ such
that $C_1 \lambda^{\alpha - 1} \le \|\phi_+(\lambda x)\| \le C_2 \lambda^{\alpha - 1}$ for all
sufficiently large $\lambda$. -/
theorem laplace_pos_asymptotic_scaling {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    {x : ℂ} (hx : x.re < 0) :
    ∃ C₁ C₂ Λ₀ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < Λ₀ ∧
      ∀ lam : ℝ, Λ₀ ≤ lam →
        C₁ * lam ^ (vwAlpha rPos rNeg - 1) ≤ ‖lateralLaplacePos πPos ((lam : ℂ) * x)‖ ∧
        ‖lateralLaplacePos πPos ((lam : ℂ) * x)‖ ≤ C₂ * lam ^ (vwAlpha rPos rNeg - 1) := by
  obtain ⟨c, ⟨hc_val, hpos, _⟩, _⟩ :=
    explicit_laplace_off_imag hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨_, halpha_lt⟩ := hrec.vwAlpha_mem_Ioo
  have h1malpha : 0 < 1 - vwAlpha rPos rNeg := sub_pos.mpr halpha_lt
  have hc_ne : c ≠ 0 := by
    rw [hc_val, canonicalBvpSolutionPos_def]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl Complex.I_ne_zero)
    · have hmass : 0 < (mu1 - mu2 * rNeg) / (rNeg - rPos) :=
        div_pos (by linarith [hrec.mu1_sub_rNeg_mul_mu2_pos]) (sub_pos.mpr hrec.rPos_lt_rNeg)
      exact Complex.ofReal_ne_zero.mpr hmass.ne'
  obtain ⟨M, _, hF_bounds⟩ := canonicalBvpSolution_bounds hrec
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (abs_pos.mpr hx.ne) (Complex.abs_re_le_norm x)
  set Λ₀ : ℝ := max 1 (2 / ‖x‖)
  have hΛ₀_pos : 0 < Λ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C₁ : ℝ := ‖c‖ * ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp (-M)
  set C₂ : ℝ := ‖c‖ * ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp M
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hc_ne) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.exp_pos _)
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    dsimp [C₁, C₂]
    have hpow_le : ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) ≤
        ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) := by
      rw [show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by linarith) h1malpha.le)
    have hexp_le : Real.exp (-M) ≤ Real.exp M := by
      have hM_nonneg : 0 ≤ M := by
        have h1 := (hF_bounds Complex.I (by simp)).1.trans (hF_bounds Complex.I (by simp)).2
        linarith [Real.exp_le_exp.mp h1]
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg c)) hexp_le
      (Real.exp_pos _).le (by positivity)
  refine ⟨C₁, C₂, Λ₀, hC₁_pos, hC₁_le_C₂, hΛ₀_pos, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀_pos hlam
  have hlam_re : ((lam : ℂ) * x).re < 0 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hlam_pos hx
  have h2_le : 2 ≤ lam * ‖x‖ := by
    have h1 : 2 / ‖x‖ ≤ lam := le_trans (le_max_right _ _) hlam
    exact (div_le_iff₀ hx_pos).mp h1
  set w : ℂ := -Complex.I * ((lam : ℂ) * x - 1)
  have hw_norm : ‖w‖ = ‖(lam : ℂ) * x - 1‖ := by simp [w]
  have hw_low : (1 / 2 : ℝ) * (lam * ‖x‖) ≤ ‖w‖ := by
    rw [hw_norm]
    have htri := norm_sub_norm_le ((lam : ℂ) * x) 1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, norm_one] at htri
    linarith
  have hw_high : ‖w‖ ≤ (3 / 2 : ℝ) * (lam * ‖x‖) := by
    rw [hw_norm]
    have htri := norm_sub_le ((lam : ℂ) * x) 1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, norm_one] at htri
    linarith
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_low
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hpow_norm : ‖(w ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹‖ =
      ‖w‖ ^ (vwAlpha rPos rNeg - 1) := by
    rw [norm_inv, norm_cpow_ofReal_of_ne_zero hw_ne,
      show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring, Real.rpow_neg hw_pos.le]
  have hpow_low : ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1) ≤
      ‖w‖ ^ (vwAlpha rPos rNeg - 1) := by
    rw [← Real.mul_rpow (by positivity) hlam_pos.le,
      show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
      Real.rpow_neg (by positivity), Real.rpow_neg hw_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hw_pos _) ?_
    refine Real.rpow_le_rpow hw_pos.le ?_ h1malpha.le
    linarith
  have hpow_high : ‖w‖ ^ (vwAlpha rPos rNeg - 1) ≤
      ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1) := by
    rw [← Real.mul_rpow (by positivity) hlam_pos.le,
      show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
      Real.rpow_neg hw_pos.le, Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ h1malpha.le
    linarith
  have hzim : (-Complex.I * ((lam : ℂ) * x)).im ≠ 0 := by
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, one_mul, zero_add]
    exact neg_ne_zero.mpr (mul_ne_zero hlam_pos.ne' hx.ne)
  obtain ⟨hF_low, hF_high⟩ := hF_bounds (-Complex.I * ((lam : ℂ) * x)) hzim
  rw [hpos ((lam : ℂ) * x) hlam_re]
  change C₁ * lam ^ (vwAlpha rPos rNeg - 1) ≤
    ‖c * (w ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
      canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖ ∧
    ‖c * (w ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
      canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖ ≤
    C₂ * lam ^ (vwAlpha rPos rNeg - 1)
  rw [norm_mul, norm_mul, hpow_norm]
  refine ⟨?_, ?_⟩
  · dsimp [C₁]
    calc ‖c‖ * ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp (-M) *
          lam ^ (vwAlpha rPos rNeg - 1)
      _ = ‖c‖ * (((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1)) *
            Real.exp (-M) := by ring
      _ ≤ ‖c‖ * ‖w‖ ^ (vwAlpha rPos rNeg - 1) *
            ‖canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖ := by
          gcongr
  · dsimp [C₂]
    calc ‖c‖ * ‖w‖ ^ (vwAlpha rPos rNeg - 1) *
          ‖canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖
      _ ≤ ‖c‖ * (((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1)) *
            Real.exp M := by
          gcongr
      _ = ‖c‖ * ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp M *
            lam ^ (vwAlpha rPos rNeg - 1) := by ring

/-- Symmetric scaling behavior of $\phi_-(\lambda x)$ as $\lambda \to +\infty$ for fixed
$\mathrm{Re}(x) > 0$ (`main.tex`, line 524). -/
theorem laplace_neg_asymptotic_scaling {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    {x : ℂ} (hx : 0 < x.re) :
    ∃ C₁ C₂ Λ₀ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < Λ₀ ∧
      ∀ lam : ℝ, Λ₀ ≤ lam →
        C₁ * lam ^ (vwAlpha rPos rNeg - 1) ≤ ‖lateralLaplaceNeg πNeg ((lam : ℂ) * x)‖ ∧
        ‖lateralLaplaceNeg πNeg ((lam : ℂ) * x)‖ ≤ C₂ * lam ^ (vwAlpha rPos rNeg - 1) := by
  obtain ⟨c, ⟨hc_val, _, hneg⟩, _⟩ :=
    explicit_laplace_off_imag hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨_, halpha_lt⟩ := hrec.vwAlpha_mem_Ioo
  have h1malpha : 0 < 1 - vwAlpha rPos rNeg := sub_pos.mpr halpha_lt
  have hc_ne : c ≠ 0 := by
    rw [hc_val, canonicalBvpSolutionPos_def]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl Complex.I_ne_zero)
    · have hmass : 0 < (mu1 - mu2 * rNeg) / (rNeg - rPos) :=
        div_pos (by linarith [hrec.mu1_sub_rNeg_mul_mu2_pos]) (sub_pos.mpr hrec.rPos_lt_rNeg)
      exact Complex.ofReal_ne_zero.mpr hmass.ne'
  obtain ⟨M, _, hF_bounds⟩ := canonicalBvpSolution_bounds hrec
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (abs_pos.mpr hx.ne') (Complex.abs_re_le_norm x)
  set Λ₀ : ℝ := max 1 (2 / ‖x‖)
  have hΛ₀_pos : 0 < Λ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))‖ =
      1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) =
        ((2 * Real.pi * (1 - vwAlpha rPos rNeg) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  set C₁ : ℝ := ‖c‖ * ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp (-M)
  set C₂ : ℝ := ‖c‖ * ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp M
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hc_ne) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.exp_pos _)
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    dsimp [C₁, C₂]
    have hpow_le : ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) ≤
        ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) := by
      rw [show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by linarith) h1malpha.le)
    have hexp_le : Real.exp (-M) ≤ Real.exp M := by
      have hM_nonneg : 0 ≤ M := by
        have h1 := (hF_bounds Complex.I (by simp)).1.trans (hF_bounds Complex.I (by simp)).2
        linarith [Real.exp_le_exp.mp h1]
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg c)) hexp_le
      (Real.exp_pos _).le (by positivity)
  refine ⟨C₁, C₂, Λ₀, hC₁_pos, hC₁_le_C₂, hΛ₀_pos, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀_pos hlam
  have hlam_re : 0 < ((lam : ℂ) * x).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hlam_pos hx
  have h2_le : 2 ≤ lam * ‖x‖ := by
    have h1 : 2 / ‖x‖ ≤ lam := le_trans (le_max_right _ _) hlam
    exact (div_le_iff₀ hx_pos).mp h1
  set w : ℂ := -Complex.I * ((lam : ℂ) * x + 1)
  have hw_norm : ‖w‖ = ‖(lam : ℂ) * x + 1‖ := by simp [w]
  have hw_low : (1 / 2 : ℝ) * (lam * ‖x‖) ≤ ‖w‖ := by
    rw [hw_norm]
    have htri : ‖(lam : ℂ) * x‖ - ‖(1 : ℂ)‖ ≤ ‖(lam : ℂ) * x + 1‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le ((lam : ℂ) * x) (-1)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, norm_one] at htri
    linarith
  have hw_high : ‖w‖ ≤ (3 / 2 : ℝ) * (lam * ‖x‖) := by
    rw [hw_norm]
    have htri := norm_add_le ((lam : ℂ) * x) 1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, norm_one] at htri
    linarith
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_low
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hpow_norm :
      ‖(Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
        w ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹‖ =
      ‖w‖ ^ (vwAlpha rPos rNeg - 1) := by
    rw [norm_inv, norm_mul, hexp_norm, one_mul, norm_cpow_ofReal_of_ne_zero hw_ne,
      show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring, Real.rpow_neg hw_pos.le]
  have hpow_low : ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1) ≤
      ‖w‖ ^ (vwAlpha rPos rNeg - 1) := by
    rw [← Real.mul_rpow (by positivity) hlam_pos.le,
      show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
      Real.rpow_neg (by positivity), Real.rpow_neg hw_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hw_pos _) ?_
    refine Real.rpow_le_rpow hw_pos.le ?_ h1malpha.le
    linarith
  have hpow_high : ‖w‖ ^ (vwAlpha rPos rNeg - 1) ≤
      ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1) := by
    rw [← Real.mul_rpow (by positivity) hlam_pos.le,
      show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
      Real.rpow_neg hw_pos.le, Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ h1malpha.le
    linarith
  have hzim : (-Complex.I * ((lam : ℂ) * x)).im ≠ 0 := by
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, one_mul, zero_add]
    exact neg_ne_zero.mpr (mul_ne_zero hlam_pos.ne' hx.ne')
  obtain ⟨hF_low, hF_high⟩ := hF_bounds (-Complex.I * ((lam : ℂ) * x)) hzim
  rw [hneg ((lam : ℂ) * x) hlam_re]
  change C₁ * lam ^ (vwAlpha rPos rNeg - 1) ≤
    ‖c * (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
      w ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
      canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖ ∧
    ‖c * (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
      w ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
      canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖ ≤
    C₂ * lam ^ (vwAlpha rPos rNeg - 1)
  rw [norm_mul, norm_mul, hpow_norm]
  refine ⟨?_, ?_⟩
  · dsimp [C₁]
    calc ‖c‖ * ((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp (-M) *
          lam ^ (vwAlpha rPos rNeg - 1)
      _ = ‖c‖ * (((3 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1)) *
            Real.exp (-M) := by ring
      _ ≤ ‖c‖ * ‖w‖ ^ (vwAlpha rPos rNeg - 1) *
            ‖canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖ := by
          gcongr
  · dsimp [C₂]
    calc ‖c‖ * ‖w‖ ^ (vwAlpha rPos rNeg - 1) *
          ‖canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * ((lam : ℂ) * x))‖
      _ ≤ ‖c‖ * (((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1)) *
            Real.exp M := by
          gcongr
      _ = ‖c‖ * ((1 / 2 : ℝ) * ‖x‖) ^ (vwAlpha rPos rNeg - 1) * Real.exp M *
            lam ^ (vwAlpha rPos rNeg - 1) := by ring

/-- Scaling behavior $\phi(\lambda it, \lambda y) = O(\lambda^{\alpha - 2})$ as $\lambda \to
+\infty$ along rays $t \ne 0$, $y < -|t|$ (`main.tex`, line 527), deduced from the kernel
functional equation and Theorem 3.6 (b). -/
theorem bivariate_laplace_asymptotic_scaling {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    {t y : ℝ} (ht : t ≠ 0) (hy : y < -|t|) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
      ‖bivariateLaplace πMeasure (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)‖ ≤
        C * lam ^ (vwAlpha rPos rNeg - 2) := by
  obtain ⟨c, ⟨_, hpos_im, hneg_im⟩, _⟩ :=
    explicit_laplace_on_imag hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨_, halpha_lt⟩ := hrec.vwAlpha_mem_Ioo
  have h1malpha : 0 < 1 - vwAlpha rPos rNeg := sub_pos.mpr halpha_lt
  obtain ⟨M, _, hF_bounds⟩ := canonicalBvpSolution_bounds hrec
  have hbdry_bound : ∀ s : ℝ,
      ‖canonicalBvpSolutionPos rPos rNeg mu1 mu2 s‖ ≤ Real.exp M ∧
      ‖canonicalBvpSolutionNeg rPos rNeg mu1 mu2 s‖ ≤ Real.exp M := by
    intro s
    refine ⟨?_, ?_⟩
    · have htend := (tendsto_canonicalBvpSolution_above hrec s).norm
      have htend_seq : Tendsto (fun n : ℕ ↦ (s : ℂ) + Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ))
          atTop (𝓝[{z : ℂ | 0 < z.im}] (s : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n : ℕ ↦ ?_⟩
        · have hlim : Tendsto (fun n : ℕ ↦ (s : ℂ) + Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ))
              atTop (𝓝 ((s : ℂ) + Complex.I * (((0 : ℝ) : ℂ)))) :=
            Tendsto.add tendsto_const_nhds (Tendsto.const_mul Complex.I
              (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))))
          simpa using hlim
        · change 0 < ((s : ℂ) + Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)).im
          simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
          positivity
      have := htend_seq.neBot
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
      exact (hF_bounds z hz.ne').2
    · have htend := (tendsto_canonicalBvpSolution_below hrec s).norm
      have htend_seq : Tendsto (fun n : ℕ ↦ (s : ℂ) - Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ))
          atTop (𝓝[{z : ℂ | z.im < 0}] (s : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n : ℕ ↦ ?_⟩
        · have hlim : Tendsto (fun n : ℕ ↦ (s : ℂ) - Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ))
              atTop (𝓝 ((s : ℂ) - Complex.I * (((0 : ℝ) : ℂ)))) :=
            Tendsto.sub tendsto_const_nhds (Tendsto.const_mul Complex.I
              (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))))
          simpa using hlim
        · change ((s : ℂ) - Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)).im < 0
          simp only [sub_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add,
            zero_sub, neg_lt_zero]
          positivity
      have := htend_seq.neBot
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
      exact (hF_bounds z hz.ne).2
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))‖ =
      1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) =
        ((2 * Real.pi * (1 - vwAlpha rPos rNeg) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hy_neg : y < 0 := lt_of_lt_of_le hy (neg_nonpos.mpr (abs_nonneg t))
  have hy2_sub_t2 : 0 < (y ^ 2 - t ^ 2) / 2 := by
    have habs : |t| < -y := by linarith
    have hsq : t ^ 2 < y ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    linarith
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  set C_lat : ℝ := ‖c‖ * |t| ^ (vwAlpha rPos rNeg - 1) * Real.exp M
  set kSum : ℝ := ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ +
    ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖
  set C : ℝ := (kSum * C_lat + 1) / ((y ^ 2 - t ^ 2) / 2)
  refine ⟨C, by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hfe := kernel_functional_equation hsupp hsuppPos hsuppNeg hbar
    (x := Complex.I * ((lam * t : ℝ) : ℂ)) (by simp)
    (y := ((lam * y : ℝ) : ℂ)) (by simp [mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hy_neg.le])
  have hK_re : (kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)).re =
      lam ^ 2 * ((y ^ 2 - t ^ 2) / 2) + lam * (mu2 * y) := by
    have heq : kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) =
        ((lam ^ 2 * ((y ^ 2 - t ^ 2) / 2) + lam * (mu2 * y) : ℝ) : ℂ) +
        ((lam * (mu1 * t) : ℝ) : ℂ) * Complex.I := by
      rw [kernelPoly_def]
      calc ((1 / 2 : ℂ) * ((Complex.I * ((lam * t : ℝ) : ℂ)) ^ 2 + ((lam * y : ℝ) : ℂ) ^ 2) +
            (mu1 : ℂ) * (Complex.I * ((lam * t : ℝ) : ℂ)) + (mu2 : ℂ) * ((lam * y : ℝ) : ℂ))
        _ = (1 / 2 : ℂ) * (Complex.I ^ 2 * ((lam * t : ℝ) : ℂ) ^ 2 + ((lam * y : ℝ) : ℂ) ^ 2) +
              (mu1 : ℂ) * (Complex.I * ((lam * t : ℝ) : ℂ)) + (mu2 : ℂ) * ((lam * y : ℝ) : ℂ) := by
              ring
        _ = (1 / 2 : ℂ) * ((-1) * ((lam * t : ℝ) : ℂ) ^ 2 + ((lam * y : ℝ) : ℂ) ^ 2) +
              (mu1 : ℂ) * (Complex.I * ((lam * t : ℝ) : ℂ)) + (mu2 : ℂ) * ((lam * y : ℝ) : ℂ) := by
              rw [Complex.I_sq]
        _ = ((lam ^ 2 * ((y ^ 2 - t ^ 2) / 2) + lam * (mu2 * y) : ℝ) : ℂ) +
              ((lam * (mu1 * t) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
    rw [heq]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero]
    ring
  have hK_low : lam ^ 2 * ((y ^ 2 - t ^ 2) / 2) ≤
      ‖kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)‖ := by
    have hmu2y : 0 < lam * (mu2 * y) :=
      mul_pos hlam_pos (mul_pos_of_neg_of_neg hrec.1 hy_neg)
    have h1 : lam ^ 2 * ((y ^ 2 - t ^ 2) / 2) ≤
        (kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)).re := by
      linarith
    exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hK_ne : kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hK_low
    have : 0 < lam ^ 2 * ((y ^ 2 - t ^ 2) / 2) := mul_pos (sq_pos_of_pos hlam_pos) hy2_sub_t2
    linarith
  have hlat_pos_bd : ‖lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤
      C_lat * lam ^ (vwAlpha rPos rNeg - 1) := by
    rw [hpos_im (lam * t)]
    have h1 : Complex.exp ((1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 (lam * t)) *
        Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
          cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
            (logGTildeLimit rPos rNeg) (lam * t)) =
        canonicalBvpSolutionPos rPos rNeg mu1 mu2 (lam * t) := by
      rw [canonicalBvpSolutionPos_def, canonicalLogCauchyPos_def, Complex.exp_add]
    rw [mul_assoc (c * _), h1, norm_mul, norm_mul, norm_inv]
    have hw_ne : (((lam * t : ℝ) : ℂ) + Complex.I) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have hw_ge : lam * |t| ≤ ‖((lam * t : ℝ) : ℂ) + Complex.I‖ := by
      have hre : (((lam * t : ℝ) : ℂ) + Complex.I).re = lam * t := by simp
      calc lam * |t| = |lam * t| := by rw [abs_mul, abs_of_pos hlam_pos]
        _ = |(((lam * t : ℝ) : ℂ) + Complex.I).re| := by rw [hre]
        _ ≤ ‖((lam * t : ℝ) : ℂ) + Complex.I‖ := Complex.abs_re_le_norm _
    rw [norm_cpow_ofReal_of_ne_zero hw_ne,
      ← Real.rpow_neg (norm_nonneg _),
      ← show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring]
    have hpow_le : ‖((lam * t : ℝ) : ℂ) + Complex.I‖ ^ (vwAlpha rPos rNeg - 1) ≤
        |t| ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1) := by
      rw [← Real.mul_rpow ht_pos.le hlam_pos.le,
        show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
      refine Real.rpow_le_rpow (by positivity) ?_ h1malpha.le
      linarith
    have hF_p := (hbdry_bound (lam * t)).1
    dsimp [C_lat]
    calc ‖c‖ * ‖((lam * t : ℝ) : ℂ) + Complex.I‖ ^ (vwAlpha rPos rNeg - 1) *
          ‖canonicalBvpSolutionPos rPos rNeg mu1 mu2 (lam * t)‖
      _ ≤ ‖c‖ * (|t| ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1)) * Real.exp M := by
          gcongr
      _ = ‖c‖ * |t| ^ (vwAlpha rPos rNeg - 1) * Real.exp M *
            lam ^ (vwAlpha rPos rNeg - 1) := by ring
  have hlat_neg_bd : ‖lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤
      C_lat * lam ^ (vwAlpha rPos rNeg - 1) := by
    rw [hneg_im (lam * t)]
    have h1 : Complex.exp (-(1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 (lam * t)) *
        Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
          cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
            (logGTildeLimit rPos rNeg) (lam * t)) =
        canonicalBvpSolutionNeg rPos rNeg mu1 mu2 (lam * t) := by
      rw [canonicalBvpSolutionNeg_def, canonicalLogCauchyNeg_def, Complex.exp_add]
    rw [mul_assoc (c * _), h1, norm_mul, norm_mul, norm_inv, norm_mul, hexp_norm, one_mul]
    have hw_ne : (((lam * t : ℝ) : ℂ) - Complex.I) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have hw_ge : lam * |t| ≤ ‖((lam * t : ℝ) : ℂ) - Complex.I‖ := by
      have hre : (((lam * t : ℝ) : ℂ) - Complex.I).re = lam * t := by simp
      calc lam * |t| = |lam * t| := by rw [abs_mul, abs_of_pos hlam_pos]
        _ = |(((lam * t : ℝ) : ℂ) - Complex.I).re| := by rw [hre]
        _ ≤ ‖((lam * t : ℝ) : ℂ) - Complex.I‖ := Complex.abs_re_le_norm _
    rw [norm_cpow_ofReal_of_ne_zero hw_ne,
      ← Real.rpow_neg (norm_nonneg _),
      ← show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring]
    have hpow_le : ‖((lam * t : ℝ) : ℂ) - Complex.I‖ ^ (vwAlpha rPos rNeg - 1) ≤
        |t| ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1) := by
      rw [← Real.mul_rpow ht_pos.le hlam_pos.le,
        show vwAlpha rPos rNeg - 1 = -(1 - vwAlpha rPos rNeg) by ring,
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
      refine Real.rpow_le_rpow (by positivity) ?_ h1malpha.le
      linarith
    have hF_n := (hbdry_bound (lam * t)).2
    dsimp [C_lat]
    calc ‖c‖ * ‖((lam * t : ℝ) : ℂ) - Complex.I‖ ^ (vwAlpha rPos rNeg - 1) *
          ‖canonicalBvpSolutionNeg rPos rNeg mu1 mu2 (lam * t)‖
      _ ≤ ‖c‖ * (|t| ^ (vwAlpha rPos rNeg - 1) * lam ^ (vwAlpha rPos rNeg - 1)) * Real.exp M := by
          gcongr
      _ = ‖c‖ * |t| ^ (vwAlpha rPos rNeg - 1) * Real.exp M *
            lam ^ (vwAlpha rPos rNeg - 1) := by ring
  have hkPos_norm :
      ‖boundaryPolyPos rPos (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)‖ =
      lam * ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ := by
    have heq : boundaryPolyPos rPos (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) =
        (lam : ℂ) * ((rPos : ℂ) * (Complex.I * t) + (y : ℂ)) := by
      rw [boundaryPolyPos_def]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have hkNeg_norm :
      ‖boundaryPolyNeg rNeg (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)‖ =
      lam * ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ := by
    have heq : boundaryPolyNeg rNeg (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) =
        (lam : ℂ) * ((rNeg : ℂ) * (Complex.I * t) + (y : ℂ)) := by
      rw [boundaryPolyNeg_def]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have hphi_eq :
      bivariateLaplace πMeasure (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) =
      -(boundaryPolyPos rPos (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
          lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ)) +
        boundaryPolyNeg rNeg (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
          lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))) /
      kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) := by
    rw [eq_div_iff hK_ne]
    linear_combination hfe
  rw [hphi_eq, norm_div, norm_neg]
  have hnum_le :
      ‖boundaryPolyPos rPos (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
          lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ)) +
        boundaryPolyNeg rNeg (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
          lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤
      (kSum * C_lat + 1) * lam ^ (vwAlpha rPos rNeg) := by
    have htri := norm_add_le
      (boundaryPolyPos rPos (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
        lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ)))
      (boundaryPolyNeg rNeg (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
        lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ)))
    rw [norm_mul, norm_mul, hkPos_norm, hkNeg_norm] at htri
    have hpow_add : lam * lam ^ (vwAlpha rPos rNeg - 1) = lam ^ (vwAlpha rPos rNeg) := by
      conv_lhs => arg 1; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam_pos]
      congr 1; ring
    have hsum1 : lam * ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
          ‖lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ))‖ +
        lam * ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
          ‖lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤
        kSum * C_lat * lam ^ (vwAlpha rPos rNeg) := by
      have h1 : lam * ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
            ‖lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤
          ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ * C_lat * lam ^ (vwAlpha rPos rNeg) := by
        calc lam * ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
              ‖lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ))‖
          _ ≤ lam * ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
                (C_lat * lam ^ (vwAlpha rPos rNeg - 1)) := by gcongr
          _ = ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ * C_lat *
                (lam * lam ^ (vwAlpha rPos rNeg - 1)) := by ring
          _ = ‖(rPos : ℂ) * (Complex.I * t) + (y : ℂ)‖ * C_lat *
                lam ^ (vwAlpha rPos rNeg) := by rw [hpow_add]
      have h2 : lam * ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
            ‖lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤
          ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ * C_lat * lam ^ (vwAlpha rPos rNeg) := by
        calc lam * ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
              ‖lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))‖
          _ ≤ lam * ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ *
                (C_lat * lam ^ (vwAlpha rPos rNeg - 1)) := by gcongr
          _ = ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ * C_lat *
                (lam * lam ^ (vwAlpha rPos rNeg - 1)) := by ring
          _ = ‖(rNeg : ℂ) * (Complex.I * t) + (y : ℂ)‖ * C_lat *
                lam ^ (vwAlpha rPos rNeg) := by rw [hpow_add]
      dsimp [kSum]
      linarith
    have hnonneg : 0 ≤ lam ^ (vwAlpha rPos rNeg) := Real.rpow_nonneg hlam_pos.le _
    linarith
  have hpow_sub2 : lam ^ (vwAlpha rPos rNeg) / lam ^ 2 = lam ^ (vwAlpha rPos rNeg - 2) := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_sub hlam_pos]
    norm_num
  calc ‖boundaryPolyPos rPos (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
          lateralLaplacePos πPos (Complex.I * ((lam * t : ℝ) : ℂ)) +
        boundaryPolyNeg rNeg (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ) *
          lateralLaplaceNeg πNeg (Complex.I * ((lam * t : ℝ) : ℂ))‖ /
        ‖kernelPoly mu1 mu2 (Complex.I * ((lam * t : ℝ) : ℂ)) ((lam * y : ℝ) : ℂ)‖
    _ ≤ ((kSum * C_lat + 1) * lam ^ (vwAlpha rPos rNeg)) / (lam ^ 2 * ((y ^ 2 - t ^ 2) / 2)) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos (sq_pos_of_pos hlam_pos) hy2_sub_t2) hK_low
    _ = C * (lam ^ (vwAlpha rPos rNeg) / lam ^ 2) := by
        dsimp [C]
        rw [div_mul_div_comm, mul_comm ((y ^ 2 - t ^ 2) / 2)]
    _ = C * lam ^ (vwAlpha rPos rNeg - 2) := by rw [hpow_sub2]

end OriginLaplaceScaling

/-! ### 2. ADN Elliptic System and Polar Oblique-Laplace Profile (Theorem 4.1) -/

section PolarObliqueLaplace

/-- Agmon--Douglis--Nirenberg (ADN) elliptic boundary value system satisfied by the stationary
density $\pi(u, v)$ (Remark 2.2, lines 167--172): $\pi$ is $C^2$ on
$\mathbb{H}_+ \setminus \{(0, 0)\}$ and satisfies
$$\mathcal{L}^* \pi = \frac{1}{2}\Delta \pi - \mu \cdot \nabla \pi = 0 \quad \text{on }
\overset{\circ}{\mathbb{H}}_+, \qquad
\left(\frac{\partial^+}{\partial v} - r_\pm \frac{\partial}{\partial u} - 2\mu_2\right)
\pi(u, 0) = 0 \quad \text{for } \pm u > 0,$$
where $\frac{\partial^+}{\partial v}$ denotes the inward normal derivative from $\{v \ge 0\}$. -/
@[expose] def SatisfiesAdnEllipticSystem (rPos rNeg mu1 mu2 : ℝ) (πFn : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 πFn (upperHalfPlane2D \ {(0, 0)}) ∧
  (∀ u v : ℝ, 0 < v →
    (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ πFn (r, v)) s) u +
      deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ πFn (u, r)) s) v) -
    (mu1 * deriv (fun r : ℝ ↦ πFn (r, v)) u + mu2 * deriv (fun r : ℝ ↦ πFn (u, r)) v) = 0) ∧
  (∀ u : ℝ, 0 < u →
    derivWithin (fun r : ℝ ↦ πFn (u, r)) (Ici 0) 0 -
      rPos * deriv (fun r : ℝ ↦ πFn (r, 0)) u - 2 * mu2 * πFn (u, 0) = 0) ∧
  (∀ u : ℝ, u < 0 →
    derivWithin (fun r : ℝ ↦ πFn (u, r)) (Ici 0) 0 -
      rNeg * deriv (fun r : ℝ ↦ πFn (r, 0)) u - 2 * mu2 * πFn (u, 0) = 0)

/-- Leading-order homogeneous oblique-Laplace boundary value system satisfied by the principal
radial asymptote $\pi_0(r\cos\theta, r\sin\theta) = c(\theta) r^{-\alpha}$ near the origin
(`main.tex`, lines 531--536): $\pi_0$ is $C^2$ on $\mathbb{H}_+ \setminus \{(0, 0)\}$ and satisfies
$$\Delta \pi_0 = 0 \quad \text{on } \overset{\circ}{\mathbb{H}}_+, \qquad
\left(\frac{\partial^+}{\partial v} - r_\pm \frac{\partial}{\partial u}\right)\pi_0(u, 0) = 0
\quad \text{for } \pm u > 0,$$
where $\frac{\partial^+}{\partial v}$ denotes the inward normal derivative from $\{v \ge 0\}$. -/
@[expose] def SatisfiesLeadingObliqueLaplaceSystem (rPos rNeg : ℝ) (π₀ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 π₀ (upperHalfPlane2D \ {(0, 0)}) ∧
  (∀ u v : ℝ, 0 < v →
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ π₀ (r, v)) s) u +
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ π₀ (u, r)) s) v = 0) ∧
  (∀ u : ℝ, 0 < u →
    derivWithin (fun r : ℝ ↦ π₀ (u, r)) (Ici 0) 0 -
      rPos * deriv (fun r : ℝ ↦ π₀ (r, 0)) u = 0) ∧
  (∀ u : ℝ, u < 0 →
    derivWithin (fun r : ℝ ↦ π₀ (u, r)) (Ici 0) 0 -
      rNeg * deriv (fun r : ℝ ↦ π₀ (r, 0)) u = 0)

/-- Polar Laplacian identity (`main.tex`, line 538): for any twice-differentiable angular function
$c : \mathbb{R} \to \mathbb{R}$ and $r > 0$,
$$\left(\frac{\partial^2}{\partial r^2} + \frac{1}{r}\frac{\partial}{\partial r} +
\frac{1}{r^2}\frac{\partial^2}{\partial \theta^2}\right)\bigl(c(\theta) r^{-\alpha}\bigr) =
r^{-\alpha - 2}\bigl(c''(\theta) + \alpha^2 c(\theta)\bigr).$$ -/
theorem polar_laplacian_radial_identity (c : ℝ → ℝ) (α r θ : ℝ) (hr : 0 < r) :
    deriv (fun s : ℝ ↦ deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) s) r +
      r⁻¹ * deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) r +
      r⁻¹ ^ 2 * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ c ψ * r ^ (-α)) φ) θ =
    (deriv (deriv c) θ + α ^ 2 * c θ) * r ^ (-α - 2) := by
  have hd1 : ∀ s ∈ Ioi (0 : ℝ),
      deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) s = (-α * c θ) * s ^ (-α - 1) := by
    intro s (hs : 0 < s)
    have h1 := ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hs.ne')).const_mul (c θ)).deriv
    rw [h1]; ring
  have hd1_r : deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) r = (-α * c θ) * r ^ (-α - 1) := hd1 r hr
  have hd2_r : deriv (fun s : ℝ ↦ deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) s) r =
      (α * (α + 1) * c θ) * r ^ (-α - 2) := by
    have hev : (fun s : ℝ ↦ deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) s) =ᶠ[𝓝 r]
        fun s : ℝ ↦ (-α * c θ) * s ^ (-α - 1) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hd1 s hs
    rw [hev.deriv_eq]
    have h2 := ((Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl hr.ne')).const_mul
      (-α * c θ)).deriv
    rw [h2]
    have hexp : (-α - 1 - 1 : ℝ) = -α - 2 := by ring
    rw [hexp]
    ring
  have hd1_θ : (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ c ψ * r ^ (-α)) φ) =
      fun φ : ℝ ↦ deriv c φ * r ^ (-α) := by
    ext φ; exact deriv_mul_const_field (r ^ (-α))
  have hd2_θ : deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ c ψ * r ^ (-α)) φ) θ =
      deriv (deriv c) θ * r ^ (-α) := by
    rw [hd1_θ]; exact deriv_mul_const_field (r ^ (-α))
  rw [hd2_r, hd1_r, hd2_θ]
  have hr_pow1 : r⁻¹ * r ^ (-α - 1) = r ^ (-α - 2) := by
    conv_lhs => rw [← Real.rpow_neg_one r]
    rw [← Real.rpow_add hr]
    congr 1; ring
  have hr_pow2 : r⁻¹ ^ 2 * r ^ (-α) = r ^ (-α - 2) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_natCast (r ^ (-1 : ℝ)) 2, ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr]
    congr 1; ring
  calc (α * (α + 1) * c θ) * r ^ (-α - 2) + r⁻¹ * ((-α * c θ) * r ^ (-α - 1)) +
        r⁻¹ ^ 2 * (deriv (deriv c) θ * r ^ (-α))
    _ = (α * (α + 1) * c θ) * r ^ (-α - 2) + (-α * c θ) * (r⁻¹ * r ^ (-α - 1)) +
          deriv (deriv c) θ * (r⁻¹ ^ 2 * r ^ (-α)) := by ring
    _ = (α * (α + 1) * c θ) * r ^ (-α - 2) + (-α * c θ) * r ^ (-α - 2) +
          deriv (deriv c) θ * r ^ (-α - 2) := by rw [hr_pow1, hr_pow2]
    _ = (deriv (deriv c) θ + α ^ 2 * c θ) * r ^ (-α - 2) := by ring

/-- Polar oblique boundary operator identities at $\theta = 0$ and $\theta = \pi$ (`main.tex`,
line 540): for $r > 0$,
$$\frac{1}{r}\left.\frac{\partial}{\partial \theta}
\bigl(c(\theta)r^{-\alpha}\bigr)\right|_{\theta=0}
- r_+ \frac{\partial}{\partial r}\bigl(c(0)r^{-\alpha}\bigr) =
r^{-\alpha - 1}\bigl(c'(0) + \alpha r_+ c(0)\bigr),$$
and symmetrically at $\theta = \pi$. -/
theorem polar_oblique_boundary_identities (c : ℝ → ℝ) (rPos rNeg α r : ℝ) (hr : 0 < r) :
    (r⁻¹ * deriv (fun φ : ℝ ↦ c φ * r ^ (-α)) 0 -
        rPos * deriv (fun ρ : ℝ ↦ c 0 * ρ ^ (-α)) r =
      (deriv c 0 + α * rPos * c 0) * r ^ (-α - 1)) ∧
    (-r⁻¹ * deriv (fun φ : ℝ ↦ c φ * r ^ (-α)) Real.pi +
        rNeg * deriv (fun ρ : ℝ ↦ c Real.pi * ρ ^ (-α)) r =
      -(deriv c Real.pi + α * rNeg * c Real.pi) * r ^ (-α - 1)) := by
  have hd_r : ∀ θ : ℝ, deriv (fun ρ : ℝ ↦ c θ * ρ ^ (-α)) r = (-α * c θ) * r ^ (-α - 1) := by
    intro θ
    rw [((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr.ne')).const_mul (c θ)).deriv]
    ring
  have hd_θ : ∀ θ : ℝ, deriv (fun φ : ℝ ↦ c φ * r ^ (-α)) θ = deriv c θ * r ^ (-α) := by
    intro θ; exact deriv_mul_const_field (r ^ (-α))
  have hr_pow : r⁻¹ * r ^ (-α) = r ^ (-α - 1) := by
    conv_lhs => rw [← Real.rpow_neg_one r]
    rw [← Real.rpow_add hr]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hd_θ 0, hd_r 0]
    calc r⁻¹ * (deriv c 0 * r ^ (-α)) - rPos * (-α * c 0 * r ^ (-α - 1))
      _ = deriv c 0 * (r⁻¹ * r ^ (-α)) + α * rPos * c 0 * r ^ (-α - 1) := by ring
      _ = (deriv c 0 + α * rPos * c 0) * r ^ (-α - 1) := by rw [hr_pow]; ring
  · rw [hd_θ Real.pi, hd_r Real.pi]
    calc -r⁻¹ * (deriv c Real.pi * r ^ (-α)) + rNeg * (-α * c Real.pi * r ^ (-α - 1))
      _ = -deriv c Real.pi * (r⁻¹ * r ^ (-α)) - α * rNeg * c Real.pi * r ^ (-α - 1) := by ring
      _ = -(deriv c Real.pi + α * rNeg * c Real.pi) * r ^ (-α - 1) := by rw [hr_pow]; ring

private lemma eq_of_deriv_eq_zero {f : ℝ → ℝ} (hf : ∀ x : ℝ, DifferentiableAt ℝ f x)
    (hd : ∀ x : ℝ, deriv f x = 0) (x y : ℝ) : f x = f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hxy
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hf z).differentiableWithinAt)
    rw [hd c, eq_comm, div_eq_zero_iff] at hc
    rcases hc with h0 | h0
    · exact (sub_eq_zero.mp h0).symm
    · linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hyx
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hf z).differentiableWithinAt)
    rw [hd c, eq_comm, div_eq_zero_iff] at hc
    rcases hc with h0 | h0
    · exact sub_eq_zero.mp h0
    · linarith

/-- Characterization of the leading angular profile
$c(\theta) \propto \sin(\delta_+ - \alpha\theta)$ in Theorem 4.1 (`main.tex`,
lines 538--543):
1. **(Uniqueness)** Any $C^2$ solution $c : \mathbb{R} \to \mathbb{R}$ of
   $c''(\theta) + \alpha^2 c(\theta) = 0$ satisfying the right oblique condition
   $c'(0) + \alpha r_+ c(0) = 0$ has the exact form
   $$c(\theta) = \frac{c(0)}{\sin \delta_+} \sin(\delta_+ - \alpha\theta)
   \quad \forall \theta \in \mathbb{R},$$
   and automatically satisfies the left oblique condition $c'(\pi) + \alpha r_- c(\pi) = 0$.
2. **(Existence and positivity)** Conversely, for every $C \in \mathbb{R}$,
   $c(\theta) = C\sin(\delta_+ - \alpha\theta)$ solves $c'' + \alpha^2 c = 0$ and both oblique
   boundary conditions, and is strictly positive on $[0, \pi]$ whenever $C > 0$. -/
theorem origin_angular_profile_characterization {rPos rNeg : ℝ} (hlt : rPos < rNeg) :
    let α : ℝ := vwAlpha rPos rNeg
    let δPos : ℝ := deltaPos rPos
    (∀ c : ℝ → ℝ,
      (∀ θ : ℝ, DifferentiableAt ℝ c θ) →
      (∀ θ : ℝ, DifferentiableAt ℝ (deriv c) θ) →
      (∀ θ : ℝ, deriv (deriv c) θ + α ^ 2 * c θ = 0) →
      deriv c 0 + α * rPos * c 0 = 0 →
      (∀ θ : ℝ, c θ = (c 0 / Real.sin δPos) * Real.sin (δPos - α * θ)) ∧
      deriv c Real.pi + α * rNeg * c Real.pi = 0) ∧
    (∀ C : ℝ,
      let c : ℝ → ℝ := fun θ ↦ C * Real.sin (δPos - α * θ)
      (∀ θ : ℝ, deriv (deriv c) θ + α ^ 2 * c θ = 0) ∧
      deriv c 0 + α * rPos * c 0 = 0 ∧
      deriv c Real.pi + α * rNeg * c Real.pi = 0 ∧
      (0 < C → ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 < c θ)) := by
  intro α δPos
  have halpha_pos : 0 < α := (vwAlpha_pos_iff rPos rNeg).mpr hlt
  have hsin_pos : 0 < Real.sin δPos :=
    Real.sin_pos_of_pos_of_lt_pi (deltaPos_mem_Ioo rPos).1 (deltaPos_mem_Ioo rPos).2
  have hcos_eq : Real.cos δPos = rPos * Real.sin δPos := by
    rw [cos_deltaPos, sin_deltaPos]
  have hangle_pi : δPos - α * Real.pi = Real.pi - deltaNeg rNeg := by
    dsimp [α]
    rw [vwAlpha_eq_angles, div_mul_cancel₀ _ Real.pi_ne_zero]
    ring
  have hsin_pi : Real.sin (δPos - α * Real.pi) = Real.sin (deltaNeg rNeg) := by
    rw [hangle_pi, Real.sin_pi_sub]
  have hcos_pi : Real.cos (δPos - α * Real.pi) = rNeg * Real.sin (deltaNeg rNeg) := by
    rw [hangle_pi, Real.cos_pi_sub, cos_deltaNeg, sin_deltaNeg]
    ring
  have hmodel_props : ∀ C : ℝ,
      let c : ℝ → ℝ := fun θ ↦ C * Real.sin (δPos - α * θ)
      (∀ θ : ℝ, deriv c θ = -C * α * Real.cos (δPos - α * θ)) ∧
      (∀ θ : ℝ, deriv (deriv c) θ + α ^ 2 * c θ = 0) ∧
      deriv c 0 + α * rPos * c 0 = 0 ∧
      deriv c Real.pi + α * rNeg * c Real.pi = 0 ∧
      (0 < C → ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 < c θ) := by
    intro C c
    have hd1 : ∀ θ : ℝ, deriv c θ = -C * α * Real.cos (δPos - α * θ) := by
      intro θ
      have hlin : HasDerivAt (fun φ : ℝ ↦ δPos - α * φ) (-α) θ := by
        simpa using ((hasDerivAt_id θ).const_mul α).const_sub δPos
      have h1 : HasDerivAt (fun φ : ℝ ↦ C * Real.sin (δPos - α * φ))
          (C * (Real.cos (δPos - α * θ) * (-α))) θ := by
        simpa [Function.comp_def] using
          ((Real.hasDerivAt_sin (δPos - α * θ)).comp θ hlin).const_mul C
      rw [h1.deriv]; ring
    have hd2 : ∀ θ : ℝ, deriv (deriv c) θ + α ^ 2 * c θ = 0 := by
      intro θ
      have hev : deriv c = fun φ : ℝ ↦ -C * α * Real.cos (δPos - α * φ) := funext hd1
      rw [hev]
      have hlin : HasDerivAt (fun φ : ℝ ↦ δPos - α * φ) (-α) θ := by
        simpa using ((hasDerivAt_id θ).const_mul α).const_sub δPos
      have h2 : HasDerivAt (fun φ : ℝ ↦ -C * α * Real.cos (δPos - α * φ))
          ((-C * α) * (-Real.sin (δPos - α * θ) * (-α))) θ := by
        simpa [Function.comp_def] using
          ((Real.hasDerivAt_cos (δPos - α * θ)).comp θ hlin).const_mul (-C * α)
      rw [h2.deriv]
      dsimp [c]; ring
    have hbc0 : deriv c 0 + α * rPos * c 0 = 0 := by
      rw [hd1 0]
      dsimp [c]
      simp only [mul_zero, sub_zero, hcos_eq]
      ring
    have hbcPi : deriv c Real.pi + α * rNeg * c Real.pi = 0 := by
      rw [hd1 Real.pi]
      dsimp [c]
      rw [hsin_pi, hcos_pi]
      ring
    refine ⟨hd1, hd2, hbc0, hbcPi, fun hC θ hθ ↦ ?_⟩
    dsimp [c]
    refine mul_pos hC (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have h1 : δPos - α * Real.pi ≤ δPos - α * θ := by nlinarith [hθ.2]
      have h2 : 0 < Real.pi - deltaNeg rNeg := sub_pos.mpr (deltaNeg_mem_Ioo rNeg).2
      linarith [hangle_pi]
    · have h1 : δPos - α * θ ≤ δPos := by nlinarith [hθ.1]
      linarith [(deltaPos_mem_Ioo rPos).2]
  refine ⟨fun c hc_diff hc'_diff hode hbc0 ↦ ?_, fun C ↦ ?_⟩
  · let w : ℝ → ℝ := fun θ ↦ c θ * Real.cos (α * θ) - (deriv c θ / α) * Real.sin (α * θ)
    let z : ℝ → ℝ := fun θ ↦ c θ * Real.sin (α * θ) + (deriv c θ / α) * Real.cos (α * θ)
    have hw_deriv : ∀ θ : ℝ, deriv w θ = 0 := by
      intro θ
      have hlin : HasDerivAt (fun φ : ℝ ↦ α * φ) α θ := by
        simpa using (hasDerivAt_id θ).const_mul α
      have hcos_d : HasDerivAt (fun φ : ℝ ↦ Real.cos (α * φ)) (-Real.sin (α * θ) * α) θ :=
        (Real.hasDerivAt_cos (α * θ)).comp θ hlin
      have hsin_d : HasDerivAt (fun φ : ℝ ↦ Real.sin (α * φ)) (Real.cos (α * θ) * α) θ :=
        (Real.hasDerivAt_sin (α * θ)).comp θ hlin
      have h1 : HasDerivAt (fun φ : ℝ ↦ c φ * Real.cos (α * φ))
          (deriv c θ * Real.cos (α * θ) + c θ * (-Real.sin (α * θ) * α)) θ :=
        (hc_diff θ).hasDerivAt.mul hcos_d
      have h2 : HasDerivAt (fun φ : ℝ ↦ (deriv c φ / α) * Real.sin (α * φ))
          ((deriv (deriv c) θ / α) * Real.sin (α * θ) + (deriv c θ / α) * (Real.cos (α * θ) * α))
          θ :=
        ((hc'_diff θ).hasDerivAt.div_const α).mul hsin_d
      have hsub :
          HasDerivAt (fun φ : ℝ ↦ c φ * Real.cos (α * φ) - (deriv c φ / α) * Real.sin (α * φ))
            ((deriv c θ * Real.cos (α * θ) + c θ * (-Real.sin (α * θ) * α)) -
              ((deriv (deriv c) θ / α) * Real.sin (α * θ) +
                (deriv c θ / α) * (Real.cos (α * θ) * α))) θ :=
        h1.sub h2
      dsimp [w]
      rw [hsub.deriv]
      have hode_θ := hode θ
      have hgoal : deriv c θ * Real.cos (α * θ) + c θ * (-Real.sin (α * θ) * α) -
          (deriv (deriv c) θ / α * Real.sin (α * θ) + deriv c θ / α * (Real.cos (α * θ) * α)) =
          -(deriv (deriv c) θ + α ^ 2 * c θ) * (Real.sin (α * θ) / α) := by
        apply mul_right_cancel₀ halpha_pos.ne'
        calc (deriv c θ * Real.cos (α * θ) + c θ * (-Real.sin (α * θ) * α) -
              (deriv (deriv c) θ / α * Real.sin (α * θ) +
                deriv c θ / α * (Real.cos (α * θ) * α))) * α
          _ = deriv c θ * Real.cos (α * θ) * α + c θ * (-Real.sin (α * θ) * α) * α -
                (deriv (deriv c) θ / α * α) * Real.sin (α * θ) -
                (deriv c θ / α * α) * Real.cos (α * θ) * α := by ring
          _ = deriv c θ * Real.cos (α * θ) * α + c θ * (-Real.sin (α * θ) * α) * α -
                deriv (deriv c) θ * Real.sin (α * θ) -
                deriv c θ * Real.cos (α * θ) * α := by
              rw [div_mul_cancel₀ _ halpha_pos.ne', div_mul_cancel₀ _ halpha_pos.ne']
          _ = -(deriv (deriv c) θ + α ^ 2 * c θ) * (Real.sin (α * θ) / α * α) := by
              rw [div_mul_cancel₀ _ halpha_pos.ne']; ring
          _ = -(deriv (deriv c) θ + α ^ 2 * c θ) * (Real.sin (α * θ) / α) * α := by ring
      rw [hgoal, hode_θ, neg_zero, zero_mul]
    have hz_deriv : ∀ θ : ℝ, deriv z θ = 0 := by
      intro θ
      have hlin : HasDerivAt (fun φ : ℝ ↦ α * φ) α θ := by
        simpa using (hasDerivAt_id θ).const_mul α
      have hcos_d : HasDerivAt (fun φ : ℝ ↦ Real.cos (α * φ)) (-Real.sin (α * θ) * α) θ :=
        (Real.hasDerivAt_cos (α * θ)).comp θ hlin
      have hsin_d : HasDerivAt (fun φ : ℝ ↦ Real.sin (α * φ)) (Real.cos (α * θ) * α) θ :=
        (Real.hasDerivAt_sin (α * θ)).comp θ hlin
      have h1 : HasDerivAt (fun φ : ℝ ↦ c φ * Real.sin (α * φ))
          (deriv c θ * Real.sin (α * θ) + c θ * (Real.cos (α * θ) * α)) θ :=
        (hc_diff θ).hasDerivAt.mul hsin_d
      have h2 : HasDerivAt (fun φ : ℝ ↦ (deriv c φ / α) * Real.cos (α * φ))
          ((deriv (deriv c) θ / α) * Real.cos (α * θ) +
            (deriv c θ / α) * (-Real.sin (α * θ) * α)) θ :=
        ((hc'_diff θ).hasDerivAt.div_const α).mul hcos_d
      have hadd :
          HasDerivAt (fun φ : ℝ ↦ c φ * Real.sin (α * φ) + (deriv c φ / α) * Real.cos (α * φ))
            ((deriv c θ * Real.sin (α * θ) + c θ * (Real.cos (α * θ) * α)) +
              ((deriv (deriv c) θ / α) * Real.cos (α * θ) +
                (deriv c θ / α) * (-Real.sin (α * θ) * α))) θ :=
        h1.add h2
      dsimp [z]
      rw [hadd.deriv]
      have hode_θ := hode θ
      have hgoal : deriv c θ * Real.sin (α * θ) + c θ * (Real.cos (α * θ) * α) +
          (deriv (deriv c) θ / α * Real.cos (α * θ) + deriv c θ / α * (-Real.sin (α * θ) * α)) =
          (deriv (deriv c) θ + α ^ 2 * c θ) * (Real.cos (α * θ) / α) := by
        apply mul_right_cancel₀ halpha_pos.ne'
        calc (deriv c θ * Real.sin (α * θ) + c θ * (Real.cos (α * θ) * α) +
              (deriv (deriv c) θ / α * Real.cos (α * θ) +
                deriv c θ / α * (-Real.sin (α * θ) * α))) * α
          _ = deriv c θ * Real.sin (α * θ) * α + c θ * (Real.cos (α * θ) * α) * α +
                (deriv (deriv c) θ / α * α) * Real.cos (α * θ) +
                (deriv c θ / α * α) * (-Real.sin (α * θ)) * α := by ring
          _ = deriv c θ * Real.sin (α * θ) * α + c θ * (Real.cos (α * θ) * α) * α +
                deriv (deriv c) θ * Real.cos (α * θ) +
                deriv c θ * (-Real.sin (α * θ)) * α := by
              rw [div_mul_cancel₀ _ halpha_pos.ne', div_mul_cancel₀ _ halpha_pos.ne']
          _ = (deriv (deriv c) θ + α ^ 2 * c θ) * (Real.cos (α * θ) / α * α) := by
              rw [div_mul_cancel₀ _ halpha_pos.ne']; ring
          _ = (deriv (deriv c) θ + α ^ 2 * c θ) * (Real.cos (α * θ) / α) * α := by ring
      rw [hgoal, hode_θ, zero_mul]
    have hw_const : ∀ θ : ℝ, w θ = w 0 := fun θ ↦ eq_of_deriv_eq_zero
      (fun φ ↦ ((hc_diff φ).mul (Real.differentiable_cos.differentiableAt.comp φ
          (differentiableAt_id.const_mul α))).sub
        (((hc'_diff φ).div_const α).mul (Real.differentiable_sin.differentiableAt.comp φ
          (differentiableAt_id.const_mul α))))
      hw_deriv θ 0
    have hz_const : ∀ θ : ℝ, z θ = z 0 := fun θ ↦ eq_of_deriv_eq_zero
      (fun φ ↦ ((hc_diff φ).mul (Real.differentiable_sin.differentiableAt.comp φ
          (differentiableAt_id.const_mul α))).add
        (((hc'_diff φ).div_const α).mul (Real.differentiable_cos.differentiableAt.comp φ
          (differentiableAt_id.const_mul α))))
      hz_deriv θ 0
    have hw0 : w 0 = c 0 := by simp [w]
    have hz0 : z 0 = -rPos * c 0 := by
      simp only [z, mul_zero, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_add]
      rw [div_eq_iff halpha_pos.ne']
      linarith
    have hc_form : ∀ θ : ℝ, c θ = (c 0 / Real.sin δPos) * Real.sin (δPos - α * θ) := by
      intro θ
      have h1 := hw_const θ
      have h2 := hz_const θ
      rw [hw0] at h1
      rw [hz0] at h2
      have hlin_comb : w θ * Real.cos (α * θ) + z θ * Real.sin (α * θ) = c θ := by
        dsimp [w, z]
        calc (c θ * Real.cos (α * θ) - deriv c θ / α * Real.sin (α * θ)) * Real.cos (α * θ) +
              (c θ * Real.sin (α * θ) + deriv c θ / α * Real.cos (α * θ)) * Real.sin (α * θ)
          _ = c θ * (Real.cos (α * θ) ^ 2 + Real.sin (α * θ) ^ 2) := by ring
          _ = c θ * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = c θ := mul_one _
      rw [← hlin_comb, h1, h2, Real.sin_sub, hcos_eq, div_mul_eq_mul_div,
        eq_div_iff hsin_pos.ne']
      ring
    refine ⟨hc_form, ?_⟩
    have heq_fn : c = fun θ ↦ (c 0 / Real.sin δPos) * Real.sin (δPos - α * θ) := funext hc_form
    rw [heq_fn]
    exact (hmodel_props (c 0 / Real.sin δPos)).2.2.2.1
  · obtain ⟨_, hd2, hbc0, hbcPi, hpos⟩ := hmodel_props C
    exact ⟨hd2, hbc0, hbcPi, hpos⟩

/-- Remark 4.2 after Theorem 4.1 (`main.tex`, lines 511--512):
1. Since $\alpha \in (0, 1)$, the radial singularity $r^{-\alpha}$ is integrable at the origin:
   $\int_0^1 r^{-\alpha}\,dr = \frac{1}{1 - \alpha}$.
2. Setting Varadhan--Williams' angle $\theta_1 := \delta_+ - \frac{\pi}{2}$ recovers the driftless
   angular profile $\sin(\delta_+ - \alpha\theta) = \cos(\alpha\theta - \theta_1)$. -/
theorem origin_radial_integrable_and_williams_angle {rPos rNeg : ℝ} (hlt : rPos < rNeg) (θ : ℝ) :
    (∫ r in Ioc (0 : ℝ) 1, r ^ (-vwAlpha rPos rNeg) = (1 - vwAlpha rPos rNeg)⁻¹) ∧
    Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ) =
      Real.cos (vwAlpha rPos rNeg * θ - (deltaPos rPos - Real.pi / 2)) := by
  have halpha_pos : 0 < vwAlpha rPos rNeg := (vwAlpha_pos_iff rPos rNeg).mpr hlt
  have halpha_lt : vwAlpha rPos rNeg < 1 := (vwAlpha_mem_Ioo rPos rNeg).2
  set α : ℝ := vwAlpha rPos rNeg
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < -α)),
      Real.one_rpow, Real.zero_rpow (by linarith : -α + 1 ≠ 0),
      sub_zero, one_div, show -α + 1 = 1 - α by ring]
  · rw [show deltaPos rPos - α * θ =
        Real.pi / 2 - (α * θ - (deltaPos rPos - Real.pi / 2)) by ring,
      Real.sin_pi_div_two_sub]

/-- Example 4.3 after Theorem 4.1 (`main.tex`, lines 546--548): in the symmetric case
$(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ ($\alpha = \frac{1}{2}$, $\delta_+ = \frac{3\pi}{4}$),
the ratio
$\pi(r\cos\theta, r\sin\theta) / \bigl(\sin(\delta_+ - \alpha\theta)\sqrt{2/(\pi r)}\bigr)$
converges to $1$ as $r \to 0^+$ for every $\theta \in (0, \pi)$. -/
theorem symmetric_origin_radial_asymptotic {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Tendsto (fun r : ℝ ↦
      symmetricDensity (r * Real.cos θ) (r * Real.sin θ) /
        (Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ) * Real.sqrt (2 / (Real.pi * r))))
      (𝓝[>] 0) (𝓝 1) := by
  have hdelta : deltaPos (-1) = 3 * Real.pi / 4 := by
    rw [deltaPos_def, Real.arctan_neg, Real.arctan_one]
    ring
  have htrig : Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ) =
      Real.cos (θ / 2 - Real.pi / 4) := by
    rw [hdelta, symmetric_vwAlpha,
      show 3 * Real.pi / 4 - (1 / 2) * θ = Real.pi / 2 - (θ / 2 - Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  have hcos_pos : 0 < Real.cos (θ / 2 - Real.pi / 4) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2]
  have hev : (fun r : ℝ ↦
      symmetricDensity (r * Real.cos θ) (r * Real.sin θ) /
        (Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ) * Real.sqrt (2 / (Real.pi * r)))) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [symmetricDensity_polar hr hθ, htrig]
    have hsq_ne : Real.sqrt (2 / (Real.pi * r)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [mul_comm (Real.cos _) (Real.sqrt _)]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hsq_ne hcos_pos.ne')
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2)) := by
    fun_prop
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end PolarObliqueLaplace

end Papers.arxiv_2604_27951
