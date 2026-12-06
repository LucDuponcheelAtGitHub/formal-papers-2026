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

public import Papers.arxiv_2606_20685.CriticalBootstrap

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coupled Discrete Lyapunov Decay and Global Convergence at $\delta = \pi/2$

Iterates `critRemCurve_singleBlock` along discrete blocks $[t_k, t_{k+1}]$ ($t_k = k T_0$) for
solutions of the logarithmic critical delayed logistic equation
$\dot{v}(t) = -v(t - \pi/2) + \mathrm{critNonlin}(v(t - \pi/2))$:

1. `singleBlock_lyapunov_decay`: proves $L_{k+1} \le L_k - c_{\mathrm{dec}} L_k^2$ for the
   coupled energy $L_k = \|c_k\|^2 + \kappa D_k^2$.
2. `critLogODE_globalBound_and_tendsto_zero`: inductively proves the uniform bound
   $|v(t)| \le C_v \sqrt{L_0}$ for all $t \ge 0$ and convergence $v(t) \to 0$ as $t \to \infty$.

## Main declarations

* `Papers.arxiv_2606_20685.singleBlock_lyapunov_decay`,
  `Papers.arxiv_2606_20685.critLogODE_globalBound_and_tendsto_zero`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology

section DiscreteLyapunovIteration

private lemma critStepEps_branch4_bounds :
    2 * critResRemC * critStepEps ≤ critBlockDamping / 4 ∧
    2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps ≤ critBlockDamping / 4 ∧
    4 * critResRemC ^ 2 * critStepEps ≤ critBlockDamping / 4 := by
  have hbr4 := critStepEps_le_branch4
  have hCc := critResRemC_pos
  have hd := critBlockDamping_pos
  have hP := critBlockPeriod_pos
  have he := critStepEps_pos
  have hden : 0 < 4 * (2 * critResRemC + 2 * critBlockDamping ^ 2 +
      2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 + 4 * critResRemC ^ 2 + 1) := by positivity
  have hmul : (2 * critResRemC + 2 * critBlockDamping ^ 2 +
      2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 + 4 * critResRemC ^ 2 + 1) *
      critStepEps ≤ critBlockDamping / 4 := by
    rw [le_div_iff₀ hden] at hbr4
    linarith
  have h1 : 0 ≤ (2 * critBlockDamping ^ 2 + 2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 +
      4 * critResRemC ^ 2 + 1) * critStepEps := by positivity
  have h2 : 0 ≤ (2 * critResRemC + 2 * critBlockDamping ^ 2 + 4 * critResRemC ^ 2 + 1) *
      critStepEps := by positivity
  have h3 : 0 ≤ (2 * critResRemC + 2 * critBlockDamping ^ 2 +
      2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 + 1) * critStepEps := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma critStepEps_branch5_bounds :
    2 * critResRemC * critStepEps ≤ 1 / 8 ∧
    4 * critResRemC ^ 2 * critStepEps ≤ 1 / 8 ∧
    4 * critKappa * critNextRemC ^ 2 * critStepEps ≤ 1 / 8 := by
  have hbr5 := critStepEps_le_branch5
  have hCc := critResRemC_pos
  have hCD := critNextRemC_pos
  have hk := one_le_critKappa
  have he := critStepEps_pos
  have hden : 0 < 8 * (2 * critResRemC + 4 * critResRemC ^ 2 +
      4 * critKappa * critNextRemC ^ 2 + 1) := by positivity
  have hmul : (2 * critResRemC + 4 * critResRemC ^ 2 +
      4 * critKappa * critNextRemC ^ 2 + 1) * critStepEps ≤ 1 / 8 := by
    rw [le_div_iff₀ hden] at hbr5
    linarith
  have h1 : 0 ≤ (4 * critResRemC ^ 2 + 4 * critKappa * critNextRemC ^ 2 + 1) *
      critStepEps := by positivity
  have h2 : 0 ≤ (2 * critResRemC + 4 * critKappa * critNextRemC ^ 2 + 1) *
      critStepEps := by positivity
  have h3 : 0 ≤ (2 * critResRemC + 4 * critResRemC ^ 2 + 1) * critStepEps := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma norm_sq_hopf_update {c₀ c₁ : ℂ} {D₀ : ℝ}
    (hc₁_le : ‖c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
      ((Complex.normSq c₀ : ℝ) : ℂ))‖ ≤
      critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2)) :
    let r_c : ℂ := c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
      ((Complex.normSq c₀ : ℝ) : ℂ))
    ‖r_c‖ ≤ critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) ∧
    ‖c₁‖ ^ 2 ≤ ‖c₀‖ ^ 2 - 2 * critBlockDamping * ‖c₀‖ ^ 4 +
      2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 6 +
      2 * ‖c₀‖ * ‖r_c‖ + 2 * ‖r_c‖ ^ 2 := by
  intro r_c
  refine ⟨hc₁_le, ?_⟩
  let z : ℂ := ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * ((‖c₀‖ ^ 2 : ℝ) : ℂ)
  let u : ℂ := c₀ + z * c₀
  have hu_eq : u = c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
      ((Complex.normSq c₀ : ℝ) : ℂ) := by
    dsimp [u, z]
    rw [Complex.normSq_eq_norm_sq]
    ring
  have hz_re : z.re = -critBlockDamping * ‖c₀‖ ^ 2 := by
    dsimp [z]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [critBlockDamping_def]
    ring
  have hz_normSq : Complex.normSq z = critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 4 := by
    rw [Complex.normSq_eq_norm_sq]
    dsimp [z]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos critBlockPeriod_pos, abs_of_nonneg (sq_nonneg ‖c₀‖)]
    ring
  have hu_sq : ‖u‖ ^ 2 = ‖c₀‖ ^ 2 - 2 * critBlockDamping * ‖c₀‖ ^ 4 +
      critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 6 := by
    have h1z : u = (1 + z) * c₀ := by dsimp [u]; ring
    rw [h1z, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (1 + z)]
    have hns : Complex.normSq (1 + z) = 1 + 2 * z.re + Complex.normSq z := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      ring
    rw [hns, hz_re, hz_normSq]
    ring
  have hzc_sq : ‖z * c₀‖ ^ 2 = critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 6 := by
    rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq z, hz_normSq]
    ring
  have hc_eq : c₁ = u + r_c := by dsimp [r_c]; rw [← hu_eq]; ring
  rw [hc_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hsplit : (u + r_c).re * (u + r_c).re + (u + r_c).im * (u + r_c).im =
      ‖u‖ ^ 2 + 2 * ((c₀ * starRingEnd ℂ r_c).re + ((z * c₀) * starRingEnd ℂ r_c).re) +
        ‖r_c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq u, ← Complex.normSq_eq_norm_sq r_c, Complex.normSq_apply,
      Complex.normSq_apply]
    dsimp [u]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hcross1 : (c₀ * starRingEnd ℂ r_c).re ≤ ‖c₀‖ * ‖r_c‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have hcross2 : ((z * c₀) * starRingEnd ℂ r_c).re ≤ ‖z * c₀‖ * ‖r_c‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have hyoung_z : 2 * (‖z * c₀‖ * ‖r_c‖) ≤ ‖z * c₀‖ ^ 2 + ‖r_c‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖z * c₀‖ - ‖r_c‖)]
  rw [hsplit]
  linarith only [hu_sq, hzc_sq, hcross1, hcross2, hyoung_z]

private lemma three_add_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma two_add_sq_le (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith only [sq_nonneg (a - b)]

private lemma critD1_sq_bound {c₀ : ℂ} {D₀ D₁ : ℝ}
    (hc₀ : ‖c₀‖ ≤ critStepEps) (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hD₁_nn : 0 ≤ D₁)
    (hD₁_le : D₁ ≤ (1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) :
    D₁ ^ 2 ≤ (1 / 8 : ℝ) * D₀ ^ 2 + (4 * critNextRemC ^ 2 * critStepEps ^ 2) * ‖c₀‖ ^ 4 +
      (4 * critNextRemC ^ 2 * critStepEps ^ 2) * D₀ ^ 2 := by
  have hA₀_nn : 0 ≤ ‖c₀‖ := norm_nonneg _
  have hsq1 : D₁ ^ 2 ≤ ((1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hD₁_nn hD₁_le 2
  have hsq2 : ((1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2 ≤
      2 * (((1 / 4 : ℝ) * D₀) ^ 2 + (critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2) :=
    two_add_sq_le _ _
  have hsq3 : (‖c₀‖ ^ 3 + D₀ ^ 2) ^ 2 ≤ 2 * ((‖c₀‖ ^ 3) ^ 2 + (D₀ ^ 2) ^ 2) :=
    two_add_sq_le _ _
  have hA6 : ‖c₀‖ ^ 6 ≤ critStepEps ^ 2 * ‖c₀‖ ^ 4 := by
    have h : ‖c₀‖ ^ 2 ≤ critStepEps ^ 2 := pow_le_pow_left₀ hA₀_nn hc₀ 2
    calc ‖c₀‖ ^ 6 = ‖c₀‖ ^ 2 * ‖c₀‖ ^ 4 := by ring
      _ ≤ critStepEps ^ 2 * ‖c₀‖ ^ 4 := mul_le_mul_of_nonneg_right h (pow_nonneg hA₀_nn 4)
  have hD4 : D₀ ^ 4 ≤ critStepEps ^ 2 * D₀ ^ 2 := by
    have h : D₀ ^ 2 ≤ critStepEps ^ 2 := pow_le_pow_left₀ hD₀_nn hD₀ 2
    calc D₀ ^ 4 = D₀ ^ 2 * D₀ ^ 2 := by ring
      _ ≤ critStepEps ^ 2 * D₀ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg D₀)
  have hCD_nn : 0 ≤ critNextRemC ^ 2 := sq_nonneg _
  have hmul : 2 * (critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2 ≤
      4 * critNextRemC ^ 2 * (critStepEps ^ 2 * ‖c₀‖ ^ 4 + critStepEps ^ 2 * D₀ ^ 2) := by
    calc 2 * (critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2
        = 2 * critNextRemC ^ 2 * (‖c₀‖ ^ 3 + D₀ ^ 2) ^ 2 := by ring
      _ ≤ 2 * critNextRemC ^ 2 * (2 * ((‖c₀‖ ^ 3) ^ 2 + (D₀ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq3 (by positivity)
      _ = 4 * critNextRemC ^ 2 * (‖c₀‖ ^ 6 + D₀ ^ 4) := by ring
      _ ≤ 4 * critNextRemC ^ 2 * (critStepEps ^ 2 * ‖c₀‖ ^ 4 + critStepEps ^ 2 * D₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hA6 hD4) (by positivity)
  calc D₁ ^ 2
      ≤ ((1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2 := hsq1
    _ ≤ 2 * (((1 / 4 : ℝ) * D₀) ^ 2 + (critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2) := hsq2
    _ = (1 / 8 : ℝ) * D₀ ^ 2 + 2 * (critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ^ 2 := by ring
    _ ≤ (1 / 8 : ℝ) * D₀ ^ 2 +
          4 * critNextRemC ^ 2 * (critStepEps ^ 2 * ‖c₀‖ ^ 4 + critStepEps ^ 2 * D₀ ^ 2) := by
        linarith only [hmul]
    _ = (1 / 8 : ℝ) * D₀ ^ 2 + (4 * critNextRemC ^ 2 * critStepEps ^ 2) * ‖c₀‖ ^ 4 +
          (4 * critNextRemC ^ 2 * critStepEps ^ 2) * D₀ ^ 2 := by ring

/-- Single-block contraction of the coupled Lyapunov energy
$L = \|c\|^2 + \kappa D^2$ from the normal-form bounds in `critRemCurve_singleBlock`. -/
theorem singleBlock_lyapunov_decay {c₀ c₁ : ℂ} {D₀ D₁ : ℝ}
    (hc₀ : ‖c₀‖ ≤ critStepEps) (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hD₁_nn : 0 ≤ D₁)
    (hD₁_le : D₁ ≤ (1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2))
    (hc₁_le : ‖c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
      ((Complex.normSq c₀ : ℝ) : ℂ))‖ ≤
      critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2)) :
    ‖c₁‖ ^ 2 + critKappa * D₁ ^ 2 ≤
      (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) -
        critDecCoeff * (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ^ 2 := by
  obtain ⟨hr_bd, hc1_sq⟩ := norm_sq_hopf_update hc₁_le
  set r_c : ℂ := c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
    ((Complex.normSq c₀ : ℝ) : ℂ))
  have hA₀_nn : 0 ≤ ‖c₀‖ := norm_nonneg _
  have hd₀_pos : 0 < critBlockDamping := critBlockDamping_pos
  have hd₀_gt1 : 1 < critBlockDamping := one_lt_critBlockDamping
  have hCc_pos : 0 < critResRemC := critResRemC_pos
  have hCD_pos : 0 < critNextRemC := critNextRemC_pos
  have hκ_ge1 : 1 ≤ critKappa := one_le_critKappa
  have hε₁_pos : 0 < critStepEps := critStepEps_pos
  have hε₁_40 : critStepEps ≤ 1 / 40 := critStepEps_le_40
  have hε₁_1 : critStepEps ≤ 1 := hε₁_40.trans (by norm_num)
  have h2Arc : 2 * ‖c₀‖ * ‖r_c‖ ≤ 2 * critResRemC * ‖c₀‖ ^ 5 +
      2 * critResRemC * ‖c₀‖ ^ 2 * D₀ + 2 * critResRemC * ‖c₀‖ * D₀ ^ 2 := by
    calc 2 * ‖c₀‖ * ‖r_c‖ ≤ 2 * ‖c₀‖ * (critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hr_bd (by positivity)
      _ = 2 * critResRemC * ‖c₀‖ ^ 5 + 2 * critResRemC * ‖c₀‖ ^ 2 * D₀ +
            2 * critResRemC * ‖c₀‖ * D₀ ^ 2 := by ring
  have hyoung_cross : 2 * critResRemC * ‖c₀‖ ^ 2 * D₀ ≤
      (critBlockDamping / 2) * ‖c₀‖ ^ 4 + (2 * critResRemC ^ 2 / critBlockDamping) * D₀ ^ 2 := by
    have hsq : 0 ≤ (critBlockDamping * ‖c₀‖ ^ 2 - 2 * critResRemC * D₀) ^ 2 := sq_nonneg _
    have h2d : 0 < 2 * critBlockDamping := by linarith only [hd₀_pos]
    have hmul : 2 * critBlockDamping * (2 * critResRemC * ‖c₀‖ ^ 2 * D₀) ≤
        2 * critBlockDamping * ((critBlockDamping / 2) * ‖c₀‖ ^ 4 +
          (2 * critResRemC ^ 2 / critBlockDamping) * D₀ ^ 2) := by
      have heq : 2 * critBlockDamping * ((critBlockDamping / 2) * ‖c₀‖ ^ 4 +
            (2 * critResRemC ^ 2 / critBlockDamping) * D₀ ^ 2) -
          2 * critBlockDamping * (2 * critResRemC * ‖c₀‖ ^ 2 * D₀) =
          (critBlockDamping * ‖c₀‖ ^ 2 - 2 * critResRemC * D₀) ^ 2 := by
        field_simp [hd₀_pos.ne']
        ring
      linarith only [heq, hsq]
    exact le_of_mul_le_mul_left hmul h2d
  have hA8 : ‖c₀‖ ^ 8 ≤ critStepEps ^ 4 * ‖c₀‖ ^ 4 := by
    have h : ‖c₀‖ ^ 4 ≤ critStepEps ^ 4 := pow_le_pow_left₀ hA₀_nn hc₀ 4
    calc ‖c₀‖ ^ 8 = ‖c₀‖ ^ 4 * ‖c₀‖ ^ 4 := by ring
      _ ≤ critStepEps ^ 4 * ‖c₀‖ ^ 4 := mul_le_mul_of_nonneg_right h (pow_nonneg hA₀_nn 4)
  have hAD2 : ‖c₀‖ ^ 2 * D₀ ^ 2 ≤ critStepEps ^ 2 * D₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA₀_nn hc₀ 2) (sq_nonneg D₀)
  have hD4 : D₀ ^ 4 ≤ critStepEps ^ 2 * D₀ ^ 2 := by
    have h : D₀ ^ 2 ≤ critStepEps ^ 2 := pow_le_pow_left₀ hD₀_nn hD₀ 2
    calc D₀ ^ 4 = D₀ ^ 2 * D₀ ^ 2 := by ring
      _ ≤ critStepEps ^ 2 * D₀ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg D₀)
  have hrc_sq : 2 * ‖r_c‖ ^ 2 ≤
      (6 * critResRemC ^ 2 * critStepEps ^ 4) * ‖c₀‖ ^ 4 +
        (12 * critResRemC ^ 2 * critStepEps ^ 2) * D₀ ^ 2 := by
    have hp3 : (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) ^ 2 ≤
        3 * ((‖c₀‖ ^ 4) ^ 2 + (‖c₀‖ * D₀) ^ 2 + (D₀ ^ 2) ^ 2) :=
      three_add_sq_le _ _ _
    have hnorm : ‖r_c‖ ^ 2 ≤ critResRemC ^ 2 * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) ^ 2 := by
      calc ‖r_c‖ ^ 2 ≤ (critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hr_bd 2
        _ = critResRemC ^ 2 * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) ^ 2 := by ring
    calc 2 * ‖r_c‖ ^ 2
        ≤ 2 * (critResRemC ^ 2 * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm zero_le_two
      _ ≤ 2 * (critResRemC ^ 2 * (3 * ((‖c₀‖ ^ 4) ^ 2 + (‖c₀‖ * D₀) ^ 2 + (D₀ ^ 2) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp3 (sq_nonneg _)) zero_le_two
      _ = 6 * critResRemC ^ 2 * (‖c₀‖ ^ 8 + ‖c₀‖ ^ 2 * D₀ ^ 2 + D₀ ^ 4) := by ring
      _ ≤ 6 * critResRemC ^ 2 *
            (critStepEps ^ 4 * ‖c₀‖ ^ 4 + critStepEps ^ 2 * D₀ ^ 2 + critStepEps ^ 2 * D₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA8 hAD2) hD4) (by positivity)
      _ = (6 * critResRemC ^ 2 * critStepEps ^ 4) * ‖c₀‖ ^ 4 +
            (12 * critResRemC ^ 2 * critStepEps ^ 2) * D₀ ^ 2 := by ring
  have hD1_sq := critD1_sq_bound hc₀ hD₀_nn hD₀ hD₁_nn hD₁_le
  have hkD1_sq : critKappa * D₁ ^ 2 ≤
      (critKappa / 8) * D₀ ^ 2 + (4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2) * ‖c₀‖ ^ 4 +
        (4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2) * D₀ ^ 2 :=
    (mul_le_mul_of_nonneg_left hD1_sq (by linarith only [hκ_ge1])).trans_eq (by ring)
  obtain ⟨h_e1, h_e2, h_e3⟩ := critStepEps_branch4_bounds
  obtain ⟨h_e4, h_e5, h_e6⟩ := critStepEps_branch5_bounds
  have h_A_terms :
      (2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps ^ 2 +
        2 * critResRemC * critStepEps + 6 * critResRemC ^ 2 * critStepEps ^ 4 +
        4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2) * ‖c₀‖ ^ 4 ≤
        critBlockDamping / 2 * ‖c₀‖ ^ 4 := by
    have t1 : 2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps ^ 2 ≤
        critBlockDamping / 160 := by
      calc 2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps ^ 2
          = (2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps) *
              critStepEps := by ring
        _ ≤ (critBlockDamping / 4) * (1 / 40) :=
            mul_le_mul h_e2 hε₁_40 hε₁_pos.le (by positivity)
        _ = critBlockDamping / 160 := by ring
    have t3 : 6 * critResRemC ^ 2 * critStepEps ^ 4 ≤ critBlockDamping / 16 := by
      have he3 : critStepEps ^ 3 ≤ (1 / 40 : ℝ) ^ 3 := pow_le_pow_left₀ hε₁_pos.le hε₁_40 3
      calc 6 * critResRemC ^ 2 * critStepEps ^ 4
          = (3 / 2 : ℝ) * (4 * critResRemC ^ 2 * critStepEps) * critStepEps ^ 3 := by ring
        _ ≤ (3 / 2 : ℝ) * (critBlockDamping / 4) * (1 / 40 : ℝ) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_e3 (by norm_num)) he3 (by positivity)
              (by positivity)
        _ ≤ critBlockDamping / 16 := by linarith only [hd₀_pos]
    have t4 : 4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2 ≤ critBlockDamping / 16 := by
      have hsub : 4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2 ≤ 1 / 320 := by
        calc 4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2
            = (4 * critKappa * critNextRemC ^ 2 * critStepEps) * critStepEps := by ring
          _ ≤ (1 / 8 : ℝ) * (1 / 40) := mul_le_mul h_e6 hε₁_40 hε₁_pos.le (by norm_num)
          _ = 1 / 320 := by ring
      linarith only [hsub, hd₀_gt1]
    exact mul_le_mul_of_nonneg_right (by linarith only [h_e1, t1, t3, t4, hd₀_pos])
      (pow_nonneg hA₀_nn 4)
  have h_D_terms :
      (2 * critResRemC * critStepEps + 12 * critResRemC ^ 2 * critStepEps ^ 2 +
        4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2) * D₀ ^ 2 ≤ (3 / 8 : ℝ) * D₀ ^ 2 := by
    have s2 : 12 * critResRemC ^ 2 * critStepEps ^ 2 ≤ 1 / 16 := by
      calc 12 * critResRemC ^ 2 * critStepEps ^ 2
          = 3 * (4 * critResRemC ^ 2 * critStepEps) * critStepEps := by ring
        _ ≤ 3 * (1 / 8 : ℝ) * (1 / 40) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_e5 (by norm_num)) hε₁_40 hε₁_pos.le
              (by norm_num)
        _ ≤ 1 / 16 := by norm_num
    have s3 : 4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2 ≤ 1 / 16 := by
      calc 4 * critKappa * critNextRemC ^ 2 * critStepEps ^ 2
          = (4 * critKappa * critNextRemC ^ 2 * critStepEps) * critStepEps := by ring
        _ ≤ (1 / 8 : ℝ) * (1 / 40) := mul_le_mul h_e6 hε₁_40 hε₁_pos.le (by norm_num)
        _ ≤ 1 / 16 := by norm_num
    exact mul_le_mul_of_nonneg_right (by linarith only [h_e4, s2, s3]) (sq_nonneg D₀)
  have hA5_le : 2 * critResRemC * ‖c₀‖ ^ 5 ≤ (2 * critResRemC * critStepEps) * ‖c₀‖ ^ 4 := by
    calc 2 * critResRemC * ‖c₀‖ ^ 5 = (2 * critResRemC * ‖c₀‖) * ‖c₀‖ ^ 4 := by ring
      _ ≤ (2 * critResRemC * critStepEps) * ‖c₀‖ ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₀ (by positivity))
            (pow_nonneg hA₀_nn 4)
  have hAD2_le : 2 * critResRemC * ‖c₀‖ * D₀ ^ 2 ≤
      (2 * critResRemC * critStepEps) * D₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₀ (by positivity)) (sq_nonneg D₀)
  have hA6_le : 2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 6 ≤
      (2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps ^ 2) * ‖c₀‖ ^ 4 := by
    have hA2 : ‖c₀‖ ^ 2 ≤ critStepEps ^ 2 := pow_le_pow_left₀ hA₀_nn hc₀ 2
    calc 2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 6
        = (2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * ‖c₀‖ ^ 2) * ‖c₀‖ ^ 4 := by ring
      _ ≤ (2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 * critStepEps ^ 2) * ‖c₀‖ ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by positivity))
            (pow_nonneg hA₀_nn 4)
  have hκ_comb : (critKappa / 8 - critKappa + 2 * critResRemC ^ 2 / critBlockDamping) * D₀ ^ 2 ≤
      -(7 / 8 : ℝ) * D₀ ^ 2 := by
    have hk_eq : critKappa / 8 - critKappa + 2 * critResRemC ^ 2 / critBlockDamping =
        -(7 / 8 : ℝ) - 3 * critResRemC ^ 2 / (2 * critBlockDamping) := by
      rw [critKappa_def]; field_simp [hd₀_pos.ne']; ring
    have hneg : -(7 / 8 : ℝ) - 3 * critResRemC ^ 2 / (2 * critBlockDamping) ≤ -(7 / 8 : ℝ) := by
      have : 0 ≤ 3 * critResRemC ^ 2 / (2 * critBlockDamping) := by positivity
      linarith only [this]
    exact mul_le_mul_of_nonneg_right (hk_eq ▸ hneg) (sq_nonneg D₀)
  have hL_diff : (‖c₁‖ ^ 2 + critKappa * D₁ ^ 2) - (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ≤
      -critBlockDamping * ‖c₀‖ ^ 4 - (1 / 2 : ℝ) * D₀ ^ 2 := by
    linarith only [hc1_sq, h2Arc, hyoung_cross, hrc_sq, hkD1_sq, h_A_terms, h_D_terms, hA5_le,
      hAD2_le, hA6_le, hκ_comb]
  have hL0_sq : critDecCoeff * (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ^ 2 ≤
      critBlockDamping * ‖c₀‖ ^ 4 + (1 / 2 : ℝ) * D₀ ^ 2 := by
    have hsq : (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ^ 2 ≤
        2 * ((‖c₀‖ ^ 2) ^ 2 + (critKappa * D₀ ^ 2) ^ 2) :=
      two_add_sq_le _ _
    have hsq' : (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ^ 2 ≤
        2 * ‖c₀‖ ^ 4 + 2 * critKappa ^ 2 * D₀ ^ 4 :=
      hsq.trans_eq (by ring)
    have hmul : critDecCoeff * (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ^ 2 ≤
        (2 * critDecCoeff) * ‖c₀‖ ^ 4 + (2 * critDecCoeff * critKappa ^ 2) * D₀ ^ 2 := by
      have hd_nn := critDecCoeff_pos.le
      calc critDecCoeff * (‖c₀‖ ^ 2 + critKappa * D₀ ^ 2) ^ 2
          ≤ critDecCoeff * (2 * ‖c₀‖ ^ 4 + 2 * critKappa ^ 2 * D₀ ^ 4) :=
            mul_le_mul_of_nonneg_left hsq' hd_nn
        _ ≤ critDecCoeff * (2 * ‖c₀‖ ^ 4 + 2 * critKappa ^ 2 * (1 * D₀ ^ 2)) := by
            have hD2_1 : D₀ ^ 2 ≤ 1 := pow_le_one₀ hD₀_nn (hD₀.trans hε₁_1)
            have hD4_2 : D₀ ^ 4 ≤ 1 * D₀ ^ 2 := by
              calc D₀ ^ 4 = D₀ ^ 2 * D₀ ^ 2 := by ring
                _ ≤ 1 * D₀ ^ 2 := mul_le_mul_of_nonneg_right hD2_1 (sq_nonneg D₀)
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD4_2
              (by positivity))) hd_nn
        _ = (2 * critDecCoeff) * ‖c₀‖ ^ 4 + (2 * critDecCoeff * critKappa ^ 2) * D₀ ^ 2 := by ring
    have hc1 : 2 * critDecCoeff ≤ critBlockDamping := by
      have : critDecCoeff ≤ critBlockDamping / 2 := by rw [critDecCoeff_def]; exact min_le_left _ _
      linarith only [this]
    have hc2 : 2 * critDecCoeff * critKappa ^ 2 ≤ 1 / 2 := by
      have hle : critDecCoeff ≤ 1 / (4 * critKappa ^ 2) := by
        rw [critDecCoeff_def]; exact min_le_right _ _
      calc 2 * critDecCoeff * critKappa ^ 2 ≤ 2 * (1 / (4 * critKappa ^ 2)) * critKappa ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two)
              (sq_nonneg critKappa)
        _ = 1 / 2 := by
            field_simp [(by linarith only [hκ_ge1] : critKappa ≠ 0)]
            norm_num
    exact hmul.trans (add_le_add (mul_le_mul_of_nonneg_right hc1 (pow_nonneg hA₀_nn 4))
      (mul_le_mul_of_nonneg_right hc2 (sq_nonneg D₀)))
  linarith only [hL_diff, hL0_sq]

/-- Global coupled-Lyapunov stability and convergence to $0$ for solutions of
$\dot{v}(t) = -v(t - \pi/2) + \mathrm{critNonlin}(v(t - \pi/2))$ starting inside
`L₀ ≤ critInitEnergyBound`. -/
theorem critLogODE_globalBound_and_tendsto_zero {v : ℝ → ℝ} {D₀ : ℝ}
    (hv_cont : ContinuousOn v (Ici (-critDelay)))
    (hv_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay))) (Ici 0) t)
    (hD₀_nn : 0 ≤ D₀)
    (hrem₀ : ∀ s ∈ Icc (-critDelay) 0, |critRemCurve v 0 s| ≤ D₀)
    (hL₀ : ‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2 ≤ critInitEnergyBound) :
    (∀ t ≥ (0 : ℝ), |v t| ≤
      critGlobalAmpC * Real.sqrt (‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2)) ∧
    Tendsto v atTop (𝓝 0) := by
  let tSeq : ℕ → ℝ := fun k ↦ (k : ℝ) * critBlockPeriod
  let cSeq : ℕ → ℂ := fun k ↦ critAlpha * critZ v (tSeq k)
  let DSeq : ℕ → ℝ := Nat.rec D₀ fun k Dk ↦
    (1 / 4 : ℝ) * Dk + critNextRemC * (‖cSeq k‖ ^ 3 + Dk ^ 2)
  let LSeq : ℕ → ℝ := fun k ↦ ‖cSeq k‖ ^ 2 + critKappa * (DSeq k) ^ 2
  have htSeq0 : tSeq 0 = 0 := by simp [tSeq]
  have hLSeq0 : LSeq 0 = ‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2 := by
    simp [LSeq, cSeq, htSeq0, DSeq]
  have hstep_inv : ∀ k : ℕ, 0 ≤ DSeq k ∧ LSeq k ≤ critInitEnergyBound ∧
      (∀ s ∈ Icc (tSeq k - critDelay) (tSeq k), |critRemCurve v (tSeq k) s| ≤ DSeq k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hD₀_nn, by simpa [hLSeq0] using hL₀, ?_⟩
      simpa [tSeq, DSeq] using hrem₀
    | succ k ih =>
      obtain ⟨hDk_nn, hLk_bd, hremk⟩ := ih
      have hc_bd : ‖cSeq k‖ ≤ critStepEps := by
        have hsq : ‖cSeq k‖ ^ 2 ≤ critStepEps ^ 2 := by
          have : 0 ≤ critKappa * (DSeq k) ^ 2 :=
            mul_nonneg (by linarith [one_le_critKappa]) (sq_nonneg _)
          calc ‖cSeq k‖ ^ 2 ≤ LSeq k := by dsimp [LSeq]; linarith
            _ ≤ critStepEps ^ 2 := by rwa [← critInitEnergyBound_def]
        exact le_of_pow_le_pow_left₀ two_ne_zero critStepEps_pos.le hsq
      have hDk_bd : DSeq k ≤ critStepEps := by
        have hsq : (DSeq k) ^ 2 ≤ critStepEps ^ 2 := by
          have hk := one_le_critKappa
          have h1 : (DSeq k) ^ 2 ≤ critKappa * (DSeq k) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hk
          calc (DSeq k) ^ 2 ≤ critKappa * (DSeq k) ^ 2 := h1
            _ ≤ LSeq k := by dsimp [LSeq]; linarith [sq_nonneg ‖cSeq k‖]
            _ ≤ critStepEps ^ 2 := by rwa [← critInitEnergyBound_def]
        exact le_of_pow_le_pow_left₀ two_ne_zero critStepEps_pos.le hsq
      have ht_succ : tSeq (k + 1) = tSeq k + critBlockPeriod := by dsimp [tSeq]; push_cast; ring
      have ht_nn : 0 ≤ tSeq k := mul_nonneg (Nat.cast_nonneg k) critBlockPeriod_pos.le
      have hblock := critRemCurve_singleBlock (v := v) (t₀ := tSeq k) (D₀ := DSeq k)
        (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith only [ht_nn]))))
        (fun t ht ↦ (hv_deriv t (mem_Ici.mpr (ht_nn.trans ht.1))).mono fun s hs ↦
          mem_Ici.mpr (ht_nn.trans hs.1))
        hc_bd hDk_nn hDk_bd hremk
      dsimp only at hblock
      have hDk1_nn : 0 ≤ DSeq (k + 1) := by
        change 0 ≤ (1 / 4 : ℝ) * DSeq k + critNextRemC * (‖cSeq k‖ ^ 3 + (DSeq k) ^ 2)
        have := critNextRemC_pos
        positivity
      have hdec := singleBlock_lyapunov_decay (c₀ := cSeq k) (c₁ := cSeq (k + 1))
        (D₀ := DSeq k) (D₁ := DSeq (k + 1)) hc_bd hDk_nn hDk_bd hDk1_nn
        le_rfl (by simpa [cSeq, ht_succ] using hblock.2.2)
      refine ⟨hDk1_nn, ?_, ?_⟩
      · have : 0 ≤ critDecCoeff * (LSeq k) ^ 2 := mul_nonneg critDecCoeff_pos.le (sq_nonneg _)
        change LSeq (k + 1) ≤ critInitEnergyBound
        linarith only [hdec, hLk_bd, this]
      · rw [ht_succ]
        exact hblock.2.1
  have hblock_all : ∀ k : ℕ,
      (0 ≤ DSeq k ∧ ‖cSeq k‖ ≤ critStepEps ∧ DSeq k ≤ critStepEps ∧ 0 ≤ LSeq k) ∧
      (∀ t ∈ Icc (tSeq k) (tSeq (k + 1)), |v t| ≤ critGlobalAmpC * Real.sqrt (LSeq k)) ∧
      (LSeq (k + 1) ≤ LSeq k - critDecCoeff * (LSeq k) ^ 2) := by
    intro k
    obtain ⟨hDk_nn, hLk_bd, hremk⟩ := hstep_inv k
    have hLk_nn : 0 ≤ LSeq k := by dsimp [LSeq]; have := one_le_critKappa; positivity
    have hc_bd : ‖cSeq k‖ ≤ critStepEps := by
      have hsq : ‖cSeq k‖ ^ 2 ≤ critStepEps ^ 2 := by
        have : 0 ≤ critKappa * (DSeq k) ^ 2 :=
          mul_nonneg (by linarith [one_le_critKappa]) (sq_nonneg _)
        calc ‖cSeq k‖ ^ 2 ≤ LSeq k := by dsimp [LSeq]; linarith
          _ ≤ critStepEps ^ 2 := by rwa [← critInitEnergyBound_def]
      exact le_of_pow_le_pow_left₀ two_ne_zero critStepEps_pos.le hsq
    have hDk_bd : DSeq k ≤ critStepEps := by
      have hsq : (DSeq k) ^ 2 ≤ critStepEps ^ 2 := by
        have h1 : (DSeq k) ^ 2 ≤ critKappa * (DSeq k) ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) one_le_critKappa
        calc (DSeq k) ^ 2 ≤ critKappa * (DSeq k) ^ 2 := h1
          _ ≤ LSeq k := by dsimp [LSeq]; linarith [sq_nonneg ‖cSeq k‖]
          _ ≤ critStepEps ^ 2 := by rwa [← critInitEnergyBound_def]
      exact le_of_pow_le_pow_left₀ two_ne_zero critStepEps_pos.le hsq
    have ht_succ : tSeq (k + 1) = tSeq k + critBlockPeriod := by dsimp [tSeq]; push_cast; ring
    have ht_nn : 0 ≤ tSeq k := mul_nonneg (Nat.cast_nonneg k) critBlockPeriod_pos.le
    have hblock := critRemCurve_singleBlock (v := v) (t₀ := tSeq k) (D₀ := DSeq k)
      (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith only [ht_nn]))))
      (fun t ht ↦ (hv_deriv t (mem_Ici.mpr (ht_nn.trans ht.1))).mono fun s hs ↦
        mem_Ici.mpr (ht_nn.trans hs.1))
      hc_bd hDk_nn hDk_bd hremk
    dsimp only at hblock
    have hDk1_nn : 0 ≤ DSeq (k + 1) := (hstep_inv (k + 1)).1
    have hdec := singleBlock_lyapunov_decay (c₀ := cSeq k) (c₁ := cSeq (k + 1))
      (D₀ := DSeq k) (D₁ := DSeq (k + 1)) hc_bd hDk_nn hDk_bd hDk1_nn
      le_rfl (by simpa [cSeq, ht_succ] using hblock.2.2)
    refine ⟨⟨hDk_nn, hc_bd, hDk_bd, hLk_nn⟩, fun t ht ↦ ?_, hdec⟩
    rw [ht_succ] at ht
    have hboot_t := hblock.1 t ht
    have happ_t := abs_critApprox_le (cSeq k) (tSeq k) t
    have hv_split : |v t| ≤ |critApprox (cSeq k) (tSeq k) t| + |critRemCurve v (tSeq k) t| := by
      have : v t = critApprox (cSeq k) (tSeq k) t + critRemCurve v (tSeq k) t := by
        dsimp [cSeq]; rw [critRemCurve_def]; ring
      rw [this]; exact abs_add_le _ _
    let sL : ℝ := Real.sqrt (LSeq k)
    have hsL_nn : 0 ≤ sL := Real.sqrt_nonneg _
    have hc_sL : ‖cSeq k‖ ≤ sL := by
      refine Real.le_sqrt_of_sq_le ?_
      have hkD : 0 ≤ critKappa * (DSeq k) ^ 2 :=
        mul_nonneg (by linarith only [one_le_critKappa]) (sq_nonneg _)
      dsimp [LSeq]; linarith only [hkD]
    have hD_sL : DSeq k ≤ sL := Real.le_sqrt_of_sq_le (by
      have h1 : (DSeq k) ^ 2 ≤ critKappa * (DSeq k) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) one_le_critKappa
      dsimp [LSeq]; linarith only [h1, sq_nonneg ‖cSeq k‖])
    have hc2_bd : ‖cSeq k‖ ^ 2 ≤ critStepEps * sL := by
      calc ‖cSeq k‖ ^ 2 = ‖cSeq k‖ * ‖cSeq k‖ := by ring
        _ ≤ critStepEps * sL := mul_le_mul hc_bd hc_sL (norm_nonneg _) critStepEps_pos.le
    have hc3_bd : ‖cSeq k‖ ^ 3 ≤ critStepEps ^ 2 * sL := by
      have h2 : ‖cSeq k‖ ^ 2 ≤ critStepEps ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_bd 2
      calc ‖cSeq k‖ ^ 3 = ‖cSeq k‖ ^ 2 * ‖cSeq k‖ := by ring
        _ ≤ critStepEps ^ 2 * sL := mul_le_mul h2 hc_sL (norm_nonneg _) (sq_nonneg _)
    have hM := six_le_critBootM
    have hsum_bd : (2 * ‖cSeq k‖ + 14 * ‖cSeq k‖ ^ 2) + critBootM * (DSeq k + ‖cSeq k‖ ^ 3) ≤
        critGlobalAmpC * sL := by
      rw [critGlobalAmpC_def]
      have h1 : 2 * ‖cSeq k‖ + 14 * ‖cSeq k‖ ^ 2 ≤ 2 * sL + 14 * (critStepEps * sL) := by
        linarith only [hc_sL, hc2_bd]
      have h2 : critBootM * (DSeq k + ‖cSeq k‖ ^ 3) ≤ critBootM * (sL + critStepEps ^ 2 * sL) :=
        mul_le_mul_of_nonneg_left (add_le_add hD_sL hc3_bd) (by linarith only [hM])
      calc (2 * ‖cSeq k‖ + 14 * ‖cSeq k‖ ^ 2) + critBootM * (DSeq k + ‖cSeq k‖ ^ 3)
          ≤ (2 * sL + 14 * (critStepEps * sL)) +
              critBootM * (sL + critStepEps ^ 2 * sL) := add_le_add h1 h2
        _ = (2 + 14 * critStepEps + critBootM * (1 + critStepEps ^ 2)) * sL := by ring
        _ ≤ (3 + 14 * critStepEps + critBootM * (1 + critStepEps ^ 2)) * sL := by
            linarith only [hsL_nn]
    linarith only [hv_split, happ_t, hboot_t, hsum_bd]
  have hL_anti : Antitone LSeq := antitone_nat_of_succ_le fun k ↦ by
    have := (hblock_all k).2.2
    have hpos : 0 ≤ critDecCoeff * (LSeq k) ^ 2 := mul_nonneg critDecCoeff_pos.le (sq_nonneg _)
    linarith only [this, hpos]
  have hbound : ∀ t ≥ (0 : ℝ),
      |v t| ≤ critGlobalAmpC * Real.sqrt (LSeq 0) := fun t ht ↦ by
    let k : ℕ := Nat.floor (t / critBlockPeriod)
    have hk_lo : tSeq k ≤ t := by
      dsimp [tSeq, k]
      exact (le_div_iff₀ critBlockPeriod_pos).mp
        (Nat.floor_le (div_nonneg ht critBlockPeriod_pos.le))
    have hk_hi : t ≤ tSeq (k + 1) := by
      dsimp [tSeq, k]; push_cast
      exact ((div_lt_iff₀ critBlockPeriod_pos).mp (Nat.lt_floor_add_one (t / critBlockPeriod))).le
    have hv_k := (hblock_all k).2.1 t ⟨hk_lo, hk_hi⟩
    have hL_k0 : LSeq k ≤ LSeq 0 := hL_anti (Nat.zero_le k)
    exact hv_k.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL_k0) critGlobalAmpC_pos.le)
  have hL_tend : Tendsto LSeq atTop (𝓝 0) := by
    have hbdd : BddBelow (Set.range LSeq) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hblock_all k).1.2.2.2⟩
    have hlim := tendsto_atTop_ciInf hL_anti hbdd
    set L_lim : ℝ := ⨅ k, LSeq k
    have hL_lim_nn : 0 ≤ L_lim := le_ciInf fun k ↦ (hblock_all k).1.2.2.2
    have hlim_succ : Tendsto (fun k : ℕ ↦ LSeq (k + 1)) atTop (𝓝 L_lim) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun k : ℕ ↦ LSeq k - critDecCoeff * (LSeq k) ^ 2) atTop
        (𝓝 (L_lim - critDecCoeff * L_lim ^ 2)) :=
      hlim.sub (tendsto_const_nhds.mul (hlim.pow 2))
    have hle_lim : L_lim ≤ L_lim - critDecCoeff * L_lim ^ 2 :=
      le_of_tendsto_of_tendsto hlim_succ hlim_rhs (Eventually.of_forall fun k ↦ (hblock_all k).2.2)
    have hcL : critDecCoeff * L_lim ^ 2 ≤ 0 := by linarith only [hle_lim]
    have hsq0 : L_lim ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcL critDecCoeff_pos
    have hL_zero : L_lim = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    rwa [hL_zero] at hlim
  refine ⟨by simpa [hLSeq0] using hbound, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hC_pos := critGlobalAmpC_pos
  have hδ_pos : 0 < (ε / critGlobalAmpC) ^ 2 := by positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hL_tend) _ hδ_pos
  refine ⟨tSeq K, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg K) critBlockPeriod_pos.le).trans ht
  let k : ℕ := Nat.floor (t / critBlockPeriod)
  have hKk : K ≤ k := Nat.le_floor ((le_div_iff₀ critBlockPeriod_pos).mpr ht)
  have hk_lo : tSeq k ≤ t := by
    dsimp [tSeq, k]
    exact (le_div_iff₀ critBlockPeriod_pos).mp
      (Nat.floor_le (div_nonneg ht_nn critBlockPeriod_pos.le))
  have hk_hi : t ≤ tSeq (k + 1) := by
    dsimp [tSeq, k]; push_cast
    exact ((div_lt_iff₀ critBlockPeriod_pos).mp (Nat.lt_floor_add_one (t / critBlockPeriod))).le
  have hv_k := (hblock_all k).2.1 t ⟨hk_lo, hk_hi⟩
  have hLK_lt : LSeq K < (ε / critGlobalAmpC) ^ 2 := by
    have hdist := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hblock_all K).1.2.2.2] at hdist
    exact hdist
  have hLk_lt : LSeq k < (ε / critGlobalAmpC) ^ 2 := (hL_anti hKk).trans_lt hLK_lt
  have hsqrt_lt : Real.sqrt (LSeq k) < ε / critGlobalAmpC := by
    calc Real.sqrt (LSeq k) < Real.sqrt ((ε / critGlobalAmpC) ^ 2) := Real.sqrt_lt_sqrt
          (hblock_all k).1.2.2.2 hLk_lt
      _ = ε / critGlobalAmpC := Real.sqrt_sq (by positivity)
  rw [Real.dist_eq, sub_zero]
  calc |v t| ≤ critGlobalAmpC * Real.sqrt (LSeq k) := hv_k
    _ < critGlobalAmpC * (ε / critGlobalAmpC) := mul_lt_mul_of_pos_left hsqrt_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end DiscreteLyapunovIteration

end Papers.arxiv_2606_20685
