/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00269.Defs

import Papers.arxiv_2604_00269.DomainNormalization
import Papers.arxiv_2604_00269.ExampleFamily
import Papers.arxiv_2604_00269.SphericalInnerRadius
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An Analogue of Lehtinen's Theorem and Sharpness of the 3/2 Bound

This module formalizes Section 2 of I. Efraimidis and R. Hernández,
*"Harmonic mappings, univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`),
strictly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_le_harmonicInnerRadius_ball`,
  `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_le_ball`: domain monotonicity
  $\sigma_H(\Omega) \le \sigma_H(\mathbb{D})$ for every spherical domain omitting an open set.
* `Papers.arxiv_2604_00269.not_injOn_exampleF`,
  `Papers.arxiv_2604_00269.harmonicSchwarzianNorm_exampleF_le`: non-injectivity of $f_\alpha$
  for $\alpha > 1$ and the upper Schwarzian norm bound
  $\|S_{f_\alpha}\|_{\mathbb{D}} \le 2(\alpha^2 - 1) + 2(\alpha - 1) + 3/2$.
* `Papers.arxiv_2604_00269.harmonicInnerRadius_ball_zero_one_le_three_halves`,
  `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_ball_le_three_halves`,
  `Papers.arxiv_2604_00269.theorem_main`,
  `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_ball_joint_witness`: the harmonic
  analogue of Lehtinen's theorem $\sigma_H(\Omega) \le \sigma_H(\mathbb{D}) \le 3/2$ together
  with a joint non-vacuity witness on the unit disc.

## Source correspondence

* Section 2 (Theorem 1, L137--L189):
  `sphericalHarmonicInnerRadius_le_harmonicInnerRadius_ball`,
  `sphericalHarmonicInnerRadius_le_ball`, `not_injOn_exampleF`,
  `harmonicSchwarzianNorm_exampleF_le`, `harmonicInnerRadius_ball_zero_one_le_three_halves`,
  `sphericalHarmonicInnerRadius_ball_le_three_halves`, `theorem_main`,
  `sphericalHarmonicInnerRadius_ball_joint_witness`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### Theorem 1: Harmonic analogue of Lehtinen's theorem -/

section Theorem1

/-- Every spherical domain `Ω ⊆ OnePoint ℂ` omitting a nonempty open set satisfies
`sphericalHarmonicInnerRadius Ω ≤ Complex.harmonicInnerRadius (Metric.ball (0 : ℂ) 1)`. -/
theorem sphericalHarmonicInnerRadius_le_harmonicInnerRadius_ball {Ω : Set (OnePoint ℂ)}
    (hΩ : IsSphericalDomain Ω) (homits : OmitsOpenSet Ω) :
    sphericalHarmonicInnerRadius Ω ≤ Complex.harmonicInnerRadius (ball (0 : ℂ) 1) := by
  obtain ⟨Ω₃, hΩ₃_hyp, h0_mem, hΩ₃_sub, h1_fr, hH_eq, _⟩ :=
    exists_normalized_domain_of_omitsOpenSet hΩ homits
  rw [hH_eq]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hex : ∃ f : ℂ → ℂ, HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
      Complex.IsLocallyUnivalentOn f (ball (0 : ℂ) 1) ∧
      Complex.harmonicSchwarzianNorm f (ball (0 : ℂ) 1) ≤ (r : ℝ≥0∞) ∧
      ¬ InjOn f (ball (0 : ℂ) 1) := by
    by_contra hall
    push Not at hall
    have hle : (r : ℝ≥0∞) ≤ Complex.harmonicInnerRadius (ball (0 : ℂ) 1) := by
      rw [Complex.harmonicInnerRadius_def]
      exact le_iSup₂_of_le r hall le_rfl
    exact not_lt_of_ge hle hr_gt
  obtain ⟨f, hf, hloc, hS, hnot_inj⟩ := hex
  have hpair : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, f z₁ = f z₂ ∧ z₁ ≠ z₂ := by
    by_contra hnone
    push Not at hnone
    exact hnot_inj fun z₁ hz₁ z₂ hz₂ hfeq ↦ hnone z₁ hz₁ z₂ hz₂ hfeq
  obtain ⟨z₁, hz₁, z₂, hz₂, hfeq, hne⟩ := hpair
  obtain ⟨Ω_hat, hΩ_hat_hyp, hΩ_hat_sub, hz₁_hat, hz₂_hat, hH_hat, _⟩ :=
    exists_moebius_subset_ball_containing hΩ₃_hyp h0_mem hΩ₃_sub
      (frontier_subset_closure h1_fr) hz₁ hz₂ hne
  have hS_hat : Complex.harmonicSchwarzianNorm f Ω_hat < Complex.harmonicInnerRadius Ω_hat := by
    calc Complex.harmonicSchwarzianNorm f Ω_hat
        ≤ Complex.harmonicSchwarzianNorm f (ball (0 : ℂ) 1) :=
          Complex.harmonicSchwarzianNorm_mono hΩ_hat_hyp Complex.isHyperbolicDomain_ball_zero_one
            hΩ_hat_sub
      _ ≤ (r : ℝ≥0∞) := hS
      _ < Complex.harmonicInnerRadius Ω₃ := hr_lt
      _ = Complex.harmonicInnerRadius Ω_hat := hH_hat.symm
  have hinj := Complex.injOn_of_harmonicSchwarzianNorm_lt
    (fun z hz ↦ hf z (hΩ_hat_sub hz)) (hloc.mono hΩ_hat_sub) hS_hat
  exact hne (hinj hz₁_hat hz₂_hat hfeq)

/-- Every spherical domain `Ω ⊆ OnePoint ℂ` omitting a nonempty open set satisfies
`sphericalHarmonicInnerRadius Ω ≤ sphericalHarmonicInnerRadius ((↑) '' Metric.ball (0 : ℂ) 1)`. -/
theorem sphericalHarmonicInnerRadius_le_ball {Ω : Set (OnePoint ℂ)}
    (hΩ : IsSphericalDomain Ω) (homits : OmitsOpenSet Ω) :
    sphericalHarmonicInnerRadius Ω ≤
      sphericalHarmonicInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
  rw [sphericalHarmonicInnerRadius_coe_image Complex.isHyperbolicDomain_ball_zero_one]
  exact sphericalHarmonicInnerRadius_le_harmonicInnerRadius_ball hΩ homits

private lemma exampleH_sub_exampleG {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    exampleH α z - exampleG α z = (1 - (1 - z) ^ ((α + 1 : ℝ) : ℂ)) / (1 + (α : ℂ)) := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1α : (1 : ℂ) + (α : ℂ) ≠ 0 := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_add] using
      Complex.ofReal_ne_zero.mpr (by linarith)
  have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have hpow : (1 - z) ^ ((α + 1 : ℝ) : ℂ) = (1 - z) * (1 - z) ^ (α : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_comm, Complex.cpow_add _ _ h1z,
      Complex.cpow_one]
  rw [exampleH_apply, exampleG_apply, hpow]
  field_simp [hα0, h1α]
  ring

private lemma cpow_conj_ofReal {w : ℂ} (hw : w ∈ Complex.slitPlane) (α : ℝ) :
    (conj w) ^ (α : ℂ) = conj (w ^ (α : ℂ)) := by
  have harg : w.arg ≠ Real.pi := by
    refine (Complex.arg_lt_pi_iff.mpr ?_).ne
    exact (Complex.mem_slitPlane_iff.mp hw).imp_left le_of_lt
  rw [Complex.conj_cpow w (α : ℂ) harg, Complex.conj_ofReal]

private lemma exampleH_conj {α : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    exampleH α (conj z) = conj (exampleH α z) := by
  rw [exampleH_apply, exampleH_apply, show 1 - conj z = conj (1 - z) by simp,
    cpow_conj_ofReal (one_sub_mem_slitPlane hz) α]
  simp

private lemma exampleG_conj {α : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    exampleG α (conj z) = conj (exampleG α z) := by
  rw [exampleG_apply, exampleG_apply, show 1 - conj z = conj (1 - z) by simp,
    cpow_conj_ofReal (one_sub_mem_slitPlane hz) α]
  simp

/-- For every $\alpha > 1$, the mapping `exampleF α` is not injective on `Metric.ball (0 : ℂ) 1`.
-/
theorem not_injOn_exampleF {α : ℝ} (hα : 1 < α) :
    ¬ InjOn (exampleF α) (ball (0 : ℂ) 1) := by
  intro hinj
  let θ : ℝ := Real.pi / (α + 1)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_lt : θ < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_sq_lt : Real.sin θ ^ 2 < 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_pos hcos_pos]
  let z₀ : ℂ := (1 : ℂ) - ((Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ :=
    Complex.exp_ofReal_mul_I_re θ
  have hexp_im : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ :=
    Complex.exp_ofReal_mul_I_im θ
  have hz₀_re : z₀.re = Real.sin θ ^ 2 := by
    simp only [z₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hexp_re, hexp_im]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hz₀_im : z₀.im = -(Real.cos θ * Real.sin θ) := by
    simp only [z₀, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hexp_im, zero_sub]
  have hz₀_norm_sq : Complex.normSq z₀ = Real.sin θ ^ 2 := by
    rw [Complex.normSq_apply, hz₀_re, hz₀_im]
    have hsq := Real.sin_sq_add_cos_sq θ
    calc Real.sin θ ^ 2 * Real.sin θ ^ 2 + -(Real.cos θ * Real.sin θ) * -(Real.cos θ * Real.sin θ)
        = Real.sin θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = Real.sin θ ^ 2 := by rw [hsq, mul_one]
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg z₀), ← Complex.normSq_eq_norm_sq,
      hz₀_norm_sq, Real.sqrt_sq hsin_pos.le]
    nlinarith [hsin_pos, hsin_sq_lt]
  have hcz₀_ball : conj z₀ ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, norm_conj] using hz₀_ball
  have hz₀_im_neg : z₀.im < 0 := by
    rw [hz₀_im]
    nlinarith
  have hz₀_ne : z₀ ≠ conj z₀ := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.conj_im] at him
    linarith
  have h1z₀_eq : 1 - z₀ = ((Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [z₀]
    ring
  have h1z₀_ne : 1 - z₀ ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz₀_ball)
  have h1z₀_exp : 1 - z₀ =
      Complex.exp ((Real.log (Real.cos θ) : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [h1z₀_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hcos_pos]
  have hlog : Complex.log (1 - z₀) = (Real.log (Real.cos θ) : ℂ) + (θ : ℂ) * Complex.I := by
    rw [h1z₀_exp]
    apply Complex.log_exp
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      exact hθ_lt_pi.le
  have hcpow_real : (1 - z₀) ^ ((α + 1 : ℝ) : ℂ) =
      ((-(Real.cos θ ^ (α + 1)) : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero h1z₀_ne, hlog]
    have hmul : ((Real.log (Real.cos θ) : ℂ) + (θ : ℂ) * Complex.I) * ((α + 1 : ℝ) : ℂ) =
        ((Real.log (Real.cos θ) * (α + 1) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      have hθ_mul : θ * (α + 1) = Real.pi := by
        dsimp [θ]
        field_simp [(by linarith : α + 1 ≠ 0)]
      push_cast
      rw [← hθ_mul]
      push_cast
      ring
    rw [hmul, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hcos_pos]
    push_cast
    ring
  have hdiff_real : ∃ r : ℝ, exampleH α z₀ - exampleG α z₀ = (r : ℂ) := by
    refine ⟨(1 - (-(Real.cos θ ^ (α + 1)))) / (1 + α), ?_⟩
    rw [exampleH_sub_exampleG (by linarith) hz₀_ball, hcpow_real]
    push_cast
    rfl
  obtain ⟨r, hr⟩ := hdiff_real
  have hfeq : exampleF α z₀ = exampleF α (conj z₀) := by
    apply sub_eq_zero.mp
    rw [exampleF_apply, exampleF_apply, exampleH_conj hz₀_ball, exampleG_conj hz₀_ball,
      Complex.conj_conj]
    have h1 : (exampleH α z₀ + conj (exampleG α z₀)) - (conj (exampleH α z₀) + exampleG α z₀) =
        (exampleH α z₀ - exampleG α z₀) - conj (exampleH α z₀ - exampleG α z₀) := by
      rw [map_sub]
      ring
    rw [h1, hr, Complex.conj_ofReal, sub_self]
  exact hz₀_ne (hinj hz₀_ball hcz₀_ball hfeq)

/-- Explicit upper bound on the harmonic Schwarzian norm of `exampleF α` for $\alpha \ge 1$:
`Complex.harmonicSchwarzianNorm (exampleF α) (Metric.ball 0 1) ≤`
`ENNReal.ofReal (2 * (α ^ 2 - 1) + 2 * (α - 1) + 3 / 2)`. -/
theorem harmonicSchwarzianNorm_exampleF_le {α : ℝ} (hα : 1 ≤ α) :
    Complex.harmonicSchwarzianNorm (exampleF α) (ball (0 : ℂ) 1) ≤
      ENNReal.ofReal (2 * (α ^ 2 - 1) + 2 * (α - 1) + 3 / 2) := by
  have hα_pos : 0 < α := by linarith
  have hnonneg : 0 ≤ 2 * (α ^ 2 - 1) + 2 * (α - 1) + 3 / 2 := by nlinarith
  rw [Complex.harmonicSchwarzianNorm_ball_le_iff hnonneg]
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
  have hratio_le : (1 - ‖z‖ ^ 2) / ‖1 - z‖ ≤ 2 := by
    have hrev : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) z
    have hdiv_le : (1 - ‖z‖) / ‖1 - z‖ ≤ 1 := (div_le_one h1z_pos).mpr hrev
    have hfac : (1 - ‖z‖ ^ 2) / ‖1 - z‖ = ((1 - ‖z‖) / ‖1 - z‖) * (1 + ‖z‖) := by ring
    rw [hfac]
    nlinarith [div_nonneg (by linarith : 0 ≤ 1 - ‖z‖) h1z_pos.le]
  have hratio_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) / ‖1 - z‖ := div_nonneg h1z2_pos.le h1z_pos.le
  rw [harmonicSchwarzian_exampleF hα_pos hz]
  have htri :
      ‖(1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2) +
          (1 - (α : ℂ)) * conj z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z)) -
          (3 / 2 : ℂ) * (conj z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2‖ ≤
        ‖(1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2)‖ +
          ‖(1 - (α : ℂ)) * conj z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z))‖ +
          ‖(3 / 2 : ℂ) * (conj z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2‖ := by
    have h1 := norm_sub_le
      ((1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2) +
        (1 - (α : ℂ)) * conj z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z)))
      ((3 / 2 : ℂ) * (conj z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2)
    have h2 := norm_add_le
      ((1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2))
      ((1 - (α : ℂ)) * conj z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z)))
    linarith
  have hterm1 : (1 - ‖z‖ ^ 2) ^ 2 * ‖(1 - (α : ℂ) ^ 2) / (2 * (1 - z) ^ 2)‖ ≤ 2 * (α ^ 2 - 1) := by
    have hnum : ‖(1 : ℂ) - (α : ℂ) ^ 2‖ = α ^ 2 - 1 := by
      rw [show (1 : ℂ) - (α : ℂ) ^ 2 = ((1 - α ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
      ring
    rw [norm_div, norm_mul, norm_pow, hnum, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have heq : (1 - ‖z‖ ^ 2) ^ 2 * ((α ^ 2 - 1) / (2 * ‖1 - z‖ ^ 2)) =
        ((1 - ‖z‖ ^ 2) / ‖1 - z‖) ^ 2 * ((α ^ 2 - 1) / 2) := by ring
    rw [heq]
    have hsq : ((1 - ‖z‖ ^ 2) / ‖1 - z‖) ^ 2 ≤ 4 := by nlinarith
    nlinarith [show 0 ≤ (α ^ 2 - 1) / 2 by nlinarith]
  have hterm2 :
      (1 - ‖z‖ ^ 2) ^ 2 * ‖(1 - (α : ℂ)) * conj z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z))‖ ≤
        2 * (α - 1) := by
    have hnum : ‖(1 : ℂ) - (α : ℂ)‖ = α - 1 := by
      rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [norm_div, norm_mul, norm_mul, hnum, norm_conj, Complex.norm_real,
      Real.norm_of_nonneg h1z2_pos.le]
    have heq : (1 - ‖z‖ ^ 2) ^ 2 * ((α - 1) * ‖z‖ / ((1 - ‖z‖ ^ 2) * ‖1 - z‖)) =
        ((1 - ‖z‖ ^ 2) / ‖1 - z‖) * ((α - 1) * ‖z‖) := by
      field_simp [h1z2_pos.ne', h1z_pos.ne']
    rw [heq]
    have hmul : (α - 1) * ‖z‖ ≤ α - 1 := by nlinarith
    nlinarith
  have hterm3 :
      (1 - ‖z‖ ^ 2) ^ 2 * ‖(3 / 2 : ℂ) * (conj z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2‖ ≤ 3 / 2 := by
    rw [norm_mul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num, norm_pow, norm_div, norm_conj,
      Complex.norm_real, Real.norm_of_nonneg h1z2_pos.le]
    have heq : (1 - ‖z‖ ^ 2) ^ 2 * ((3 / 2) * (‖z‖ / (1 - ‖z‖ ^ 2)) ^ 2) = (3 / 2) * ‖z‖ ^ 2 := by
      field_simp [h1z2_pos.ne']
    rw [heq]
    nlinarith
  calc (1 - ‖z‖ ^ 2) ^ 2 * ‖_‖
      ≤ (1 - ‖z‖ ^ 2) ^ 2 * (‖_‖ + ‖_‖ + ‖_‖) :=
        mul_le_mul_of_nonneg_left htri (sq_nonneg _)
    _ = (1 - ‖z‖ ^ 2) ^ 2 * ‖_‖ + (1 - ‖z‖ ^ 2) ^ 2 * ‖_‖ + (1 - ‖z‖ ^ 2) ^ 2 * ‖_‖ := by
        ring
    _ ≤ 2 * (α ^ 2 - 1) + 2 * (α - 1) + 3 / 2 := add_le_add (add_le_add hterm1 hterm2) hterm3

/-- Upper bound $\sigma_H(\mathbb{D}) \le 3 / 2$ for the harmonic inner radius of the open unit
disc `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicInnerRadius_ball_zero_one_le_three_halves :
    Complex.harmonicInnerRadius (ball (0 : ℂ) 1) ≤ ENNReal.ofReal (3 / 2) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  let q : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  have hq_real : (q : ℝ) = 3 / 2 := rfl
  have hq_eq : ENNReal.ofReal (3 / 2) = (q : ℝ≥0∞) := by
    rw [← hq_real, ENNReal.ofReal_coe_nnreal]
  have hr_real_gt : (3 / 2 : ℝ) < (r : ℝ) := by
    rw [hq_eq, ENNReal.coe_lt_coe] at hr_gt
    exact NNReal.coe_lt_coe.mpr hr_gt
  set ε : ℝ := (r : ℝ) - 3 / 2 with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; linarith
  set α : ℝ := 1 + min 1 (ε / 8) with hα_def
  have hα_gt : 1 < α := by
    have hmin_pos : 0 < min (1 : ℝ) (ε / 8) := lt_min one_pos (by linarith)
    rw [hα_def]
    linarith
  have hα_le_two : α ≤ 2 := by rw [hα_def]; linarith [min_le_left (1 : ℝ) (ε / 8)]
  have hα_sub_le : α - 1 ≤ ε / 8 := by rw [hα_def]; linarith [min_le_right (1 : ℝ) (ε / 8)]
  have hbound : 2 * (α ^ 2 - 1) + 2 * (α - 1) + 3 / 2 ≤ (r : ℝ) := by
    have hfac : 2 * (α ^ 2 - 1) + 2 * (α - 1) = 2 * (α - 1) * (α + 2) := by ring
    have hle : 2 * (α - 1) * (α + 2) ≤ 2 * (ε / 8) * 4 := by
      nlinarith [show 0 ≤ α - 1 by linarith]
    linarith [hε_def]
  have hS : Complex.harmonicSchwarzianNorm (exampleF α) (ball (0 : ℂ) 1) <
      Complex.harmonicInnerRadius (ball (0 : ℂ) 1) := by
    calc Complex.harmonicSchwarzianNorm (exampleF α) (ball (0 : ℂ) 1)
        ≤ ENNReal.ofReal (2 * (α ^ 2 - 1) + 2 * (α - 1) + 3 / 2) :=
          harmonicSchwarzianNorm_exampleF_le hα_gt.le
      _ ≤ ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_le_ofReal hbound
      _ = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ < Complex.harmonicInnerRadius (ball (0 : ℂ) 1) := hr_lt
  exact not_injOn_exampleF hα_gt
    (Complex.injOn_of_harmonicSchwarzianNorm_lt (harmonicOnNhd_exampleF α)
      (isLocallyUnivalentOn_exampleF (by linarith)) hS)

/-- Upper bound $\sigma_H(\mathbb{D}) \le 3 / 2$ for the embedded unit disc
`((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1`. -/
theorem sphericalHarmonicInnerRadius_ball_le_three_halves :
    sphericalHarmonicInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ≤
      ENNReal.ofReal (3 / 2) := by
  rw [sphericalHarmonicInnerRadius_coe_image Complex.isHyperbolicDomain_ball_zero_one]
  exact harmonicInnerRadius_ball_zero_one_le_three_halves

/-- **Harmonic analogue of Lehtinen's theorem**: for every spherical domain `Ω ⊆ OnePoint ℂ`
omitting a nonempty open set,
$\sigma_H(\Omega) \le \sigma_H(\mathbb{D}) \le 3/2$. -/
theorem theorem_main {Ω : Set (OnePoint ℂ)} (hΩ : IsSphericalDomain Ω) (homits : OmitsOpenSet Ω) :
    sphericalHarmonicInnerRadius Ω ≤
        sphericalHarmonicInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ∧
      sphericalHarmonicInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ≤
        ENNReal.ofReal (3 / 2) :=
  ⟨sphericalHarmonicInnerRadius_le_ball hΩ homits,
    sphericalHarmonicInnerRadius_ball_le_three_halves⟩

/-- Non-vacuity witness for `theorem_main`: the embedded open unit disc
`((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1` is a spherical domain omitting the nonempty
open set `((↑) : ℂ → OnePoint ℂ) '' Metric.ball (2 : ℂ) (1 / 2)`, and satisfies the conclusion.
-/
theorem sphericalHarmonicInnerRadius_ball_joint_witness :
    IsSphericalDomain (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ∧
      OmitsOpenSet (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ∧
      sphericalHarmonicInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ≤
        ENNReal.ofReal (3 / 2) := by
  have hΩ : IsSphericalDomain (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) :=
    isSphericalDomain_coe_image isOpen_ball
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
  have homits : OmitsOpenSet (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
    rw [omitsOpenSet_iff]
    refine ⟨((↑) : ℂ → OnePoint ℂ) '' ball (2 : ℂ) (1 / 2),
      OnePoint.isOpen_image_coe.mpr isOpen_ball,
      ⟨(2 : ℂ), 2, mem_ball_self (by norm_num), rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have hwz : w = z := OnePoint.coe_eq_coe.mp hzw
    rw [hwz] at hw
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : ‖z - 2‖ < 1 / 2 := mem_ball_iff_norm.mp hw
    have htri : ‖(2 : ℂ)‖ - ‖z‖ ≤ ‖2 - z‖ := norm_sub_norm_le 2 z
    rw [norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    linarith
  exact ⟨hΩ, homits, (theorem_main hΩ homits).2⟩

end Theorem1

end Papers.arxiv_2604_00269
