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

import Papers.arxiv_2604_00269.HarmonicOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Conformal.Schwarzian

/-!
# Harmonic Möbius Mappings and Affine Hyperbolic Derivative Law (`arXiv:2604.00269v2`)

This module formalizes the harmonic Möbius mapping properties (`harmonicMobius a b c d μ = M +
μ \overline{M}`) and joint non-vacuity witness for `theorem_harmonicOrder_univalence`, together
with the Möbius-affine hyperbolic derivative transformation law at line 283 of Section 4 of
I. Efraimidis and R. Hernández, *"Harmonic mappings, univalence criteria and a theorem of
Lehtinen"* (`arXiv:2604.00269v2`, `Efraimidis,Hernandez_-_revised_manuscript.tex`). All results
hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_00269.harmonicMobius_harmonicOnNhd`,
  `Papers.arxiv_2604_00269.harmonicMobius_isSensePreservingOn`,
  `Papers.arxiv_2604_00269.harmonicMobius_harmonicDilatation_eq`,
  `Papers.arxiv_2604_00269.harmonicMobius_hyperbolicDeriv_eq_zero`,
  `Papers.arxiv_2604_00269.harmonicMobius_harmonicSchwarzian_eq_zero`,
  `Papers.arxiv_2604_00269.harmonicMobius_satisfies_thm2`,
  `Papers.arxiv_2604_00269.harmonicMobius_injOn`,
  `Papers.arxiv_2604_00269.harmonicMobius_joint_witness`: harmonicity, sense-preservation,
  constant dilatation $\overline{\mu}$, vanishing hyperbolic derivative and harmonic Schwarzian,
  univalence on `Metric.ball (0 : ℂ) 1`, and non-conformal non-affine joint witness for
  `theorem_harmonicOrder_univalence`.
* `Papers.arxiv_2604_00269.hyperbolicDeriv_moebius_affine_post`,
  `Papers.arxiv_2604_00269.norm_hyperbolicDeriv_moebius_affine_post`: exact transformation law
  $\omega_F^*(z) = \frac{1 + \overline{a \omega(z)}}{1 + a \omega(z)} \omega^*(z)$ under
  affine postcomposition $F = f + a \overline{f}$ and modulus invariance
  $|\omega_F^*(z)| = |\omega^*(z)|$.

## Source correspondence

* `Efraimidis,Hernandez_-_revised_manuscript.tex`, Section 4:
  * L283 (proof of Theorem 2): `hyperbolicDeriv_moebius_affine_post`,
    `norm_hyperbolicDeriv_moebius_affine_post`.
  * L312 (remark on harmonic Möbius transformations): `harmonicMobius_harmonicOnNhd`,
    `harmonicMobius_isSensePreservingOn`, `harmonicMobius_harmonicDilatation_eq`,
    `harmonicMobius_hyperbolicDeriv_eq_zero`, `harmonicMobius_harmonicSchwarzian_eq_zero`,
    `harmonicMobius_satisfies_thm2`, `harmonicMobius_injOn`, `harmonicMobius_joint_witness`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

/-! ### Section 4.4: Harmonic Möbius mappings and joint witness -/

section HarmonicMobiusRemark

private lemma mobius_differentiableOn {a b c d : ℂ}
    (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ (a * z + b) / (c * z + d)) (ball (0 : ℂ) 1) := fun z hz ↦
  ((((differentiableAt_const a).mul differentiableAt_id).add (differentiableAt_const b)).div
    (((differentiableAt_const c).mul differentiableAt_id).add (differentiableAt_const d))
    (hden z hz)).differentiableWithinAt

private lemma hasDerivAt_mobius {a b c d z : ℂ} (hz : c * z + d ≠ 0) :
    HasDerivAt (fun w ↦ (a * w + b) / (c * w + d)) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have hnum : HasDerivAt (fun w ↦ a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  have hden : HasDerivAt (fun w ↦ c * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  convert hnum.div hden hz using 1
  ring

private lemma deriv_mobius_ne_zero {a b c d z : ℂ} (hD : a * d - b * c ≠ 0) (hz : c * z + d ≠ 0) :
    deriv (fun w ↦ (a * w + b) / (c * w + d)) z ≠ 0 := by
  rw [(hasDerivAt_mobius hz).deriv]
  exact div_ne_zero hD (pow_ne_zero 2 hz)

private lemma harmonicMobius_eq_add_conj (a b c d μ : ℂ) :
    harmonicMobius a b c d μ =
      fun z ↦ (a * z + b) / (c * z + d) + conj (conj μ * ((a * z + b) / (c * z + d))) := by
  ext z
  simp only [harmonicMobius_apply, map_mul, conj_conj]

/-- Every pole-free harmonic Möbius map `harmonicMobius a b c d μ` is harmonic on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicMobius_harmonicOnNhd (a b c d μ : ℂ)
    (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0) :
    HarmonicOnNhd (harmonicMobius a b c d μ) (ball (0 : ℂ) 1) := by
  have hm_an : AnalyticOnNhd ℂ (fun z ↦ (a * z + b) / (c * z + d)) (ball (0 : ℂ) 1) :=
    (mobius_differentiableOn hden).analyticOnNhd isOpen_ball
  rw [harmonicMobius_eq_add_conj]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hm_an (analyticOnNhd_const.mul hm_an)

/-- When `a * d - b * c ≠ 0`, `c * z + d ≠ 0` on `Metric.ball 0 1`, and `‖μ‖ < 1`,
`harmonicMobius a b c d μ` is sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicMobius_isSensePreservingOn {a b c d μ : ℂ}
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0) (hμ : ‖μ‖ < 1) :
    Complex.IsSensePreservingOn (harmonicMobius a b c d μ) (ball (0 : ℂ) 1) := by
  let m : ℂ → ℂ := fun z ↦ (a * z + b) / (c * z + d)
  have hm_an : AnalyticOnNhd ℂ m (ball (0 : ℂ) 1) :=
    (mobius_differentiableOn hden).analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj μ * m z) (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul hm_an
  rw [harmonicMobius_eq_add_conj,
    Complex.isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hm_an z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt)]
  intro z hz
  have hd_mul : deriv (fun w ↦ conj μ * m w) z = conj μ * deriv m z :=
    ((hm_an z hz).differentiableAt.hasDerivAt.const_mul (conj μ)).deriv
  have hpos : 0 < ‖deriv m z‖ := norm_pos_iff.mpr (deriv_mobius_ne_zero hD (hden z hz))
  rw [hd_mul, norm_mul, norm_conj]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hμ hpos

/-- The holomorphic dilatation of `harmonicMobius a b c d μ` equals the constant `conj μ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicMobius_harmonicDilatation_eq {a b c d : ℂ} (μ : ℂ)
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicDilatation (harmonicMobius a b c d μ) z = conj μ := by
  let m : ℂ → ℂ := fun w ↦ (a * w + b) / (c * w + d)
  have hm_at : DifferentiableAt ℂ m z := (hasDerivAt_mobius (hden z hz)).differentiableAt
  have hg_at : DifferentiableAt ℂ (fun w ↦ conj μ * m w) z := hm_at.const_mul (conj μ)
  have hdm : deriv m z ≠ 0 := deriv_mobius_ne_zero hD (hden z hz)
  have hdg : deriv (fun w ↦ conj μ * m w) z = conj μ * deriv m z :=
    (hm_at.hasDerivAt.const_mul (conj μ)).deriv
  rw [harmonicMobius_eq_add_conj, Complex.harmonicDilatation_add_conj hm_at hg_at, hdg]
  exact mul_div_cancel_right₀ (conj μ) hdm

/-- The hyperbolic derivative `ω^*` of the dilatation of `harmonicMobius a b c d μ` vanishes
identically on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicMobius_hyperbolicDeriv_eq_zero {a b c d : ℂ} (μ : ℂ)
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hyperbolicDeriv (Complex.harmonicDilatation (harmonicMobius a b c d μ)) z = 0 := by
  have hev : Complex.harmonicDilatation (harmonicMobius a b c d μ) =ᶠ[𝓝 z] fun _ ↦ conj μ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact harmonicMobius_harmonicDilatation_eq μ hD hden hw
  rw [hyperbolicDeriv_apply, hev.deriv_eq, deriv_const, mul_zero, zero_div]

/-- The harmonic Schwarzian `Complex.harmonicSchwarzian` of `harmonicMobius a b c d μ` vanishes
identically on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicMobius_harmonicSchwarzian_eq_zero {a b c d μ : ℂ}
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0) (hμ : ‖μ‖ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicSchwarzian (harmonicMobius a b c d μ) z = 0 := by
  let m : ℂ → ℂ := fun w ↦ (a * w + b) / (c * w + d)
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) := mobius_differentiableOn hden
  have hS_m : Complex.harmonicSchwarzian m z = 0 := by
    rw [Complex.harmonicSchwarzian_of_differentiableOn isOpen_ball hm_diff hz
      (deriv_mobius_ne_zero hD (hden z hz))]
    have hsm := TauCeti.schwarzian_moebius (f := fun w : ℂ ↦ w) hD analyticAt_id
      (by simpa using hden z hz)
    simpa using hsm.trans (by simpa using TauCeti.schwarzian_affine 1 0 z)
  have heq : harmonicMobius a b c d μ = fun w ↦ m w + μ * conj (m w) := by
    ext w
    rw [harmonicMobius_apply]
  rw [heq, Complex.harmonicSchwarzian_add_const_mul_conj hμ.ne, hS_m]

/-- Every nondegenerate harmonic Möbius map `harmonicMobius a b c d μ` (`‖μ‖ < 1`) satisfies the
inequality of `theorem_harmonicOrder_univalence` with equality `0 ≤ 0`. -/
theorem harmonicMobius_satisfies_thm2 {a b c d μ : ℂ}
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0) (hμ : ‖μ‖ < 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian (harmonicMobius a b c d μ) z‖ +
        2 * ‖hyperbolicDeriv (Complex.harmonicDilatation (harmonicMobius a b c d μ)) z *
          harmonicOrder (harmonicMobius a b c d μ) z‖ ≤
      (1 / 2 : ℝ) *
        ‖hyperbolicDeriv (Complex.harmonicDilatation (harmonicMobius a b c d μ)) z‖ ^ 2 := by
  intro z hz
  rw [harmonicMobius_harmonicSchwarzian_eq_zero hD hden hμ hz,
    harmonicMobius_hyperbolicDeriv_eq_zero μ hD hden hz]
  norm_num

/-- Every nondegenerate harmonic Möbius map `harmonicMobius a b c d μ` (`‖μ‖ < 1`) is injective
on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicMobius_injOn {a b c d μ : ℂ}
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ ball (0 : ℂ) 1, c * z + d ≠ 0) (hμ : ‖μ‖ < 1) :
    InjOn (harmonicMobius a b c d μ) (ball (0 : ℂ) 1) :=
  theorem_harmonicOrder_univalence (harmonicMobius_harmonicOnNhd a b c d μ hden)
    (harmonicMobius_isSensePreservingOn hD hden hμ)
    (harmonicMobius_satisfies_thm2 hD hden hμ)

/-- Joint non-vacuity and non-affineness witness for `theorem_harmonicOrder_univalence`:
`f₀ z = 1 / (z + 2) + (1 / 2) * conj (1 / (z + 2))` (`harmonicMobius 0 1 1 2 (1 / 2)`) satisfies
all hypotheses of `theorem_harmonicOrder_univalence`, is injective on `Metric.ball (0 : ℂ) 1`, is
non-conformal (`harmonicDilatation f₀ 0 = 1 / 2 ≠ 0`), and is non-affine
(`harmonicPreSchwarzian f₀ 0 = -1 ≠ 0`). -/
theorem harmonicMobius_joint_witness :
    let f₀ : ℂ → ℂ := harmonicMobius 0 1 1 2 (1 / 2)
    HarmonicOnNhd f₀ (ball (0 : ℂ) 1) ∧
      Complex.IsSensePreservingOn f₀ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian f₀ z‖ +
          2 * ‖hyperbolicDeriv (Complex.harmonicDilatation f₀) z * harmonicOrder f₀ z‖ ≤
        (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation f₀) z‖ ^ 2) ∧
      InjOn f₀ (ball (0 : ℂ) 1) ∧
      Complex.harmonicDilatation f₀ 0 = 1 / 2 ∧
      Complex.harmonicPreSchwarzian f₀ 0 = -1 := by
  intro f₀
  have hD : (0 : ℂ) * 2 - 1 * 1 ≠ 0 := by norm_num
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) * z + 2 ≠ 0 := by
    intro z hz h0
    have hz_eq : z = -2 := by linear_combination h0
    have hlt := mem_ball_zero_iff.mp hz
    rw [hz_eq, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hlt
    linarith
  have hμ : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdil0 : Complex.harmonicDilatation f₀ 0 = 1 / 2 := by
    have h := harmonicMobius_harmonicDilatation_eq (1 / 2 : ℂ) hD hden h0
    have hconj : conj (1 / 2 : ℂ) = 1 / 2 := by
      simp only [one_div, map_inv₀, map_ofNat]
    exact h.trans hconj
  have hpre0 : Complex.harmonicPreSchwarzian f₀ 0 = -1 := by
    let m : ℂ → ℂ := fun w ↦ ((0 : ℂ) * w + 1) / (1 * w + 2)
    have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) := mobius_differentiableOn hden
    have heq : f₀ = fun w ↦ m w + (1 / 2 : ℂ) * conj (m w) := by
      ext w
      exact harmonicMobius_apply 0 1 1 2 (1 / 2) w
    have hP_aff : Complex.harmonicPreSchwarzian f₀ 0 = Complex.harmonicPreSchwarzian m 0 := by
      rw [heq]
      exact Complex.harmonicPreSchwarzian_add_const_mul_conj hμ.ne m 0
    have hdm_ne : deriv m 0 ≠ 0 := deriv_mobius_ne_zero hD (hden 0 h0)
    have hdm_ev : deriv m =ᶠ[𝓝 (0 : ℂ)] fun w ↦ -((w + 2) ^ 2)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds h0] with w hw
      have hd := (hasDerivAt_mobius (a := (0 : ℂ)) (b := 1) (c := 1) (d := 2) (hden w hw)).deriv
      convert hd using 1
      simp only [zero_mul, one_mul, zero_sub, neg_div, one_div]
    have hd2m0 : deriv (deriv m) 0 = 1 / 4 := by
      rw [hdm_ev.deriv_eq]
      have hadd : HasDerivAt (fun w : ℂ ↦ w + 2) 1 0 :=
        (hasDerivAt_id (0 : ℂ)).add_const 2
      have hlin : HasDerivAt (fun w : ℂ ↦ (w + 2) ^ 2) (2 * (0 + 2)) 0 := by
        rw [show (2 : ℂ) * (0 + 2) = (2 : ℕ) * ((0 : ℂ) + 2) ^ (2 - 1) * 1 by norm_num]
        exact hadd.fun_pow 2
      have hinv := (hlin.fun_inv (by norm_num : (0 + 2 : ℂ) ^ 2 ≠ 0)).fun_neg
      rw [hinv.deriv]
      norm_num
    have hdm0 : deriv m 0 = -(1 / 4) := by
      rw [hdm_ev.eq_of_nhds]
      norm_num
    rw [hP_aff, Complex.harmonicPreSchwarzian_of_differentiableOn isOpen_ball hm_diff h0 hdm_ne,
      logDeriv_apply, hd2m0, hdm0]
    norm_num
  exact ⟨harmonicMobius_harmonicOnNhd 0 1 1 2 (1 / 2) hden,
    harmonicMobius_isSensePreservingOn hD hden hμ,
    harmonicMobius_satisfies_thm2 hD hden hμ,
    harmonicMobius_injOn hD hden hμ,
    hdil0, hpre0⟩

end HarmonicMobiusRemark

/-! ### Affine Hyperbolic Derivative Transformation (`L283`) -/

section HyperbolicDerivMoebiusPost

private lemma one_add_mul_ne_zero_of_norm_lt_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 + a * w ≠ 0 := by
  intro h0
  have hmul : a * w = -1 := by linear_combination h0
  have hnorm : ‖a * w‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg w]
  rw [hmul, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Exact hyperbolic derivative transformation under the Möbius postcomposition
`ω_F(w) = (ω(w) + conj a) / (1 + a * ω(w))` induced by `F = f + a * conj f`:
`ω_F^*(z) = ((1 + conj a * conj (ω z)) / (1 + a * ω z)) * ω^*(z)` (matching `L283` of
`Efraimidis,Hernandez_-_revised_manuscript.tex`). -/
theorem hyperbolicDeriv_moebius_affine_post {ω : ℂ → ℂ} {a z : ℂ}
    (ha : ‖a‖ < 1) (hωz : ‖ω z‖ < 1) (hω : DifferentiableAt ℂ ω z) :
    hyperbolicDeriv (fun w ↦ (ω w + conj a) / (1 + a * ω w)) z =
      ((1 + conj a * conj (ω z)) / (1 + a * ω z)) * hyperbolicDeriv ω z := by
  have hden_ne : 1 + a * ω z ≠ 0 := one_add_mul_ne_zero_of_norm_lt_one ha hωz
  have hconj_den_ne : 1 + conj a * conj (ω z) ≠ 0 := by
    have hconj : conj (1 + a * ω z) = 1 + conj a * conj (ω z) := by simp [map_add, map_mul]
    exact hconj ▸ (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
  have h1a : (1 - ‖a‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg a]
  have h1ω : (1 - ‖ω z‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg (ω z)]
  have h1a_c : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a
  have h1ω_c : ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ω
  have hden_d : HasDerivAt (fun w ↦ 1 + a * ω w) (a * deriv ω z) z :=
    (hω.hasDerivAt.const_mul a).const_add (1 : ℂ)
  have hq_d : HasDerivAt (fun w ↦ (ω w + conj a) / (1 + a * ω w))
      ((deriv ω z * (1 + a * ω z) - (ω z + conj a) * (a * deriv ω z)) / (1 + a * ω z) ^ 2)
      z := (hω.hasDerivAt.add_const (conj a)).div hden_d hden_ne
  have ha_c : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hω_c : ω z * conj (ω z) = ((‖ω z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hderiv_eq :
      deriv (fun w ↦ (ω w + conj a) / (1 + a * ω w)) z =
        ((1 - (‖a‖ ^ 2 : ℂ)) * deriv ω z) / (1 + a * ω z) ^ 2 := by
    rw [hq_d.deriv]
    calc
      (deriv ω z * (1 + a * ω z) - (ω z + conj a) * (a * deriv ω z)) / (1 + a * ω z) ^ 2
          = ((1 - a * conj a) * deriv ω z) / (1 + a * ω z) ^ 2 := by ring
      _ = ((1 - (‖a‖ ^ 2 : ℂ)) * deriv ω z) / (1 + a * ω z) ^ 2 := by
          rw [ha_c]; push_cast; rfl
  have hnorm_sq_id :
      ((1 - ‖(ω z + conj a) / (1 + a * ω z)‖ ^ 2 : ℝ) : ℂ) =
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) /
          ((1 + a * ω z) * (1 + conj a * conj (ω z))) := by
    have h1 : ((‖ω z + conj a‖ ^ 2 : ℝ) : ℂ) = (ω z + conj a) * (conj (ω z) + a) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, Complex.conj_conj]
    have h2 : ((‖1 + a * ω z‖ ^ 2 : ℝ) : ℂ) = (1 + a * ω z) * (1 + conj a * conj (ω z)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_one, map_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_one, norm_div, div_pow, Complex.ofReal_div, h1, h2,
      one_sub_div (mul_ne_zero hden_ne hconj_den_ne)]
    congr 1
    calc
      (1 + a * ω z) * (1 + conj a * conj (ω z)) - (ω z + conj a) * (conj (ω z) + a)
          = (1 - a * conj a) * (1 - ω z * conj (ω z)) := by ring
      _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) := by
          rw [ha_c, hω_c]; push_cast; rfl
  rw [hyperbolicDeriv_apply, hyperbolicDeriv_apply, hderiv_eq, hnorm_sq_id]
  field_simp [hden_ne, hconj_den_ne, h1a_c, h1ω_c]
  push_cast; ring

/-- Modulus invariance of the hyperbolic derivative under affine postcomposition:
`‖hyperbolicDeriv ω_F z‖ = ‖hyperbolicDeriv ω z‖` (`L283–L285` of
`Efraimidis,Hernandez_-_revised_manuscript.tex`). -/
theorem norm_hyperbolicDeriv_moebius_affine_post {ω : ℂ → ℂ} {a z : ℂ}
    (ha : ‖a‖ < 1) (hωz : ‖ω z‖ < 1) (hω : DifferentiableAt ℂ ω z) :
    ‖hyperbolicDeriv (fun w ↦ (ω w + conj a) / (1 + a * ω w)) z‖ = ‖hyperbolicDeriv ω z‖ := by
  rw [hyperbolicDeriv_moebius_affine_post ha hωz hω, norm_mul, norm_div]
  have hden_ne : 1 + a * ω z ≠ 0 := one_add_mul_ne_zero_of_norm_lt_one ha hωz
  have hconj : 1 + conj a * conj (ω z) = conj (1 + a * ω z) := by simp [map_add, map_mul]
  rw [hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne), one_mul]

end HyperbolicDerivMoebiusPost

end Papers.arxiv_2604_00269
