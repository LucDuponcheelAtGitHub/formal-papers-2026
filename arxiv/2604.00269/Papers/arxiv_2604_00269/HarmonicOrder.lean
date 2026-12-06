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

import PaperLib.Analysis.Complex.UnivalentDistortion.Nehari
import Papers.arxiv_2604_00269.ExampleFamily
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Hyperbolic Derivative and Harmonic Order Univalence Criterion

This module formalizes Section 4 of I. Efraimidis and R. Hernández, *"Harmonic mappings,
univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`), establishing the
second-order Schwarz–Pick bound for the hyperbolic derivative $\omega^*$ and the harmonic-order
univalence criterion on the unit disc `Metric.ball (0 : ℂ) 1` via Nehari's criterion and Hurwitz's
theorem. All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_00269.lemma_hyperbolicDeriv_second_bound`: second-order Schwarz–Pick bound
  on `hyperbolicDeriv ω` and `iteratedDeriv 2 ω` for holomorphic self-maps of `Metric.ball 0 1`.
* `Papers.arxiv_2604_00269.harmonicOrder_add_conj_schwarzian_identity`: decomposed Schwarzian
  identity expressing $(1 - |z|^2)^2 S h(z)$ in terms of $S_f$, $\omega^*$, and $A_f$.
* `Papers.arxiv_2604_00269.harmonicOnNhd_add_const_mul_conj`,
  `Papers.arxiv_2604_00269.isSensePreservingOn_add_const_mul_conj`,
  `Papers.arxiv_2604_00269.harmonicDilatation_add_const_mul_conj_eqOn`,
  `Papers.arxiv_2604_00269.harmonicDilatation_add_const_mul_conj_eventuallyEq`,
  `Papers.arxiv_2604_00269.hyperbolicDeriv_harmonicDilatation_add_const_mul_conj`,
  `Papers.arxiv_2604_00269.norm_hyperbolicDeriv_harmonicDilatation_add_const_mul_conj`: affine
  postcomposition formulas for `f + a * conj f` (`a ∈ Metric.ball 0 1`).
* `Papers.arxiv_2604_00269.theorem_harmonicOrder_univalence`,
  `Papers.arxiv_2604_00269.theorem_harmonicOrder_univalence_of_isLocallyUnivalentOn`,
  `Papers.arxiv_2604_00269.theorem_harmonicOrder_univalence_add_conj`: harmonic-order
  univalence criterion on `Metric.ball (0 : ℂ) 1` (sense-preserving, literal locally univalent,
  and `h + conj g` forms).

## Source correspondence

* Section 4 (Lemma 1, L259–271): `lemma_hyperbolicDeriv_second_bound`.
* Section 4 (L280–308): `harmonicOrder_add_conj_schwarzian_identity`,
  `hyperbolicDeriv_harmonicDilatation_add_const_mul_conj`,
  `norm_hyperbolicDeriv_harmonicDilatation_add_const_mul_conj`.
* Section 4 (Theorem 2, L273–309): `theorem_harmonicOrder_univalence`,
  `theorem_harmonicOrder_univalence_of_isLocallyUnivalentOn`,
  `theorem_harmonicOrder_univalence_add_conj`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

/-! ### Section 4.1: Second-order Schwarz–Pick bound for the hyperbolic derivative -/

section HyperbolicDerivSecondBound

private lemma ofReal_one_sub_norm_sq_eq_one_sub_conj_mul (w : ℂ) :
    ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = 1 - conj w * w := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.conj_mul']

private lemma one_sub_norm_sq_pos_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖w‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]

private lemma ofReal_one_sub_norm_sq_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos_of_mem_ball hw).ne'

private lemma hasDerivAt_schwarzPickConjugate_on_ball {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hmaps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    let φ : ℂ → ℂ := fun ξ ↦ (ξ - (-a)) / (1 - conj (-a) * ξ)
    let ra : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)
    let rb : ℂ := ((1 - ‖ω a‖ ^ 2 : ℝ) : ℂ)
    HasDerivAt (TauCeti.schwarzPickConjugate ω a)
      (ra * rb * deriv ω (φ w) /
        ((1 + conj a * w) ^ 2 * (1 - conj (ω a) * ω (φ w)) ^ 2)) w := by
  intro φ ra rb
  have hna : -a ∈ ball (0 : ℂ) 1 := by simpa using ha
  have hba : ω a ∈ ball (0 : ℂ) 1 := hmaps ha
  have hden₁ : 1 - conj (-a) * w ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw hna
  have hφw : φ w ∈ ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hna) hw
  have hωφw : ω (φ w) ∈ ball (0 : ℂ) 1 := hmaps hφw
  have hden₂ : 1 - conj (ω a) * ω (φ w) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hωφw hba
  have hφ_deriv := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-a) w hden₁
  have hm_deriv := TauCeti.hasDerivAt_unitDiscMoebiusFormula (ω a) (ω (φ w)) hden₂
  have hω_deriv : HasDerivAt ω (deriv ω (φ w)) (φ w) :=
    (hω.differentiableAt (isOpen_ball.mem_nhds hφw)).hasDerivAt
  have hcomp : HasDerivAt (TauCeti.schwarzPickConjugate ω a)
      (((1 - conj (ω a) * ω a) / (1 - conj (ω a) * ω (φ w)) ^ 2) *
        (deriv ω (φ w) * ((1 - conj (-a) * (-a)) / (1 - conj (-a) * w) ^ 2))) w := by
    rw [TauCeti.schwarzPickConjugate_def]
    exact hm_deriv.comp w (hω_deriv.comp w hφ_deriv)
  have hra : 1 - conj (-a) * (-a) = ra := by
    rw [map_neg, neg_mul_neg]
    exact (ofReal_one_sub_norm_sq_eq_one_sub_conj_mul a).symm
  have hrb : 1 - conj (ω a) * ω a = rb :=
    (ofReal_one_sub_norm_sq_eq_one_sub_conj_mul (ω a)).symm
  have hden₁_eq : 1 - conj (-a) * w = 1 + conj a * w := by
    rw [map_neg, neg_mul, sub_neg_eq_add]
  convert hcomp using 1
  rw [hra, hrb, hden₁_eq, mul_div_assoc', div_mul_div_comm]
  ring

private lemma deriv_schwarzPickConjugate_zero_eq {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hmaps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    deriv (TauCeti.schwarzPickConjugate ω a) 0 = hyperbolicDeriv ω a := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := (hasDerivAt_schwarzPickConjugate_on_ball hω hmaps ha h0).deriv
  dsimp only at hd
  have hφ0 : (0 - (-a)) / (1 - conj (-a) * 0) = a := by simp
  have hrb_ne : ((1 - ‖ω a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_one_sub_norm_sq_ne_zero (hmaps ha)
  have hden₂ : 1 - conj (ω a) * ω a = ((1 - ‖ω a‖ ^ 2 : ℝ) : ℂ) :=
    (ofReal_one_sub_norm_sq_eq_one_sub_conj_mul (ω a)).symm
  rw [hd, hφ0, mul_zero, add_zero, one_pow, one_mul, hden₂, hyperbolicDeriv_apply]
  field_simp [hrb_ne]

private lemma iteratedDeriv_two_schwarzPickConjugate_zero_eq {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hmaps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (TauCeti.schwarzPickConjugate ω a) 0 / 2 =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 ω a /
          (2 * ((1 - ‖ω a‖ ^ 2 : ℝ) : ℂ)) -
        conj a * hyperbolicDeriv ω a + conj (ω a) * hyperbolicDeriv ω a ^ 2 := by
  let b : ℂ := ω a
  let ra : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)
  let rb : ℂ := ((1 - ‖b‖ ^ 2 : ℝ) : ℂ)
  let φ : ℂ → ℂ := fun ξ ↦ (ξ - (-a)) / (1 - conj (-a) * ξ)
  let num : ℂ → ℂ := fun w ↦ ra * rb * deriv ω (φ w)
  let den₁ : ℂ → ℂ := fun w ↦ (1 + conj a * w) ^ 2
  let den₂ : ℂ → ℂ := fun w ↦ (1 - conj b * ω (φ w)) ^ 2
  let den : ℂ → ℂ := fun w ↦ den₁ w * den₂ w
  have hba : b ∈ ball (0 : ℂ) 1 := hmaps ha
  have hrb_ne : rb ≠ 0 := ofReal_one_sub_norm_sq_ne_zero hba
  have hω_an : AnalyticOnNhd ℂ ω (ball (0 : ℂ) 1) := hω.analyticOnNhd isOpen_ball
  have hφ0 : φ 0 = a := by simp [φ]
  have hφ_at : HasDerivAt φ ra 0 := by
    have h0 := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-a) 0 (by simp)
    have hval : (1 - conj (-a) * (-a)) / (1 - conj (-a) * 0) ^ 2 = ra := by
      rw [mul_zero, sub_zero, one_pow, div_one, map_neg, neg_mul_neg]
      exact (ofReal_one_sub_norm_sq_eq_one_sub_conj_mul a).symm
    rwa [hval] at h0
  have hdω_at : HasDerivAt (deriv ω) (iteratedDeriv 2 ω a) (φ 0) := by
    rw [hφ0, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hω_an a ha).deriv.differentiableAt.hasDerivAt
  have hnum_at : HasDerivAt num (ra * rb * (iteratedDeriv 2 ω a * ra)) 0 :=
    (hdω_at.comp 0 hφ_at).const_mul (ra * rb)
  have hden₁_at : HasDerivAt den₁ (2 * conj a) 0 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + conj a * w) (conj a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj a)).const_add (1 : ℂ)
    convert hlin.fun_pow 2 using 1
    simp
  have hωφ_at : HasDerivAt (fun w ↦ ω (φ w)) (deriv ω a * ra) 0 := by
    have hω_at : HasDerivAt ω (deriv ω a) (φ 0) := by
      rw [hφ0]
      exact (hω.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
    exact hω_at.comp 0 hφ_at
  have hden₂_at : HasDerivAt den₂ (-(2 * rb * conj b * deriv ω a * ra)) 0 := by
    have hlin : HasDerivAt (fun w ↦ 1 - conj b * ω (φ w)) (-(conj b * (deriv ω a * ra))) 0 := by
      convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hωφ_at.const_mul (conj b)) using 1
      ring
    have hpow := hlin.fun_pow 2
    have h1b : 1 - conj b * ω (φ 0) = rb := by
      rw [hφ0]
      exact (ofReal_one_sub_norm_sq_eq_one_sub_conj_mul b).symm
    convert hpow using 1
    rw [h1b]
    ring
  have hden_at : HasDerivAt den
      (2 * conj a * den₂ 0 + den₁ 0 * (-(2 * rb * conj b * deriv ω a * ra))) 0 :=
    hden₁_at.mul hden₂_at
  have hden₁0 : den₁ 0 = 1 := by simp [den₁]
  have hden₂0 : den₂ 0 = rb ^ 2 := by
    simp only [den₂, hφ0]
    rw [← ofReal_one_sub_norm_sq_eq_one_sub_conj_mul b]
  have hden0 : den 0 = rb ^ 2 := by simp [den, hden₁0, hden₂0]
  have hden0_ne : den 0 ≠ 0 := by rw [hden0]; exact pow_ne_zero 2 hrb_ne
  have hquot_at := hnum_at.fun_div hden_at hden0_ne
  have hev : deriv (TauCeti.schwarzPickConjugate ω a) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ num w / den w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    exact (hasDerivAt_schwarzPickConjugate_on_ball hω hmaps ha hw).deriv
  have hd2 : iteratedDeriv 2 (TauCeti.schwarzPickConjugate ω a) 0 =
      ((ra * rb * (iteratedDeriv 2 ω a * ra)) * den 0 -
        num 0 * (2 * conj a * den₂ 0 + den₁ 0 * (-(2 * rb * conj b * deriv ω a * ra)))) /
        den 0 ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hquot_at.deriv]
  rw [hd2, hden0, hden₁0, hden₂0]
  have hnum0 : num 0 = ra * rb * deriv ω a := by simp [num, hφ0]
  rw [hnum0, hyperbolicDeriv_apply]
  change _ = ra ^ 2 * iteratedDeriv 2 ω a / (2 * rb) -
    conj a * (ra * deriv ω a / rb) + conj b * (ra * deriv ω a / rb) ^ 2
  field_simp [hrb_ne]
  ring

/-- **Second-order Schwarz–Pick bound** (Lemma 1, Section 4): for any holomorphic self-map
`ω` of the unit disc `Metric.ball (0 : ℂ) 1` and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖(1 - ‖z‖^2)^2 * iteratedDeriv 2 ω z / (2 * (1 - ‖ω z‖^2)) - conj z * ω^* z +`
`conj (ω z) * (ω^* z)^2‖ ≤ 1 - ‖ω^* z‖^2`. -/
theorem lemma_hyperbolicDeriv_second_bound {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hmaps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 ω z /
        (2 * ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ)) -
      conj z * hyperbolicDeriv ω z + conj (ω z) * hyperbolicDeriv ω z ^ 2‖ ≤
    1 - ‖hyperbolicDeriv ω z‖ ^ 2 := by
  let g : ℂ → ℂ := TauCeti.schwarzPickConjugate ω z
  let q : ℂ → ℂ := dslope g 0
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hg_diff, hg_maps, hg0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hω hmaps hz_norm
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg_diff.analyticOnNhd isOpen_ball
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) 1) := hg_an.dslope 0
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) := hq_an.differentiableOn
  have hq0 : q 0 = deriv g 0 := dslope_same g 0
  have hdg_val : deriv g 0 = hyperbolicDeriv ω z := deriv_schwarzPickConjugate_zero_eq hω hmaps hz
  have hd2g_val : iteratedDeriv 2 g 0 / 2 =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 ω z /
          (2 * ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ)) -
        conj z * hyperbolicDeriv ω z + conj (ω z) * hyperbolicDeriv ω z ^ 2 :=
    iteratedDeriv_two_schwarzPickConjugate_zero_eq hω hmaps hz
  have hg_eq_mul : ∀ w : ℂ, g w = w * q w := fun w ↦ by
    simpa [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero hg0 w).symm
  have hdg_ev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun w ↦ q w + w * deriv q w := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    have hmul_at : HasDerivAt (fun t ↦ t * q t) (1 * q w + w * deriv q w) w :=
      (hasDerivAt_id w).mul (hq_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hg_fun : g = fun t ↦ t * q t := funext hg_eq_mul
    rw [hg_fun, hmul_at.deriv, one_mul]
  have hd2g_eq : iteratedDeriv 2 g 0 = 2 * deriv q 0 := by
    have hq_at : HasDerivAt q (deriv q 0) 0 := (hq_an 0 h0).differentiableAt.hasDerivAt
    have hmul_at : HasDerivAt (fun w ↦ w * deriv q w)
        (1 * deriv q 0 + 0 * deriv (deriv q) 0) 0 :=
      (hasDerivAt_id 0).mul (hq_an 0 h0).deriv.differentiableAt.hasDerivAt
    have hsum_at := hq_at.fun_add hmul_at
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdg_ev.deriv_eq, hsum_at.deriv]
    ring
  have hdq0 : deriv q 0 = iteratedDeriv 2 g 0 / 2 := by rw [hd2g_eq]; ring
  have hg_closed : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := by
    have hg0' : g 0 = 0 := hg0
    rw [hg0']
    exact fun w hw ↦ ball_subset_closedBall (hg_maps hw)
  have hq_le : ∀ w ∈ ball (0 : ℂ) 1, ‖q w‖ ≤ 1 := fun w hw ↦ by
    simpa [q] using Complex.norm_dslope_le_div_of_mapsTo_ball hg_diff hg_closed hw
  rw [← hd2g_val, ← hdg_val]
  by_cases h_eq : ∃ w ∈ ball (0 : ℂ) 1, ‖q w‖ = 1
  · obtain ⟨c, hc_norm, hc_eq⟩ :=
      Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg_diff hg_closed
        (by simpa [q] using h_eq)
    simp only [div_one] at hc_norm
    have hg_lin : ∀ w ∈ ball (0 : ℂ) 1, g w = c * w := fun w hw ↦ by
      have hcw := hc_eq hw
      dsimp only at hcw
      rw [hg0, zero_add, sub_zero, smul_eq_mul, mul_comm] at hcw
      exact hcw
    have hg_ev0 : g =ᶠ[𝓝 (0 : ℂ)] fun w ↦ c * w :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) hg_lin
    have hdg_c : deriv g 0 = c := by
      rw [hg_ev0.deriv_eq]
      have hc : HasDerivAt (fun w : ℂ ↦ c * w) c 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
      exact hc.deriv
    have hd2g_0 : iteratedDeriv 2 g 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hdg_const : deriv g =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ c := by
        filter_upwards [isOpen_ball.mem_nhds h0] with w hw
        have hw_ev : g =ᶠ[𝓝 w] fun x ↦ c * x :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hg_lin
        rw [hw_ev.deriv_eq]
        simp
      rw [hdg_const.deriv_eq, deriv_const]
    rw [hd2g_0, zero_div, norm_zero, hdg_c, hc_norm, one_pow, sub_self]
  · have hq_maps : MapsTo q (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (hq_le w hw) fun heq ↦ h_eq ⟨w, hw, heq⟩
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hq_diff hq_maps h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hsp
    have hpos : 0 < 1 - ‖q 0‖ ^ 2 :=
      one_sub_norm_sq_pos_of_mem_ball (hq_maps h0)
    rw [div_le_one hpos] at hsp
    simpa only [hq0, hdq0] using hsp

end HyperbolicDerivSecondBound

/-! ### Section 4.2: Algebraic decomposition and affine invariance -/

section AlgebraicAndAffine

/-- **Harmonic-order Schwarzian decomposition** (`L297–L300`, Section 4): if `f` agrees near `z`
with `h + conj ∘ g` for analytic `h, g` at `z` with `deriv h z ≠ 0` and
`‖deriv g z / deriv h z‖ < 1`, then `(1 - ‖z‖^2)^2 * S h z` decomposes in terms of
`Complex.harmonicSchwarzian f z`, `hyperbolicDeriv ω z`, `harmonicOrder f z`, and
`iteratedDeriv 2 ω z`, where `ω w = deriv g w / deriv h w`. -/
theorem harmonicOrder_add_conj_schwarzian_identity {f h g : ℂ → ℂ} {z : ℂ}
    (hf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w))
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (hdh : deriv h z ≠ 0) (hω : ‖deriv g z / deriv h z‖ < 1) :
    let ω : ℂ → ℂ := fun w ↦ deriv g w / deriv h w
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * TauCeti.schwarzian h z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * Complex.harmonicSchwarzian f z -
        2 * conj (ω z) * hyperbolicDeriv ω z * harmonicOrder f z -
        (3 / 2 : ℂ) * (conj (ω z) * hyperbolicDeriv ω z) ^ 2 +
        2 * conj (ω z) *
          (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 ω z /
              (2 * ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ)) -
            conj z * hyperbolicDeriv ω z + conj (ω z) * hyperbolicDeriv ω z ^ 2) := by
  intro ω
  have hP := Complex.harmonicPreSchwarzian_add_conj_eq hf hh hg hdh hω
  have hS := Complex.harmonicSchwarzian_add_conj_eq hf hh hg hdh hω
  dsimp only at hP hS
  change harmonicPreSchwarzian f z =
      logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - (‖ω z‖ : ℂ) ^ 2) at hP
  change harmonicSchwarzian f z =
      TauCeti.schwarzian h z +
        conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2) *
          (logDeriv (deriv h) z * deriv ω z - iteratedDeriv 2 ω z) -
        (3 / 2 : ℂ) * (deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)) ^ 2 at hS
  have hω_pos : 0 < 1 - ‖ω z‖ ^ 2 := by
    nlinarith [hω, norm_nonneg (ω z)]
  have hω_ne : ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hω_cast : (1 - (‖ω z‖ : ℂ) ^ 2) = ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [harmonicOrder_apply, hyperbolicDeriv_apply, hS, hP, hω_cast]
  field_simp [hω_ne]
  ring

/-- Postcomposing a harmonic mapping `f` on `U` with `w ↦ w + a * conj w` preserves
`HarmonicOnNhd`. -/
theorem harmonicOnNhd_add_const_mul_conj {a : ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : HarmonicOnNhd f U) :
    HarmonicOnNhd (fun w ↦ f w + a * conj (f w)) U := by
  have heq : (fun w ↦ f w + a * conj (f w)) = fun w ↦ Complex.planarRealLinear 1 a (f w) := by
    ext w
    simp [Complex.planarRealLinear_apply]
  rw [heq]
  exact Complex.harmonicOnNhd_planarRealLinear_comp 1 a hf

/-- Postcomposing a sense-preserving mapping `f` on `U` with `w ↦ w + a * conj w` (`‖a‖ < 1`)
preserves `Complex.IsSensePreservingOn`. -/
theorem isSensePreservingOn_add_const_mul_conj {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {f : ℂ → ℂ} {U : Set ℂ} (hf : Complex.IsSensePreservingOn f U) :
    Complex.IsSensePreservingOn (fun w ↦ f w + a * conj (f w)) U := by
  have heq : (fun w ↦ f w + a * conj (f w)) = fun w ↦ Complex.planarRealLinear 1 a (f w) := by
    ext w
    simp [Complex.planarRealLinear_apply]
  rw [heq]
  have hlt : ‖a‖ < ‖(1 : ℂ)‖ := by simpa [mem_ball_zero_iff] using ha
  exact Complex.isSensePreservingOn_planarRealLinear_comp hlt hf

/-- On `Metric.ball (0 : ℂ) 1`, the holomorphic dilatation of `F w = f w + a * conj (f w)`
equals `(ω w + conj a) / (1 + a * ω w)`, where `ω = Complex.harmonicDilatation f`. -/
theorem harmonicDilatation_add_const_mul_conj_eqOn {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    EqOn (Complex.harmonicDilatation (fun w ↦ f w + a * conj (f w)))
      (fun w ↦ (Complex.harmonicDilatation f w + conj a) /
        (1 + a * Complex.harmonicDilatation f w))
      (ball (0 : ℂ) 1) := by
  intro w hw
  let T := Complex.planarRealLinear 1 a
  have hF_eq : (fun u ↦ f u + a * conj (f u)) = T ∘ f := by
    ext u
    simp [T, Complex.planarRealLinear_apply]
  have hf_diff : DifferentiableAt ℝ f w := (hf_harm w hw).1.differentiableAt two_ne_zero
  have hFz : planarWirtingerDeriv (T ∘ f) w =
      planarWirtingerDeriv f w + a * conj (planarWirtingerDerivBar f w) := by
    rw [planarWirtingerDeriv_comp T.differentiableAt hf_diff,
      Complex.planarWirtingerDeriv_planarRealLinear,
      Complex.planarWirtingerDerivBar_planarRealLinear, one_mul]
  have hFzb : planarWirtingerDerivBar (T ∘ f) w =
      planarWirtingerDerivBar f w + a * conj (planarWirtingerDeriv f w) := by
    rw [planarWirtingerDerivBar_comp T.differentiableAt hf_diff,
      Complex.planarWirtingerDeriv_planarRealLinear,
      Complex.planarWirtingerDerivBar_planarRealLinear, one_mul]
  have hf_ne : planarWirtingerDeriv f w ≠ 0 := hf_sp.planarWirtingerDeriv_ne_zero hw
  have hω_lt : ‖Complex.harmonicDilatation f w‖ < 1 := hf_sp.norm_harmonicDilatation_lt_one hw
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hden_ne : 1 + a * Complex.harmonicDilatation f w ≠ 0 := by
    intro h0
    have heq : a * Complex.harmonicDilatation f w = -1 := by linear_combination h0
    have hn : ‖a * Complex.harmonicDilatation f w‖ = 1 := by rw [heq, norm_neg, norm_one]
    rw [norm_mul] at hn
    have hlt1 : ‖a‖ * ‖Complex.harmonicDilatation f w‖ < 1 := by
      nlinarith [norm_nonneg a, norm_nonneg (Complex.harmonicDilatation f w)]
    linarith
  have hFden_ne : planarWirtingerDeriv f w + a * conj (planarWirtingerDerivBar f w) ≠ 0 := by
    have hfac : planarWirtingerDeriv f w + a * conj (planarWirtingerDerivBar f w) =
        planarWirtingerDeriv f w * (1 + a * Complex.harmonicDilatation f w) := by
      rw [Complex.harmonicDilatation_apply]
      field_simp [hf_ne]
    rw [hfac]
    exact mul_ne_zero hf_ne hden_ne
  dsimp only
  rw [hF_eq, Complex.harmonicDilatation_apply, hFz, hFzb, Complex.harmonicDilatation_apply]
  simp only [map_add, map_mul, conj_conj]
  field_simp [hf_ne, hden_ne, hFden_ne]

/-- Germ identity at `z ∈ Metric.ball (0 : ℂ) 1` for the holomorphic dilatation of
`f + a * conj f`. -/
theorem harmonicDilatation_add_const_mul_conj_eventuallyEq {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1))
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicDilatation (fun w ↦ f w + a * conj (f w)) =ᶠ[𝓝 z]
      fun w ↦ (Complex.harmonicDilatation f w + conj a) /
        (1 + a * Complex.harmonicDilatation f w) :=
  (harmonicDilatation_add_const_mul_conj_eqOn hf_harm hf_sp ha).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds hz)

/-- Affine transformation law for the hyperbolic derivative (`L283`, Section 4): for
`F w = f w + a * conj (f w)` (`a ∈ Metric.ball 0 1`) and `ω = Complex.harmonicDilatation f`,
`hyperbolicDeriv (Complex.harmonicDilatation F) z =`
`((1 + conj a * conj (ω z)) / (1 + a * ω z)) * hyperbolicDeriv ω z`. -/
theorem hyperbolicDeriv_harmonicDilatation_add_const_mul_conj {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1))
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    let F : ℂ → ℂ := fun w ↦ f w + a * conj (f w)
    let ω : ℂ → ℂ := Complex.harmonicDilatation f
    hyperbolicDeriv (Complex.harmonicDilatation F) z =
      ((1 + conj a * conj (ω z)) / (1 + a * ω z)) * hyperbolicDeriv ω z := by
  intro F ω
  have hev := harmonicDilatation_add_const_mul_conj_eventuallyEq hf_harm hf_sp ha hz
  have hω_an : AnalyticOnNhd ℂ ω (ball (0 : ℂ) 1) :=
    Complex.analyticOnNhd_harmonicDilatation isOpen_ball hf_harm hf_sp
  have hω_at : HasDerivAt ω (deriv ω z) z := (hω_an z hz).differentiableAt.hasDerivAt
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hω_lt : ‖ω z‖ < 1 := hf_sp.norm_harmonicDilatation_lt_one hz
  have hden_ne : 1 + a * ω z ≠ 0 := by
    intro h0
    have heq : a * ω z = -1 := by linear_combination h0
    have hn : ‖a * ω z‖ = 1 := by rw [heq, norm_neg, norm_one]
    rw [norm_mul] at hn
    nlinarith [norm_nonneg a, norm_nonneg (ω z)]
  have hcden_ne : 1 + conj a * conj (ω z) ≠ 0 := by
    have hconj : conj (1 + a * ω z) = 1 + conj a * conj (ω z) := by
      simp only [map_add, map_one, map_mul]
    rw [← hconj]
    exact star_ne_zero.mpr hden_ne
  have hnum_at : HasDerivAt (fun w ↦ ω w + conj a) (deriv ω z) z := hω_at.add_const (conj a)
  have hden_at : HasDerivAt (fun w ↦ 1 + a * ω w) (a * deriv ω z) z := by
    simpa using (hω_at.const_mul a).const_add 1
  have hq_at := hnum_at.fun_div hden_at hden_ne
  have hd_eq : deriv (Complex.harmonicDilatation F) z =
      ((1 - conj a * a) * deriv ω z) / (1 + a * ω z) ^ 2 := by
    rw [hev.deriv_eq, hq_at.deriv]
    congr 1
    ring
  have hval_eq : Complex.harmonicDilatation F z = (ω z + conj a) / (1 + a * ω z) :=
    hev.eq_of_nhds
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball ha
  have hω_pos : 0 < 1 - ‖ω z‖ ^ 2 :=
    one_sub_norm_sq_pos_of_mem_ball (mem_ball_zero_iff.mpr hω_lt)
  have ha_c_ne : 1 - conj a * a ≠ 0 := by
    rw [← ofReal_one_sub_norm_sq_eq_one_sub_conj_mul]
    exact Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hω_c_ne : 1 - conj (ω z) * ω z ≠ 0 := by
    rw [← ofReal_one_sub_norm_sq_eq_one_sub_conj_mul]
    exact Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have h1ω_eq : ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) = 1 - conj (ω z) * ω z :=
    ofReal_one_sub_norm_sq_eq_one_sub_conj_mul (ω z)
  have h1F_eq : ((1 - ‖Complex.harmonicDilatation F z‖ ^ 2 : ℝ) : ℂ) =
      (1 - conj a * a) * (1 - conj (ω z) * ω z) /
        ((1 + a * ω z) * (1 + conj a * conj (ω z))) := by
    have hcden_ne' : 1 + conj (ω z) * conj a ≠ 0 := by
      rw [mul_comm]
      exact hcden_ne
    rw [ofReal_one_sub_norm_sq_eq_one_sub_conj_mul, hval_eq]
    simp only [map_div₀, map_add, map_one, map_mul, conj_conj]
    field_simp [hden_ne, hcden_ne, hcden_ne']
    ring
  have h1F_ne : ((1 - ‖Complex.harmonicDilatation F z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [h1F_eq]
    exact div_ne_zero (mul_ne_zero ha_c_ne hω_c_ne) (mul_ne_zero hden_ne hcden_ne)
  rw [hyperbolicDeriv_apply, hyperbolicDeriv_apply, hd_eq, h1F_eq, h1ω_eq]
  field_simp [hden_ne, hcden_ne, ha_c_ne, hω_c_ne, h1F_ne]

/-- Modulus invariance of `hyperbolicDeriv (Complex.harmonicDilatation f)` under affine
postcomposition `f + a * conj f` (`a ∈ Metric.ball 0 1`). -/
theorem norm_hyperbolicDeriv_harmonicDilatation_add_const_mul_conj {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1))
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖hyperbolicDeriv (Complex.harmonicDilatation (fun w ↦ f w + a * conj (f w))) z‖ =
      ‖hyperbolicDeriv (Complex.harmonicDilatation f) z‖ := by
  have heq := hyperbolicDeriv_harmonicDilatation_add_const_mul_conj hf_harm hf_sp ha hz
  dsimp only at heq
  rw [heq, norm_mul, norm_div]
  have hconj : 1 + conj a * conj (Complex.harmonicDilatation f z) =
      conj (1 + a * Complex.harmonicDilatation f z) := by
    simp only [map_add, map_one, map_mul]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hω_lt : ‖Complex.harmonicDilatation f z‖ < 1 := hf_sp.norm_harmonicDilatation_lt_one hz
  have hden_ne : 1 + a * Complex.harmonicDilatation f z ≠ 0 := by
    intro h0
    have hmul : a * Complex.harmonicDilatation f z = -1 := by linear_combination h0
    have hn : ‖a * Complex.harmonicDilatation f z‖ = 1 := by rw [hmul, norm_neg, norm_one]
    rw [norm_mul] at hn
    nlinarith [norm_nonneg a, norm_nonneg (Complex.harmonicDilatation f z)]
  rw [hconj, norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne), one_mul]

end AlgebraicAndAffine

/-! ### Section 4.3: Harmonic-order univalence criterion -/

section HarmonicOrderUnivalence

private lemma injOn_analytic_part_of_harmonicOrder_bound {F H G : ℂ → ℂ}
    (hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1))
    (hF_sp : Complex.IsSensePreservingOn F (ball (0 : ℂ) 1))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1))
    (hFG : EqOn F (fun w ↦ H w + conj (G w)) (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian F z‖ +
        2 * ‖hyperbolicDeriv (Complex.harmonicDilatation F) z * harmonicOrder F z‖ ≤
      (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation F) z‖ ^ 2) :
    InjOn H (ball (0 : ℂ) 1) := by
  let ω := Complex.harmonicDilatation F
  have hω_diff : DifferentiableOn ℂ ω (ball (0 : ℂ) 1) :=
    Complex.differentiableOn_harmonicDilatation isOpen_ball hF_harm hF_sp
  have hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
    mem_ball_zero_iff.mpr (hF_sp.norm_harmonicDilatation_lt_one hz)
  have hderiv_H : ∀ z ∈ ball (0 : ℂ) 1, deriv H z ≠ 0 := fun z hz ↦ by
    have hev := hFG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [← Complex.planarWirtingerDeriv_add_conj (hH z hz).differentiableAt
      (hG z hz).differentiableAt, ← hev.planarWirtingerDeriv]
    exact hF_sp.planarWirtingerDeriv_ne_zero hz
  have hS_bound : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian H z‖ ≤ 2 := by
    intro z hz
    have hev_F : F =ᶠ[𝓝 z] fun w ↦ H w + conj (G w) :=
      hFG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hω_ev : ω =ᶠ[𝓝 z] fun w ↦ deriv G w / deriv H w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact Complex.harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hH hG hFG hw
    have hωz_lt : ‖deriv G z / deriv H z‖ < 1 := by
      rw [← hω_ev.eq_of_nhds]
      exact hF_sp.norm_harmonicDilatation_lt_one hz
    have hid := harmonicOrder_add_conj_schwarzian_identity hev_F (hH z hz) (hG z hz)
      (hderiv_H z hz) hωz_lt
    dsimp only at hid
    rw [← hω_ev.eq_of_nhds, ← hyperbolicDeriv_congr hω_ev, ← hω_ev.iteratedDeriv_eq 2] at hid
    have hnorm_id := congrArg norm hid
    have hz_pos : 0 ≤ 1 - ‖z‖ ^ 2 := (one_sub_norm_sq_pos_of_mem_ball hz).le
    have hLHS : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * TauCeti.schwarzian H z‖ =
        (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian H z‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos]
    let B : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 ω z /
        (2 * ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ)) -
      conj z * hyperbolicDeriv ω z + conj (ω z) * hyperbolicDeriv ω z ^ 2
    have hB : ‖B‖ ≤ 1 - ‖hyperbolicDeriv ω z‖ ^ 2 :=
      lemma_hyperbolicDeriv_second_bound hω_diff hω_maps hz
    have hω_le : ‖ω z‖ ≤ 1 := (hF_sp.norm_harmonicDilatation_lt_one hz).le
    let t1 : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * Complex.harmonicSchwarzian F z
    let t2 : ℂ := 2 * conj (ω z) * hyperbolicDeriv ω z * harmonicOrder F z
    let t3 : ℂ := (3 / 2 : ℂ) * (conj (ω z) * hyperbolicDeriv ω z) ^ 2
    let t4 : ℂ := 2 * conj (ω z) * B
    have hT1 : ‖t1‖ = (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian F z‖ := by
      dsimp only [t1]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos]
    have hT2 : ‖t2‖ ≤ 2 * ‖hyperbolicDeriv ω z * harmonicOrder F z‖ := by
      dsimp only [t2]
      rw [show (2 : ℂ) * conj (ω z) * hyperbolicDeriv ω z * harmonicOrder F z =
          (2 : ℂ) * conj (ω z) * (hyperbolicDeriv ω z * harmonicOrder F z) by ring,
        norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_conj]
      nlinarith [norm_nonneg (hyperbolicDeriv ω z * harmonicOrder F z)]
    have hT3 : ‖t3‖ ≤ (3 / 2 : ℝ) * ‖hyperbolicDeriv ω z‖ ^ 2 := by
      dsimp only [t3]
      rw [norm_mul, norm_pow, norm_mul, norm_conj, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num,
        mul_pow]
      have hsq : ‖ω z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ω z)]
      nlinarith [sq_nonneg ‖hyperbolicDeriv ω z‖]
    have hT4 : ‖t4‖ ≤ 2 * (1 - ‖hyperbolicDeriv ω z‖ ^ 2) := by
      dsimp only [t4]
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_conj]
      calc
        2 * ‖ω z‖ * ‖B‖ ≤ 2 * 1 * (1 - ‖hyperbolicDeriv ω z‖ ^ 2) :=
          mul_le_mul (by linarith) hB (norm_nonneg B) (by positivity)
        _ = 2 * (1 - ‖hyperbolicDeriv ω z‖ ^ 2) := by ring
    have htri : ‖t1 - t2 - t3 + t4‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
      linarith [norm_add_le (t1 - t2 - t3) t4, norm_sub_le (t1 - t2) t3, norm_sub_le t1 t2]
    have hbd_z := hbound z hz
    change ‖_‖ = ‖t1 - t2 - t3 + t4‖ at hnorm_id
    rw [← hLHS, hnorm_id]
    linarith
  have hS_norm : Complex.schwarzianNorm H (ball (0 : ℂ) 1) ≤ 2 := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      Complex.schwarzianNorm_ball_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    exact hS_bound
  exact Complex.injOn_of_schwarzianNorm_le_two hH.differentiableOn hderiv_H hS_norm

/-- **Harmonic-order univalence criterion** (Theorem 2, Section 4): if `f : ℂ → ℂ` is
harmonic and sense-preserving on the unit disc `Metric.ball (0 : ℂ) 1` and satisfies
`(1 - ‖z‖^2)^2 * ‖S_f z‖ + 2 * ‖ω^* z * A_f z‖ ≤ (1 / 2) * ‖ω^* z‖^2` on `Metric.ball 0 1`,
where `ω = Complex.harmonicDilatation f`, then `f` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem theorem_harmonicOrder_univalence {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - ‖z‖ ^ 2) ^ 2) * ‖Complex.harmonicSchwarzian f z‖ +
        2 * ‖hyperbolicDeriv (Complex.harmonicDilatation f) z * harmonicOrder f z‖ ≤
      (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation f) z‖ ^ 2) :
    InjOn f (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf_harm
  have hinj_aff : ∀ a ∈ ball (0 : ℂ) 1, InjOn (fun w ↦ h w + a * g w) (ball (0 : ℂ) 1) := by
    intro a ha
    let F : ℂ → ℂ := fun w ↦ f w + a * conj (f w)
    let H : ℂ → ℂ := fun w ↦ h w + a * g w
    let G : ℂ → ℂ := fun w ↦ g w + conj a * h w
    have ha_ne : ‖a‖ ≠ 1 := (mem_ball_zero_iff.mp ha).ne
    have hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1) := harmonicOnNhd_add_const_mul_conj hf_harm
    have hF_sp : Complex.IsSensePreservingOn F (ball (0 : ℂ) 1) :=
      isSensePreservingOn_add_const_mul_conj ha hf_sp
    have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) := hh.add (analyticOnNhd_const.mul hg)
    have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) := hg.add (analyticOnNhd_const.mul hh)
    have hFG : EqOn F (fun w ↦ H w + conj (G w)) (ball (0 : ℂ) 1) := fun w hw ↦ by
      simp only [F, H, G, hfg w hw, map_add, map_mul, conj_conj]
      ring
    have hF_bound : ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian F z‖ +
          2 * ‖hyperbolicDeriv (Complex.harmonicDilatation F) z * harmonicOrder F z‖ ≤
        (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation F) z‖ ^ 2 := by
      intro z hz
      have hS_eq : Complex.harmonicSchwarzian F z = Complex.harmonicSchwarzian f z :=
        Complex.harmonicSchwarzian_add_const_mul_conj ha_ne f z
      have hA_eq : harmonicOrder F z = harmonicOrder f z :=
        harmonicOrder_add_const_mul_conj ha_ne f z
      have hω_eq : ‖hyperbolicDeriv (Complex.harmonicDilatation F) z‖ =
          ‖hyperbolicDeriv (Complex.harmonicDilatation f) z‖ :=
        norm_hyperbolicDeriv_harmonicDilatation_add_const_mul_conj hf_harm hf_sp ha hz
      rw [hS_eq, hA_eq, norm_mul, hω_eq, ← norm_mul]
      exact hbound z hz
    exact injOn_analytic_part_of_harmonicOrder_bound hF_harm hF_sp hH_an hG_an hFG hF_bound
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hinj_h : InjOn h (ball (0 : ℂ) 1) := by
    simpa only [zero_mul, add_zero] using hinj_aff 0 h0_mem
  let w : ℂ := h z₁ - h z₂
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr fun h12 ↦ hne (hinj_h hz₁ hz₂ h12)
  have hcw_ne : conj w ≠ 0 := star_ne_zero.mpr hw_ne
  have hfg12 : h z₁ + conj (g z₁) = h z₂ + conj (g z₂) := by
    rw [← hfg z₁ hz₁, ← hfg z₂ hz₂, hfeq]
  have hw_conj : w = conj (g z₂ - g z₁) := by
    rw [map_sub]
    linear_combination hfg12
  have hg12 : g z₁ - g z₂ = -conj w := by
    have hcw := congrArg conj hw_conj
    rw [conj_conj] at hcw
    linear_combination hcw
  let u : ℂ := w / conj w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hw_ne)]
  have hlim_eq : h z₁ + u * g z₁ = h z₂ + u * g z₂ := by
    have hdiff : (h z₁ + u * g z₁) - (h z₂ + u * g z₂) = 0 := by
      calc
        (h z₁ + u * g z₁) - (h z₂ + u * g z₂) = (h z₁ - h z₂) + u * (g z₁ - g z₂) := by ring
        _ = w + (w / conj w) * (-conj w) := by rw [hg12]
        _ = 0 := by field_simp [hcw_ne]; ring
    exact sub_eq_zero.mp hdiff
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let aSeq : ℕ → ℂ := fun n ↦ (r n : ℂ) * u
  let FSeq : ℕ → ℂ → ℂ := fun n z ↦ h z + aSeq n * g z
  let limF : ℂ → ℂ := fun z ↦ h z + u * g z
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hdiv : 1 / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr h1
    dsimp [r]
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [r]
    linarith
  have haSeq_mem : ∀ n : ℕ, aSeq n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff]
    dsimp [aSeq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le, hu_norm, mul_one]
    exact hr_lt n
  have hF_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (FSeq n) (ball (0 : ℂ) 1) :=
    Filter.Eventually.of_forall fun n ↦
      hh.differentiableOn.add ((differentiableOn_const (aSeq n)).mul hg.differentiableOn)
  have hinj_seq : ∃ᶠ n in atTop, InjOn (FSeq n) (ball (0 : ℂ) 1) :=
    (Filter.Eventually.of_forall fun n ↦ hinj_aff (aSeq n) (haSeq_mem n)).frequently
  have haSeq_tendsto : Tendsto aSeq atTop (𝓝 u) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := hinv_nat.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring_nf
    have hr_lim : Tendsto r atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have hcu : Tendsto (fun n : ℕ ↦ (r n : ℂ) * u) atTop (𝓝 ((1 : ℂ) * u)) :=
      (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul tendsto_const_nhds
    simpa only [one_mul] using hcu
  have hconv : TendstoLocallyUniformlyOn FSeq limF atTop (ball (0 : ℂ) 1) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
    have hcont : ContinuousAt g x := (hg x hx).continuousAt
    have hnhds : {y : ℂ | ‖g y‖ < ‖g x‖ + 1} ∈ 𝓝 x :=
      (hcont.norm.eventually_lt continuousAt_const (by linarith))
    refine ⟨ball (0 : ℂ) 1 ∩ {y : ℂ | ‖g y‖ < ‖g x‖ + 1},
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds), ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M : ℝ := ‖g x‖ + 1
    have hM : 0 < M := by positivity
    have ha_ev := (Metric.tendsto_nhds.mp haSeq_tendsto) (ε / M) (div_pos hε hM)
    filter_upwards [ha_ev] with n hn y hy
    rw [dist_eq_norm] at hn ⊢
    have hsub : limF y - FSeq n y = (u - aSeq n) * g y := by
      dsimp [limF, FSeq]
      ring
    rw [hsub, norm_mul, norm_sub_rev]
    calc
      ‖aSeq n - u‖ * ‖g y‖ ≤ ‖aSeq n - u‖ * M :=
        mul_le_mul_of_nonneg_left (le_of_lt hy.2) (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hn hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  rcases TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF_diff
      hconv hinj_seq with hinj_lim | ⟨v, hv⟩
  · exact hne (hinj_lim hz₁ hz₂ hlim_eq)
  · have hlim_ev : limF =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ v :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) hv
    have hd_lim : deriv limF 0 = 0 := by
      rw [hlim_ev.deriv_eq, deriv_const]
    have hd_sum : deriv limF 0 = deriv h 0 + u * deriv g 0 := by
      have hh0 := (hh 0 h0_mem).differentiableAt.hasDerivAt
      have hg0 := (hg 0 h0_mem).differentiableAt.hasDerivAt
      exact (hh0.add (hg0.const_mul u)).deriv
    have hdh_eq : deriv h 0 = -(u * deriv g 0) := by linear_combination hd_sum.symm.trans hd_lim
    have hnorm_eq : ‖deriv h 0‖ = ‖deriv g 0‖ := by
      rw [hdh_eq, norm_neg, norm_mul, hu_norm, one_mul]
    have hev_f0 : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h w + conj (g w) :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) hfg
    have hsp0 : ‖deriv g 0‖ < ‖deriv h 0‖ := by
      have h0_lt := isSensePreservingOn_iff.mp hf_sp 0 h0_mem
      rwa [hev_f0.planarWirtingerDerivBar, hev_f0.planarWirtingerDeriv,
        planarWirtingerDerivBar_add_conj (hh 0 h0_mem).differentiableAt
          (hg 0 h0_mem).differentiableAt,
        planarWirtingerDeriv_add_conj (hh 0 h0_mem).differentiableAt
          (hg 0 h0_mem).differentiableAt,
        norm_conj] at h0_lt
    linarith

/-- Literal-hypothesis form of Theorem 2 (Section 4, L273–279): if `f : ℂ → ℂ` is
harmonic and locally univalent on `Metric.ball (0 : ℂ) 1` with dilatation
`ω = Complex.harmonicDilatation f` mapping `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`,
and `(1 - ‖z‖^2)^2 * ‖S_f z‖ + 2 * ‖ω^* z * A_f z‖ ≤ (1 / 2) * ‖ω^* z‖^2` on `Metric.ball 0 1`,
then `f` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem theorem_harmonicOrder_univalence_of_isLocallyUnivalentOn {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_loc : Complex.IsLocallyUnivalentOn f (ball (0 : ℂ) 1))
    (hω_maps : MapsTo (Complex.harmonicDilatation f) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - ‖z‖ ^ 2) ^ 2) * ‖Complex.harmonicSchwarzian f z‖ +
        2 * ‖hyperbolicDeriv (Complex.harmonicDilatation f) z * harmonicOrder f z‖ ≤
      (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation f) z‖ ^ 2) :
    InjOn f (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf_harm
  have hev_f : ∀ z ∈ ball (0 : ℂ) 1, f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := fun z hz ↦
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hfg
  have hfz_eq : ∀ z ∈ ball (0 : ℂ) 1, planarWirtingerDeriv f z = deriv h z := fun z hz ↦ by
    rw [(hev_f z hz).planarWirtingerDeriv,
      Complex.planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt]
  have hfzb_eq : ∀ z ∈ ball (0 : ℂ) 1, planarWirtingerDerivBar f z = conj (deriv g z) :=
    fun z hz ↦ by
      rw [(hev_f z hz).planarWirtingerDerivBar,
        Complex.planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt]
  have hjac_eq : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.complexJacobian f z = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := fun z hz ↦ by
    rw [Complex.complexJacobian_apply, hfz_eq z hz, hfzb_eq z hz, norm_conj]
  have hdil_eq : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.harmonicDilatation f z = deriv g z / deriv h z := fun z hz ↦ by
    rw [Complex.harmonicDilatation_apply, hfz_eq z hz, hfzb_eq z hz, conj_conj]
  have hjac_cont : ContinuousOn (Complex.complexJacobian f) (ball (0 : ℂ) 1) :=
    ((hh.deriv.continuousOn.norm.pow 2).sub (hg.deriv.continuousOn.norm.pow 2)).congr hjac_eq
  have hjac_ne : ∀ z ∈ ball (0 : ℂ) 1, Complex.complexJacobian f z ≠ 0 :=
    (Complex.isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hf_harm).mp hf_loc
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hseg_maps : ∀ z ∈ ball (0 : ℂ) 1, MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc 0 1)
      (ball (0 : ℂ) 1) := by
    intro z hz t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc
      t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz
  have hseg_cont : ∀ z ∈ ball (0 : ℂ) 1,
      ContinuousOn (fun t : ℝ ↦ Complex.complexJacobian f ((t : ℂ) * z)) (Icc 0 1) :=
    fun z hz ↦ hjac_cont.comp
      ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const) (hseg_maps z hz)
  rcases lt_or_gt_of_ne (hjac_ne 0 h0) with hJ0_neg | hJ0_pos
  · have hJ_neg : ∀ z ∈ ball (0 : ℂ) 1, Complex.complexJacobian f z < 0 := by
      intro z hz
      by_contra hnot
      have hJz_pos : 0 < Complex.complexJacobian f z :=
        lt_of_le_of_ne (not_lt.mp hnot) (hjac_ne z hz).symm
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) (hseg_cont z hz)
        ⟨by simpa using hJ0_neg.le, by simpa using hJz_pos.le⟩
      exact hjac_ne ((t : ℂ) * z) (hseg_maps z hz ht) ht0
    have hdh_zero : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = 0 := by
      intro z hz
      by_contra hdh
      have hnorm_pos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr hdh
      have hω_lt : ‖deriv g z / deriv h z‖ < 1 := by
        simpa only [mem_ball_zero_iff, hdil_eq z hz] using hω_maps hz
      rw [norm_div, div_lt_one hnorm_pos] at hω_lt
      have hJ_pos : 0 < Complex.complexJacobian f z := by
        rw [hjac_eq z hz]
        nlinarith [norm_nonneg (deriv g z)]
      linarith [hJ_neg z hz]
    let fConj : ℂ → ℂ := fun z ↦ conj (f z)
    have hfConj_harm : HarmonicOnNhd fConj (ball (0 : ℂ) 1) := fun z hz ↦
      Complex.harmonicAt_conj_comp_iff.mpr (hf_harm z hz)
    have hfConj_sp : Complex.IsSensePreservingOn fConj (ball (0 : ℂ) 1) := by
      rw [Complex.isSensePreservingOn_iff_complexJacobian_pos]
      intro z hz
      dsimp only [fConj]
      rw [Complex.complexJacobian_conj_comp]
      linarith [hJ_neg z hz]
    have hdil_zero : ∀ z ∈ ball (0 : ℂ) 1, Complex.harmonicDilatation f z = 0 := fun z hz ↦ by
      rw [hdil_eq z hz, hdh_zero z hz, div_zero]
    have hdilConj_zero : ∀ z ∈ ball (0 : ℂ) 1, Complex.harmonicDilatation fConj z = 0 := by
      intro z hz
      have hev_fc : fConj =ᶠ[𝓝 z] fun w ↦ g w + conj (h w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        dsimp only [fConj]
        rw [hfg w hw, map_add, conj_conj, add_comm]
      rw [hev_fc.harmonicDilatation,
        Complex.harmonicDilatation_add_conj (hg z hz).differentiableAt (hh z hz).differentiableAt,
        hdh_zero z hz, zero_div]
    have hfConj_bound : ∀ z ∈ ball (0 : ℂ) 1,
        ((1 - ‖z‖ ^ 2) ^ 2) * ‖Complex.harmonicSchwarzian fConj z‖ +
          2 * ‖hyperbolicDeriv (Complex.harmonicDilatation fConj) z * harmonicOrder fConj z‖ ≤
        (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation fConj) z‖ ^ 2 := by
      intro z hz
      have hev1 : Complex.harmonicDilatation f =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hdil_zero
      have hev2 : Complex.harmonicDilatation fConj =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hdilConj_zero
      have hhd1 : hyperbolicDeriv (Complex.harmonicDilatation f) z = 0 := by
        rw [hyperbolicDeriv_congr hev1, hyperbolicDeriv_apply, deriv_const, mul_zero, zero_div]
      have hhd2 : hyperbolicDeriv (Complex.harmonicDilatation fConj) z = 0 := by
        rw [hyperbolicDeriv_congr hev2, hyperbolicDeriv_apply, deriv_const, mul_zero, zero_div]
      have hS_eq : Complex.harmonicSchwarzian fConj z = Complex.harmonicSchwarzian f z :=
        Complex.harmonicSchwarzian_conj_comp f z
      have hbz := hbound z hz
      rw [hhd1, zero_mul] at hbz
      rw [hS_eq, hhd2, zero_mul]
      exact hbz
    have hinjConj : InjOn fConj (ball (0 : ℂ) 1) :=
      theorem_harmonicOrder_univalence hfConj_harm hfConj_sp hfConj_bound
    intro z₁ hz₁ z₂ hz₂ h12
    exact hinjConj hz₁ hz₂ (congrArg conj h12)
  · have hJ_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < Complex.complexJacobian f z := by
      intro z hz
      by_contra hnot
      have hJz_neg : Complex.complexJacobian f z < 0 :=
        lt_of_le_of_ne (not_lt.mp hnot) (hjac_ne z hz)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) (hseg_cont z hz)
        ⟨by simpa using hJz_neg.le, by simpa using hJ0_pos.le⟩
      exact hjac_ne ((t : ℂ) * z) (hseg_maps z hz ht) ht0
    have hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) :=
      Complex.isSensePreservingOn_iff_complexJacobian_pos.mpr hJ_pos
    exact theorem_harmonicOrder_univalence hf_harm hf_sp hbound

/-- Decomposed `h + conj g` corollary of `theorem_harmonicOrder_univalence`. -/
theorem theorem_harmonicOrder_univalence_add_conj {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hω : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian (fun w ↦ h w + conj (g w)) z‖ +
        2 * ‖hyperbolicDeriv (fun w ↦ deriv g w / deriv h w) z *
          harmonicOrder (fun w ↦ h w + conj (g w)) z‖ ≤
      (1 / 2 : ℝ) * ‖hyperbolicDeriv (fun w ↦ deriv g w / deriv h w) z‖ ^ 2) :
    InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  let ω : ℂ → ℂ := fun z ↦ deriv g z / deriv h z
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg.analyticOnNhd isOpen_ball
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an
  have hf_sp : Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) :=
    (Complex.isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh_an z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt)).mpr hω
  have hf_bound : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖Complex.harmonicSchwarzian f z‖ +
        2 * ‖hyperbolicDeriv (Complex.harmonicDilatation f) z * harmonicOrder f z‖ ≤
      (1 / 2 : ℝ) * ‖hyperbolicDeriv (Complex.harmonicDilatation f) z‖ ^ 2 := by
    intro z hz
    have hω_ev : Complex.harmonicDilatation f =ᶠ[𝓝 z] ω := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact Complex.harmonicDilatation_add_conj (hh_an w hw).differentiableAt
        (hg_an w hw).differentiableAt
    rw [hyperbolicDeriv_congr hω_ev]
    exact hbound z hz
  exact theorem_harmonicOrder_univalence hf_harm hf_sp hf_bound

end HarmonicOrderUnivalence

end Papers.arxiv_2604_00269
