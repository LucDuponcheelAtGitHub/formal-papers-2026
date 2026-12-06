/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05550.ComparisonBarrier
public import Papers.arxiv_2601_05550.EntireExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Keller–Osserman Theory for $p$-$\Pi_k$-Hessian Equations (`arXiv:2601.05550`)

Section 5 of Jiang–Trudinger–Xu (`arXiv:2601.05550`): reduction of eq. (1.6) to (5.17), $C^1$
regularity of $|Dw|^{p-2}Dw$, Lemmas 5.1–5.2, Theorems 5.1–5.2, and eqs. (5.6), (5.9), (5.13).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma rpow_nk_props {n k : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t) :
    Continuous (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) ∧ ∀ t, 0 < (f t) ^ ((n : ℝ) / (k : ℝ)) :=
  ⟨hf_cont.rpow_const fun t ↦ Or.inl (hf_pos t).ne', fun t ↦ Real.rpow_pos_of_pos (hf_pos t) _⟩

private lemma rpow_nk_mono {n k : ℕ} {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    Monotone (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) :=
  fun _ _ h ↦ Real.rpow_le_rpow (hf_pos _).le (hf_mono h) (by positivity)

/-! ### 1. Parameters for eq. (5.17) and Algebraic Identities -/

/-- Positivity and basic parameter bounds for (5.17). -/
theorem piKHessian_params_bounds {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) :
    let C := ((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1)))
    let q := ((k : ℝ) - 1) / (p - 1)
    let τ := (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)
    let θ := (n : ℝ) * (p - β - 1) / (k : ℝ)
    0 < C ∧ 0 ≤ q ∧ 0 < θ ∧ q * θ < τ := by
  intro C q τ θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  have hsub : τ - q * θ = (n : ℝ) * (α + 1) / k := by
    dsimp only [τ, q, θ]; field_simp [hn_pos.ne', hk_pos.ne', hp1.ne']; ring
  exact ⟨Real.rpow_pos_of_pos (by positivity) _, div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk1))
    hp1.le, div_pos (mul_pos hn_pos hpβ1) hk_pos,
    by linarith [div_pos (mul_pos hn_pos (by linarith : 0 < α + 1)) hk_pos]⟩

/-- Identity `τ - θ * q = n * (α + 1) / k` for the parameters of (5.17). -/
theorem piKHessian_tau_sub_theta_mul_q {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)) -
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) * (((k : ℝ) - 1) / (p - 1)) =
      (n : ℝ) * (α + 1) / k := by
  field_simp [(Nat.cast_pos.mpr (hk1.trans hkn)).ne', (Nat.cast_pos.mpr hk1).ne',
    (show p - 1 ≠ 0 by linarith)]; ring

private lemma piKHessian_theta_mul_q_add_one_sub_tau {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    ((n : ℝ) * (p - β - 1) / (k : ℝ)) * ((((k : ℝ) - 1) / (p - 1)) + 1) -
      ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)) =
      (n : ℝ) * (p - α - β - 2) / k := by
  field_simp [(Nat.cast_pos.mpr (hk1.trans hkn)).ne', (Nat.cast_pos.mpr hk1).ne',
    (show p - 1 ≠ 0 by linarith)]; ring

private lemma piKHessian_tau_sub_pGrad_crit {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)) -
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) * ((((k : ℝ) - 1) / (p - 1)) + 1 / (p - 1)) =
      (n : ℝ) * ((p - 1) * α + β) / ((k : ℝ) * (p - 1)) := by
  field_simp [(Nat.cast_pos.mpr (hk1.trans hkn)).ne', (Nat.cast_pos.mpr hk1).ne',
    (show p - 1 ≠ 0 by linarith)]; ring

/-- Critical regularity threshold (5.19): `p ≤ α + β + 2 ↔ θ * (q + 1) ≤ τ`. -/
theorem piKHessian_le_critical_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    p ≤ α + β + 2 ↔
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) * ((((k : ℝ) - 1) / (p - 1)) + 1) ≤
        (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hdiff := piKHessian_theta_mul_q_add_one_sub_tau (n := n) (k := k) hk1 hkn (α := α)
    (β := β) hp
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have : (n : ℝ) * (p - α - β - 2) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn_pos.le (by linarith)) hk_pos.le; linarith
  · have h1 : (n : ℝ) * (p - α - β - 2) / k ≤ 0 := by linarith
    rw [div_le_iff₀ hk_pos, zero_mul] at h1; linarith [nonpos_of_mul_nonpos_right h1 hn_pos]

/-- Subcritical regularity threshold (5.19): `α + β + 2 < p ↔ τ < θ * (q + 1)`. -/
theorem piKHessian_gt_critical_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    α + β + 2 < p ↔
      (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) <
        ((n : ℝ) * (p - β - 1) / (k : ℝ)) * ((((k : ℝ) - 1) / (p - 1)) + 1) := by
  simpa only [not_le] using
    (piKHessian_le_critical_iff (n := n) (k := k) hk1 hkn (p := p) (α := α) (β := β) hp).not

/-- Sobolev exponent equivalence (5.20): `θ / (θ * (q + 1) - τ) = (p - β - 1) / (p - α - β - 2)`. -/
theorem piKHessian_sobolev_exp_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hgt : α + β + 2 < p) :
    ((n : ℝ) * (p - β - 1) / (k : ℝ)) /
      (((n : ℝ) * (p - β - 1) / (k : ℝ)) * ((((k : ℝ) - 1) / (p - 1)) + 1) -
        ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))) =
      (p - β - 1) / (p - α - β - 2) := by
  rw [piKHessian_theta_mul_q_add_one_sub_tau hk1 hkn hp]
  field_simp [(Nat.cast_pos.mpr (hk1.trans hkn)).ne', (Nat.cast_pos.mpr hk1).ne',
    (show p - α - β - 2 ≠ 0 by linarith)]

/-- Supercritical `α` threshold for Theorem 5.1: `(k : ℝ) / n - 1 ≤ α ↔ θ * q + 1 ≤ τ`. -/
theorem piKHessian_supercritical_alpha_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    (k : ℝ) / n - 1 ≤ α ↔
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) * (((k : ℝ) - 1) / (p - 1)) + 1 ≤
        (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsub := piKHessian_tau_sub_theta_mul_q (n := n) (k := k) hk1 hkn (p := p) (α := α) (β := β)
    hp
  have hnk : 0 < (n : ℝ) / k := div_pos hn_pos hk_pos
  have heq : (n : ℝ) * (α + 1) / k - 1 = (n : ℝ) / k * (α - ((k : ℝ) / n - 1)) := by
    field_simp [hn_pos.ne', hk_pos.ne']; ring
  exact ⟨fun hα ↦ by linarith [mul_nonneg hnk.le (sub_nonneg.mpr hα)],
    fun hτ ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [← heq]; linarith) hnk)⟩

/-- Subcritical `α` range for Theorem 5.2: `-1 < α < k / n - 1 ↔ θ * q < τ ∧ τ < q * θ + 1`. -/
theorem piKHessian_subcritical_alpha_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    -1 < α ∧ α < (k : ℝ) / n - 1 ↔
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) * (((k : ℝ) - 1) / (p - 1)) <
          (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) ∧
        (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) <
          (((k : ℝ) - 1) / (p - 1)) * ((n : ℝ) * (p - β - 1) / (k : ℝ)) + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsub := piKHessian_tau_sub_theta_mul_q (n := n) (k := k) hk1 hkn (p := p) (α := α) (β := β)
    hp
  have hsup := piKHessian_supercritical_alpha_iff (n := n) (k := k) hk1 hkn (p := p) (α := α)
    (β := β) hp
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hpos : 0 < (n : ℝ) * (α + 1) / k := div_pos (mul_pos hn_pos (by linarith)) hk_pos
    have hlt := hsup.not.mp (not_le.mpr h2); rw [not_le] at hlt; exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < (n : ℝ) / k * (α + 1) := by
      rw [show (n : ℝ) / k * (α + 1) = (n : ℝ) * (α + 1) / k by ring, ← hsub]; linarith
    have hα1 : 0 < α + 1 := pos_of_mul_pos_right hpos (div_pos hn_pos hk_pos).le
    exact ⟨by linarith, lt_of_not_ge fun h ↦ by linarith [hsup.mp h]⟩

/-- Critical `C^1` threshold: `(p - 1) * α + β = 0 ↔ τ = θ * (q + 1 / (p - 1))`. -/
theorem piKHessian_pGrad_critical_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) :
    (p - 1) * α + β = 0 ↔
      (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) =
        ((n : ℝ) * (p - β - 1) / (k : ℝ)) * ((((k : ℝ) - 1) / (p - 1)) + 1 / (p - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hp1 : 0 < p - 1 := by linarith
  have hdiff := piKHessian_tau_sub_pGrad_crit (n := n) (k := k) hk1 hkn (α := α) (β := β) hp
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have : (n : ℝ) * ((p - 1) * α + β) / ((k : ℝ) * (p - 1)) = 0 := by rw [h0]; simp
    linarith
  · have h1 : (n : ℝ) * ((p - 1) * α + β) / ((k : ℝ) * (p - 1)) = 0 := by linarith
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right
      (mul_pos hk_pos hp1).ne')).resolve_left hn_pos.ne'

/-! ### 2. Forward Radial Solution Lemma and $C^1$ $p$-Gradient Regularity -/

private lemma perturbedBarrier_one_eq_of_isCauchySolOn {C q τ θ a R r : ℝ} {g v : ℝ → ℝ}
    (hθ : 0 < θ) (hsol : IsCauchySolOn C q τ θ a g v R) (hr : r ∈ Ico 0 R) :
    perturbedBarrier C q τ θ (fun _ ↦ 1) g v r = v r := by
  rw [isCauchySolOn_def] at hsol; obtain ⟨_, hc1, hc2, _, hd0, hpt⟩ := hsol
  have heq : EqOn (derivWithin v (Ico 0 R)) (cauchyRHS C q τ θ g v) (Icc 0 r) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hd0, cauchyRHS_def, intervalIntegral.integral_same,
        Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero]
    · rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds
        ⟨hs_pos, lt_of_le_of_lt hs.2 hr.2⟩) Ioo_subset_Ico_self)]
      exact (hpt s ⟨hs_pos, lt_of_le_of_lt hs.2 hr.2⟩).1
  have hG : ContinuousOn (cauchyRHS C q τ θ g v) (Icc 0 r) :=
    ((hc1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 R) le_rfl).mono
      fun s (hs : s ∈ Icc 0 r) ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩).congr heq.symm
  have hftc : ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s = v r - v 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hc1.continuousOn.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩) (fun s hs ↦ ?_)
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hr.1]))
    have hd := ((hc2.contDiffAt (isOpen_Ioo.mem_nhds ⟨hs.1, lt_trans hs.2 hr.2⟩)).differentiableAt
      (by norm_num)).hasDerivAt
    rwa [(hpt s ⟨hs.1, lt_trans hs.2 hr.2⟩).1] at hd
  rw [perturbedBarrier_def, show ∫ s in (0 : ℝ)..r,
      C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * 1 * g (v t)) ^ (1 / θ) =
      ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s from intervalIntegral.integral_congr fun s _ ↦ by
      rw [cauchyRHS_def]; congr 2; exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_one],
    hftc]; ring

private lemma hasDerivAt_deriv_of_contDiffOn {v : ℝ → ℝ} {R r : ℝ}
    (hc2 : ContDiffOn ℝ 2 v (Ioo 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (deriv v) (deriv (deriv v) r) r := by
  have h2 := hc2; rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
  have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 r] deriv v := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun s hs ↦ derivWithin_of_isOpen isOpen_Ioo hs⟩
  exact ((h2.2.2.differentiableOn one_ne_zero r hr).differentiableAt
    (isOpen_Ioo.mem_nhds hr)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt

private lemma radial_pGrad_differentiableAt_of_isCauchySolOn {n : ℕ} {C q τ θ a R p : ℝ}
    {g v : ℝ → ℝ} (hsol : IsCauchySolOn C q τ θ a g v R) {x : Euc n} (hx0 : x ≠ 0)
    (hxR : ‖x‖ < R) : DifferentiableAt ℝ (pGrad p (fun y ↦ v ‖y‖)) x := by
  rw [isCauchySolOn_def] at hsol; obtain ⟨_, _, hc2, _, _, hpt⟩ := hsol
  have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hx0, hxR⟩
  have hv_c2 := hc2.contDiffAt (isOpen_Ioo.mem_nhds hr)
  have hdv_pos : 0 < deriv v ‖x‖ := (hpt ‖x‖ hr).2.1
  have hdv_c1 : ContDiffAt ℝ 1 (deriv v) ‖x‖ := (ContinuousLinearMap.apply ℝ ℝ
    (1 : ℝ)).contDiff.contDiffAt.comp ‖x‖ (hv_c2.fderiv_right (by norm_num))
  have hψ_deriv := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hdv_pos.ne')).comp ‖x‖
    (hdv_c1.differentiableAt (by norm_num)).hasDerivAt
  have hev : pGrad p (fun y : Euc n ↦ v ‖y‖) =ᶠ[𝓝 x]
      fun y ↦ ((deriv v ‖y‖) ^ (p - 1) / ‖y‖) • y := by
    filter_upwards [continuousAt_id.eventually_ne hx0, continuous_norm.continuousAt.eventually
      (hdv_c1.continuousAt.eventually (lt_mem_nhds hdv_pos)),
        continuous_norm.continuousAt.eventually
      ((hv_c2.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num))]
      with y hy hpos hdiff using pGrad_radial_of_pos hy hdiff hpos
  exact (hasFDerivAt_radial_vec_of_ne_zero hx0 hψ_deriv).differentiableAt.congr_of_eventuallyEq hev

/-- At `x ≠ 0` with `‖x‖ < R`, a local solution `v` of (5.17) induces a radial subsolution
`u(x) = v ‖x‖` satisfying `DifferentiableAt ℝ (pGrad p u) x`, `lam ∈ PiKVecCone n k`, and (1.6). -/
theorem piKHessian_radial_pde_of_isCauchySolOn {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a R : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) (hxR : ‖x‖ < R) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v ‖y‖
    DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧ normalizedPiKVec k lam = ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) := by
  intro u; have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨_, _, hθ, _⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ; change 0 < _ at hθ
  set R' : ℝ := (‖x‖ + R) / 2; have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxB : x ∈ Metric.ball (0 : Euc n) R' := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R']; linarith
  obtain ⟨hEig, hPDE⟩ := normalizedPiKVec_pHessian_perturbedBarrier hn hk1 hkn hp hα hβ
    (by dsimp only [R']; linarith) (by dsimp only [R']; linarith) hf_cont hf_pos continuous_const
    (fun _ _ ↦ one_pos) hsol hxB hx0
  set vtilde := perturbedBarrier (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
    (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
    ((n : ℝ) * (p - β - 1) / (k : ℝ)) (fun _ ↦ 1) (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v
  set wtilde : Euc n → ℝ := fun y ↦ vtilde ‖y‖
  have heq_ball : ∀ y ∈ Metric.ball (0 : Euc n) R', wtilde =ᶠ[𝓝 y] u := fun y hy ↦
    (Metric.isOpen_ball.mem_nhds hy |> Filter.eventually_of_mem) fun z hz ↦
      perturbedBarrier_one_eq_of_isCauchySolOn hθ hsol ⟨norm_nonneg z,
        by rw [Metric.mem_ball, dist_zero_right] at hz; dsimp only [R'] at hz; linarith⟩
  have hev_v : vtilde =ᶠ[𝓝 ‖x‖] v := (isOpen_Ioo.mem_nhds ⟨hnx, hxR⟩ |> Filter.eventually_of_mem)
    fun _ hr ↦ perturbedBarrier_one_eq_of_isCauchySolOn hθ hsol ⟨hr.1.le, hr.2⟩
  have hgrad_eq : ∀ y ∈ Metric.ball (0 : Euc n) R', gradient wtilde y = gradient u y := fun y hy ↦
    congrArg (InnerProductSpace.toDual ℝ (Euc n)).symm (heq_ball y hy).fderiv_eq
  have hpGrad_ev : pGrad p wtilde =ᶠ[𝓝 x] pGrad p u :=
    (Metric.isOpen_ball.mem_nhds hxB |> Filter.eventually_of_mem) fun y hy ↦ by
      simp only [pGrad_def, hgrad_eq y hy]
  have hmat_eq : pHessianMatrix p wtilde x = pHessianMatrix p u x := by
    ext i j; simp only [pHessianMatrix_apply, hpGrad_ev.fderiv_eq]
  have hsol' := hsol; rw [isCauchySolOn_def] at hsol'; obtain ⟨_, _, hc2, _, _, hpt⟩ := hsol'
  have hr_ioo : ‖x‖ ∈ Ioo 0 R := ⟨hnx, hxR⟩; have hdv_pos : 0 < deriv v ‖x‖ := (hpt ‖x‖ hr_ioo).2.1
  have hpow_deriv : HasDerivAt (fun t ↦ (deriv v t) ^ (p - 1))
      ((p - 1) * (deriv v ‖x‖) ^ (p - 2) * deriv (deriv v) ‖x‖) ‖x‖ := by
    have h1 := (hasDerivAt_deriv_of_contDiffOn hc2 hr_ioo).rpow_const (p := p - 1)
      (Or.inl hdv_pos.ne')
    rw [show p - 1 - 1 = p - 2 by ring] at h1; convert h1 using 1; ring
  have hdv_ev : (fun t ↦ (deriv vtilde t) ^ (p - 1)) =ᶠ[𝓝 ‖x‖] fun t ↦ (deriv v t) ^ (p - 1) :=
    hev_v.eventually_nhds.mono fun t (ht : vtilde =ᶠ[𝓝 t] v) ↦ by dsimp only; rw [ht.deriv_eq]
  have hlam1_pos : 0 < deriv (fun t ↦ (deriv vtilde t) ^ (p - 1)) ‖x‖ := by
    rw [hdv_ev.deriv_eq, hpow_deriv.deriv]
    exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hdv_pos _)) (hpt ‖x‖ hr_ioo).2.2
  have hlam2_pos : 0 < (deriv vtilde ‖x‖) ^ (p - 1) / ‖x‖ := by
    rw [hev_v.deriv_eq]; exact div_pos (Real.rpow_pos_of_pos hdv_pos _) hnx
  refine ⟨radial_pGrad_differentiableAt_of_isCauchySolOn hsol hx0 hxR, _, hmat_eq ▸ hEig,
    (radial_admissible_of_pos hk1 hkn hlam1_pos hlam2_pos).2, ?_⟩
  rw [hPDE, Real.one_rpow, one_mul, hgrad_eq x hxB]

/-- Any entire solution `v` of (1.1) on `[0, +∞)` gives a nontrivial radial function `x ↦ v ‖x‖`. -/
theorem piKHessian_radial_nontrivial {n : ℕ} (hn : 1 ≤ n) {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hsol : IsEntireCauchySol C q τ θ a g v) :
    ∃ x y : EuclideanSpace ℝ (Fin n), v ‖x‖ ≠ v ‖y‖ := by
  rw [isEntireCauchySol_def] at hsol
  have hv_mono : StrictMonoOn v (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hsol.1.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; exact (hsol.2.2.2.2 t ht).2.1
  let e0 : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
  exact ⟨0, e0, by rw [norm_zero, show ‖e0‖ = 1 by simp [e0]]; exact
    (hv_mono self_mem_Ici (by simp : (1 : ℝ) ∈ Set.Ici 0) one_pos).ne⟩

/-- Forward radial subsolution in Case (i) (`p ≤ α + β + 2`). -/
theorem isEntirePiKHessianSubsolC2_of_isEntireCauchySol {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_le : p ≤ α + β + 2)
    {f v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsEntireCauchySol (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v) :
    IsEntirePiKHessianSubsolC2 k p α β f (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨_, hq, hθ, hτ⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  obtain ⟨_, hgt, heq, _⟩ := entire_cauchy_regularity hg_cont hg_pos hq hθ hτ hsol
  have hv_c2 : ContDiffOn ℝ 2 v (Ici 0) := (lt_or_eq_of_le ((piKHessian_le_critical_iff
    (n := n) (k := k) hk1 hkn (α := α) (β := β) hp).mp hp_le)).elim (fun h ↦ (hgt h).1)
    (fun h ↦ (heq h.symm).1)
  have hsol' := hsol; rw [isEntireCauchySol_def] at hsol'; rw [isEntirePiKHessianSubsolC2_def]
  refine ⟨contDiff_radial_two hv_c2 hsol'.2.2.2.1, piKHessian_radial_nontrivial hn hsol, fun x hx ↦
    ?_⟩
  obtain ⟨hd, lam, hE, hc, hpde⟩ := piKHessian_radial_pde_of_isCauchySolOn hk1 hkn hp hα hβ hf_cont
    hf_pos (isCauchySolOn_of_isEntireCauchySol hsol (by positivity : 0 < ‖x‖ + 1)) hx (by linarith)
  exact ⟨hd, lam, hE, hc, hpde.ge⟩

private lemma exists_rpow_bound_of_tendsto {φ : ℝ → ℝ} {e L : ℝ}
    (hlim : Tendsto (fun r : ℝ ↦ φ r / r ^ e) (𝓝[>] 0) (𝓝 L)) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, |φ r| ≤ (|L| + 1) * r ^ e := by
  obtain ⟨r₀, hr₀, hp⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim 1 one_pos))
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  have hre : 0 < r ^ e := Real.rpow_pos_of_pos hr.1 e
  have hbd := hp (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2) hr.1
  rw [Real.dist_eq] at hbd; rw [← div_le_iff₀ hre, ← abs_of_pos hre, ← abs_div]
  linarith [abs_sub_abs_le_abs_sub (φ r / r ^ e) L]

/-- Forward radial subsolution in Case (ii) (`p > α + β + 2`, `(p - 1) * α + β ≥ 0`). -/
theorem isEntirePiKHessianSubsolW2_of_isEntireCauchySol {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a δ : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_gt : α + β + 2 < p)
    (_hαβ : 0 ≤ (p - 1) * α + β) (hδ1 : 1 < δ) (hδ2 : δ < (p - β - 1) / (p - α - β - 2))
    {f v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsEntireCauchySol (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v) :
    IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f
      (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) := by
  have hn : 1 ≤ n := hk1.trans hkn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; have hpβ1 : 0 < p - β - 1 := by linarith
  obtain ⟨_, hq, hθ, hτ⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  set γ : ℝ := (α + β + 2 - p) / (p - β - 1)
  have hsol1 := isCauchySolOn_of_isEntireCauchySol hsol one_pos
  have hasymp1 := cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol1
  have hasymp2 := cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol1
  rw [show (((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) -
      (n : ℝ) * (p - β - 1) / (k : ℝ) * (((k : ℝ) - 1) / (p - 1))) /
      ((n : ℝ) * (p - β - 1) / (k : ℝ))) = γ + 1 from by
    rw [piKHessian_tau_sub_theta_mul_q hk1 hkn hp]; dsimp only [γ]
    field_simp [hn_pos.ne', hk_pos.ne', hpβ1.ne']; ring] at hasymp1
  rw [show (((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) -
      (n : ℝ) * (p - β - 1) / (k : ℝ) * ((((k : ℝ) - 1) / (p - 1)) + 1)) /
      ((n : ℝ) * (p - β - 1) / (k : ℝ))) = γ from by
    have hd := piKHessian_theta_mul_q_add_one_sub_tau (n := n) (k := k) hk1 hkn (α := α) (β := β)
      hp
    rw [show (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1) -
      (n : ℝ) * (p - β - 1) / (k : ℝ) * (((k : ℝ) - 1) / (p - 1) + 1) =
      -((n : ℝ) * (p - α - β - 2) / k) by linarith]; dsimp only [γ]
    field_simp [hn_pos.ne', hk_pos.ne', hpβ1.ne']; ring] at hasymp2
  set L₁ := _; set L₂ := _
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := exists_rpow_bound_of_tendsto (L := L₁) hasymp1
  obtain ⟨r₂, hr₂, hr₂_bd⟩ := exists_rpow_bound_of_tendsto (L := L₂) hasymp2
  have hC₀ : 0 < max (|L₁| + 1) (|L₂| + 1) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hγ_gt : -1 < δ * γ := by
    have h1 : δ * (p - α - β - 2) < p - β - 1 := (lt_div_iff₀ (by linarith)).mp hδ2
    rw [show δ * γ = -(δ * (p - α - β - 2)) / (p - β - 1) by dsimp only [γ]; ring,
      lt_div_iff₀ hpβ1]; linarith
  have hsol' := hsol; rw [isEntireCauchySol_def] at hsol'; rw [isEntirePiKHessianSubsolW2_def]
  refine ⟨contDiff_radial_one hsol'.1 hsol'.2.2.2.1, contDiffOn_radial_two_compl_zero hsol'.2.1,
    memW2pLocRn_radial hn hδ1 hsol'.1 hsol'.2.1 hsol'.2.2.2.1 hγ_gt hC₀ (lt_min hr₁ hr₂)
      (fun r hr ↦ ?_), piKHessian_radial_nontrivial hn hsol, fun x hx ↦ ?_⟩
  · have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr.1 γ
    have h1 := hr₁_bd r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    rw [Real.rpow_add hr.1, Real.rpow_one, mul_comm (r ^ γ)] at h1
    have h1' : |deriv v r / r| ≤ (|L₁| + 1) * r ^ γ := by
      rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]; linarith
    exact ⟨(hr₂_bd r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hrγ.le),
      h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrγ.le)⟩
  · obtain ⟨hd, lam, hE, hc, hpde⟩ :=
    piKHessian_radial_pde_of_isCauchySolOn hk1 hkn hp hα hβ hf_cont
      hf_pos (isCauchySolOn_of_isEntireCauchySol hsol (by positivity : 0 < ‖x‖ +
        1)) hx (by linarith)
    exact ⟨hd, lam, hE, hc, hpde.ge⟩

/-- For any local solution `v` of (5.17) with `(p - 1) * α + β ≥ 0`, `pGrad p (fun x ↦ v ‖x‖)` is
`C^1` on `B_R(0)`. -/
theorem contDiffOn_pGrad_piKHessian_radial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a R : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hαβ : 0 ≤ (p - 1) * α + β)
    {f v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R) :
    ContDiffOn ℝ 1 (pGrad p (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖)) (Metric.ball 0 R) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  have hsol' := hsol; rw [isCauchySolOn_def] at hsol'; obtain ⟨hR, hc1, hc2, _, hd0, hpt⟩ := hsol'
  refine contDiffOn_pGrad_radial hR hp hc1 hc2 hd0 (fun r hr ↦ (hpt r hr).2.1) ?_
  rcases eq_or_lt_of_le hαβ with heq0 | hgt0
  · obtain ⟨hL2, hL1⟩ := lemma_2_2 hg_cont hg_pos hq hθ hC hτ hsol hp
      ((piKHessian_pGrad_critical_iff (n := n) (k := k) hk1 hkn (α := α) (β := β) hp).mp heq0.symm)
    exact ⟨_, hL1, hL2⟩
  · have hlim1 := cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    have hlim2 := cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    set θ := (n : ℝ) * (p - β - 1) / (k : ℝ); set q := ((k : ℝ) - 1) / (p - 1)
    set τ := (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)
    have hL₁_pos : 0 < _ * ((f a) ^ ((n : ℝ) / (k : ℝ)) / τ) ^ (1 / θ) :=
      mul_pos hC (Real.rpow_pos_of_pos (div_pos (hg_pos a) (by nlinarith)) _)
    have hexp : 0 < ((τ - θ * q) / θ) * (p - 1) - 1 := by
      rw [piKHessian_tau_sub_theta_mul_q (n := n) (k := k) hk1 hkn (p := p) (α := α) (β := β) hp,
        show ((n : ℝ) * (α + 1) / k / θ) * (p - 1) - 1 = ((p - 1) * α + β) / (p - β - 1) by
          dsimp only [θ]; field_simp [hn_pos.ne', hk_pos.ne', hpβ1.ne']; ring]
      exact div_pos hgt0 hpβ1
    have hrpow1 : Tendsto (fun r : ℝ ↦ r ^ (((τ - θ * q) / θ) * (p - 1) - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hexp.ne'] using ((Real.continuous_rpow_const hexp.le).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hexp2 : ((τ - θ * q) / θ) * (p - 2) + (τ - θ * (q + 1)) / θ =
        ((τ - θ * q) / θ) * (p - 1) - 1 := by
      rw [show (τ - θ * (q + 1)) / θ = (τ - θ * q) / θ - 1 by field_simp [hθ.ne']; ring]; ring
    refine ⟨0, ?_, ?_⟩
    · have hpow := ((Real.continuous_rpow_const hp1.le).continuousAt.tendsto.comp hlim1).mul hrpow1
      rw [mul_zero] at hpow; refine hpow.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      dsimp only [Function.comp_apply]
      rw [Real.div_rpow (hpt r hr).2.1.le (Real.rpow_nonneg hr.1.le _), ← Real.rpow_mul hr.1.le,
        Real.rpow_sub hr.1, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hr.1 _).ne', hr.1.ne']
    · have hprod := ((((Real.continuousAt_rpow_const _ (p - 2) (Or.inl hL₁_pos.ne')).tendsto.comp
        hlim1).const_mul (p - 1)).mul hlim2).mul (hexp2 ▸ hrpow1)
      rw [mul_zero] at hprod; refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      have hchain : deriv (fun t ↦ (deriv v t) ^ (p - 1)) r =
          (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r := by
        have h1 := ((hasDerivAt_deriv_of_contDiffOn hc2 hr).rpow_const (p := p - 1)
          (Or.inl (hpt r hr).2.1.ne')).deriv
        rw [show p - 1 - 1 = p - 2 by ring] at h1; linarith
      dsimp only [Function.comp_apply]
      rw [hchain, Real.div_rpow (hpt r hr).2.1.le (Real.rpow_nonneg hr.1.le _),
        ← Real.rpow_mul hr.1.le, Real.rpow_add hr.1]
      field_simp [(Real.rpow_pos_of_pos hr.1 _).ne']

/-! ### 3. Section 5.3 Comparison and Equivalence Lemmas (Lemmas 5.1 & 5.2) -/

/-- Lemma 5.1(i) (`arXiv:2601.05550`, §5.3): `u x ≤ v ‖x‖` on `B_R(0)` (`C^2` case). -/
theorem lemma_5_1_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (_hp_le : p ≤ α + β + 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntirePiKHessianSubsolC2 k p α β f u) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  rw [isEntirePiKHessianSubsolC2_def] at hu
  exact piKHessian_radial_comparison_contDiff2 (hk1.trans hkn) hk1 hkn hp hα hβ hf_cont hf_mono
    hf_pos hsol hblow hu.1 hu.2.2

/-- Lemma 5.1(ii) (`arXiv:2601.05550`, §5.3): `u x ≤ v ‖x‖` on `B_R(0)` (`W^{2,δ}_{loc}` case). -/
theorem lemma_5_1_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β δ : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (_hp_gt : α + β + 2 < p)
    (_hαβ : 0 ≤ (p - 1) * α + β) (hδ1 : 1 < δ) (_hδ2 : δ < (p - β - 1) / (p - α - β - 2))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  rw [isEntirePiKHessianSubsolW2_def] at hu
  exact piKHessian_radial_comparison (hk1.trans hkn) hk1 hkn hp hα hβ hf_cont hf_mono hf_pos hsol
    hblow hu.1 hu.2.1 hu.2.2.2.2

private lemma exists_entire_cauchy_of_piKHessian_comparison {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (u : Euc n → ℝ)
    (hcomp : ∀ (R : ℝ) (v : ℝ → ℝ),
      IsCauchySolOn (((n : ℝ) * (p - β - 1) /
        ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
        (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
        ((n : ℝ) * (p - β - 1) / (k : ℝ)) (u 0 - 1) (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R →
      Tendsto v (𝓝[<] R) atTop → ∀ x ∈ Metric.ball (0 : Euc n) R, u x ≤ v ‖x‖) :
    ∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v := by
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  rcases exists_maximal_cauchy_solution hg_cont (rpow_nk_mono hf_mono hf_pos) hg_pos hq hθ hC hτ
      (u 0 - 1) with ⟨v, hv⟩ | ⟨R, v, hsol, hblow⟩
  · exact ⟨u 0 - 1, v, hv⟩
  · have hle := hcomp R v hsol hblow; rw [isCauchySolOn_def] at hsol
    have h0 := hle 0 (Metric.mem_ball_self hsol.1); rw [norm_zero, hsol.2.2.2.1] at h0; linarith

/-- Lemma 5.2(i) (`arXiv:2601.05550`, §5.3): `p ≤ α + β + 2`, entire `C^2` subsolution iff
entire solution of (5.17). -/
theorem lemma_5_2_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_le : p ≤ α + β + 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k p α β f u) ↔
      ∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol (((n : ℝ) * (p - β - 1) /
        ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
        (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
        ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v :=
  ⟨fun ⟨u, hu⟩ ↦ exists_entire_cauchy_of_piKHessian_comparison hk1 hkn hp hα hβ hf_cont hf_mono
      hf_pos u fun _ _ hsol hblow ↦
        lemma_5_1_i hk1 hkn hp hα hβ hp_le hf_cont hf_mono hf_pos hsol hblow hu,
    fun ⟨_, _, hv⟩ ↦ ⟨_, isEntirePiKHessianSubsolC2_of_isEntireCauchySol hk1 hkn hp hα hβ hp_le
      hf_cont hf_pos hv⟩⟩

/-- Lemma 5.2(ii) (`arXiv:2601.05550`, §5.3): `p > α + β + 2`, entire `W^{2,δ}_{loc}` subsolution
iff entire solution of (5.17). -/
theorem lemma_5_2_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β δ : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_gt : α + β + 2 < p)
    (hαβ : 0 ≤ (p - 1) * α + β) (hδ1 : 1 < δ) (hδ2 : δ < (p - β - 1) / (p - α - β - 2))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u) ↔
      ∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol (((n : ℝ) * (p - β - 1) /
        ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
        (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
        ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v :=
  ⟨fun ⟨u, hu⟩ ↦ exists_entire_cauchy_of_piKHessian_comparison hk1 hkn hp hα hβ hf_cont hf_mono
      hf_pos u fun _ _ hsol hblow ↦
        lemma_5_1_ii hk1 hkn hp hα hβ hp_gt hαβ hδ1 hδ2 hf_cont hf_mono hf_pos hsol hblow hu,
    fun ⟨_, _, hv⟩ ↦ ⟨_, isEntirePiKHessianSubsolW2_of_isEntireCauchySol hk1 hkn hp hα hβ hp_gt
      hαβ hδ1 hδ2 hf_cont hf_pos hv⟩⟩

/-! ### 4. Keller–Osserman Theorems for $p$-$\Pi_k$-Hessian Equations (Theorems 5.1 & 5.2) -/

private lemma alpha_gt_neg_one_of_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {α : ℝ}
    (hα : (k : ℝ) / n - 1 ≤ α) : -1 < α :=
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  by linarith [div_pos hk_pos hn_pos]

private lemma theorem_5_1_core {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v) ↔
      SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) := by
  obtain ⟨hC, hq, hθ, _⟩ :=
    piKHessian_params_bounds hk1 hkn hp (alpha_gt_neg_one_of_ge hk1 hkn hα) hβ
  have hτ_ge := (piKHessian_supercritical_alpha_iff (n := n) (k := k) hk1 hkn (p := p) (α := α)
    (β := β) hp).mp hα
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  exact ⟨fun hex ↦ theorem_1_2_necessity hg_cont (rpow_nk_mono hf_mono hf_pos) hg_pos hq hθ hC hτ_ge
      hex, fun hKO ↦ ⟨0, theorem_1_2_sufficiency hg_cont (rpow_nk_mono hf_mono hf_pos) hg_pos hq hθ
      hC hτ_ge hKO 0⟩⟩

/-- Theorem 5.1(i) (`arXiv:2601.05550`, L1221–1231): `α ≥ k/n - 1`, `p ≤ α + β + 2`. -/
theorem theorem_5_1_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (hp_le : p ≤ α + β + 2) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k p α β f u) ↔
      SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) :=
  (lemma_5_2_i hk1 hkn hp (alpha_gt_neg_one_of_ge hk1 hkn hα) hβ hp_le hf_cont hf_mono
    hf_pos).trans (theorem_5_1_core hk1 hkn hp hα hβ hf_cont hf_mono hf_pos)

/-- Theorem 5.1(ii) (`arXiv:2601.05550`, L1221–1231): `α ≥ k/n - 1`, `p > α + β + 2`,
`0 ≤ (p - 1) * α + β`. -/
theorem theorem_5_1_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (hp_gt : α + β + 2 < p) (hαβ : 0 ≤ (p - 1) * α + β)
    (δ : ℝ) (hδ1 : 1 < δ) (hδ2 : δ < (p - β - 1) / (p - α - β - 2)) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u) ↔
      SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) :=
  (lemma_5_2_ii hk1 hkn hp (alpha_gt_neg_one_of_ge hk1 hkn hα) hβ hp_gt hαβ hδ1 hδ2 hf_cont
    hf_mono hf_pos).trans (theorem_5_1_core hk1 hkn hp hα hβ hf_cont hf_mono hf_pos)

/-- Theorem 5.1 (`arXiv:2601.05550`, L1221–1231): Keller–Osserman theorem when `α ≥ k / n - 1`. -/
theorem theorem_5_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k p α β f u) ↔
        SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)))) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u) ↔
          SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)))) :=
  ⟨theorem_5_1_i hk1 hkn hp hα hβ hf_cont hf_mono hf_pos,
    theorem_5_1_ii hk1 hkn hp hα hβ hf_cont hf_mono hf_pos⟩

/-- Theorem 5.2(a) (`arXiv:2601.05550`, L1237–1252): sufficiency for `-1 < α < k/n - 1`. -/
theorem theorem_5_2_a {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα1 : -1 < α) (hα2 : α < (k : ℝ) / n - 1) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (hKOw : ∃ ε ∈ Ioo 0 ((n : ℝ) * (α + 1) / k),
      SatisfiesKOWeighted ((n : ℝ) * (p - β - 1) / k)
        ((1 - ε) / ((n : ℝ) * (α + 1) / k - ε)) (fun t ↦ (f t) ^ ((n : ℝ) / k))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u ({0}ᶜ) ∧ (∃ x y, u x ≠ u y) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        DifferentiableAt ℝ (pGrad p u) x ∧
        ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
          lam ∈ PiKVecCone n k ∧ ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam) ∧
      (p ≤ α + β + 2 → IsEntirePiKHessianSubsolC2 k p α β f u) ∧
      (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
        ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u) := by
  obtain ⟨hC, hq, hθ, _⟩ := piKHessian_params_bounds hk1 hkn hp hα1 hβ
  obtain ⟨hτ_lo, hτ_hi⟩ := (piKHessian_subcritical_alpha_iff (n := n) (k := k) hk1 hkn (p := p)
    (α := α) (β := β) hp).mp ⟨hα1, hα2⟩
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  obtain ⟨v, hsol, _⟩ := theorem_1_3_a hg_cont (rpow_nk_mono hf_mono hf_pos) hg_pos hq hθ hC hτ_lo
    hτ_hi (by rwa [piKHessian_tau_sub_theta_mul_q hk1 hkn hp]) 0
  have hsol' := hsol; rw [isEntireCauchySol_def] at hsol'
  refine ⟨fun x ↦ v ‖x‖, contDiff_radial_one hsol'.1 hsol'.2.2.2.1,
    contDiffOn_radial_two_compl_zero hsol'.2.1, piKHessian_radial_nontrivial (hk1.trans hkn) hsol,
    fun x hx ↦ ?_, fun hp_le ↦ isEntirePiKHessianSubsolC2_of_isEntireCauchySol hk1 hkn hp hα1 hβ
      hp_le hf_cont hf_pos hsol, fun hp_gt hαβ δ hδ1 hδ2 ↦
      isEntirePiKHessianSubsolW2_of_isEntireCauchySol hk1 hkn hp hα1 hβ hp_gt hαβ hδ1 hδ2 hf_cont
        hf_pos hsol⟩
  obtain ⟨hd, lam, hE, hc, hpde⟩ := piKHessian_radial_pde_of_isCauchySolOn hk1 hkn hp hα1 hβ
    hf_cont hf_pos (isCauchySolOn_of_isEntireCauchySol hsol (by positivity : 0 < ‖x‖ + 1)) hx
    (by linarith)
  exact ⟨hd, lam, hE, hc, hpde.ge⟩

/-- Theorem 5.2(b) (`arXiv:2601.05550`, L1237–1252): necessity of (5.22) for `-1 < α < k/n - 1`. -/
theorem theorem_5_2_b {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα1 : -1 < α) (hα2 : α < (k : ℝ) / n - 1) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (hex : (p ≤ α + β + 2 ∧
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k p α β f u) ∨
      (α + β + 2 < p ∧ 0 ≤ (p - 1) * α + β ∧
        ∃ δ : ℝ, ∃ hδ1 : 1 < δ, δ < (p - β - 1) / (p - α - β - 2) ∧
          ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u)) :
    SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) := by
  obtain ⟨hC, hq, hθ, _⟩ := piKHessian_params_bounds hk1 hkn hp hα1 hβ
  obtain ⟨hτ_lo, hτ_hi⟩ := (piKHessian_subcritical_alpha_iff (n := n) (k := k) hk1 hkn (p := p)
    (α := α) (β := β) hp).mp ⟨hα1, hα2⟩
  obtain ⟨hg_cont, hg_pos⟩ := rpow_nk_props (n := n) (k := k) hf_cont hf_pos
  refine theorem_1_3_b hg_cont (rpow_nk_mono hf_mono hf_pos) hg_pos hq hθ hC hτ_lo hτ_hi ?_
  rcases hex with ⟨hp_le, hexu⟩ | ⟨hp_gt, hαβ, δ, hδ1, hδ2, hexu⟩
  · exact (lemma_5_2_i hk1 hkn hp hα1 hβ hp_le hf_cont hf_mono hf_pos).mp hexu
  · exact (lemma_5_2_ii hk1 hkn hp hα1 hβ hp_gt hαβ hδ1 hδ2 hf_cont hf_mono hf_pos).mp hexu

/-- Theorem 5.2 (`arXiv:2601.05550`, L1237–1252): combined sufficiency (a) and necessity (b). -/
theorem theorem_5_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα1 : -1 < α) (hα2 : α < (k : ℝ) / n - 1) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    ((∃ ε ∈ Ioo 0 ((n : ℝ) * (α + 1) / k),
        SatisfiesKOWeighted ((n : ℝ) * (p - β - 1) / k)
          ((1 - ε) / ((n : ℝ) * (α + 1) / k - ε)) (fun t ↦ (f t) ^ ((n : ℝ) / k))) →
      ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u ({0}ᶜ) ∧ (∃ x y, u x ≠ u y) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          DifferentiableAt ℝ (pGrad p u) x ∧
          ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
            lam ∈ PiKVecCone n k ∧
            ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam) ∧
        (p ≤ α + β + 2 → IsEntirePiKHessianSubsolC2 k p α β f u) ∧
        (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
          ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
            IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u)) ∧
    (((p ≤ α + β + 2 ∧
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k p α β f u) ∨
      (α + β + 2 < p ∧ 0 ≤ (p - 1) * α + β ∧
        ∃ δ : ℝ, ∃ hδ1 : 1 < δ, δ < (p - β - 1) / (p - α - β - 2) ∧
          ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le f u)) →
      SatisfiesKO ((n : ℝ) * (p - β - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k))) :=
  ⟨theorem_5_2_a hk1 hkn hp hα1 hα2 hβ hf_cont hf_mono hf_pos,
    theorem_5_2_b hk1 hkn hp hα1 hα2 hβ hf_cont hf_mono hf_pos⟩

/-! ### 5. Special Cases of Theorem 5.1 (Equations (5.6), (5.9), and (5.13)) -/

private lemma k_div_n_sub_one_le_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : (k : ℝ) / n - 1 ≤ 0 :=
  sub_nonpos.mpr ((div_le_one (Nat.cast_pos.mpr (hk1.trans hkn) : (0 : ℝ) < n)).mpr
    (by exact_mod_cast hkn))

/-- Special case (5.6) (`p = 2`, `α = β = 0`): $\tilde{\Pi}_k[u] = f(u)$ in $\mathbb{R}^n$. -/
theorem piKHessian_standard_eq_5_6 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k 2 0 0 f u) ↔
      SatisfiesKO ((n : ℝ) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) := by
  have h := theorem_5_1_i hk1 hkn (p := 2) (α := 0) (β := 0) one_lt_two
    (k_div_n_sub_one_le_zero hk1 hkn) (by norm_num) hf_cont hf_mono hf_pos (by norm_num)
  rwa [show (n : ℝ) * (2 - 0 - 1) / k = (n : ℝ) / k by ring] at h

/-- Special case (5.9) (`p = 2`, `α ≥ k / n - 1`, `β < 1`, `0 ≤ α + β`). -/
theorem piKHessian_degenerate_eq_5_9 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : ℝ} (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < 1) (hαβ : 0 ≤ α + β)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k 2 α β f u) ↔
      SatisfiesKO ((n : ℝ) * (1 - β) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) := by
  simpa [show (n : ℝ) * (2 - β - 1) / k = (n : ℝ) * (1 - β) / k by ring] using theorem_5_1_i hk1
    hkn (p := 2) (α := α) (β := β) one_lt_two hα (by linarith) hf_cont hf_mono hf_pos (by linarith)

/-- Special case (5.13), Case (i) (`α = β = 0`, `1 < p ≤ 2`). -/
theorem piKHessian_pHessian_eq_5_13_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolC2 k p 0 0 f u) ↔
      SatisfiesKO ((n : ℝ) * (p - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) := by
  simpa [show (n : ℝ) * (p - 0 - 1) / k = (n : ℝ) * (p - 1) / k by ring] using theorem_5_1_i hk1
    hkn (p := p) (α := 0) (β := 0) hp (k_div_n_sub_one_le_zero hk1 hkn) (by linarith) hf_cont
    hf_mono hf_pos (by linarith)

/-- Special case (5.13), Case (ii) (`α = β = 0`, `p > 2`, `δ ∈ (1, (p - 1) / (p - 2))`). -/
theorem piKHessian_pHessian_eq_5_13_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p δ : ℝ} (hp2 : 2 < p) (hδ1 : 1 < δ) (hδ2 : δ < (p - 1) / (p - 2))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntirePiKHessianSubsolW2 k p 0 0 δ hδ1.le f u) ↔
      SatisfiesKO ((n : ℝ) * (p - 1) / k) (fun t ↦ (f t) ^ ((n : ℝ) / k)) := by
  simpa [show (n : ℝ) * (p - 0 - 1) / k = (n : ℝ) * (p - 1) / k by ring] using theorem_5_1_ii hk1
    hkn (p := p) (α := 0) (β := 0) (by linarith) (k_div_n_sub_one_le_zero hk1 hkn) (by linarith)
    hf_cont hf_mono hf_pos (by linarith) (by norm_num) δ hδ1 (by simpa [sub_zero] using hδ2)

end Papers.arxiv_2601_05550
