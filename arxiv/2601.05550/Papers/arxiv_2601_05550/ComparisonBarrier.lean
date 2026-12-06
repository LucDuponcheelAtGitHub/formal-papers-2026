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

public import Papers.arxiv_2601_05550.LocalRegularity
public import Papers.arxiv_2601_05550.RadialSobolev

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed Radial Barrier and Comparison Principle (`arXiv:2601.05550`)

Constructs the perturbed radial barrier
$$\tilde{v}(r) = v(0) + \int_0^r C s^{-q}
  \left(\int_0^s t^{\tau - 1} \chi(t) g(v(t))\,dt\right)^{1/\theta} ds,$$
establishes its $C^2(0, R')$ regularity, monotonicity, $r_0 \to 0^+$ dominated-convergence
approximation, and exact radial $p$-$k$-Hessian and $p$-$\Pi_k$-Hessian PDE identities, and
proves the unified comparison theorems `kHessian_radial_comparison` and
`piKHessian_radial_comparison` (plus $C^2(\mathbb{R}^n)$ specializations) covering both
$C^2(\mathbb{R}^n)$ and singular $C^1(\mathbb{R}^n) \cap C^2(\mathbb{R}^n \setminus \{0\})$
subsolutions for all $n \ge 1$, $1 \le k \le n$, $p > 1$, $\alpha > -1$, and $\beta < p - 1$.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Cutoff Weight and Perturbed Radial Barrier -/

/-- Cutoff weight `χ`: constant `1 - ε` when `r₀ = 0`, and piecewise-linear ramp
`μ + (1 - ε - μ) * min 1 (max 0 ((t - r₀) / r₀))` when `r₀ ≠ 0`. -/
def barrierCutoff (ε μ r₀ t : ℝ) : ℝ :=
  if r₀ = 0 then 1 - ε else μ + (1 - ε - μ) * min 1 (max 0 ((t - r₀) / r₀))

/-- Definitional unfolding of `barrierCutoff`. -/
theorem barrierCutoff_def (ε μ r₀ t : ℝ) : barrierCutoff ε μ r₀ t =
    if r₀ = 0 then 1 - ε else μ + (1 - ε - μ) * min 1 (max 0 ((t - r₀) / r₀)) := by
  rw [barrierCutoff]

/-- At `r₀ = 0`, `barrierCutoff` reduces to the constant `1 - ε`. -/
@[simp] theorem barrierCutoff_zero (ε μ t : ℝ) : barrierCutoff ε μ 0 t = 1 - ε := by
  rw [barrierCutoff_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- For `r₀ > 0`, `barrierCutoff` evaluates to the piecewise-linear ramp from `μ` to `1 - ε`. -/
theorem barrierCutoff_of_pos (ε μ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (t : ℝ) :
    barrierCutoff ε μ r₀ t = μ + (1 - ε - μ) * min 1 (max 0 ((t - r₀) / r₀)) := by
  rw [barrierCutoff_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr₀.ne'

private lemma continuous_barrierCutoff (ε μ r₀ : ℝ) : Continuous (barrierCutoff ε μ r₀) := by
  by_cases hr₀ : r₀ = 0
  · subst hr₀; exact continuous_const.congr fun t ↦ (barrierCutoff_zero ε μ t).symm
  · refine Continuous.congr ?_ fun t ↦ (barrierCutoff_def ε μ r₀ t).symm
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hr₀]; fun_prop

private lemma barrierCutoff_bounds {ε μ r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hμ0 : 0 ≤ μ)
    (hμε : μ ≤ 1 - ε) (t : ℝ) :
    μ ≤ barrierCutoff ε μ r₀ t ∧ 0 ≤ barrierCutoff ε μ r₀ t ∧
      barrierCutoff ε 0 r₀ t ≤ barrierCutoff ε μ r₀ t ∧ barrierCutoff ε μ r₀ t ≤ 1 - ε := by
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · simp only [barrierCutoff_zero]; exact ⟨hμε, le_trans hμ0 hμε, le_rfl, le_rfl⟩
  · rw [barrierCutoff_of_pos _ _ hr₀_pos, barrierCutoff_of_pos _ _ hr₀_pos]
    set φ : ℝ := min 1 (max 0 ((t - r₀) / r₀))
    have hφ0 : 0 ≤ φ := le_min zero_le_one (le_max_left 0 _)
    have hφ1 : φ ≤ 1 := min_le_left 1 _
    have h1 := mul_nonneg (sub_nonneg.mpr hμε) hφ0
    have h2 := mul_nonneg hμ0 (sub_nonneg.mpr hφ1)
    have h3 := mul_nonneg (sub_nonneg.mpr hμε) (sub_nonneg.mpr hφ1)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma barrierCutoff_eq_mu_of_le {ε μ r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : t ≤ r₀) :
    barrierCutoff ε μ r₀ t = μ := by
  rw [barrierCutoff_of_pos _ _ hr₀]
  simp [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr₀.le)]

private lemma barrierCutoff_eq_one_sub_of_le {ε μ r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 2 * r₀ ≤ t) :
    barrierCutoff ε μ r₀ t = 1 - ε := by
  rw [barrierCutoff_of_pos _ _ hr₀]
  have hge : 1 ≤ (t - r₀) / r₀ := (one_le_div hr₀).mpr (by linarith)
  rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]; ring

/-- Perturbed radial barrier function associated with a Cauchy solution `v` and weight `χ`. -/
def perturbedBarrier (C q τ θ : ℝ) (χ g v : ℝ → ℝ) (r : ℝ) : ℝ :=
  v 0 + ∫ s in (0 : ℝ)..r,
    C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ)

/-- Definitional unfolding of `perturbedBarrier`. -/
theorem perturbedBarrier_def (C q τ θ : ℝ) (χ g v : ℝ → ℝ) (r : ℝ) :
    perturbedBarrier C q τ θ χ g v r = v 0 + ∫ s in (0 : ℝ)..r,
      C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ) := by
  rw [perturbedBarrier]

/-- At `r = 0`, `perturbedBarrier` agrees with `v 0`. -/
@[simp] theorem perturbedBarrier_zero (C q τ θ : ℝ) (χ g v : ℝ → ℝ) :
    perturbedBarrier C q τ θ χ g v 0 = v 0 := by
  rw [perturbedBarrier_def, intervalIntegral.integral_same, add_zero]

/-! ### 2. Integral Identities, Dominated Convergence, and $C^2$ Regularity -/

private lemma continuousOn_v_Icc {C q τ θ a R b : ℝ} {g v : ℝ → ℝ}
    (hsol : IsCauchySolOn C q τ θ a g v R) (hb : b < R) : ContinuousOn v (Icc 0 b) := by
  rw [isCauchySolOn_def] at hsol
  exact hsol.2.1.continuousOn.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hb⟩

private lemma intervalIntegrable_rpow_mul_cont {τ b : ℝ} {h : ℝ → ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ b) (hh : ContinuousOn h (Icc 0 b)) :
    IntervalIntegrable (fun t ↦ t ^ (τ - 1) * h t) volume 0 b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
    (by rwa [uIcc_of_le hb])

private lemma intervalIntegrable_perturbed_inner {C q τ θ a R R' b : ℝ} {χ g v : ℝ → ℝ}
    (hτ_pos : 0 < τ) (hR'R : R' < R) (hsol : IsCauchySolOn C q τ θ a g v R)
    (hg_cont : Continuous g) (hχ_cont : Continuous χ) (hb0 : 0 ≤ b) (hbR' : b ≤ R') :
    IntervalIntegrable (fun t ↦ t ^ (τ - 1) * χ t * g (v t)) volume 0 b :=
  (intervalIntegrable_rpow_mul_cont hτ_pos hb0 (hχ_cont.continuousOn.mul
    (hg_cont.comp_continuousOn (continuousOn_v_Icc hsol (lt_of_le_of_lt hbR' hR'R))))).congr
    fun _ _ ↦ (mul_assoc _ _ _).symm

private lemma continuousOn_perturbed_inner_Ioo {C q τ θ a R R' : ℝ} {χ g v : ℝ → ℝ}
    (hR'R : R' < R) (hsol : IsCauchySolOn C q τ θ a g v R)
    (hg_cont : Continuous g) (hχ_cont : Continuous χ) :
    ContinuousOn (fun t ↦ t ^ (τ - 1) * χ t * g (v t)) (Ioo 0 R') :=
  (ContinuousOn.mul (fun t (ht : t ∈ Ioo 0 R') ↦
      (Real.continuousAt_rpow_const t (τ - 1) (Or.inl ht.1.ne')).continuousWithinAt)
    hχ_cont.continuousOn).mul
    (hg_cont.comp_continuousOn ((continuousOn_v_Icc hsol hR'R).mono Ioo_subset_Icc_self))

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) :
    ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, f t) (Icc 0 b) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hf
    (by rw [uIcc_of_le hb]; exact ⟨le_rfl, hb⟩)
  rwa [uIcc_of_le hb] at h

private lemma perturbedJ_pos_and_hasDerivAt {C q τ θ a R R' r : ℝ} {χ g v : ℝ → ℝ}
    (hτ_pos : 0 < τ) (hR'R : R' < R) (hsol : IsCauchySolOn C q τ θ a g v R)
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (hχ_cont : Continuous χ)
    (hχ_pos : ∀ t ∈ Icc 0 R', 0 < χ t) (hr : r ∈ Ioo 0 R') :
    0 < (∫ t in (0 : ℝ)..r, t ^ (τ - 1) * χ t * g (v t)) ∧
      HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t))
        (r ^ (τ - 1) * χ r * g (v r)) r := by
  have hh : ContinuousOn (fun t ↦ χ t * g (v t)) (Icc 0 r) :=
    hχ_cont.continuousOn.mul
      (hg_cont.comp_continuousOn (continuousOn_v_Icc hsol (hr.2.trans hR'R)))
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.1.le) hh
  have hlow := intervalIntegral.integral_mono_on hr.1.le
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const (χ t₀ * g (v t₀)))
    (intervalIntegrable_rpow_mul_cont hτ_pos hr.1.le hh)
    fun t ht ↦ mul_le_mul_of_nonneg_left (hmin ht) (Real.rpow_nonneg ht.1 _)
  rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < τ - 1)),
    sub_add_cancel, Real.zero_rpow hτ_pos.ne', sub_zero, mul_comm] at hlow
  have h1 : 0 < ∫ t in (0 : ℝ)..r, t ^ (τ - 1) * (χ t * g (v t)) := by
    linarith [mul_pos (mul_pos (hχ_pos t₀ (Icc_subset_Icc_right hr.2.le ht₀)) (hg_pos (v t₀)))
      (div_pos (Real.rpow_pos_of_pos hr.1 τ) hτ_pos)]
  have hc := continuousOn_perturbed_inner_Ioo hR'R hsol hg_cont hχ_cont
  exact ⟨by simpa only [mul_assoc] using h1, intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_perturbed_inner hτ_pos hR'R hsol hg_cont hχ_cont hr.1.le hr.2.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (isOpen_Ioo.mem_nhds hr))⟩

private lemma cauchyRHS_continuousOn_and_integral {C q τ θ a R R' : ℝ} {g v : ℝ → ℝ}
    (hθ : 0 < θ) (hR'R : R' < R) (hsol : IsCauchySolOn C q τ θ a g v R) :
    ContinuousOn (cauchyRHS C q τ θ g v) (Icc 0 R') ∧
      ∀ r ∈ Icc 0 R', ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s = v r - v 0 := by
  rw [isCauchySolOn_def] at hsol; obtain ⟨_, hc1, hc2, _, hd0, hpt⟩ := hsol
  have hsub : Icc 0 R' ⊆ Ico 0 R := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hR'R⟩
  have hd_cont : ContinuousOn (derivWithin v (Ico 0 R)) (Ico 0 R) := by
    have h1 := hc1
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R), Nat.cast_zero, contDiffOn_zero] at h1
    exact h1.2.2
  have heq : EqOn (derivWithin v (Ico 0 R)) (cauchyRHS C q τ θ g v) (Icc 0 R') := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hd0, cauchyRHS_def, intervalIntegral.integral_same,
        Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero]
    · have hs_ioo : s ∈ Ioo 0 R := ⟨hs_pos, lt_of_le_of_lt hs.2 hR'R⟩
      rw [derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_ioo) Ioo_subset_Ico_self)]
      exact (hpt s hs_ioo).1
  have hG_cont : ContinuousOn (cauchyRHS C q τ θ g v) (Icc 0 R') :=
    (hd_cont.mono hsub).congr heq.symm
  refine ⟨hG_cont, fun r hr ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hc1.continuousOn.mono fun s hs ↦ hsub ⟨hs.1, hs.2.trans hr.2⟩) (fun s hs ↦ ?_)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hr.1]; exact hG_cont.mono (Icc_subset_Icc_right hr.2)))⟩
  have hs_ioo : s ∈ Ioo 0 R := ⟨hs.1, lt_of_lt_of_le hs.2 (hr.2.trans hR'R.le)⟩
  have hdiff :=
    ((hc2.contDiffAt (isOpen_Ioo.mem_nhds hs_ioo)).differentiableAt (by norm_num)).hasDerivAt
  rwa [(hpt s hs_ioo).1] at hdiff

private lemma continuousOn_perturbedIntegrand {C q τ θ a R R' : ℝ} {χ g v : ℝ → ℝ}
    (hθ : 0 < θ) (hτ_pos : 0 < τ) (hR'R : R' < R)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hg_cont : Continuous g) (hχ_cont : Continuous χ)
    {b : ℝ} (hb : b ∈ Icc 0 R') :
    ContinuousOn
      (fun s ↦ C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ))
      (Ioc 0 b) :=
  (ContinuousOn.mul continuousOn_const fun s (hs : s ∈ Ioc 0 b) ↦
    (Real.continuousAt_rpow_const s (-q) (Or.inl hs.1.ne')).continuousWithinAt).mul
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / θ)).comp_continuousOn
      ((continuousOn_primitive_Icc hb.1 (intervalIntegrable_perturbed_inner
        hτ_pos hR'R hsol hg_cont hχ_cont hb.1 hb.2)).mono Ioc_subset_Icc_self))

private lemma integral_rpow_mul_cutoff_le {C q τ θ a R R' s : ℝ} (M : ℝ) {χ₁ χ₂ g v : ℝ → ℝ}
    (hτ_pos : 0 < τ) (hR'R : R' < R) (hsol : IsCauchySolOn C q τ θ a g v R)
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂)
    (hs : s ∈ Icc 0 R') (hle : ∀ t ∈ Icc 0 R', χ₁ t ≤ M * χ₂ t) :
    (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ₁ t * g (v t)) ≤
      M * ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ₂ t * g (v t) := by
  have hmono := intervalIntegral.integral_mono_on hs.1
    (intervalIntegrable_perturbed_inner hτ_pos hR'R hsol hg_cont hχ₁ hs.1 hs.2)
    ((intervalIntegrable_perturbed_inner hτ_pos hR'R hsol hg_cont hχ₂ hs.1 hs.2).const_mul M)
    fun t ht ↦ by
      have hnn := mul_nonneg (Real.rpow_nonneg ht.1 (τ - 1)) (hg_pos (v t)).le
      nlinarith [hle t ⟨ht.1, ht.2.trans hs.2⟩]
  rwa [intervalIntegral.integral_const_mul] at hmono

private lemma norm_perturbedIntegrand_le {C q τ θ a R R' s Mχ : ℝ} {χ g v : ℝ → ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hτ_pos : 0 < τ) (hR'R : R' < R)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hχ_cont : Continuous χ) (hMχ : 0 ≤ Mχ) (hχ0 : ∀ t ∈ Icc 0 R', 0 ≤ χ t)
    (hχM : ∀ t ∈ Icc 0 R', χ t ≤ Mχ) (hs : s ∈ Ioc 0 R') :
    ‖C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ)‖ ≤
      Mχ ^ (1 / θ) * cauchyRHS C q τ θ g v s := by
  have hJ_nn : 0 ≤ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t) :=
    intervalIntegral.integral_nonneg hs.1.le fun t ht ↦ mul_nonneg (mul_nonneg
      (Real.rpow_nonneg ht.1 _) (hχ0 t ⟨ht.1, ht.2.trans hs.2⟩)) (hg_pos _).le
  have hJ_le : (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ≤
      Mχ * ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * g (v t) := by
    simpa only [mul_one] using integral_rpow_mul_cutoff_le Mχ hτ_pos hR'R hsol hg_cont hg_pos
      hχ_cont continuous_const ⟨hs.1.le, hs.2⟩ (fun t ht ↦ (hχM t ht).trans_eq (mul_one Mχ).symm)
  have hJ0_nn : 0 ≤ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * g (v t) :=
    intervalIntegral.integral_nonneg hs.1.le fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1 _) (hg_pos _).le
  have hF_nn : 0 ≤ C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ) :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg hJ_nn _)
  rw [Real.norm_eq_abs, abs_of_nonneg hF_nn, cauchyRHS_def]
  have hpow := (Real.rpow_le_rpow hJ_nn hJ_le (by positivity : 0 ≤ 1 / θ)).trans_eq
    (Real.mul_rpow hMχ hJ0_nn)
  nlinarith [mul_nonneg hC.le (Real.rpow_nonneg hs.1.le (-q))]

private lemma intervalIntegrable_perturbedIntegrand {C q τ θ a R R' : ℝ} {χ g v : ℝ → ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hτ_pos : 0 < τ) (hR'R : R' < R)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hχ_cont : Continuous χ) {Mχ : ℝ} (hMχ : 0 ≤ Mχ)
    (hχ_bd : ∀ t ∈ Icc 0 R', 0 ≤ χ t ∧ χ t ≤ Mχ) {r : ℝ} (hr : r ∈ Icc 0 R') :
    IntervalIntegrable
      (fun s ↦ C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ))
      volume 0 r := by
  have hG_int : IntegrableOn (fun s ↦ Mχ ^ (1 / θ) * cauchyRHS C q τ θ g v s) (Ioc 0 r) volume :=
    ((continuousOn_const.mul ((cauchyRHS_continuousOn_and_integral hθ hR'R hsol).1.mono
      (Icc_subset_Icc_right hr.2))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1]
  refine hG_int.mono' ((continuousOn_perturbedIntegrand (C := C) (q := q) hθ hτ_pos hR'R hsol
    hg_cont hχ_cont hr).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact norm_perturbedIntegrand_le hC hθ hτ_pos hR'R hsol hg_cont hg_pos hχ_cont hMχ
    (fun t ht ↦ (hχ_bd t ht).1) (fun t ht ↦ (hχ_bd t ht).2) ⟨hs.1, hs.2.trans hr.2⟩

private lemma perturbedBarrier_eq_scaled_of_const_on {C q τ θ a R R' c r : ℝ} {χ g v : ℝ → ℝ}
    (hθ : 0 < θ) (hR'R : R' < R) (hsol : IsCauchySolOn C q τ θ a g v R) (hg_pos : ∀ t, 0 < g t)
    (hc : 0 ≤ c) (hr : r ∈ Icc 0 R') (hχ_eq : ∀ t ∈ Icc 0 r, χ t = c) :
    perturbedBarrier C q τ θ χ g v r = v 0 + c ^ (1 / θ) * (v r - v 0) := by
  rw [perturbedBarrier_def]
  have hint_eq : ∫ s in (0 : ℝ)..r,
      C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ) =
      c ^ (1 / θ) * ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hr.1] at hs
    have hinner : ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t) =
        c * ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * g (v t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hs.1] at ht; rw [hχ_eq t ⟨ht.1, ht.2.trans hs.2⟩]; ring
    have hJ0_nn : 0 ≤ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * g (v t) :=
      intervalIntegral.integral_nonneg hs.1 fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1 _) (hg_pos _).le
    rw [hinner, Real.mul_rpow hc hJ0_nn, cauchyRHS_def]; ring
  rw [hint_eq, (cauchyRHS_continuousOn_and_integral hθ hR'R hsol).2 r hr]

/-- As `r₀ → 0⁺`, `perturbedBarrier C q τ θ (barrierCutoff ε 0 r₀) g v R'` converges to
`v 0 + (1 - ε) ^ (1 / θ) * (v R' - v 0)` by Dominated Convergence on `[0, R']`. -/
theorem tendsto_perturbedBarrier_zero_nhdsGT {C q τ θ a R R' ε : ℝ} {g v : ℝ → ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hτ_pos : 0 < τ) (hR'0 : 0 < R') (hR'R : R' < R)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) :
    Tendsto (fun r₀ ↦ perturbedBarrier C q τ θ (barrierCutoff ε 0 r₀) g v R')
      (𝓝[>] 0) (𝓝 (v 0 + (1 - ε) ^ (1 / θ) * (v R' - v 0))) := by
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  have h1ε_le1 : 1 - ε ≤ 1 := sub_le_self 1 hε0.le
  rw [Filter.tendsto_iff_seq_tendsto]; intro u hu
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hu).2
  let u' : ℕ → ℝ := fun m ↦ u (m + M₀)
  have hu'_pos : ∀ m, 0 < u' m := fun m ↦ hM₀ (m + M₀) (Nat.le_add_left M₀ m)
  have hu'_lim : Tendsto u' atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hu).1.comp (tendsto_add_atTop_nat M₀)
  have hinner_lim : ∀ s ∈ Ioc 0 R',
      Tendsto (fun m ↦ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * barrierCutoff ε 0 (u' m) t * g (v t))
        atTop (𝓝 (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * (1 - ε) * g (v t))) := by
    intro s hs; simp_rw [intervalIntegral.integral_of_le hs.1.le]
    have hv_c := hg_cont.comp_continuousOn (continuousOn_v_Icc hsol (lt_of_le_of_lt hs.2 hR'R))
    refine tendsto_integral_of_dominated_convergence (fun t ↦ t ^ (τ - 1) * g (v t))
      (fun m ↦ ContinuousOn.aestronglyMeasurable (fun t (ht : t ∈ Ioc 0 s) ↦
        (((Real.continuousAt_rpow_const t (τ - 1) (Or.inl ht.1.ne')).continuousWithinAt).mul
          ((continuous_barrierCutoff ε 0 (u' m)).continuousAt.continuousWithinAt)).mul
          (hv_c.mono Ioc_subset_Icc_self t ht)) measurableSet_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mp
        (intervalIntegrable_rpow_mul_cont hτ_pos hs.1.le hv_c)) (fun m ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hbd := barrierCutoff_bounds (hu'_pos m).le le_rfl h1ε_nn t
      have hnn := mul_nonneg (Real.rpow_nonneg ht.1.le (τ - 1)) (hg_pos (v t)).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hbd.2.1])]; nlinarith [hbd.2.2.2]
    · rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
      exact tendsto_const_nhds.congr' ((hu'_lim.eventually (gt_mem_nhds (half_pos ht.1))).mono
        fun m hm ↦ by dsimp only; rw [barrierCutoff_eq_one_sub_of_le (hu'_pos m) (by linarith)])
  have houter_lim :
      Tendsto (fun m ↦ ∫ s in (0 : ℝ)..R', C * s ^ (-q) *
        (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * barrierCutoff ε 0 (u' m) t * g (v t)) ^ (1 / θ))
        atTop (𝓝 (∫ s in (0 : ℝ)..R',
          C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * (1 - ε) * g (v t)) ^ (1 / θ))) := by
    simp_rw [intervalIntegral.integral_of_le hR'0.le]
    refine tendsto_integral_of_dominated_convergence (cauchyRHS C q τ θ g v) (fun m ↦
      (continuousOn_perturbedIntegrand (C := C) (q := q) hθ hτ_pos hR'R hsol hg_cont
        (continuous_barrierCutoff ε 0 (u' m)) ⟨hR'0.le, le_rfl⟩).aestronglyMeasurable
        measurableSet_Ioc)
      ((cauchyRHS_continuousOn_and_integral hθ hR'R hsol).1.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (fun m ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [Real.one_rpow, one_mul] using norm_perturbedIntegrand_le hC hθ hτ_pos hR'R hsol
        hg_cont hg_pos (continuous_barrierCutoff ε 0 (u' m)) zero_le_one
        (fun t _ ↦ (barrierCutoff_bounds (hu'_pos m).le le_rfl h1ε_nn t).2.1)
        (fun t _ ↦ (barrierCutoff_bounds (hu'_pos m).le le_rfl h1ε_nn t).2.2.2.trans h1ε_le1) hs
    · rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with s hs
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / θ)).continuousAt.tendsto.comp
        (hinner_lim s hs)).const_mul (C * s ^ (-q))
  have heq_target := perturbedBarrier_eq_scaled_of_const_on hθ hR'R hsol hg_pos h1ε_nn
    ⟨hR'0.le, le_rfl⟩ (fun _ _ ↦ rfl)
  rw [perturbedBarrier_def] at heq_target
  have hlim_v : Tendsto (fun m ↦ perturbedBarrier C q τ θ (barrierCutoff ε 0 (u' m)) g v R')
      atTop (𝓝 (v 0 + (1 - ε) ^ (1 / θ) * (v R' - v 0))) := by
    simpa only [perturbedBarrier_def, heq_target] using houter_lim.const_add (v 0)
  exact (tendsto_add_atTop_iff_nat M₀).mp hlim_v

private lemma perturbedBarrier_uniform_lower {C q τ θ a R R' ε μ r₀ r : ℝ} {g v : ℝ → ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hτ_pos : 0 < τ) (hR'0 : 0 < R') (hR'R : R' < R)
    (hε1 : ε < 1) (hr₀ : 0 ≤ r₀) (hμ0 : 0 ≤ μ) (hμε : μ ≤ 1 - ε)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hr : r ∈ Icc 0 R') :
    (v 0 + (1 - ε) ^ (1 / θ) * (v r - v 0)) -
        perturbedBarrier C q τ θ (barrierCutoff ε μ r₀) g v r ≤
      (v 0 + (1 - ε) ^ (1 / θ) * (v R' - v 0)) -
        perturbedBarrier C q τ θ (barrierCutoff ε 0 r₀) g v R' := by
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  let F : (ℝ → ℝ) → ℝ → ℝ := fun χ s ↦
    C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ)
  have hint_of : ∀ {χ}, Continuous χ → (∀ t, 0 ≤ χ t ∧ χ t ≤ 1 - ε) →
      ∀ b ∈ Icc 0 R', IntervalIntegrable (F χ) volume 0 b := fun hχ hbd b hb ↦
    intervalIntegrable_perturbedIntegrand hC hθ hτ_pos hR'R hsol hg_cont hg_pos hχ h1ε_nn
      (fun t _ ↦ hbd t) hb
  have hF_mono : ∀ (χ₁ χ₂ : ℝ → ℝ), Continuous χ₁ → Continuous χ₂ → (∀ t, 0 ≤ χ₁ t) →
      (∀ t, χ₁ t ≤ χ₂ t) → ∀ s ∈ Icc 0 R', F χ₁ s ≤ F χ₂ s := fun χ₁ χ₂ hχ₁ hχ₂ hnn hle s hs ↦ by
    have hJ₁ : 0 ≤ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ₁ t * g (v t) :=
      intervalIntegral.integral_nonneg hs.1 fun t ht ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1 _) (hnn t)) (hg_pos _).le
    have hJle := integral_rpow_mul_cutoff_le 1 hτ_pos hR'R hsol hg_cont hg_pos hχ₁ hχ₂ hs
      (fun t _ ↦ (hle t).trans_eq (one_mul _).symm)
    rw [one_mul] at hJle
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hJ₁ hJle (by positivity))
      (mul_nonneg hC.le (Real.rpow_nonneg hs.1 _))
  have hint_eps := hint_of continuous_const (fun _ ↦ ⟨h1ε_nn, le_rfl⟩)
  have hint_mu := hint_of (continuous_barrierCutoff ε μ r₀) fun t ↦
    ⟨(barrierCutoff_bounds hr₀ hμ0 hμε t).2.1, (barrierCutoff_bounds hr₀ hμ0 hμε t).2.2.2⟩
  have hint_zero := hint_of (continuous_barrierCutoff ε 0 r₀) fun t ↦
    ⟨(barrierCutoff_bounds hr₀ le_rfl h1ε_nn t).2.1,
      (barrierCutoff_bounds hr₀ le_rfl h1ε_nn t).2.2.2⟩
  have h1 : (∫ s in (0 : ℝ)..r, F (fun _ ↦ 1 - ε) s) -
      (∫ s in (0 : ℝ)..r, F (barrierCutoff ε μ r₀) s) ≤
      (∫ s in (0 : ℝ)..R', F (fun _ ↦ 1 - ε) s) -
      (∫ s in (0 : ℝ)..R', F (barrierCutoff ε μ r₀) s) := by
    rw [← intervalIntegral.integral_sub (hint_eps r hr) (hint_mu r hr),
      ← intervalIntegral.integral_sub (hint_eps R' ⟨hR'0.le, le_rfl⟩)
        (hint_mu R' ⟨hR'0.le, le_rfl⟩)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hint_eps r hr).sub (hint_mu r hr))
      (((hint_eps R' ⟨hR'0.le, le_rfl⟩).sub (hint_mu R' ⟨hR'0.le, le_rfl⟩)).mono_set
        (by rw [uIcc_of_le hR'0.le, uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1))
    have hnn : 0 ≤ ∫ s in r..R', (F (fun _ ↦ 1 - ε) s - F (barrierCutoff ε μ r₀) s) :=
      intervalIntegral.integral_nonneg hr.2 fun s hs ↦ sub_nonneg.mpr
        (hF_mono _ _ (continuous_barrierCutoff ε μ r₀) continuous_const
          (fun t ↦ (barrierCutoff_bounds hr₀ hμ0 hμε t).2.1)
          (fun t ↦ (barrierCutoff_bounds hr₀ hμ0 hμε t).2.2.2) s ⟨hr.1.trans hs.1, hs.2⟩)
    linarith
  have h2 : ∫ s in (0 : ℝ)..R', F (barrierCutoff ε 0 r₀) s ≤
      ∫ s in (0 : ℝ)..R', F (barrierCutoff ε μ r₀) s :=
    intervalIntegral.integral_mono_on hR'0.le (hint_zero R' ⟨hR'0.le, le_rfl⟩)
      (hint_mu R' ⟨hR'0.le, le_rfl⟩) (hF_mono _ _ (continuous_barrierCutoff ε 0 r₀)
        (continuous_barrierCutoff ε μ r₀)
        (fun t ↦ (barrierCutoff_bounds hr₀ le_rfl h1ε_nn t).2.1)
        (fun t ↦ (barrierCutoff_bounds hr₀ hμ0 hμε t).2.2.1))
  have heq_r := perturbedBarrier_eq_scaled_of_const_on hθ hR'R hsol hg_pos h1ε_nn hr fun _ _ ↦ rfl
  have heq_R' := perturbedBarrier_eq_scaled_of_const_on hθ hR'R hsol hg_pos h1ε_nn
    ⟨hR'0.le, le_rfl⟩ fun _ _ ↦ rfl
  simp only [perturbedBarrier_def] at heq_r heq_R' ⊢; linarith

/-- Regularity and derivative of `perturbedBarrier` on `(0, R')` when `χ > 0` on `[0, R']`. -/
theorem perturbedBarrier_reg_and_deriv {C q τ θ a R R' : ℝ} {χ g v : ℝ → ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hτ_pos : 0 < τ) (hR'0 : 0 < R') (hR'R : R' < R)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hχ_cont : Continuous χ) (hχ_pos : ∀ t ∈ Icc 0 R', 0 < χ t) :
    ContDiffOn ℝ 2 (perturbedBarrier C q τ θ χ g v) (Ioo 0 R') ∧
      (∀ r ∈ Ioo 0 R', HasDerivAt (perturbedBarrier C q τ θ χ g v)
        (C * r ^ (-q) * (∫ t in (0 : ℝ)..r, t ^ (τ - 1) * χ t * g (v t)) ^ (1 / θ)) r) ∧
      (∀ r ∈ Ioo 0 R', 0 < deriv (perturbedBarrier C q τ θ χ g v) r) := by
  obtain ⟨Mχ, hMχ_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ_cont.continuousOn (s := Icc 0 R'))
  have hχ_bd : ∀ t ∈ Icc 0 R', 0 ≤ χ t ∧ χ t ≤ max Mχ 0 := fun t ht ↦
    ⟨(hχ_pos t ht).le, (le_abs_self (χ t)).trans ((hMχ_max t ht).trans (le_max_left _ _))⟩
  let J : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)
  let F : ℝ → ℝ := fun s ↦ C * s ^ (-q) * (J s) ^ (1 / θ)
  have hJ_prop : ∀ r ∈ Ioo 0 R', 0 < J r ∧ HasDerivAt J (r ^ (τ - 1) * χ r * g (v r)) r :=
    fun r hr ↦ perturbedJ_pos_and_hasDerivAt hτ_pos hR'R hsol hg_cont hg_pos hχ_cont hχ_pos hr
  have hF_cont : ContinuousOn F (Ioo 0 R') :=
    (continuousOn_perturbedIntegrand (C := C) (q := q) hθ hτ_pos hR'R hsol hg_cont hχ_cont
      ⟨hR'0.le, le_rfl⟩).mono Ioo_subset_Ioc_self
  have hv_deriv : ∀ r ∈ Ioo 0 R', HasDerivAt (perturbedBarrier C q τ θ χ g v) (F r) r :=
    fun r hr ↦ (intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_perturbedIntegrand hC hθ hτ_pos hR'R hsol hg_cont hg_pos hχ_cont
        (le_max_right Mχ 0) hχ_bd (Ioo_subset_Icc_self hr))
      (hF_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hF_cont.continuousAt (isOpen_Ioo.mem_nhds hr))).const_add (v 0)
  have hv_pos : ∀ r ∈ Ioo 0 R', 0 < deriv (perturbedBarrier C q τ θ χ g v) r := fun r hr ↦ by
    rw [(hv_deriv r hr).deriv]
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hr.1 _))
      (Real.rpow_pos_of_pos (hJ_prop r hr).1 _)
  have hJ_c1 : ContDiffOn ℝ 1 J (Ioo 0 R') := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn, Nat.cast_zero, contDiffOn_zero]
    exact ⟨fun r hr ↦ (hJ_prop r hr).2.differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, (continuousOn_perturbed_inner_Ioo hR'R hsol hg_cont hχ_cont).congr
        fun r hr ↦ by rw [derivWithin_of_isOpen isOpen_Ioo hr, (hJ_prop r hr).2.deriv]⟩
  have hF_c1 : ContDiffOn ℝ 1 F (Ioo 0 R') := fun r hr ↦
    ((contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl hr.1.ne'))).mul
      ((Real.contDiffAt_rpow_const (Or.inl (hJ_prop r hr).1.ne')).comp r
        (hJ_c1.contDiffAt (isOpen_Ioo.mem_nhds hr)))).contDiffWithinAt
  have hv_c2 : ContDiffOn ℝ 2 (perturbedBarrier C q τ θ χ g v) (Ioo 0 R') := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    exact ⟨fun r hr ↦ (hv_deriv r hr).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hF_c1.congr fun r hr ↦ by
        rw [derivWithin_of_isOpen isOpen_Ioo hr, (hv_deriv r hr).deriv]⟩
  exact ⟨hv_c2, hv_deriv, hv_pos⟩

/-! ### 3. Exact Radial PDE Identities for the Perturbed Barrier -/

private lemma rpow_three_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℝ) :
    (a * b * c) ^ r = a ^ r * b ^ r * c ^ r := by
  rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]

private lemma rpow_prod_combine {C r J a₁ b₁ c₁ w₁ a₂ b₂ c₂ w₂ : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hJ : 0 < J) :
    (C ^ a₁ * r ^ b₁ * J ^ c₁) ^ w₁ * (C ^ a₂ * r ^ b₂ * J ^ c₂) ^ w₂ =
      C ^ (a₁ * w₁ + a₂ * w₂) * r ^ (b₁ * w₁ + b₂ * w₂) * J ^ (c₁ * w₁ + c₂ * w₂) := by
  rw [rpow_three_mul (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg hJ.le _),
    rpow_three_mul (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg hJ.le _),
    ← Real.rpow_mul hC.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hJ.le,
    ← Real.rpow_mul hC.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hJ.le]
  calc C ^ (a₁ * w₁) * r ^ (b₁ * w₁) * J ^ (c₁ * w₁) *
        (C ^ (a₂ * w₂) * r ^ (b₂ * w₂) * J ^ (c₂ * w₂))
      = (C ^ (a₁ * w₁) * C ^ (a₂ * w₂)) * (r ^ (b₁ * w₁) * r ^ (b₂ * w₂)) *
          (J ^ (c₁ * w₁) * J ^ (c₂ * w₂)) := by ring
    _ = _ := by rw [← Real.rpow_add hC, ← Real.rpow_add hr, ← Real.rpow_add hJ]

private lemma QP_rpow_combine {C r J p q τ θ a b : ℝ} (hC : 0 < C) (hr : 0 < r) (hJ : 0 < J) :
    (C ^ (p - 1) * r ^ (τ - q * (p - 1) - 1) * J ^ ((p - 1) / θ - 1)) ^ a *
      (C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ)) ^ b =
      C ^ ((a + b) * (p - 1)) * r ^ (a * τ - (a + b) * (q * (p - 1) + 1)) *
        J ^ ((a + b) * ((p - 1) / θ) - a) := by
  rw [rpow_prod_combine hC hr hJ, show (p - 1) * a + (p - 1) * b = (a + b) * (p - 1) by ring,
    show (τ - q * (p - 1) - 1) * a + (-q * (p - 1) - 1) * b =
      a * τ - (a + b) * (q * (p - 1) + 1) by ring,
    show ((p - 1) / θ - 1) * a + ((p - 1) / θ) * b = (a + b) * ((p - 1) / θ) - a by ring]

private lemma grad_rpow_factor {C r J q θ α β : ℝ} (hC : 0 < C) (hr : 0 < r) (hJ : 0 < J) :
    C ^ β * r ^ (α - q * β) * J ^ (β / θ) =
      r ^ α * (C * r ^ (-q) * J ^ (1 / θ)) ^ β := by
  rw [rpow_three_mul hC.le (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hJ.le _),
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hJ.le, one_div_mul_eq_div,
    show α - q * β = α + -q * β by ring, Real.rpow_add hr]
  ring

private lemma choose_ratios {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) - k) * (Nat.choose (n - 1) (k - 1) : ℝ) =
        (k : ℝ) * (Nat.choose (n - 1) k : ℝ) ∧
      (Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) = (k : ℝ) / (n : ℝ) ∧
      (Nat.choose (n - 1) k : ℝ) / (Nat.choose n k : ℝ) = ((n : ℝ) - k) / (n : ℝ) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc_pos : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn
  have h1R : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (Nat.choose n k : ℝ) * (k : ℝ) := by
    exact_mod_cast (by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rwa [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk1] at h)
  have h2R : (Nat.choose n k : ℝ) =
      (Nat.choose (n - 1) (k - 1) : ℝ) + (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_succ_succ (n - 1) (k - 1)
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk1] at h; exact h)
  have r1 : (Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) = (k : ℝ) / (n : ℝ) := by
    rw [div_eq_div_iff hc_pos.ne' hn_pos.ne']; linarith
  have r2 : (Nat.choose (n - 1) k : ℝ) / (Nat.choose n k : ℝ) = ((n : ℝ) - k) / (n : ℝ) := by
    rw [show (Nat.choose (n - 1) k : ℝ) =
        (Nat.choose n k : ℝ) - (Nat.choose (n - 1) (k - 1) : ℝ) by linarith,
      sub_div, div_self hc_pos.ne', r1, sub_div, div_self hn_pos.ne']
  exact ⟨by rw [h2R] at h1R; linarith, r1, r2⟩

private lemma kHessian_params_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) :
    let C := ((k : ℝ) * (p - β - 1) /
      ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1)))
    let q := ((n : ℝ) - k) / ((k : ℝ) * (p - 1))
    let τ := (k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n
    let θ := (k : ℝ) * (p - β - 1)
    0 < C ∧ 0 ≤ q ∧ 0 < θ ∧ q * θ < τ := by
  intro C q τ θ
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  have hch_pos : (0 : ℝ) < Nat.choose (n - 1) (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hsub : τ - q * θ = (k : ℝ) * (α + 1) := by
    dsimp only [τ, q, θ]; field_simp [hk_pos.ne', hp1.ne', hpβ1.ne']; ring
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn)) (by positivity),
    mul_pos hk_pos hpβ1, by linarith [mul_pos hk_pos (by linarith : 0 < α + 1)]⟩

private lemma piKHessian_params_pos {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) :
    let C := ((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1)))
    let q := ((k : ℝ) - 1) / (p - 1)
    let τ := (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)
    let θ := (n : ℝ) * (p - β - 1) / (k : ℝ)
    0 < C ∧ 0 ≤ q ∧ 0 < θ ∧ q * θ < τ := by
  intro C q τ θ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  have hsub : τ - q * θ = (n : ℝ) * (α + 1) / k := by
    dsimp only [τ, q, θ]; field_simp [hn_pos.ne', hk_pos.ne', hp1.ne', hpβ1.ne']; ring
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk1)) hp1.le,
    div_pos (mul_pos hn_pos hpβ1) hk_pos,
    by linarith [div_pos (mul_pos hn_pos (by linarith : 0 < α + 1)) hk_pos]⟩

private lemma perturbedBarrier_radial_pde_terms {n : ℕ} (hn : 1 ≤ n)
    {p C q τ θ a R R' : ℝ} (hp : 1 < p) (hC : 0 < C) (hθ : 0 < θ) (hτ_pos : 0 < τ)
    (hR'0 : 0 < R') (hR'R : R' < R) {χ g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hχ_cont : Continuous χ) (hχ_pos : ∀ t ∈ Icc 0 R', 0 < χ t)
    (hsol : IsCauchySolOn C q τ θ a g v R)
    {x : Euc n} (hxB : x ∈ Metric.ball (0 : Euc n) R') (hx0 : x ≠ 0) :
    let vtilde := perturbedBarrier C q τ θ χ g v
    let wtilde : Euc n → ℝ := fun y ↦ vtilde ‖y‖
    let r := ‖x‖
    let J := ∫ t in (0 : ℝ)..r, t ^ (τ - 1) * χ t * g (v t)
    let lamW : Fin n → ℝ := fun i ↦
      if i.1 = 0 then deriv (fun t ↦ (deriv vtilde t) ^ (p - 1)) r
      else (deriv vtilde r) ^ (p - 1) / r
    0 < J ∧ ‖gradient wtilde x‖ = C * r ^ (-q) * J ^ (1 / θ) ∧
      HasRealEigenvalues (pHessianMatrix p wtilde x) lamW ∧
      (deriv vtilde r) ^ (p - 1) / r =
        C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ) ∧
      deriv (fun t ↦ (deriv vtilde t) ^ (p - 1)) r +
          (q * (p - 1)) * ((deriv vtilde r) ^ (p - 1) / r) =
        C ^ (p - 1) * ((p - 1) / θ) * r ^ (τ - q * (p - 1) - 1) *
          J ^ ((p - 1) / θ - 1) * χ r * g (v r) := by
  intro vtilde wtilde r J lamW
  obtain ⟨hv_c2, hv_deriv, hv_pos⟩ :=
    perturbedBarrier_reg_and_deriv hC hθ hτ_pos hR'0 hR'R hsol hg_cont hg_pos hχ_cont hχ_pos
  have hr_pos : 0 < r := norm_pos_iff.mpr hx0
  have hr : r ∈ Ioo 0 R' := ⟨hr_pos, by simpa [Metric.mem_ball] using hxB⟩
  have hv_at := hv_c2.contDiffAt (isOpen_Ioo.mem_nhds hr)
  have hdv_pos := hv_pos r hr
  obtain ⟨_, hEig⟩ := pHessianMatrix_radial_eigenvalues hn hp hx0 hv_at hdv_pos
  let Jfn : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, t ^ (τ - 1) * χ t * g (v t)
  obtain ⟨hJ_pos, hJ_deriv⟩ :=
    perturbedJ_pos_and_hasDerivAt hτ_pos hR'R hsol hg_cont hg_pos hχ_cont hχ_pos hr
  have hgrad_norm : ‖gradient wtilde x‖ = C * r ^ (-q) * J ^ (1 / θ) := by
    rw [gradient_radial_of_ne_zero hx0 (hv_at.differentiableAt (by norm_num)).hasDerivAt,
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hdv_pos hr_pos),
      div_mul_cancel₀ _ hr_pos.ne', (hv_deriv r hr).deriv]
  have hpow_eq : ∀ {t : ℝ}, t ∈ Ioo 0 R' →
      (deriv vtilde t) ^ (p - 1) = C ^ (p - 1) * t ^ (-q * (p - 1)) * (Jfn t) ^ ((p - 1) / θ) :=
    fun {t} ht ↦ by
    have hJt_nn : 0 ≤ Jfn t := intervalIntegral.integral_nonneg ht.1.le fun s hs ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1 _)
        (hχ_pos s ⟨hs.1, hs.2.trans ht.2.le⟩).le) (hg_pos _).le
    rw [(hv_deriv t ht).deriv,
      rpow_three_mul hC.le (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hJt_nn _),
      ← Real.rpow_mul ht.1.le, ← Real.rpow_mul hJt_nn, one_div_mul_eq_div]
  have hB_eq : (deriv vtilde r) ^ (p - 1) / r =
      C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ) := by
    rw [hpow_eq hr, ← show r ^ (-q * (p - 1)) / r = r ^ (-q * (p - 1) - 1) by
      rw [Real.rpow_sub hr_pos, Real.rpow_one]]; ring
  have hev : (fun t ↦ (deriv vtilde t) ^ (p - 1)) =ᶠ[𝓝 r]
      fun t ↦ C ^ (p - 1) * t ^ (-q * (p - 1)) * (Jfn t) ^ ((p - 1) / θ) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun _ ht ↦ hpow_eq ht
  have hr_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (-q * (p - 1)))
      ((-q * (p - 1)) * r ^ (-q * (p - 1) - 1)) r := by
    simpa [one_mul] using (hasDerivAt_id r).rpow_const (p := -q * (p - 1)) (Or.inl hr_pos.ne')
  have hprod : HasDerivAt (fun t ↦ C ^ (p - 1) * t ^ (-q * (p - 1)) * (Jfn t) ^ ((p - 1) / θ))
      (C ^ (p - 1) * ((-q * (p - 1)) * r ^ (-q * (p - 1) - 1)) * (Jfn r) ^ ((p - 1) / θ) +
        C ^ (p - 1) * r ^ (-q * (p - 1)) *
          ((r ^ (τ - 1) * χ r * g (v r)) * ((p - 1) / θ) * (Jfn r) ^ ((p - 1) / θ - 1))) r :=
    (hr_deriv.const_mul (C ^ (p - 1))).mul
      (hJ_deriv.rpow_const (p := (p - 1) / θ) (Or.inl hJ_pos.ne'))
  refine ⟨hJ_pos, hgrad_norm, hEig, hB_eq, ?_⟩
  rw [hev.deriv_eq, hprod.deriv, hB_eq,
    ← show r ^ (-q * (p - 1)) * r ^ (τ - 1) = r ^ (τ - q * (p - 1) - 1) by
      rw [← Real.rpow_add hr_pos]; congr 1; ring]
  ring

/-- Exact radial $k$-Hessian PDE identity on `B_{R'}(0) \ {0}` for the perturbed barrier
`wtilde(x) = perturbedBarrier C q τ θ χ (f ^ k) v ‖x‖`. -/
theorem normalizedSK_pHessian_perturbedBarrier {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a R R' : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hR'0 : 0 < R') (hR'R : R' < R)
    {f χ v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hχ_cont : Continuous χ) (hχ_pos : ∀ t ∈ Icc 0 R', 0 < χ t)
    (hsol : IsCauchySolOn (((k : ℝ) * (p - β - 1) /
      ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1))))
      (((n : ℝ) - k) / ((k : ℝ) * (p - 1))) ((k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n)
      ((k : ℝ) * (p - β - 1)) a (fun t ↦ (f t) ^ k) v R)
    {x : EuclideanSpace ℝ (Fin n)} (hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R')
    (hx0 : x ≠ 0) :
    let C := ((k : ℝ) * (p - β - 1) /
      ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1)))
    let q := ((n : ℝ) - k) / ((k : ℝ) * (p - 1))
    let τ := (k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n
    let θ := (k : ℝ) * (p - β - 1)
    let wtilde : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ perturbedBarrier C q τ θ χ (fun t ↦ (f t) ^ k) v ‖y‖
    normalizedSK k (pHessianMatrix p wtilde x) =
      (χ ‖x‖) ^ ((1 : ℝ) / k) * ‖x‖ ^ α * ‖gradient wtilde x‖ ^ β * f (v ‖x‖) := by
  intro C q τ θ wtilde
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  have hch_pos : (0 : ℝ) < Nat.choose (n - 1) (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_pos hk1 hkn hp hα hβ
  change 0 < C at hC; change 0 ≤ q at hq; change 0 < θ at hθ; change q * θ < τ at hτ
  have hτ_pos : 0 < τ := by nlinarith
  have hg_cont : Continuous (fun t ↦ (f t) ^ k) := hf_cont.pow k
  obtain ⟨hJ_pos, hgrad_norm, hEig, hB_eq, hA_eq⟩ := perturbedBarrier_radial_pde_terms hn hp hC hθ
    hτ_pos hR'0 hR'R hg_cont (fun t ↦ pow_pos (hf_pos t) k) hχ_cont hχ_pos hsol hxB hx0
  rw [normalizedSK_def, elemSymmMatrix_eq_elemSymmVec hEig hkn, radial_elemSymm_formula hn hk1]
  set r := ‖x‖
  set vtilde := perturbedBarrier C q τ θ χ (fun t ↦ (f t) ^ k) v
  set J := ∫ t in (0 : ℝ)..r, t ^ (τ - 1) * χ t * (f (v t)) ^ k
  set B := (deriv vtilde r) ^ (p - 1) / r
  have hr_pos : 0 < r := norm_pos_iff.mpr hx0
  have hχr_pos : 0 < χ r := hχ_pos r ⟨hr_pos.le, (by simpa [Metric.mem_ball] using hxB : r < R').le⟩
  have hcomb : (Nat.choose (n - 1) (k - 1) : ℝ) *
      deriv (fun t ↦ (deriv vtilde t) ^ (p - 1)) r * B ^ (k - 1) +
      (Nat.choose (n - 1) k : ℝ) * B ^ k =
      (Nat.choose (n - 1) (k - 1) : ℝ) * B ^ (k - 1) *
        (deriv (fun t ↦ (deriv vtilde t) ^ (p - 1)) r + (q * (p - 1)) * B) := by
    have hpow : B ^ k = B ^ (k - 1) * B := by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
    have hq_eq : q * (p - 1) = ((n : ℝ) - k) / k := by
      dsimp only [q]; field_simp [hk_pos.ne', hp1.ne']
    have hterm2 : (Nat.choose (n - 1) k : ℝ) * (B ^ (k - 1) * B) =
        (Nat.choose (n - 1) (k - 1) : ℝ) * B ^ (k - 1) * ((((n : ℝ) - k) / k) * B) := by
      rw [show (Nat.choose (n - 1) k : ℝ) = (((n : ℝ) - k) * (Nat.choose (n - 1) (k - 1) : ℝ)) / k
        by rw [(choose_ratios hk1 hkn).1]; field_simp [hk_pos.ne']]; ring
    rw [hq_eq, hpow, hterm2]; ring
  rw [hcomb, hA_eq, hB_eq]
  have hC_theta : (Nat.choose (n - 1) (k - 1) : ℝ) * ((p - 1) / θ) = C ^ (-θ) := by
    have hC_pow : C ^ θ = (k : ℝ) * (p - β - 1) /
        ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1)) := by
      dsimp only [C, θ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne',
        Real.rpow_one]
    rw [Real.rpow_neg hC.le, hC_pow]
    dsimp only [θ]; field_simp [hk_pos.ne', hp1.ne', hpβ1.ne', hch_pos.ne']
  have hSk_eq : (Nat.choose (n - 1) (k - 1) : ℝ) *
      (C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ)) ^ (k - 1) *
      (C ^ (p - 1) * ((p - 1) / θ) * r ^ (τ - q * (p - 1) - 1) *
        J ^ ((p - 1) / θ - 1) * χ r * (f (v r)) ^ k) =
      χ r * (f (v r)) ^ k *
        (C ^ ((k : ℝ) * β) * r ^ ((k : ℝ) * (α - q * β)) * J ^ ((k : ℝ) * β / θ)) := by
    have hre : (Nat.choose (n - 1) (k - 1) : ℝ) *
        (C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ)) ^ (k - 1) *
        (C ^ (p - 1) * ((p - 1) / θ) * r ^ (τ - q * (p - 1) - 1) *
          J ^ ((p - 1) / θ - 1) * χ r * (f (v r)) ^ k) =
        ((Nat.choose (n - 1) (k - 1) : ℝ) * ((p - 1) / θ)) * χ r * (f (v r)) ^ k *
          ((C ^ (p - 1) * r ^ (τ - q * (p - 1) - 1) * J ^ ((p - 1) / θ - 1)) ^ (1 : ℝ) *
           (C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ)) ^ ((k : ℝ) - 1)) := by
      rw [← Real.rpow_natCast _ (k - 1), Nat.cast_sub hk1, Nat.cast_one, Real.rpow_one]; ring
    rw [hre, QP_rpow_combine hC hr_pos hJ_pos, hC_theta,
      show (1 : ℝ) + ((k : ℝ) - 1) = k by ring,
      show (1 : ℝ) * τ - (k : ℝ) * (q * (p - 1) + 1) = k * (α - q * β) by
        dsimp only [q, τ]; field_simp [hk_pos.ne', hp1.ne']; ring,
      show (k : ℝ) * ((p - 1) / θ) - 1 = k * β / θ by
        dsimp only [θ]; field_simp [hk_pos.ne', hpβ1.ne']; ring]
    have hC_mul : C ^ (-θ) * C ^ ((k : ℝ) * (p - 1)) = C ^ ((k : ℝ) * β) := by
      rw [← Real.rpow_add hC]; congr 1; dsimp only [θ]; ring
    calc C ^ (-θ) * χ r * (f (v r)) ^ k *
          (C ^ ((k : ℝ) * (p - 1)) * r ^ ((k : ℝ) * (α - q * β)) * J ^ ((k : ℝ) * β / θ))
        = χ r * (f (v r)) ^ k * ((C ^ (-θ) * C ^ ((k : ℝ) * (p - 1))) *
            r ^ ((k : ℝ) * (α - q * β)) * J ^ ((k : ℝ) * β / θ)) := by ring
      _ = _ := by rw [hC_mul]
  rw [hSk_eq, rpow_three_mul hχr_pos.le (pow_nonneg (hf_pos (v r)).le k) (by positivity),
    rpow_three_mul (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hr_pos.le _)
      (Real.rpow_nonneg hJ_pos.le _),
    ← Real.rpow_natCast (f (v r)) k, ← Real.rpow_mul (hf_pos (v r)).le,
    ← Real.rpow_mul hC.le, ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hJ_pos.le,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one,
    show (k : ℝ) * β * (1 / (k : ℝ)) = β by field_simp [hk_pos.ne'],
    show (k : ℝ) * (α - q * β) * (1 / (k : ℝ)) = α - q * β by field_simp [hk_pos.ne'],
    show (k : ℝ) * β / θ * (1 / (k : ℝ)) = β / θ by field_simp [hk_pos.ne']]
  calc χ r ^ (1 / (k : ℝ)) * f (v r) * (C ^ β * r ^ (α - q * β) * J ^ (β / θ))
      = χ r ^ (1 / (k : ℝ)) * (C ^ β * r ^ (α - q * β) * J ^ (β / θ)) * f (v r) := by ring
    _ = _ := by rw [grad_rpow_factor hC hr_pos hJ_pos, hgrad_norm]; dsimp only [q]; ring

/-- Exact radial $\Pi_k$-Hessian PDE identity on `B_{R'}(0) \ {0}` for the perturbed barrier
`wtilde(x) = perturbedBarrier C q τ θ χ (f ^ (n/k)) v ‖x‖`. -/
theorem normalizedPiKVec_pHessian_perturbedBarrier {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {p α β a R R' : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    (hR'0 : 0 < R') (hR'R : R' < R) {f χ v : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ t, 0 < f t) (hχ_cont : Continuous χ) (hχ_pos : ∀ t ∈ Icc 0 R', 0 < χ t)
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    {x : EuclideanSpace ℝ (Fin n)} (hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R')
    (hx0 : x ≠ 0) :
    let C := ((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1)))
    let q := ((k : ℝ) - 1) / (p - 1)
    let τ := (n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1)
    let θ := (n : ℝ) * (p - β - 1) / (k : ℝ)
    let wtilde : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ perturbedBarrier C q τ θ χ (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v ‖y‖
    let lamW : Fin n → ℝ := fun i ↦ if i.1 = 0 then
      deriv (fun t ↦ (deriv (perturbedBarrier C q τ θ χ
        (fun s ↦ (f s) ^ ((n : ℝ) / (k : ℝ))) v) t) ^ (p - 1)) ‖x‖
      else (deriv (perturbedBarrier C q τ θ χ
        (fun s ↦ (f s) ^ ((n : ℝ) / (k : ℝ))) v) ‖x‖) ^ (p - 1) / ‖x‖
    HasRealEigenvalues (pHessianMatrix p wtilde x) lamW ∧ normalizedPiKVec k lamW =
      (χ ‖x‖) ^ ((k : ℝ) / n) * ‖x‖ ^ α * ‖gradient wtilde x‖ ^ β * f (v ‖x‖) := by
  intro C q τ θ wtilde lamW
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_pos hn hk1 hp hα hβ
  change 0 < C at hC; change 0 ≤ q at hq; change 0 < θ at hθ; change q * θ < τ at hτ
  have hτ_pos : 0 < τ := by nlinarith
  have hg_cont : Continuous (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) :=
    hf_cont.rpow_const fun t ↦ Or.inl (hf_pos t).ne'
  have hg_pos : ∀ t, 0 < (f t) ^ ((n : ℝ) / (k : ℝ)) :=
    fun t ↦ Real.rpow_pos_of_pos (hf_pos t) _
  obtain ⟨hJ_pos, hgrad_norm, hEig, hB_eq, hA_eq⟩ := perturbedBarrier_radial_pde_terms hn hp hC hθ
    hτ_pos hR'0 hR'R hg_cont hg_pos hχ_cont hχ_pos hsol hxB hx0
  refine ⟨hEig, ?_⟩
  rw [normalizedPiKVec_def, radial_piK_formula hn hk1]
  set r := ‖x‖
  set J := ∫ t in (0 : ℝ)..r, t ^ (τ - 1) * χ t * (f (v t)) ^ ((n : ℝ) / (k : ℝ))
  have hr_pos : 0 < r := norm_pos_iff.mpr hx0
  have hχr_pos : 0 < χ r := hχ_pos r ⟨hr_pos.le, (by simpa [Metric.mem_ball] using hxB : r < R').le⟩
  have hq_eq : ((k - 1 : ℕ) : ℝ) = q * (p - 1) := by
    rw [Nat.cast_sub hk1, Nat.cast_one]; dsimp only [q]; field_simp [hp1.ne']
  rw [hq_eq, hA_eq, hB_eq]
  set P := C ^ (p - 1) * r ^ (-q * (p - 1) - 1) * J ^ ((p - 1) / θ)
  set Q := C ^ (p - 1) * r ^ (τ - q * (p - 1) - 1) * J ^ ((p - 1) / θ - 1)
  have hP_pos : 0 < P := mul_pos (mul_pos (Real.rpow_pos_of_pos hC _)
    (Real.rpow_pos_of_pos hr_pos _)) (Real.rpow_pos_of_pos hJ_pos _)
  have hQ_pos : 0 < Q := mul_pos (mul_pos (Real.rpow_pos_of_pos hC _)
    (Real.rpow_pos_of_pos hr_pos _)) (Real.rpow_pos_of_pos hJ_pos _)
  have hA_re : C ^ (p - 1) * ((p - 1) / θ) * r ^ (τ - q * (p - 1) - 1) *
      J ^ ((p - 1) / θ - 1) * χ r * (f (v r)) ^ ((n : ℝ) / (k : ℝ)) =
      (((p - 1) / θ) * χ r * (f (v r)) ^ ((n : ℝ) / (k : ℝ))) * Q := by dsimp only [Q]; ring
  rw [hA_re]
  obtain ⟨_, hrat1, hrat2⟩ := choose_ratios hk1 hkn
  have hM_nn : 0 ≤ ((p - 1) / θ) * χ r * (f (v r)) ^ ((n : ℝ) / (k : ℝ)) :=
    mul_nonneg (mul_nonneg (div_pos hp1 hθ).le hχr_pos.le) (hg_pos (v r)).le
  have hsplit_pow : (((((p - 1) / θ) * χ r * (f (v r)) ^ ((n : ℝ) / (k : ℝ))) * Q) ^
        Nat.choose (n - 1) (k - 1) * ((k : ℝ) * P) ^ Nat.choose (n - 1) k) ^
        ((1 : ℝ) / (Nat.choose n k : ℝ)) =
      ((((p - 1) / θ) * χ r * (f (v r)) ^ ((n : ℝ) / (k : ℝ))) * Q) ^ ((k : ℝ) / (n : ℝ)) *
      ((k : ℝ) * P) ^ (((n : ℝ) - k) / (n : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg (mul_nonneg hM_nn hQ_pos.le) _)
        (pow_nonneg (mul_nonneg hk_pos.le hP_pos.le) _),
      ← Real.rpow_natCast _ (Nat.choose (n - 1) (k - 1)),
      ← Real.rpow_natCast _ (Nat.choose (n - 1) k),
      ← Real.rpow_mul (mul_nonneg hM_nn hQ_pos.le),
      ← Real.rpow_mul (mul_nonneg hk_pos.le hP_pos.le), mul_one_div, mul_one_div, hrat1, hrat2]
  have hk_comb : (k : ℝ) ^ (((n : ℝ) - k) / n) * ((p - 1) / θ) ^ ((k : ℝ) / n) =
      C ^ (-(p - β - 1)) := by
    have hC_theta : C ^ (-θ) =
        (k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1) / ((n : ℝ) * (p - β - 1)) := by
      rw [Real.rpow_neg hC.le]; dsimp only [C, θ]; rw [← Real.rpow_mul (by positivity)]
      rw [show ((k : ℝ) / ((n : ℝ) * (p - β - 1))) * ((n : ℝ) * (p - β - 1) / (k : ℝ)) = 1 by
        field_simp [hn_pos.ne', hk_pos.ne', hpβ1.ne'], Real.rpow_one, inv_div]
    have h1 : (k : ℝ) ^ (((n : ℝ) - k) / n) = (k : ℝ) / (k : ℝ) ^ ((k : ℝ) / n) := by
      rw [show ((n : ℝ) - k) / n = 1 - (k : ℝ) / n by field_simp [hn_pos.ne'],
        Real.rpow_sub hk_pos, Real.rpow_one]
    have h3 : (k : ℝ) = ((k : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ ((k : ℝ) / n) := by
      rw [← Real.rpow_mul hk_pos.le,
        show ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) = 1 by field_simp [hn_pos.ne', hk_pos.ne'],
        Real.rpow_one]
    have h4 : (p - 1) / θ = (k : ℝ) * (p - 1) / ((n : ℝ) * (p - β - 1)) := by
      dsimp only [θ]; field_simp [hn_pos.ne', hk_pos.ne', hpβ1.ne']
    have hpow_k : (k : ℝ) ^ (((n : ℝ) - k) / n) * ((p - 1) / θ) ^ ((k : ℝ) / n) =
        ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1) / ((n : ℝ) * (p - β - 1))) ^ ((k : ℝ) / n) := by
      rw [h1, h4, Real.div_rpow (mul_nonneg hk_pos.le hp1.le) (mul_nonneg hn_pos.le hpβ1.le),
        Real.mul_rpow hk_pos.le hp1.le,
        Real.div_rpow (mul_nonneg (Real.rpow_nonneg hk_pos.le _) hp1.le)
          (mul_nonneg hn_pos.le hpβ1.le),
        Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) hp1.le, ← h3]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
    rw [hpow_k, ← hC_theta, ← Real.rpow_mul hC.le]
    congr 1; dsimp only [θ]; field_simp [hn_pos.ne', hk_pos.ne']
  have hQP_pow : Q ^ ((k : ℝ) / n) * P ^ (((n : ℝ) - k) / n) =
      C ^ (p - 1) * r ^ (α - q * β) * J ^ (β / θ) := by
    dsimp only [Q, P]
    rw [QP_rpow_combine hC hr_pos hJ_pos,
      show (k : ℝ) / n + ((n : ℝ) - k) / n = 1 by field_simp [hn_pos.ne']; ring,
      one_mul, one_mul, one_mul,
      show (k : ℝ) / n * τ - (q * (p - 1) + 1) = α - q * β by
        dsimp only [τ, q]; field_simp [hn_pos.ne', hk_pos.ne', hp1.ne']; ring,
      show (p - 1) / θ - (k : ℝ) / n = β / θ by
        dsimp only [θ]; field_simp [hn_pos.ne', hk_pos.ne', hpβ1.ne']; ring]
  rw [hsplit_pow, Real.mul_rpow hM_nn hQ_pos.le,
    rpow_three_mul (div_pos hp1 hθ).le hχr_pos.le (hg_pos (v r)).le,
    Real.mul_rpow hk_pos.le hP_pos.le, ← Real.rpow_mul (hf_pos (v r)).le,
    show ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) = 1 by field_simp [hn_pos.ne', hk_pos.ne'],
    Real.rpow_one]
  calc ((p - 1) / θ) ^ ((k : ℝ) / n) * χ r ^ ((k : ℝ) / n) * f (v r) * Q ^ ((k : ℝ) / n) *
        ((k : ℝ) ^ (((n : ℝ) - k) / n) * P ^ (((n : ℝ) - k) / n))
      = ((k : ℝ) ^ (((n : ℝ) - k) / n) * ((p - 1) / θ) ^ ((k : ℝ) / n)) *
          (Q ^ ((k : ℝ) / n) * P ^ (((n : ℝ) - k) / n)) * χ r ^ ((k : ℝ) / n) * f (v r) := by ring
    _ = (C ^ (-(p - β - 1)) * C ^ (p - 1)) * r ^ (α - q * β) * J ^ (β / θ) *
          χ r ^ ((k : ℝ) / n) * f (v r) := by rw [hk_comb, hQP_pow]; ring
    _ = χ r ^ ((k : ℝ) / n) * (C ^ β * r ^ (α - q * β) * J ^ (β / θ)) * f (v r) := by
        rw [← Real.rpow_add hC, show -(p - β - 1) + (p - 1) = β by ring]; ring
    _ = _ := by rw [grad_rpow_factor hC hr_pos hJ_pos, hgrad_norm]; dsimp only [q]; ring

/-! ### 4. Unified Barrier Comparison Theorems -/

private lemma exists_subinterval_bdry_lt {n : ℕ} {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (hblow : Tendsto v (𝓝[<] R) atTop) {u : Euc n → ℝ} (hu : Continuous u)
    {x₁ : Euc n} (hx₁ : x₁ ∈ Metric.ball (0 : Euc n) R) :
    ∃ R' : ℝ, 0 < R' ∧ R' < R ∧ ‖x₁‖ < R' ∧
      ∀ x ∈ Metric.closedBall (0 : Euc n) R' \ Metric.ball (0 : Euc n) R', u x < v ‖x‖ := by
  obtain ⟨Mu, hMu⟩ :=
    (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨δR, hδR, hblow_prop⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((Filter.tendsto_atTop.mp hblow) (max Mu 0 + 1)))
  have hx₁_lt : ‖x₁‖ < R := by simpa [Metric.mem_ball] using hx₁
  let R' := max (‖x₁‖ + R) (2 * R - min δR R) / 2
  have hx₁_lt_R' : ‖x₁‖ < R' :=
    lt_of_lt_of_le (by linarith) (div_le_div_of_nonneg_right (le_max_left _ _) two_pos.le)
  have hR'R : R' < R := by
    have hmin : 0 < min δR R := lt_min hδR hR
    dsimp only [R']; linarith [max_lt (by linarith : ‖x₁‖ + R < 2 * R)
      (by linarith : 2 * R - min δR R < 2 * R)]
  have hvR'_ge : max Mu 0 + 1 ≤ v R' := hblow_prop (by
    have hge : R - min δR R / 2 ≤ R' := by
      dsimp only [R']; rw [show R - min δR R / 2 = (2 * R - min δR R) / 2 by ring]
      exact div_le_div_of_nonneg_right (le_max_right _ _) two_pos.le
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hR'R), neg_sub]
    exact lt_of_lt_of_le (by linarith) (min_le_left δR R)) hR'R
  refine ⟨R', lt_of_le_of_lt (norm_nonneg x₁) hx₁_lt_R', hR'R, hx₁_lt_R', fun x hx ↦ ?_⟩
  have hnorm : ‖x‖ = R' := le_antisymm (by simpa [Metric.mem_closedBall] using hx.1)
    (not_lt.mp (by simpa [Metric.mem_ball] using hx.2))
  have hxR : x ∈ Metric.closedBall (0 : Euc n) R := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hR'R.le
  rw [hnorm]; linarith [(le_abs_self (u x)).trans (hMu x hxR), le_max_left Mu 0]

private lemma dist_lt_of_min_half {x δ b : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hle : x ≤ min (δ / 2) b) :
    dist x 0 < δ := by
  rw [Real.dist_eq, sub_zero, abs_of_pos hx]
  exact lt_of_le_of_lt (hle.trans (min_le_left _ _)) (half_lt_self hδ)

private lemma exists_pos_le_rpow_mul_lt {p M b η : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hb : 0 < b) (hη : 0 < η) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ b ∧ μ ^ p * M < η := by
  have hlim : Tendsto (fun μ : ℝ ↦ μ ^ p * M) (𝓝 0) (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const hp.le).continuousAt.tendsto (x := (0 : ℝ))
    rw [Real.zero_rpow hp.ne'] at h1; simpa using h1.mul_const M
  obtain ⟨δ, hδ, hprop⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim η hη)
  have hμ_pos : 0 < min (δ / 2) b := lt_min (half_pos hδ) hb
  refine ⟨min (δ / 2) b, hμ_pos, min_le_right _ _, ?_⟩
  have h1 := hprop (dist_lt_of_min_half hμ_pos hδ le_rfl)
  rwa [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hμ_pos.le _) hM)] at h1

private lemma radial_comparison_core {n : ℕ} (hn : 1 ≤ n) {p a R C q τ θ : ℝ}
    (hp : 1 < p) (hC : 0 < C) (hq_nn : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    {g v : ℝ → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : Euc n → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hpde_pos : ∀ x : Euc n, x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧ 0 < (pHessianMatrix p u x).trace)
    (hcontrad : ∀ R' : ℝ, 0 < R' → R' < R → ∀ χ : ℝ → ℝ,
      Continuous χ → (∀ t, 0 < χ t) → (∀ t, χ t < 1) →
      ∀ x ∈ Metric.ball (0 : Euc n) R', x ≠ 0 →
      let w : Euc n → ℝ := fun y ↦ perturbedBarrier C q τ θ χ g v ‖y‖
      ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 w x → IsLocalMax (fun y ↦ u y - w y) x →
      gradient w x ≠ 0 → v ‖x‖ < u x → False) :
    ∀ x ∈ Metric.ball (0 : Euc n) R, u x ≤ v ‖x‖ := by
  by_contra hnot; push Not at hnot; obtain ⟨x₁, hx₁B, hx₁_lt⟩ := hnot
  have hsol' := hsol; rw [isCauchySolOn_def] at hsol'
  obtain ⟨hR, _, hc2, _, _, hpt⟩ := hsol'
  have hτ_pos : 0 < τ := by nlinarith
  obtain ⟨R', hR'0, hR'R, hx₁_lt_R', hbdry⟩ :=
    exists_subinterval_bdry_lt hR hblow hu1.continuous hx₁B
  have hdiff_cont : ContinuousOn (fun x : Euc n ↦ u x - v ‖x‖) (Metric.closedBall 0 R') :=
    hu1.continuous.continuousOn.sub
      ((continuousOn_v_Icc hsol hR'R).comp continuous_norm.continuousOn fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hx; exact ⟨norm_nonneg x, hx⟩)
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := (isCompact_closedBall (0 : Euc n) R').exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR'0.le⟩ hdiff_cont
  let a_max := u x_max - v ‖x_max‖
  have ha_pos : 0 < a_max := lt_of_lt_of_le (sub_pos.mpr hx₁_lt)
    (hx_max (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx₁_lt_R'.le))
  have hv_strictMono : StrictMonoOn v (Icc 0 R') := strictMonoOn_of_deriv_pos (convex_Icc 0 R')
    (continuousOn_v_Icc hsol hR'R) fun r hr ↦ by
      rw [interior_Icc] at hr; exact (hpt r ⟨hr.1, hr.2.trans hR'R⟩).2.1
  have hv_mono : MonotoneOn v (Icc 0 R') := hv_strictMono.monotoneOn
  have heps_lim : Tendsto (fun ε : ℝ ↦ (1 - (1 - ε) ^ (1 / θ)) * (v R' - v 0)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (1 / θ)) 0 :=
      (Real.continuousAt_rpow_const (1 - (0 : ℝ)) (1 / θ) (by norm_num)).comp
        (continuousAt_const.sub continuousAt_id)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1.tendsto).mul_const (v R' - v 0)
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp heps_lim (a_max / 4) (by positivity))
  let ε := min (δ₁ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ₁) one_half_pos
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) one_half_lt_one
  have heps_bd : ∀ r ∈ Icc 0 R',
      v r - (v 0 + (1 - ε) ^ (1 / θ) * (v r - v 0)) < a_max / 4 := fun r hr ↦ by
    have hdiff_nn : 0 ≤ 1 - (1 - ε) ^ (1 / θ) :=
      sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hε1.le) (by linarith) (by positivity))
    have hsmall := hδ₁_prop (dist_lt_of_min_half hε0 hδ₁ le_rfl)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hdiff_nn
      (sub_nonneg.mpr (hv_mono ⟨le_rfl, hR'0.le⟩ ⟨hR'0.le, le_rfl⟩ hR'0.le)))] at hsmall
    calc v r - (v 0 + (1 - ε) ^ (1 / θ) * (v r - v 0))
        = (1 - (1 - ε) ^ (1 / θ)) * (v r - v 0) := by ring
      _ ≤ (1 - (1 - ε) ^ (1 / θ)) * (v R' - v 0) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hv_mono hr ⟨hR'0.le, le_rfl⟩ hr.2) _) hdiff_nn
      _ < a_max / 4 := hsmall
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_perturbedBarrier_zero_nhdsGT hC hθ hτ_pos hR'0 hR'R hε0 hε1
      hsol hg_cont hg_pos) (a_max / 4) (by positivity)))
  let r₀ := min (δ₂ / 2) (R' / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₂) (half_pos hR'0)
  have hr₀_lt_R' : r₀ < R' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR'0)
  have hr₀_small : (v 0 + (1 - ε) ^ (1 / θ) * (v R' - v 0)) -
      perturbedBarrier C q τ θ (barrierCutoff ε 0 r₀) g v R' < a_max / 4 := by
    have h1 := hδ₂_prop (dist_lt_of_min_half hr₀_pos hδ₂ le_rfl) hr₀_pos
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have finish_with_barrier : ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, 0 < χ t) → (∀ t, χ t < 1) →
      (∀ r ∈ Icc 0 R', v r - perturbedBarrier C q τ θ χ g v r < a_max / 2) →
      ∀ z ∈ Metric.closedBall (0 : Euc n) R',
      a_max < u z - perturbedBarrier C q τ θ χ g v ‖z‖ → False := by
    intro χ hχ_cont hχ_pos hχ_lt1 hlower z hz_cl hz_gt
    let w : Euc n → ℝ := fun y ↦ perturbedBarrier C q τ θ χ g v ‖y‖
    have hvtilde_cont := continuousOn_primitive_Icc hR'0.le (intervalIntegrable_perturbedIntegrand
      hC hθ hτ_pos hR'R hsol hg_cont hg_pos hχ_cont zero_le_one
      (fun t _ ↦ ⟨(hχ_pos t).le, (hχ_lt1 t).le⟩) ⟨hR'0.le, le_rfl⟩)
    have hw_cont : ContinuousOn w (Metric.closedBall 0 R') :=
      (continuousOn_const.add hvtilde_cont).comp continuous_norm.continuousOn fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hy; exact ⟨norm_nonneg y, hy⟩
    obtain ⟨x_star, hx_star_cl, hx_star_max⟩ := (isCompact_closedBall (0 : Euc n) R').exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR'0.le⟩ (hu1.continuous.continuousOn.sub hw_cont)
    have hx_star_gt : a_max < u x_star - w x_star := lt_of_lt_of_le hz_gt (hx_star_max hz_cl)
    have hx_star_ne : x_star ≠ 0 := fun h0 ↦ by
      have hw0 : w x_star = v 0 := by simp [w, h0]
      have h0_le : u 0 - v ‖(0 : Euc n)‖ ≤ u x_max - v ‖x_max‖ :=
        hx_max (by rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact hR'0.le)
      rw [norm_zero] at h0_le; have hux0 : u x_star = u 0 := congrArg u h0; linarith
    have hx_star_norm : ‖x_star‖ ∈ Icc 0 R' := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx_star_cl; exact ⟨norm_nonneg x_star,
        hx_star_cl⟩
    have hx_star_v_lt : v ‖x_star‖ < u x_star := by
      dsimp only [w] at hx_star_gt; linarith [hlower ‖x_star‖ hx_star_norm]
    have hx_star_ball : x_star ∈ Metric.ball (0 : Euc n) R' := by
      by_contra hnb; exact absurd (hbdry x_star ⟨hx_star_cl, hnb⟩) (not_lt_of_gt hx_star_v_lt)
    have hr_ioo : ‖x_star‖ ∈ Ioo 0 R' :=
      ⟨norm_pos_iff.mpr hx_star_ne, by simpa [Metric.mem_ball] using hx_star_ball⟩
    obtain ⟨hvtilde_c2, _, hvtilde_pos⟩ := perturbedBarrier_reg_and_deriv hC hθ hτ_pos hR'0 hR'R
      hsol hg_cont hg_pos hχ_cont (fun t _ ↦ hχ_pos t)
    have hgrad_w_ne : gradient w x_star ≠ 0 := by
      have hdv := ((hvtilde_c2.contDiffAt (isOpen_Ioo.mem_nhds hr_ioo)).differentiableAt
        (by norm_num)).hasDerivAt
      rw [gradient_radial_of_ne_zero hx_star_ne hdv]
      exact smul_ne_zero (div_ne_zero (hvtilde_pos ‖x_star‖ hr_ioo).ne'
        (norm_ne_zero_iff.mpr hx_star_ne)) hx_star_ne
    exact hcontrad R' hR'0 hR'R χ hχ_cont hχ_pos hχ_lt1 x_star hx_star_ball hx_star_ne
      (hu2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_star_ne))
      ((contDiffOn_radial_two_punctured hvtilde_c2).contDiffAt
        ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hx_star_ball, hx_star_ne⟩))
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx_star_ball)
        fun y hy ↦ hx_star_max (Metric.ball_subset_closedBall hy)) hgrad_w_ne hx_star_v_lt
  by_cases hcase : ∃ x₀ ∈ Metric.closedBall (0 : Euc n) R', x₀ ≠ 0 ∧ u x₀ - v ‖x₀‖ = a_max
  · obtain ⟨x₀, hx₀_cl, hx₀_ne, hx₀_eq⟩ := hcase; let χ := barrierCutoff ε (1 - ε) 0
    have hlower : ∀ r ∈ Icc 0 R', v r - perturbedBarrier C q τ θ χ g v r < a_max / 2 :=
      fun r hr ↦ by
      rw [perturbedBarrier_eq_scaled_of_const_on hθ hR'R hsol hg_pos
        (sub_nonneg.mpr hε1.le) hr (fun _ _ ↦ by simp [χ])]; linarith [heps_bd r hr]
    have hx₀_norm : ‖x₀‖ ∈ Icc 0 R' := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx₀_cl; exact ⟨norm_nonneg x₀, hx₀_cl⟩
    have hv_lt := hv_strictMono ⟨le_rfl, hR'0.le⟩ hx₀_norm (norm_pos_iff.mpr hx₀_ne)
    have hpow_lt :=
      Real.rpow_lt_one (sub_nonneg.mpr hε1.le) (by linarith) (by positivity : 0 < 1 / θ)
    have hw_lt : perturbedBarrier C q τ θ χ g v ‖x₀‖ < v ‖x₀‖ := by
      rw [perturbedBarrier_eq_scaled_of_const_on hθ hR'R hsol hg_pos
        (sub_nonneg.mpr hε1.le) hx₀_norm (fun _ _ ↦ by simp [χ])]; nlinarith [sub_pos.mpr hv_lt]
    exact finish_with_barrier χ (continuous_barrierCutoff ε (1 - ε) 0)
      (fun _ ↦ by simp [χ]; linarith) (fun _ ↦ by simp [χ]; linarith) hlower x₀ hx₀_cl (by linarith)
  · have hx_max_zero : x_max = 0 := by by_contra hne; exact hcase ⟨x_max, hx_max_mem, hne, rfl⟩
    have ha₀ : u 0 - v 0 = a_max := by simp [a_max, hx_max_zero]
    have hno_max := no_local_max_at_zero_of_pLaplacian_pos hn hp hr₀_pos hu1 hu2
      (fun x _ hx0 ↦ hpde_pos x hx0)
    push Not at hno_max; obtain ⟨y, hyB, hy_gt⟩ := hno_max
    have hy_norm_lt : ‖y‖ < r₀ := by simpa [Metric.mem_ball] using hyB
    have hy_cl : y ∈ Metric.closedBall (0 : Euc n) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hy_norm_mem : ‖y‖ ∈ Icc 0 R' := ⟨norm_nonneg y, by linarith⟩
    have hvy_nn : 0 ≤ v ‖y‖ - v 0 :=
      sub_nonneg.mpr (hv_mono ⟨le_rfl, hR'0.le⟩ hy_norm_mem (norm_nonneg y))
    obtain ⟨μ, hμ_pos, hμε, hμ_small⟩ := exists_pos_le_rpow_mul_lt (by positivity : 0 < 1 / θ)
      hvy_nn (sub_pos.mpr hε1) (sub_pos.mpr hy_gt)
    let χ := barrierCutoff ε μ r₀
    have hlower : ∀ r ∈ Icc 0 R', v r - perturbedBarrier C q τ θ χ g v r < a_max / 2 :=
      fun r hr ↦ by
      dsimp only [χ]
      linarith [heps_bd r hr, perturbedBarrier_uniform_lower hC hθ hτ_pos hR'0 hR'R
        hε1 hr₀_pos.le hμ_pos.le hμε hsol hg_cont hg_pos hr]
    have hwy_eq : perturbedBarrier C q τ θ χ g v ‖y‖ = v 0 + μ ^ (1 / θ) * (v ‖y‖ - v 0) :=
      perturbedBarrier_eq_scaled_of_const_on hθ hR'R hsol hg_pos hμ_pos.le hy_norm_mem
        (fun t ht ↦ barrierCutoff_eq_mu_of_le hr₀_pos (ht.2.trans hy_norm_lt.le))
    exact finish_with_barrier χ (continuous_barrierCutoff ε μ r₀)
      (fun t ↦ lt_of_lt_of_le hμ_pos (barrierCutoff_bounds hr₀_pos.le hμ_pos.le hμε t).1)
      (fun t ↦ lt_of_le_of_lt (barrierCutoff_bounds hr₀_pos.le hμ_pos.le hμε t).2.2.2 (by linarith))
      hlower y hy_cl (by rw [hwy_eq]; linarith)

private lemma contradiction_of_strict_sub_factor {n : ℕ} {α β γ : ℝ} {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) (hγ : 0 < γ)
    {x : Euc n} (hx0 : x ≠ 0) {w u : Euc n → ℝ} (hgrad_w_ne : gradient w x ≠ 0)
    (hgrad_eq : gradient u x = gradient w x) {χv vv : ℝ} (hχ0 : 0 < χv) (hχ1 : χv < 1)
    (hvu : vv < u x) (hineq : ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤
      χv ^ γ * ‖x‖ ^ α * ‖gradient w x‖ ^ β * f vv) : False := by
  rw [hgrad_eq] at hineq
  have hweight_pos : 0 < ‖x‖ ^ α * ‖gradient w x‖ ^ β :=
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad_w_ne) _)
  have hf_le1 : f (u x) ≤ χv ^ γ * f vv := le_of_mul_le_mul_left (by linarith) hweight_pos
  have hf_strict : χv ^ γ * f vv < 1 * f vv :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_one hχ0.le hχ1 hγ) (hf_pos vv)
  linarith [hf_mono hvu.le]

/-- Radial barrier comparison principle for the $p$-$k$-Hessian equation (eq. (1.5)/(4.20)). -/
theorem kHessian_radial_comparison {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (((k : ℝ) * (p - β - 1) /
      ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1))))
      (((n : ℝ) - k) / ((k : ℝ) * (p - 1))) ((k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n)
      ((k : ℝ) * (p - β - 1)) a (fun t ↦ (f t) ^ k) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_pos hk1 hkn hp hα hβ
  refine radial_comparison_core hn hp hC hq hθ hτ (hf_cont.pow k)
    (fun t ↦ pow_pos (hf_pos t) k) hsol hblow hu1 hu2 (fun x hx ↦ by
      obtain ⟨hdiff, ⟨lam, hEig, hcone⟩, _⟩ := hpde x hx
      rw [trace_eq_sum_of_hasRealEigenvalues hEig]
      exact ⟨hdiff, trace_pos_of_mem_gardingVecCone hk1 hcone⟩) ?_
  intro R' hR'0 hR'R χ hχ_cont hχ_pos hχ_lt1 x hxB hx0 w hu_at hw_at hloc_max hgrad_w_ne hv_lt
  obtain ⟨_, ⟨lamU, hEigU, hconeU⟩, hineqU⟩ := hpde x hx0
  exact contradiction_of_strict_sub_factor hf_mono hf_pos (by positivity) hx0 hgrad_w_ne
    (gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax hu_at hw_at hloc_max).1
    (hχ_pos ‖x‖) (hχ_lt1 ‖x‖) hv_lt
    ((hineqU.trans ((pHessian_comparison_at_max hp hk1 hkn hu_at hw_at hloc_max hgrad_w_ne).1
      hEigU hconeU)).trans_eq (normalizedSK_pHessian_perturbedBarrier hn hk1 hkn hp hα hβ
      hR'0 hR'R hf_cont hf_pos hχ_cont (fun t _ ↦ hχ_pos t) hsol hxB hx0))

/-- Specialization of `kHessian_radial_comparison` to Case (i) `C^2(ℝⁿ)` subsolutions. -/
theorem kHessian_radial_comparison_contDiff2 {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (((k : ℝ) * (p - β - 1) /
      ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1))))
      (((n : ℝ) - k) / ((k : ℝ) * (p - 1))) ((k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n)
      ((k : ℝ) * (p - β - 1)) a (fun t ↦ (f t) ^ k) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ :=
  kHessian_radial_comparison hn hk1 hkn hp hα hβ hf_cont hf_mono hf_pos hsol hblow
    (hu.of_le (by decide)) hu.contDiffOn hpde

/-- Radial barrier comparison principle for the $p$-$\Pi_k$-Hessian equation (eq. (1.6)/(5.17)). -/
theorem piKHessian_radial_comparison {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧ ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_pos hn hk1 hp hα hβ
  refine radial_comparison_core hn hp hC hq hθ hτ
    (hf_cont.rpow_const fun t ↦ Or.inl (hf_pos t).ne')
    (fun t ↦ Real.rpow_pos_of_pos (hf_pos t) _) hsol hblow hu1 hu2 (fun x hx ↦ by
      obtain ⟨hdiff, lam, hEig, hcone, _⟩ := hpde x hx
      rw [trace_eq_sum_of_hasRealEigenvalues hEig]
      exact ⟨hdiff, trace_pos_of_mem_piKVecCone hk1 hkn hcone⟩) ?_
  intro R' hR'0 hR'R χ hχ_cont hχ_pos hχ_lt1 x hxB hx0 w hu_at hw_at hloc_max hgrad_w_ne hv_lt
  obtain ⟨_, lamU, hEigU, hconeU, hineqU⟩ := hpde x hx0
  obtain ⟨hEigW, hpde_w⟩ := normalizedPiKVec_pHessian_perturbedBarrier hn hk1 hkn hp hα hβ
    hR'0 hR'R hf_cont hf_pos hχ_cont (fun t _ ↦ hχ_pos t) hsol hxB hx0
  exact contradiction_of_strict_sub_factor hf_mono hf_pos (by positivity) hx0 hgrad_w_ne
    (gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax hu_at hw_at hloc_max).1
    (hχ_pos ‖x‖) (hχ_lt1 ‖x‖) hv_lt
    ((hineqU.trans ((pHessian_comparison_at_max hp hk1 hkn hu_at hw_at hloc_max hgrad_w_ne).2
      hEigU hEigW hconeU)).trans_eq hpde_w)

/-- Specialization of `piKHessian_radial_comparison` to Case (i) `C^2(ℝⁿ)` subsolutions. -/
theorem piKHessian_radial_comparison_contDiff2 {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧ ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ :=
  piKHessian_radial_comparison hn hk1 hkn hp hα hβ hf_cont hf_mono hf_pos hsol hblow
    (hu.of_le (by decide)) hu.contDiffOn hpde

private lemma cauchySolOn_init_lt {C q τ θ a R r : ℝ} {g v : ℝ → ℝ}
    (hsol : IsCauchySolOn C q τ θ a g v R) (hr : r ∈ Ioo 0 R) : a < v r := by
  rw [isCauchySolOn_def] at hsol
  obtain ⟨hR, hc1, _, hv0, _, hpt⟩ := hsol
  have hmono : StrictMonoOn v (Ico 0 R) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 R) hc1.continuousOn fun s hs ↦ by
      rw [interior_Ico] at hs; exact (hpt s hs).2.1
  rw [← hv0]
  exact hmono ⟨le_rfl, hR⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- Generalized radial barrier comparison principle for the $p$-$k$-Hessian equation allowing a
subsolution nonlinearity `f_sub` that dominates `f` strictly above the initial value `a`. -/
theorem kHessian_radial_comparison_ge_init {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f f_sub : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ} (hf_dom : ∀ t, a < t → f t ≤ f_sub t)
    (hsol : IsCauchySolOn (((k : ℝ) * (p - β - 1) /
      ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1))))
      (((n : ℝ) - k) / ((k : ℝ) * (p - 1))) ((k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n)
      ((k : ℝ) * (p - β - 1)) a (fun t ↦ (f t) ^ k) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      ‖x‖ ^ α * ‖gradient u x‖ ^ β * f_sub (u x) ≤ normalizedSK k (pHessianMatrix p u x)) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_pos hk1 hkn hp hα hβ
  refine radial_comparison_core hn hp hC hq hθ hτ (hf_cont.pow k)
    (fun t ↦ pow_pos (hf_pos t) k) hsol hblow hu1 hu2 (fun x hx ↦ by
      obtain ⟨hdiff, ⟨lam, hEig, hcone⟩, _⟩ := hpde x hx
      rw [trace_eq_sum_of_hasRealEigenvalues hEig]
      exact ⟨hdiff, trace_pos_of_mem_gardingVecCone hk1 hcone⟩) ?_
  intro R' hR'0 hR'R χ hχ_cont hχ_pos hχ_lt1 x hxB hx0 w hu_at hw_at hloc_max hgrad_w_ne hv_lt
  obtain ⟨_, ⟨lamU, hEigU, hconeU⟩, hineqU⟩ := hpde x hx0
  have ha_lt : a < u x := (cauchySolOn_init_lt hsol ⟨norm_pos_iff.mpr hx0,
    (by simpa [Metric.mem_ball] using hxB : ‖x‖ < R').trans hR'R⟩).trans hv_lt
  have hweight_nn : 0 ≤ ‖x‖ ^ α * ‖gradient u x‖ ^ β :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) α) (Real.rpow_nonneg (norm_nonneg _) β)
  have hineqF : ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x) :=
    (mul_le_mul_of_nonneg_left (hf_dom (u x) ha_lt) hweight_nn).trans hineqU
  exact contradiction_of_strict_sub_factor hf_mono hf_pos (by positivity) hx0 hgrad_w_ne
    (gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax hu_at hw_at hloc_max).1
    (hχ_pos ‖x‖) (hχ_lt1 ‖x‖) hv_lt
    ((hineqF.trans ((pHessian_comparison_at_max hp hk1 hkn hu_at hw_at hloc_max hgrad_w_ne).1
      hEigU hconeU)).trans_eq (normalizedSK_pHessian_perturbedBarrier hn hk1 hkn hp hα hβ
      hR'0 hR'R hf_cont hf_pos hχ_cont (fun t _ ↦ hχ_pos t) hsol hxB hx0))

/-- Generalized radial barrier comparison principle for the $p$-$\Pi_k$-Hessian equation allowing a
subsolution nonlinearity `f_sub` that dominates `f` strictly above the initial value `a`. -/
theorem piKHessian_radial_comparison_ge_init {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f f_sub : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ} (hf_dom : ∀ t, a < t → f t ≤ f_sub t)
    (hsol : IsCauchySolOn (((n : ℝ) * (p - β - 1) /
      ((k : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (p - 1))) ^ ((k : ℝ) / ((n : ℝ) * (p - β - 1))))
      (((k : ℝ) - 1) / (p - 1)) ((n : ℝ) * (α / (k : ℝ) + (1 / (k : ℝ) - 1) * β / (p - 1) + 1))
      ((n : ℝ) * (p - β - 1) / (k : ℝ)) a (fun t ↦ (f t) ^ ((n : ℝ) / (k : ℝ))) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧
        ‖x‖ ^ α * ‖gradient u x‖ ^ β * f_sub (u x) ≤ normalizedPiKVec k lam) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_pos hn hk1 hp hα hβ
  refine radial_comparison_core hn hp hC hq hθ hτ
    (hf_cont.rpow_const fun t ↦ Or.inl (hf_pos t).ne')
    (fun t ↦ Real.rpow_pos_of_pos (hf_pos t) _) hsol hblow hu1 hu2 (fun x hx ↦ by
      obtain ⟨hdiff, lam, hEig, hcone, _⟩ := hpde x hx
      rw [trace_eq_sum_of_hasRealEigenvalues hEig]
      exact ⟨hdiff, trace_pos_of_mem_piKVecCone hk1 hkn hcone⟩) ?_
  intro R' hR'0 hR'R χ hχ_cont hχ_pos hχ_lt1 x hxB hx0 w hu_at hw_at hloc_max hgrad_w_ne hv_lt
  obtain ⟨_, lamU, hEigU, hconeU, hineqU⟩ := hpde x hx0
  have ha_lt : a < u x := (cauchySolOn_init_lt hsol ⟨norm_pos_iff.mpr hx0,
    (by simpa [Metric.mem_ball] using hxB : ‖x‖ < R').trans hR'R⟩).trans hv_lt
  have hweight_nn : 0 ≤ ‖x‖ ^ α * ‖gradient u x‖ ^ β :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) α) (Real.rpow_nonneg (norm_nonneg _) β)
  have hineqF : ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lamU :=
    (mul_le_mul_of_nonneg_left (hf_dom (u x) ha_lt) hweight_nn).trans hineqU
  obtain ⟨hEigW, hpde_w⟩ := normalizedPiKVec_pHessian_perturbedBarrier hn hk1 hkn hp hα hβ
    hR'0 hR'R hf_cont hf_pos hχ_cont (fun t _ ↦ hχ_pos t) hsol hxB hx0
  exact contradiction_of_strict_sub_factor hf_mono hf_pos (by positivity) hx0 hgrad_w_ne
    (gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax hu_at hw_at hloc_max).1
    (hχ_pos ‖x‖) (hχ_lt1 ‖x‖) hv_lt
    ((hineqF.trans ((pHessian_comparison_at_max hp hk1 hkn hu_at hw_at hloc_max hgrad_w_ne).2
      hEigU hEigW hconeU)).trans_eq hpde_w)

end Papers.arxiv_2601_05550
