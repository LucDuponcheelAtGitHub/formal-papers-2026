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

public import Papers.arxiv_2606_20685.Duhamel
public import Papers.arxiv_2606_20685.LaplaceResolvent
public import Papers.arxiv_2606_20685.PositivityEquilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Linearized Stability Principle and Small-Delay Stability

Formalization of the nonlinear linearized stability principle and small-delay stability theorem
for the delayed generalized Lotka–Volterra system in
Carlo Cattani (`arXiv:2606.20685`, Section 5):

1. **Exponential and asymptotic stability from negative characteristic spectrum**: if every root
   $\lambda$ of $\Delta(\lambda) = 0$ satisfies $\mathrm{Re}\,\lambda < 0$, then the equilibrium
   $x^\ast$ is locally exponentially stable, hence locally asymptotically and Lyapunov stable.
   Proved via the contour-shift fundamental-matrix bound (`LaplaceResolvent.lean`), Duhamel
   variation-of-constants (`Duhamel.lean`), global clamped existence (`PositivityEquilibria.lean`),
   and a continuity-bootstrap argument.
2. **Instability from an unstable characteristic root**: if there exists a characteristic root
   $\lambda$ with $\mathrm{Re}\,\lambda > 0$, then $x^\ast$ fails to be Lyapunov stable (hence also
   fails to be asymptotically or exponentially stable), proved by a Henry rightmost-eigenvalue
   bootstrap against the Duhamel representation.
3. **Combined principle and small-delay stability**: packages both branches as
   `linearized_stability_principle` and deduces local exponential, Lyapunov, and asymptotic
   stability for sufficiently small interaction delays when $B = \mathrm{diag}(x^\ast) A$ is
   Hurwitz stable.

## Main declarations

* `isEquilibriumLyapunovStable_of_isEquilibriumExpStable`,
  `isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable`.
* `isEquilibriumExpStable_of_forall_charDet_re_neg`,
  `isEquilibriumAsymptoticallyStable_of_forall_charDet_re_neg`,
  `isEquilibriumLyapunovStable_of_forall_charDet_re_neg`,
  `isEquilibriumExpStable_of_interior_of_forall_charDet_re_neg`,
  `isEquilibriumAsymptoticallyStable_of_interior_of_forall_charDet_re_neg`,
  `isEquilibriumLyapunovStable_of_interior_of_forall_charDet_re_neg`.
* `not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos`,
  `not_isEquilibriumAsymptoticallyStable_of_exists_charDet_re_pos`,
  `not_isEquilibriumExpStable_of_exists_charDet_re_pos`,
  `not_isEquilibriumLyapunovStable_of_interior_of_exists_charDet_re_pos`,
  `not_isEquilibriumAsymptoticallyStable_of_interior_of_exists_charDet_re_pos`,
  `not_isEquilibriumExpStable_of_interior_of_exists_charDet_re_pos`.
* `linearized_stability_principle`, `linearized_stability_principle_of_interior`,
  `small_delay_exp_stability`, `small_delay_stability`, `small_delay_lyapunov_stability`,
  `small_delay_stability_of_interior`.

## Source correspondence

* Source: `4_delayed.tex` (`arXiv:2606.20685`), Section 5
  (`\label{thm:linearized-stability-principle}`, L1492–1521, and
  `\label{thm:small-delay-stability}`, L1531–1568).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix

/-! ### 1. General Stability Implications and Bootstrap Helpers -/

section Helpers

/-- Local exponential stability of a delayed Lotka–Volterra equilibrium implies Lyapunov stability
(including uniform control of all local solutions via local uniqueness). -/
theorem isEquilibriumLyapunovStable_of_isEquilibriumExpStable {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} {hδ : IsInteractionDelay δ}
    {xStar : ι → ℝ} (hexp : IsEquilibriumExpStable r A δ hδ xStar) :
    IsEquilibriumLyapunovStable r A δ hδ xStar := by
  rw [isEquilibriumExpStable_def] at hexp
  rcases hexp with ⟨η₀, hη₀, C, hC, γ, hγ, hball⟩
  rw [isEquilibriumLyapunovStable_def]
  intro ε hε
  refine ⟨min η₀ (ε / C), lt_min hη₀ (div_pos hε hC), fun φ hφ ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hdecay⟩ := hball φ (hφ.trans_le (min_le_left _ _))
  refine ⟨⟨x, hx⟩, fun Tmax y hy τ hτ ↦ ?_⟩
  have heq := eqOn_of_isLocalDelayedLVSol hδ hy (hx.isLocalDelayedLVSol hy.1)
  rw [heq ⟨(neg_nonpos.mpr (maxDelay_nonneg hδ)).trans hτ.1, hτ.2⟩]
  have hbd := hdecay x hx τ hτ.1
  have hexp_le : Real.exp (-γ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hτ.1)
  have hlt : C * ‖φ - ContinuousMap.const _ xStar‖ < ε := by
    calc C * ‖φ - ContinuousMap.const _ xStar‖
        < C * (ε / C) := mul_lt_mul_of_pos_left (hφ.trans_le (min_le_right _ _)) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  exact hbd.trans_lt
    ((mul_le_of_le_one_right (mul_nonneg hC.le (norm_nonneg _)) hexp_le).trans_lt hlt)

/-- Local exponential stability of a delayed Lotka–Volterra equilibrium implies local asymptotic
stability. -/
theorem isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} {hδ : IsInteractionDelay δ}
    {xStar : ι → ℝ} (hexp : IsEquilibriumExpStable r A δ hδ xStar) :
    IsEquilibriumAsymptoticallyStable r A δ hδ xStar := by
  have hlyap := isEquilibriumLyapunovStable_of_isEquilibriumExpStable hexp
  rw [isEquilibriumExpStable_def] at hexp
  rcases hexp with ⟨η₀, hη₀, C, _, γ, hγ, hball⟩
  rw [isEquilibriumAsymptoticallyStable_def]
  refine ⟨hlyap, η₀, hη₀, fun φ hφ x hx ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : Tendsto (fun τ : ℝ ↦ Real.exp (-γ * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using he.const_mul (C * ‖φ - ContinuousMap.const _ xStar‖))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (hball φ hφ).2 x hx τ hτ

private lemma integral_exp_mul_le {a t : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..t, Real.exp (a * s) ≤ Real.exp (a * t) / a := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp ha.ne', mul_zero, integral_exp,
    Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (inv_nonneg.mpr ha.le)).trans_eq
    (by ring)

private lemma exp_mul_mul_exp_neg_mul (a b : ℝ) :
    Real.exp (a * b) * Real.exp (-a * b) = 1 := by
  rw [← Real.exp_add, show a * b + -a * b = 0 by ring, Real.exp_zero]

private lemma forall_Icc_lt_zero_of_bootstrap {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 < 0)
    (hboot : ∀ t₁ ∈ Ioc 0 T, (∀ t ∈ Icc 0 t₁, f t ≤ 0) → f t₁ < 0) :
    ∀ t ∈ Icc 0 T, f t < 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ := hnot
  let S : Set ℝ := {t ∈ Icc 0 T | 0 ≤ f t}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem, ht₀_ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by rw [h0] at ht₁_mem; linarith [ht₁_mem.2]
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 ht₁_ne.symm
  have ht₁_le_seq : ∀ t ∈ Icc 0 t₁, f t ≤ 0 := fun t ht ↦ by
    rcases ht.2.lt_or_eq with hlt | rfl
    · by_contra hgt; push Not at hgt
      exact not_le_of_gt hlt (csInf_le hS_bdd ⟨⟨ht.1, hlt.le.trans ht₁_mem.1.2⟩, hgt.le⟩)
    · let seq : ℕ → ℝ := fun n ↦ t₁ - t₁ / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Icc 0 t₁ := fun n ↦ by
        have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < t₁ / ((n : ℝ) + 2) := div_pos ht₁_pos (by linarith)
        have hle_half : t₁ / ((n : ℝ) + 2) ≤ t₁ / 2 :=
          div_le_div_of_nonneg_left ht₁_pos.le (by norm_num) hden
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_lt : ∀ n : ℕ, f (seq n) ≤ 0 := fun n ↦ by
        have hpos : 0 < t₁ / ((n : ℝ) + 2) := div_pos ht₁_pos (by positivity)
        have hlt : seq n < t₁ := by dsimp [seq]; linarith
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hlt (csInf_le hS_bdd
          ⟨⟨(hseq_mem n).1, (hseq_mem n).2.trans ht₁_mem.1.2⟩, hgt.le⟩)
      have hseq_lim : Tendsto seq atTop (𝓝 t₁) := by
        have hdiv : Tendsto (fun n : ℕ ↦ t₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [seq, sub_zero] using tendsto_const_nhds.sub hdiv
      have hcont_t₁ : ContinuousWithinAt f (Icc 0 t₁) t₁ :=
        (hf t₁ ht₁_mem.1).mono (Icc_subset_Icc_right ht₁_mem.1.2)
      exact le_of_tendsto (hcont_t₁.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall hseq_mem))) (Eventually.of_forall hseq_lt)
  linarith [hboot t₁ ⟨ht₁_pos, ht₁_mem.1.2⟩ ht₁_le_seq, ht₁_mem.2]

private lemma continuousOn_historySegment_of_Ici {ι : Type*} {δ : ι → ι → ℝ}
    {u : ℝ → ι → ℝ} (hu : ContinuousOn u (Ici (-maxDelay δ))) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (ODE.historySegment u s) (Icc (-maxDelay δ) 0) :=
  hu.comp (continuous_const.add continuous_id).continuousOn fun _ hθ ↦ by
    simpa only [mem_Ici] using by linarith [hs, hθ.1]

private lemma continuousOn_delayedLVNonlinearRem_historySegment {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {u : ℝ → ι → ℝ}
    (hu : ContinuousOn u (Ici (-maxDelay δ))) :
    ContinuousOn (fun s ↦ delayedLVNonlinearRem A δ (ODE.historySegment u s)) (Ici 0) := by
  rw [continuousOn_pi]
  intro i
  have heq : (fun s ↦ delayedLVNonlinearRem A δ (ODE.historySegment u s) i) =
      fun s ↦ u s i * ∑ j : ι, A i j * u (s - δ i j) j := by
    ext s
    simp [delayedLVNonlinearRem_apply, ODE.historySegment_apply, sub_eq_add_neg]
  rw [heq]
  have hu0 : ContinuousOn (fun s ↦ u s i) (Ici 0) :=
    (continuous_apply i).comp_continuousOn
      (hu.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr (maxDelay_nonneg hδ))))
  refine hu0.mul (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
  refine continuousOn_const.mul ((continuous_apply j).comp_continuousOn ?_)
  exact hu.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
    simpa only [mem_Ici] using by linarith [mem_Ici.mp hs, le_maxDelay δ i j]

private lemma historySupNorm_sub_const_eq_norm {ι : Type*} [Fintype ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (φ : HistorySpace δ) :
    ODE.historySupNorm (maxDelay δ) (fun t ↦ extendHistory hδ φ t - xStar) =
      ‖φ - ContinuousMap.const _ xStar‖ := by
  let dφ : HistorySpace δ := φ - ContinuousMap.const _ xStar
  have heq : (fun t ↦ extendHistory hδ φ t - xStar) =
      fun t ↦ dφ (projIcc (-maxDelay δ) 0 (neg_nonpos.mpr (maxDelay_nonneg hδ)) t) := by
    ext t i
    simp [dφ, extendHistory_apply]
  rw [heq]
  exact ODE.historySupNorm_projIcc_eq_norm (maxDelay_nonneg hδ) dφ

private lemma duhamelHomConst_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {K γ : ℝ} (hK : 0 ≤ K)
    (hY : ∀ τ ≥ (0 : ℝ), ‖fundamentalMatrix A δ xStar τ‖ ≤ K * Real.exp (γ * τ)) :
    1 ≤ duhamelHomConst ι A δ xStar K γ := by
  let ϕ : ℝ → ι → ℝ := fun _ _ ↦ 1
  have hϕ_norm : ‖(fun _ : ι ↦ (1 : ℝ))‖ = 1 := by
    simpa only [Real.norm_eq_abs, abs_one] using pi_norm_const (1 : ℝ)
  have hsup : ODE.historySupNorm (maxDelay δ) ϕ = 1 := le_antisymm
    (ODE.historySupNorm_le_of_forall_le (maxDelay_nonneg hδ) fun _ _ ↦ hϕ_norm.le)
    (hϕ_norm.ge.trans (ODE.norm_apply_le_historySupNorm continuousOn_const
      ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩))
  have hbd := norm_duhamelCurve_le_of_exp_bound A hδ xStar (ϕ := ϕ) (g := (0 : ℝ → ι → ℝ))
    continuousOn_const continuousOn_const hK hY (t := 0) le_rfl
  rw [duhamelCurve_eqOn_init A δ xStar ϕ 0 ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩,
    hsup, mul_zero, Real.exp_zero, mul_one, mul_one, intervalIntegral.integral_same, mul_zero,
    add_zero] at hbd
  simpa only [ϕ, hϕ_norm] using hbd

end Helpers

/-! ### 2. Stable Branch of the Linearized Stability Principle -/

section StableBranch

private lemma isEquilibriumExpStable_of_forall_charDet_re_neg_nonempty {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumExpStable r A δ hδ xStar := by
  obtain ⟨α, hα, hα_bd⟩ := spectralBound_lt_zero_of_forall_re_neg A hδ xStar hneg
  let γ : ℝ := -(α / 2)
  have hno_root : ∀ lam : ℂ, γ ≤ lam.re → charDet A δ xStar lam ≠ 0 := fun lam hlam hroot ↦ by
    linarith [hα_bd lam hroot, show γ = -(α / 2) from rfl]
  obtain ⟨K, hK, hY⟩ :=
    exists_norm_fundamentalMatrix_le_exp_of_forall_charDet_ne_zero A hδ xStar hno_root
  let β : ℝ := α / 4
  have hβ : 0 < β := by dsimp [β]; positivity
  let C_hom : ℝ := duhamelHomConst ι A δ xStar K γ
  have hChom_nn : 0 ≤ C_hom := le_trans zero_le_one (duhamelHomConst_ge_one A hδ xStar hK hY)
  let C_N : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hCN_nn : 0 ≤ C_N := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let D : ℝ := (Fintype.card ι : ℝ) * K * C_N * Real.exp (β * maxDelay δ) * (4 / α)
  have hD_nn : 0 ≤ D := by positivity
  let ε₀ : ℝ := min 1 (1 / (2 * (D + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos one_pos (by linarith))
  have hDε₀ : D * ε₀ ≤ 1 / 2 := by
    calc D * ε₀ ≤ D * (1 / (2 * (D + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD_nn
      _ = (D / (D + 1)) * (1 / 2) := by field_simp [(by positivity : 0 < D + 1).ne']
      _ ≤ 1 * (1 / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  let η₀ : ℝ := ε₀ / (4 * (C_hom + 1))
  have hη₀_pos : 0 < η₀ := div_pos hε₀_pos (by linarith)
  have hη₀_lt : η₀ < ε₀ / 2 := by rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  let R : ℝ := ‖xStar‖ + ε₀
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) hε₀_pos.le
  let C_exp : ℝ := 2 * (C_hom + 1)
  have hCexp_pos : 0 < C_exp := by dsimp [C_exp]; linarith
  refine ⟨η₀, hη₀_pos, C_exp, hCexp_pos, β, hβ, fun φ hφ ↦ ?_⟩
  let dφ : HistorySpace δ := φ - ContinuousMap.const _ xStar
  have hdφ_lt : ‖dφ‖ < η₀ := hφ
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (maxDelay_nonneg hδ)
    (isRetardedLipschitz_clampedLVField r A hδ hR_nn) (continuous_extendHistory hδ φ).continuousOn
  let u : ℝ → ι → ℝ := fun t ↦ x t - xStar
  let ϕ_u : ℝ → ι → ℝ := fun t ↦ extendHistory hδ φ t - xStar
  let g : ℝ → ι → ℝ := fun s ↦ delayedLVNonlinearRem A δ (ODE.historySegment u s)
  have hu_cont : ContinuousOn u (Ici (-maxDelay δ)) := hx.continuousOn.sub continuousOn_const
  have hϕ_cont : ContinuousOn ϕ_u (Icc (-maxDelay δ) 0) :=
    (continuous_extendHistory hδ φ).continuousOn.sub continuousOn_const
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_delayedLVNonlinearRem_historySegment A hδ hu_cont
  have hϕ_norm : ODE.historySupNorm (maxDelay δ) ϕ_u = ‖dφ‖ :=
    historySupNorm_sub_const_eq_norm hδ xStar φ
  have hu_init_bd : ∀ t ∈ Icc (-maxDelay δ) 0, ‖u t‖ < η₀ := fun t ht ↦ by
    have hut : u t = dφ ⟨t, ht⟩ := by simp [dφ, u, hx.eqOn ht, extendHistory_of_mem hδ φ ht]
    rw [hut]
    exact (dφ.norm_coe_le_norm ⟨t, ht⟩).trans_lt hdφ_lt
  have hu_step_duhamel : ∀ {t₁ : ℝ}, 0 ≤ t₁ → (∀ t ∈ Icc 0 t₁, ‖u t‖ ≤ ε₀) →
      ∀ t ∈ Icc (-maxDelay δ) t₁, Real.exp (β * t) * ‖u t‖ ≤ C_exp * ‖dφ‖ := by
    intro t₁ ht₁_nn hu_bd
    have hu_all : ∀ τ ∈ Icc (-maxDelay δ) t₁, ‖u τ‖ ≤ ε₀ := fun τ hτ ↦ by
      by_cases hτ0 : τ ≤ 0
      · exact ((hu_init_bd τ ⟨hτ.1, hτ0⟩).trans hη₀_lt).le.trans (by linarith)
      · exact hu_bd τ ⟨(not_le.mp hτ0).le, hτ.2⟩
    have hu_cont_t₁ : ContinuousOn u (Icc (-maxDelay δ) t₁) := hu_cont.mono Icc_subset_Ici_self
    have hu_init_t₁ : EqOn u ϕ_u (Icc (-maxDelay δ) 0) := fun t ht ↦ by simp [u, ϕ_u, hx.eqOn ht]
    have hu_deriv : ∀ τ ∈ Icc (0 : ℝ) t₁, HasDerivWithinAt u
        (delayedLVLinearPathOp A δ xStar (ODE.historySegment u τ) + g τ) (Icc 0 t₁) τ := by
      intro τ hτ
      have hclamp : clampedLVField r A δ R (ODE.historySegment x τ) =
          delayedLVField r A δ (ODE.historySegment x τ) := by
        refine clampedLVField_eq_delayedLVField_of_norm_le r A hδ fun θ hθ ↦ ?_
        have hx_eq : x (τ + θ) = xStar + u (τ + θ) := by simp [u]
        rw [ODE.historySegment_apply, hx_eq]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hu_all (τ + θ)
          ⟨by linarith [hτ.1, hθ.1], by linarith [hτ.2, hθ.2]⟩))
      have hseg : ODE.historySegment x τ = fun s ↦ xStar + ODE.historySegment u τ s := by
        ext s i; simp [u, ODE.historySegment_apply]
      have hd := ((hx.hasDerivWithinAt τ hτ.1).mono
        (Icc_subset_Ici_self : Icc 0 t₁ ⊆ Ici 0)).sub_const xStar
      rwa [hclamp, hseg, delayedLVField_eq_linear_add_rem r A δ xStar hr] at hd
    have hduh := duhamel_representation_of_hasDerivWithinAt A hδ xStar hϕ_cont hg_cont ht₁_nn
      hu_init_t₁ hu_cont_t₁ hu_deriv
    have hW_cont : ContinuousOn (fun s ↦ Real.exp (β * s) * ‖u s‖) (Icc (-maxDelay δ) t₁) :=
      (Continuous.continuousOn (by fun_prop)).mul hu_cont_t₁.norm
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, neg_nonpos.mpr (maxDelay_nonneg hδ), ht₁_nn⟩ hW_cont
    let M : ℝ := Real.exp (β * s₀) * ‖u s₀‖
    have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hM_le : M ≤ C_exp * ‖dφ‖ := by
      by_cases hs₀0 : s₀ ≤ 0
      · have hexp_le : Real.exp (β * s₀) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hs₀0)
        have h1 : M ≤ ‖dφ‖ := by
          have hus : u s₀ = dφ ⟨s₀, hs₀_mem.1, hs₀0⟩ := by
            simp [dφ, u, hx.eqOn ⟨hs₀_mem.1, hs₀0⟩, extendHistory_of_mem hδ φ ⟨hs₀_mem.1, hs₀0⟩]
          calc M ≤ 1 * ‖u s₀‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
            _ = ‖dφ ⟨s₀, hs₀_mem.1, hs₀0⟩‖ := by rw [one_mul, hus]
            _ ≤ ‖dφ‖ := dφ.norm_coe_le_norm _
        exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) (by dsimp [C_exp]; linarith))
      · have hs₀_pos : 0 ≤ s₀ := (not_le.mp hs₀0).le
        have hcurve := norm_duhamelCurve_le_of_exp_bound A hδ xStar hϕ_cont hg_cont hK hY hs₀_pos
        rw [← hduh hs₀_mem, hϕ_norm] at hcurve
        let B_int : ℝ := C_N * ε₀ * M * Real.exp (β * maxDelay δ) * Real.exp (γ * s₀)
        have hB_nn : 0 ≤ B_int := by positivity
        have hi_left : IntervalIntegrable (fun s ↦ Real.exp (γ * (s₀ - s)) * ‖g s‖)
            volume 0 s₀ :=
          ((Continuous.continuousOn (by fun_prop)).mul
            ((hg_cont.mono Icc_subset_Ici_self).norm)).intervalIntegrable_of_Icc hs₀_pos
        have hi_right : IntervalIntegrable (fun s ↦ B_int * Real.exp ((α / 4) * s))
            volume 0 s₀ := (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hs₀_pos
        have hmono : ∫ s in (0 : ℝ)..s₀, Real.exp (γ * (s₀ - s)) * ‖g s‖ ≤
            B_int * ((4 / α) * Real.exp ((α / 4) * s₀)) := by
          refine (intervalIntegral.integral_mono_on hs₀_pos hi_left hi_right fun s hs ↦ ?_).trans
            ?_
          · have hseg_1 : ODE.historySupNorm (maxDelay δ) (ODE.historySegment u s) ≤ ε₀ :=
              ODE.historySupNorm_le_of_forall_le (maxDelay_nonneg hδ) fun θ hθ ↦ by
                rw [ODE.historySegment_apply]
                exact hu_all (s + θ)
                  ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hs₀_mem.2, hθ.2]⟩
            have hseg_2 : ODE.historySupNorm (maxDelay δ) (ODE.historySegment u s) ≤
                M * Real.exp (β * maxDelay δ) * Real.exp (-β * s) :=
              ODE.historySupNorm_le_of_forall_le (maxDelay_nonneg hδ) fun θ hθ ↦ by
                have hM_sθ : Real.exp (β * (s + θ)) * ‖u (s + θ)‖ ≤ M :=
                  hs₀_max ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hs₀_mem.2, hθ.2]⟩
                have hneg_θ : -β * θ ≤ β * maxDelay δ := by
                  linarith [mul_le_mul_of_nonneg_left (neg_le_neg hθ.1) hβ.le]
                have hexp_inv : Real.exp (-β * (s + θ)) ≤
                    Real.exp (β * maxDelay δ) * Real.exp (-β * s) := by
                  rw [show -β * (s + θ) = -β * θ + -β * s by ring, Real.exp_add]
                  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hneg_θ) (Real.exp_pos _).le
                rw [ODE.historySegment_apply]
                calc ‖u (s + θ)‖ = (Real.exp (β * (s + θ)) * ‖u (s + θ)‖) *
                        Real.exp (-β * (s + θ)) := by
                      rw [mul_assoc, mul_comm ‖u (s + θ)‖, ← mul_assoc,
                        exp_mul_mul_exp_neg_mul β (s + θ), one_mul]
                  _ ≤ M * (Real.exp (β * maxDelay δ) * Real.exp (-β * s)) :=
                      mul_le_mul hM_sθ hexp_inv (Real.exp_pos _).le hM_nn
                  _ = M * Real.exp (β * maxDelay δ) * Real.exp (-β * s) := by ring
            have hg_bd : ‖g s‖ ≤
                C_N * ε₀ * M * Real.exp (β * maxDelay δ) * Real.exp (-β * s) := by
              have hrem := norm_delayedLVNonlinearRem_le A hδ
                (continuousOn_historySegment_of_Ici hu_cont hs.1)
              have hsq : ODE.historySupNorm (maxDelay δ) (ODE.historySegment u s) ^ 2 ≤
                  ε₀ * (M * Real.exp (β * maxDelay δ) * Real.exp (-β * s)) := by
                rw [sq]; exact mul_le_mul hseg_1 hseg_2 (ODE.historySupNorm_nonneg _ _) hε₀_pos.le
              exact hrem.trans ((mul_le_mul_of_nonneg_left hsq hCN_nn).trans_eq (by ring))
            have hexp_prod : Real.exp (γ * (s₀ - s)) * Real.exp (-β * s) =
                Real.exp (γ * s₀) * Real.exp ((α / 4) * s) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [γ, β]; ring
            calc Real.exp (γ * (s₀ - s)) * ‖g s‖
                ≤ Real.exp (γ * (s₀ - s)) *
                    (C_N * ε₀ * M * Real.exp (β * maxDelay δ) * Real.exp (-β * s)) :=
                  mul_le_mul_of_nonneg_left hg_bd (Real.exp_pos _).le
              _ = C_N * ε₀ * M * Real.exp (β * maxDelay δ) *
                    (Real.exp (γ * (s₀ - s)) * Real.exp (-β * s)) := by ring
              _ = B_int * Real.exp ((α / 4) * s) := by rw [hexp_prod]; dsimp [B_int]; ring
          · rw [intervalIntegral.integral_const_mul]
            exact (mul_le_mul_of_nonneg_left (integral_exp_mul_le (by positivity)) hB_nn).trans_eq
              (by ring)
        have hexp_γ_β : Real.exp (γ * s₀) ≤ Real.exp (-β * s₀) :=
          Real.exp_le_exp.mpr (by dsimp [γ, β]; nlinarith)
        have hexp_comb : Real.exp (γ * s₀) * Real.exp ((α / 4) * s₀) = Real.exp (-β * s₀) := by
          rw [← Real.exp_add]; congr 1; dsimp [γ, β]; ring
        have h1 := mul_le_mul_of_nonneg_left hcurve (Real.exp_pos (β * s₀)).le
        have h2 : Real.exp (β * s₀) * (C_hom * ‖dφ‖ * Real.exp (γ * s₀)) ≤ C_hom * ‖dφ‖ := by
          calc Real.exp (β * s₀) * (C_hom * ‖dφ‖ * Real.exp (γ * s₀))
              ≤ Real.exp (β * s₀) * (C_hom * ‖dφ‖ * Real.exp (-β * s₀)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_γ_β
                  (mul_nonneg hChom_nn (norm_nonneg _))) (Real.exp_pos _).le
            _ = C_hom * ‖dφ‖ * (Real.exp (β * s₀) * Real.exp (-β * s₀)) := by ring
            _ = C_hom * ‖dφ‖ := by rw [exp_mul_mul_exp_neg_mul β s₀, mul_one]
        have h3 : Real.exp (β * s₀) * ((Fintype.card ι : ℝ) * K *
            ∫ s in (0 : ℝ)..s₀, Real.exp (γ * (s₀ - s)) * ‖g s‖) ≤ (1 / 2) * M := by
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hK))
            (Real.exp_pos (β * s₀)).le
          calc Real.exp (β * s₀) * ((Fintype.card ι : ℝ) * K *
                ∫ s in (0 : ℝ)..s₀, Real.exp (γ * (s₀ - s)) * ‖g s‖)
              ≤ Real.exp (β * s₀) * ((Fintype.card ι : ℝ) * K *
                  (B_int * ((4 / α) * Real.exp ((α / 4) * s₀)))) := hmul
            _ = (D * ε₀) * M * (Real.exp (β * s₀) *
                  (Real.exp (γ * s₀) * Real.exp ((α / 4) * s₀))) := by dsimp [D, B_int]; ring
            _ = (D * ε₀) * M := by rw [hexp_comb, exp_mul_mul_exp_neg_mul β s₀, mul_one]
            _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hDε₀ hM_nn
        have hM_half : M ≤ C_hom * ‖dφ‖ + (1 / 2) * M := by
          calc M ≤ Real.exp (β * s₀) * (C_hom * ‖dφ‖ * Real.exp (γ * s₀) +
                (Fintype.card ι : ℝ) * K *
                  ∫ s in (0 : ℝ)..s₀, Real.exp (γ * (s₀ - s)) * ‖g s‖) := h1
            _ = Real.exp (β * s₀) * (C_hom * ‖dφ‖ * Real.exp (γ * s₀)) +
                Real.exp (β * s₀) * ((Fintype.card ι : ℝ) * K *
                  ∫ s in (0 : ℝ)..s₀, Real.exp (γ * (s₀ - s)) * ‖g s‖) := by ring
            _ ≤ C_hom * ‖dφ‖ + (1 / 2) * M := add_le_add h2 h3
        have hdφ_nn : 0 ≤ ‖dφ‖ := norm_nonneg _
        dsimp [C_exp]; linarith
    exact fun t ht ↦ (hs₀_max ht).trans hM_le
  have hu_lt_half : ∀ t ≥ (0 : ℝ), ‖u t‖ < ε₀ / 2 := fun T hT ↦ by
    have hboot : ∀ t ∈ Icc 0 T, ‖u t‖ - ε₀ / 2 < 0 := by
      refine forall_Icc_lt_zero_of_bootstrap
        ((hu_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
          (neg_nonpos.mpr (maxDelay_nonneg hδ))))).norm.sub continuousOn_const) ?_ ?_
      · linarith [hu_init_bd 0 ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩]
      · intro t₁ ht₁ hle
        have hbd : ∀ t ∈ Icc 0 t₁, ‖u t‖ ≤ ε₀ := fun t ht ↦ by linarith [hle t ht]
        have hexp_t₁ := hu_step_duhamel ht₁.1.le hbd t₁
          ⟨(neg_nonpos.mpr (maxDelay_nonneg hδ)).trans ht₁.1.le, le_rfl⟩
        have h1_exp : 1 ≤ Real.exp (β * t₁) := Real.one_le_exp (mul_nonneg hβ.le ht₁.1.le)
        have hult : ‖u t₁‖ < ε₀ / 2 := by
          calc ‖u t₁‖ ≤ Real.exp (β * t₁) * ‖u t₁‖ := le_mul_of_one_le_left (norm_nonneg _) h1_exp
            _ ≤ C_exp * ‖dφ‖ := hexp_t₁
            _ < C_exp * η₀ := mul_lt_mul_of_pos_left hdφ_lt hCexp_pos
            _ = ε₀ / 2 := by
                dsimp [C_exp, η₀]; field_simp [(by positivity : 0 < C_hom + 1).ne']; norm_num
        linarith
    linarith [hboot T ⟨hT, le_rfl⟩]
  have hu_all_lt : ∀ t ≥ -maxDelay δ, ‖u t‖ < ε₀ / 2 := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · exact (hu_init_bd t ⟨ht, ht0⟩).trans hη₀_lt
    · exact hu_lt_half t (not_le.mp ht0).le
  have hx_glob : IsGlobalDelayedLVSol r A δ hδ φ x := by
    refine ⟨hx.eqOn, hx.continuousOn, fun t ht ↦ ?_⟩
    have hclamp : clampedLVField r A δ R (ODE.historySegment x t) =
        delayedLVField r A δ (ODE.historySegment x t) := by
      refine clampedLVField_eq_delayedLVField_of_norm_le r A hδ fun θ hθ ↦ ?_
      have hx_eq : x (t + θ) = xStar + u (t + θ) := by simp [u]
      rw [ODE.historySegment_apply, hx_eq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((hu_all_lt (t + θ) (by linarith [mem_Ici.mp ht, hθ.1])).le.trans (by linarith)))
    simpa only [hclamp] using hx.hasDerivWithinAt t ht
  refine ⟨⟨x, hx_glob⟩, fun y hy τ hτ ↦ ?_⟩
  have heq : y τ = x τ := by
    have hloc := eqOn_of_isLocalDelayedLVSol hδ
      (hy.isLocalDelayedLVSol (by linarith : (0 : ℝ) < τ + 1))
      (hx_glob.isLocalDelayedLVSol (by linarith : (0 : ℝ) < τ + 1))
    exact hloc ⟨(neg_nonpos.mpr (maxDelay_nonneg hδ)).trans hτ, by linarith⟩
  rw [heq]
  have hexp_τ := hu_step_duhamel hτ
    (fun t ht ↦ (hu_lt_half t ht.1).le.trans (half_le_self hε₀_pos.le))
    τ ⟨(neg_nonpos.mpr (maxDelay_nonneg hδ)).trans hτ, le_rfl⟩
  calc ‖u τ‖ = (Real.exp (β * τ) * ‖u τ‖) * Real.exp (-β * τ) := by
        rw [mul_assoc, mul_comm ‖u τ‖, ← mul_assoc, exp_mul_mul_exp_neg_mul β τ, one_mul]
    _ ≤ C_exp * ‖dφ‖ * Real.exp (-β * τ) :=
        mul_le_mul_of_nonneg_right hexp_τ (Real.exp_pos _).le

/-- **Stable branch (exponential stability)**: if $r + A x^\ast = 0$ and every root $\lambda$ of
the characteristic equation $\Delta(\lambda) = 0$ satisfies $\mathrm{Re}\,\lambda < 0$, then
$x^\ast$ is locally exponentially stable. -/
theorem isEquilibriumExpStable_of_forall_charDet_re_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumExpStable r A δ hδ xStar := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [isEquilibriumExpStable_def]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun φ _ ↦ ?_⟩
    have hx_sol : IsGlobalDelayedLVSol r A δ hδ φ (fun _ ↦ xStar) := by
      refine ⟨fun t _ ↦ by ext i; exact isEmptyElim i, continuousOn_const, fun t _ ↦ ?_⟩
      have hzero : delayedLVField r A δ (ODE.historySegment (fun _ ↦ xStar) t) = 0 := by
        ext i; exact isEmptyElim i
      rw [hzero]
      exact hasDerivWithinAt_const t (Ici 0) xStar
    refine ⟨⟨_, hx_sol⟩, fun x _ τ _ ↦ ?_⟩
    have hx_eq : x τ - xStar = 0 := by ext i; exact isEmptyElim i
    rw [hx_eq, norm_zero]
    positivity
  · exact isEquilibriumExpStable_of_forall_charDet_re_neg_nonempty hδ hr hneg

/-- **Stable branch (asymptotic stability)**: if $r + A x^\ast = 0$ and all characteristic roots
satisfy $\mathrm{Re}\,\lambda < 0$, then $x^\ast$ is locally asymptotically stable. -/
theorem isEquilibriumAsymptoticallyStable_of_forall_charDet_re_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumAsymptoticallyStable r A δ hδ xStar :=
  isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable
    (isEquilibriumExpStable_of_forall_charDet_re_neg hδ hr hneg)

/-- **Stable branch (Lyapunov stability)**: if $r + A x^\ast = 0$ and all characteristic roots
satisfy $\mathrm{Re}\,\lambda < 0$, then $x^\ast$ is locally Lyapunov stable. -/
theorem isEquilibriumLyapunovStable_of_forall_charDet_re_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumLyapunovStable r A δ hδ xStar :=
  isEquilibriumLyapunovStable_of_isEquilibriumExpStable
    (isEquilibriumExpStable_of_forall_charDet_re_neg hδ hr hneg)

/-- Interior-equilibrium convenience wrapper for `isEquilibriumExpStable_of_forall_charDet_re_neg`.
-/
theorem isEquilibriumExpStable_of_interior_of_forall_charDet_re_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumExpStable r A δ hδ xStar :=
  isEquilibriumExpStable_of_forall_charDet_re_neg hδ
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hneg

/-- Interior-equilibrium convenience wrapper for
`isEquilibriumAsymptoticallyStable_of_forall_charDet_re_neg`. -/
theorem isEquilibriumAsymptoticallyStable_of_interior_of_forall_charDet_re_neg {ι : Type*}
    [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumAsymptoticallyStable r A δ hδ xStar :=
  isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable
    (isEquilibriumExpStable_of_interior_of_forall_charDet_re_neg hδ hx hneg)

/-- Interior-equilibrium convenience wrapper for
`isEquilibriumLyapunovStable_of_forall_charDet_re_neg`. -/
theorem isEquilibriumLyapunovStable_of_interior_of_forall_charDet_re_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    IsEquilibriumLyapunovStable r A δ hδ xStar :=
  isEquilibriumLyapunovStable_of_isEquilibriumExpStable
    (isEquilibriumExpStable_of_interior_of_forall_charDet_re_neg hδ hx hneg)

end StableBranch

/-! ### 3. Unstable Branch of the Linearized Stability Principle -/

section UnstableBranch

private lemma continuous_charDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) :
    Continuous (charDet A δ xStar) := by
  change Continuous fun lam : ℂ ↦ charDet A δ xStar lam
  simp_rw [charDet_def]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, charMatrix_apply]
  fun_prop

private lemma norm_le_sum_exp_of_charDet_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} {c lam : ℂ} (hre : c.re ≤ lam.re)
    (hroot : charDet A δ xStar lam = 0) :
    ‖lam‖ ≤ ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| * Real.exp (-c.re * δ i j) := by
  obtain ⟨v, hv, hker⟩ := (exists_expMode_iff_charDet_eq_zero A δ xStar lam).mpr hroot
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hv₀ : 0 < ‖v i₀‖ := by
    by_contra hle; push Not at hle; apply hv; ext i
    exact norm_le_zero_iff.mp ((hmax i (Finset.mem_univ i)).trans hle)
  have hrow_eq : lam * v i₀ = ∑ j : ι, charMatrix A δ xStar lam i₀ j * v j := by
    have := congrFun hker i₀
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hnorm_row : ‖lam‖ * ‖v i₀‖ ≤
      (∑ j : ι, |xStar i₀| * |A i₀ j| * Real.exp (-c.re * δ i₀ j)) * ‖v i₀‖ := by
    rw [← norm_mul, hrow_eq, Finset.sum_mul]
    calc ‖∑ j : ι, charMatrix A δ xStar lam i₀ j * v j‖
        ≤ ∑ j : ι, ‖charMatrix A δ xStar lam i₀ j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, |xStar i₀| * |A i₀ j| * Real.exp (-c.re * δ i₀ j) * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, charMatrix_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
          have hre_mul : (-lam * (δ i₀ j : ℂ)).re ≤ -c.re * δ i₀ j := by
            simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero]
            exact mul_le_mul_of_nonneg_right (neg_le_neg hre) (hδ i₀ j)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_mul) (by positivity))
            (hmax j (Finset.mem_univ j)) (norm_nonneg _) (by positivity)
  exact (le_of_mul_le_mul_right hnorm_row hv₀).trans (Finset.single_le_sum
    (f := fun i ↦ ∑ j : ι, |xStar i| * |A i j| * Real.exp (-c.re * δ i j))
    (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀))

private lemma exists_maxRe_charDet_root {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {lam₁ : ℂ} (hroot₁ : charDet A δ xStar lam₁ = 0) :
    ∃ lam₀ : ℂ, charDet A δ xStar lam₀ = 0 ∧ lam₁.re ≤ lam₀.re ∧
      ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re ≤ lam₀.re := by
  let R₀ : ℝ := ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| * Real.exp (-lam₁.re * δ i j)
  let Z : Set ℂ := {lam : ℂ | charDet A δ xStar lam = 0 ∧ lam₁.re ≤ lam.re}
  have hZ_closed : IsClosed Z :=
    (isClosed_eq (continuous_charDet A δ xStar) continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hZ_compact : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hZ_closed fun lam hlam ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_sum_exp_of_charDet_eq_zero hδ hlam.2 hlam.1
  obtain ⟨lam₀, hlam₀Z, hlam₀_max⟩ :=
    hZ_compact.exists_isMaxOn ⟨lam₁, hroot₁, le_rfl⟩ Complex.continuous_re.continuousOn
  refine ⟨lam₀, hlam₀Z.1, hlam₀Z.2, fun lam hroot ↦ ?_⟩
  rcases lt_or_ge lam.re lam₁.re with hlt | hge
  · exact hlt.le.trans hlam₀Z.2
  · exact hlam₀_max ⟨hroot, hge⟩

private lemma exp_imag_period_mul_nat {lam : ℂ} (k : ℕ) :
    let T_per : ℝ := if lam.im = 0 then 1 else 2 * Real.pi / |lam.im|
    Complex.exp (lam * (((k : ℝ) * T_per : ℝ) : ℂ)) =
      (Real.exp (lam.re * ((k : ℝ) * T_per)) : ℂ) := by
  dsimp only
  let T_per : ℝ := if lam.im = 0 then 1 else 2 * Real.pi / |lam.im|
  let t : ℝ := (k : ℝ) * T_per
  have hdecomp : lam * (t : ℂ) = (lam.re * t : ℝ) + ((lam.im * t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]
  suffices hunit : Complex.exp (((lam.im * t : ℝ) : ℂ) * I) = 1 by rw [hunit, mul_one]
  dsimp [t, T_per]
  split_ifs with him
  · simp [him]
  · rcases lt_or_gt_of_ne him with hneg | hpos
    · rw [abs_of_neg hneg]
      have hr : lam.im * ((k : ℝ) * (2 * Real.pi / -lam.im)) = -(k : ℝ) * (2 * Real.pi) := by
        field_simp [him]
      rw [show ((lam.im * ((k : ℝ) * (2 * Real.pi / -lam.im)) : ℝ) : ℂ) * I =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by rw [hr]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    · rw [abs_of_pos hpos]
      have hr : lam.im * ((k : ℝ) * (2 * Real.pi / lam.im)) = (k : ℝ) * (2 * Real.pi) := by
        field_simp [him]
      rw [show ((lam.im * ((k : ℝ) * (2 * Real.pi / lam.im)) : ℝ) : ℂ) * I =
        ((k : ℤ) : ℂ) * (2 * Real.pi * I) by rw [hr]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k

private lemma exists_unstable_mode_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) {lam₀ : ℂ}
    (hroot₀ : charDet A δ xStar lam₀ = 0) :
    ∃ (u_lin : ℝ → ι → ℝ) (c₀ M_lin T_per : ℝ),
      0 < c₀ ∧ 0 < M_lin ∧ 0 < T_per ∧
      Continuous u_lin ∧
      (∀ τ : ℝ, HasDerivAt u_lin (delayedLVLinearPathOp A δ xStar (ODE.historySegment u_lin τ)) τ) ∧
      (∀ τ : ℝ, ‖u_lin τ‖ ≤ M_lin * Real.exp (lam₀.re * τ)) ∧
      (∀ k : ℕ, c₀ * Real.exp (lam₀.re * ((k : ℝ) * T_per)) ≤ ‖u_lin ((k : ℝ) * T_per)‖) := by
  obtain ⟨v, hv, hker⟩ := (exists_expMode_iff_charDet_eq_zero A δ xStar lam₀).mpr hroot₀
  have hex_i₀ : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let w : ι → ℂ := starRingEnd ℂ (v i₀) • v
  have hw_ker : (lam₀ • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar lam₀) *ᵥ w = 0 := by
    rw [Matrix.mulVec_smul, hker, smul_zero]
  have hw_sol := (expMode_solves_iff_charMatrix_mulVec_eq_zero A δ xStar lam₀ w).mpr hw_ker
  let u_lin : ℝ → ι → ℝ := fun τ i ↦ (Complex.exp (lam₀ * (τ : ℂ)) * w i).re
  let c₀ : ℝ := ‖v i₀‖ ^ 2
  let M_lin : ℝ := ‖w‖ + 1
  let T_per : ℝ := if lam₀.im = 0 then 1 else 2 * Real.pi / |lam₀.im|
  have hTper_pos : 0 < T_per := by
    dsimp [T_per]; split_ifs with him
    exacts [zero_lt_one, div_pos (by positivity) (abs_pos.mpr him)]
  have hwi₀_re : (w i₀).re = c₀ := by
    have hmul : starRingEnd ℂ (v i₀) * v i₀ = ((c₀ : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    change (starRingEnd ℂ (v i₀) * v i₀).re = c₀
    rw [hmul, Complex.ofReal_re]
  refine ⟨u_lin, c₀, M_lin, T_per, sq_pos_of_pos (norm_pos_iff.mpr hi₀),
    by dsimp [M_lin]; linarith [norm_nonneg w], hTper_pos, ?_, ?_, ?_, ?_⟩
  · rw [continuous_pi_iff]; intro i
    change Continuous fun τ : ℝ ↦ (Complex.exp (lam₀ * (τ : ℂ)) * w i).re
    fun_prop
  · intro τ; rw [hasDerivAt_pi]; intro i
    have hc_deriv : HasDerivAt (fun t : ℝ ↦ (Complex.exp (lam₀ * (t : ℂ)) * w i).re)
        (((xStar i : ℂ) * ∑ j : ι, (A i j : ℂ) *
          (Complex.exp (lam₀ * ((τ - δ i j : ℝ) : ℂ)) * w j)).re) τ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hw_sol τ i)
    refine hc_deriv.congr_deriv ?_
    simp [u_lin, delayedLVLinearPathOp_apply, ODE.historySegment_apply, sub_eq_add_neg,
      Complex.re_sum]
  · intro τ
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp [M_lin]; linarith [norm_nonneg w])
      (Real.exp_pos _).le)).mpr fun i ↦ ?_
    have hexp_n : ‖Complex.exp (lam₀ * (τ : ℂ))‖ = Real.exp (lam₀.re * τ) := by
      rw [Complex.norm_exp]; simp
    have hwi : ‖w i‖ ≤ M_lin := (norm_le_pi_norm w i).trans (by dsimp [M_lin]; linarith)
    calc |(Complex.exp (lam₀ * (τ : ℂ)) * w i).re|
        ≤ ‖Complex.exp (lam₀ * (τ : ℂ)) * w i‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.exp (lam₀ * (τ : ℂ))‖ * ‖w i‖ := norm_mul _ _
      _ ≤ Real.exp (lam₀.re * τ) * M_lin :=
          mul_le_mul hexp_n.le hwi (norm_nonneg _) (Real.exp_pos _).le
      _ = M_lin * Real.exp (lam₀.re * τ) := mul_comm _ _
  · intro k
    have hval : u_lin ((k : ℝ) * T_per) i₀ = Real.exp (lam₀.re * ((k : ℝ) * T_per)) * c₀ := by
      dsimp [u_lin, T_per]
      rw [exp_imag_period_mul_nat k, Complex.re_ofReal_mul, hwi₀_re]
    calc c₀ * Real.exp (lam₀.re * ((k : ℝ) * T_per)) = |u_lin ((k : ℝ) * T_per) i₀| := by
          rw [hval, abs_of_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hi₀)))]
          ring
      _ ≤ ‖u_lin ((k : ℝ) * T_per)‖ := norm_le_pi_norm (u_lin ((k : ℝ) * T_per)) i₀

/-- **Unstable branch (failure of Lyapunov stability)**: if $r + A x^\ast = 0$ and there exists
a characteristic root $\lambda$ of $\Delta(\lambda) = 0$ with $\mathrm{Re}\,\lambda > 0$, then
$x^\ast$ is not Lyapunov stable. -/
theorem not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hpos : ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) :
    ¬ IsEquilibriumLyapunovStable r A δ hδ xStar := by
  intro hstab
  rcases hpos with ⟨lam₁, hroot₁, hre₁⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [charDet_def, Matrix.det_isEmpty] at hroot₁
    exact one_ne_zero hroot₁
  obtain ⟨lam₀, hroot₀, hre_ge, hmax_re⟩ := exists_maxRe_charDet_root A hδ xStar hroot₁
  let σ : ℝ := lam₀.re
  have hσ : 0 < σ := hre₁.trans_le hre_ge
  let γ : ℝ := (3 / 2) * σ
  have hno_root : ∀ lam : ℂ, γ ≤ lam.re → charDet A δ xStar lam ≠ 0 := fun lam hlam hroot ↦ by
    linarith [hmax_re lam hroot, show γ = (3 / 2) * σ from rfl, show σ = lam₀.re from rfl]
  obtain ⟨K, hK, hY⟩ :=
    exists_norm_fundamentalMatrix_le_exp_of_forall_charDet_ne_zero A hδ xStar hno_root
  obtain ⟨u_lin, c₀, M_lin, T_per, hc₀, hMlin_pos, hTper_pos, hu_lin_cont, hu_lin_deriv,
    hu_lin_norm, hu_lin_seq⟩ := exists_unstable_mode_data A δ xStar hroot₀
  let C_N : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hCN_nn : 0 ≤ C_N := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C_boot : ℝ := (Fintype.card ι : ℝ) * K * C_N * (2 * M_lin) ^ 2 * (2 / σ)
  have hCboot_nn : 0 ≤ C_boot := by positivity
  let δ₀ : ℝ := min M_lin (c₀ / 4) / (2 * (C_boot + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos (lt_min hMlin_pos (by linarith)) (by linarith)
  have hCδ₀_M : C_boot * δ₀ ≤ M_lin / 2 := by
    calc C_boot * δ₀ ≤ C_boot * (M_lin / (2 * (C_boot + 1))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))
            hCboot_nn
      _ = (C_boot / (C_boot + 1)) * (M_lin / 2) := by
          field_simp [(by positivity : 0 < C_boot + 1).ne']
      _ ≤ 1 * (M_lin / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = M_lin / 2 := one_mul _
  have hCδ₀_c : C_boot * δ₀ ≤ c₀ / 4 := by
    calc C_boot * δ₀ ≤ C_boot * ((c₀ / 4) / (2 * (C_boot + 1))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith))
            hCboot_nn
      _ = (C_boot / (C_boot + 1)) * (c₀ / 8) := by
          field_simp [(by positivity : 0 < C_boot + 1).ne']; ring
      _ ≤ 1 * (c₀ / 8) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ ≤ c₀ / 4 := by linarith
  let ε_stab : ℝ := (c₀ / (4 * Real.exp (σ * T_per))) * δ₀
  have hε_stab : 0 < ε_stab := by positivity
  rw [isEquilibriumLyapunovStable_def] at hstab
  obtain ⟨η_stab, hη_stab, hball⟩ := hstab ε_stab hε_stab
  let η : ℝ := (1 / 2) * min (η_stab / M_lin) (δ₀ * Real.exp (-σ * T_per))
  have hη_pos : 0 < η := by positivity
  let φ_lin : HistorySpace δ := ⟨fun s ↦ u_lin s.1, hu_lin_cont.comp continuous_subtype_val⟩
  have hφ_lin_norm : ‖φ_lin‖ ≤ M_lin := (ContinuousMap.norm_le φ_lin hMlin_pos.le).mpr fun s ↦
    (hu_lin_norm s.1).trans (mul_le_of_le_one_right hMlin_pos.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hσ.le s.2.2)))
  let φ : HistorySpace δ := ContinuousMap.const _ xStar + η • φ_lin
  have hφ_dist : ‖φ - ContinuousMap.const _ xStar‖ < η_stab := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη_pos.le]
    calc η * ‖φ_lin‖ ≤ ((1 / 2) * (η_stab / M_lin)) * M_lin :=
          mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hφ_lin_norm
            (norm_nonneg _) (by positivity)
      _ = η_stab / 2 := by field_simp [hMlin_pos.ne']
      _ < η_stab := half_lt_self hη_stab
  obtain ⟨⟨x, hx⟩, hloc_bd⟩ := hball φ hφ_dist
  let T_hit : ℝ := Real.log (δ₀ / η) / σ
  have hη_exp_lt : η < δ₀ * Real.exp (-σ * T_per) := by
    calc η ≤ (1 / 2) * (δ₀ * Real.exp (-σ * T_per)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = (δ₀ * Real.exp (-σ * T_per)) / 2 := by ring
      _ < δ₀ * Real.exp (-σ * T_per) := half_lt_self (mul_pos hδ₀_pos (Real.exp_pos _))
  have hTper_lt_Thit : T_per < T_hit := by
    have hexp_lt_div : Real.exp (σ * T_per) < δ₀ / η := by
      rw [lt_div_iff₀ hη_pos]
      have hmul := mul_lt_mul_of_pos_right hη_exp_lt (Real.exp_pos (σ * T_per))
      have hcancel : δ₀ * Real.exp (-σ * T_per) * Real.exp (σ * T_per) = δ₀ := by
        rw [mul_assoc, mul_comm (Real.exp (-σ * T_per)), exp_mul_mul_exp_neg_mul σ T_per, mul_one]
      rw [hcancel, mul_comm] at hmul
      exact hmul
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt_div
    rw [Real.log_exp] at hlog
    exact (lt_div_iff₀ hσ).mpr (by linarith)
  have hThit_pos : 0 < T_hit := hTper_pos.trans hTper_lt_Thit
  have hη_Thit : η * Real.exp (σ * T_hit) = δ₀ := by
    rw [show σ * T_hit = Real.log (δ₀ / η) from mul_div_cancel₀ _ hσ.ne',
      Real.exp_log (div_pos hδ₀_pos hη_pos), mul_div_cancel₀ _ hη_pos.ne']
  let u : ℝ → ι → ℝ := fun t ↦ x t - xStar
  let d : ℝ → ι → ℝ := fun t ↦ u t - η • u_lin t
  let g : ℝ → ι → ℝ := fun s ↦ delayedLVNonlinearRem A δ (ODE.historySegment u s)
  have hu_cont : ContinuousOn u (Ici (-maxDelay δ)) := hx.continuousOn.sub continuousOn_const
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_delayedLVNonlinearRem_historySegment A hδ hu_cont
  have hd_init : EqOn d 0 (Icc (-maxDelay δ) 0) := fun t ht ↦ by
    have hxt : x t = xStar + η • u_lin t := by
      rw [hx.eqOn ht, extendHistory_of_mem hδ φ ht]; ext i; simp [φ, φ_lin]
    simp [d, u, hxt]
  have hd_cont : ContinuousOn d (Ici (-maxDelay δ)) :=
    hu_cont.sub (hu_lin_cont.continuousOn.const_smul η)
  have hd_duhamel : ∀ {t₁ : ℝ}, 0 ≤ t₁ → t₁ ≤ T_hit →
      (∀ t ∈ Icc 0 t₁, ‖u t‖ ≤ 2 * M_lin * η * Real.exp (σ * t)) →
      ∀ t ∈ Icc 0 t₁, ‖d t‖ ≤ C_boot * δ₀ * η * Real.exp (σ * t) := by
    intro t₁ ht₁_nn ht₁_hit hu_bd t ht
    have hd_deriv : ∀ τ ∈ Icc (0 : ℝ) t₁, HasDerivWithinAt d
        (delayedLVLinearPathOp A δ xStar (ODE.historySegment d τ) + g τ) (Icc 0 t₁) τ := by
      intro τ hτ
      have hx_eq : ODE.historySegment x τ = fun s ↦ xStar + ODE.historySegment u τ s := by
        ext s i; simp [u, ODE.historySegment_apply]
      have hu_d := (hx.hasDerivWithinAt τ hτ.1).sub_const xStar
      rw [hx_eq, delayedLVField_eq_linear_add_rem r A δ xStar hr] at hu_d
      have hl_d := ((hu_lin_deriv τ).const_smul η).hasDerivWithinAt (s := Icc 0 t₁)
      refine ((hu_d.mono (Icc_subset_Ici_self : Icc 0 t₁ ⊆ Ici 0)).sub hl_d).congr_deriv ?_
      ext i
      simp only [d, g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        delayedLVLinearPathOp_apply, delayedLVNonlinearRem_apply, ODE.historySegment_apply]
      have hlin_sub :
          xStar i * ∑ j : ι, A i j * (u (τ + -δ i j) j - η * u_lin (τ + -δ i j) j) =
            xStar i * ∑ j : ι, A i j * u (τ + -δ i j) j -
              η * (xStar i * ∑ j : ι, A i j * u_lin (τ + -δ i j) j) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ ↦ by ring)
      rw [hlin_sub]
      ring
    have hduh := duhamel_representation_of_hasDerivWithinAt A hδ xStar (ϕ := (0 : ℝ → ι → ℝ))
      continuousOn_const hg_cont ht₁_nn hd_init (hd_cont.mono Icc_subset_Ici_self) hd_deriv
    have hcurve := norm_duhamelCurve_le_of_exp_bound A hδ xStar (ϕ := (0 : ℝ → ι → ℝ))
      continuousOn_const hg_cont hK hY ht.1
    rw [← hduh ⟨(neg_nonpos.mpr (maxDelay_nonneg hδ)).trans ht.1, ht.2⟩,
      ODE.historySupNorm_zero, mul_zero, zero_mul, zero_add] at hcurve
    let B_int : ℝ := C_N * (2 * M_lin) ^ 2 * η ^ 2 * Real.exp (γ * t)
    have hB_nn : 0 ≤ B_int := by positivity
    have hi_left : IntervalIntegrable (fun s ↦ Real.exp (γ * (t - s)) * ‖g s‖) volume 0 t :=
      ((Continuous.continuousOn (by fun_prop)).mul
        ((hg_cont.mono Icc_subset_Ici_self).norm)).intervalIntegrable_of_Icc ht.1
    have hi_right : IntervalIntegrable (fun s ↦ B_int * Real.exp ((σ / 2) * s)) volume 0 t :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht.1
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖ ≤
        B_int * ((2 / σ) * Real.exp ((σ / 2) * t)) := by
      refine (intervalIntegral.integral_mono_on ht.1 hi_left hi_right fun s hs ↦ ?_).trans ?_
      · have hu_all : ∀ τ ∈ Icc (-maxDelay δ) t, ‖u τ‖ ≤ 2 * M_lin * η * Real.exp (σ * τ) := by
          intro τ hτ
          by_cases hτ0 : τ ≤ 0
          · have hut : u τ = η • u_lin τ := sub_eq_zero.mp (hd_init ⟨hτ.1, hτ0⟩)
            rw [hut, norm_smul, Real.norm_of_nonneg hη_pos.le]
            have hlin_τ : ‖u_lin τ‖ ≤ M_lin * Real.exp (σ * τ) := hu_lin_norm τ
            have hpos_e : 0 < M_lin * η * Real.exp (σ * τ) := by positivity
            calc η * ‖u_lin τ‖ ≤ η * (M_lin * Real.exp (σ * τ)) :=
                  mul_le_mul_of_nonneg_left hlin_τ hη_pos.le
              _ = M_lin * η * Real.exp (σ * τ) := by ring
              _ ≤ 2 * M_lin * η * Real.exp (σ * τ) := by linarith
          · exact hu_bd τ ⟨(not_le.mp hτ0).le, hτ.2.trans ht.2⟩
        have hseg_bd : ODE.historySupNorm (maxDelay δ) (ODE.historySegment u s) ≤
            2 * M_lin * η * Real.exp (σ * s) :=
          ODE.historySupNorm_le_of_forall_le (maxDelay_nonneg hδ) fun θ hθ ↦ by
            have hexp_le : Real.exp (σ * (s + θ)) ≤ Real.exp (σ * s) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hθ.2]) hσ.le)
            rw [ODE.historySegment_apply]
            exact (hu_all (s + θ) ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hθ.2]⟩).trans
              (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        have hg_bd : ‖g s‖ ≤ C_N * (2 * M_lin) ^ 2 * η ^ 2 * Real.exp (2 * σ * s) := by
          have hrem := norm_delayedLVNonlinearRem_le A hδ
            (continuousOn_historySegment_of_Ici hu_cont hs.1)
          have hsq : ODE.historySupNorm (maxDelay δ) (ODE.historySegment u s) ^ 2 ≤
              (2 * M_lin) ^ 2 * η ^ 2 * Real.exp (2 * σ * s) := by
            calc ODE.historySupNorm (maxDelay δ) (ODE.historySegment u s) ^ 2
                ≤ (2 * M_lin * η * Real.exp (σ * s)) ^ 2 :=
                  pow_le_pow_left₀ (ODE.historySupNorm_nonneg _ _) hseg_bd 2
              _ = (2 * M_lin) ^ 2 * η ^ 2 * Real.exp (2 * σ * s) := by
                  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          exact hrem.trans ((mul_le_mul_of_nonneg_left hsq hCN_nn).trans_eq (by ring))
        have hexp_prod : Real.exp (γ * (t - s)) * Real.exp (2 * σ * s) =
            Real.exp (γ * t) * Real.exp ((σ / 2) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [γ]; ring
        calc Real.exp (γ * (t - s)) * ‖g s‖
            ≤ Real.exp (γ * (t - s)) * (C_N * (2 * M_lin) ^ 2 * η ^ 2 * Real.exp (2 * σ * s)) :=
              mul_le_mul_of_nonneg_left hg_bd (Real.exp_pos _).le
          _ = C_N * (2 * M_lin) ^ 2 * η ^ 2 * (Real.exp (γ * (t - s)) * Real.exp (2 * σ * s)) := by
              ring
          _ = B_int * Real.exp ((σ / 2) * s) := by rw [hexp_prod]; dsimp [B_int]; ring
      · rw [intervalIntegral.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (integral_exp_mul_le (by positivity)) hB_nn).trans_eq
          (by ring)
    have hexp_comb : Real.exp (γ * t) * Real.exp ((σ / 2) * t) = Real.exp (2 * σ * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [γ]; ring
    have hexp_two : Real.exp (2 * σ * t) = Real.exp (σ * t) * Real.exp (σ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hη_exp_t : η * Real.exp (σ * t) ≤ δ₀ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ht.2.trans ht₁_hit) hσ.le)) hη_pos.le).trans_eq hη_Thit
    calc ‖d t‖ ≤ (Fintype.card ι : ℝ) * K * ∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖ :=
          hcurve
      _ ≤ (Fintype.card ι : ℝ) * K * (B_int * ((2 / σ) * Real.exp ((σ / 2) * t))) :=
          mul_le_mul_of_nonneg_left hint_le (mul_nonneg (Nat.cast_nonneg _) hK)
      _ = C_boot * (η * Real.exp (σ * t)) * (η * Real.exp (σ * t)) := by
          rw [show B_int * ((2 / σ) * Real.exp ((σ / 2) * t)) =
            C_N * (2 * M_lin) ^ 2 * (2 / σ) * η ^ 2 *
              (Real.exp (γ * t) * Real.exp ((σ / 2) * t)) by dsimp [B_int]; ring,
            hexp_comb, hexp_two]
          dsimp [C_boot]; ring
      _ ≤ C_boot * δ₀ * (η * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_exp_t hCboot_nn) (by positivity)
      _ = C_boot * δ₀ * η * Real.exp (σ * t) := by ring
  have hu_boot : ∀ t ∈ Icc 0 T_hit, ‖u t‖ < 2 * M_lin * η * Real.exp (σ * t) := fun t ht ↦ by
    have hlt := forall_Icc_lt_zero_of_bootstrap
      (f := fun s ↦ ‖u s‖ - 2 * M_lin * η * Real.exp (σ * s))
      ((hu_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
        (neg_nonpos.mpr (maxDelay_nonneg hδ))))).norm.sub
        (Continuous.continuousOn (by fun_prop)))
      (by
        have hu0 : u 0 = η • u_lin 0 :=
          sub_eq_zero.mp (hd_init ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩)
        have hlin0 := hu_lin_norm 0
        rw [mul_zero, Real.exp_zero, mul_one] at hlin0 ⊢
        rw [hu0, norm_smul, Real.norm_of_nonneg hη_pos.le]
        have hpos0 : 0 < M_lin * η := mul_pos hMlin_pos hη_pos
        linarith [(mul_le_mul_of_nonneg_left hlin0 hη_pos.le).trans_eq (mul_comm η M_lin)])
      (fun t₁ ht₁ hle ↦ by
        have hd_t₁ := hd_duhamel ht₁.1.le ht₁.2 (fun s hs ↦ by linarith [hle s hs])
          t₁ ⟨ht₁.1.le, le_rfl⟩
        have hu_eq : u t₁ = η • u_lin t₁ + d t₁ := by simp [d]
        have hu_t₁ : ‖u t₁‖ ≤ (3 / 2) * M_lin * η * Real.exp (σ * t₁) := by
          calc ‖u t₁‖ = ‖η • u_lin t₁ + d t₁‖ := by rw [hu_eq]
            _ ≤ ‖η • u_lin t₁‖ + ‖d t₁‖ := norm_add_le _ _
            _ ≤ η * (M_lin * Real.exp (σ * t₁)) + (M_lin / 2) * η * Real.exp (σ * t₁) := by
                refine add_le_add ?_ ?_
                · rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
                  exact mul_le_mul_of_nonneg_left (hu_lin_norm t₁) hη_pos.le
                · exact hd_t₁.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hCδ₀_M hη_pos.le) (Real.exp_pos _).le)
            _ = (3 / 2) * M_lin * η * Real.exp (σ * t₁) := by ring
        have hpos_m : 0 < M_lin * η * Real.exp (σ * t₁) := by positivity
        linarith) t ht
    linarith
  have hd_hit : ∀ t ∈ Icc 0 T_hit, ‖d t‖ ≤ (c₀ / 4) * η * Real.exp (σ * t) := fun t ht ↦
    (hd_duhamel hThit_pos.le le_rfl (fun s hs ↦ (hu_boot s hs).le) t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCδ₀_c hη_pos.le) (Real.exp_pos _).le)
  let k : ℕ := Nat.floor (T_hit / T_per)
  let seqk : ℝ := (k : ℝ) * T_per
  have hk_nn : 0 ≤ seqk := mul_nonneg (Nat.cast_nonneg _) hTper_pos.le
  have hk_le : seqk ≤ T_hit :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos hThit_pos hTper_pos).le)
      hTper_pos.le).trans_eq (div_mul_cancel₀ _ hTper_pos.ne')
  have hk_gt : T_hit - T_per < seqk := by
    have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (T_hit / T_per)) hTper_pos
    rw [div_mul_cancel₀ _ hTper_pos.ne', add_mul, one_mul] at hmul
    change T_hit - T_per < (k : ℝ) * T_per
    linarith
  have hu_low : 3 * ε_stab ≤ ‖u seqk‖ := by
    have htri : ‖η • u_lin seqk‖ ≤ ‖u seqk‖ + ‖d seqk‖ := by
      rw [show η • u_lin seqk = u seqk - d seqk by simp [d]]; exact norm_sub_le _ _
    have hlin_k : c₀ * η * Real.exp (σ * seqk) ≤ ‖η • u_lin seqk‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      exact (by ring : c₀ * η * Real.exp (σ * seqk) = η * (c₀ * Real.exp (σ * seqk))).le.trans
        (mul_le_mul_of_nonneg_left (hu_lin_seq k) hη_pos.le)
    have hexp_k : Real.exp (σ * T_hit) * Real.exp (-σ * T_per) ≤ Real.exp (σ * seqk) := by
      rw [← Real.exp_add, show σ * T_hit + -σ * T_per = σ * (T_hit - T_per) by ring]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_gt.le hσ.le)
    calc 3 * ε_stab = (3 * c₀ / 4) * Real.exp (-σ * T_per) * δ₀ := by
          dsimp [ε_stab]; rw [neg_mul, Real.exp_neg]; ring
      _ = (3 * c₀ / 4) * η * (Real.exp (σ * T_hit) * Real.exp (-σ * T_per)) := by
          rw [← hη_Thit]; ring
      _ ≤ (3 * c₀ / 4) * η * Real.exp (σ * seqk) := mul_le_mul_of_nonneg_left hexp_k (by positivity)
      _ = c₀ * η * Real.exp (σ * seqk) - (c₀ / 4) * η * Real.exp (σ * seqk) := by ring
      _ ≤ ‖η • u_lin seqk‖ - ‖d seqk‖ := sub_le_sub hlin_k (hd_hit seqk ⟨hk_nn, hk_le⟩)
      _ ≤ ‖u seqk‖ := by linarith
  have hlt_stab : ‖u seqk‖ < ε_stab :=
    hloc_bd (seqk + 1) x (hx.isLocalDelayedLVSol (by linarith)) seqk ⟨hk_nn, by linarith⟩
  linarith

/-- **Unstable branch (failure of asymptotic stability)**: if $r + A x^\ast = 0$ and there exists
a characteristic root $\lambda$ with $\mathrm{Re}\,\lambda > 0$, then $x^\ast$ is not
asymptotically stable. -/
theorem not_isEquilibriumAsymptoticallyStable_of_exists_charDet_re_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hpos : ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) :
    ¬ IsEquilibriumAsymptoticallyStable r A δ hδ xStar := fun hasymp ↦
  not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ hr hpos hasymp.1

/-- **Unstable branch (failure of exponential stability)**: if $r + A x^\ast = 0$ and there exists
a characteristic root $\lambda$ with $\mathrm{Re}\,\lambda > 0$, then $x^\ast$ is not
exponentially stable. -/
theorem not_isEquilibriumExpStable_of_exists_charDet_re_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hpos : ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) :
    ¬ IsEquilibriumExpStable r A δ hδ xStar := fun hexp ↦
  not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ hr hpos
    (isEquilibriumLyapunovStable_of_isEquilibriumExpStable hexp)

/-- Interior-equilibrium convenience wrapper for
`not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos`. -/
theorem not_isEquilibriumLyapunovStable_of_interior_of_exists_charDet_re_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hpos : ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) :
    ¬ IsEquilibriumLyapunovStable r A δ hδ xStar :=
  not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hpos

/-- Interior-equilibrium convenience wrapper for
`not_isEquilibriumAsymptoticallyStable_of_exists_charDet_re_pos`. -/
theorem not_isEquilibriumAsymptoticallyStable_of_interior_of_exists_charDet_re_pos {ι : Type*}
    [Fintype ι] [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hpos : ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) :
    ¬ IsEquilibriumAsymptoticallyStable r A δ hδ xStar :=
  not_isEquilibriumAsymptoticallyStable_of_exists_charDet_re_pos hδ
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hpos

/-- Interior-equilibrium convenience wrapper for
`not_isEquilibriumExpStable_of_exists_charDet_re_pos`. -/
theorem not_isEquilibriumExpStable_of_interior_of_exists_charDet_re_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hpos : ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) :
    ¬ IsEquilibriumExpStable r A δ hδ xStar :=
  not_isEquilibriumExpStable_of_exists_charDet_re_pos hδ
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hpos

end UnstableBranch

/-! ### 4. Linearized Stability Principle and Small-Delay Stability -/

section MainTheorems

/-- **Linearized stability principle**: for any
equilibrium satisfying $r + A x^\ast = 0$ with nonnegative interaction delays $\delta_{ij} \ge 0$,
if every root $\lambda$ of $\Delta(\lambda) = 0$ has $\mathrm{Re}\,\lambda < 0$ then $x^\ast$ is
locally asymptotically stable, and if some root has $\mathrm{Re}\,\lambda > 0$ then $x^\ast$ is
unstable (not Lyapunov stable). -/
theorem linearized_stability_principle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0) :
    ((∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) →
      IsEquilibriumAsymptoticallyStable r A δ hδ xStar) ∧
    ((∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) →
      ¬ IsEquilibriumLyapunovStable r A δ hδ xStar) :=
  ⟨fun hneg ↦ isEquilibriumAsymptoticallyStable_of_forall_charDet_re_neg hδ hr hneg,
    fun hpos ↦ not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ hr hpos⟩

/-- Interior-equilibrium formulation of `\label{thm:linearized-stability-principle}` for
$x^\ast \in \mathbb{R}_{++}^n$. -/
theorem linearized_stability_principle_of_interior {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar) :
    ((∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) →
      IsEquilibriumAsymptoticallyStable r A δ hδ xStar) ∧
    ((∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ 0 < lam.re) →
      ¬ IsEquilibriumLyapunovStable r A δ hδ xStar) :=
  linearized_stability_principle hδ ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1)

/-- **Small-delay exponential stability**: if $B = \mathrm{diag}(x^\ast) A$ is Hurwitz stable and
$r + A x^\ast = 0$, then there exists $\varepsilon > 0$ such that for all nonnegative delays
$0 \le \delta_{ij} < \varepsilon$, the equilibrium $x^\ast$ is locally exponentially stable. -/
theorem small_delay_exp_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hB : (Matrix.diagonal xStar * A).IsHurwitzStable) :
    ∃ ε > (0 : ℝ), ∀ (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ), (∀ i j, δ i j < ε) →
      IsEquilibriumExpStable r A δ hδ xStar := by
  obtain ⟨ε, hε, hroots⟩ := exists_eps_forall_charDet_re_neg_of_isHurwitzStable A xStar hB
  exact ⟨ε, hε, fun δ hδ hδ_lt ↦
    isEquilibriumExpStable_of_forall_charDet_re_neg hδ hr (hroots δ hδ hδ_lt)⟩

/-- **Small-delay stability**: if
$B = \mathrm{diag}(x^\ast) A$ is Hurwitz stable and $r + A x^\ast = 0$, then there exists
$\varepsilon > 0$ such that for all nonnegative delays $0 \le \delta_{ij} < \varepsilon$, the
equilibrium $x^\ast$ is locally asymptotically stable. -/
theorem small_delay_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hB : (Matrix.diagonal xStar * A).IsHurwitzStable) :
    ∃ ε > (0 : ℝ), ∀ (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ), (∀ i j, δ i j < ε) →
      IsEquilibriumAsymptoticallyStable r A δ hδ xStar := by
  obtain ⟨ε, hε, hexp⟩ := small_delay_exp_stability hr hB
  exact ⟨ε, hε, fun δ hδ hδ_lt ↦
    isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable (hexp δ hδ hδ_lt)⟩

/-- **Small-delay Lyapunov stability**: if $B = \mathrm{diag}(x^\ast) A$ is Hurwitz stable and
$r + A x^\ast = 0$, then $x^\ast$ is locally Lyapunov stable for all sufficiently small delays. -/
theorem small_delay_lyapunov_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    (hB : (Matrix.diagonal xStar * A).IsHurwitzStable) :
    ∃ ε > (0 : ℝ), ∀ (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ), (∀ i j, δ i j < ε) →
      IsEquilibriumLyapunovStable r A δ hδ xStar := by
  obtain ⟨ε, hε, hexp⟩ := small_delay_exp_stability hr hB
  exact ⟨ε, hε, fun δ hδ hδ_lt ↦
    isEquilibriumLyapunovStable_of_isEquilibriumExpStable (hexp δ hδ hδ_lt)⟩

/-- Interior-equilibrium formulation of `\label{thm:small-delay-stability}` for
$x^\ast \in \mathbb{R}_{++}^n$. -/
theorem small_delay_stability_of_interior {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hx : IsInteriorEquilibrium r A xStar)
    (hB : (Matrix.diagonal xStar * A).IsHurwitzStable) :
    ∃ ε > (0 : ℝ), ∀ (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ), (∀ i j, δ i j < ε) →
      IsEquilibriumAsymptoticallyStable r A δ hδ xStar :=
  small_delay_stability ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hB

end MainTheorems

end Papers.arxiv_2606_20685
