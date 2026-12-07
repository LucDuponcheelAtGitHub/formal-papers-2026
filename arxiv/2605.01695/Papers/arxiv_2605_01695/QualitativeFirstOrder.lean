/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
  Title: Relaxation dynamics of the Inertial Winfree model
  Source: arXiv:2605.01695 (v1), https://arxiv.org/abs/2605.01695
  Copyright: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To (CC BY 4.0)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
  Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
  Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2605_01695.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Qualitative Zero-Inertia Synchronization

This file formalizes Section 5 and Theorem 1.3 of Moreno-Earle, Ryoo, and To,
*Relaxation dynamics of the Inertial Winfree model* (`arXiv:2605.01695v1`):

- `winfreeUnimodal`: the unimodal coupling threshold function $s \mapsto \sin s (1 + \cos s)$ on
  $[0, \pi]$, increasing on $[0, \pi/3]$ and decreasing on $[\pi/3, \pi]$.
- `existsUnique_alphaInf`: existence and uniqueness of the conjugate angle
  $\alpha^\infty \in (0, \pi/3)$ satisfying $\sin \alpha^\infty (1 + \cos \alpha^\infty) =
  \sin \alpha (1 + \cos \alpha)$ for $\alpha \in (\pi/3, \pi)$.
- `ha_park_ryoo_first_order_sync` (Theorem 5.1): the first-order Winfree synchronization theorem
  (unique equilibrium in $[-\alpha, \alpha]^N$ lying in $(-\alpha^\infty, \alpha^\infty)^N$,
  finite-time entrance into $(-\alpha^\infty, \alpha^\infty)^N$, and exponential $\ell^1$
  contraction at rate $\kappa (2 \cos \alpha^\infty - 1)(\cos \alpha^\infty + 1)$).
- `qualitative_zero_inertia_sync` (Theorem 1.3): qualitative synchronization and
  high-coherence order-parameter limit $\lim_{t\to\infty} R(t) > 2 - \varepsilon$ in the
  small-inertia regime.
-/

open Filter Topology

namespace Papers.arxiv_2605_01695

public section

/-! ### 1. The Unimodal Function `sin s (1 + cos s)` and Conjugate Angle `α∞` -/

/-- The unimodal function $s \mapsto \sin s (1 + \cos s)$ governing first-order Winfree
synchronization thresholds. -/
@[expose] noncomputable def winfreeUnimodal (s : ℝ) : ℝ :=
  Real.sin s * (1 + Real.cos s)

@[simp]
lemma winfreeUnimodal_zero : winfreeUnimodal 0 = 0 := by
  simp [winfreeUnimodal]

@[simp]
lemma winfreeUnimodal_pi : winfreeUnimodal Real.pi = 0 := by
  simp [winfreeUnimodal]

lemma winfreeUnimodal_pi_div_three : winfreeUnimodal (Real.pi / 3) = 3 * Real.sqrt 3 / 4 := by
  unfold winfreeUnimodal
  rw [Real.sin_pi_div_three, Real.cos_pi_div_three]
  ring

lemma winfreeUnimodal_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    0 < winfreeUnimodal s := by
  unfold winfreeUnimodal
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hcos_ge : -1 ≤ Real.cos s := Real.neg_one_le_cos s
  have hcos_ne : Real.cos s ≠ -1 := by
    intro heq
    have h1 := Real.sin_sq_add_cos_sq s
    rw [heq] at h1
    nlinarith [sq_pos_of_pos hsin]
  have hcos : -1 < Real.cos s := lt_of_le_of_ne hcos_ge (Ne.symm hcos_ne)
  exact mul_pos hsin (by linarith)

lemma hasDerivAt_winfreeUnimodal (s : ℝ) :
    HasDerivAt winfreeUnimodal ((2 * Real.cos s - 1) * (Real.cos s + 1)) s := by
  have h1 : HasDerivAt (fun x ↦ Real.sin x * (1 + Real.cos x))
      (Real.cos s * (1 + Real.cos s) + Real.sin s * (0 + -Real.sin s)) s :=
    (Real.hasDerivAt_sin s).mul ((hasDerivAt_const s (1 : ℝ)).add (Real.hasDerivAt_cos s))
  have hsin2 : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := Real.sin_sq s
  have heq : (2 * Real.cos s - 1) * (Real.cos s + 1) =
      Real.cos s * (1 + Real.cos s) + Real.sin s * (0 + -Real.sin s) := by
    calc (2 * Real.cos s - 1) * (Real.cos s + 1)
        = Real.cos s + Real.cos s ^ 2 - (1 - Real.cos s ^ 2) := by ring
      _ = Real.cos s + Real.cos s ^ 2 - Real.sin s ^ 2 := by rw [← hsin2]
      _ = Real.cos s * (1 + Real.cos s) + Real.sin s * (0 + -Real.sin s) := by ring
  exact heq ▸ h1

lemma differentiable_winfreeUnimodal : Differentiable ℝ winfreeUnimodal := fun s ↦
  (hasDerivAt_winfreeUnimodal s).differentiableAt

lemma continuous_winfreeUnimodal : Continuous winfreeUnimodal :=
  differentiable_winfreeUnimodal.continuous

/-- `winfreeUnimodal` is strictly increasing on `[0, π/3]`. -/
theorem strictMonoOn_winfreeUnimodal : StrictMonoOn winfreeUnimodal (Set.Icc 0 (Real.pi / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 3))
    continuous_winfreeUnimodal.continuousOn fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_winfreeUnimodal s).deriv]
  have hlt_pi : s < Real.pi := hs.2.trans (by linarith [Real.pi_pos])
  have hcos_gt : 1 / 2 < Real.cos s := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hs.1.le (by linarith [Real.pi_pos]) hs.2
  have hcos_gt_neg1 : -1 < Real.cos s := by linarith
  nlinarith

/-- `winfreeUnimodal` is strictly decreasing on `[π/3, π]`. -/
theorem strictAntiOn_winfreeUnimodal :
    StrictAntiOn winfreeUnimodal (Set.Icc (Real.pi / 3) Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (Real.pi / 3) Real.pi)
    continuous_winfreeUnimodal.continuousOn fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_winfreeUnimodal s).deriv]
  have hpos : 0 < s := (by positivity : (0 : ℝ) < Real.pi / 3).trans hs.1
  have hcos_lt : Real.cos s < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hs.2.le hs.1
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hpos hs.2
  have hcos_ge : -1 ≤ Real.cos s := Real.neg_one_le_cos s
  have hcos_ne : Real.cos s ≠ -1 := by
    intro heq
    have h1 := Real.sin_sq_add_cos_sq s
    rw [heq] at h1
    nlinarith [sq_pos_of_pos hsin]
  have hcos_gt_neg1 : -1 < Real.cos s := lt_of_le_of_ne hcos_ge (Ne.symm hcos_ne)
  nlinarith

/-- Existence and uniqueness of the conjugate angle $\alpha^\infty \in (0, \pi/3)$ satisfying
$\sin \alpha^\infty (1 + \cos \alpha^\infty) = \sin \alpha (1 + \cos \alpha)$ for
$\alpha \in (\pi/3, \pi)$. -/
theorem existsUnique_alphaInf {α : ℝ} (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi) :
    ∃! αInf : ℝ, αInf ∈ Set.Ioo 0 (Real.pi / 3) ∧ winfreeUnimodal αInf = winfreeUnimodal α := by
  have hα_pos : 0 < α := (by positivity : (0 : ℝ) < Real.pi / 3).trans hα.1
  have hval_pos : 0 < winfreeUnimodal α := winfreeUnimodal_pos_of_mem_Ioo ⟨hα_pos, hα.2⟩
  have hval_lt : winfreeUnimodal α < winfreeUnimodal (Real.pi / 3) :=
    strictAntiOn_winfreeUnimodal ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
  have hivt := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 3)
    continuous_winfreeUnimodal.continuousOn
  have hmem : winfreeUnimodal α ∈ Set.Icc (winfreeUnimodal 0) (winfreeUnimodal (Real.pi / 3)) := by
    rw [winfreeUnimodal_zero]; exact ⟨hval_pos.le, hval_lt.le⟩
  obtain ⟨αInf, hαInf_Icc, hαInf_eq⟩ := hivt hmem
  have hαInf_ne0 : αInf ≠ 0 := fun h0 ↦ by
    rw [h0, winfreeUnimodal_zero] at hαInf_eq; linarith
  have hαInf_ne_pi3 : αInf ≠ Real.pi / 3 := fun h3 ↦ by
    rw [h3] at hαInf_eq; linarith
  have hαInf_Ioo : αInf ∈ Set.Ioo 0 (Real.pi / 3) :=
    ⟨lt_of_le_of_ne hαInf_Icc.1 (Ne.symm hαInf_ne0), lt_of_le_of_ne hαInf_Icc.2 hαInf_ne_pi3⟩
  refine ⟨αInf, ⟨hαInf_Ioo, hαInf_eq⟩, fun y ⟨hy_Ioo, hy_eq⟩ ↦ ?_⟩
  exact strictMonoOn_winfreeUnimodal.injOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ hαInf_Icc
    (hy_eq.trans hαInf_eq.symm)

/-- Lower bound on `winfreeUnimodal` on `[αInf, α]`: for every `β ∈ [αInf, α]`,
`winfreeUnimodal α ≤ winfreeUnimodal β`. -/
lemma winfreeUnimodal_le_of_mem_Icc {α αInf β : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi)
    (hαInf : αInf ∈ Set.Ioo 0 (Real.pi / 3))
    (heq : winfreeUnimodal αInf = winfreeUnimodal α)
    (hβ : β ∈ Set.Icc αInf α) :
    winfreeUnimodal α ≤ winfreeUnimodal β := by
  rcases le_total β (Real.pi / 3) with hle | hge
  · rw [← heq]
    exact strictMonoOn_winfreeUnimodal.monotoneOn ⟨hαInf.1.le, hαInf.2.le⟩
      ⟨hαInf.1.le.trans hβ.1, hle⟩ hβ.1
  · exact strictAntiOn_winfreeUnimodal.antitoneOn
      ⟨hge, hβ.2.trans hα.2.le⟩ ⟨hα.1.le, hα.2.le⟩ hβ.2

/-- As $\alpha \to \pi^-$, the conjugate angle $\alpha^\infty \to 0^+$; in particular, given any
threshold $\theta_{\max} < \pi$ and any $\delta > 0$, we can choose $\alpha \in (\pi/3, \pi)$ with
$\theta_{\max} < \alpha$ and $\alpha^\infty < \delta$. -/
lemma exists_alpha_with_small_alphaInf {θmax δ : ℝ} (hθmax : θmax < Real.pi) (hδ : 0 < δ) :
    ∃ α αInf : ℝ,
      α ∈ Set.Ioo (Real.pi / 3) Real.pi ∧
      θmax < α ∧
      αInf ∈ Set.Ioo 0 (Real.pi / 3) ∧
      winfreeUnimodal αInf = winfreeUnimodal α ∧
      αInf < δ := by
  let s_gap : ℝ := min (min (δ / 2) (Real.pi / 6)) ((Real.pi - max θmax (Real.pi / 3)) / 2)
  have hs_pos : 0 < s_gap := by
    have h1 : 0 < Real.pi - max θmax (Real.pi / 3) := by
      have : max θmax (Real.pi / 3) < Real.pi := max_lt hθmax (by linarith [Real.pi_pos])
      linarith
    positivity
  let α : ℝ := Real.pi - s_gap
  have hα_lt_pi : α < Real.pi := by dsimp [α]; linarith
  have hα_gt_max : max θmax (Real.pi / 3) < α := by
    have h1 : s_gap ≤ (Real.pi - max θmax (Real.pi / 3)) / 2 := min_le_right _ _
    have h2 : max θmax (Real.pi / 3) < Real.pi := max_lt hθmax (by linarith [Real.pi_pos])
    dsimp [α]; linarith
  have hα_Ioo : α ∈ Set.Ioo (Real.pi / 3) Real.pi :=
    ⟨(le_max_right _ _).trans_lt hα_gt_max, hα_lt_pi⟩
  have hθ_lt_α : θmax < α := (le_max_left _ _).trans_lt hα_gt_max
  obtain ⟨αInf, ⟨hαInf_Ioo, heq⟩, _⟩ := existsUnique_alphaInf hα_Ioo
  refine ⟨α, αInf, hα_Ioo, hθ_lt_α, hαInf_Ioo, heq, ?_⟩
  have hs_lt_pi3 : s_gap < Real.pi / 3 := by
    have h1 : s_gap ≤ Real.pi / 6 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [Real.pi_pos]
  have hs_lt_δ : s_gap < δ := by
    have h1 : s_gap ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hα_pos : 0 < α := (by positivity : (0 : ℝ) < Real.pi / 3).trans hα_Ioo.1
  have hcos_neg : Real.cos α < 0 := by
    have hpi2_lt : Real.pi / 2 < α := by
      have h1 : s_gap ≤ Real.pi / 6 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [α]; linarith [Real.pi_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hpi2_lt
      (hα_lt_pi.trans (by linarith [Real.pi_pos]))
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  have huni_s : winfreeUnimodal s_gap = Real.sin α * (1 - Real.cos α) := by
    unfold winfreeUnimodal
    have h1 : s_gap = Real.pi - α := by dsimp [α]; ring
    rw [h1, Real.sin_pi_sub, Real.cos_pi_sub]
    ring
  have huni_lt : winfreeUnimodal αInf < winfreeUnimodal s_gap := by
    rw [heq, huni_s]; unfold winfreeUnimodal
    have hprod_neg : Real.sin α * Real.cos α < 0 := mul_neg_of_pos_of_neg hsin_pos hcos_neg
    have h1 : Real.sin α * (1 + Real.cos α) = Real.sin α + Real.sin α * Real.cos α := by ring
    have h2 : Real.sin α * (1 - Real.cos α) = Real.sin α - Real.sin α * Real.cos α := by ring
    linarith
  have hαInf_lt_s : αInf < s_gap := by
    by_contra hle
    push Not at hle
    have hmono := strictMonoOn_winfreeUnimodal.monotoneOn ⟨hs_pos.le, hs_lt_pi3.le⟩
      ⟨hαInf_Ioo.1.le, hαInf_Ioo.2.le⟩ hle
    linarith
  exact hαInf_lt_s.trans hs_lt_δ

/-! ### 2. First-Order Winfree Synchronization (Theorem 5.1) -/

private lemma orderParam_ge_one_add_cos_of_norm_le {N : ℕ} (hN : 0 < N) {B : ℝ}
    (hB_pi : B ≤ Real.pi) {θ : Fin N → ℝ} (hθ : ‖θ‖ ≤ B) :
    1 + Real.cos B ≤ orderParam θ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (N : ℝ) * (1 + Real.cos B) ≤ ∑ j : Fin N, (1 + Real.cos (θ j)) := by
    calc (N : ℝ) * (1 + Real.cos B) = ∑ _j : Fin N, (1 + Real.cos B) := by simp [mul_add]
      _ ≤ ∑ j : Fin N, (1 + Real.cos (θ j)) := Finset.sum_le_sum fun j _ ↦ by
          have hnorm_j : |θ j| ≤ ‖θ‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm θ j
          have hj : |θ j| ≤ B := hnorm_j.trans hθ
          have hcos : Real.cos B ≤ Real.cos |θ j| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hB_pi hj
          rw [Real.cos_abs] at hcos
          linarith
  rw [orderParam_def, one_div_mul_eq_div, le_div_iff₀ hN_pos]
  linarith

private lemma firstOrder_box_barrier_crossing {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ : ℝ}
    (hκ : 0 < κ) {θ₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsFirstOrderWinfreeSol ν κ θ₀ θ) {ψ : ℝ → ℝ} {dψ T_end : ℝ}
    (hψ_pos : ∀ t ∈ Set.Icc (0 : ℝ) T_end, 0 < ψ t)
    (hψ_lt_pi : ∀ t ∈ Set.Icc (0 : ℝ) T_end, ψ t < Real.pi)
    (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ dψ t)
    (h_rate : ∀ t ∈ Set.Icc (0 : ℝ) T_end, ‖ν‖ - κ * winfreeUnimodal (ψ t) < dψ)
    (hinit : ‖θ₀‖ < ψ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T_end, ‖θ t‖ < ψ t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨T_bad, hT_mem, hT_ge⟩ := hnot
  have hθ_cont : Continuous θ := Differentiable.continuous fun t ↦ (hθ.2 t).differentiableAt
  have hψ_cont : Continuous ψ := Differentiable.continuous fun t ↦ (hψ_deriv t).differentiableAt
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) T_end ∧ ψ t ≤ ‖θ t‖}
  have hS_ne : S.Nonempty := ⟨T_bad, hT_mem, hT_ge⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hψ_cont hθ_cont.norm)
  have hS_bdd : BddBelow S := ⟨0, fun _ hy ↦ by dsimp [S] at hy; exact hy.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) T_end := ht₁_mem.1
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦ ?_
    have h0' : ψ 0 ≤ ‖θ 0‖ := h0 ▸ ht₁_mem.2
    rw [hθ.1] at h0'
    linarith
  have hlt_Ico : ∀ s ∈ Set.Ico (0 : ℝ) t₁, ‖θ s‖ < ψ s := fun s hs ↦ by
    by_contra hge
    push Not at hge
    have hmem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_Icc.2⟩, hge⟩
    linarith [csInf_le hS_bdd hmem, hs.2]
  have heq_t₁ : ‖θ t₁‖ = ψ t₁ := by
    refine le_antisymm ?_ ht₁_mem.2
    have hcl : t₁ ∈ closure (Set.Ico (0 : ℝ) t₁) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (t₁ / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos ht₁_pos)
      refine ⟨t₁ - δ, ⟨?_, ?_⟩, ?_⟩
      · have : δ ≤ t₁ / 2 := min_le_right _ _
        linarith
      · linarith
      · have hsub : t₁ - (t₁ - δ) = δ := by ring
        rw [Real.dist_eq, hsub, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hclosed_le : IsClosed {s : ℝ | ‖θ s‖ ≤ ψ s} := isClosed_le hθ_cont.norm hψ_cont
    exact closure_minimal (fun s hs ↦ (hlt_Ico s hs).le) hclosed_le hcl
  have hfin_nonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  have hnorm_eq :
      ‖θ t₁‖ = (Finset.univ : Finset (Fin N)).sup' hfin_nonempty (fun i ↦ |θ t₁ i|) := by
    refine le_antisymm ?_ ?_
    · have hsup_nn : 0 ≤ (Finset.univ : Finset (Fin N)).sup' hfin_nonempty (fun i ↦ |θ t₁ i|) :=
        le_trans (abs_nonneg _)
          (Finset.le_sup' (f := fun j : Fin N ↦ |θ t₁ j|) (Finset.mem_univ ⟨0, hN⟩))
      rw [pi_norm_le_iff_of_nonneg hsup_nn]
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j ↦ |θ t₁ j|) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ t₁) i
  obtain ⟨i, _, hi_eq⟩ :=
    Finset.exists_mem_eq_sup' hfin_nonempty (fun j ↦ |θ t₁ j|)
  have hi_abs : |θ t₁ i| = ψ t₁ := by linarith [hnorm_eq, heq_t₁]
  -- Compare `s ↦ (θ s i)^2` and `s ↦ (ψ s)^2` at `t₁`
  let gap : ℝ → ℝ := fun s ↦ (θ s i) ^ 2 - (ψ s) ^ 2
  have hgap_neg_Ico : ∀ s ∈ Set.Ico (0 : ℝ) t₁, gap s < 0 := fun s hs ↦ by
    have hnorm_s : |θ s i| ≤ ‖θ s‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ s) i
    have h1 : |θ s i| < ψ s := hnorm_s.trans_lt (hlt_Ico s hs)
    have h2 : (θ s i) ^ 2 < (ψ s) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by decide)
    dsimp [gap]; linarith
  have hgap_t₁ : gap t₁ = 0 := by
    dsimp [gap]; rw [← sq_abs, hi_abs, sub_self]
  have hgap_deriv : HasDerivAt gap (2 * θ t₁ i * winfreeField ν κ (θ t₁) i - 2 * ψ t₁ * dψ) t₁ := by
    have hd_coord : HasDerivAt (fun s ↦ θ s i) (winfreeField ν κ (θ t₁) i) t₁ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t₁ (hθ.2 t₁)
    have hd1 : HasDerivAt (fun s ↦ (θ s i) ^ 2) (2 * θ t₁ i * winfreeField ν κ (θ t₁) i) t₁ := by
      have h2 := hd_coord.pow 2
      convert h2 using 1; ring
    have hd2 : HasDerivAt (fun s ↦ (ψ s) ^ 2) (2 * ψ t₁ * dψ) t₁ := by
      have h2 := (hψ_deriv t₁).pow 2
      convert h2 using 1; ring
    exact hd1.sub hd2
  have hderiv_neg : 2 * θ t₁ i * winfreeField ν κ (θ t₁) i - 2 * ψ t₁ * dψ < 0 := by
    have hR_ge : 1 + Real.cos (ψ t₁) ≤ orderParam (θ t₁) :=
      orderParam_ge_one_add_cos_of_norm_le hN (hψ_lt_pi t₁ ht₁_Icc).le heq_t₁.le
    have hsin_pos : 0 < Real.sin (ψ t₁) :=
      Real.sin_pos_of_pos_of_lt_pi (hψ_pos t₁ ht₁_Icc) (hψ_lt_pi t₁ ht₁_Icc)
    have hprod_eq : θ t₁ i * Real.sin (θ t₁ i) = ψ t₁ * Real.sin (ψ t₁) := by
      rcases abs_eq (hψ_pos t₁ ht₁_Icc).le |>.mp hi_abs with hpos | hneg
      · rw [hpos]
      · rw [hneg, Real.sin_neg]; ring
    have hν_prod : θ t₁ i * ν i ≤ ψ t₁ * ‖ν‖ := by
      have hν_i : |ν i| ≤ ‖ν‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm ν i
      calc θ t₁ i * ν i ≤ |θ t₁ i * ν i| := le_abs_self _
        _ = |θ t₁ i| * |ν i| := abs_mul _ _
        _ ≤ ψ t₁ * ‖ν‖ := by
            rw [hi_abs]
            exact mul_le_mul_of_nonneg_left hν_i (hψ_pos t₁ ht₁_Icc).le
    have hF_prod :
        θ t₁ i * winfreeField ν κ (θ t₁) i ≤ ψ t₁ * (‖ν‖ - κ * winfreeUnimodal (ψ t₁)) := by
      rw [winfreeField_apply]
      have heq : θ t₁ i * (ν i - κ * orderParam (θ t₁) * Real.sin (θ t₁ i)) =
          θ t₁ i * ν i - κ * orderParam (θ t₁) * (θ t₁ i * Real.sin (θ t₁ i)) := by ring
      rw [heq, hprod_eq]
      have h1 : κ * winfreeUnimodal (ψ t₁) * ψ t₁ ≤
          κ * orderParam (θ t₁) * (ψ t₁ * Real.sin (ψ t₁)) := by
        unfold winfreeUnimodal
        have : κ * (Real.sin (ψ t₁) * (1 + Real.cos (ψ t₁))) * ψ t₁ =
            κ * (1 + Real.cos (ψ t₁)) * (ψ t₁ * Real.sin (ψ t₁)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_ge hκ.le)
          (mul_nonneg (hψ_pos t₁ ht₁_Icc).le hsin_pos.le)
      linarith
    have hr := h_rate t₁ ht₁_Icc
    nlinarith [hψ_pos t₁ ht₁_Icc]
  -- Since `deriv gap t₁ < 0` and `gap t₁ = 0`, `gap s > 0` for `s < t₁` close to `t₁`
  have hsl : Tendsto (fun s ↦ (gap s - gap t₁) / (s - t₁)) (𝓝[<] t₁)
      (𝓝 (2 * θ t₁ i * winfreeField ν κ (θ t₁) i - 2 * ψ t₁ * dψ)) := by
    have hsub_ne : Set.Iio t₁ ⊆ {t₁}ᶜ := fun _ (h : _ < t₁) ↦ ne_of_lt h
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hgap_deriv).mono_left (nhdsWithin_mono t₁ hsub_ne)
    have h2 : slope gap t₁ = fun s ↦ (gap s - gap t₁) / (s - t₁) :=
      funext fun s ↦ by simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul, mul_comm]
    rwa [h2] at h1
  have hne : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
  have hmem_both : Set.Ioo (0 : ℝ) t₁ ∩ {s : ℝ | (gap s - gap t₁) / (s - t₁) < 0} ∈ 𝓝[<] t₁ :=
    Filter.inter_mem (Ioo_mem_nhdsLT ht₁_pos) (hsl.eventually (Iio_mem_nhds hderiv_neg))
  obtain ⟨s_near, hs_near_Ioo, hs_slope⟩ := Filter.Eventually.exists hmem_both
  have hs_neg : (gap s_near - gap t₁) / (s_near - t₁) < 0 := hs_slope
  have h2 : s_near - t₁ < 0 := sub_neg.mpr hs_near_Ioo.2
  have h3 : 0 < gap s_near - gap t₁ := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (gap s_near - gap t₁) / (s_near - t₁) :=
      div_nonneg_iff.mpr (Or.inr ⟨hle, h2.le⟩)
    linarith
  linarith [hgap_neg_Ico s_near ⟨hs_near_Ioo.1.le, hs_near_Ioo.2⟩]

private lemma firstOrder_norm_le_of_winfreeUnimodal_gt {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ}
    {κ : ℝ} (hκ : 0 < κ) {θ₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsFirstOrderWinfreeSol ν κ θ₀ θ) {B : ℝ} (hB_pos : 0 < B) (hB_lt_pi : B < Real.pi)
    (hν : ‖ν‖ / κ < winfreeUnimodal B) (hinit : ‖θ₀‖ ≤ B) :
    ∀ t ≥ 0, ‖θ t‖ ≤ B := by
  have hcont_at : ContinuousAt winfreeUnimodal B := continuous_winfreeUnimodal.continuousAt
  obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.eventually (Ioi_mem_nhds hν))
  let ε₀ : ℝ := min (δ / 2) ((Real.pi - B) / 2)
  have hε₀_pos : 0 < ε₀ := by
    have : 0 < Real.pi - B := sub_pos.mpr hB_lt_pi
    positivity
  have hlt_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ t ≥ 0, ‖θ t‖ < B + ε := by
    intro ε hε t ht
    refine firstOrder_box_barrier_crossing hN hκ hθ (ψ := fun _ ↦ B + ε) (dψ := 0) (T_end := t)
      (fun _ _ ↦ by linarith [hε.1])
      (fun _ _ ↦ by
        have h1 : ε < (Real.pi - B) / 2 := hε.2.trans_le (min_le_right _ _)
        linarith)
      (fun s ↦ hasDerivAt_const s (B + ε))
      (fun _ _ ↦ by
        have hdist : dist (B + ε) B < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε.1]
          have h1 : ε < δ / 2 := hε.2.trans_le (min_le_left _ _)
          linarith
        have hu := (div_lt_iff₀ hκ).mp (hδ_gt hdist)
        linarith)
      (by linarith [hε.1]) t ⟨ht, le_rfl⟩
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := min ε (ε₀ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hε₀_pos)
  have h1 := hlt_eps ε' ⟨hε'_pos, (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)⟩ t ht
  have h2 : ε' ≤ ε := min_le_left _ _
  linarith

private lemma sin_sub_sin_mul_ge_cos_mul_sq {αInf x y : ℝ}
    (hαInf : αInf ∈ Set.Ioo 0 (Real.pi / 3))
    (hx : x ∈ Set.Icc (-αInf) αInf) (hy : y ∈ Set.Icc (-αInf) αInf) :
    Real.cos αInf * (x - y) ^ 2 ≤ (x - y) * (Real.sin x - Real.sin y) := by
  have hα_lt_pi : αInf < Real.pi := hαInf.2.trans (by linarith [Real.pi_pos])
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hxy
      Real.continuous_sin.continuousOn fun z _ ↦ Real.hasDerivAt_sin z
    have hξ_abs : |ξ| ≤ αInf :=
      abs_le.mpr ⟨by linarith [hx.1, hξ_Ioo.1], by linarith [hy.2, hξ_Ioo.2]⟩
    have hcos_ge : Real.cos αInf ≤ Real.cos ξ := by
      rw [← Real.cos_abs ξ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hα_lt_pi.le hξ_abs
    have hsub_pos : 0 < y - x := sub_pos.mpr hxy
    have hsin_ge : Real.cos αInf * (y - x) ≤ Real.sin y - Real.sin x := by
      have h1 : Real.cos αInf * (y - x) ≤ Real.cos ξ * (y - x) :=
        mul_le_mul_of_nonneg_right hcos_ge hsub_pos.le
      rw [hξ_eq, div_mul_cancel₀ _ hsub_pos.ne'] at h1
      exact h1
    calc Real.cos αInf * (x - y) ^ 2 = (y - x) * (Real.cos αInf * (y - x)) := by ring
      _ ≤ (y - x) * (Real.sin y - Real.sin x) := mul_le_mul_of_nonneg_left hsin_ge hsub_pos.le
      _ = (x - y) * (Real.sin x - Real.sin y) := by ring
  · simp
  · obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hyx
      Real.continuous_sin.continuousOn fun z _ ↦ Real.hasDerivAt_sin z
    have hξ_abs : |ξ| ≤ αInf :=
      abs_le.mpr ⟨by linarith [hy.1, hξ_Ioo.1], by linarith [hx.2, hξ_Ioo.2]⟩
    have hcos_ge : Real.cos αInf ≤ Real.cos ξ := by
      rw [← Real.cos_abs ξ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hα_lt_pi.le hξ_abs
    have hsub_pos : 0 < x - y := sub_pos.mpr hyx
    have hsin_ge : Real.cos αInf * (x - y) ≤ Real.sin x - Real.sin y := by
      have h1 : Real.cos αInf * (x - y) ≤ Real.cos ξ * (x - y) :=
        mul_le_mul_of_nonneg_right hcos_ge hsub_pos.le
      rw [hξ_eq, div_mul_cancel₀ _ hsub_pos.ne'] at h1
      exact h1
    calc Real.cos αInf * (x - y) ^ 2 = (x - y) * (Real.cos αInf * (x - y)) := by ring
      _ ≤ (x - y) * (Real.sin x - Real.sin y) := mul_le_mul_of_nonneg_left hsin_ge hsub_pos.le

private lemma abs_cos_sub_cos_le_sin_mul_abs {αInf x y : ℝ}
    (hαInf : αInf ∈ Set.Ioo 0 (Real.pi / 3))
    (hx : x ∈ Set.Icc (-αInf) αInf) (hy : y ∈ Set.Icc (-αInf) αInf) :
    |Real.cos x - Real.cos y| ≤ Real.sin αInf * |x - y| := by
  have hα_lt_pi2 : αInf ≤ Real.pi / 2 := hαInf.2.le.trans (by linarith [Real.pi_pos])
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.cos (fun z ↦ -Real.sin z) hxy
      Real.continuous_cos.continuousOn fun z _ ↦ Real.hasDerivAt_cos z
    have hξ_abs : |ξ| ≤ αInf :=
      abs_le.mpr ⟨by linarith [hx.1, hξ_Ioo.1], by linarith [hy.2, hξ_Ioo.2]⟩
    have hsin_abs_eq : |Real.sin ξ| = Real.sin |ξ| := by
      rcases le_total 0 ξ with h0 | h0
      · have hsn : 0 ≤ Real.sin ξ :=
          Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0, hξ_abs, hα_lt_pi2])
        rw [abs_of_nonneg hsn, abs_of_nonneg h0]
      · have hsp : 0 ≤ Real.sin (-ξ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith [abs_of_nonpos h0, hξ_abs, hα_lt_pi2])
        rw [Real.sin_neg] at hsp
        rw [abs_of_nonpos (by linarith), abs_of_nonpos h0, Real.sin_neg]
    have hsin_le : |-Real.sin ξ| ≤ Real.sin αInf := by
      rw [abs_neg, hsin_abs_eq]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, abs_nonneg ξ]) hα_lt_pi2 hξ_abs
    have hsub_pos : 0 < y - x := sub_pos.mpr hxy
    have h1 : Real.cos y - Real.cos x = (-Real.sin ξ) * (y - x) := by
      rw [hξ_eq, div_mul_cancel₀ _ hsub_pos.ne']
    have h2 : |Real.cos x - Real.cos y| = |-Real.sin ξ| * |x - y| := by
      rw [abs_sub_comm, h1, abs_mul, abs_sub_comm]
    rw [h2]
    exact mul_le_mul_of_nonneg_right hsin_le (abs_nonneg _)
  · simp
  · obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.cos (fun z ↦ -Real.sin z) hyx
      Real.continuous_cos.continuousOn fun z _ ↦ Real.hasDerivAt_cos z
    have hξ_abs : |ξ| ≤ αInf :=
      abs_le.mpr ⟨by linarith [hy.1, hξ_Ioo.1], by linarith [hx.2, hξ_Ioo.2]⟩
    have hsin_abs_eq : |Real.sin ξ| = Real.sin |ξ| := by
      rcases le_total 0 ξ with h0 | h0
      · have hsn : 0 ≤ Real.sin ξ :=
          Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0, hξ_abs, hα_lt_pi2])
        rw [abs_of_nonneg hsn, abs_of_nonneg h0]
      · have hsp : 0 ≤ Real.sin (-ξ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith [abs_of_nonpos h0, hξ_abs, hα_lt_pi2])
        rw [Real.sin_neg] at hsp
        rw [abs_of_nonpos (by linarith), abs_of_nonpos h0, Real.sin_neg]
    have hsin_le : |-Real.sin ξ| ≤ Real.sin αInf := by
      rw [abs_neg, hsin_abs_eq]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, abs_nonneg ξ]) hα_lt_pi2 hξ_abs
    have hsub_pos : 0 < x - y := sub_pos.mpr hyx
    have h1 : Real.cos x - Real.cos y = (-Real.sin ξ) * (x - y) := by
      rw [hξ_eq, div_mul_cancel₀ _ hsub_pos.ne']
    have h2 : |Real.cos x - Real.cos y| = |-Real.sin ξ| * |x - y| := by
      rw [h1, abs_mul]
    rw [h2]
    exact mul_le_mul_of_nonneg_right hsin_le (abs_nonneg _)

private lemma firstOrder_l1_contraction_on_box {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ : ℝ}
    (hκ : 0 < κ) {αInf : ℝ} (hαInf : αInf ∈ Set.Ioo 0 (Real.pi / 3))
    {θ₀ ψ₀ : Fin N → ℝ} {θ ψ : ℝ → Fin N → ℝ}
    (hθ : IsFirstOrderWinfreeSol ν κ θ₀ θ) (hψ : IsFirstOrderWinfreeSol ν κ ψ₀ ψ)
    {T t : ℝ} (hTt : T ≤ t)
    (hθ_box : ∀ s ∈ Set.Icc T t, ‖θ s‖ ≤ αInf)
    (hψ_box : ∀ s ∈ Set.Icc T t, ‖ψ s‖ ≤ αInf) :
    ∑ i : Fin N, |θ t i - ψ t i| ≤
      (∑ i : Fin N, |θ T i - ψ T i|) *
        Real.exp (-κ * (2 * Real.cos αInf - 1) * (Real.cos αInf + 1) * (t - T)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα_lt_pi : αInf < Real.pi := hαInf.2.trans (by linarith [Real.pi_pos])
  have hα_lt_pi2 : αInf ≤ Real.pi / 2 := hαInf.2.le.trans (by linarith [Real.pi_pos])
  have hcos_gt_half : 1 / 2 < Real.cos αInf := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hαInf.1.le (by linarith [Real.pi_pos]) hαInf.2
  have hcos_pos : 0 < Real.cos αInf := by linarith
  have hsin_nn : 0 ≤ Real.sin αInf := Real.sin_nonneg_of_nonneg_of_le_pi hαInf.1.le hα_lt_pi.le
  let lam : ℝ := κ * (2 * Real.cos αInf - 1) * (Real.cos αInf + 1)
  have hlam_pos : 0 < lam := by
    have h1 : 0 < κ * (2 * Real.cos αInf - 1) := mul_pos hκ (by linarith)
    exact mul_pos h1 (by linarith)
  let C_eps : ℝ := (N : ℝ) * κ * (1 + Real.cos αInf) * Real.cos αInf
  have hCeps_nn : 0 ≤ C_eps := by dsimp [C_eps]; positivity
  -- Smooth `ℓ¹` approximation for arbitrary `ε > 0`
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ∑ i : Fin N, Real.sqrt ((θ t i - ψ t i) ^ 2 + ε ^ 2) ≤
        (∑ i : Fin N, Real.sqrt ((θ T i - ψ T i) ^ 2 + ε ^ 2)) * Real.exp (-lam * (t - T)) +
          (C_eps / lam) * ε := by
    intro ε hε
    let S_eps : ℝ → ℝ := fun s ↦ ∑ i : Fin N, Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)
    have hS_deriv : ∀ s : ℝ, HasDerivAt S_eps
        (∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
          (winfreeField ν κ (θ s) i - winfreeField ν κ (ψ s) i)) s := by
      intro s
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hd_θ : HasDerivAt (fun u ↦ θ u i) (winfreeField ν κ (θ s) i) s :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          s (hθ.2 s)
      have hd_ψ : HasDerivAt (fun u ↦ ψ u i) (winfreeField ν κ (ψ s) i) s :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          s (hψ.2 s)
      have hd_diff : HasDerivAt (fun u ↦ θ u i - ψ u i)
          (winfreeField ν κ (θ s) i - winfreeField ν κ (ψ s) i) s :=
        hd_θ.sub hd_ψ
      have hd_in : HasDerivAt (fun u ↦ (θ u i - ψ u i) ^ 2 + ε ^ 2)
          (2 * (θ s i - ψ s i) * (winfreeField ν κ (θ s) i - winfreeField ν κ (ψ s) i)) s := by
        have h2 := (hd_diff.pow 2).add_const (ε ^ 2)
        convert h2 using 1; ring
      have hpos_in : (θ s i - ψ s i) ^ 2 + ε ^ 2 ≠ 0 := by positivity
      have hpos_r : 0 < (θ s i - ψ s i) ^ 2 + ε ^ 2 := by positivity
      have hrt : HasDerivAt (fun u ↦ Real.sqrt ((θ u i - ψ u i) ^ 2 + ε ^ 2))
          (((1 : ℝ) / 2) * ((θ s i - ψ s i) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2 - 1) *
            (2 * (θ s i - ψ s i) * (winfreeField ν κ (θ s) i - winfreeField ν κ (ψ s) i))) s := by
        simp only [Real.sqrt_eq_rpow]
        convert (Real.hasDerivAt_rpow_const (Or.inl hpos_in)).comp s hd_in using 1
        · rfl
      convert hrt using 1
      rw [Real.sqrt_eq_rpow]
      have h1 : ((θ s i - ψ s i) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2 - 1) =
          (((θ s i - ψ s i) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hpos_r.le]
      rw [h1]
      have hne_r : ((θ s i - ψ s i) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hpos_r _).ne'
      field_simp [hne_r]
    have hS_ode : ∀ s ∈ Set.Icc T t, deriv S_eps s ≤ -lam * S_eps s + C_eps * ε := by
      intro s hs
      rw [(hS_deriv s).deriv]
      have hR_ge : 1 + Real.cos αInf ≤ orderParam (θ s) :=
        orderParam_ge_one_add_cos_of_norm_le hN hα_lt_pi.le (hθ_box s hs)
      have hR_diff : |orderParam (θ s) - orderParam (ψ s)| ≤
          (1 / (N : ℝ)) * Real.sin αInf * S_eps s := by
        rw [orderParam_def, orderParam_def, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
        have hsum_cos :
            |∑ j : Fin N, (1 + Real.cos (θ s j)) - ∑ j : Fin N, (1 + Real.cos (ψ s j))| ≤
              Real.sin αInf * S_eps s := by
          rw [← Finset.sum_sub_distrib]
          calc |∑ j : Fin N, ((1 + Real.cos (θ s j)) - (1 + Real.cos (ψ s j)))|
              ≤ ∑ j : Fin N, |(1 + Real.cos (θ s j)) - (1 + Real.cos (ψ s j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin N, Real.sin αInf * Real.sqrt ((θ s j - ψ s j) ^ 2 + ε ^ 2) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hθ_n : |θ s j| ≤ ‖θ s‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ s) j
                have hψ_n : |ψ s j| ≤ ‖ψ s‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (ψ s) j
                have hθj : θ s j ∈ Set.Icc (-αInf) αInf :=
                  abs_le.mp (hθ_n.trans (hθ_box s hs))
                have hψj : ψ s j ∈ Set.Icc (-αInf) αInf :=
                  abs_le.mp (hψ_n.trans (hψ_box s hs))
                have hc := abs_cos_sub_cos_le_sin_mul_abs hαInf hθj hψj
                have habs_le : |θ s j - ψ s j| ≤ Real.sqrt ((θ s j - ψ s j) ^ 2 + ε ^ 2) := by
                  rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
                have heq : (1 + Real.cos (θ s j)) - (1 + Real.cos (ψ s j)) =
                    Real.cos (θ s j) - Real.cos (ψ s j) := by ring
                rw [heq]
                exact hc.trans (mul_le_mul_of_nonneg_left habs_le hsin_nn)
            _ = Real.sin αInf * S_eps s := by rw [← Finset.mul_sum]
        calc (1 / (N : ℝ)) * |∑ j : Fin N, (1 + Real.cos (θ s j)) -
                ∑ j : Fin N, (1 + Real.cos (ψ s j))|
            ≤ (1 / (N : ℝ)) * (Real.sin αInf * S_eps s) :=
              mul_le_mul_of_nonneg_left hsum_cos (by positivity)
          _ = (1 / (N : ℝ)) * Real.sin αInf * S_eps s := by ring
      have hterm1_sum :
          ∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
            (-κ * orderParam (θ s) * (Real.sin (θ s i) - Real.sin (ψ s i))) ≤
          -κ * (1 + Real.cos αInf) * Real.cos αInf * S_eps s + C_eps * ε := by
        have hcoord1 : ∀ i : Fin N,
            ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
              (-κ * orderParam (θ s) * (Real.sin (θ s i) - Real.sin (ψ s i))) ≤
            -κ * (1 + Real.cos αInf) * Real.cos αInf *
              Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2) +
              κ * (1 + Real.cos αInf) * Real.cos αInf * ε := by
          intro i
          let d := θ s i - ψ s i
          let r := Real.sqrt (d ^ 2 + ε ^ 2)
          have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
          have hθ_n : |θ s i| ≤ ‖θ s‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ s) i
          have hψ_n : |ψ s i| ≤ ‖ψ s‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (ψ s) i
          have hθi : θ s i ∈ Set.Icc (-αInf) αInf :=
            abs_le.mp (hθ_n.trans (hθ_box s hs))
          have hψi : ψ s i ∈ Set.Icc (-αInf) αInf :=
            abs_le.mp (hψ_n.trans (hψ_box s hs))
          have hsin_mvt := sin_sub_sin_mul_ge_cos_mul_sq hαInf hθi hψi
          have hr_sq : r ^ 2 = d ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
          have hd_sq_ge : r - ε ≤ d ^ 2 / r := by
            rw [le_div_iff₀ hr_pos]
            nlinarith [sq_nonneg (r - ε)]
          have hsin_w :
              Real.cos αInf * (r - ε) ≤ (d / r) * (Real.sin (θ s i) - Real.sin (ψ s i)) := by
            have h1 :
                Real.cos αInf * (d ^ 2 / r) ≤ (d / r) * (Real.sin (θ s i) - Real.sin (ψ s i)) := by
              have heq1 : Real.cos αInf * (d ^ 2 / r) = (Real.cos αInf * d ^ 2) / r := by ring
              have heq2 : (d / r) * (Real.sin (θ s i) - Real.sin (ψ s i)) =
                  (d * (Real.sin (θ s i) - Real.sin (ψ s i))) / r := by ring
              rw [heq1, heq2]
              exact div_le_div_of_nonneg_right hsin_mvt hr_pos.le
            exact (mul_le_mul_of_nonneg_left hd_sq_ge hcos_pos.le).trans h1
          have hprod_ge : κ * (1 + Real.cos αInf) * (Real.cos αInf * (r - ε)) ≤
              κ * orderParam (θ s) * ((d / r) * (Real.sin (θ s i) - Real.sin (ψ s i))) := by
            have heps_le_r : ε ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg d])
            have hnn2 : 0 ≤ Real.cos αInf * (r - ε) :=
              mul_nonneg hcos_pos.le (sub_nonneg.mpr heps_le_r)
            have hR_nn : 0 ≤ orderParam (θ s) := orderParam_nonneg (θ s)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hR_ge hκ.le) hsin_w hnn2 (by positivity)
          have halg : (d / r) * (-κ * orderParam (θ s) * (Real.sin (θ s i) - Real.sin (ψ s i))) =
              -(κ * orderParam (θ s) * ((d / r) * (Real.sin (θ s i) - Real.sin (ψ s i)))) := by ring
          dsimp [d, r] at halg hprod_ge
          rw [halg]
          linarith
        calc ∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
              (-κ * orderParam (θ s) * (Real.sin (θ s i) - Real.sin (ψ s i)))
            ≤ ∑ i : Fin N, (-κ * (1 + Real.cos αInf) * Real.cos αInf *
                Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2) +
                κ * (1 + Real.cos αInf) * Real.cos αInf * ε) :=
              Finset.sum_le_sum fun i _ ↦ hcoord1 i
          _ = -κ * (1 + Real.cos αInf) * Real.cos αInf * S_eps s + C_eps * ε := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              dsimp [C_eps, S_eps]; ring
      have hterm2_sum :
          ∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
            (-κ * (orderParam (θ s) - orderParam (ψ s)) * Real.sin (ψ s i)) ≤
          κ * Real.sin αInf ^ 2 * S_eps s := by
        calc ∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
              (-κ * (orderParam (θ s) - orderParam (ψ s)) * Real.sin (ψ s i))
            ≤ ∑ i : Fin N, κ * ((1 / (N : ℝ)) * Real.sin αInf * S_eps s) * Real.sin αInf := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hw_le1 : |(θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)| ≤ 1 := by
                have hr_pos : 0 < Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2) :=
                  Real.sqrt_pos.mpr (by positivity)
                rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, ← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
              have hsin_i : |Real.sin (ψ s i)| ≤ Real.sin αInf := by
                have hψ_n : |ψ s i| ≤ ‖ψ s‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (ψ s) i
                have hψi : |ψ s i| ≤ αInf := hψ_n.trans (hψ_box s hs)
                have hsin_abs_eq : |Real.sin (ψ s i)| = Real.sin |ψ s i| := by
                  rcases le_total 0 (ψ s i) with h0 | h0
                  · have hsn : 0 ≤ Real.sin (ψ s i) :=
                      Real.sin_nonneg_of_nonneg_of_le_pi h0
                        (by linarith [abs_of_nonneg h0, hψi, hα_lt_pi2])
                    rw [abs_of_nonneg hsn, abs_of_nonneg h0]
                  · have hsp : 0 ≤ Real.sin (-(ψ s i)) :=
                      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
                        (by linarith [abs_of_nonpos h0, hψi, hα_lt_pi2])
                    rw [Real.sin_neg] at hsp
                    rw [abs_of_nonpos (by linarith), abs_of_nonpos h0, Real.sin_neg]
                rw [hsin_abs_eq]
                exact Real.sin_le_sin_of_le_of_le_pi_div_two
                  (by linarith [Real.pi_pos, abs_nonneg (ψ s i)]) hα_lt_pi2 hψi
              calc ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
                    (-κ * (orderParam (θ s) - orderParam (ψ s)) * Real.sin (ψ s i))
                  ≤ |((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
                      (-κ * (orderParam (θ s) - orderParam (ψ s)) *
                        Real.sin (ψ s i))| := le_abs_self _
                _ = |(θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)| *
                      (κ * |orderParam (θ s) - orderParam (ψ s)| * |Real.sin (ψ s i)|) := by
                    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hκ]
                _ ≤ 1 * (κ * ((1 / (N : ℝ)) * Real.sin αInf * S_eps s) * Real.sin αInf) := by
                    gcongr
                _ = κ * ((1 / (N : ℝ)) * Real.sin αInf * S_eps s) * Real.sin αInf := one_mul _
          _ = (N : ℝ) * (κ * ((1 / (N : ℝ)) * Real.sin αInf * S_eps s) * Real.sin αInf) := by simp
          _ = κ * Real.sin αInf ^ 2 * S_eps s := by field_simp [hN_pos.ne']
      have hsplit_F :
          ∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
            (winfreeField ν κ (θ s) i - winfreeField ν κ (ψ s) i) =
          (∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
            (-κ * orderParam (θ s) * (Real.sin (θ s i) - Real.sin (ψ s i)))) +
          (∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
            (-κ * (orderParam (θ s) - orderParam (ψ s)) * Real.sin (ψ s i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [winfreeField_apply, winfreeField_apply]; ring
      have htrig_id : -κ * (1 + Real.cos αInf) * Real.cos αInf + κ * Real.sin αInf ^ 2 = -lam := by
        have hsin_sq : Real.sin αInf ^ 2 = 1 - Real.cos αInf ^ 2 := Real.sin_sq αInf
        dsimp [lam]; rw [hsin_sq]; ring
      rw [hsplit_F]
      have hsum_le := add_le_add hterm1_sum hterm2_sum
      calc _ ≤ -κ * (1 + Real.cos αInf) * Real.cos αInf * S_eps s + C_eps * ε +
              κ * Real.sin αInf ^ 2 * S_eps s := hsum_le
        _ = (-κ * (1 + Real.cos αInf) * Real.cos αInf + κ * Real.sin αInf ^ 2) * S_eps s +
              C_eps * ε := by ring
        _ = -lam * S_eps s + C_eps * ε := by rw [htrig_id]
    -- Integrating factor `Real.exp (lam * (s - T))` on `[T, t]`
    let W : ℝ → ℝ := fun s ↦ Real.exp (lam * (s - T)) * (S_eps s - (C_eps / lam) * ε)
    have hW_deriv : ∀ s : ℝ, HasDerivAt W
        (Real.exp (lam * (s - T)) * (deriv S_eps s + lam * S_eps s - C_eps * ε)) s := by
      intro s
      have hexp : HasDerivAt (fun u ↦ Real.exp (lam * (u - T)))
          (Real.exp (lam * (s - T)) * lam) s := by
        have hsub : HasDerivAt (fun u ↦ u - T) 1 s := (hasDerivAt_id s).sub_const T
        have hlin : HasDerivAt (fun u ↦ lam * (u - T)) lam s := by
          simpa using hsub.const_mul lam
        exact hlin.exp
      have hS_sub : HasDerivAt (fun u ↦ S_eps u - (C_eps / lam) * ε) (deriv S_eps s) s := by
        simpa using (hS_deriv s).differentiableAt.hasDerivAt.sub_const ((C_eps / lam) * ε)
      convert hexp.mul hS_sub using 1
      field_simp [hlam_pos.ne']
      ring
    have hW_cont_d : Continuous (fun s ↦
        Real.exp (lam * (s - T)) * (deriv S_eps s + lam * S_eps s - C_eps * ε)) := by
      have heq_d : deriv S_eps = fun s ↦
          ∑ i : Fin N, ((θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) *
            (winfreeField ν κ (θ s) i - winfreeField ν κ (ψ s) i) :=
        funext fun s ↦ (hS_deriv s).deriv
      rw [heq_d]
      have hθ_c : Continuous θ := Differentiable.continuous fun s ↦ (hθ.2 s).differentiableAt
      have hψ_c : Continuous ψ := Differentiable.continuous fun s ↦ (hψ.2 s).differentiableAt
      have hden_ne : ∀ (i : Fin N) (s : ℝ), Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2) ≠ 0 :=
        fun _ _ ↦ by positivity
      have hquot_cont : ∀ i : Fin N,
          Continuous (fun s ↦ (θ s i - ψ s i) / Real.sqrt ((θ s i - ψ s i) ^ 2 + ε ^ 2)) :=
        fun i ↦ Continuous.div (by fun_prop) (by fun_prop) (fun s ↦ hden_ne i s)
      dsimp [S_eps]
      simp only [winfreeField_apply, orderParam_def]
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTt
      (fun s _ ↦ (hW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hW_deriv s)
      (hW_cont_d.intervalIntegrable T t)
    have hint_nonpos : ∫ s in T..t,
        Real.exp (lam * (s - T)) * (deriv S_eps s + lam * S_eps s - C_eps * ε) ≤ 0 := by
      have hle_c : ∫ s in T..t,
          Real.exp (lam * (s - T)) * (deriv S_eps s + lam * S_eps s - C_eps * ε) ≤
          ∫ _s in T..t, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on hTt
          (hW_cont_d.intervalIntegrable T t) intervalIntegrable_const fun s hs ↦ ?_
        have h1 := hS_ode s hs
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      simpa using hle_c
    have hWt_le : W t ≤ W T := by linarith
    dsimp [W] at hWt_le
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hWt_le
    have hmul := mul_le_mul_of_nonneg_left hWt_le (Real.exp_pos (-lam * (t - T))).le
    have hcancel : Real.exp (-lam * (t - T)) * Real.exp (lam * (t - T)) = 1 := by
      rw [← Real.exp_add, show -lam * (t - T) + lam * (t - T) = 0 by ring, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul, mul_comm (Real.exp (-lam * (t - T)))] at hmul
    dsimp [S_eps] at hmul
    rw [sub_mul] at hmul
    have hdrop : 0 ≤ (C_eps / lam) * ε * Real.exp (-lam * (t - T)) := by positivity
    linarith
  -- Let `ε → 0⁺` in `hbound_eps`
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (∑ i : Fin N, Real.sqrt ((θ T i - ψ T i) ^ 2 + ε ^ 2)) * Real.exp (-lam * (t - T)) +
        (C_eps / lam) * ε) (𝓝[>] 0)
      (𝓝 ((∑ i : Fin N, |θ T i - ψ T i|) * Real.exp (-lam * (t - T)))) := by
    have hsum_c : Continuous (fun ε : ℝ ↦
        (∑ i : Fin N, Real.sqrt ((θ T i - ψ T i) ^ 2 + ε ^ 2)) * Real.exp (-lam * (t - T)) +
          (C_eps / lam) * ε) := by fun_prop
    have h0 : (∑ i : Fin N, Real.sqrt ((θ T i - ψ T i) ^ 2 + (0 : ℝ) ^ 2)) *
          Real.exp (-lam * (t - T)) + (C_eps / lam) * 0 =
        (∑ i : Fin N, |θ T i - ψ T i|) * Real.exp (-lam * (t - T)) := by
      simp [Real.sqrt_sq_eq_abs]
    rw [← h0]
    exact (hsum_c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∑ i : Fin N, Real.sqrt ((θ t i - ψ t i) ^ 2 + ε ^ 2))
      (𝓝[>] 0) (𝓝 (∑ i : Fin N, |θ t i - ψ t i|)) := by
    have hsum_c : Continuous
        (fun ε : ℝ ↦ ∑ i : Fin N, Real.sqrt ((θ t i - ψ t i) ^ 2 + ε ^ 2)) := by
      fun_prop
    have h0 : ∑ i : Fin N, Real.sqrt ((θ t i - ψ t i) ^ 2 + (0 : ℝ) ^ 2) =
        ∑ i : Fin N, |θ t i - ψ t i| := by
      simp [Real.sqrt_sq_eq_abs]
    rw [← h0]
    exact (hsum_c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hgoal := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hbound_eps ε hε)
  dsimp [lam] at hgoal
  convert hgoal using 3
  ring

private lemma eq_of_equilibrium_in_box {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ : ℝ}
    (hκ : 0 < κ) {αInf : ℝ} (hαInf : αInf ∈ Set.Ioo 0 (Real.pi / 3))
    {y z : Fin N → ℝ}
    (hy_box : ‖y‖ ≤ αInf) (hz_box : ‖z‖ ≤ αInf)
    (hy_F : ∀ i : Fin N, winfreeField ν κ y i = 0)
    (hz_F : ∀ i : Fin N, winfreeField ν κ z i = 0) :
    y = z := by
  have hcos_gt_half : 1 / 2 < Real.cos αInf := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hαInf.1.le (by linarith [Real.pi_pos]) hαInf.2
  let lam : ℝ := κ * (2 * Real.cos αInf - 1) * (Real.cos αInf + 1)
  have hlam_pos : 0 < lam := mul_pos (mul_pos hκ (by linarith)) (by linarith)
  let y_c : ℝ → Fin N → ℝ := fun _ ↦ y
  let z_c : ℝ → Fin N → ℝ := fun _ ↦ z
  have hy_sol : IsFirstOrderWinfreeSol ν κ y y_c :=
    ⟨rfl, fun t ↦ by
      have hF0 : winfreeField ν κ y = 0 := funext hy_F
      simpa [y_c, hF0] using hasDerivAt_const t y⟩
  have hz_sol : IsFirstOrderWinfreeSol ν κ z z_c :=
    ⟨rfl, fun t ↦ by
      have hF0 : winfreeField ν κ z = 0 := funext hz_F
      simpa [z_c, hF0] using hasDerivAt_const t z⟩
  have hsum_le0 : ∑ i : Fin N, |y i - z i| ≤ 0 := by
    by_contra hpos_sum
    push Not at hpos_sum
    have h0 := firstOrder_l1_contraction_on_box hN hκ hαInf hy_sol hz_sol
      (T := 0) (t := 1 / lam) (by positivity) (fun _ _ ↦ hy_box) (fun _ _ ↦ hz_box)
    simp only [y_c, z_c, sub_zero] at h0
    have hne1 : 2 * Real.cos αInf - 1 ≠ 0 := by linarith
    have hne2 : Real.cos αInf + 1 ≠ 0 := by linarith
    have hexp_val :
        Real.exp (-κ * (2 * Real.cos αInf - 1) * (Real.cos αInf + 1) * (1 / lam)) =
        Real.exp (-1) := by
      dsimp [lam]; congr 1; field_simp [hκ.ne', hne1, hne2]
    rw [hexp_val] at h0
    have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith only [h0, hpos_sum, hexp_lt1]
  have hsum_eq0 : ∑ i : Fin N, |y i - z i| = 0 :=
    le_antisymm hsum_le0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  ext i
  have hi0 : |y i - z i| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    calc |y i - z i|
        ≤ ∑ j : Fin N, |y j - z j| :=
          Finset.single_le_sum (f := fun j : Fin N ↦ |y j - z j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ = 0 := hsum_eq0
  exact sub_eq_zero.mp (abs_eq_zero.mp hi0)

/-- **First-order Winfree synchronization** (Ha–Park–Ryoo):
For $\alpha \in (\pi/3, \pi)$, let $\alpha^\infty \in (0, \pi/3)$ be the unique solution to
$\sin \alpha^\infty (1 + \cos \alpha^\infty) = \sin \alpha (1 + \cos \alpha)$.
If $\|\mathcal{V}\|_\infty / \kappa < \sin \alpha (1 + \cos \alpha)$, then:
1. The first-order Winfree system has a unique equilibrium $\Theta^\infty$ in
   $[-\alpha, \alpha]^N$, and $\Theta^\infty \in (-\alpha^\infty, \alpha^\infty)^N$;
2. For every solution $\Theta(0, t)$ with initial data $\Theta^0 \in [-\alpha, \alpha]^N$, there
   exists $T \le \frac{\pi}{\kappa \sin \alpha (1 + \cos \alpha) - \|\mathcal{V}\|_\infty}$ such
   that $\Theta(0, t) \in (-\alpha^\infty, \alpha^\infty)^N$ for all $t \ge T$ (with $T = 0$ if
   $\Theta^0 \in (-\alpha^\infty, \alpha^\infty)^N$);
3. For all $t \ge T$,
   $\|\Theta(0, t) - \Theta^\infty\|_{\ell^1} \le \|\Theta(0, T) - \Theta^\infty\|_{\ell^1}
   \exp\bigl(-\kappa (2\cos \alpha^\infty - 1)(\cos \alpha^\infty + 1)(t - T)\bigr)$. -/
theorem ha_park_ryoo_first_order_sync {N : ℕ} (hN : 0 < N)
    {α αInf : ℝ} (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi)
    (hαInf : αInf ∈ Set.Ioo 0 (Real.pi / 3))
    (hα_eq : winfreeUnimodal αInf = winfreeUnimodal α)
    {ν : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hν : ‖ν‖ / κ < winfreeUnimodal α) :
    (∃! θInf : Fin N → ℝ,
      (∀ i : Fin N, θInf i ∈ Set.Icc (-α) α) ∧
      (∀ i : Fin N, winfreeField ν κ θInf i = 0)) ∧
    (∀ θInf : Fin N → ℝ,
      (∀ i : Fin N, θInf i ∈ Set.Icc (-α) α) →
      (∀ i : Fin N, winfreeField ν κ θInf i = 0) →
      ∀ i : Fin N, θInf i ∈ Set.Ioo (-αInf) αInf) ∧
    (∀ {θ₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ},
      IsFirstOrderWinfreeSol ν κ θ₀ θ →
      (∀ i : Fin N, θ₀ i ∈ Set.Icc (-α) α) →
      ∃ T : ℝ, 0 ≤ T ∧
        T ≤ Real.pi / (κ * winfreeUnimodal α - ‖ν‖) ∧
        ((∀ i : Fin N, θ₀ i ∈ Set.Ioo (-αInf) αInf) → T = 0) ∧
        (∀ t ≥ T, ∀ i : Fin N, θ t i ∈ Set.Ioo (-αInf) αInf) ∧
        ∀ θInf : Fin N → ℝ,
          (∀ i : Fin N, θInf i ∈ Set.Icc (-α) α) →
          (∀ i : Fin N, winfreeField ν κ θInf i = 0) →
          ∀ t ≥ T,
            ∑ i : Fin N, |θ t i - θInf i| ≤
              (∑ i : Fin N, |θ T i - θInf i|) *
                Real.exp (-κ * (2 * Real.cos αInf - 1) * (Real.cos αInf + 1) * (t - T))) := by
  have hα_pos : 0 < α := (by positivity : (0 : ℝ) < Real.pi / 3).trans hα.1
  have hαInf_lt_pi : αInf < Real.pi := hαInf.2.trans (by linarith [Real.pi_pos])
  have hν_lt : ‖ν‖ < κ * winfreeUnimodal α := by
    have h1 := (div_lt_iff₀ hκ).mp hν; linarith
  have hν_αInf : ‖ν‖ / κ < winfreeUnimodal αInf := by rwa [hα_eq]
  have hδ_pos : 0 < κ * winfreeUnimodal α - ‖ν‖ := sub_pos.mpr hν_lt
  have hcos_gt_half : 1 / 2 < Real.cos αInf := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hαInf.1.le (by linarith [Real.pi_pos]) hαInf.2
  let lam : ℝ := κ * (2 * Real.cos αInf - 1) * (Real.cos αInf + 1)
  have hlam_pos : 0 < lam := by
    have h1 : 0 < κ * (2 * Real.cos αInf - 1) := mul_pos hκ (by linarith)
    exact mul_pos h1 (by linarith)
  have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  -- Helper converting `‖θ‖ < B` and `∀ i, θ i ∈ Set.Ioo (-B) B`
  have hnorm_lt_iff_Ioo : ∀ {B : ℝ} (hB : 0 < B) (y : Fin N → ℝ),
      ‖y‖ < B ↔ ∀ i : Fin N, y i ∈ Set.Ioo (-B) B := by
    intro B hB y
    constructor
    · intro hlt i
      have hnorm_i : |y i| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      exact abs_lt.mp (hnorm_i.trans_lt hlt)
    · intro hIoo
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hfin_ne (fun i ↦ |y i|)
      have hle : ‖y‖ ≤ |y i₀| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro i
        rw [Real.norm_eq_abs, ← hi₀]
        exact Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)
      exact hle.trans_lt (abs_lt.mpr (hIoo i₀))
  have hnorm_le_iff_Icc : ∀ {B : ℝ} (hB : 0 ≤ B) (y : Fin N → ℝ),
      ‖y‖ ≤ B ↔ ∀ i : Fin N, y i ∈ Set.Icc (-B) B := by
    intro B hB y
    constructor
    · intro hle i
      have hnorm_i : |y i| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      exact abs_le.mp (hnorm_i.trans hle)
    · intro hIcc
      rw [pi_norm_le_iff_of_nonneg hB]
      intro i
      simpa [Real.norm_eq_abs] using abs_le.mpr (hIcc i)
  -- Part 2 (finite-time entrance) + contraction statement for any solution in `[-α, α]^N`
  have hpart23 : ∀ {θ₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ},
      IsFirstOrderWinfreeSol ν κ θ₀ θ →
      (∀ i : Fin N, θ₀ i ∈ Set.Icc (-α) α) →
      ∃ T : ℝ, 0 ≤ T ∧
        T ≤ Real.pi / (κ * winfreeUnimodal α - ‖ν‖) ∧
        ((∀ i : Fin N, θ₀ i ∈ Set.Ioo (-αInf) αInf) → T = 0) ∧
        (∀ t ≥ T, ∀ i : Fin N, θ t i ∈ Set.Ioo (-αInf) αInf) := by
    intro θ₀ θ hθ hinit_Icc
    have hinit_norm : ‖θ₀‖ ≤ α := (hnorm_le_iff_Icc hα_pos.le θ₀).mpr hinit_Icc
    have hcont_at : ContinuousAt winfreeUnimodal αInf := continuous_winfreeUnimodal.continuousAt
    have hmid_lt : (winfreeUnimodal α + ‖ν‖ / κ) / 2 < winfreeUnimodal αInf := by
      rw [hα_eq]; linarith
    obtain ⟨δ_u, hδu_pos, hδu_gt⟩ := Metric.eventually_nhds_iff.mp
      (hcont_at.eventually (Ioi_mem_nhds hmid_lt))
    by_cases halready : ∀ i : Fin N, θ₀ i ∈ Set.Ioo (-αInf) αInf
    · have h0_lt : ‖θ₀‖ < αInf := (hnorm_lt_iff_Ioo hαInf.1 θ₀).mpr halready
      let B₁ : ℝ := max (‖θ₀‖) (αInf - min (αInf / 2) (δ_u / 2))
      have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (by
        have : min (αInf / 2) (δ_u / 2) ≤ αInf / 2 := min_le_left _ _
        linarith [hαInf.1]) (le_max_right _ _)
      have hB₁_lt : B₁ < αInf := max_lt h0_lt (by
        have : 0 < min (αInf / 2) (δ_u / 2) := lt_min (half_pos hαInf.1) (half_pos hδu_pos)
        linarith)
      have hB₁_dist : dist B₁ αInf < δ_u := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hB₁_lt), neg_sub]
        have : αInf - min (αInf / 2) (δ_u / 2) ≤ B₁ := le_max_right _ _
        have : min (αInf / 2) (δ_u / 2) ≤ δ_u / 2 := min_le_right _ _
        linarith
      refine ⟨0, le_rfl, by positivity, fun _ ↦ rfl, fun t ht ↦ ?_⟩
      have hB₁_uni : ‖ν‖ / κ < winfreeUnimodal B₁ := by
        have h1 := hδu_gt hB₁_dist; linarith
      have hnorm_t : ‖θ t‖ ≤ B₁ :=
        firstOrder_norm_le_of_winfreeUnimodal_gt hN hκ hθ hB₁_pos (hB₁_lt.trans hαInf_lt_pi)
          hB₁_uni (le_max_left _ _) t ht
      exact (hnorm_lt_iff_Ioo hαInf.1 (θ t)).mp (hnorm_t.trans_lt hB₁_lt)
    · -- General case: `αInf ≤ ‖θ₀‖ ≤ α`
      have h0_ge : αInf ≤ ‖θ₀‖ := by
        by_contra hlt
        push Not at hlt
        exact halready ((hnorm_lt_iff_Ioo hαInf.1 θ₀).mp hlt)
      have hgap_pi : 0 < Real.pi - (α - αInf) := by linarith [hα.2, hαInf.1]
      have hgap_half : 0 < (Real.pi - (α - αInf)) / 2 := half_pos hgap_pi
      let margin : ℝ := min (min (αInf / 2) (δ_u / 2)) ((Real.pi - (α - αInf)) / 2)
      have hmargin_pos : 0 < margin := by
        have h1 : 0 < αInf / 2 := half_pos hαInf.1
        have h2 : 0 < δ_u / 2 := half_pos hδu_pos
        exact lt_min (lt_min h1 h2) hgap_half
      let B_tgt : ℝ := αInf - margin
      have hBtgt_pos : 0 < B_tgt := by
        have : margin ≤ αInf / 2 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp [B_tgt]; linarith [hαInf.1]
      have hBtgt_lt : B_tgt < αInf := by dsimp [B_tgt]; linarith
      have hBtgt_dist : dist B_tgt αInf < δ_u := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hBtgt_lt), neg_sub]
        have : margin ≤ δ_u / 2 := (min_le_left _ _).trans (min_le_right _ _)
        dsimp [B_tgt]; linarith
      have hBtgt_mid : (winfreeUnimodal α + ‖ν‖ / κ) / 2 < winfreeUnimodal B_tgt :=
        hδu_gt hBtgt_dist
      have hBtgt_uni : ‖ν‖ / κ < winfreeUnimodal B_tgt := by linarith
      have hα_sub_Btgt : α - B_tgt < Real.pi := by
        have : margin ≤ (Real.pi - (α - αInf)) / 2 := min_le_right _ _
        dsimp [B_tgt] at *; linarith
      let T : ℝ := (α - B_tgt) / (κ * winfreeUnimodal α - ‖ν‖)
      have hT_pos : 0 < T := div_pos (by linarith [hα.1, hαInf.2]) hδ_pos
      have hT_le_pi : T ≤ Real.pi / (κ * winfreeUnimodal α - ‖ν‖) :=
        div_le_div_of_nonneg_right hα_sub_Btgt.le hδ_pos.le
      -- Show `‖θ T‖ < αInf` using a linear barrier up to entrance time `T_enter < T`
      have hnorm_T_lt : ‖θ T‖ < αInf := by
        by_contra hge_inf
        push Not at hge_inf
        have hgt : B_tgt < ‖θ T‖ := hBtgt_lt.trans_le hge_inf
        let δ_rate : ℝ := κ * winfreeUnimodal α - ‖ν‖
        let ε_rate : ℝ :=
          min (δ_rate / 2) (δ_rate * (αInf - B_tgt) / (2 * (α - B_tgt) + 1))
        have hε_rate_pos : 0 < ε_rate := by
          have : 0 < αInf - B_tgt := sub_pos.mpr hBtgt_lt
          have : 0 < α - B_tgt := by linarith [hα.1, hαInf.2]
          positivity
        have hε_rate_lt : ε_rate < δ_rate :=
          (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        have hcont_α : ContinuousAt winfreeUnimodal α := continuous_winfreeUnimodal.continuousAt
        obtain ⟨δ_α, hδα_pos, hδα_gt⟩ := Metric.eventually_nhds_iff.mp
          (hcont_α.eventually (Ioi_mem_nhds
            (show winfreeUnimodal α - ε_rate / (2 * κ) < winfreeUnimodal α by
              have : 0 < ε_rate / (2 * κ) := by positivity
              linarith)))
        let δ_pad : ℝ := min (min (δ_α / 2) ((Real.pi - α) / 2)) (ε_rate * T / 2)
        have hδpad_pos : 0 < δ_pad := by
          have : 0 < Real.pi - α := sub_pos.mpr hα.2
          positivity
        let ψ : ℝ → ℝ := fun u ↦ α + δ_pad - (δ_rate - ε_rate) * u
        have hT_eq : δ_rate * T = α - B_tgt := mul_div_cancel₀ _ hδ_pos.ne'
        have hψT_lt_inf : ψ T < αInf := by
          have hpad_le : δ_pad ≤ ε_rate * T / 2 := min_le_right _ _
          have hden_pos : 0 < 2 * (α - B_tgt) + 1 := by linarith [hα.1, hαInf.2]
          have h3 : ε_rate * T ≤ δ_rate * (αInf - B_tgt) / (2 * (α - B_tgt) + 1) * T :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hT_pos.le
          have h5 : δ_rate * (αInf - B_tgt) / (2 * (α - B_tgt) + 1) * T =
              ((α - B_tgt) / (2 * (α - B_tgt) + 1)) * (αInf - B_tgt) := by
            calc δ_rate * (αInf - B_tgt) / (2 * (α - B_tgt) + 1) * T
                = (δ_rate * T) * (αInf - B_tgt) / (2 * (α - B_tgt) + 1) := by ring
              _ = ((α - B_tgt) / (2 * (α - B_tgt) + 1)) * (αInf - B_tgt) := by
                  rw [hT_eq]; ring
          have hfrac_lt : (3 / 2 : ℝ) * ((α - B_tgt) / (2 * (α - B_tgt) + 1)) < 1 := by
            have h1 : (3 / 2 : ℝ) * ((α - B_tgt) / (2 * (α - B_tgt) + 1)) =
                (3 * (α - B_tgt)) / (2 * (2 * (α - B_tgt) + 1)) := by field_simp
            rw [h1, div_lt_one (by positivity)]
            linarith [hα.1, hαInf.2]
          have : 0 < αInf - B_tgt := sub_pos.mpr hBtgt_lt
          dsimp [ψ, B_tgt] at *
          rw [sub_mul, hT_eq]
          nlinarith
        have hrate_diff_pos : 0 < δ_rate - ε_rate := sub_pos.mpr hε_rate_lt
        let T_enter : ℝ := (α + δ_pad - αInf) / (δ_rate - ε_rate)
        have hTenter_pos : 0 < T_enter := div_pos (by linarith [hα.1, hαInf.2]) hrate_diff_pos
        have hTenter_eq : (δ_rate - ε_rate) * T_enter = α + δ_pad - αInf :=
          mul_div_cancel₀ _ hrate_diff_pos.ne'
        have hψ_Tenter : ψ T_enter = αInf := by
          dsimp [ψ]; rw [hTenter_eq]; ring
        have hTenter_lt_T : T_enter < T := by
          have h1 : (δ_rate - ε_rate) * T_enter < (δ_rate - ε_rate) * T := by
            dsimp [ψ] at hψT_lt_inf
            linarith [hTenter_eq]
          exact lt_of_mul_lt_mul_left h1 hrate_diff_pos.le
        have hψ_anti : ∀ {a b : ℝ}, a ≤ b → ψ b ≤ ψ a := fun {a b} hab ↦ by
          dsimp [ψ]
          linarith [mul_le_mul_of_nonneg_left hab hrate_diff_pos.le]
        have hψ_zero : ψ 0 = α + δ_pad := by simp [ψ]
        have hbar := firstOrder_box_barrier_crossing hN hκ hθ (ψ := ψ)
          (dψ := -(δ_rate - ε_rate)) (T_end := T_enter)
          (fun u hu ↦ hαInf.1.trans_le (hψ_Tenter ▸ hψ_anti hu.2))
          (fun u hu ↦ by
            have h1 : ψ u ≤ α + δ_pad := hψ_zero ▸ hψ_anti hu.1
            have h2 : δ_pad ≤ (Real.pi - α) / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith)
          (fun u ↦ by
            have hd0 := (hasDerivAt_const u (α + δ_pad)).sub
              ((hasDerivAt_id u).const_mul (δ_rate - ε_rate))
            have hd_eq : (0 : ℝ) - (δ_rate - ε_rate) * 1 = -(δ_rate - ε_rate) := by ring
            exact hd_eq ▸ hd0)
          (fun u hu ↦ by
            have hψ_ge : αInf ≤ ψ u := hψ_Tenter ▸ hψ_anti hu.2
            have hψ_le : ψ u ≤ α + δ_pad := hψ_zero ▸ hψ_anti hu.1
            have huni_gt : winfreeUnimodal α - ε_rate / (2 * κ) < winfreeUnimodal (ψ u) := by
              rcases le_total (ψ u) α with hle2 | hge2
              · have hmid := winfreeUnimodal_le_of_mem_Icc hα hαInf hα_eq ⟨hψ_ge, hle2⟩
                have : 0 < ε_rate / (2 * κ) := by positivity
                linarith
              · have hdist : dist (ψ u) α < δ_α := by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge2)]
                  have h2 : δ_pad ≤ δ_α / 2 := (min_le_left _ _).trans (min_le_left _ _)
                  linarith
                exact hδα_gt hdist
            have hmul_κ : κ * (winfreeUnimodal α - ε_rate / (2 * κ)) <
                κ * winfreeUnimodal (ψ u) := mul_lt_mul_of_pos_left huni_gt hκ
            have hcancel : κ * (ε_rate / (2 * κ)) = ε_rate / 2 := by
              field_simp [hκ.ne']
            have hsub_κ := mul_sub κ (winfreeUnimodal α) (ε_rate / (2 * κ))
            have h1 : κ * winfreeUnimodal α - ε_rate / 2 < κ * winfreeUnimodal (ψ u) := by
              linarith only [hmul_κ, hcancel, hsub_κ]
            dsimp [δ_rate]
            have h2 : κ * winfreeUnimodal α - ε_rate < κ * winfreeUnimodal (ψ u) := by
              linarith only [h1, hε_rate_pos]
            linarith only [h2])
          (by dsimp [ψ]; linarith) T_enter ⟨hTenter_pos.le, le_rfl⟩
        rw [hψ_Tenter] at hbar
        -- Now `‖θ T_enter‖ < αInf`, so `‖θ t‖ < αInf` for all `t ≥ T_enter`, including `t = T`
        let θ_sh1 : ℝ → Fin N → ℝ := fun s ↦ θ (T_enter + s)
        have hθ_sh1 : IsFirstOrderWinfreeSol ν κ (θ T_enter) θ_sh1 :=
          ⟨by simp [θ_sh1], fun s ↦ by
            have hd_arg : HasDerivAt (fun u : ℝ ↦ T_enter + u) 1 s := by
              simpa using (hasDerivAt_id s).const_add T_enter
            have hd := (hθ.2 (T_enter + s)).hasFDerivAt.comp_hasDerivAt s hd_arg
            convert hd using 1
            · rfl
            · simp [θ_sh1, ContinuousLinearMap.toSpanSingleton_apply]⟩
        let B₁ : ℝ := max (‖θ T_enter‖) (αInf - min (αInf / 2) (δ_u / 2))
        have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (by
          have : min (αInf / 2) (δ_u / 2) ≤ αInf / 2 := min_le_left _ _
          linarith [hαInf.1]) (le_max_right _ _)
        have hB₁_lt : B₁ < αInf := max_lt hbar (by
          have : 0 < min (αInf / 2) (δ_u / 2) := lt_min (half_pos hαInf.1) (half_pos hδu_pos)
          linarith)
        have hB₁_dist : dist B₁ αInf < δ_u := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hB₁_lt), neg_sub]
          have : αInf - min (αInf / 2) (δ_u / 2) ≤ B₁ := le_max_right _ _
          have : min (αInf / 2) (δ_u / 2) ≤ δ_u / 2 := min_le_right _ _
          linarith
        have hB₁_uni : ‖ν‖ / κ < winfreeUnimodal B₁ := by
          have h1 := hδu_gt hB₁_dist; linarith
        have hnorm_T_le_B₁ := firstOrder_norm_le_of_winfreeUnimodal_gt hN hκ hθ_sh1 hB₁_pos
          (hB₁_lt.trans hαInf_lt_pi) hB₁_uni (le_max_left _ _)
          (T - T_enter) (sub_nonneg.mpr hTenter_lt_T.le)
        simp only [θ_sh1, add_sub_cancel] at hnorm_T_le_B₁
        linarith [hnorm_T_le_B₁.trans_lt hB₁_lt]
      -- Persistence for `t ≥ T`
      refine ⟨T, hT_pos.le, hT_le_pi, fun hal ↦ absurd hal halready, fun t ht ↦ ?_⟩
      let θ_sh : ℝ → Fin N → ℝ := fun s ↦ θ (T + s)
      have hθ_sh : IsFirstOrderWinfreeSol ν κ (θ T) θ_sh :=
        ⟨by simp [θ_sh], fun s ↦ by
          have hd_arg : HasDerivAt (fun u : ℝ ↦ T + u) 1 s := by
            simpa using (hasDerivAt_id s).const_add T
          have hd := (hθ.2 (T + s)).hasFDerivAt.comp_hasDerivAt s hd_arg
          convert hd using 1
          · rfl
          · simp [θ_sh, ContinuousLinearMap.toSpanSingleton_apply]⟩
      let B₂ : ℝ := max (‖θ T‖) (αInf - min (αInf / 2) (δ_u / 2))
      have hB₂_pos : 0 < B₂ := lt_of_lt_of_le (by
        have : min (αInf / 2) (δ_u / 2) ≤ αInf / 2 := min_le_left _ _
        linarith [hαInf.1]) (le_max_right _ _)
      have hB₂_lt : B₂ < αInf := max_lt hnorm_T_lt (by
        have : 0 < min (αInf / 2) (δ_u / 2) := lt_min (half_pos hαInf.1) (half_pos hδu_pos)
        linarith)
      have hB₂_dist : dist B₂ αInf < δ_u := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hB₂_lt), neg_sub]
        have : αInf - min (αInf / 2) (δ_u / 2) ≤ B₂ := le_max_right _ _
        have : min (αInf / 2) (δ_u / 2) ≤ δ_u / 2 := min_le_right _ _
        linarith
      have hB₂_uni : ‖ν‖ / κ < winfreeUnimodal B₂ := by
        have h1 := hδu_gt hB₂_dist; linarith
      have hnorm_sh := firstOrder_norm_le_of_winfreeUnimodal_gt hN hκ hθ_sh hB₂_pos
        (hB₂_lt.trans hαInf_lt_pi) hB₂_uni (le_max_left _ _) (t - T) (sub_nonneg.mpr ht)
      simp only [θ_sh, add_sub_cancel] at hnorm_sh
      exact (hnorm_lt_iff_Ioo hαInf.1 (θ t)).mp (hnorm_sh.trans_lt hB₂_lt)
  -- Deduce Part 1 (existence & uniqueness of equilibrium) and Part 3 (`l¹` contraction)
  have heq_in_Ioo : ∀ θInf : Fin N → ℝ,
      (∀ i : Fin N, θInf i ∈ Set.Icc (-α) α) →
      (∀ i : Fin N, winfreeField ν κ θInf i = 0) →
      ∀ i : Fin N, θInf i ∈ Set.Ioo (-αInf) αInf := by
    intro θInf hIcc hF
    let θ_const : ℝ → Fin N → ℝ := fun _ ↦ θInf
    have hsol_c : IsFirstOrderWinfreeSol ν κ θInf θ_const :=
      ⟨rfl, fun t ↦ by
        have hd : HasDerivAt θ_const 0 t := hasDerivAt_const t θInf
        have hF0 : winfreeField ν κ θInf = 0 := funext hF
        simpa [θ_const, hF0] using hd⟩
    obtain ⟨T₁, _, _, _, hT₁⟩ := hpart23 hsol_c hIcc
    exact hT₁ T₁ le_rfl
  have hex_uniq : ∃! θInf : Fin N → ℝ,
      (∀ i : Fin N, θInf i ∈ Set.Icc (-α) α) ∧
      (∀ i : Fin N, winfreeField ν κ θInf i = 0) := by
    -- Reference solution starting at `0` converges to an equilibrium `θInf`
    let θ₀_ref : Fin N → ℝ := fun _ ↦ 0
    let θ_ref := firstOrderWinfreeSol ν hκ.le θ₀_ref
    have hsol_ref : IsFirstOrderWinfreeSol ν κ θ₀_ref θ_ref :=
      isFirstOrderWinfreeSol_firstOrderWinfreeSol ν hκ.le θ₀_ref
    have hinit_ref_Ioo : ∀ i : Fin N, θ₀_ref i ∈ Set.Ioo (-αInf) αInf := fun _ ↦ by
      dsimp [θ₀_ref]; exact ⟨by linarith [hαInf.1], hαInf.1⟩
    obtain ⟨T_r, _, _, hTr_0, hTr_all⟩ :=
      hpart23 hsol_ref fun i ↦ ⟨by linarith [hα_pos], hα_pos.le⟩
    rw [hTr_0 hinit_ref_Ioo] at hTr_all
    have href_box : ∀ t ≥ 0, ‖θ_ref t‖ ≤ αInf := fun t ht ↦
      (hnorm_le_iff_Icc hαInf.1.le _).mpr fun i ↦
        ⟨(hTr_all t ht i).1.le, (hTr_all t ht i).2.le⟩
    have hN_αInf_nn : 0 ≤ (N : ℝ) * (2 * αInf) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hαInf.1])
    have hshift_dist : ∀ (t h : ℝ), 0 ≤ t → 0 ≤ h →
        ‖θ_ref (h + t) - θ_ref t‖ ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * t) := by
      intro t h ht hh
      let θ_sh : ℝ → Fin N → ℝ := fun s ↦ θ_ref (h + s)
      have hsol_sh : IsFirstOrderWinfreeSol ν κ (θ_ref h) θ_sh :=
        ⟨by simp [θ_sh], fun s ↦ by
          have hd_arg : HasDerivAt (fun u : ℝ ↦ h + u) 1 s := by
            simpa using (hasDerivAt_id s).const_add h
          have hd := (hsol_ref.2 (h + s)).hasFDerivAt.comp_hasDerivAt s hd_arg
          convert hd using 1
          · rfl
          · simp [θ_sh, ContinuousLinearMap.toSpanSingleton_apply]⟩
      have hcontr := firstOrder_l1_contraction_on_box hN hκ hαInf hsol_sh hsol_ref ht
        (fun s hs ↦ href_box (h + s) (by linarith [hs.1]))
        (fun s hs ↦ href_box s hs.1)
      have hinit_sum : ∑ i : Fin N, |θ_sh 0 i - θ_ref 0 i| ≤ (N : ℝ) * (2 * αInf) := by
        calc ∑ i : Fin N, |θ_sh 0 i - θ_ref 0 i|
            ≤ ∑ _i : Fin N, 2 * αInf := Finset.sum_le_sum fun i _ ↦ by
              have h1 : |θ_sh 0 i| ≤ αInf := by
                simpa [Real.norm_eq_abs, θ_sh] using
                  (norm_le_pi_norm (θ_ref h) i).trans (href_box h hh)
              have h2 : |θ_ref 0 i| ≤ αInf := by
                simpa [Real.norm_eq_abs] using
                  (norm_le_pi_norm (θ_ref 0) i).trans (href_box 0 le_rfl)
              linarith [abs_sub (θ_sh 0 i) (θ_ref 0 i)]
          _ = (N : ℝ) * (2 * αInf) := by simp
      have hnorm_le_sum : ‖θ_ref (h + t) - θ_ref t‖ ≤ ∑ i : Fin N, |θ_sh t i - θ_ref t i| := by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun j : Fin N ↦ |θ_sh t j - θ_ref t j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have hcontr' : ∑ i : Fin N, |θ_sh t i - θ_ref t i| ≤
          (∑ i : Fin N, |θ_sh 0 i - θ_ref 0 i|) * Real.exp (-lam * t) := by
        dsimp [lam]
        convert hcontr using 3
        ring
      calc ‖θ_ref (h + t) - θ_ref t‖
          ≤ ∑ i : Fin N, |θ_sh t i - θ_ref t i| := hnorm_le_sum
        _ ≤ (∑ i : Fin N, |θ_sh 0 i - θ_ref 0 i|) * Real.exp (-lam * t) := hcontr'
        _ ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * t) :=
            mul_le_mul_of_nonneg_right hinit_sum (Real.exp_pos _).le
    -- Sequence `n ↦ θ_ref n` is Cauchy in `Fin N → ℝ`
    have hcauchy : CauchySeq (fun n : ℕ ↦ θ_ref (n : ℝ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim_exp : Tendsto (fun n : ℕ ↦ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (n : ℝ)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -lam * (n : ℝ)) atTop atBot :=
          tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((N : ℝ) * (2 * αInf))
      obtain ⟨K, hK⟩ := (hlim_exp.eventually (Iio_mem_nhds hε)).exists
      refine ⟨K, fun m hm n hn ↦ ?_⟩
      rcases le_total m n with hmn | hnm
      · rw [dist_comm, dist_eq_norm]
        have heq : (n : ℝ) = ((n - m : ℕ) : ℝ) + (m : ℝ) := by
          rw [Nat.cast_sub hmn]; ring
        rw [heq]
        calc ‖θ_ref (((n - m : ℕ) : ℝ) + (m : ℝ)) - θ_ref (m : ℝ)‖
            ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (m : ℝ)) :=
              hshift_dist (m : ℝ) ((n - m : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (K : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN_αInf_nn
              have : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
              nlinarith
          _ < ε := hK
      · rw [dist_eq_norm]
        have heq : (m : ℝ) = ((m - n : ℕ) : ℝ) + (n : ℝ) := by
          rw [Nat.cast_sub hnm]; ring
        rw [heq]
        calc ‖θ_ref (((m - n : ℕ) : ℝ) + (n : ℝ)) - θ_ref (n : ℝ)‖
            ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (n : ℝ)) :=
              hshift_dist (n : ℝ) ((m - n : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (K : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN_αInf_nn
              have : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              nlinarith
          _ < ε := hK
    obtain ⟨θInf, hθInf_nat⟩ := cauchySeq_tendsto_of_complete hcauchy
    have href_lim : Tendsto θ_ref atTop (𝓝 θInf) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hθInf_nat (ε / 2) (half_pos hε)
      have hlim_exp : Tendsto (fun n : ℕ ↦ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (n : ℝ)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -lam * (n : ℝ)) atTop atBot :=
          tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((N : ℝ) * (2 * αInf))
      obtain ⟨K₂, hK₂⟩ := (hlim_exp.eventually (Iio_mem_nhds (half_pos hε))).exists
      let K : ℕ := max K₁ K₂
      refine ⟨(K : ℝ), fun t ht ↦ ?_⟩
      let n : ℕ := Nat.floor t
      have hn_ge_K : K ≤ n := Nat.le_floor ht
      have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le ((Nat.cast_nonneg K).trans ht)
      have h1 : dist (θ_ref t) (θ_ref (n : ℝ)) < ε / 2 := by
        rw [dist_eq_norm]
        have heq : t = (t - (n : ℝ)) + (n : ℝ) := by ring
        rw [heq]
        calc ‖θ_ref ((t - (n : ℝ)) + (n : ℝ)) - θ_ref (n : ℝ)‖
            ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (n : ℝ)) :=
              hshift_dist (n : ℝ) (t - (n : ℝ)) (Nat.cast_nonneg _) (sub_nonneg.mpr hn_le_t)
          _ ≤ ((N : ℝ) * (2 * αInf)) * Real.exp (-lam * (K₂ : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN_αInf_nn
              have : (K₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right K₁ K₂).trans hn_ge_K)
              nlinarith
          _ < ε / 2 := hK₂
      have h2 : dist (θ_ref (n : ℝ)) θInf < ε / 2 :=
        hK₁ n ((le_max_left K₁ K₂).trans hn_ge_K)
      linarith [dist_triangle (θ_ref t) (θ_ref (n : ℝ)) θInf]
    have hθInf_box : ‖θInf‖ ≤ αInf :=
      le_of_tendsto href_lim.norm (eventually_atTop.mpr ⟨0, fun t ht ↦ href_box t ht⟩)
    have hθInf_Icc : ∀ i : Fin N, θInf i ∈ Set.Icc (-α) α := fun i ↦ by
      have h1 : |θInf i| ≤ ‖θInf‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm θInf i
      have hi : |θInf i| ≤ αInf := h1.trans hθInf_box
      have h2 := abs_le.mp hi
      exact ⟨by linarith [hαInf.2, hα.1], by linarith [hαInf.2, hα.1]⟩
    have hθInf_F : ∀ i : Fin N, winfreeField ν κ θInf i = 0 := by
      intro i
      have hcont_F : Continuous (fun y : Fin N → ℝ ↦ winfreeField ν κ y i) := by
        simp only [winfreeField_apply, orderParam_def]; fun_prop
      have hF_lim : Tendsto (fun t ↦ winfreeField ν κ (θ_ref t) i) atTop
          (𝓝 (winfreeField ν κ θInf i)) :=
        (hcont_F.tendsto θInf).comp href_lim
      have hint_lim : Tendsto
          (fun n : ℕ ↦ ∫ s in (n : ℝ)..((n : ℝ) + 1), winfreeField ν κ (θ_ref s) i)
          atTop (𝓝 (winfreeField ν κ θInf i)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨T_f, hTf⟩ := Metric.tendsto_atTop.mp hF_lim (ε / 2) (half_pos hε)
        obtain ⟨K, hK⟩ := exists_nat_ge T_f
        refine ⟨K, fun n hn ↦ ?_⟩
        have h_eq_c : winfreeField ν κ θInf i =
            ∫ _s in (n : ℝ)..((n : ℝ) + 1), winfreeField ν κ θInf i := by
          simp
        rw [h_eq_c, Real.dist_eq, ← intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by
            have hθc : Continuous θ_ref :=
              Differentiable.continuous fun s ↦ (hsol_ref.2 s).differentiableAt
            exact hcont_F.comp hθc) _ _)
          intervalIntegrable_const]
        calc |∫ s in (n : ℝ)..((n : ℝ) + 1),
                (winfreeField ν κ (θ_ref s) i - winfreeField ν κ θInf i)|
            ≤ ∫ s in (n : ℝ)..((n : ℝ) + 1),
                |winfreeField ν κ (θ_ref s) i - winfreeField ν κ θInf i| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
          _ ≤ ∫ _s in (n : ℝ)..((n : ℝ) + 1), (ε / 2) := by
              refine intervalIntegral.integral_mono_on (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
                (Continuous.intervalIntegrable (by
                  have hθc : Continuous θ_ref :=
                    Differentiable.continuous fun s ↦ (hsol_ref.2 s).differentiableAt
                  exact ((hcont_F.comp hθc).sub continuous_const).abs) _ _)
                intervalIntegrable_const fun s hs ↦ ?_
              have hs_ge : T_f ≤ s := hK.trans ((Nat.cast_le.mpr hn).trans hs.1)
              have hd := hTf s hs_ge
              rw [Real.dist_eq] at hd
              exact hd.le
          _ = ε / 2 := by simp
          _ < ε := half_lt_self hε
      have hdiff_lim : Tendsto (fun n : ℕ ↦ θ_ref ((n : ℝ) + 1) i - θ_ref (n : ℝ) i)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ θ_ref ((n : ℝ) + 1) i) atTop (𝓝 (θInf i)) :=
          ((continuous_apply i).tendsto θInf).comp
            (href_lim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have h2 : Tendsto (fun n : ℕ ↦ θ_ref (n : ℝ) i) atTop (𝓝 (θInf i)) :=
          ((continuous_apply i).tendsto θInf).comp hθInf_nat
        simpa using h1.sub h2
      have hftc_eq : ∀ n : ℕ, θ_ref ((n : ℝ) + 1) i - θ_ref (n : ℝ) i =
          ∫ s in (n : ℝ)..((n : ℝ) + 1), winfreeField ν κ (θ_ref s) i := fun n ↦
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
              |>.comp_hasDerivAt s (hsol_ref.2 s))
          (Continuous.intervalIntegrable (by
            have hθc : Continuous θ_ref :=
              Differentiable.continuous fun s ↦ (hsol_ref.2 s).differentiableAt
            exact hcont_F.comp hθc) _ _)).symm
      rw [funext hftc_eq] at hdiff_lim
      exact tendsto_nhds_unique hint_lim hdiff_lim
    refine ⟨θInf, ⟨hθInf_Icc, hθInf_F⟩, fun y ⟨hy_Icc, hy_F⟩ ↦ ?_⟩
    have hy_Ioo := heq_in_Ioo y hy_Icc hy_F
    have hy_box : ‖y‖ ≤ αInf :=
      (hnorm_le_iff_Icc hαInf.1.le y).mpr fun i ↦ ⟨(hy_Ioo i).1.le, (hy_Ioo i).2.le⟩
    exact eq_of_equilibrium_in_box hN hκ hαInf hy_box hθInf_box hy_F hθInf_F
  refine ⟨hex_uniq, heq_in_Ioo, fun {θ₀} {θ} hθ hinit_Icc ↦ ?_⟩
  obtain ⟨T, hT_nn, hT_le, hT_zero, hT_in⟩ := hpart23 hθ hinit_Icc
  refine ⟨T, hT_nn, hT_le, hT_zero, hT_in, fun θInf hInf_Icc hInf_F t ht ↦ ?_⟩
  have hInf_Ioo := heq_in_Ioo θInf hInf_Icc hInf_F
  have hInf_box : ‖θInf‖ ≤ αInf :=
    (hnorm_le_iff_Icc hαInf.1.le θInf).mpr fun i ↦ ⟨(hInf_Ioo i).1.le, (hInf_Ioo i).2.le⟩
  let θInf_c : ℝ → Fin N → ℝ := fun _ ↦ θInf
  have hθInf_sol : IsFirstOrderWinfreeSol ν κ θInf θInf_c :=
    ⟨rfl, fun s ↦ by
      have hF0 : winfreeField ν κ θInf = 0 := funext hInf_F
      simpa [θInf_c, hF0] using hasDerivAt_const s θInf⟩
  exact firstOrder_l1_contraction_on_box hN hκ hαInf hθ hθInf_sol ht
    (fun s hs ↦ (hnorm_le_iff_Icc hαInf.1.le _).mpr fun i ↦
      ⟨(hT_in s hs.1 i).1.le, (hT_in s hs.1 i).2.le⟩)
    (fun _ _ ↦ hInf_box)


end

end Papers.arxiv_2605_01695
