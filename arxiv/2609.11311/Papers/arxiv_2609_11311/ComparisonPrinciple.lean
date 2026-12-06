/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.Defs
public import Papers.arxiv_2609_11311.ViscosityOperators

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Parabolic Comparison Principle for the Nonlocal Evolutionary Infinity Laplacian

Formalization of Proposition 2.9 of Fejne (`arXiv:2609.11311`),
establishing the comparison principle for bounded viscosity subsolutions and supersolutions of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ on a bounded open set
$\Omega \subset \mathbb{R}^n \times \mathbb{R}$ when $0 < \alpha < 1$, together with reusable
patching, difference-quotient, and spatial-infinity helper lemmas.

## Main declarations

* `comparisonPrinciple`: Proposition 2.9, parabolic comparison principle.
* `isViscositySubsol_of_local_dom`: local domination criterion for viscosity subsolutions.
* `bdd_diffQuot_of_subsol_touch`: finiteness of nonlocal difference quotients at a touching point.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_11311

section Helpers

variable {n : ℕ}

/-- Existence of a unit vector in $\mathbb{R}^n$ when $n > 0$. -/
theorem exists_unit_vec (hn : 0 < n) : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 := by
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.1 hn
  exact ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩

/-- Nonemptiness of $\{y \in \mathbb{R}^n \mid y \ne x\}$ when $n > 0$. -/
theorem nonempty_ne_point (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ({y : EuclideanSpace ℝ (Fin n) | y ≠ x}).Nonempty := by
  obtain ⟨e, he⟩ := exists_unit_vec hn
  refine ⟨x + e, fun h ↦ ?_⟩
  have h0 := congr_arg norm (sub_eq_zero.2 h)
  rw [add_sub_cancel_left, he, norm_zero] at h0
  exact one_ne_zero h0

/-- In dimension $n = 0$, the nonlocal infinity Laplacian vanishes identically. -/
theorem nonlocalInfLap_zero_dim (α : ℝ) (w : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) (t : ℝ) : nonlocalInfLap α w x t = 0 := by
  have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x} = ∅ := by
    ext y; simp [Subsingleton.elim y x]
  simp [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def, hemp]

/-- Closure of a neighborhood cylinder $Q_r(x_0, t_0)$. -/
theorem closure_nbhdCyl_eq (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    closure (nbhdCyl x₀ t₀ r) = Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - r) (t₀ + r) := by
  rw [nbhdCyl_def, closure_prod_eq, closure_ball x₀ hr.ne', closure_Ioo (by linarith)]

/-- Compactness of the closure of a neighborhood cylinder $Q_r(x_0, t_0)$. -/
theorem isCompact_closure_nbhdCyl (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ}
    (hr : 0 < r) : IsCompact (closure (nbhdCyl x₀ t₀ r)) := by
  rw [closure_nbhdCyl_eq x₀ t₀ hr]
  exact (isCompact_closedBall x₀ r).prod isCompact_Icc

/-- Openness of $Q_r(x_0, t_0)$. -/
theorem isOpen_nbhdCyl (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ) :
    IsOpen (nbhdCyl x₀ t₀ r) :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- Center membership $(x_0, t_0) \in Q_r(x_0, t_0)$ for $r > 0$. -/
theorem mem_nbhdCyl_self (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    (x₀, t₀) ∈ nbhdCyl x₀ t₀ r :=
  ⟨Metric.mem_ball_self hr, ⟨by linarith, by linarith⟩⟩

/-- Monotonicity of neighborhood cylinders in the radius. -/
theorem nbhdCyl_subset_nbhdCyl {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r₁ r₂ : ℝ}
    (h : r₁ ≤ r₂) : nbhdCyl x₀ t₀ r₁ ⊆ nbhdCyl x₀ t₀ r₂ :=
  Set.prod_mono (Metric.ball_subset_ball h) (Set.Ioo_subset_Ioo (by linarith) (by linarith))

/-- Existence of a compact closed cylinder inside an open product neighborhood. -/
theorem exists_closed_nbhdCyl_subset {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hxI : (x₀, t₀) ∈ N ×ˢ I) :
    ∃ r > 0, Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - r) (t₀ + r) ⊆ N ×ˢ I := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hN x₀ hxI.1
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hI t₀ hxI.2
  refine ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂), fun ⟨y, s⟩ ⟨hy, hs⟩ ↦ ⟨hball₁ ?_, hball₂ ?_⟩⟩
  · rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith [min_le_left r₁ r₂]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hmin : min r₁ r₂ / 2 < r₂ := by linarith [min_le_right r₁ r₂]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Existence of a compact closed cylinder inside an open space-time set. -/
theorem exists_closed_nbhdCyl_subset_open {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀ : p₀ ∈ Ω) :
    ∃ r > 0, Metric.closedBall p₀.1 r ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r) ⊆ Ω := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hopen p₀ hp₀
  refine ⟨r₀ / 2, half_pos hr₀, fun ⟨y, s⟩ ⟨hy, hs⟩ ↦ hball ?_⟩
  rw [Metric.mem_closedBall] at hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
  exact ⟨by linarith, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- Congruence of `UpperSemicontinuousOn` under pointwise equality on `s`. -/
theorem upperSemicontinuousOn_congr {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {s : Set X} (hf : UpperSemicontinuousOn f s) (heq : ∀ x ∈ s, g x = f x) :
    UpperSemicontinuousOn g s := by
  intro x hx y hy
  dsimp only at hy ⊢
  rw [heq x hx] at hy
  exact (Filter.eventually_congr (eventually_nhdsWithin_of_forall fun z hz ↦ by rw [heq z hz])).2
    (hf x hx y hy)

/-- Congruence of `LowerSemicontinuousOn` under pointwise equality on `s`. -/
theorem lowerSemicontinuousOn_congr {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {s : Set X} (hf : LowerSemicontinuousOn f s) (heq : ∀ x ∈ s, g x = f x) :
    LowerSemicontinuousOn g s := by
  intro x hx y hy
  dsimp only at hy ⊢
  rw [heq x hx] at hy
  exact (Filter.eventually_congr (eventually_nhdsWithin_of_forall fun z hz ↦ by rw [heq z hz])).2
    (hf x hx y hy)

/-- Time differentiability of a $C^1$ function on an open product neighborhood. -/
theorem differentiableAt_snd_of_contDiffOn {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hI : IsOpen I) {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ N ×ˢ I) :
    DifferentiableAt ℝ (fun s ↦ φ (x, s)) t :=
  ((hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs ↦ ⟨hxt.1, hs⟩).differentiableOn
    one_ne_zero t hxt.2).differentiableAt (hI.mem_nhds hxt.2)

/-- Joint continuity of $\partial_t \varphi$ on an open product neighborhood for
$\varphi \in C^1$. -/
theorem continuousOn_deriv_snd_of_contDiffOn {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) :
    ContinuousOn (fun p ↦ deriv (fun t ↦ φ (p.1, t)) p.2) (N ×ˢ I) := by
  have hNI : IsOpen (N ×ˢ I) := hN.prod hI
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
  refine ContinuousOn.congr
    (ev.continuous.comp_continuousOn (hφ.continuousOn_fderiv_of_isOpen hNI le_rfl)) fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ φ p :=
    (hφ.differentiableOn one_ne_zero p hp).differentiableAt (hNI.mem_nhds hp)
  have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv

/-- Boundedness of nonlocal difference quotients for a patched test function on $Q_r(x_0, t_0)$
without assuming $\varphi(x_0, t_0) = w(x_0, t_0)$. -/
theorem bdd_diffQuot_patchTestFun_any {α T₀ T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hgrowth : HasSubAlphaGrowth α T₀ T w)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ} (hr : 0 < r) (ht₀ : t₀ ∈ Set.Icc T₀ T)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (closure (nbhdCyl x₀ t₀ r))) :
    BddAbove ((fun y ↦ (patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (y, t₀) -
      patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (x₀, t₀)) /
      ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) ∧
    BddBelow ((fun y ↦ (patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (y, t₀) -
      patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (x₀, t₀)) /
      ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
  let R_in := Metric.ball x₀ r
  let I_in := Set.Ioo (t₀ - r) (t₀ + r)
  have hp₀_in : (x₀, t₀) ∈ R_in ×ˢ I_in := mem_nbhdCyl_self x₀ t₀ hr
  obtain ⟨L₀, hev_lip⟩ := ((((hφ.mono subset_closure).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy ↦ ⟨hy, hp₀_in.2⟩).differentiableOn
    one_ne_zero x₀ hp₀_in.1).differentiableAt
    (Metric.isOpen_ball.mem_nhds hp₀_in.1)).hasFDerivAt.isBigO_sub.bound
  let L := max L₀ 1
  obtain ⟨r_lip, hr_lip, hball_lip⟩ := Metric.eventually_nhds_iff.1 hev_lip
  let ρ := min (min r r_lip) 1
  have hρ : 0 < ρ := lt_min (lt_min hr hr_lip) zero_lt_one
  obtain ⟨Mout, hMout⟩ := bdd_diffQuot_outside_ball hα0 hgrowth x₀ ht₀ (r := ρ) hρ
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_closure_nbhdCyl x₀ t₀ hr).exists_bound_of_continuousOn hφ.continuousOn
  have hMφ0 : 0 ≤ Mφ :=
    (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hMφ (x₀, t₀) (subset_closure hp₀_in))
  let B := max (max (L * ρ ^ (1 - α)) (2 * Mφ / ρ ^ α))
    (Mout + |w (x₀, t₀) - φ (x₀, t₀)| / ρ ^ α)
  have hB : ∀ y ≠ x₀, |(patchTestFun w R_in I_in φ (y, t₀) -
      patchTestFun w R_in I_in φ (x₀, t₀)) / ‖x₀ - y‖ ^ α| ≤ B := by
    intro y hy
    have hxy_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α), patchTestFun_of_mem hp₀_in]
    by_cases hyρ : ‖x₀ - y‖ < ρ
    · have hyR : y ∈ R_in := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact lt_of_lt_of_le hyρ ((min_le_left _ _).trans (min_le_left _ _))
      rw [patchTestFun_of_mem ⟨hyR, hp₀_in.2⟩]
      have hy_lip : dist y x₀ < r_lip := by
        rw [dist_eq_norm, norm_sub_rev]
        exact lt_of_lt_of_le hyρ ((min_le_left _ _).trans (min_le_right _ _))
      have h1 : |φ (y, t₀) - φ (x₀, t₀)| ≤ L₀ * ‖x₀ - y‖ := by
        simpa [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] using hball_lip hy_lip
      have hlip : |φ (y, t₀) - φ (x₀, t₀)| ≤ L * ‖x₀ - y‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left L₀ 1) (norm_nonneg _))
      calc |φ (y, t₀) - φ (x₀, t₀)| / ‖x₀ - y‖ ^ α
          ≤ (L * ‖x₀ - y‖) / ‖x₀ - y‖ ^ α :=
            div_le_div_of_nonneg_right hlip (Real.rpow_nonneg hxy_pos.le α)
        _ = L * ‖x₀ - y‖ ^ (1 - α) := by rw [Real.rpow_sub hxy_pos, Real.rpow_one]; ring
        _ ≤ L * ρ ^ (1 - α) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hxy_pos.le hyρ.le (sub_nonneg.2 hα1)) (by positivity)
        _ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    · push Not at hyρ
      by_cases hyR : y ∈ R_in
      · rw [patchTestFun_of_mem ⟨hyR, hp₀_in.2⟩]
        have hby : |φ (y, t₀)| ≤ Mφ := by
          simpa [Real.norm_eq_abs] using hMφ (y, t₀) (subset_closure ⟨hyR, hp₀_in.2⟩)
        have hbx : |φ (x₀, t₀)| ≤ Mφ := by
          simpa [Real.norm_eq_abs] using hMφ (x₀, t₀) (subset_closure hp₀_in)
        exact (div_le_div₀ (by positivity) (by linarith [abs_sub (φ (y, t₀)) (φ (x₀, t₀))])
          (Real.rpow_pos_of_pos hρ α) (Real.rpow_le_rpow hρ.le hyρ hα0.le)).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · rw [patchTestFun_of_notMem (fun h ↦ hyR h.1)]
        have hnum : |w (y, t₀) - φ (x₀, t₀)| ≤
            |w (y, t₀) - w (x₀, t₀)| + |w (x₀, t₀) - φ (x₀, t₀)| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (w (y, t₀) - w (x₀, t₀)) (w (x₀, t₀) - φ (x₀, t₀))
        have hdiv1 : |w (y, t₀) - w (x₀, t₀)| / ‖x₀ - y‖ ^ α ≤ Mout := by
          simpa [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)] using hMout y hyρ
        have hdiv2 : |w (x₀, t₀) - φ (x₀, t₀)| / ‖x₀ - y‖ ^ α ≤
            |w (x₀, t₀) - φ (x₀, t₀)| / ρ ^ α :=
          div_le_div₀ (abs_nonneg _) le_rfl (Real.rpow_pos_of_pos hρ α)
            (Real.rpow_le_rpow hρ.le hyρ hα0.le)
        calc |w (y, t₀) - φ (x₀, t₀)| / ‖x₀ - y‖ ^ α
            ≤ (|w (y, t₀) - w (x₀, t₀)| + |w (x₀, t₀) - φ (x₀, t₀)|) / ‖x₀ - y‖ ^ α :=
              div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hxy_pos.le α)
          _ = |w (y, t₀) - w (x₀, t₀)| / ‖x₀ - y‖ ^ α +
              |w (x₀, t₀) - φ (x₀, t₀)| / ‖x₀ - y‖ ^ α := by ring
          _ ≤ Mout + |w (x₀, t₀) - φ (x₀, t₀)| / ρ ^ α := add_le_add hdiv1 hdiv2
          _ ≤ B := le_max_right _ _
  exact ⟨⟨B, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hB y hy)).2⟩,
    ⟨-B, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hB y hy)).1⟩⟩

/-- Comparison of $(\mathcal{L}_\infty)^\alpha$ under pointwise ordering at a touching point. -/
theorem nonlocalInfLap_le_of_pointwise_le {α : ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (heq : w₁ (x₀, t₀) = w₂ (x₀, t₀)) (hle : ∀ y, w₁ (y, t₀) ≤ w₂ (y, t₀))
    (hbdd1 : BddBelow ((fun y ↦ (w₁ (y, t₀) - w₁ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}))
    (hbdd2 : BddAbove ((fun y ↦ (w₂ (y, t₀) - w₂ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀})) :
    nonlocalInfLap α w₁ x₀ t₀ ≤ nonlocalInfLap α w₂ x₀ t₀ := by
  by_cases hn : n = 0
  · subst hn; simp [nonlocalInfLap_zero_dim]
  · obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
    have hq : ∀ y, (w₁ (y, t₀) - w₁ (x₀, t₀)) / ‖x₀ - y‖ ^ α ≤
        (w₂ (y, t₀) - w₂ (x₀, t₀)) / ‖x₀ - y‖ ^ α := fun y ↦
      div_le_div_of_nonneg_right (by linarith [hle y]) (Real.rpow_nonneg (norm_nonneg _) α)
    rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
      nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
    refine add_le_add (csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_) (le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_)
    · rintro _ ⟨y, hy, rfl⟩; exact (hq y).trans (le_csSup hbdd2 ⟨y, hy, rfl⟩)
    · rintro _ ⟨y, hy, rfl⟩; exact (csInf_le hbdd1 ⟨y, hy, rfl⟩).trans (hq y)

/-- Comparison of $(\mathcal{L}_\infty)^\alpha$ under an additive difference-quotient bound. -/
theorem nonlocalInfLap_le_of_quot_add_le {α c : ℝ} (hc : 0 ≤ c)
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hq : ∀ y ≠ x₀, (w₁ (y, t₀) - w₁ (x₀, t₀)) / ‖x₀ - y‖ ^ α ≤
      (w₂ (y, t₀) - w₂ (x₀, t₀)) / ‖x₀ - y‖ ^ α + c)
    (hbdd1 : BddBelow ((fun y ↦ (w₁ (y, t₀) - w₁ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}))
    (hbdd2 : BddAbove ((fun y ↦ (w₂ (y, t₀) - w₂ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀})) :
    nonlocalInfLap α w₁ x₀ t₀ ≤ nonlocalInfLap α w₂ x₀ t₀ + 2 * c := by
  by_cases hn : n = 0
  · subst hn; rw [nonlocalInfLap_zero_dim, nonlocalInfLap_zero_dim]; linarith
  · obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
    rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
      nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
    have hpos : sSup ((fun y ↦ (w₁ (y, t₀) - w₁ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) ≤
        sSup ((fun y ↦ (w₂ (y, t₀) - w₂ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) + c := by
      refine csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [hq y hy, le_csSup hbdd2 ⟨y, hy, rfl⟩]
    have hneg : sInf ((fun y ↦ (w₁ (y, t₀) - w₁ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) ≤
        sInf ((fun y ↦ (w₂ (y, t₀) - w₂ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) + c := by
      rw [← sub_le_iff_le_add]
      refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [hq y hy, csInf_le hbdd1 ⟨y, hy, rfl⟩]
    linarith

/-- Domain monotonicity of $(\mathcal{L}_\infty)^\alpha$ for patched test functions. -/
theorem nonlocalInfLap_patchTestFun_mono_domain {α : ℝ}
    {w φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {N₁ N₂ : Set (EuclideanSpace ℝ (Fin n))} {I₁ I₂ : Set ℝ}
    (hsub : N₁ ×ˢ I₁ ⊆ N₂ ×ˢ I₂) {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hxI₁ : (x₀, t₀) ∈ N₁ ×ˢ I₁) (hle : ∀ p ∈ N₂ ×ˢ I₂, w p ≤ φ p)
    (hbdd1 : BddBelow ((fun y ↦ (patchTestFun w N₁ I₁ φ (y, t₀) -
      patchTestFun w N₁ I₁ φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}))
    (hbdd2 : BddAbove ((fun y ↦ (patchTestFun w N₂ I₂ φ (y, t₀) -
      patchTestFun w N₂ I₂ φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀})) :
    nonlocalInfLap α (patchTestFun w N₁ I₁ φ) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun w N₂ I₂ φ) x₀ t₀ := by
  refine nonlocalInfLap_le_of_pointwise_le
    (by rw [patchTestFun_of_mem hxI₁, patchTestFun_of_mem (hsub hxI₁)]) (fun y ↦ ?_) hbdd1 hbdd2
  by_cases hy₁ : y ∈ N₁
  · have hmem₁ : (y, t₀) ∈ N₁ ×ˢ I₁ := Set.mk_mem_prod hy₁ hxI₁.2
    have hmem₂ : (y, t₀) ∈ N₂ ×ˢ I₂ := Set.mk_mem_prod (hsub hmem₁).1 (hsub hxI₁).2
    rw [patchTestFun_of_mem hmem₁, patchTestFun_of_mem hmem₂]
  · rw [patchTestFun_of_notMem (fun h ↦ hy₁ h.1)]
    by_cases hy₂ : y ∈ N₂
    · have hmem₂ : (y, t₀) ∈ N₂ ×ˢ I₂ := Set.mk_mem_prod hy₂ (hsub hxI₁).2
      rw [patchTestFun_of_mem hmem₂]
      exact hle (y, t₀) hmem₂
    · rw [patchTestFun_of_notMem (fun h ↦ hy₂ h.1)]

/-- Outside-ball monotonicity of $(\mathcal{L}_\infty)^\alpha$ for patched test functions. -/
theorem nonlocalInfLap_patchTestFun_le_of_out_le {α T₀ T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w₁ w₂ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg₁ : HasSubAlphaGrowth α T₀ T w₁) (hg₂ : HasSubAlphaGrowth α T₀ T w₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ} (hr : 0 < r) (ht₀ : t₀ ∈ Set.Icc T₀ T)
    (hφ : ContDiffOn ℝ 1 φ (closure (nbhdCyl x₀ t₀ r)))
    (hout : ∀ y ∉ Metric.ball x₀ r, w₁ (y, t₀) ≤ w₂ (y, t₀)) :
    nonlocalInfLap α (patchTestFun w₁ (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ) x₀ t₀ ≤
      nonlocalInfLap α
        (patchTestFun w₂ (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ) x₀ t₀ := by
  have hp₀ := mem_nbhdCyl_self x₀ t₀ hr
  refine nonlocalInfLap_le_of_pointwise_le
    (by rw [patchTestFun_of_mem hp₀, patchTestFun_of_mem hp₀]) (fun y ↦ ?_)
    (bdd_diffQuot_patchTestFun_any hα0 hα1 hg₁ hr ht₀ hφ).2
    (bdd_diffQuot_patchTestFun_any hα0 hα1 hg₂ hr ht₀ hφ).1
  by_cases hyR : y ∈ Metric.ball x₀ r
  · rw [patchTestFun_of_mem ⟨hyR, hp₀.2⟩, patchTestFun_of_mem ⟨hyR, hp₀.2⟩]
  · rw [patchTestFun_of_notMem (fun h ↦ hyR h.1), patchTestFun_of_notMem (fun h ↦ hyR h.1)]
    exact hout y hyR

/-- Local domination criterion for viscosity subsolutions: if at every point $(x_1, t_1) \in \Omega$
there exists a viscosity subsolution $u_{\mathrm{loc}} \le w$ agreeing with $w$ at $(x_1, t_1)$,
then $w$ is a viscosity subsolution. -/
theorem isViscositySubsol_of_local_dom {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hw_usc : UpperSemicontinuousOn w Ω)
    (hw_gr : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) w)
    (hloc : ∀ x₁ t₁, (x₁, t₁) ∈ Ω →
      ∃ u_loc : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) u_loc ∧
        u_loc (x₁, t₁) = w (x₁, t₁) ∧
        (∀ p ∈ parabolicDomain Ω, u_loc p ≤ w p) ∧
        ∀ N₁ I₁, IsOpen N₁ → IsOpen I₁ → (x₁, t₁) ∈ N₁ ×ˢ I₁ → N₁ ×ˢ I₁ ⊆ Ω →
          ∀ φ₁, ContDiffOn ℝ 1 φ₁ (N₁ ×ˢ I₁) →
            φ₁ (x₁, t₁) = u_loc (x₁, t₁) → (∀ p ∈ N₁ ×ˢ I₁, u_loc p ≤ φ₁ p) →
            deriv (fun t ↦ φ₁ (x₁, t)) t₁ -
              nonlocalInfLap α (patchTestFun u_loc N₁ I₁ φ₁) x₁ t₁ ≤ 0) :
    IsViscositySubsol α Ω 0 w := by
  rw [isViscositySubsol_iff_strict hα0 hα1.le hopen hbdd 0 w]
  refine ⟨hw_usc, hw_gr, fun x₁ t₁ hΩ₁ N₁ I₁ hN₁ hI₁ hxI₁ hsubΩ₁ φ₁ hφ₁ heq₁ hle₁ hSN₁ ↦ ?_⟩
  obtain ⟨u_loc, hgr_loc, heq_loc, hle_loc, hvisc_loc⟩ := hloc x₁ t₁ hΩ₁
  obtain ⟨r, hr, hcb⟩ := exists_closed_nbhdCyl_subset hN₁ hI₁ hxI₁
  let R := Metric.ball x₁ r
  let I := Set.Ioo (t₁ - r) (t₁ + r)
  have hcl : closure (nbhdCyl x₁ t₁ r) ⊆ N₁ ×ˢ I₁ := by
    rw [closure_nbhdCyl_eq x₁ t₁ hr]; exact hcb
  have hRI : R ×ˢ I ⊆ N₁ ×ˢ I₁ := subset_closure.trans hcl
  have ht₁ : t₁ ∈ Set.Icc (timeInf Ω) (timeSup Ω) := (subset_parabolicDomain hopen hbdd hΩ₁).2
  have hle₁' : ∀ p ∈ N₁ ×ˢ I₁, w p ≤ φ₁ p := by
    intro p hp
    by_cases hp0 : p = (x₁, t₁)
    · subst hp0; exact heq₁.ge
    · exact (hle₁ p hp hp0).le
  have hv1 := hvisc_loc R I Metric.isOpen_ball isOpen_Ioo (mem_nbhdCyl_self x₁ t₁ hr)
    (hRI.trans hsubΩ₁) φ₁ (hφ₁.mono hRI) (heq₁.trans heq_loc.symm)
    fun p hp ↦ (hle_loc p (subset_parabolicDomain hopen hbdd (hsubΩ₁ (hRI hp)))).trans
      (hle₁' p (hRI hp))
  have hbnd_R := bdd_diffQuot_patchTestFun_any hα0 hα1.le hw_gr hr ht₁ (hφ₁.mono hcl)
  have hlap1 := nonlocalInfLap_patchTestFun_le_of_out_le hα0 hα1.le hgr_loc hw_gr hr ht₁
    (hφ₁.mono hcl) fun y _ ↦ hle_loc (y, t₁) ⟨trivial, ht₁⟩
  have hlap2 := nonlocalInfLap_patchTestFun_mono_domain hRI (mem_nbhdCyl_self x₁ t₁ hr) hle₁'
    hbnd_R.2 hSN₁
  linarith

/-- Finiteness (`BddAbove` and `BddBelow`) of the spatial difference quotients of a viscosity
subsolution $w$ at any point $(x_0, t_0) \in \Omega$ where $w$ is touched from above by a $C^1$
test function $\varphi$. -/
theorem bdd_diffQuot_of_subsol_touch {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hsub : IsViscositySubsol α Ω 0 w)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hΩ : (x₀, t₀) ∈ Ω)
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) (hxI : (x₀, t₀) ∈ N ×ˢ I) (hsubΩ : N ×ˢ I ⊆ Ω)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    (heq : φ (x₀, t₀) = w (x₀, t₀)) (hle : ∀ p ∈ N ×ˢ I, w p ≤ φ p) :
    BddAbove ((fun y ↦ (w (y, t₀) - w (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) ∧
    BddBelow ((fun y ↦ (w (y, t₀) - w (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
  by_cases hn : n = 0
  · subst hn
    have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
      ext y; simp [Subsingleton.elim y x₀]
    simp [hemp]
  · obtain ⟨z₀, hz₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
    obtain ⟨r₀, hr₀, hcb_sub⟩ := exists_closed_nbhdCyl_subset hN hI hxI
    have ht₀_slab : t₀ ∈ Set.Icc (timeInf Ω) (timeSup Ω) := (subset_parabolicDomain hopen hbdd hΩ).2
    let r₂ := r₀ / 2
    have hr₂ : 0 < r₂ := half_pos hr₀
    have hcb₂_sub : Metric.closedBall x₀ r₂ ×ˢ Metric.ball t₀ r₂ ⊆ N ×ˢ I := by
      refine (Set.prod_mono (Metric.closedBall_subset_closedBall (half_le_self hr₀.le)) ?_).trans
        hcb_sub
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      dsimp [r₂] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hbnd₂ := bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1.le hsub.2.1 hr₂
      (Metric.mem_ball_self hr₂) ht₀_slab (hφ.mono hcb₂_sub) heq
    have hab : BddAbove ((fun y ↦ (w (y, t₀) - w (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      obtain ⟨M_pos, hM_pos⟩ := hbnd₂.1
      obtain ⟨M_out, hM_out⟩ := bdd_diffQuot_outside_ball hα0 hsub.2.1 x₀ ht₀_slab hr₂
      refine ⟨max M_pos M_out, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyB : y ∈ Metric.ball x₀ r₂
      · have h1 := hM_pos ⟨y, hy, rfl⟩
        dsimp only at h1
        rw [patchTestFun_of_mem ⟨hyB, Metric.mem_ball_self hr₂⟩,
          patchTestFun_of_mem ⟨Metric.mem_ball_self hr₂, Metric.mem_ball_self hr₂⟩] at h1
        have h2 := div_le_div_of_nonneg_right
          (by linarith [hle (y, t₀) (hcb₂_sub ⟨Metric.ball_subset_closedBall hyB,
            Metric.mem_ball_self hr₂⟩)] : w (y, t₀) - w (x₀, t₀) ≤ φ (y, t₀) - φ (x₀, t₀))
          (Real.rpow_nonneg (norm_nonneg (x₀ - y)) α)
        exact h2.trans (h1.trans (le_max_left _ _))
      · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hyB
        exact ((abs_le.1 (hM_out y hyB)).2).trans (le_max_right _ _)
    refine ⟨hab, ⟨deriv (fun t ↦ φ (x₀, t)) t₀ -
      nonlocalInfLapPos α (patchTestFun w (Metric.ball x₀ r₂) (Metric.ball t₀ r₂) φ) x₀ t₀, ?_⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    let r := min r₂ (‖x₀ - y‖ / 2)
    have hr : 0 < r := lt_min hr₂ (half_pos (norm_sub_pos_iff.2 (Ne.symm hy)))
    have hr_le : r ≤ r₂ := min_le_left _ _
    have hcb_r_sub : Metric.closedBall x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I :=
      (Set.prod_mono (Metric.closedBall_subset_closedBall hr_le)
        (Metric.ball_subset_ball hr_le)).trans hcb₂_sub
    have hBJ_sub : Metric.ball x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I :=
      (Set.prod_mono Metric.ball_subset_closedBall subset_rfl).trans hcb_r_sub
    have hbnd_r := bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1.le hsub.2.1 hr
      (Metric.mem_ball_self hr) ht₀_slab (hφ.mono hcb_r_sub) heq
    have hvisc := hsub.2.2 x₀ t₀ hΩ (Metric.ball x₀ r) (Metric.ball t₀ r)
      Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      (hBJ_sub.trans hsubΩ) φ (hφ.mono hBJ_sub) heq (fun p hp ↦ hle p (hBJ_sub hp)) hbnd_r.1
    have hpos_le : nonlocalInfLapPos α
        (patchTestFun w (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ ≤
        nonlocalInfLapPos α (patchTestFun w (Metric.ball x₀ r₂) (Metric.ball t₀ r₂) φ) x₀ t₀ := by
      rw [nonlocalInfLapPos_def, nonlocalInfLapPos_def]
      refine csSup_le ⟨_, z₀, hz₀, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz_le : patchTestFun w (Metric.ball x₀ r) (Metric.ball t₀ r) φ (z, t₀) ≤
          patchTestFun w (Metric.ball x₀ r₂) (Metric.ball t₀ r₂) φ (z, t₀) := by
        by_cases hz1 : z ∈ Metric.ball x₀ r
        · rw [patchTestFun_of_mem ⟨hz1, Metric.mem_ball_self hr⟩,
            patchTestFun_of_mem ⟨Metric.ball_subset_ball hr_le hz1, Metric.mem_ball_self hr₂⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hz1 h.1)]
          by_cases hz2 : z ∈ Metric.ball x₀ r₂
          · rw [patchTestFun_of_mem ⟨hz2, Metric.mem_ball_self hr₂⟩]
            exact hle (z, t₀)
              (hcb₂_sub ⟨Metric.ball_subset_closedBall hz2, Metric.mem_ball_self hr₂⟩)
          · rw [patchTestFun_of_notMem (fun h ↦ hz2 h.1)]
      have h0_eq : patchTestFun w (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀) =
          patchTestFun w (Metric.ball x₀ r₂) (Metric.ball t₀ r₂) φ (x₀, t₀) := by
        rw [patchTestFun_of_mem ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩,
          patchTestFun_of_mem ⟨Metric.mem_ball_self hr₂, Metric.mem_ball_self hr₂⟩]
      exact (div_le_div_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (norm_nonneg (x₀ - z)) α)).trans (le_csSup hbnd₂.1 ⟨z, hz, rfl⟩)
    have hy_not_r : y ∉ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
      exact (min_le_right _ _).trans (half_le_self (norm_nonneg _))
    have hneg_le : nonlocalInfLapNeg α
        (patchTestFun w (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ ≤
        (w (y, t₀) - w (x₀, t₀)) / ‖x₀ - y‖ ^ α := by
      rw [nonlocalInfLapNeg_def]
      have hq_y : (patchTestFun w (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun w (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) / ‖x₀ - y‖ ^ α =
          (w (y, t₀) - w (x₀, t₀)) / ‖x₀ - y‖ ^ α := by
        rw [patchTestFun_of_notMem (fun h ↦ hy_not_r h.1),
          patchTestFun_of_mem ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩, heq]
      rw [← hq_y]
      exact csInf_le hbnd_r.2 ⟨y, hy, rfl⟩
    rw [nonlocalInfLap_def] at hvisc
    linarith

/-- Non-triviality (`NeBot`) of `atSpatialInf T₀ T` when $T_0 \le T$ and $n > 0$. -/
theorem atSpatialInf_neBot {T₀ T : ℝ} (hT : T₀ ≤ T) (hn : 0 < n) :
    (atSpatialInf (n := n) T₀ T).NeBot := by
  obtain ⟨e, he⟩ := exists_unit_vec hn
  rw [atSpatialInf_def, Filter.prod_neBot]
  refine ⟨Filter.neBot_iff.2 fun hbot ↦ ?_, Filter.principal_neBot_iff.2 ⟨T₀, le_rfl, hT⟩⟩
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in Filter.comap norm Filter.atTop, False := by
    rw [hbot]; exact Filter.eventually_bot
  rw [Filter.eventually_comap, Filter.eventually_atTop] at h1
  obtain ⟨R, hR⟩ := h1
  exact hR ‖(max R 0 + 1) • e‖ (by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0]) ((max R 0 + 1) • e) rfl

/-- Quantitative spatial-infinity bound extracted from `limsup u ≤ liminf v` along
`atSpatialInf`. -/
theorem eventually_atSpatialInf_of_hinf {T₀ T : ℝ} (hT : T₀ ≤ T) (hn : 0 < n)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Mu Mv : ℝ} (hu : ∀ p ∈ Set.univ ×ˢ Set.Icc T₀ T, |u p| ≤ Mu)
    (hv : ∀ p ∈ Set.univ ×ˢ Set.Icc T₀ T, |v p| ≤ Mv)
    (hinf : Filter.limsup u (atSpatialInf T₀ T) ≤ Filter.liminf v (atSpatialInf T₀ T))
    {η : ℝ} (hη : 0 < η) :
    ∃ R₁ ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin n), R₁ ≤ ‖x‖ → R₁ ≤ ‖y‖ →
      ∀ t ∈ Set.Icc T₀ T, ∀ τ ∈ Set.Icc T₀ T, u (x, t) - v (y, τ) < η := by
  have hnb : (atSpatialInf (n := n) T₀ T).NeBot := atSpatialInf_neBot hT hn
  have hmem_slab : (Set.univ ×ˢ Set.Icc T₀ T : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ∈
      atSpatialInf T₀ T := Filter.prod_mem_prod Filter.univ_mem (Filter.mem_principal_self _)
  have hub_u : Filter.IsBoundedUnder (· ≤ ·) (atSpatialInf T₀ T) u :=
    ⟨Mu, Filter.eventually_map.2
      (Filter.mem_of_superset hmem_slab fun p hp ↦ (abs_le.1 (hu p hp)).2)⟩
  have hlb_v : Filter.IsBoundedUnder (· ≥ ·) (atSpatialInf T₀ T) v :=
    ⟨-Mv, Filter.eventually_map.2
      (Filter.mem_of_superset hmem_slab fun p hp ↦ (abs_le.1 (hv p hp)).1)⟩
  have hev_u := Filter.eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hinf (lt_add_of_pos_right _ (half_pos hη))) hub_u
  have hev_v := Filter.eventually_lt_of_lt_liminf (sub_lt_self _ (half_pos hη)) hlb_v
  rw [atSpatialInf_def, Filter.eventually_prod_iff] at hev_u hev_v
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ₁⟩ := hev_u
  obtain ⟨P₂, hP₂, Q₂, hQ₂, hPQ₂⟩ := hev_v
  rw [Filter.eventually_comap, Filter.eventually_atTop] at hP₁ hP₂
  obtain ⟨R₁a, hR₁a⟩ := hP₁
  obtain ⟨R₁b, hR₁b⟩ := hP₂
  rw [Filter.eventually_principal] at hQ₁ hQ₂
  refine ⟨max (max R₁a R₁b) 0, le_max_right _ _, fun x y hx hy t ht τ hτ ↦ ?_⟩
  have hu_lt := hPQ₁ (hR₁a ‖x‖
    (((le_max_left R₁a R₁b).trans (le_max_left _ _)).trans hx) x rfl) (hQ₁ t ht)
  have hv_gt := hPQ₂ (hR₁b ‖y‖
    (((le_max_right R₁a R₁b).trans (le_max_left _ _)).trans hy) y rfl) (hQ₂ τ hτ)
  linarith

end Helpers

section Comparison

variable {n : ℕ}

private lemma exists_penalized_max_seq {T₀ T B δ M₀ : ℝ} (hT_lt : T₀ < T)
    (hB : 0 < B) (hδ : 0 < δ) (hM₀ : 0 < M₀)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hBu : ∀ p ∈ Set.univ ×ˢ Set.Icc T₀ T, |u p| ≤ B)
    (hBv : ∀ p ∈ Set.univ ×ˢ Set.Icc T₀ T, |v p| ≤ B)
    (hu_usc : UpperSemicontinuousOn u (Set.univ ×ˢ Set.Icc T₀ T))
    (hv_lsc : LowerSemicontinuousOn v (Set.univ ×ˢ Set.Icc T₀ T))
    (hinf : Filter.limsup u (atSpatialInf T₀ T) ≤ Filter.liminf v (atSpatialInf T₀ T))
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀_slab : p₀ ∈ Set.univ ×ˢ Set.Icc T₀ T)
    (hp₀_ge : 2 * M₀ ≤ (u p₀ + δ / (p₀.2 - T)) - v p₀) :
    ∃ (R_box : ℝ) (seq : ℕ → (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ)),
      0 < R_box ∧
      (∀ k : ℕ, seq k ∈ (Metric.closedBall 0 R_box ×ˢ Set.Icc T₀ T) ×ˢ
        (Metric.closedBall 0 R_box ×ˢ Set.Icc T₀ T)) ∧
      (∀ k : ℕ, ∀ rs ∈ (Set.univ ×ˢ Set.Icc T₀ T) ×ˢ (Set.univ ×ˢ Set.Icc T₀ T),
        let ε : ℝ := 1 / ((k : ℝ) + 1)
        (u rs.1 + δ / (rs.1.2 - T)) - v rs.2 -
          (‖rs.1.1 - rs.2.1‖ ^ 2 + (rs.1.2 - rs.2.2) ^ 2) / ε ≤
        (u (seq k).1 + δ / ((seq k).1.2 - T)) - v (seq k).2 -
          (‖(seq k).1.1 - (seq k).2.1‖ ^ 2 + ((seq k).1.2 - (seq k).2.2) ^ 2) / ε) := by
  let uTilde : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ u p + δ / (p.2 - T)
  have huTilde_le_u : ∀ p ∈ Set.univ ×ˢ Set.Icc T₀ T, uTilde p ≤ u p := by
    intro p hp
    have hdiv : δ / (p.2 - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.2 hp.2.2)
    dsimp [uTilde]; linarith
  have hpen_usc : UpperSemicontinuousOn (fun t : ℝ ↦ δ / (t - T)) (Set.Icc T₀ T) := by
    intro t ht b hb
    by_cases htT : t = T
    · dsimp only at hb
      rw [htT, sub_self, div_zero] at hb
      refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
      have hdiv : δ / (s - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.2 hs.2)
      linarith
    · have hcont : ContinuousAt (fun s : ℝ ↦ δ / (s - T)) t :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 htT)
      exact hcont.upperSemicontinuousAt.upperSemicontinuousWithinAt (s := Set.Icc T₀ T) b hb
  have huTilde_usc : UpperSemicontinuousOn uTilde (Set.univ ×ˢ Set.Icc T₀ T) :=
    hu_usc.add (hpen_usc.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  have hR₁_ex : ∃ R₁ ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin n), R₁ ≤ ‖x‖ → R₁ ≤ ‖y‖ →
      ∀ t ∈ Set.Icc T₀ T, ∀ τ ∈ Set.Icc T₀ T, uTilde (x, t) - v (y, τ) < M₀ / 2 := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_le_one, fun x _ hx _ _ _ _ _ ↦ ?_⟩
      rw [Subsingleton.elim x 0, norm_zero] at hx
      linarith
    · obtain ⟨R₁, hR₁0, hR₁⟩ := eventually_atSpatialInf_of_hinf hT_lt.le (Nat.pos_of_ne_zero hn)
        hBu hBv hinf (half_pos hM₀)
      refine ⟨R₁, hR₁0, fun x y hx hy t ht τ hτ ↦ ?_⟩
      exact (sub_le_sub_right (huTilde_le_u (x, t) ⟨trivial, ht⟩) _).trans_lt
        (hR₁ x y hx hy t ht τ hτ)
  obtain ⟨R₁, hR₁0, hR₁⟩ := hR₁_ex
  let R_box := max (max R₁ ‖p₀.1‖) 0 + Real.sqrt (2 * B + 1) + 1
  have hR_box_pos : 0 < R_box := by
    have : 0 ≤ max (max R₁ ‖p₀.1‖) 0 := le_max_right _ _
    have : 0 ≤ Real.sqrt (2 * B + 1) := Real.sqrt_nonneg _
    dsimp [R_box]; linarith
  let K_box : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.closedBall 0 R_box ×ˢ Set.Icc T₀ T
  have hK_box_comp : IsCompact K_box := (isCompact_closedBall 0 R_box).prod isCompact_Icc
  have hp₀_K : p₀ ∈ K_box := by
    refine ⟨?_, hp₀_slab.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖p₀.1‖ ≤ max (max R₁ ‖p₀.1‖) 0 := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : 0 ≤ Real.sqrt (2 * B + 1) := Real.sqrt_nonneg _
    dsimp [R_box]; linarith
  let Ψ : ℝ → (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ :=
    fun ε pq ↦ uTilde pq.1 - v pq.2 - (‖pq.1.1 - pq.2.1‖ ^ 2 + (pq.1.2 - pq.2.2) ^ 2) / ε
  have hΨ_usc : ∀ ε > 0, UpperSemicontinuousOn (Ψ ε) (K_box ×ˢ K_box) := by
    intro ε hε
    have hK_sub : K_box ⊆ Set.univ ×ˢ Set.Icc T₀ T := fun p hp ↦ ⟨trivial, hp.2⟩
    have h1 : UpperSemicontinuousOn (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
        (EuclideanSpace ℝ (Fin n) × ℝ) ↦ uTilde pq.1) (K_box ×ˢ K_box) :=
      (huTilde_usc.mono hK_sub).comp continuous_fst.continuousOn
        fun (pq : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ)) hpq ↦ hpq.1
    have h2 : UpperSemicontinuousOn (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
        (EuclideanSpace ℝ (Fin n) × ℝ) ↦ -v pq.2) (K_box ×ˢ K_box) :=
      (hv_lsc.mono hK_sub).neg.comp continuous_snd.continuousOn
        fun (pq : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ)) hpq ↦ hpq.2
    have hpen_cont : Continuous (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
        (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        -((‖pq.1.1 - pq.2.1‖ ^ 2 + (pq.1.2 - pq.2.2) ^ 2) / ε)) :=
      (((((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.pow
        2).add (((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).pow 2)).div_const ε).neg
    have heq_fn : Ψ ε = fun pq ↦ (uTilde pq.1 + (-v pq.2)) +
        (-((‖pq.1.1 - pq.2.1‖ ^ 2 + (pq.1.2 - pq.2.2) ^ 2) / ε)) := by
      ext pq; dsimp [Ψ]; ring
    rw [heq_fn]
    exact (h1.add h2).add hpen_cont.continuousOn.upperSemicontinuousOn
  have hΨ_out : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ pq ∈ (Set.univ ×ˢ Set.Icc T₀ T) ×ˢ (Set.univ ×ˢ Set.Icc T₀ T), pq ∉ K_box ×ˢ K_box →
      Ψ ε pq < M₀ / 2 := by
    intro ε hε hε1 ⟨p, q⟩ ⟨hp, hq⟩ hnotK
    have hp_lt : ‖p.1‖ < R_box → p ∈ K_box := fun hlt ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le, hp.2⟩
    have hq_lt : ‖q.1‖ < R_box → q ∈ K_box := fun hlt ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le, hq.2⟩
    by_cases hboth : R₁ ≤ ‖p.1‖ ∧ R₁ ≤ ‖q.1‖
    · have hpen_nonneg : 0 ≤ (‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2) / ε := by positivity
      have h1 := hR₁ p.1 q.1 hboth.1 hboth.2 p.2 hp.2 q.2 hq.2
      dsimp [Ψ]; linarith
    · have hdiff_ge : Real.sqrt (2 * B + 1) ≤ ‖p.1 - q.1‖ := by
        have htri : |‖p.1‖ - ‖q.1‖| ≤ ‖p.1 - q.1‖ := abs_norm_sub_norm_le p.1 q.1
        have hR₁_le : R₁ ≤ max (max R₁ ‖p₀.1‖) 0 := (le_max_left _ _).trans (le_max_left _ _)
        by_cases hpR : R₁ ≤ ‖p.1‖
        · have hqR : ‖q.1‖ < R₁ := by by_contra hge; exact hboth ⟨hpR, not_lt.1 hge⟩
          have hp_big : R_box ≤ ‖p.1‖ := by
            by_contra hlt
            refine hnotK ⟨hp_lt (not_le.1 hlt), hq_lt (hqR.trans_le ?_)⟩
            dsimp [R_box]; have : 0 ≤ Real.sqrt (2 * B + 1) := Real.sqrt_nonneg _; linarith
          have h1 : Real.sqrt (2 * B + 1) ≤ ‖p.1‖ - ‖q.1‖ := by
            dsimp [R_box] at hp_big; linarith
          exact h1.trans ((le_abs_self _).trans htri)
        · push Not at hpR
          by_cases hqR : R₁ ≤ ‖q.1‖
          · have hq_big : R_box ≤ ‖q.1‖ := by
              by_contra hlt
              refine hnotK ⟨hp_lt (hpR.trans_le ?_), hq_lt (not_le.1 hlt)⟩
              dsimp [R_box]; have : 0 ≤ Real.sqrt (2 * B + 1) := Real.sqrt_nonneg _; linarith
            have h1 : Real.sqrt (2 * B + 1) ≤ ‖q.1‖ - ‖p.1‖ := by
              dsimp [R_box] at hq_big; linarith
            exact h1.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact htri))
          · push Not at hqR
            exfalso
            have hsubR : R₁ ≤ R_box := by
              dsimp [R_box]; have : 0 ≤ Real.sqrt (2 * B + 1) := Real.sqrt_nonneg _; linarith
            exact hnotK ⟨hp_lt (hpR.trans_le hsubR), hq_lt (hqR.trans_le hsubR)⟩
      have hsq : 2 * B + 1 ≤ ‖p.1 - q.1‖ ^ 2 := by
        have h1 : Real.sqrt (2 * B + 1) ^ 2 ≤ ‖p.1 - q.1‖ ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_ge 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hdiv_ge : 2 * B + 1 ≤ (‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2) / ε := by
        rw [le_div_iff₀ hε]
        have hnonneg_t : 0 ≤ (p.2 - q.2) ^ 2 := sq_nonneg _
        nlinarith
      have hu_le : uTilde p ≤ B := (huTilde_le_u p hp).trans (abs_le.1 (hBu p hp)).2
      have hv_ge : -B ≤ v q := (abs_le.1 (hBv q hq)).1
      dsimp [Ψ]; linarith
  have hex_max : ∀ k : ℕ, ∃ pq ∈ K_box ×ˢ K_box,
      ∀ rs ∈ (Set.univ ×ˢ Set.Icc T₀ T) ×ˢ (Set.univ ×ˢ Set.Icc T₀ T),
        Ψ (1 / ((k : ℝ) + 1)) rs ≤ Ψ (1 / ((k : ℝ) + 1)) pq := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      dsimp [ε]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨pq, hpqK, hmax⟩ :=
      (hΨ_usc ε hε).exists_isMaxOn ⟨(p₀, p₀), Set.mk_mem_prod hp₀_K hp₀_K⟩
        (hK_box_comp.prod hK_box_comp)
    refine ⟨pq, hpqK, fun rs hrs ↦ ?_⟩
    by_cases hrsK : rs ∈ K_box ×ˢ K_box
    · exact @hmax rs hrsK
    · have hp₀_val : 2 * M₀ ≤ Ψ ε (p₀, p₀) := by
        dsimp [Ψ, uTilde]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, zero_div, sub_zero]
        exact hp₀_ge
      have h1 := hΨ_out hε hε1 rs hrs hrsK
      have h2 : Ψ ε (p₀, p₀) ≤ Ψ ε pq := @hmax (p₀, p₀) (Set.mk_mem_prod hp₀_K hp₀_K)
      linarith
  choose seq hseqK hseq_max using hex_max
  exact ⟨R_box, seq, hR_box_pos, hseqK, hseq_max⟩

/-- Proposition 2.9: Parabolic comparison principle for
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ ($0 < \alpha < 1$) on a bounded open set
$\Omega \subset \mathbb{R}^n \times \mathbb{R}$. If $u$ is a bounded upper semicontinuous
viscosity subsolution and $v$ is a bounded lower semicontinuous viscosity supersolution on
$D_\Omega = \mathbb{R}^n \times [T_0, T]$ with $u \le v$ on $D_\Omega \setminus \Omega$ and
$\limsup_{|x| \to \infty} u \le \liminf_{|x| \to \infty} v$ on $\mathbb{R}^n \times [T_0, T]$,
then $u \le v$ in $\Omega$. -/
theorem comparisonPrinciple {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub : IsViscositySubsol α Ω 0 u) (hsup : IsViscositySupersol α Ω 0 v)
    (hbdd_uv : ∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ M ∧ |v p| ≤ M)
    (hcompl : ∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ v p)
    (hu_usc : UpperSemicontinuousOn u (parabolicDomain Ω))
    (hv_lsc : LowerSemicontinuousOn v (parabolicDomain Ω))
    (hinf : Filter.limsup u (atSpatialInf (timeInf Ω) (timeSup Ω)) ≤
      Filter.liminf v (atSpatialInf (timeInf Ω) (timeSup Ω))) :
    ∀ p ∈ Ω, u p ≤ v p := by
  by_contra! hnot
  obtain ⟨p₀, hp₀Ω, hlt₀⟩ := hnot
  set T₀ := timeInf Ω
  set T := timeSup Ω
  have hT_lt : T₀ < T := timeInf_lt_timeSup hne hopen hbdd
  have hp₀_slab : p₀ ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hp₀Ω
  have hp₀_Ioo : p₀.2 ∈ Set.Ioo T₀ T := (subset_spatialProj_prod_Ioo hopen hbdd hp₀Ω).2
  obtain ⟨B₀, hB₀⟩ := hbdd_uv
  let B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hBu : ∀ p ∈ parabolicDomain Ω, |u p| ≤ B := fun p hp ↦ (hB₀ p hp).1.trans (le_max_left _ _)
  have hBv : ∀ p ∈ parabolicDomain Ω, |v p| ≤ B := fun p hp ↦ (hB₀ p hp).2.trans (le_max_left _ _)
  let η₀ := u p₀ - v p₀
  have hη₀ : 0 < η₀ := sub_pos.2 hlt₀
  let δ := (η₀ / 2) * (T - p₀.2)
  have hδ : 0 < δ := mul_pos (half_pos hη₀) (sub_pos.2 hp₀_Ioo.2)
  let uTilde : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ u p + δ / (p.2 - T)
  have huTilde_le_u : ∀ p ∈ parabolicDomain Ω, uTilde p ≤ u p := by
    intro p hp
    have hdiv : δ / (p.2 - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.2 hp.2.2)
    dsimp [uTilde]
    linarith
  have huTilde_p₀ : uTilde p₀ - v p₀ = η₀ / 2 := by
    have hneT : p₀.2 - T ≠ 0 := sub_ne_zero.2 hp₀_Ioo.2.ne
    have hcalc : δ / (p₀.2 - T) = -(η₀ / 2) := by
      dsimp [δ]
      field_simp [hneT]
      ring
    dsimp [uTilde, η₀]
    linarith
  let M₀ := η₀ / 4
  have hM₀ : 0 < M₀ := by dsimp [M₀]; linarith
  have huTilde_p₀_ge : 2 * M₀ ≤ uTilde p₀ - v p₀ := by dsimp [M₀]; linarith
  have hpen_usc : UpperSemicontinuousOn (fun t : ℝ ↦ δ / (t - T)) (Set.Icc T₀ T) := by
    intro t ht b hb
    by_cases htT : t = T
    · dsimp only at hb
      rw [htT, sub_self, div_zero] at hb
      refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
      have hdiv : δ / (s - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.2 hs.2)
      linarith
    · have hcont : ContinuousAt (fun s : ℝ ↦ δ / (s - T)) t :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 htT)
      exact hcont.upperSemicontinuousAt.upperSemicontinuousWithinAt (s := Set.Icc T₀ T) b hb
  have huTilde_usc : UpperSemicontinuousOn uTilde (parabolicDomain Ω) :=
    hu_usc.add (hpen_usc.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  obtain ⟨R_box, seq, hR_box_pos, hseqK, hseq_max⟩ := exists_penalized_max_seq hT_lt hB_pos hδ hM₀
    hBu hBv hu_usc hv_lsc hinf hp₀_slab huTilde_p₀_ge
  let K_box : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.closedBall 0 R_box ×ˢ Set.Icc T₀ T
  have hK_box_comp : IsCompact K_box := (isCompact_closedBall 0 R_box).prod isCompact_Icc
  let Ψ : ℝ → (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ :=
    fun ε pq ↦ uTilde pq.1 - v pq.2 - (‖pq.1.1 - pq.2.1‖ ^ 2 + (pq.1.2 - pq.2.2) ^ 2) / ε
  have hpen_bnd : ∀ k : ℕ,
      (‖(seq k).1.1 - (seq k).2.1‖ ^ 2 + ((seq k).1.2 - (seq k).2.2) ^ 2) /
        (1 / ((k : ℝ) + 1)) ≤ 2 * B := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hpq_slab : seq k ∈ parabolicDomain Ω ×ˢ parabolicDomain Ω :=
      ⟨⟨trivial, (hseqK k).1.2⟩, ⟨trivial, (hseqK k).2.2⟩⟩
    have hge : 2 * M₀ ≤ Ψ ε (seq k) := by
      have h0 : Ψ ε (p₀, p₀) ≤ Ψ ε (seq k) := hseq_max k (p₀, p₀) ⟨hp₀_slab, hp₀_slab⟩
      have hp₀_val : 2 * M₀ ≤ Ψ ε (p₀, p₀) := by
        dsimp [Ψ]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, zero_div, sub_zero]
        exact huTilde_p₀_ge
      linarith
    have hu_le : uTilde (seq k).1 ≤ B :=
      (huTilde_le_u _ hpq_slab.1).trans (abs_le.1 (hBu _ hpq_slab.1)).2
    have hv_ge : -B ≤ v (seq k).2 := (abs_le.1 (hBv _ hpq_slab.2)).1
    dsimp [Ψ, ε] at hge
    linarith
  obtain ⟨⟨p_star, q_star⟩, hpq_starK, φ, hφ_mono, hφ_lim⟩ :=
    (hK_box_comp.prod hK_box_comp).tendsto_subseq hseqK
  have hp_lim : Tendsto (fun k ↦ (seq (φ k)).1) atTop (𝓝 p_star) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hq_lim : Tendsto (fun k ↦ (seq (φ k)).2) atTop (𝓝 q_star) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hpq_eq : p_star = q_star := by
    have hdiff_lim : Tendsto (fun k ↦ ‖(seq (φ k)).1.1 - (seq (φ k)).2.1‖ ^ 2 +
        ((seq (φ k)).1.2 - (seq (φ k)).2.2) ^ 2) atTop
        (𝓝 (‖p_star.1 - q_star.1‖ ^ 2 + (p_star.2 - q_star.2) ^ 2)) :=
      (((continuous_fst.continuousAt.tendsto.comp hp_lim).sub
        (continuous_fst.continuousAt.tendsto.comp hq_lim)).norm.pow 2).add
        (((continuous_snd.continuousAt.tendsto.comp hp_lim).sub
        (continuous_snd.continuousAt.tendsto.comp hq_lim)).pow 2)
    have hzero_lim : Tendsto (fun k ↦ ‖(seq (φ k)).1.1 - (seq (φ k)).2.1‖ ^ 2 +
        ((seq (φ k)).1.2 - (seq (φ k)).2.2) ^ 2) atTop (𝓝 0) := by
      have hε_tend : Tendsto (fun k : ℕ ↦ (2 * B) * (1 / (((φ k : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).const_mul
          (2 * B)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_tend
        (Eventually.of_forall fun k ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
      have hε : 0 < 1 / (((φ k : ℕ) : ℝ) + 1) := by positivity
      have hb := hpen_bnd (φ k)
      rw [div_le_iff₀ hε] at hb
      exact hb
    have hsum0 : ‖p_star.1 - q_star.1‖ ^ 2 + (p_star.2 - q_star.2) ^ 2 = 0 :=
      tendsto_nhds_unique hdiff_lim hzero_lim
    have hx0 : p_star.1 = q_star.1 := by
      have hsq0 : ‖p_star.1 - q_star.1‖ ^ 2 = 0 := by
        have : 0 ≤ (p_star.2 - q_star.2) ^ 2 := sq_nonneg _
        linarith [sq_nonneg ‖p_star.1 - q_star.1‖]
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    have ht0 : p_star.2 = q_star.2 := by
      have hsq0 : (p_star.2 - q_star.2) ^ 2 = 0 := by
        have : 0 ≤ ‖p_star.1 - q_star.1‖ ^ 2 := sq_nonneg _
        linarith [sq_nonneg (p_star.2 - q_star.2)]
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    exact Prod.ext hx0 ht0
  subst hpq_eq
  have hp_star_slab : p_star ∈ parabolicDomain Ω := ⟨trivial, hpq_starK.1.2⟩
  have hstar_ge : 2 * M₀ ≤ uTilde p_star - v p_star := by
    have hK_sub : K_box ⊆ parabolicDomain Ω := fun p hp ↦ ⟨trivial, hp.2⟩
    have h1 : UpperSemicontinuousOn (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
        (EuclideanSpace ℝ (Fin n) × ℝ) ↦ uTilde pq.1 - v pq.2) (K_box ×ˢ K_box) := by
      have heq_fn : (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          (EuclideanSpace ℝ (Fin n) × ℝ) ↦ uTilde pq.1 - v pq.2) =
          fun pq ↦ uTilde pq.1 + (-v pq.2) := by ext pq; ring
      rw [heq_fn]
      have h1a : UpperSemicontinuousOn (uTilde ∘ Prod.fst) (K_box ×ˢ K_box) :=
        (huTilde_usc.mono hK_sub).comp continuous_fst.continuousOn (fun _ hpq ↦ hpq.1)
      have h1b : UpperSemicontinuousOn ((-v) ∘ Prod.snd) (K_box ×ˢ K_box) :=
        (hv_lsc.mono hK_sub).neg.comp continuous_snd.continuousOn (fun _ hpq ↦ hpq.2)
      exact h1a.add h1b
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt := h1 (p_star, p_star) hpq_starK (uTilde p_star - v p_star + ε) (by linarith)
    rw [eventually_nhdsWithin_iff] at hlt
    have hev_k : ∀ᶠ k in atTop,
        uTilde (seq (φ k)).1 - v (seq (φ k)).2 < uTilde p_star - v p_star + ε :=
      (hφ_lim.eventually hlt).mono fun k hk ↦ hk (hseqK (φ k))
    obtain ⟨k, hk⟩ := hev_k.exists
    have hge_k : 2 * M₀ ≤ uTilde (seq (φ k)).1 - v (seq (φ k)).2 := by
      let εk : ℝ := 1 / (((φ k : ℕ) : ℝ) + 1)
      have h0 : Ψ εk (p₀, p₀) ≤ Ψ εk (seq (φ k)) := hseq_max (φ k) (p₀, p₀) ⟨hp₀_slab, hp₀_slab⟩
      have hp₀_val : 2 * M₀ ≤ Ψ εk (p₀, p₀) := by
        dsimp [Ψ]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, zero_div, sub_zero]
        exact huTilde_p₀_ge
      have hpen_nonneg : 0 ≤ (‖(seq (φ k)).1.1 - (seq (φ k)).2.1‖ ^ 2 +
          ((seq (φ k)).1.2 - (seq (φ k)).2.2) ^ 2) / εk := by positivity
      dsimp [Ψ] at h0
      linarith
    linarith
  have hp_star_Ω : p_star ∈ Ω := by
    by_contra hnotΩ
    have hle_compl : u p_star ≤ v p_star := hcompl p_star ⟨hp_star_slab, hnotΩ⟩
    have huTilde_le : uTilde p_star ≤ u p_star := huTilde_le_u p_star hp_star_slab
    linarith
  have hev_Ω : ∀ᶠ k in atTop, (seq (φ k)).1 ∈ Ω ∧ (seq (φ k)).2 ∈ Ω :=
    (hp_lim.eventually (hopen.mem_nhds hp_star_Ω)).and
      (hq_lim.eventually (hopen.mem_nhds hp_star_Ω))
  obtain ⟨k, hp_Ω, hq_Ω⟩ := hev_Ω.exists
  let m := φ k
  let x_m := (seq m).1.1
  let t_m := (seq m).1.2
  let y_m := (seq m).2.1
  let τ_m := (seq m).2.2
  let ε_m : ℝ := 1 / ((m : ℝ) + 1)
  have hε_m : 0 < ε_m := by positivity
  have ht_m_Ioo : t_m ∈ Set.Ioo T₀ T := (subset_spatialProj_prod_Ioo hopen hbdd hp_Ω).2
  have hτ_m_Ioo : τ_m ∈ Set.Ioo T₀ T := (subset_spatialProj_prod_Ioo hopen hbdd hq_Ω).2
  obtain ⟨r₁, hr₁, hcb₁⟩ := exists_closed_nbhdCyl_subset_open hopen hp_Ω
  let r₁' := min r₁ ((T - t_m) / 2)
  have hr₁' : 0 < r₁' := lt_min hr₁ (half_pos (sub_pos.2 ht_m_Ioo.2))
  let N₁ := Metric.ball x_m r₁'
  let I₁ := Metric.ball t_m r₁'
  have hN₁I₁_sub : N₁ ×ˢ I₁ ⊆ Ω := by
    refine (Set.prod_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (min_le_left _ _))) ?_).trans hcb₁
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hmin : r₁' ≤ r₁ := min_le_left _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI₁_lt_T : ∀ s ∈ I₁, s < T := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hmin : r₁' ≤ (T - t_m) / 2 := min_le_right _ _
    linarith [hs.2, ht_m_Ioo.2]
  let φ_m : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    u (x_m, t_m) + (‖p.1 - y_m‖ ^ 2 + (p.2 - τ_m) ^ 2) / ε_m -
      (‖x_m - y_m‖ ^ 2 + (t_m - τ_m) ^ 2) / ε_m + δ / (t_m - T) - δ / (p.2 - T)
  have hφ_m_cd : ContDiffOn ℝ 1 φ_m (N₁ ×ˢ I₁) := by
    have hsp : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (‖p.1 - y_m‖ ^ 2 + (p.2 - τ_m) ^ 2) / ε_m) (N₁ ×ˢ I₁) :=
      ((((contDiff_fst.sub contDiff_const).norm_sq ℝ).add
        ((contDiff_snd.sub contDiff_const).pow 2)).div_const ε_m).contDiffOn
    have htm : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ δ / (p.2 - T)) (N₁ ×ˢ I₁) :=
      contDiffOn_const.div (contDiff_snd.sub contDiff_const).contDiffOn
        fun p hp ↦ sub_ne_zero.2 (hI₁_lt_T p.2 hp.2).ne
    exact (((contDiffOn_const.add hsp).sub contDiffOn_const).add contDiffOn_const).sub htm
  have hφ_m_eq : φ_m (x_m, t_m) = u (x_m, t_m) := by dsimp [φ_m]; ring
  have hφ_m_ge : ∀ p ∈ N₁ ×ˢ I₁, u p ≤ φ_m p := by
    intro p hp
    have hp_slab : p ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd (hN₁I₁_sub hp)
    have hq_slab : (y_m, τ_m) ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hq_Ω
    have hmax1 := hseq_max m (p, (y_m, τ_m)) ⟨hp_slab, hq_slab⟩
    dsimp [Ψ, uTilde, φ_m, x_m, t_m, y_m, τ_m, ε_m] at hmax1 ⊢
    linarith
  have hderiv_φ_m : deriv (fun t ↦ φ_m (x_m, t)) t_m =
      2 * (t_m - τ_m) / ε_m + δ / (t_m - T) ^ 2 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (‖x_m - y_m‖ ^ 2 + (t - τ_m) ^ 2) / ε_m)
        ((0 + ((2 : ℕ) * (t_m - τ_m) ^ (2 - 1) * 1)) / ε_m) t_m :=
      ((hasDerivAt_const t_m (‖x_m - y_m‖ ^ 2)).add
        (((hasDerivAt_id t_m).sub_const τ_m).pow 2)).div_const ε_m
    have h2 : HasDerivAt (fun t : ℝ ↦ δ / (t - T))
        (δ * (-1 / (t_m - T) ^ 2)) t_m := by
      have hinv := ((hasDerivAt_id t_m).sub_const T).inv (sub_ne_zero.2 ht_m_Ioo.2.ne)
      simpa [div_eq_mul_inv] using hinv.const_mul δ
    have htot : HasDerivAt (fun t ↦ φ_m (x_m, t))
        (2 * (t_m - τ_m) / ε_m + δ / (t_m - T) ^ 2) t_m := by
      have hraw := (((hasDerivAt_const t_m (u (x_m, t_m))).add h1).sub
        (hasDerivAt_const t_m ((‖x_m - y_m‖ ^ 2 + (t_m - τ_m) ^ 2) / ε_m))).add
        (hasDerivAt_const t_m (δ / (t_m - T))) |>.sub h2
      convert hraw using 1
      simp only [Nat.reduceSub, pow_one, mul_one, zero_add]
      ring
    exact htot.deriv
  have hsub_pt := dt_sub_nonlocalInfLap_le_of_isViscositySubsol hα0 hα1 hopen hbdd hsub hp_Ω
    Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hr₁', Metric.mem_ball_self hr₁'⟩
    hN₁I₁_sub (φ := φ_m) hφ_m_cd hφ_m_eq hφ_m_ge
  rw [hderiv_φ_m] at hsub_pt
  obtain ⟨r₂, hr₂, hcb₂⟩ := exists_closed_nbhdCyl_subset_open hopen hq_Ω
  let N₂ := Metric.ball y_m r₂
  let I₂ := Metric.ball τ_m r₂
  have hN₂I₂_sub : N₂ ×ˢ I₂ ⊆ Ω := by
    refine (Set.prod_mono Metric.ball_subset_closedBall ?_).trans hcb₂
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let ψ_m : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
    -v (y_m, τ_m) - (‖x_m - y_m‖ ^ 2 + (t_m - τ_m) ^ 2) / ε_m +
      (‖x_m - q.1‖ ^ 2 + (t_m - q.2) ^ 2) / ε_m
  have hψ_m_cd : ContDiffOn ℝ 1 ψ_m (N₂ ×ˢ I₂) :=
    ((contDiffOn_const.sub contDiffOn_const).add
      ((((contDiff_const.sub contDiff_fst).norm_sq ℝ).add
        ((contDiff_const.sub contDiff_snd).pow 2)).div_const ε_m).contDiffOn)
  have hψ_m_eq : ψ_m (y_m, τ_m) = (-v) (y_m, τ_m) := by simp [ψ_m]
  have hψ_m_ge : ∀ q ∈ N₂ ×ˢ I₂, (-v) q ≤ ψ_m q := by
    intro q hq
    have hp_slab : (x_m, t_m) ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hp_Ω
    have hq_slab : q ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd (hN₂I₂_sub hq)
    have hmax2 := hseq_max m ((x_m, t_m), q) ⟨hp_slab, hq_slab⟩
    dsimp [Ψ, ψ_m, x_m, t_m, y_m, τ_m, ε_m] at hmax2 ⊢
    linarith
  have hderiv_ψ_m : deriv (fun τ ↦ ψ_m (y_m, τ)) τ_m = -(2 * (t_m - τ_m) / ε_m) := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (‖x_m - y_m‖ ^ 2 + (t_m - τ) ^ 2) / ε_m)
        ((0 + ((2 : ℕ) * (t_m - τ_m) ^ (2 - 1) * (-1))) / ε_m) τ_m :=
      ((hasDerivAt_const τ_m (‖x_m - y_m‖ ^ 2)).add
        (((hasDerivAt_id τ_m).const_sub t_m).pow 2)).div_const ε_m
    have htot : HasDerivAt (fun τ ↦ ψ_m (y_m, τ)) (-(2 * (t_m - τ_m) / ε_m)) τ_m := by
      have hraw := ((hasDerivAt_const τ_m (-v (y_m, τ_m))).sub
        (hasDerivAt_const τ_m ((‖x_m - y_m‖ ^ 2 + (t_m - τ_m) ^ 2) / ε_m))).add h1
      convert hraw using 1
      simp only [Nat.reduceSub, pow_one, mul_neg, mul_one, zero_add]
      ring
    exact htot.deriv
  have hsup_pt := dt_sub_nonlocalInfLap_le_of_isViscositySubsol hα0 hα1 hopen hbdd hsup hq_Ω
    Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hr₂, Metric.mem_ball_self hr₂⟩
    hN₂I₂_sub (φ := ψ_m) hψ_m_cd hψ_m_eq hψ_m_ge
  rw [hderiv_ψ_m, nonlocalInfLap_neg] at hsup_pt
  -- Compare `nonlocalInfLap α u x_m t_m` and `nonlocalInfLap α v y_m τ_m` via spatial translation
  have hbnd_u := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsub hp_Ω
    Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hr₁', Metric.mem_ball_self hr₁'⟩
    hN₁I₁_sub hφ_m_cd hφ_m_eq hφ_m_ge
  have hsup_sub : IsViscositySubsol α Ω 0 (-v) := by
    rw [isViscositySupersol_def, neg_zero] at hsup
    exact hsup
  have hbnd_negv := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsup_sub hq_Ω
    Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hr₂, Metric.mem_ball_self hr₂⟩
    hN₂I₂_sub hψ_m_cd hψ_m_eq hψ_m_ge
  have hbnd_v : BddAbove ((fun y ↦ (v (y, τ_m) - v (y_m, τ_m)) / ‖y_m - y‖ ^ α) '' {y | y ≠ y_m}) ∧
      BddBelow ((fun y ↦ (v (y, τ_m) - v (y_m, τ_m)) / ‖y_m - y‖ ^ α) '' {y | y ≠ y_m}) := by
    obtain ⟨M_a, hM_a⟩ := hbnd_negv.2
    obtain ⟨M_b, hM_b⟩ := hbnd_negv.1
    refine ⟨⟨-M_a, ?_⟩, ⟨-M_b, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : M_a ≤ ((-v) (y, τ_m) - (-v) (y_m, τ_m)) / ‖y_m - y‖ ^ α := hM_a ⟨y, hy, rfl⟩
      have h2 : ((-v) (y, τ_m) - (-v) (y_m, τ_m)) / ‖y_m - y‖ ^ α =
          -((v (y, τ_m) - v (y_m, τ_m)) / ‖y_m - y‖ ^ α) := by
        simp only [Pi.neg_apply]; ring
      linarith
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : ((-v) (y, τ_m) - (-v) (y_m, τ_m)) / ‖y_m - y‖ ^ α ≤ M_b := hM_b ⟨y, hy, rfl⟩
      have h2 : ((-v) (y, τ_m) - (-v) (y_m, τ_m)) / ‖y_m - y‖ ^ α =
          -((v (y, τ_m) - v (y_m, τ_m)) / ‖y_m - y‖ ^ α) := by
        simp only [Pi.neg_apply]; ring
      linarith
  have hlap_le : nonlocalInfLap α u x_m t_m ≤ nonlocalInfLap α v y_m τ_m := by
    by_cases hn : n = 0
    · subst hn; simp [nonlocalInfLap_zero_dim]
    · obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x_m
      have htrans : ∀ y : EuclideanSpace ℝ (Fin n),
          u (y, t_m) - u (x_m, t_m) ≤ v (y_m + (y - x_m), τ_m) - v (y_m, τ_m) := by
        intro y
        have hp_slab : (y, t_m) ∈ parabolicDomain Ω := ⟨trivial, Set.Ioo_subset_Icc_self ht_m_Ioo⟩
        have hq_slab : (y_m + (y - x_m), τ_m) ∈ parabolicDomain Ω :=
          ⟨trivial, Set.Ioo_subset_Icc_self hτ_m_Ioo⟩
        have hmax3 := hseq_max m ((y, t_m), (y_m + (y - x_m), τ_m)) ⟨hp_slab, hq_slab⟩
        have hnorm_eq : ‖y - (y_m + (y - x_m))‖ = ‖x_m - y_m‖ := by
          have : y - (y_m + (y - x_m)) = x_m - y_m := by abel
          rw [this]
        dsimp [Ψ, uTilde, x_m, t_m, y_m, τ_m, ε_m] at hmax3
        rw [hnorm_eq] at hmax3
        linarith
      have hquot : ∀ y ≠ x_m, (u (y, t_m) - u (x_m, t_m)) / ‖x_m - y‖ ^ α ≤
          (v (y_m + (y - x_m), τ_m) - v (y_m, τ_m)) / ‖y_m - (y_m + (y - x_m))‖ ^ α := by
        intro y _
        have hnorm_eq : ‖y_m - (y_m + (y - x_m))‖ = ‖x_m - y‖ := by
          have : y_m - (y_m + (y - x_m)) = x_m - y := by abel
          rw [this]
        rw [hnorm_eq]
        exact div_le_div_of_nonneg_right (htrans y) (Real.rpow_nonneg (norm_nonneg _) α)
      have hpos : nonlocalInfLapPos α u x_m t_m ≤ nonlocalInfLapPos α v y_m τ_m := by
        rw [nonlocalInfLapPos_def, nonlocalInfLapPos_def]
        refine csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y_m + (y - x_m) ≠ y_m := by
          intro h; exact hy (sub_eq_zero.1 (add_eq_left.1 h))
        exact (hquot y hy).trans (le_csSup hbnd_v.1 ⟨y_m + (y - x_m), hy', rfl⟩)
      have hneg : nonlocalInfLapNeg α u x_m t_m ≤ nonlocalInfLapNeg α v y_m τ_m := by
        rw [nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
        refine le_csInf ⟨_, y_m + (y₀ - x_m),
          fun h ↦ hy₀ (sub_eq_zero.1 (add_eq_left.1 h)), rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        let y := x_m + (w - y_m)
        have hy : y ≠ x_m := fun h ↦ hw (sub_eq_zero.1 (add_eq_left.1 h))
        have hw_eq : y_m + (y - x_m) = w := by dsimp [y]; abel
        have h1 := csInf_le hbnd_u.2 ⟨y, hy, rfl⟩
        have h2 := hquot y hy
        rw [hw_eq] at h2
        exact h1.trans h2
      rw [nonlocalInfLap_def, nonlocalInfLap_def]
      linarith
  have hδ_pos_term : 0 < δ / (t_m - T) ^ 2 :=
    div_pos hδ (sq_pos_of_ne_zero (sub_ne_zero.2 ht_m_Ioo.2.ne))
  linarith

end Comparison

end Papers.arxiv_2609_11311
