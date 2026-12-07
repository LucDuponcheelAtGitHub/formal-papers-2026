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

public import Papers.arxiv_2601_05550.CauchyScalingKO
public import Papers.arxiv_2601_05550.Examples
public import Papers.arxiv_2601_05550.KHessian
public import Papers.arxiv_2601_05550.PiKHessian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Corollaries, Positive-Domain Cauchy Extension, and Non-Vacuity Witnesses (`arXiv:2601.05550`)

Formalizes:
1. Positive-domain Cauchy existence via truncation at the initial value `a > 0` (Remark 6.6).
2. Exponential-nonlinearity characterizations across all four Hessian regimes
   (Corollary 6.1, `JTX-Cauchy-2026.01.04.tex:1320`).
3. Nonnegative power-nonlinearity characterizations across all four Hessian regimes via
   power-type scaling and generalized radial barrier comparison
   (Corollary 6.2, `JTX-Cauchy-2026.01.04.tex:1329`).
4. Unconditional concrete non-vacuity witnesses inhabiting every parameter regime and equation
   class in the paper.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Positive-Domain Cauchy Existence (Remark 6.6) -/

private lemma isCauchySolOn_of_trunc {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hsol : IsCauchySolOn C q τ θ a (fun t ↦ g (max t a)) v R) :
    IsCauchySolOn C q τ θ a g v R ∧ ∀ r ∈ Ico 0 R, a ≤ v r := by
  rw [isCauchySolOn_def] at hsol ⊢
  obtain ⟨hR, hc1, hc2, hv0, hd0, hpt⟩ := hsol
  have hv_mono : StrictMonoOn v (Ico 0 R) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 R) hc1.continuousOn fun r hr ↦ by
      rw [interior_Ico] at hr; exact (hpt r hr).2.1
  have hge : ∀ r ∈ Ico 0 R, a ≤ v r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · exact hv0.ge
    · rw [← hv0]; exact (hv_mono ⟨le_rfl, hR⟩ hr hpos).le
  refine ⟨⟨hR, hc1, hc2, hv0, hd0, fun r hr ↦ ?_⟩, hge⟩
  have hrhs : cauchyRHS C q τ θ (fun t ↦ g (max t a)) v r = cauchyRHS C q τ θ g v r := by
    rw [cauchyRHS_def, cauchyRHS_def]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1.le] at hs
    rw [max_eq_left (hge s ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)]
  exact ⟨(hpt r hr).1.trans hrhs, (hpt r hr).2.1, (hpt r hr).2.2⟩

private lemma isEntireCauchySol_of_trunc {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hsol : IsEntireCauchySol C q τ θ a (fun t ↦ g (max t a)) v) :
    IsEntireCauchySol C q τ θ a g v ∧ ∀ r ≥ 0, a ≤ v r := by
  rw [isEntireCauchySol_def] at hsol ⊢
  obtain ⟨hc1, hc2, hv0, hd0, hpt⟩ := hsol
  have hv_mono : StrictMonoOn v (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hc1.continuousOn fun r hr ↦ by
      rw [interior_Ici] at hr; exact (hpt r hr).2.1
  have hge : ∀ r ≥ 0, a ≤ v r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · exact hv0.ge
    · rw [← hv0]; exact (hv_mono self_mem_Ici hr hpos).le
  refine ⟨⟨hc1, hc2, hv0, hd0, fun r hr ↦ ?_⟩, hge⟩
  have hrhs : cauchyRHS C q τ θ (fun t ↦ g (max t a)) v r = cauchyRHS C q τ θ g v r := by
    rw [cauchyRHS_def, cauchyRHS_def]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.le] at hs
    rw [max_eq_left (hge s hs.1)]
  exact ⟨(hpt r hr).1.trans hrhs, (hpt r hr).2.1, (hpt r hr).2.2⟩

/-- Positive-domain extension for the radial Cauchy problem: if `g` is continuous, monotone, and
strictly positive on `(0, +∞)`, then truncating `g` at `a > 0` yields a local solution for `g`
itself bounded below by `a`, and under `τ ≥ θ * q + 1` plus the Keller–Osserman condition for the
truncated nonlinearity, an entire solution for `g` bounded below by `a`. -/
theorem remark_6_6_cauchy_positive {C q τ θ a : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t > 0, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ) (ha : 0 < a) :
    (∃ R > 0, ∃ v : ℝ → ℝ, IsCauchySolOn C q τ θ a g v R ∧ ∀ r ∈ Ico 0 R, a ≤ v r) ∧
      (θ * q + 1 ≤ τ → SatisfiesKO θ (fun t ↦ g (max t a)) →
        ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v ∧ ∀ r ≥ 0, a ≤ v r) := by
  let g_a : ℝ → ℝ := fun t ↦ g (max t a)
  have hga_cont : Continuous g_a := hg_cont.comp (continuous_id.max continuous_const)
  have hga_mono : Monotone g_a := fun _ _ hst ↦ hg_mono (max_le_max_right a hst)
  have hga_pos : ∀ t, 0 < g_a t := fun t ↦ hg_pos (max t a) (lt_of_lt_of_le ha (le_max_right t a))
  refine ⟨?_, fun hτ_ge hKO ↦ ?_⟩
  · obtain ⟨R, hR, v, hsol, _⟩ := theorem_1_1 hga_cont hga_mono hga_pos hq hθ hC hτ a
    obtain ⟨hsol_g, hge⟩ := isCauchySolOn_of_trunc hsol
    exact ⟨R, hR, v, hsol_g, hge⟩
  · obtain ⟨v, hsol⟩ := theorem_1_2_sufficiency hga_cont hga_mono hga_pos hq hθ hC hτ_ge hKO a
    exact ⟨v, isEntireCauchySol_of_trunc hsol⟩

/-! ### 2. Exponential Nonlinearity Characterizations (Corollary 6.1) -/

private lemma exp_props {c : ℝ} (hc : 0 ≤ c) :
    Continuous (fun t : ℝ ↦ Real.exp (c * t)) ∧
      Monotone (fun t : ℝ ↦ Real.exp (c * t)) ∧
      ∀ t : ℝ, 0 < Real.exp (c * t) :=
  ⟨Real.continuous_exp.comp (continuous_const.mul continuous_id),
   fun _ _ hst ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hc),
   fun t ↦ Real.exp_pos (c * t)⟩

private lemma exp_pow_nat_eq (c : ℝ) (k : ℕ) :
    (fun t : ℝ ↦ (Real.exp (c * t)) ^ k) = fun t ↦ Real.exp (((k : ℝ) * c) * t) := by
  funext t; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_rpow_eq (c γ : ℝ) :
    (fun t : ℝ ↦ (Real.exp (c * t)) ^ γ) = fun t ↦ Real.exp ((γ * c) * t) := by
  funext t; rw [← Real.exp_mul]; congr 1; ring

private lemma satisfiesKO_exp_pow_nat_iff {k : ℕ} (hk1 : 1 ≤ k) {θ c : ℝ}
    (hθ : 0 < θ) (hc : 0 ≤ c) :
    SatisfiesKO θ (fun t ↦ (Real.exp (c * t)) ^ k) ↔ c = 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  rw [exp_pow_nat_eq, satisfiesKO_exp_iff hθ (mul_nonneg hk_pos.le hc)]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hk_pos.ne', fun h ↦ by simp [h]⟩

private lemma satisfiesKOWeighted_exp_pow_nat_iff {k : ℕ} (hk1 : 1 ≤ k) {θ κ c : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hc : 0 ≤ c) :
    SatisfiesKOWeighted θ κ (fun t ↦ (Real.exp (c * t)) ^ k) ↔ c = 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  rw [exp_pow_nat_eq, satisfiesKOWeighted_exp_iff hθ hκ (mul_nonneg hk_pos.le hc)]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hk_pos.ne', fun h ↦ by simp [h]⟩

private lemma satisfiesKO_exp_rpow_iff {θ γ c : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hc : 0 ≤ c) :
    SatisfiesKO θ (fun t ↦ (Real.exp (c * t)) ^ γ) ↔ c = 0 := by
  rw [exp_rpow_eq, satisfiesKO_exp_iff hθ (mul_nonneg hγ.le hc)]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hγ.ne', fun h ↦ by simp [h]⟩

private lemma satisfiesKOWeighted_exp_rpow_iff {θ κ γ c : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hγ : 0 < γ) (hc : 0 ≤ c) :
    SatisfiesKOWeighted θ κ (fun t ↦ (Real.exp (c * t)) ^ γ) ↔ c = 0 := by
  rw [exp_rpow_eq, satisfiesKOWeighted_exp_iff hθ hκ (mul_nonneg hγ.le hc)]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hγ.ne', fun h ↦ by simp [h]⟩

private lemma half_subcritical_weight {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s / 2 ∈ Ioo 0 s ∧ 0 < (1 - s / 2) / (s - s / 2) :=
  ⟨⟨by linarith, by linarith⟩, div_pos (by linarith) (by linarith)⟩

/-- Exponential-nonlinearity characterization for the $p$-$k$-Hessian equation in the supercritical
weight range `α ≥ 1 / k - 1`: an entire nontrivial admissible subsolution exists iff `c = 0`. -/
theorem corollary_1_1_kHessian_4_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β c : ℝ} (hp : 1 < p) (hα : 1 / (k : ℝ) - 1 ≤ α) (hβ : β < p - 1) (hc : 0 ≤ c) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsEntireKHessianSubsolC2 k p α β (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          IsEntireKHessianSubsolW2 k p α β δ hδ1.le (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) := by
  obtain ⟨hf_cont, hf_mono, hf_pos⟩ := exp_props hc
  have hθ : 0 < (k : ℝ) * (p - β - 1) := mul_pos (Nat.cast_pos.mpr hk1) (by linarith)
  have h41 := theorem_4_1 (n := n) (k := k) hk1 hkn hp hα hβ hf_cont hf_mono hf_pos
  have hko := satisfiesKO_exp_pow_nat_iff hk1 hθ hc
  exact ⟨fun hp_le ↦ (h41.1 hp_le).trans hko,
    fun hp_gt hαβ δ hδ1 hδ2 ↦ (h41.2 hp_gt hαβ δ hδ1 hδ2).trans hko⟩

/-- Exponential-nonlinearity characterization for the $p$-$k$-Hessian equation in the subcritical
weight range `-1 < α < 1 / k - 1`: an entire nontrivial admissible subsolution exists iff
`c = 0`. -/
theorem corollary_1_1_kHessian_4_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β c : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (hα_hi : α < 1 / (k : ℝ) - 1)
    (hβ : β < p - 1) (hc : 0 ≤ c) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsEntireKHessianSubsolC2 k p α β (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          IsEntireKHessianSubsolW2 k p α β δ hδ1.le (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) := by
  obtain ⟨hf_cont, hf_mono, hf_pos⟩ := exp_props hc
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hθ : 0 < (k : ℝ) * (p - β - 1) := mul_pos hk_pos (by linarith)
  have hs0 : 0 < (k : ℝ) * (α + 1) := mul_pos hk_pos (by linarith)
  have hs1 : (k : ℝ) * (α + 1) < 1 := by
    have := mul_lt_mul_of_pos_left (show α + 1 < 1 / (k : ℝ) by linarith) hk_pos
    rwa [mul_one_div_cancel hk_pos.ne'] at this
  obtain ⟨hε, hκ⟩ := half_subcritical_weight hs0 hs1
  have hko := satisfiesKO_exp_pow_nat_iff hk1 hθ hc
  have hkow := satisfiesKOWeighted_exp_pow_nat_iff hk1 hθ hκ hc
  refine ⟨fun hp_le ↦ ⟨fun hex ↦ hko.mp (theorem_4_2_b hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos (Or.inl ⟨hp_le, hex⟩)), fun hc0 ↦ ?_⟩,
    fun hp_gt hαβ δ hδ1 hδ2 ↦ ⟨fun hex ↦ hko.mp (theorem_4_2_b hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos (Or.inr ⟨hp_gt, hαβ, δ, hδ1, hδ2, hex⟩)), fun hc0 ↦ ?_⟩⟩
  · obtain ⟨u, _, _, _, _, hC2, _⟩ := theorem_4_2_a (n := n) hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos ⟨_, hε, hkow.mpr hc0⟩
    exact ⟨u, hC2 hp_le⟩
  · obtain ⟨u, _, _, _, _, _, hW2⟩ := theorem_4_2_a (n := n) hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos ⟨_, hε, hkow.mpr hc0⟩
    exact ⟨u, hW2 hp_gt hαβ δ hδ1 hδ2⟩

/-- Exponential-nonlinearity characterization for the $p$-$\Pi_k$-Hessian equation in the
supercritical weight range `α ≥ k / n - 1`: an entire nontrivial admissible subsolution exists iff
`c = 0`. -/
theorem corollary_1_1_piKHessian_5_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β c : ℝ} (hp : 1 < p) (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < p - 1) (hc : 0 ≤ c) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsEntirePiKHessianSubsolC2 k p α β (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) := by
  obtain ⟨hf_cont, hf_mono, hf_pos⟩ := exp_props hc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hθ : 0 < (n : ℝ) * (p - β - 1) / k := div_pos (mul_pos hn_pos (by linarith)) hk_pos
  have h51 := theorem_5_1 (n := n) (k := k) hk1 hkn hp hα hβ hf_cont hf_mono hf_pos
  have hko := satisfiesKO_exp_rpow_iff hθ (div_pos hn_pos hk_pos) hc
  exact ⟨fun hp_le ↦ (h51.1 hp_le).trans hko,
    fun hp_gt hαβ δ hδ1 hδ2 ↦ (h51.2 hp_gt hαβ δ hδ1 hδ2).trans hko⟩

/-- Exponential-nonlinearity characterization for the $p$-$\Pi_k$-Hessian equation in the
subcritical weight range `-1 < α < k / n - 1`: an entire nontrivial admissible subsolution exists
iff `c = 0`. -/
theorem corollary_1_1_piKHessian_5_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β c : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (hα_hi : α < (k : ℝ) / n - 1)
    (hβ : β < p - 1) (hc : 0 ≤ c) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsEntirePiKHessianSubsolC2 k p α β (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le (fun t ↦ Real.exp (c * t)) u) ↔ c = 0)) := by
  obtain ⟨hf_cont, hf_mono, hf_pos⟩ := exp_props hc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hθ : 0 < (n : ℝ) * (p - β - 1) / k := div_pos (mul_pos hn_pos (by linarith)) hk_pos
  have hs0 : 0 < (n : ℝ) * (α + 1) / k := div_pos (mul_pos hn_pos (by linarith)) hk_pos
  have hs1 : (n : ℝ) * (α + 1) / k < 1 := by
    rw [div_lt_one hk_pos]
    have := mul_lt_mul_of_pos_left (show α + 1 < (k : ℝ) / n by linarith) hn_pos
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  obtain ⟨hε, hκ⟩ := half_subcritical_weight hs0 hs1
  have hko := satisfiesKO_exp_rpow_iff hθ (div_pos hn_pos hk_pos) hc
  have hkow := satisfiesKOWeighted_exp_rpow_iff hθ hκ (div_pos hn_pos hk_pos) hc
  refine ⟨fun hp_le ↦ ⟨fun hex ↦ hko.mp (theorem_5_2_b hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos (Or.inl ⟨hp_le, hex⟩)), fun hc0 ↦ ?_⟩,
    fun hp_gt hαβ δ hδ1 hδ2 ↦ ⟨fun hex ↦ hko.mp (theorem_5_2_b hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos (Or.inr ⟨hp_gt, hαβ, δ, hδ1, hδ2, hex⟩)), fun hc0 ↦ ?_⟩⟩
  · obtain ⟨u, _, _, _, _, hC2, _⟩ := theorem_5_2_a (n := n) hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos ⟨_, hε, hkow.mpr hc0⟩
    exact ⟨u, hC2 hp_le⟩
  · obtain ⟨u, _, _, _, _, _, hW2⟩ := theorem_5_2_a (n := n) hk1 hkn hp hα_lo hα_hi hβ
      hf_cont hf_mono hf_pos ⟨_, hε, hkow.mpr hc0⟩
    exact ⟨u, hW2 hp_gt hαβ δ hδ1 hδ2⟩

/-! ### 3. Power Nonlinearity Characterizations (Corollary 6.2) -/

/-- Nonnegative power nonlinearity `f(t) = t^d` for `t > 0` and `0` for `t ≤ 0`. -/
def powerRHS (d t : ℝ) : ℝ := if 0 < t then t ^ d else 0

/-- Definitional unfolding of `powerRHS`. -/
theorem powerRHS_def (d t : ℝ) : powerRHS d t = if 0 < t then t ^ d else 0 := by rw [powerRHS]

private lemma trunc_power_props {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    Continuous (fun t : ℝ ↦ (max t a) ^ d) ∧
      Monotone (fun t : ℝ ↦ (max t a) ^ d) ∧
      ∀ t : ℝ, 0 < (max t a) ^ d :=
  ⟨(continuous_id.max continuous_const).rpow_const fun t ↦
      Or.inl (lt_of_lt_of_le ha (le_max_right t a)).ne',
   fun s _ hst ↦ Real.rpow_le_rpow (ha.le.trans (le_max_right s a)) (max_le_max_right a hst) hd,
   fun t ↦ Real.rpow_pos_of_pos (lt_of_lt_of_le ha (le_max_right t a)) d⟩

private lemma trunc_power_pow_nat_eq (a d : ℝ) (ha : 0 < a) (k : ℕ) :
    (fun t : ℝ ↦ ((max t a) ^ d) ^ k) = fun t ↦ (max t a) ^ ((k : ℝ) * d) := by
  funext t
  rw [← Real.rpow_natCast ((max t a) ^ d) k, ← Real.rpow_mul (ha.le.trans (le_max_right t a)),
    mul_comm]

private lemma trunc_power_rpow_eq (a d γ : ℝ) (ha : 0 < a) :
    (fun t : ℝ ↦ ((max t a) ^ d) ^ γ) = fun t ↦ (max t a) ^ (γ * d) := by
  funext t
  rw [← Real.rpow_mul (ha.le.trans (le_max_right t a)), mul_comm]

private lemma trunc_power_eq_powerRHS {a d t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    (max t a) ^ d = powerRHS d t := by
  rw [max_eq_left ht, powerRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le ha ht) h]

private lemma exists_pos_val_of_nonneg_nontrivial {n : ℕ} {u : Euc n → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hnt : ∃ x y, u x ≠ u y) : ∃ x₁ : Euc n, 0 < u x₁ := by
  obtain ⟨x, y, hxy⟩ := hnt
  rcases eq_or_lt_of_le (hu_nn x) with hx0 | hx_pos
  · rcases eq_or_lt_of_le (hu_nn y) with hy0 | hy_pos
    · exact absurd (hx0.symm.trans hy0) hxy
    · exact ⟨y, hy_pos⟩
  · exact ⟨x, hx_pos⟩

private lemma exists_blowup_power_barrier {C q τ θ γ r₁ M : ℝ}
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ) (hγ : θ < γ)
    (hr₁ : 0 ≤ r₁) (hM : 0 < M) :
    ∃ a > 0, ∃ R > 0, ∃ v : ℝ → ℝ,
      IsCauchySolOn C q τ θ a (fun t ↦ (max t a) ^ γ) v R ∧
      Tendsto v (𝓝[<] R) atTop ∧ r₁ < R ∧ v r₁ < M := by
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := trunc_power_props one_pos (by linarith : 0 ≤ γ)
  have hnotKO := not_satisfiesKO_rpow_of_gt hθ hγ
  have hblow_ex : ∃ R₁ : ℝ, ∃ v₁ : ℝ → ℝ,
      IsCauchySolOn C q τ θ 1 (fun t ↦ (max t 1) ^ γ) v₁ R₁ ∧ Tendsto v₁ (𝓝[<] R₁) atTop := by
    rcases exists_maximal_cauchy_solution hg_cont hg_mono hg_pos hq hθ hC hτ 1 with
      ⟨v, hsol⟩ | hblow
    · exfalso
      rcases le_or_gt (θ * q + 1) τ with hge | hlt
      · exact hnotKO (theorem_1_2_necessity hg_cont hg_mono hg_pos hq hθ hC hge ⟨1, v, hsol⟩)
      · exact hnotKO (theorem_1_3_b hg_cont hg_mono hg_pos hq hθ hC (by linarith) (by linarith)
          ⟨1, v, hsol⟩)
    · exact hblow
  obtain ⟨R₁, v₁, hsol₁, hblow₁⟩ := hblow_ex
  have hsol₁' := hsol₁; rw [isCauchySolOn_def] at hsol₁'
  obtain ⟨hR₁, hc1₁, _, hv₁0, _, hpt₁⟩ := hsol₁'
  have hv₁_mono : MonotoneOn v₁ (Ico 0 R₁) :=
    (strictMonoOn_of_deriv_pos (convex_Ico 0 R₁) hc1₁.continuousOn fun r hr ↦ by
      rw [interior_Ico] at hr; exact (hpt₁ r hr).2.1).monotoneOn
  set R₂ : ℝ := R₁ / 2
  have hR₂_pos : 0 < R₂ := half_pos hR₁
  have hR₂_mem : R₂ ∈ Ico 0 R₁ := ⟨hR₂_pos.le, half_lt_self hR₁⟩
  have hK_ge1 : 1 ≤ v₁ R₂ := by rw [← hv₁0]; exact hv₁_mono ⟨le_rfl, hR₁⟩ hR₂_mem hR₂_pos.le
  have hK_pos : 0 < v₁ R₂ := by linarith
  set e : ℝ := (γ - θ) / (τ - θ * q + θ)
  have he_pos : 0 < e := div_pos (by linarith) (by nlinarith)
  set a : ℝ := min (M / (2 * v₁ R₂)) ((R₂ / (2 * (r₁ + 1))) ^ (1 / e))
  have ha_pos : 0 < a := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  set lam : ℝ := a ^ e
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos ha_pos e
  have hlam_le : lam ≤ R₂ / (2 * (r₁ + 1)) := by
    have h1 := Real.rpow_le_rpow ha_pos.le (min_le_right _ _) he_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel he_pos.ne', Real.rpow_one] at h1
  have hlamr₁_lt_R₂ : lam * r₁ < R₂ := by
    have hmul : lam * r₁ ≤ R₂ / (2 * (r₁ + 1)) * r₁ := mul_le_mul_of_nonneg_right hlam_le hr₁
    have hlt : R₂ / (2 * (r₁ + 1)) * r₁ < R₂ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    exact lt_of_le_of_lt hmul hlt
  have hlamr₁_lt_R₁ : lam * r₁ < R₁ := hlamr₁_lt_R₂.trans (half_lt_self hR₁)
  obtain ⟨hsol_a, hblow_a, _⟩ := cauchy_scaling_power hq hθ hC hτ ha_pos hsol₁ hblow₁
  refine ⟨a, ha_pos, R₁ / lam, div_pos hR₁ hlam_pos, fun r ↦ a * v₁ (lam * r), hsol_a, hblow_a,
    (lt_div_iff₀' hlam_pos).mpr hlamr₁_lt_R₁, ?_⟩
  have hv₁_le : v₁ (lam * r₁) ≤ v₁ R₂ :=
    hv₁_mono ⟨mul_nonneg hlam_pos.le hr₁, hlamr₁_lt_R₁⟩ hR₂_mem hlamr₁_lt_R₂.le
  have ha_le : a ≤ M / (2 * v₁ R₂) := min_le_left _ _
  have hmul : a * v₁ R₂ ≤ M / 2 := by
    have := mul_le_mul_of_nonneg_right ha_le hK_pos.le
    rwa [show M / (2 * v₁ R₂) * v₁ R₂ = M / 2 by field_simp [hK_pos.ne']] at this
  nlinarith

private lemma exists_entire_cauchy_trunc_power_one {C q τ θ γ : ℝ}
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ θ) :
    ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ 1 (fun t ↦ (max t 1) ^ γ) v ∧ ∀ r ≥ 0, 1 ≤ v r := by
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := trunc_power_props one_pos hγ0
  have hex : ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ 1 (fun t ↦ (max t 1) ^ γ) v := by
    rcases le_or_gt (θ * q + 1) τ with hge | hlt
    · exact theorem_1_2_sufficiency hg_cont hg_mono hg_pos hq hθ hC hge
        ((satisfiesKO_rpow_iff hθ hγ0).mpr hγ) 1
    · obtain ⟨hε, hκ⟩ := half_subcritical_weight (by linarith : 0 < τ - θ * q) (by linarith)
      obtain ⟨v, hsol, _⟩ := theorem_1_3_a hg_cont hg_mono hg_pos hq hθ hC (by linarith)
        (by linarith) ⟨(τ - θ * q) / 2, hε, (satisfiesKOWeighted_rpow_iff hθ hκ hγ0).mpr hγ⟩ 1
      exact ⟨v, hsol⟩
  obtain ⟨v, hsol⟩ := hex
  have hsol' := hsol; rw [isEntireCauchySol_def] at hsol'
  have hv_mono : StrictMonoOn v (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hsol'.1.continuousOn fun r hr ↦ by
      rw [interior_Ici] at hr; exact (hsol'.2.2.2.2 r hr).2.1
  refine ⟨v, hsol, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact hsol'.2.2.1.ge
  · rw [← hsol'.2.2.1]; exact (hv_mono self_mem_Ici hr hpos).le

private lemma kHessian_powerRHS_necessity {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {u : Euc n → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hnt : ∃ x y, u x ≠ u y)
    (hpde : ∀ x : Euc n, x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      ‖x‖ ^ α * ‖gradient u x‖ ^ β * powerRHS d (u x) ≤ normalizedSK k (pHessianMatrix p u x)) :
    d ≤ p - β - 1 := by
  by_contra hgt; push Not at hgt
  have hn : 1 ≤ n := hk1.trans hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_pos : 0 < d := by linarith
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  obtain ⟨x₁, hx₁_pos⟩ := exists_pos_val_of_nonneg_nontrivial hu_nn hnt
  have hγ : kHessianTheta k p β < (k : ℝ) * d := by
    rw [kHessianTheta_def]; exact mul_lt_mul_of_pos_left hgt hk_pos
  obtain ⟨a, ha_pos, R, _, v, hsol, hblow, hx₁_lt_R, hv_lt⟩ :=
    exists_blowup_power_barrier hq hθ hC hτ hγ (norm_nonneg x₁) hx₁_pos
  rw [kHessianC_def, kHessianQ_def, kHessianTau_def, kHessianTheta_def,
    ← trunc_power_pow_nat_eq a d ha_pos k] at hsol
  obtain ⟨hf_cont, hf_mono, hf_pos⟩ := trunc_power_props ha_pos hd_pos.le
  have hcomp := kHessian_radial_comparison_ge_init hn hk1 hkn hp hα hβ hf_cont hf_mono hf_pos
    (fun t ht ↦ (trunc_power_eq_powerRHS ha_pos ht.le).le) hsol hblow hu1 hu2 hpde x₁
    (by rwa [Metric.mem_ball, dist_zero_right])
  linarith

private lemma kHessian_powerRHS_sufficiency {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hd0 : 0 ≤ d)
    (hd : d ≤ p - β - 1) :
    ∃ u : Euc n → ℝ, (∀ x, 0 ≤ u x) ∧
      (p ≤ α + β + 2 → IsEntireKHessianSubsolC2 k p α β (powerRHS d) u) ∧
      (α + β + 2 < p → ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        IsEntireKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  have hγ_le : (k : ℝ) * d ≤ kHessianTheta k p β := by
    rw [kHessianTheta_def]; exact mul_le_mul_of_nonneg_left hd hk_pos.le
  obtain ⟨v, hsol, hv_ge1⟩ := exists_entire_cauchy_trunc_power_one hq hθ hC hτ
    (mul_nonneg hk_pos.le hd0) hγ_le
  rw [← trunc_power_pow_nat_eq 1 d one_pos k] at hsol
  obtain ⟨hf_cont, _, hf_pos⟩ := trunc_power_props one_pos hd0
  have hrad := radial_entire_kHessian_solution hk1 hkn hp hα hβ hf_cont hf_pos hsol
  refine ⟨fun x ↦ v ‖x‖, fun x ↦ by linarith [hv_ge1 ‖x‖ (norm_nonneg x)], fun hp_le ↦ ?_,
    fun hp_gt δ hδ1 hδ2 ↦ ?_⟩
  · have hC2 := hrad.2.2.2.2.1 hp_le; rw [isEntireKHessianSubsolC2_def] at hC2 ⊢
    exact ⟨hC2.1, hC2.2.1, fun x hx ↦ ⟨(hC2.2.2 x hx).1, (hC2.2.2 x hx).2.1, by
      rw [← trunc_power_eq_powerRHS one_pos (hv_ge1 ‖x‖ (norm_nonneg x))]
      exact (hC2.2.2 x hx).2.2⟩⟩
  · have hW2 := hrad.2.2.2.2.2 hp_gt δ hδ1 hδ2; rw [isEntireKHessianSubsolW2_def] at hW2 ⊢
    exact ⟨hW2.1, hW2.2.1, hW2.2.2.1, hW2.2.2.2.1, fun x hx ↦
      ⟨(hW2.2.2.2.2 x hx).1, (hW2.2.2.2.2 x hx).2.1, by
        rw [← trunc_power_eq_powerRHS one_pos (hv_ge1 ‖x‖ (norm_nonneg x))]
        exact (hW2.2.2.2.2 x hx).2.2⟩⟩

private lemma kHessian_powerRHS_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hd0 : 0 ≤ d) :
    (p ≤ α + β + 2 →
      ((∃ u : Euc n → ℝ, (∀ x, 0 ≤ u x) ∧
        IsEntireKHessianSubsolC2 k p α β (powerRHS d) u) ↔ d ≤ p - β - 1)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : Euc n → ℝ, (∀ x, 0 ≤ u x) ∧
          IsEntireKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) ↔ d ≤ p - β - 1)) := by
  refine ⟨fun hp_le ↦ ⟨fun ⟨u, hu_nn, hu⟩ ↦ ?_, fun hd ↦ ?_⟩,
    fun hp_gt _ δ hδ1 hδ2 ↦ ⟨fun ⟨u, hu_nn, hu⟩ ↦ ?_, fun hd ↦ ?_⟩⟩
  · rw [isEntireKHessianSubsolC2_def] at hu
    exact kHessian_powerRHS_necessity hk1 hkn hp hα hβ hu_nn (hu.1.of_le (by decide))
      hu.1.contDiffOn hu.2.1 hu.2.2
  · obtain ⟨u, hu_nn, hC2, _⟩ := kHessian_powerRHS_sufficiency (n := n) hk1 hkn hp hα hβ hd0 hd
    exact ⟨u, hu_nn, hC2 hp_le⟩
  · rw [isEntireKHessianSubsolW2_def] at hu
    exact kHessian_powerRHS_necessity hk1 hkn hp hα hβ hu_nn hu.1 hu.2.1 hu.2.2.2.1 hu.2.2.2.2
  · obtain ⟨u, hu_nn, _, hW2⟩ := kHessian_powerRHS_sufficiency (n := n) hk1 hkn hp hα hβ hd0 hd
    exact ⟨u, hu_nn, hW2 hp_gt δ hδ1 hδ2⟩

private lemma piKHessian_powerRHS_necessity {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {u : Euc n → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hnt : ∃ x y, u x ≠ u y)
    (hpde : ∀ x : Euc n, x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧
        ‖x‖ ^ α * ‖gradient u x‖ ^ β * powerRHS d (u x) ≤ normalizedPiKVec k lam) :
    d ≤ p - β - 1 := by
  by_contra hgt; push Not at hgt
  have hn : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_pos : 0 < d := by linarith
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ
  obtain ⟨x₁, hx₁_pos⟩ := exists_pos_val_of_nonneg_nontrivial hu_nn hnt
  have hγ : (n : ℝ) * (p - β - 1) / k < (n : ℝ) / k * d := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hgt hn_pos) hk_pos
  obtain ⟨a, ha_pos, R, _, v, hsol, hblow, hx₁_lt_R, hv_lt⟩ :=
    exists_blowup_power_barrier hq hθ hC hτ hγ (norm_nonneg x₁) hx₁_pos
  rw [← trunc_power_rpow_eq a d ((n : ℝ) / k) ha_pos] at hsol
  obtain ⟨hf_cont, hf_mono, hf_pos⟩ := trunc_power_props ha_pos hd_pos.le
  have hcomp := piKHessian_radial_comparison_ge_init hn hk1 hkn hp hα hβ hf_cont hf_mono hf_pos
    (fun t ht ↦ (trunc_power_eq_powerRHS ha_pos ht.le).le) hsol hblow hu1 hu2 hpde x₁
    (by rwa [Metric.mem_ball, dist_zero_right])
  linarith

private lemma piKHessian_powerRHS_sufficiency {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hd0 : 0 ≤ d)
    (hd : d ≤ p - β - 1) :
    ∃ u : Euc n → ℝ, (∀ x, 0 ≤ u x) ∧
      (p ≤ α + β + 2 → IsEntirePiKHessianSubsolC2 k p α β (powerRHS d) u) ∧
      (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
        ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  obtain ⟨hC, hq, hθ, hτ⟩ := piKHessian_params_bounds hk1 hkn hp hα hβ
  have hγ_le : (n : ℝ) / k * d ≤ (n : ℝ) * (p - β - 1) / k := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hn_pos.le) hk_pos.le
  obtain ⟨v, hsol, hv_ge1⟩ := exists_entire_cauchy_trunc_power_one hq hθ hC hτ
    (mul_nonneg (div_pos hn_pos hk_pos).le hd0) hγ_le
  rw [← trunc_power_rpow_eq 1 d ((n : ℝ) / k) one_pos] at hsol
  obtain ⟨hf_cont, _, hf_pos⟩ := trunc_power_props one_pos hd0
  refine ⟨fun x ↦ v ‖x‖, fun x ↦ by linarith [hv_ge1 ‖x‖ (norm_nonneg x)], fun hp_le ↦ ?_,
    fun hp_gt hαβ δ hδ1 hδ2 ↦ ?_⟩
  · have hC2 := isEntirePiKHessianSubsolC2_of_isEntireCauchySol hk1 hkn hp hα hβ hp_le
      hf_cont hf_pos hsol
    rw [isEntirePiKHessianSubsolC2_def] at hC2 ⊢
    refine ⟨hC2.1, hC2.2.1, fun x hx ↦ ?_⟩
    obtain ⟨hdiff, lam, hEig, hcone, hineq⟩ := hC2.2.2 x hx
    exact ⟨hdiff, lam, hEig, hcone, by
      rwa [← trunc_power_eq_powerRHS one_pos (hv_ge1 ‖x‖ (norm_nonneg x))]⟩
  · have hW2 := isEntirePiKHessianSubsolW2_of_isEntireCauchySol hk1 hkn hp hα hβ hp_gt hαβ
      hδ1 hδ2 hf_cont hf_pos hsol
    rw [isEntirePiKHessianSubsolW2_def] at hW2 ⊢
    refine ⟨hW2.1, hW2.2.1, hW2.2.2.1, hW2.2.2.2.1, fun x hx ↦ ?_⟩
    obtain ⟨hdiff, lam, hEig, hcone, hineq⟩ := hW2.2.2.2.2 x hx
    exact ⟨hdiff, lam, hEig, hcone, by
      rwa [← trunc_power_eq_powerRHS one_pos (hv_ge1 ‖x‖ (norm_nonneg x))]⟩

private lemma piKHessian_powerRHS_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hd0 : 0 ≤ d) :
    (p ≤ α + β + 2 →
      ((∃ u : Euc n → ℝ, (∀ x, 0 ≤ u x) ∧
        IsEntirePiKHessianSubsolC2 k p α β (powerRHS d) u) ↔ d ≤ p - β - 1)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : Euc n → ℝ, (∀ x, 0 ≤ u x) ∧
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) ↔ d ≤ p - β - 1)) := by
  refine ⟨fun hp_le ↦ ⟨fun ⟨u, hu_nn, hu⟩ ↦ ?_, fun hd ↦ ?_⟩,
    fun hp_gt hαβ δ hδ1 hδ2 ↦ ⟨fun ⟨u, hu_nn, hu⟩ ↦ ?_, fun hd ↦ ?_⟩⟩
  · rw [isEntirePiKHessianSubsolC2_def] at hu
    exact piKHessian_powerRHS_necessity hk1 hkn hp hα hβ hu_nn (hu.1.of_le (by decide))
      hu.1.contDiffOn hu.2.1 hu.2.2
  · obtain ⟨u, hu_nn, hC2, _⟩ := piKHessian_powerRHS_sufficiency (n := n) hk1 hkn hp hα hβ hd0 hd
    exact ⟨u, hu_nn, hC2 hp_le⟩
  · rw [isEntirePiKHessianSubsolW2_def] at hu
    exact piKHessian_powerRHS_necessity hk1 hkn hp hα hβ hu_nn hu.1 hu.2.1 hu.2.2.2.1 hu.2.2.2.2
  · obtain ⟨u, hu_nn, _, hW2⟩ := piKHessian_powerRHS_sufficiency (n := n) hk1 hkn hp hα hβ hd0 hd
    exact ⟨u, hu_nn, hW2 hp_gt hαβ δ hδ1 hδ2⟩

/-- Power-nonlinearity characterization for the $p$-$k$-Hessian equation in the supercritical weight
range `α ≥ 1 / k - 1`: a nonnegative entire nontrivial admissible subsolution exists iff
`d ≤ p - β - 1`. -/
theorem corollary_1_2_kHessian_4_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : 1 / (k : ℝ) - 1 ≤ α) (hβ : β < p - 1) (hd0 : 0 ≤ d) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
        IsEntireKHessianSubsolC2 k p α β (powerRHS d) u) ↔ d ≤ p - β - 1)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
          IsEntireKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) ↔ d ≤ p - β - 1)) :=
  kHessian_powerRHS_iff hk1 hkn hp
    (by linarith [one_div_pos.mpr (Nat.cast_pos.mpr hk1 : (0 : ℝ) < k)]) hβ hd0

/-- Power-nonlinearity characterization for the $p$-$k$-Hessian equation in the subcritical weight
range `-1 < α < 1 / k - 1`: a nonnegative entire nontrivial admissible subsolution exists iff
`d ≤ p - β - 1`. -/
theorem corollary_1_2_kHessian_4_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (_hα_hi : α < 1 / (k : ℝ) - 1)
    (hβ : β < p - 1) (hd0 : 0 ≤ d) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
        IsEntireKHessianSubsolC2 k p α β (powerRHS d) u) ↔ d ≤ p - β - 1)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
          IsEntireKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) ↔ d ≤ p - β - 1)) :=
  kHessian_powerRHS_iff hk1 hkn hp hα_lo hβ hd0

/-- Power-nonlinearity characterization for the $p$-$\Pi_k$-Hessian equation in the supercritical
weight range `α ≥ k / n - 1`: a nonnegative entire nontrivial admissible subsolution exists iff
`d ≤ p - β - 1`. -/
theorem corollary_1_2_piKHessian_5_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα : (k : ℝ) / n - 1 ≤ α) (hβ : β < p - 1) (hd0 : 0 ≤ d) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
        IsEntirePiKHessianSubsolC2 k p α β (powerRHS d) u) ↔ d ≤ p - β - 1)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) ↔ d ≤ p - β - 1)) := by
  have hkn_pos : (0 : ℝ) < (k : ℝ) / n :=
    div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (hk1.trans hkn))
  exact piKHessian_powerRHS_iff hk1 hkn hp (by linarith) hβ hd0

/-- Power-nonlinearity characterization for the $p$-$\Pi_k$-Hessian equation in the subcritical
weight range `-1 < α < k / n - 1`: a nonnegative entire nontrivial admissible subsolution exists
iff `d ≤ p - β - 1`. -/
theorem corollary_1_2_piKHessian_5_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β d : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (_hα_hi : α < (k : ℝ) / n - 1)
    (hβ : β < p - 1) (hd0 : 0 ≤ d) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
        IsEntirePiKHessianSubsolC2 k p α β (powerRHS d) u) ↔ d ≤ p - β - 1)) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ u x) ∧
          IsEntirePiKHessianSubsolW2 k p α β δ hδ1.le (powerRHS d) u) ↔ d ≤ p - β - 1)) :=
  piKHessian_powerRHS_iff hk1 hkn hp hα_lo hβ hd0

/-! ### 4. Unconditional Concrete Non-Vacuity Witnesses -/

/-- Unconditional concrete non-vacuity witnesses inhabiting every main theorem and corollary regime
on concrete non-degenerate real objects (`n = 2`, `k = 1`, constant, exponential, and power
nonlinearities across supercritical/subcritical `α` and `C^2`/`W^{2,δ}_{loc}` regimes). -/
theorem nonvacuity_witnesses :
    (∃ R > 0, ∃ v : ℝ → ℝ, IsCauchySolOn 1 1 2 1 0 (fun _ ↦ 1) v R) ∧
    (∃ v : ℝ → ℝ, IsEntireCauchySol 1 1 2 1 0 (fun _ ↦ 1) v) ∧
    (¬ ∃ v : ℝ → ℝ, IsEntireCauchySol 1 1 2 1 0 Real.exp v) ∧
    (∃ v : ℝ → ℝ, IsEntireCauchySol 1 1 (3 / 2) 1 0 (fun _ ↦ 1) v) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsEntireKHessianSubsolC2 1 2 0 0 (fun _ ↦ 1) u) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsEntireKHessianSubsolC2 1 2 0 0 Real.exp u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntireKHessianSubsolW2 1 11 0 8 (3 / 2) (by norm_num) (fun _ ↦ 1) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntireKHessianSubsolC2 1 2 (-(3 / 4)) (3 / 4) (fun _ ↦ 1) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntireKHessianSubsolW2 1 6 (-(3 / 4)) 4 (7 / 6) (by norm_num) (fun _ ↦ 1) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsEntirePiKHessianSubsolC2 1 2 0 0 (fun _ ↦ 1) u) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsEntirePiKHessianSubsolC2 1 2 0 0 Real.exp u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntirePiKHessianSubsolW2 1 11 0 8 (3 / 2) (by norm_num) (fun _ ↦ 1) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntirePiKHessianSubsolC2 1 2 (-(3 / 4)) (3 / 4) (fun _ ↦ 1) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntirePiKHessianSubsolW2 1 6 (-(3 / 4)) 4 (7 / 6) (by norm_num) (fun _ ↦ 1) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x, 0 ≤ u x) ∧
      IsEntireKHessianSubsolC2 1 2 0 0 (powerRHS 1) u) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x, 0 ≤ u x) ∧
      IsEntireKHessianSubsolC2 1 2 0 0 (powerRHS 2) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x, 0 ≤ u x) ∧
      IsEntirePiKHessianSubsolC2 1 2 0 0 (powerRHS 1) u) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x, 0 ≤ u x) ∧
      IsEntirePiKHessianSubsolC2 1 2 0 0 (powerRHS 2) u) := by
  have h1_eq : (fun _ : ℝ ↦ (1 : ℝ)) = fun t ↦ Real.exp (0 * t) := funext fun _ ↦ by simp
  have hexp_eq : Real.exp = fun t ↦ Real.exp (1 * t) := funext fun _ ↦ by simp
  have hko1 : SatisfiesKO 1 (fun _ ↦ 1) := by
    rw [h1_eq]; exact (satisfiesKO_exp_iff one_pos le_rfl).mpr rfl
  have hkow1 : SatisfiesKOWeighted 1 ((1 - (1 / 4 : ℝ)) / ((3 / 2 : ℝ) - 1 * 1 - 1 / 4))
      (fun _ ↦ 1) := by
    rw [h1_eq]; exact (satisfiesKOWeighted_exp_iff one_pos (by norm_num) le_rfl).mpr rfl
  have hnot_ko_exp : ¬ SatisfiesKO 1 Real.exp := by
    rw [hexp_eq, satisfiesKO_exp_iff one_pos zero_le_one]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨R, hR, v, hsol, _⟩ := theorem_1_1 (C := 1) (q := 1) (τ := 2) (θ := 1)
      continuous_const monotone_const (fun _ ↦ one_pos) zero_le_one one_pos one_pos (by norm_num) 0
    exact ⟨R, hR, v, hsol⟩
  · exact theorem_1_2_sufficiency continuous_const monotone_const (fun _ ↦ one_pos)
      zero_le_one one_pos one_pos (by norm_num) hko1 0
  · intro ⟨v, hv⟩
    exact hnot_ko_exp (theorem_1_2_necessity Real.continuous_exp Real.exp_monotone Real.exp_pos
      zero_le_one one_pos one_pos (by norm_num) ⟨0, v, hv⟩)
  · obtain ⟨v, hv, _⟩ := theorem_1_3_a (C := 1) (q := 1) (τ := 3 / 2) (θ := 1)
      continuous_const monotone_const (fun _ ↦ one_pos) zero_le_one one_pos one_pos
      (by norm_num) (by norm_num) ⟨1 / 4, by norm_num, hkow1⟩ 0
    exact ⟨v, hv⟩
  · rw [h1_eq]
    exact ((corollary_1_1_kHessian_4_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl).1
      (by norm_num)).mpr rfl
  · rw [hexp_eq]
    intro hex
    have := ((corollary_1_1_kHessian_4_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one).1
      (by norm_num)).mp hex
    norm_num at this
  · rw [h1_eq]
    exact ((corollary_1_1_kHessian_4_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 11) (α := 0) (β := 8) (c := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl).2
      (by norm_num) (by norm_num) (3 / 2) (by norm_num) (by norm_num)).mpr rfl
  · rw [h1_eq]
    exact ((corollary_1_1_kHessian_4_2 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := -(3 / 4)) (β := 3 / 4) (c := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl).1 (by norm_num)).mpr rfl
  · rw [h1_eq]
    exact ((corollary_1_1_kHessian_4_2 (n := 2) (k := 1) le_rfl (by omega)
      (p := 6) (α := -(3 / 4)) (β := 4) (c := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl).2 (by norm_num) (by norm_num) (7 / 6) (by norm_num) (by norm_num)).mpr
      rfl
  · rw [h1_eq]
    exact ⟨_, example_6_1 (n := 2) (k := 1) le_rfl (by omega) (a := 1) (by norm_num) 0 0⟩
  · rw [hexp_eq]
    intro hex
    have := ((corollary_1_1_piKHessian_5_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one).1
      (by norm_num)).mp hex
    norm_num at this
  · rw [h1_eq]
    exact ⟨_, example_6_5_repaired (n := 2) (k := 1) le_rfl (by omega)
      (δ := 3 / 2) ⟨by norm_num, by norm_num⟩ (a := 1)
      (by
        have hge1 : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) + 4) ^ (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) *
            ((1 : ℕ) : ℝ) ^ ((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)) := by
          norm_num; exact Real.one_le_rpow (by norm_num) (by norm_num)
        exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)) 0⟩
  · rw [h1_eq]
    exact ((corollary_1_1_piKHessian_5_2 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := -(3 / 4)) (β := 3 / 4) (c := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl).1 (by norm_num)).mpr rfl
  · rw [h1_eq]
    exact ((corollary_1_1_piKHessian_5_2 (n := 2) (k := 1) le_rfl (by omega)
      (p := 6) (α := -(3 / 4)) (β := 4) (c := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl).2 (by norm_num) (by norm_num) (7 / 6) (by norm_num) (by norm_num)).mpr
      rfl
  · exact ((corollary_1_2_kHessian_4_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (d := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one).1
      (by norm_num)).mpr (by norm_num)
  · intro hex
    have := ((corollary_1_2_kHessian_4_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (d := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 (by norm_num)).mp hex
    norm_num at this
  · exact ((corollary_1_2_piKHessian_5_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (d := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one).1
      (by norm_num)).mpr (by norm_num)
  · intro hex
    have := ((corollary_1_2_piKHessian_5_1 (n := 2) (k := 1) le_rfl (by omega)
      (p := 2) (α := 0) (β := 0) (d := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 (by norm_num)).mp hex
    norm_num at this

end Papers.arxiv_2601_05550
