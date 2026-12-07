module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Stochastic Barrier Certificates in the Presence of Dynamic Obstacles",
   arXiv:2604.20208 (v2), https://arxiv.org/abs/2604.20208. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20208.TimeVarying

import Mathlib.Analysis.Real.Sqrt

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for Time-Varying SBF Theorems

This module provides unconditional, non-degenerate joint-hypothesis witnesses certifying every
hypothesis and lower bound of the main theorems in `Papers.arxiv_2604_20208.TimeVarying`:

* `witness_theorem_timeVarying_repaired`: certifies `theorem_timeVarying_repaired`,
* `witness_theorem_timeVarying_closedLoopControl`: certifies
  `theorem_timeVarying_closedLoopControl`,
* `witness_theorem_oneShotSOS_repaired`: certifies `theorem_oneShotSOS_repaired`,
* `witness_theorem_oneShotSOS_repaired_scalarObstacle`: certifies
  `theorem_oneShotSOS_repaired_scalarObstacle` with a strictly nonzero obstacle drift multiplier
  `L_o_drift 1 0 ≠ 0`.
-/

public section

namespace Papers.arxiv_2604_20208

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

/-! ### Private 1D semi-algebraic, SOS, and dynamical system helpers -/

private lemma isCompact_fin1_Icc (a b : ℝ) :
    IsCompact {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by
  have heq : {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} =
      (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Icc a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ht⟩
  rw [heq]
  exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)

private lemma measurableSet_fin1_Icc (a b : ℝ) :
    MeasurableSet {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} :=
  (isCompact_fin1_Icc a b).isClosed.measurableSet

private lemma isCompact_fin1_ball (c : ℝ) :
    IsCompact {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x
      (MvPolynomial.C (1 / 100) - (MvPolynomial.X 0 - MvPolynomial.C c) ^ 2)} := by
  have heq : {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x
      (MvPolynomial.C (1 / 100) - (MvPolynomial.X 0 - MvPolynomial.C c) ^ 2)} =
      {x : Fin 1 → ℝ | c - 1 / 10 ≤ x 0 ∧ x 0 ≤ c + 1 / 10} := by
    ext x
    simp only [Set.mem_ofPred_eq, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
  rw [heq]
  exact isCompact_fin1_Icc (c - 1 / 10) (c + 1 / 10)

private lemma lipschitzWith_one_fin1_shift (c : ℝ) :
    LipschitzWith 1 (fun o : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ o 0 + c)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro i
  fin_cases i
  simpa [Real.dist_eq] using dist_le_pi_dist a b 0

private lemma isBasicClosedSemialgebraic_fin1_ball_obs :
    IsBasicClosedSemialgebraic {z : Fin (1 + 1) → ℝ |
      0 ≤ MvPolynomial.eval (fun i ↦ z (Fin.castAdd 1 i))
        (MvPolynomial.C (1 / 100) -
          (MvPolynomial.X 0 - MvPolynomial.C (z (Fin.natAdd 1 0))) ^ 2)} :=
  isBasicClosedSemialgebraic_iff.mpr
    ⟨1, fun _ ↦ MvPolynomial.C (1 / 100) -
      (MvPolynomial.X (Fin.castAdd 1 0) - MvPolynomial.X (Fin.natAdd 1 0)) ^ 2, by
      ext z
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, map_sub, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X]⟩

private lemma hasFiniteMGFInNhds_dirac_zero {w : ℕ} :
    HasFiniteMGFInNhds (Measure.dirac (0 : Fin w → ℝ)) :=
  hasFiniteMGFInNhds_iff.mpr ⟨1, zero_lt_one, fun _ _ ↦ integrable_dirac (by simp)⟩

private lemma isSOSPoly_quad_form {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    IsSOSPoly (MvPolynomial.C a * (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C b) ^ 2 +
      MvPolynomial.C c) :=
  isSOSPoly_add
    (isSOSPoly_mul (isSOSPoly_C_of_nonneg ha) (isSOSPoly_sq _))
    (isSOSPoly_C_of_nonneg hc)

private lemma isSOSPoly_of_quad_coeffs {p : MvPolynomial (Fin 1) ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : p = MvPolynomial.C a * (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C b) ^ 2 +
      MvPolynomial.C c) : IsSOSPoly p := by
  rw [hp]; exact isSOSPoly_quad_form ha hc

private noncomputable def contractingHalfSystem : StochasticSystem 1 1 where
  f := fun xw i ↦ (1 / 2 : ℝ) * xw.1 i
  hf_lipschitz := ⟨(1 / 2 : ℝ≥0), LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro i
    simp only [Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    have h1 : |a.1 i - b.1 i| ≤ dist a.1 b.1 := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist a.1 b.1 i
    have h2 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)⟩
  p_w := Measure.dirac 0
  hp_w := Measure.dirac.isProbabilityMeasure

private def movingBallObstacleFamily : DynamicObstacleFamily 1 1 (fun _ ↦ 1) where
  obs := fun _ ↦
    { g := fun o ↦ fun _ ↦ o 0 + 1
      hg_lipschitz := ⟨1, lipschitzWith_one_fin1_shift 1⟩
      region := fun o ↦ {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x
        (MvPolynomial.C (1 / 100) - (MvPolynomial.X 0 - MvPolynomial.C (o 0)) ^ 2)}
      hregion_compact := fun o ↦ isCompact_fin1_ball (o 0) }
  o₀ := fun _ _ ↦ (5 : ℝ)

private lemma satisfiesAssumption1_contractingHalf :
    SatisfiesAssumption1 contractingHalfSystem
      {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (1 - MvPolynomial.X 0 ^ 2)}
      {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)}
      movingBallObstacleFamily where
  hf_poly := isPolynomialMap_iff.mpr
    ⟨fun _ ↦ MvPolynomial.C (1 / 2) * MvPolynomial.X (Fin.castAdd 1 0),
      fun z i ↦ by fin_cases i; simp [contractingHalfSystem]⟩
  hg_poly := fun _ ↦ isPolynomialMap_iff.mpr
    ⟨fun _ ↦ MvPolynomial.X 0 + 1, fun _ i ↦ by
      fin_cases i; simp only [movingBallObstacleFamily, map_add, map_one, MvPolynomial.eval_X]⟩
  hXs_semi := isBasicClosedSemialgebraic_iff.mpr
    ⟨1, fun _ ↦ 1 - MvPolynomial.X 0 ^ 2, by ext x; simp⟩
  hX0_semi := isBasicClosedSemialgebraic_iff.mpr
    ⟨1, fun _ ↦ MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2, by ext x; simp⟩
  hXo_semi := fun _ ↦ isBasicClosedSemialgebraic_fin1_ball_obs
  hMGF := hasFiniteMGFInNhds_dirac_zero

private lemma mem_unitIcc_iff (x : Fin 1 → ℝ) :
    0 ≤ MvPolynomial.eval x (1 - MvPolynomial.X (0 : Fin 1) ^ 2) ↔
      (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private lemma mem_halfIcc_iff (x : Fin 1 → ℝ) :
    0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X (0 : Fin 1) ^ 2) ↔
      -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2 := by
  simp only [map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private lemma disjoint_halfIcc_movingBall :
    Disjoint
      {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)}
      (movingBallObstacleFamily.obstacleUnionAt 0) := by
  rw [Set.disjoint_left]
  intro x hx0 hxo
  rw [Set.mem_ofPred_eq, mem_halfIcc_iff] at hx0
  simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
    DynamicObstacle.configAt_zero, movingBallObstacleFamily, Set.mem_ofPred_eq, map_sub, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X] at hxo
  obtain ⟨_, hj⟩ := hxo
  nlinarith [hx0.1, hx0.2]

private lemma isTimeVaryingSBF_timeDependent_quad :
    let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
    let X₀ : Set (Fin 1 → ℝ) := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2}
    let B : ℕ → (Fin 1 → ℝ) → ℝ := fun i x ↦ if i = 0 then 2 * x 0 ^ 2 else x 0 ^ 2
    IsTimeVaryingSBF contractingHalfSystem X_s X₀ movingBallObstacleFamily 1 B
      (1 / 4) (fun _ ↦ 0) := by
  intro X_s X₀ B
  refine IsTimeVaryingSBF.of_drift_on_safeSet (by norm_num) (fun _ _ ↦ le_rfl) ?_ ?_ ?_ ?_ ?_
  · intro i _
    by_cases hi : i = 0
    · simp only [B, hi, ↓reduceIte]
      exact continuous_const.mul ((continuous_apply 0).pow 2)
    · simp only [B, hi, ↓reduceIte]
      exact (continuous_apply 0).pow 2
  · intro i _ x
    by_cases hi : i = 0 <;> simp only [B, hi, ↓reduceIte] <;> positivity
  · intro i hi x hx
    rw [DynamicObstacleFamily.mem_unsafeSetAt] at hx
    rcases hx with hx_out | hx_obs
    · simp only [X_s, Set.mem_ofPred_eq, not_and_or, not_le] at hx_out
      by_cases hi0 : i = 0 <;> simp only [B, hi0, ↓reduceIte] <;>
        rcases hx_out with hlt | hgt <;> nlinarith
    · simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
        movingBallObstacleFamily, Set.mem_ofPred_eq, map_sub, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at hx_obs
      obtain ⟨_, hj⟩ := hx_obs
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simp only [Nat.sub_zero, DynamicObstacle.configAt_succ, DynamicObstacle.configAt_zero] at hj
        simp only [B, ↓reduceIte]
        nlinarith
      · simp only [Nat.sub_self, DynamicObstacle.configAt_zero] at hj
        simp only [B, one_ne_zero, ↓reduceIte]
        nlinarith
  · intro x hx
    simp only [X₀, Set.mem_ofPred_eq] at hx
    simp only [B, one_ne_zero, ↓reduceIte]
    nlinarith [hx.1, hx.2]
  · intro i hi x _
    simp only [Finset.Icc_self, Finset.mem_singleton] at hi
    subst hi
    refine ⟨integrable_dirac (by simp), ?_⟩
    simp only [Nat.sub_self, integral_dirac, contractingHalfSystem, B, ↓reduceIte,
      one_ne_zero, add_zero]
    nlinarith [sq_nonneg (x 0)]

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Unconditional non-degenerate witness certifying all hypotheses and lower bound of
`theorem_timeVarying_repaired` on `ℝ^1` over horizon `H = 1` with time-dependent barrier
`B_0(x) = 2 x₀^2`, `B_1(x) = x₀^2` (`B_0 ≠ B_1`), moving obstacle `o_k = 5 + k`, safe set
`X_s = [-1, 1]`, initial set `X₀ = [-1/2, 1/2]`, `α = 1/4`, and `β_1 = 0`. -/
theorem witness_theorem_timeVarying_repaired :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1)) (H : ℕ)
      (B : ℕ → (Fin 1 → ℝ) → ℝ) (α : ℝ) (β : ℕ → ℝ),
      1 ≤ H ∧ IsCompact X_s ∧ MeasurableSet X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      IsTimeVaryingSBF sys X_s X₀ fam H B α β ∧
      B 0 ≠ B H ∧
      0 < α + ∑ i ∈ Finset.Icc 1 H, β i ∧
      α + ∑ i ∈ Finset.Icc 1 H, β i < 1 ∧
      (3 / 4 : ℝ) ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
  let X₀ : Set (Fin 1 → ℝ) := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2}
  let B : ℕ → (Fin 1 → ℝ) → ℝ := fun i x ↦ if i = 0 then 2 * x 0 ^ 2 else x 0 ^ 2
  have hSBF : IsTimeVaryingSBF contractingHalfSystem X_s X₀ movingBallObstacleFamily 1 B
      (1 / 4) (fun _ ↦ 0) :=
    isTimeVaryingSBF_timeDependent_quad
  have hXs_meas : MeasurableSet X_s := measurableSet_fin1_Icc (-1) 1
  have hX₀_ne : X₀.Nonempty := ⟨0, by simp only [X₀, Set.mem_ofPred_eq, Pi.zero_apply]; norm_num⟩
  have hbound := theorem_timeVarying_repaired contractingHalfSystem hXs_meas hX₀_ne hSBF
  have hmin : min ((1 / 4 : ℝ) + ∑ i ∈ Finset.Icc 1 1, (0 : ℝ)) 1 = 1 / 4 := by
    norm_num
  refine ⟨contractingHalfSystem, X_s, X₀, movingBallObstacleFamily, 1, B, 1 / 4, fun _ ↦ 0,
    le_rfl, isCompact_fin1_Icc (-1) 1, hXs_meas, ?_, hX₀_ne, ?_, ?_, hSBF, ?_,
    by norm_num, by norm_num, by linarith⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hsub : X₀ ⊆ {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} :=
      fun x hx ↦ (mem_halfIcc_iff x).mpr hx
    exact disjoint_halfIcc_movingBall.mono_left hsub
  · have hXs_eq : X_s = {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (1 - MvPolynomial.X 0 ^ 2)} := by
      ext x; exact (mem_unitIcc_iff x).symm
    have hX0_eq : X₀ = {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} := by
      ext x; exact (mem_halfIcc_iff x).symm
    rw [hXs_eq, hX0_eq]
    exact satisfiesAssumption1_contractingHalf
  · intro heq
    have hval := congrArg (fun f ↦ f (fun _ ↦ (1 : ℝ))) heq
    simp [B] at hval

/-- Unconditional non-degenerate witness certifying `theorem_timeVarying_closedLoopControl` on
`ℝ^1` with open-loop unstable dynamics `f_ctrl(x, u, w) = (3/2) x + u` and stabilizing
state-feedback controller `π(x) = -x` (`π ≠ 0`), yielding closed-loop dynamics `(1/2) x`,
time-dependent barrier `B_0(x) = 2 x₀^2`, `B_1(x) = x₀^2` (`B_0 ≠ B_1`), and
`3/4 ≤ P_s(X_s, X₀, {X_o(k)}_{k=0}^1, 1)`. -/
theorem witness_theorem_timeVarying_closedLoopControl :
    ∃ (f_ctrl : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (hf_lip : ∃ K_f : NNReal, LipschitzWith K_f f_ctrl)
      (p_w : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure p_w)
      (π : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (hπ_lip : ∃ K_π : NNReal, LipschitzWith K_π π)
      (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1)) (H : ℕ)
      (B : ℕ → (Fin 1 → ℝ) → ℝ) (α : ℝ) (β : ℕ → ℝ),
      1 ≤ H ∧ π ≠ 0 ∧ IsCompact X_s ∧ MeasurableSet X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      IsTimeVaryingSBF (closedLoopSystem f_ctrl hf_lip p_w π hπ_lip)
        X_s X₀ fam H B α β ∧
      B 0 ≠ B H ∧
      0 < α + ∑ i ∈ Finset.Icc 1 H, β i ∧
      α + ∑ i ∈ Finset.Icc 1 H, β i < 1 ∧
      (3 / 4 : ℝ) ≤ probabilisticSafety
        (closedLoopSystem f_ctrl hf_lip p_w π hπ_lip) X_s X₀ fam.obstacleUnionAt H := by
  let f_ctrl : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun xuw i ↦ (3 / 2 : ℝ) * xuw.1 i + xuw.2.1 i
  have hf_lip : ∃ K_f : NNReal, LipschitzWith K_f f_ctrl := by
    refine ⟨(5 / 2 : ℝ≥0), LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro i
    have hx : |a.1 i - b.1 i| ≤ dist a b := by
      have h1 : |a.1 i - b.1 i| ≤ dist a.1 b.1 := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist a.1 b.1 i
      have h2 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
      exact h1.trans h2
    have hu : |a.2.1 i - b.2.1 i| ≤ dist a b := by
      have h1 : |a.2.1 i - b.2.1 i| ≤ dist a.2.1 b.2.1 := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist a.2.1 b.2.1 i
      have h2 : dist a.2.1 b.2.1 ≤ dist a.2 b.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
      have h3 : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
      exact h1.trans (h2.trans h3)
    have hcoe : ((5 / 2 : ℝ≥0) : ℝ) = 5 / 2 := by norm_num
    rw [hcoe, Real.dist_eq]
    have htri : |(3 / 2 : ℝ) * a.1 i + a.2.1 i - ((3 / 2 : ℝ) * b.1 i + b.2.1 i)| ≤
        (3 / 2 : ℝ) * |a.1 i - b.1 i| + |a.2.1 i - b.2.1 i| := by
      have hsub : (3 / 2 : ℝ) * a.1 i + a.2.1 i - ((3 / 2 : ℝ) * b.1 i + b.2.1 i) =
          (3 / 2 : ℝ) * (a.1 i - b.1 i) + (a.2.1 i - b.2.1 i) := by ring
      rw [hsub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  let π : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x i ↦ -(x i)
  have hπ_lip : ∃ K_π : NNReal, LipschitzWith K_π π := by
    refine ⟨1, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro i
    simp only [π, Real.dist_eq, NNReal.coe_one, one_mul, neg_sub_neg, abs_sub_comm]
    exact dist_le_pi_dist a b i
  let p_w : Measure (Fin 1 → ℝ) := Measure.dirac 0
  have hp_w : IsProbabilityMeasure p_w := Measure.dirac.isProbabilityMeasure
  let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
  let X₀ : Set (Fin 1 → ℝ) := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2}
  let B : ℕ → (Fin 1 → ℝ) → ℝ := fun i x ↦ if i = 0 then 2 * x 0 ^ 2 else x 0 ^ 2
  have hf_eq : (closedLoopSystem f_ctrl hf_lip p_w π hπ_lip).f = contractingHalfSystem.f := by
    funext xw i
    rw [closedLoopSystem_f]
    simp only [contractingHalfSystem, f_ctrl, π]
    ring
  have hp_eq : (closedLoopSystem f_ctrl hf_lip p_w π hπ_lip).p_w = contractingHalfSystem.p_w :=
    closedLoopSystem_p_w f_ctrl hf_lip p_w π hπ_lip
  have hSBF_base : IsTimeVaryingSBF contractingHalfSystem X_s X₀ movingBallObstacleFamily 1 B
      (1 / 4) (fun _ ↦ 0) :=
    isTimeVaryingSBF_timeDependent_quad
  have hSBF : IsTimeVaryingSBF (closedLoopSystem f_ctrl hf_lip p_w π hπ_lip)
      X_s X₀ movingBallObstacleFamily 1 B (1 / 4) (fun _ ↦ 0) :=
    { hα := hSBF_base.hα
      hβ := hSBF_base.hβ
      hB_cont := hSBF_base.hB_cont
      hnonneg := hSBF_base.hnonneg
      hunsafe := hSBF_base.hunsafe
      hinit := hSBF_base.hinit
      hdrift := fun i hi x hx ↦ by
        rw [hf_eq, hp_eq]
        exact hSBF_base.hdrift i hi x hx }
  have hXs_meas : MeasurableSet X_s := measurableSet_fin1_Icc (-1) 1
  have hX₀_ne : X₀.Nonempty := ⟨0, by simp only [X₀, Set.mem_ofPred_eq, Pi.zero_apply]; norm_num⟩
  have hbound := theorem_timeVarying_closedLoopControl f_ctrl hf_lip p_w π hπ_lip
    hXs_meas hX₀_ne hSBF
  have hmin : min ((1 / 4 : ℝ) + ∑ i ∈ Finset.Icc 1 1, (0 : ℝ)) 1 = 1 / 4 := by
    norm_num
  refine ⟨f_ctrl, hf_lip, p_w, hp_w, π, hπ_lip, X_s, X₀, movingBallObstacleFamily, 1, B,
    1 / 4, fun _ ↦ 0, le_rfl, ?_, isCompact_fin1_Icc (-1) 1, hXs_meas, ?_, hX₀_ne, ?_, hSBF,
    ?_, by norm_num, by norm_num, by linarith⟩
  · intro hpi
    have hval := congrArg (fun f ↦ f (fun _ ↦ (1 : ℝ)) 0) hpi
    simp [π] at hval
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hsub : X₀ ⊆ {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} :=
      fun x hx ↦ (mem_halfIcc_iff x).mpr hx
    exact disjoint_halfIcc_movingBall.mono_left hsub
  · intro heq
    have hval := congrArg (fun f ↦ f (fun _ ↦ (1 : ℝ))) heq
    simp [B] at hval

/-- Unconditional non-degenerate joint-hypothesis witness certifying every hypothesis and lower
bound of `theorem_oneShotSOS_repaired` on `ℝ^1` over horizon `H = 1` with moving obstacle
`o_0 = 5`, `o_1 = 6`, `X_o(o) = [o - 1/10, o + 1/10]`, safe set `X_s = [-1, 1]`, initial set
`X₀ = [-1/2, 1/2]`, contracting dynamics `f(x, w) = (1/2) x`, barrier `B_0(x) = B_1(x) = x₀^2`,
and `α = 1/4, β_1 = 0`, certifying `3/4 ≤ P_s(X_s, X₀, {X_o(k)}_{k=0}^1, 1)`. -/
theorem witness_theorem_oneShotSOS_repaired :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1))
      (h_s h_0 h_u : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (B_poly E_poly : ℕ → MvPolynomial (Fin 1) ℝ)
      (α : ℝ) (β : ℕ → ℝ)
      (L_u : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_s : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ),
      IsCompact X_s ∧ MeasurableSet X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      0 ≤ α ∧ (∀ i ∈ Finset.Icc 1 1, 0 ≤ β i) ∧
      0 < α + ∑ i ∈ Finset.Icc 1 1, β i ∧
      α + ∑ i ∈ Finset.Icc 1 1, β i < 1 ∧
      X_s = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)} ∧
      X₀ = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)} ∧
      X_sᶜ ⊆ {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_u l)} ∧
      (∀ k ≤ 1, ∀ j : Fin 1,
        (fam.obs j).regionAt (fam.o₀ j) k =
          {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_o k j l)}) ∧
      (∀ i ∈ Finset.Icc 1 1, ∀ x ∈ X_s,
        Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
          ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
            MvPolynomial.eval x (E_poly i)) ∧
      (∀ i ≤ 1, IsSOSPoly (B_poly i)) ∧
      (∀ i ≤ 1, (∀ l : Fin 1, IsSOSPoly (L_u i l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_u i l * h_u l)) ∧
      (∀ i ≤ 1, ∀ j : Fin 1, (∀ l : Fin 1, IsSOSPoly (L_o i j l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_o i j l * h_o (1 - i) j l)) ∧
      ((∀ l : Fin 1, IsSOSPoly (L_0 l)) ∧
        IsSOSPoly (-B_poly 1 + MvPolynomial.C α - ∑ l : Fin 1, L_0 l * h_0 l)) ∧
      (∀ i ∈ Finset.Icc 1 1, (∀ l : Fin 1, IsSOSPoly (L_s i l)) ∧
        IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) -
          ∑ l : Fin 1, L_s i l * h_s l)) ∧
      (3 / 4 : ℝ) ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt 1 := by
  let xVar : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let h_s : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - xVar ^ 2
  let h_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C (1 / 4) - xVar ^ 2
  let h_u : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2 - 1
  let X_s : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)}
  let X₀ : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)}
  let fam := movingBallObstacleFamily
  let h_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ := fun k j _ ↦
    MvPolynomial.C (1 / 100) -
      (xVar - MvPolynomial.C (((fam.obs j).configAt (fam.o₀ j) k) 0)) ^ 2
  let B_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2
  let E_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C (1 / 4) * xVar ^ 2
  let L_u : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 1
  let L_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ _ ↦ 1
  let L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
  let L_s : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 0
  have hXs_iv : X_s = {x : Fin 1 → ℝ | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1} := by
    ext x; simp only [X_s, h_s, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    exact mem_unitIcc_iff x
  have hX0_iv : X₀ = {x : Fin 1 → ℝ | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2} := by
    ext x; simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    exact mem_halfIcc_iff x
  have hXs_meas : MeasurableSet X_s := by
    rw [hXs_iv]; exact measurableSet_fin1_Icc (-1) 1
  have hX₀_ne : X₀.Nonempty :=
    ⟨0, by rw [hX0_iv]; constructor <;> norm_num⟩
  have hXu_sub : X_sᶜ ⊆ {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_u l)} := by
    intro x hx
    change x ∈ X_sᶜ at hx; rw [hXs_iv] at hx
    simp only [h_u, xVar, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le,
      Fin.forall_fin_one, map_sub, map_pow, map_one, MvPolynomial.eval_X] at hx ⊢
    rcases hx with hlt | hgt <;> nlinarith
  have hXo_eq : ∀ k ≤ 1, ∀ j : Fin 1,
      (fam.obs j).regionAt (fam.o₀ j) k =
        {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_o k j l)} := by
    intro k _ j; ext x
    simp only [DynamicObstacle.regionAt_def, h_o, xVar, fam, movingBallObstacleFamily,
      Set.mem_ofPred_eq, Fin.forall_fin_one]
  have hE : ∀ i ∈ Finset.Icc 1 1, ∀ x ∈ X_s,
      Integrable (fun u ↦ MvPolynomial.eval (contractingHalfSystem.f (x, u)) (B_poly (i - 1)))
        contractingHalfSystem.p_w ∧
        ∫ u, MvPolynomial.eval (contractingHalfSystem.f (x, u)) (B_poly (i - 1))
          ∂contractingHalfSystem.p_w = MvPolynomial.eval x (E_poly i) := by
    intro _ _ x _
    refine ⟨integrable_dirac (by simp), ?_⟩
    simp only [integral_dirac, contractingHalfSystem, B_poly, E_poly, xVar, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hc1 : ∀ i ≤ 1, IsSOSPoly (B_poly i) := fun _ _ ↦ isSOSPoly_sq _
  have hc2 : ∀ i ≤ 1, (∀ l : Fin 1, IsSOSPoly (L_u i l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_u i l * h_u l) := by
    intro _ _
    refine ⟨fun _ ↦ by simpa [L_u] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_u, h_u, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, sub_self]
    exact isSOSPoly_zero 1
  have hc2b : ∀ i ≤ 1, ∀ j : Fin 1, (∀ l : Fin 1, IsSOSPoly (L_o i j l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_o i j l * h_o (1 - i) j l) := by
    intro i hi j
    fin_cases j
    refine ⟨fun _ ↦ by simpa [L_o] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_o, h_o, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul]
    have hc_ge : 5 ≤ ((fam.obs 0).configAt (fam.o₀ 0) (1 - i)) 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simp [fam, movingBallObstacleFamily]
      · simp [fam, movingBallObstacleFamily]
    set c : ℝ := ((fam.obs 0).configAt (fam.o₀ 0) (1 - i)) 0
    refine isSOSPoly_of_quad_coeffs (a := 2) (b := c / 2) (c := c ^ 2 / 2 - 101 / 100)
      (by norm_num) (by nlinarith) ?_
    have h1 : (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) ^ 2 - MvPolynomial.C 1 -
        MvPolynomial.C (1 / 100) =
        MvPolynomial.C 2 * MvPolynomial.C (c / 2) ^ 2 +
          MvPolynomial.C (c ^ 2 / 2 - 101 / 100) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_sub, ← map_add]
      congr 1; ring
    have h2c : (MvPolynomial.C 2 : MvPolynomial (Fin 1) ℝ) = 2 := by rw [map_ofNat]
    have hc2_eq : MvPolynomial.C 2 * MvPolynomial.C (c / 2) =
        (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) := by
      rw [← map_mul]; congr 1; ring
    calc xVar ^ 2 - 1 - (MvPolynomial.C (1 / 100) - (xVar - MvPolynomial.C c) ^ 2)
        = MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 - (MvPolynomial.C c * 2) * MvPolynomial.X 0 +
            (MvPolynomial.C c ^ 2 - MvPolynomial.C 1 - MvPolynomial.C (1 / 100)) := by
          dsimp only [xVar]
          simp only [map_one, h2c]
          ring
      _ = MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 -
            (MvPolynomial.C 2 * MvPolynomial.C (c / 2) * 2) * MvPolynomial.X 0 +
            (MvPolynomial.C 2 * MvPolynomial.C (c / 2) ^ 2 +
              MvPolynomial.C (c ^ 2 / 2 - 101 / 100)) := by
          rw [h1, hc2_eq]
      _ = MvPolynomial.C 2 * (MvPolynomial.X 0 - MvPolynomial.C (c / 2)) ^ 2 +
            MvPolynomial.C (c ^ 2 / 2 - 101 / 100) := by ring
  have hc3 : (∀ l : Fin 1, IsSOSPoly (L_0 l)) ∧
      IsSOSPoly (-B_poly 1 + MvPolynomial.C (1 / 4) - ∑ l : Fin 1, L_0 l * h_0 l) := by
    refine ⟨fun _ ↦ by simpa [L_0] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_0, h_0, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul]
    have hid : -(xVar ^ 2) + MvPolynomial.C (1 / 4) - (MvPolynomial.C (1 / 4) - xVar ^ 2) =
        0 := by ring
    rw [hid]; exact isSOSPoly_zero 1
  have hc5 : ∀ i ∈ Finset.Icc 1 1, (∀ l : Fin 1, IsSOSPoly (L_s i l)) ∧
      IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (0 : ℝ) -
        ∑ l : Fin 1, L_s i l * h_s l) := by
    intro _ _
    refine ⟨fun _ ↦ by simp [L_s], ?_⟩
    simp only [B_poly, E_poly, L_s, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      zero_mul, sub_zero, map_zero, add_zero]
    have hid : xVar ^ 2 - MvPolynomial.C (1 / 4) * xVar ^ 2 =
        (MvPolynomial.C (Real.sqrt (3 / 4)) * xVar) ^ 2 := by
      have hc34 : (1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.C (1 / 4) =
          MvPolynomial.C (3 / 4) := by
        have hone : (1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 1 := by simp
        rw [hone, ← map_sub]; norm_num
      calc xVar ^ 2 - MvPolynomial.C (1 / 4) * xVar ^ 2
          = (1 - MvPolynomial.C (1 / 4)) * xVar ^ 2 := by ring
        _ = MvPolynomial.C (3 / 4) * xVar ^ 2 := by rw [hc34]
        _ = MvPolynomial.C (Real.sqrt (3 / 4) ^ 2) * xVar ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]
        _ = (MvPolynomial.C (Real.sqrt (3 / 4)) * xVar) ^ 2 := by rw [map_pow]; ring
    rw [hid]; exact isSOSPoly_sq _
  have hbound := theorem_oneShotSOS_repaired (m_o := fun _ ↦ 1) contractingHalfSystem
    hXs_meas hX₀_ne fam 1 h_s h_0 h_u h_o B_poly E_poly (1 / 4) (fun _ ↦ 0) L_u L_o L_0 L_s
    (by norm_num) (fun _ _ ↦ le_rfl) rfl rfl hXu_sub hXo_eq hE hc1 hc2 hc2b hc3 hc5
  have hmin : min ((1 / 4 : ℝ) + ∑ i ∈ Finset.Icc 1 1, (0 : ℝ)) 1 = 1 / 4 := by
    norm_num
  refine ⟨contractingHalfSystem, X_s, X₀, fam, h_s, h_0, h_u, h_o, B_poly, E_poly,
    1 / 4, fun _ ↦ 0, L_u, L_o, L_0, L_s, ?_, hXs_meas, ?_, hX₀_ne, ?_, ?_,
    by norm_num, fun _ _ ↦ le_rfl, by norm_num, by norm_num, rfl, rfl, hXu_sub, hXo_eq, hE,
    hc1, hc2, hc2b, hc3, hc5, by linarith⟩
  · rw [hXs_iv]; exact isCompact_fin1_Icc (-1) 1
  · rw [hX0_iv, hXs_iv]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hX0_eq : X₀ = {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} := by
      ext x
      simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    rw [hX0_eq]
    exact disjoint_halfIcc_movingBall
  · have hXs_eq : X_s = {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (1 - MvPolynomial.X 0 ^ 2)} := by
      ext x
      simp only [X_s, h_s, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    have hX0_eq : X₀ = {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} := by
      ext x
      simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    rw [hXs_eq, hX0_eq]
    exact satisfiesAssumption1_contractingHalf

/-- Unconditional non-degenerate joint-hypothesis witness certifying every hypothesis and lower
bound of `theorem_oneShotSOS_repaired_scalarObstacle` on `ℝ^1` over horizon `H = 1` with `N_o = 1`,
`α = 1/4`, `β_1 = 1/2`, and strictly nonzero obstacle drift multiplier
`L_o_drift 1 0 = C (1/100) ≠ 0`, yielding the strictly positive-definite quadratic
`B_1 - E_1 + β_1 + L_o_drift * h_o = (37/50) x₀^2 + (1/10) x₀ + 2501/10000` and certifying
`1/4 ≤ P_s(X_s, X₀, {X_o(k)}_{k=0}^1, 1)`. -/
theorem witness_theorem_oneShotSOS_repaired_scalarObstacle :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1))
      (h_s h_0 h_u : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_o : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (B_poly E_poly : ℕ → MvPolynomial (Fin 1) ℝ)
      (α : ℝ) (β : ℕ → ℝ)
      (L_u : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_o_unsafe L_o_drift : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_s : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ),
      L_o_drift 1 0 ≠ 0 ∧
      IsCompact X_s ∧ MeasurableSet X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      0 ≤ α ∧ (∀ i ∈ Finset.Icc 1 1, 0 ≤ β i) ∧
      0 < α + ∑ i ∈ Finset.Icc 1 1, β i ∧
      α + ∑ i ∈ Finset.Icc 1 1, β i < 1 ∧
      X_s = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)} ∧
      X₀ = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)} ∧
      X_sᶜ ⊆ {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_u l)} ∧
      (∀ k ≤ 1, ∀ j : Fin 1,
        (fam.obs j).regionAt (fam.o₀ j) k =
          {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (h_o k j)}) ∧
      (∀ i ∈ Finset.Icc 1 1, ∀ x ∈ X_s,
        Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
          ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
            MvPolynomial.eval x (E_poly i)) ∧
      (∀ i ≤ 1, IsSOSPoly (B_poly i)) ∧
      (∀ i ≤ 1, (∀ l : Fin 1, IsSOSPoly (L_u i l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_u i l * h_u l)) ∧
      (∀ i ≤ 1, ∀ j : Fin 1, IsSOSPoly (L_o_unsafe i j) ∧
        IsSOSPoly (B_poly i - 1 - L_o_unsafe i j * h_o (1 - i) j)) ∧
      ((∀ l : Fin 1, IsSOSPoly (L_0 l)) ∧
        IsSOSPoly (-B_poly 1 + MvPolynomial.C α - ∑ l : Fin 1, L_0 l * h_0 l)) ∧
      (∀ i ∈ Finset.Icc 1 1, ∀ j : Fin 1,
        (∀ l : Fin 1, IsSOSPoly (L_s i j l)) ∧ IsSOSPoly (L_o_drift i j) ∧
        IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) -
          ∑ l : Fin 1, L_s i j l * h_s l + L_o_drift i j * h_o (1 - i) j)) ∧
      (1 / 4 : ℝ) ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt 1 := by
  let xVar : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let h_s : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - xVar ^ 2
  let h_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C (1 / 4) - xVar ^ 2
  let h_u : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2 - 1
  let X_s : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)}
  let X₀ : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)}
  let fam := movingBallObstacleFamily
  let h_o : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun k j ↦
    MvPolynomial.C (1 / 100) -
      (xVar - MvPolynomial.C (((fam.obs j).configAt (fam.o₀ j) k) 0)) ^ 2
  let B_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2
  let E_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C (1 / 4) * xVar ^ 2
  let L_u : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 1
  let L_o_unsafe : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 1
  let L_o_drift : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ MvPolynomial.C (1 / 100)
  let L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
  let L_s : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ _ ↦ 0
  have hXs_iv : X_s = {x : Fin 1 → ℝ | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1} := by
    ext x; simp only [X_s, h_s, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    exact mem_unitIcc_iff x
  have hX0_iv : X₀ = {x : Fin 1 → ℝ | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2} := by
    ext x; simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    exact mem_halfIcc_iff x
  have hXs_meas : MeasurableSet X_s := by
    rw [hXs_iv]; exact measurableSet_fin1_Icc (-1) 1
  have hX₀_ne : X₀.Nonempty :=
    ⟨0, by rw [hX0_iv]; constructor <;> norm_num⟩
  have hXu_sub : X_sᶜ ⊆ {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_u l)} := by
    intro x hx
    change x ∈ X_sᶜ at hx; rw [hXs_iv] at hx
    simp only [h_u, xVar, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le,
      Fin.forall_fin_one, map_sub, map_pow, map_one, MvPolynomial.eval_X] at hx ⊢
    rcases hx with hlt | hgt <;> nlinarith
  have hXo_eq : ∀ k ≤ 1, ∀ j : Fin 1,
      (fam.obs j).regionAt (fam.o₀ j) k =
        {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (h_o k j)} := by
    intro k _ j; ext x
    simp only [DynamicObstacle.regionAt_def, h_o, xVar, fam, movingBallObstacleFamily,
      Set.mem_ofPred_eq]
  have hE : ∀ i ∈ Finset.Icc 1 1, ∀ x ∈ X_s,
      Integrable (fun u ↦ MvPolynomial.eval (contractingHalfSystem.f (x, u)) (B_poly (i - 1)))
        contractingHalfSystem.p_w ∧
        ∫ u, MvPolynomial.eval (contractingHalfSystem.f (x, u)) (B_poly (i - 1))
          ∂contractingHalfSystem.p_w = MvPolynomial.eval x (E_poly i) := by
    intro _ _ x _
    refine ⟨integrable_dirac (by simp), ?_⟩
    simp only [integral_dirac, contractingHalfSystem, B_poly, E_poly, xVar, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hc1 : ∀ i ≤ 1, IsSOSPoly (B_poly i) := fun _ _ ↦ isSOSPoly_sq _
  have hc2 : ∀ i ≤ 1, (∀ l : Fin 1, IsSOSPoly (L_u i l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_u i l * h_u l) := by
    intro _ _
    refine ⟨fun _ ↦ by simpa [L_u] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_u, h_u, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, sub_self]
    exact isSOSPoly_zero 1
  have hc2b : ∀ i ≤ 1, ∀ j : Fin 1, IsSOSPoly (L_o_unsafe i j) ∧
      IsSOSPoly (B_poly i - 1 - L_o_unsafe i j * h_o (1 - i) j) := by
    intro i hi j
    fin_cases j
    refine ⟨by simpa [L_o_unsafe] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_o_unsafe, h_o, one_mul]
    have hc_ge : 5 ≤ ((fam.obs 0).configAt (fam.o₀ 0) (1 - i)) 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simp [fam, movingBallObstacleFamily]
      · simp [fam, movingBallObstacleFamily]
    set c : ℝ := ((fam.obs 0).configAt (fam.o₀ 0) (1 - i)) 0
    refine isSOSPoly_of_quad_coeffs (a := 2) (b := c / 2) (c := c ^ 2 / 2 - 101 / 100)
      (by norm_num) (by nlinarith) ?_
    have h1 : (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) ^ 2 - MvPolynomial.C 1 -
        MvPolynomial.C (1 / 100) =
        MvPolynomial.C 2 * MvPolynomial.C (c / 2) ^ 2 +
          MvPolynomial.C (c ^ 2 / 2 - 101 / 100) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_sub, ← map_add]
      congr 1; ring
    have h2c : (MvPolynomial.C 2 : MvPolynomial (Fin 1) ℝ) = 2 := by rw [map_ofNat]
    have hc2_eq : MvPolynomial.C 2 * MvPolynomial.C (c / 2) =
        (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) := by
      rw [← map_mul]; congr 1; ring
    calc xVar ^ 2 - 1 - (MvPolynomial.C (1 / 100) - (xVar - MvPolynomial.C c) ^ 2)
        = MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 - (MvPolynomial.C c * 2) * MvPolynomial.X 0 +
            (MvPolynomial.C c ^ 2 - MvPolynomial.C 1 - MvPolynomial.C (1 / 100)) := by
          dsimp only [xVar]
          simp only [map_one, h2c]
          ring
      _ = MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 -
            (MvPolynomial.C 2 * MvPolynomial.C (c / 2) * 2) * MvPolynomial.X 0 +
            (MvPolynomial.C 2 * MvPolynomial.C (c / 2) ^ 2 +
              MvPolynomial.C (c ^ 2 / 2 - 101 / 100)) := by
          rw [h1, hc2_eq]
      _ = MvPolynomial.C 2 * (MvPolynomial.X 0 - MvPolynomial.C (c / 2)) ^ 2 +
            MvPolynomial.C (c ^ 2 / 2 - 101 / 100) := by ring
  have hc3 : (∀ l : Fin 1, IsSOSPoly (L_0 l)) ∧
      IsSOSPoly (-B_poly 1 + MvPolynomial.C (1 / 4) - ∑ l : Fin 1, L_0 l * h_0 l) := by
    refine ⟨fun _ ↦ by simpa [L_0] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_0, h_0, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul]
    have hid : -(xVar ^ 2) + MvPolynomial.C (1 / 4) - (MvPolynomial.C (1 / 4) - xVar ^ 2) =
        0 := by ring
    rw [hid]; exact isSOSPoly_zero 1
  have hc5 : ∀ i ∈ Finset.Icc 1 1, ∀ j : Fin 1,
      (∀ l : Fin 1, IsSOSPoly (L_s i j l)) ∧ IsSOSPoly (L_o_drift i j) ∧
      IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (1 / 2 : ℝ) -
        ∑ l : Fin 1, L_s i j l * h_s l + L_o_drift i j * h_o (1 - i) j) := by
    intro i hi j
    fin_cases j
    simp only [Finset.Icc_self, Finset.mem_singleton] at hi
    subst hi
    refine ⟨fun _ ↦ by simp [L_s], isSOSPoly_C_of_nonneg (by norm_num), ?_⟩
    simp only [B_poly, E_poly, L_s, L_o_drift, h_o, Nat.sub_self, DynamicObstacle.configAt_zero,
      fam, movingBallObstacleFamily, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      zero_mul, sub_zero]
    refine isSOSPoly_of_quad_coeffs (a := 37 / 50) (b := -5 / 74) (c := 91287 / 370000)
      (by norm_num) (by norm_num) ?_
    have hcoeff2 : (1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.C (1 / 4) -
        MvPolynomial.C (1 / 100) = MvPolynomial.C (37 / 50) := by
      have hone : (1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 1 := by simp
      rw [hone, ← map_sub, ← map_sub]; norm_num
    have hcoeff1 : MvPolynomial.C (1 / 100 : ℝ) * (2 * MvPolynomial.C (5 : ℝ)) =
        ((MvPolynomial.C (37 / 50) * MvPolynomial.C (-5 / 74) * 2) * (-1) :
          MvPolynomial (Fin 1) ℝ) := by
      have h2 : (2 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
      have hm1 : (-1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C (-1) := by simp
      rw [h2, hm1, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      norm_num
    have hcoeff0 : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) +
        MvPolynomial.C (1 / 100) * (MvPolynomial.C (1 / 100) - MvPolynomial.C 5 ^ 2) =
        MvPolynomial.C (37 / 50) * MvPolynomial.C (-5 / 74) ^ 2 +
          MvPolynomial.C (91287 / 370000) := by
      have hlhs : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) +
          MvPolynomial.C (1 / 100) * (MvPolynomial.C (1 / 100) - MvPolynomial.C 5 ^ 2) =
          MvPolynomial.C (2501 / 10000) := by
        rw [← map_pow, ← map_sub, ← map_mul, ← map_add]
        norm_num
      have hrhs : (MvPolynomial.C (37 / 50 : ℝ) : MvPolynomial (Fin 1) ℝ) *
          MvPolynomial.C (-5 / 74) ^ 2 + MvPolynomial.C (91287 / 370000) =
          MvPolynomial.C (2501 / 10000) := by
        rw [← map_pow, ← map_mul, ← map_add]
        norm_num
      exact hlhs.trans hrhs.symm
    calc xVar ^ 2 - MvPolynomial.C (1 / 4) * xVar ^ 2 + MvPolynomial.C (1 / 2) +
          MvPolynomial.C (1 / 100) * (MvPolynomial.C (1 / 100) - (xVar - MvPolynomial.C 5) ^ 2)
        = (1 - MvPolynomial.C (1 / 4) - MvPolynomial.C (1 / 100)) * xVar ^ 2 +
            (MvPolynomial.C (1 / 100) * (2 * MvPolynomial.C 5)) * xVar +
            (MvPolynomial.C (1 / 2) +
              MvPolynomial.C (1 / 100) * (MvPolynomial.C (1 / 100) - MvPolynomial.C 5 ^ 2)) := by
          ring
      _ = MvPolynomial.C (37 / 50) * xVar ^ 2 -
            (MvPolynomial.C (37 / 50) * MvPolynomial.C (-5 / 74) * 2) * xVar +
            (MvPolynomial.C (37 / 50) * MvPolynomial.C (-5 / 74) ^ 2 +
              MvPolynomial.C (91287 / 370000)) := by
          rw [hcoeff2, hcoeff1, hcoeff0]
          ring
      _ = MvPolynomial.C (37 / 50) * (MvPolynomial.X 0 - MvPolynomial.C (-5 / 74)) ^ 2 +
            MvPolynomial.C (91287 / 370000) := by
          dsimp only [xVar]; ring
  have hbound := theorem_oneShotSOS_repaired_scalarObstacle contractingHalfSystem
    hXs_meas hX₀_ne fam (by norm_num) 1 h_s h_0 h_u h_o B_poly E_poly
    (1 / 4) (fun _ ↦ 1 / 2) L_u L_o_unsafe L_o_drift L_0 L_s
    (by norm_num) (fun _ _ ↦ by norm_num) rfl rfl hXu_sub hXo_eq hE hc1 hc2 hc2b hc3 hc5
  have hmin : min ((1 / 4 : ℝ) + ∑ i ∈ Finset.Icc 1 1, (1 / 2 : ℝ)) 1 = 3 / 4 := by
    norm_num
  have hnonzero : L_o_drift 1 0 ≠ 0 := by
    intro hzero
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) hzero
    simp [L_o_drift] at hev
  refine ⟨contractingHalfSystem, X_s, X₀, fam, h_s, h_0, h_u, h_o, B_poly, E_poly,
    1 / 4, fun _ ↦ 1 / 2, L_u, L_o_unsafe, L_o_drift, L_0, L_s, hnonzero, ?_, hXs_meas, ?_,
    hX₀_ne, ?_, ?_, by norm_num, fun _ _ ↦ by norm_num, by norm_num, by norm_num,
    rfl, rfl, hXu_sub, hXo_eq, hE, hc1, hc2, hc2b, hc3, hc5, by linarith⟩
  · rw [hXs_iv]; exact isCompact_fin1_Icc (-1) 1
  · rw [hX0_iv, hXs_iv]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hX0_eq : X₀ = {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} := by
      ext x
      simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    rw [hX0_eq]
    exact disjoint_halfIcc_movingBall
  · have hXs_eq : X_s = {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (1 - MvPolynomial.X 0 ^ 2)} := by
      ext x
      simp only [X_s, h_s, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    have hX0_eq : X₀ = {x : Fin 1 → ℝ |
        0 ≤ MvPolynomial.eval x (MvPolynomial.C (1 / 4) - MvPolynomial.X 0 ^ 2)} := by
      ext x
      simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one]
    rw [hXs_eq, hX0_eq]
    exact satisfiesAssumption1_contractingHalf

end Papers.arxiv_2604_20208
