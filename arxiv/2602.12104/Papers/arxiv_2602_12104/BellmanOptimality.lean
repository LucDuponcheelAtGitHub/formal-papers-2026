module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agathe Sadeghi, Zachary Feinstein,
   "Liquidation Dynamics in DeFi and the Role of Transaction Fees", arXiv:2602.12104 (v1),
   https://arxiv.org/abs/2602.12104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12104.DiscreteTrajectory

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bellman Trajectory Optimality, Asymptotic Attainability, and Sharpness

Formalization of asymptotic attainability (Appendix A.1, `arxiv.tex:622`), multi-step discrete
Bellman trajectory optimality (Eq. (2) and Lemma 1, `arxiv.tex:273,324`), non-vacuity, and
sharpness of the discrete-debt-cap condition from Sadeghi and Feinstein, *Liquidation Dynamics in
DeFi and the Role of Transaction Fees* (`arXiv:2602.12104v1`), proved under standard Lean axioms.

## Main declarations
- `exists_admissibleDiscreteTrajectory_near_algoProfitDiscrete`,
  `exists_admissibleDiscreteTrajectory_near_algoProfit`: asymptotic attainability of
  `algoProfitDiscrete` and `algoProfit` (under `stageTwoCap ≤ stageTwoCapDiscrete`).
- `bellmanTrajectoryValue`, `bellmanTrajectoryValue_def`,
  `bellmanTrajectoryValue_bellman_eq`, `bellmanTrajectoryValue_eq_algoProfitDiscrete`,
  `bellmanTrajectoryValue_bounds`: supremum value over admissible finite discrete liquidation
  trajectories, its Bellman fixed-point recursion (Eq. (2)), its unconditional equality with
  `algoProfitDiscrete` under `0 ≤ cfGamma`, and its sandwich bounds.
- `lemma1_bellman_trajectory_optimality`: Lemma 1 (`arxiv.tex:324`) equality when
  `stageTwoCap ≤ stageTwoCapDiscrete`.
- `exists_lemma1_bellman_trajectory_instance`: non-vacuity witness in the active two-stage regime.
- `erratum7_algo1_step5_discrete_debt_cap`: sharpness counterexample where
  `bellmanTrajectoryValue < algoProfit` due to the discrete single-step debt cap.
-/

public section

namespace Papers.arxiv_2602_12104

private theorem singleStep_cont_gap_le {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hx : 0 ≤ x) :
    0 ≤ contLiqProfit pool ℓ x - singleStepProfit pool ℓ x ∧
      contLiqProfit pool ℓ x - singleStepProfit pool ℓ x ≤
        pool.B * ((1 - pool.γ) * (1 + ℓ)) / pool.A ^ 2 * x ^ 2 ∧
      0 ≤ discreteStepDebt pool x - contDebtRepaid pool ℓ x ∧
      discreteStepDebt pool x - contDebtRepaid pool ℓ x ≤
        pool.B * ((1 - pool.γ) * (1 + ℓ)) / pool.A ^ 2 * x ^ 2 := by
  have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + ℓ) := by positivity
  have hden' : 0 < pool.A + x * (1 + ℓ) * (1 - pool.γ) := by positivity
  have hid1 : contLiqProfit pool ℓ x - singleStepProfit pool ℓ x =
      pool.B * ((1 - pool.γ) * (1 + ℓ)) * x ^ 2 /
        (pool.A * (pool.A + x * (1 - pool.γ) * (1 + ℓ))) := by
    rw [contLiqProfit_def, singleStepProfit_eq]; field_simp [hA.ne', hden.ne', hden'.ne']; ring
  have hid2 : discreteStepDebt pool x - contDebtRepaid pool ℓ x =
      pool.B * ((1 - pool.γ) * (1 + ℓ)) * x ^ 2 /
        (pool.A * (pool.A + x * (1 - pool.γ) * (1 + ℓ))) := by
    rw [discreteStepDebt_def, contDebtRepaid_def]; field_simp [hA.ne', hden.ne']; ring
  have hle : pool.B * ((1 - pool.γ) * (1 + ℓ)) * x ^ 2 /
      (pool.A * (pool.A + x * (1 - pool.γ) * (1 + ℓ))) ≤
      pool.B * ((1 - pool.γ) * (1 + ℓ)) / pool.A ^ 2 * x ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [show 0 ≤ x * (1 - pool.γ) * (1 + ℓ) by positivity])
  exact ⟨by rw [hid1]; positivity, by rw [hid1]; exact hle,
    by rw [hid2]; positivity, by rw [hid2]; exact hle⟩

private theorem replicate_profit_and_debt_gap {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hℓ : 0 ≤ params.ℓ) {h : ℝ} (hh : 0 ≤ h) :
    ∀ (pos : LendingPosition) (k : ℕ),
      contLiqProfit pool params.ℓ ((k : ℝ) * h) -
          trajectoryProfit pool params.ℓ (List.replicate k h) ≤
        (k : ℝ) * (pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2) * h ^ 2 ∧
      (pos.b - (discreteTrajectoryPosition pos pool params (List.replicate k h)).b) -
          contDebtRepaid pool params.ℓ ((k : ℝ) * h) ≤
        (k : ℝ) * (pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2) * h ^ 2
  | pos, 0 => by simp [contDebtRepaid_def]
  | pos, k + 1 => by
    have h1ℓ : 0 < 1 + params.ℓ := by linarith
    have hpool1 : (contPostPool pool params.ℓ h).Valid :=
      CpmmPool.swapA_valid hpool (mul_nonneg hh h1ℓ.le)
    obtain ⟨ih1, ih2⟩ := replicate_profit_and_debt_gap hpool1 hℓ hh
      (discretePostPosition pos pool params h) k
    have hgap := singleStep_cont_gap_le hpool hℓ hh
    have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
    have hconst : (contPostPool pool params.ℓ h).B *
        ((1 - (contPostPool pool params.ℓ h).γ) * (1 + params.ℓ)) /
        (contPostPool pool params.ℓ h).A ^ 2 ≤
        pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2 := by
      have hB1 := CpmmPool.swapA_B_le hpool (mul_nonneg hh h1ℓ.le)
      have hA1 := CpmmPool.swapA_A_le hpool (mul_nonneg hh h1ℓ.le)
      have hB1_pos : 0 < (pool.swapA (h * (1 + params.ℓ))).B := hpool1.B_pos
      rw [contPostPool_def, CpmmPool.swapA_γ]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hB1 (by positivity))
        (by positivity)
        (sq_le_sq.mpr (by rw [abs_of_pos hA, abs_of_pos (hA.trans_le hA1)]; exact hA1))
    have hd1 : 0 < pool.A + h * (1 - pool.γ) * (1 + params.ℓ) := by positivity
    have hd12 : 0 < pool.A + (h + (k : ℝ) * h) * (1 - pool.γ) * (1 + params.ℓ) := by positivity
    have h2p := contLiqProfit_twoStep_eq pool params.ℓ h ((k : ℝ) * h) hd1.ne' hd12.ne'
    have h2d := contDebtRepaid_twoStep_eq pool params.ℓ h ((k : ℝ) * h) hd1.ne' hd12.ne'
    simp only [List.replicate_succ, trajectoryProfit_cons, discreteTrajectoryPosition_cons]
    rw [show ((k + 1 : ℕ) : ℝ) * h = h + (k : ℝ) * h by push_cast; ring, ← h2p, ← h2d,
      show discretePostPool pool params h = contPostPool pool params.ℓ h from rfl]
    have hsplit_b : pos.b - (discreteTrajectoryPosition (discretePostPosition pos pool params h)
          (contPostPool pool params.ℓ h) params (List.replicate k h)).b =
        discreteStepDebt pool h + ((discretePostPosition pos pool params h).b -
          (discreteTrajectoryPosition (discretePostPosition pos pool params h)
            (contPostPool pool params.ℓ h) params (List.replicate k h)).b) := by
      simp only [discretePostPosition_def]; ring
    have hih_scaled : (k : ℝ) * ((contPostPool pool params.ℓ h).B *
        ((1 - (contPostPool pool params.ℓ h).γ) * (1 + params.ℓ)) /
        (contPostPool pool params.ℓ h).A ^ 2) * h ^ 2 ≤
        (k : ℝ) * (pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2) * h ^ 2 := by
      have : 0 ≤ (k : ℝ) * h ^ 2 := by positivity
      nlinarith
    have hcast : ((k + 1 : ℕ) : ℝ) * (pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2) *
        h ^ 2 = pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2 * h ^ 2 +
          (k : ℝ) * (pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2) * h ^ 2 := by
      push_cast; ring
    exact ⟨by linarith [hgap.2.1], by rw [hsplit_b]; linarith [hgap.2.2.2]⟩

private theorem admissible_replicate_of_bounds {h : ℝ} (hh : 0 ≤ h) :
    ∀ (m : ℕ) (pos : LendingPosition) (pool : CpmmPool) (params : LiquidationParams),
      pool.Valid → params.Valid →
      (∀ j < m,
        healthFactor (discreteTrajectoryPosition pos pool params (List.replicate j h))
          (discreteTrajectoryPool pool params (List.replicate j h)) ≤ params.CF ∧
        ((j + 1 : ℕ) : ℝ) * h ≤ collateralCap pos params ∧
        pool.B / pool.A * h ≤
          params.κ * (discreteTrajectoryPosition pos pool params (List.replicate j h)).b) →
      AdmissibleDiscreteTrajectory pos pool params (List.replicate m h)
  | 0, _, _, _, _, _, _ => trivial
  | m + 1, pos, pool, params, hpool, hparams, hbnd => by
    rw [List.replicate_succ, admissibleDiscreteTrajectory_cons]
    obtain ⟨hhf0, hxc0, hxb0⟩ := hbnd 0 (Nat.zero_lt_succ m)
    simp only [List.replicate_zero, discreteTrajectoryPosition_nil, discreteTrajectoryPool_nil,
      zero_add, Nat.cast_one, one_mul] at hhf0 hxc0 hxb0
    have hxb0' : discreteStepDebt pool h ≤ params.κ * pos.b := by
      rw [discreteStepDebt_def]; rw [div_mul_eq_mul_div] at hxb0; exact hxb0
    refine ⟨hhf0, hh, hxc0, hxb0', admissible_replicate_of_bounds hh m
      (discretePostPosition pos pool params h) (discretePostPool pool params h) params
      (CpmmPool.swapA_valid hpool (mul_nonneg hh hparams.one_add_ℓ_pos.le)) hparams
      (fun j hj => ?_)⟩
    obtain ⟨hhfj, hxcj, hxbj⟩ := hbnd (j + 1) (Nat.succ_lt_succ hj)
    simp only [List.replicate_succ, discreteTrajectoryPosition_cons,
      discreteTrajectoryPool_cons] at hhfj hxcj hxbj
    refine ⟨hhfj, ?_, ?_⟩
    · rw [collateralCap_def, discretePostPosition_def, discreteStepCollateral_def,
        le_div_iff₀ hparams.one_add_ℓ_pos]
      rw [collateralCap_def, le_div_iff₀ hparams.one_add_ℓ_pos] at hxcj
      push_cast at hxcj ⊢; linarith
    · have hp_le := CpmmPool.swapA_spotPrice_le hpool (mul_nonneg hh hparams.one_add_ℓ_pos.le)
      rw [CpmmPool.spotPrice_def, CpmmPool.spotPrice_def] at hp_le
      rw [discretePostPool_def, discreteStepCollateral_def] at hxbj ⊢
      nlinarith only [hp_le, hh, hxbj]

private theorem cfQuad_subinterval_bound {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) (hhf : healthFactor pos pool ≤ params.CF)
    (hX1 : 0 < stageOneCap pos pool params) :
    ∃ cQ > 0, ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ, 0 ≤ t →
      t ≤ stageOneCap pos pool params * (1 - 1 / (N : ℝ)) →
      params.CF * cfGamma pos pool params * t ^ 2 - cfLambda pos pool params * t -
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) ≤
        -(cQ / (N : ℝ)) * t := by
  set X1 := stageOneCap pos pool params
  set a := params.CF * cfGamma pos pool params
  set Λ := cfLambda pos pool params
  set c0 := params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c
  have ha : 0 ≤ a := mul_nonneg hparams.CF_pos.le hliq
  have hc0 : 0 ≤ c0 := by
    rw [healthFactor_def, div_le_iff₀ (mul_pos hpool.A_pos hpos.b_pos)] at hhf
    have := mul_le_mul_of_nonneg_right hhf hpool.A_pos.le
    dsimp [c0]
    linarith [show pos.θ * pool.B * pool.A * pos.c = pos.θ * pool.B * pos.c * pool.A by ring,
      show params.CF * pos.b * pool.A ^ 2 = params.CF * (pool.A * pos.b) * pool.A by ring]
  have hX1_cf : (X1 : WithTop ℝ) ≤ closingFactorCap pos pool params := by
    dsimp only [X1]; rw [stageOneCap_def]
    cases hcf : closingFactorCap pos pool params with
    | top => exact le_top
    | coe r =>
      rw [WithTop.map_coe, minRealWithTop_coe]
      have hr : 0 < r := by
        by_contra hnr; push Not at hnr; dsimp only [X1] at hX1
        rw [stageOneCap_def, hcf, WithTop.map_coe, minRealWithTop_coe, max_eq_left hnr] at hX1
        linarith [min_le_right (minRealWithTop (collateralCap pos params)
          (fullDebtCapLiteral pos pool params)) (0 : ℝ)]
      rw [max_eq_right hr.le]; exact WithTop.coe_le_coe.mpr (min_le_right _ _)
  have hΛ_of_Γ0 : cfGamma pos pool params = 0 → 0 < Λ := by
    intro hΓ0
    have hbu : pos.b * (1 - pool.γ) * (1 + params.ℓ) = pool.B := by
      have hfac : cfGamma pos pool params = (1 - pool.γ) * (1 + params.ℓ) *
          (pool.B - pos.b * (1 - pool.γ) * (1 + params.ℓ)) := by rw [cfGamma_def]; ring
      rw [hΓ0] at hfac
      rcases mul_eq_zero.mp hfac.symm with hu0 | hsub0
      · exfalso; have := hpool.one_sub_γ_pos; have := hparams.one_add_ℓ_pos
        linarith [show 0 < (1 - pool.γ) * (1 + params.ℓ) by positivity]
      · linarith
    dsimp [Λ]; rw [cfLambda_def]
    have hsub : 2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A =
        pool.A * pool.B := by
      rw [show 2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) =
        2 * pool.A * (pos.b * (1 - pool.γ) * (1 + params.ℓ)) by ring, hbu]; ring
    rw [hsub]; have := hpool.A_pos; have := hpool.B_pos; have := hpos.θ_pos
    have := hparams.CF_pos; have := hparams.one_add_ℓ_pos; positivity
  have hQX1 : a * X1 ^ 2 - Λ * X1 - c0 ≤ 0 := by
    by_contra hgt; push Not at hgt
    rw [closingFactorCap_def] at hX1_cf; dsimp only at hX1_cf
    split_ifs at hX1_cf with hdeg
    · rcases hdeg with hΓ0 | hD
      · have ha0 : a = 0 := by simp [a, hΓ0]
        have := hΛ_of_Γ0 hΓ0; nlinarith
      · rw [cfDiscriminant_def] at hD; dsimp only [a, Λ, c0] at ha hc0; nlinarith [sq_nonneg Λ]
    · push Not at hdeg
      have hΓ_pos : 0 < cfGamma pos pool params := lt_of_le_of_ne hliq (Ne.symm hdeg.1)
      have hCF := hparams.CF_pos; have ha_pos : 0 < a := mul_pos hCF hΓ_pos
      set D := cfDiscriminant pos pool params
      rw [WithTop.coe_le_coe, le_div_iff₀ (by positivity)] at hX1_cf
      have hsq_id : (2 * a * X1 - Λ) ^ 2 - D = 4 * a * (a * X1 ^ 2 - Λ * X1 - c0) := by
        dsimp only [D, a, Λ, c0]; rw [cfDiscriminant_def]; ring
      have hsq_gt : Real.sqrt D ^ 2 < (2 * a * X1 - Λ) ^ 2 := by
        rw [Real.sq_sqrt hdeg.2]; nlinarith
      have hsqrt_ge_Λ : Λ ≤ Real.sqrt D := by
        have hD_ge : Λ ^ 2 ≤ D := by
          dsimp [D]; rw [cfDiscriminant_def]; dsimp [a, Λ, c0] at *; nlinarith
        exact (le_abs_self Λ).trans (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hD_ge)
      have hpos_sum : 0 < (2 * a * X1 - Λ) + Real.sqrt D := by nlinarith [mul_pos ha_pos hX1]
      dsimp only [a, Λ] at hsq_gt hpos_sum
      nlinarith [Real.sqrt_nonneg D]
  by_cases hQX1_lt : a * X1 ^ 2 - Λ * X1 - c0 < 0
  · have hneg : 0 < -(a * X1 ^ 2 - Λ * X1 - c0) := by linarith
    refine ⟨-(a * X1 ^ 2 - Λ * X1 - c0) / X1, div_pos hneg hX1, fun N hN t ht0 htN => ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have ht_le_X1 : t ≤ X1 := by nlinarith [div_nonneg one_pos.le hN_pos.le]
    set s := t / X1
    have hs0 : 0 ≤ s := div_nonneg ht0 hX1.le
    have hs1 : s ≤ 1 := (div_le_one hX1).mpr ht_le_X1
    have hconv : a * t ^ 2 - Λ * t - c0 ≤ s * (a * X1 ^ 2 - Λ * X1 - c0) := by
      rw [show t = s * X1 from (div_mul_cancel₀ t hX1.ne').symm]
      nlinarith [mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (mul_nonneg ha (sq_nonneg X1)),
        mul_nonneg (sub_nonneg.mpr hs1) hc0]
    have hdiv_N : (a * X1 ^ 2 - Λ * X1 - c0) / X1 ≤
        -((-(a * X1 ^ 2 - Λ * X1 - c0) / X1) / (N : ℝ)) := by
      have hle := div_le_self (div_nonneg hneg.le hX1.le) (Nat.one_le_cast.mpr hN)
      linarith [show -(a * X1 ^ 2 - Λ * X1 - c0) / X1 = -((a * X1 ^ 2 - Λ * X1 - c0) / X1) by ring]
    nlinarith [show s * (a * X1 ^ 2 - Λ * X1 - c0) =
      ((a * X1 ^ 2 - Λ * X1 - c0) / X1) * t by dsimp [s]; ring]
  · have hQX1_eq : a * X1 ^ 2 - Λ * X1 - c0 = 0 := le_antisymm hQX1 (not_lt.mp hQX1_lt)
    have ha_pos : 0 < a := by
      by_contra ha0; have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
      rw [ha_eq] at hQX1_eq
      have := hΛ_of_Γ0 ((mul_eq_zero.mp ha_eq).resolve_left hparams.CF_pos.ne')
      nlinarith
    refine ⟨a * X1, mul_pos ha_pos hX1, fun N hN t ht0 htN => ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have ht_le_X1 : t ≤ X1 := by nlinarith [div_nonneg one_pos.le hN_pos.le]
    have hquad_fac : a * t ^ 2 - Λ * t - c0 = a * t * (t - X1) - c0 * (1 - t / X1) := by
      have hΛX : Λ * X1 = a * X1 ^ 2 - c0 := by linarith
      exact mul_left_cancel₀ hX1.ne' (by field_simp [hX1.ne']; nlinarith)
    have hc0_term : 0 ≤ c0 * (1 - t / X1) :=
      mul_nonneg hc0 (sub_nonneg.mpr ((div_le_one hX1).mpr ht_le_X1))
    have ht_sub : t - X1 ≤ -(X1 / (N : ℝ)) := by
      linarith [show X1 * (1 - 1 / (N : ℝ)) = X1 - X1 / (N : ℝ) by ring]
    have hmul_le := mul_le_mul_of_nonneg_left ht_sub (mul_nonneg ha_pos.le ht0)
    rw [hquad_fac]
    linarith [show a * t * -(X1 / (N : ℝ)) = -(a * X1 / (N : ℝ)) * t by ring]

private theorem replicate_step_hf_le_CF {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {cQ h cb C1 Mnum Dmax : ℝ} (hcQ : 0 < cQ) (hh : 0 < h) (hcb : 0 < cb) (hDmax : 0 < Dmax)
    (hMnum : 0 ≤ Mnum) {N j : ℕ} (hN1 : 1 ≤ N)
    (hhf0 : healthFactor pos pool ≤ params.CF) (hX1 : 0 < stageOneCap pos pool params)
    (hX1_xc : stageOneCap pos pool params ≤ collateralCap pos params)
    (hMnum_eq : Mnum = pos.θ * (pool.B / pool.A) * pos.c)
    (hDmax_eq : Dmax = (pool.A + stageOneCap pos pool params *
        ((1 - pool.γ) * (1 + params.ℓ))) ^ 2 * pos.b)
    (hQ : params.CF * cfGamma pos pool params * ((j : ℝ) * h) ^ 2 -
        cfLambda pos pool params * ((j : ℝ) * h) -
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) ≤
        -(cQ / (N : ℝ)) * ((j : ℝ) * h))
    (ht_le_X1 : (j : ℝ) * h ≤ stageOneCap pos pool params)
    (hbj_ge : cb * (stageOneCap pos pool params / (N : ℝ)) / 2 ≤
        (discreteTrajectoryPosition pos pool params (List.replicate j h)).b)
    (hgap_le : (pos.b - (discreteTrajectoryPosition pos pool params (List.replicate j h)).b) -
        contDebtRepaid pool params.ℓ ((j : ℝ) * h) ≤
        ((j : ℝ) * h) * (C1 * stageOneCap pos pool params / (N : ℝ) ^ 4))
    (hN_big : 4 * Mnum * C1 * Dmax < cb ^ 2 * stageOneCap pos pool params * cQ * (N : ℝ)) :
    healthFactor (discreteTrajectoryPosition pos pool params (List.replicate j h))
      (discreteTrajectoryPool pool params (List.replicate j h)) ≤ params.CF := by
  by_cases hj0 : j = 0
  · subst hj0; simp [hhf0]
  · have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
    have h1ℓ := hparams.one_add_ℓ_pos
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    set X1 := stageOneCap pos pool params
    set u := (1 - pool.γ) * (1 + params.ℓ)
    set t := (j : ℝ) * h
    have hu : 0 < u := by positivity
    have ht0 : 0 ≤ t := by positivity
    have hX1_pos : 0 < X1 := hX1
    have hbj_pos : 0 < (discreteTrajectoryPosition pos pool params (List.replicate j h)).b :=
      lt_of_lt_of_le (by positivity) hbj_ge
    have hrep_nonneg : ∀ x ∈ List.replicate j h, 0 ≤ x :=
      fun _ hx => (List.mem_replicate.mp hx).2 ▸ hh.le
    have hrep_le := contDebtRepaid_le_discreteTrajectory_debt_repaid pos hpool
      hparams.ℓ_nonneg hrep_nonneg
    simp only [List.sum_replicate, nsmul_eq_mul] at hrep_le
    have hbcont_ge : cb * (X1 / (N : ℝ)) / 2 ≤ pos.b - contDebtRepaid pool params.ℓ t := by linarith
    have hbcont_pos : 0 < pos.b - contDebtRepaid pool params.ℓ t :=
      lt_of_lt_of_le (by positivity) hbcont_ge
    have hpool_j := discreteTrajectoryPool_eq_contPostPool hpool hparams.ℓ_nonneg hrep_nonneg
    simp only [List.sum_replicate, nsmul_eq_mul] at hpool_j
    have hhf_diff : healthFactor
        (discreteTrajectoryPosition pos pool params (List.replicate j h))
        (discreteTrajectoryPool pool params (List.replicate j h)) -
        contPostHealthFactor pos pool params.ℓ t ≤
        Mnum * (t * (C1 * X1 / (N : ℝ) ^ 4)) / ((cb * (X1 / (N : ℝ)) / 2) ^ 2) := by
      rw [healthFactor_eq_at_spotPrice, healthFactorAtPrice_def, hpool_j,
        discreteTrajectoryPosition_c, discreteTrajectoryPosition_θ,
        contPostHealthFactor_def, healthFactor_eq_at_spotPrice, healthFactorAtPrice_def]
      simp only [List.sum_replicate, nsmul_eq_mul, contPostPosition_def]
      set num := pos.θ * (contPostPool pool params.ℓ t).spotPrice * (pos.c - t * (1 + params.ℓ))
      have hsp : 0 < (contPostPool pool params.ℓ t).spotPrice :=
        CpmmPool.spotPrice_pos (CpmmPool.swapA_valid hpool (mul_nonneg ht0 h1ℓ.le))
      have hcol : 0 ≤ pos.c - t * (1 + params.ℓ) :=
        sub_nonneg.mpr ((le_div_iff₀ h1ℓ).mp (ht_le_X1.trans hX1_xc))
      have hnum0 : 0 ≤ num := by have := hpos.θ_pos; dsimp [num]; positivity
      have hnum_le : num ≤ Mnum := by
        have hp_le := CpmmPool.swapA_spotPrice_le hpool (mul_nonneg ht0 h1ℓ.le)
        rw [hMnum_eq]; dsimp [num]
        simp only [contPostPool_def, CpmmPool.spotPrice_def] at hp_le ⊢
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp_le hpos.θ_pos.le)
          (by linarith only [mul_nonneg ht0 h1ℓ.le]) hcol
          (mul_nonneg hpos.θ_pos.le (div_nonneg hB.le hA.le))
      rw [show num / (discreteTrajectoryPosition pos pool params (List.replicate j h)).b -
          num / (pos.b - contDebtRepaid pool params.ℓ t) =
          num * ((pos.b - contDebtRepaid pool params.ℓ t) -
            (discreteTrajectoryPosition pos pool params (List.replicate j h)).b) /
            ((discreteTrajectoryPosition pos pool params (List.replicate j h)).b *
              (pos.b - contDebtRepaid pool params.ℓ t)) by
            field_simp [hbj_pos.ne', hbcont_pos.ne']]
      have hsub_nn : 0 ≤ (pos.b - contDebtRepaid pool params.ℓ t) -
          (discreteTrajectoryPosition pos pool params (List.replicate j h)).b := by
        linarith only [hrep_le]
      have hrhs_nn : 0 ≤ t * (C1 * X1 / (N : ℝ) ^ 4) := by linarith only [hsub_nn, hgap_le]
      refine div_le_div₀ (mul_nonneg hMnum hrhs_nn)
        (mul_le_mul hnum_le (by linarith only [hgap_le]) hsub_nn hMnum) (by positivity) ?_
      rw [sq]; exact mul_le_mul hbj_ge hbcont_ge (by positivity) (by positivity)
    have hcont_mar : contPostHealthFactor pos pool params.ℓ t ≤
        params.CF - (cQ / (N : ℝ)) * t / Dmax := by
      have hden_t : 0 < pool.A + t * u := by positivity
      have htu : t * (1 - pool.γ) * (1 + params.ℓ) = t * u := by dsimp [u]; ring
      rw [contPostHealthFactor_expanded pos pool params.ℓ t (by rw [htu]; exact hden_t.ne'), htu]
      have hqden_pos : 0 < pos.b * (pool.A + t * u) ^ 2 - pool.B * t * (pool.A + t * u) := by
        rw [show pos.b * (pool.A + t * u) ^ 2 - pool.B * t * (pool.A + t * u) =
            (pos.b - contDebtRepaid pool params.ℓ t) * (pool.A + t * u) ^ 2 by
              rw [contDebtRepaid_def, htu]; field_simp [hden_t.ne']]
        positivity
      have hqden_le : pos.b * (pool.A + t * u) ^ 2 - pool.B * t * (pool.A + t * u) ≤ Dmax := by
        have hlin : pool.A + t * u ≤ pool.A + X1 * u := by
          linarith only [mul_le_mul_of_nonneg_right ht_le_X1 hu.le]
        have hsq : (pool.A + t * u) ^ 2 ≤ (pool.A + X1 * u) ^ 2 := by nlinarith only [hlin, hden_t]
        have hmul := mul_le_mul_of_nonneg_left hsq hpos.b_pos.le
        have hbt : 0 ≤ pool.B * t * (pool.A + t * u) := by positivity
        rw [hDmax_eq]; dsimp only [X1, u] at hmul ⊢; linarith only [hmul, hbt]
      rw [div_le_iff₀ hqden_pos]; rw [cfQuadratic_identity, htu] at hQ
      have hdiv_le : (cQ / (N : ℝ)) * t / Dmax *
          (pos.b * (pool.A + t * u) ^ 2 - pool.B * t * (pool.A + t * u)) ≤ (cQ / (N : ℝ)) * t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hDmax]
        exact mul_le_mul_of_nonneg_left hqden_le (by positivity)
      linarith
    have herr_lt_mar : Mnum * (t * (C1 * X1 / (N : ℝ) ^ 4)) /
        ((cb * (X1 / (N : ℝ)) / 2) ^ 2) ≤ (cQ / (N : ℝ)) * t / Dmax := by
      rw [show Mnum * (t * (C1 * X1 / (N : ℝ) ^ 4)) / ((cb * (X1 / (N : ℝ)) / 2) ^ 2) =
          (4 * Mnum * C1 / (cb ^ 2 * X1) * t) / (N : ℝ) ^ 2 by
            field_simp [hN_pos.ne', hcb.ne', hX1_pos.ne']; ring,
        div_le_div_iff₀ (by positivity) hDmax,
        show 4 * Mnum * C1 / (cb ^ 2 * X1) * t * Dmax =
          (4 * Mnum * C1 * Dmax / (cb ^ 2 * X1)) * t by ring,
        show cQ / (N : ℝ) * t * (N : ℝ) ^ 2 = cQ * (N : ℝ) * t by field_simp [hN_pos.ne']]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
        (by linarith only [hN_big, show cb ^ 2 * X1 * cQ * (N : ℝ) =
          cQ * (N : ℝ) * (cb ^ 2 * X1) by ring])) ht0
    linarith

private theorem replicate_prefix_admissible_and_bounds {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) (hhf0 : healthFactor pos pool ≤ params.CF)
    (hX1_pos : 0 < stageOneCap pos pool params) :
    ∃ N_adm : ℕ, 4 ≤ N_adm ∧ ∀ N : ℕ, N_adm ≤ N →
      let X1 := stageOneCap pos pool params
      let C1 := pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2
      let m := N ^ 3 * (N - 1)
      let h := X1 / ((N ^ 4 : ℕ) : ℝ)
      AdmissibleDiscreteTrajectory pos pool params (List.replicate m h) ∧
        healthFactor (discreteTrajectoryPosition pos pool params (List.replicate m h))
          (discreteTrajectoryPool pool params (List.replicate m h)) ≤ params.CF ∧
        0 < (discreteTrajectoryPosition pos pool params (List.replicate m h)).b ∧
        (m : ℝ) * h = X1 * (1 - 1 / (N : ℝ)) ∧
        contLiqProfit pool params.ℓ (X1 * (1 - 1 / (N : ℝ))) -
            trajectoryProfit pool params.ℓ (List.replicate m h) ≤ C1 * X1 ^ 2 / (N : ℝ) ^ 4 ∧
        (pos.b - (discreteTrajectoryPosition pos pool params (List.replicate m h)).b) -
            contDebtRepaid pool params.ℓ (X1 * (1 - 1 / (N : ℝ))) ≤
          C1 * X1 ^ 2 / (N : ℝ) ^ 4 := by
  set X1 := stageOneCap pos pool params; set u := (1 - pool.γ) * (1 + params.ℓ)
  have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
  have h1ℓ := hparams.one_add_ℓ_pos; have hu : 0 < u := by positivity
  have hX1_xc : X1 ≤ collateralCap pos params := by
    dsimp [X1]; rw [stageOneCap_def]
    exact (minRealWithTop_le_left _ _).trans (minRealWithTop_le_left _ _)
  have hX1_xb : (X1 : WithTop ℝ) ≤ fullDebtCapLiteral pos pool params := by
    dsimp [X1]; rw [stageOneCap_def]
    exact (WithTop.coe_le_coe.mpr (minRealWithTop_le_left _ _)).trans
      (coe_minRealWithTop_le_right _ _)
  have hX1_debt := (contDebtRepaid_le_iff hpos hpool hparams hX1_pos.le).mpr hX1_xb
  obtain ⟨cQ, hcQ, hQ_bnd⟩ := cfQuad_subinterval_bound hpos hpool hparams hliq hhf0 hX1_pos
  set C1 := pool.B * u / pool.A ^ 2; set cb := pool.A * pool.B / (pool.A + X1 * u) ^ 2
  set Mnum := pos.θ * (pool.B / pool.A) * pos.c; set Dmax := (pool.A + X1 * u) ^ 2 * pos.b
  have hC1 : 0 < C1 := by positivity
  have hcb : 0 < cb := by positivity
  have hDmax : 0 < Dmax := by have := hpos.b_pos; positivity
  have hMnum : 0 ≤ Mnum := by have := hpos.θ_pos; have := hpos.c_nonneg; positivity
  obtain ⟨N_adm, hN_adm⟩ := exists_nat_gt (max 4 (max (2 * C1 * X1 / cb)
    (max (2 * (pool.B / pool.A) / (params.κ * cb)) (4 * Mnum * C1 * Dmax / (cb ^ 2 * X1 * cQ)))))
  have hN_adm_ge4 : 4 ≤ N_adm := by
    have : (4 : ℝ) < N_adm := lt_of_le_of_lt (le_max_left _ _) hN_adm; exact_mod_cast this.le
  refine ⟨N_adm, hN_adm_ge4, fun N hN => ?_⟩
  have hN_gt : max 4 (max (2 * C1 * X1 / cb) (max (2 * (pool.B / pool.A) / (params.κ * cb))
      (4 * Mnum * C1 * Dmax / (cb ^ 2 * X1 * cQ)))) < N :=
    lt_of_lt_of_le hN_adm (Nat.cast_le.mpr hN)
  have hN_ge4 : 4 ≤ N := le_trans hN_adm_ge4 hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  dsimp only
  set m := N ^ 3 * (N - 1); set h := X1 / ((N ^ 4 : ℕ) : ℝ)
  have hM_cast : ((N ^ 4 : ℕ) : ℝ) = (N : ℝ) ^ 4 := Nat.cast_pow N 4
  have hh_pos : 0 < h := div_pos hX1_pos (by positivity)
  have hm_eq : (m : ℝ) * h = X1 * (1 - 1 / (N : ℝ)) := by
    have hm_cast : (m : ℝ) = (N : ℝ) ^ 3 * ((N : ℝ) - 1) := by
      dsimp [m]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [h]; rw [hm_cast, hM_cast]; field_simp [hN_pos.ne']
  have hm_lt_M : m < N ^ 4 := by
    dsimp [m]; have : N ^ 3 * (N - 1) < N ^ 3 * N :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    linarith [show N ^ 4 = N ^ 3 * N by ring]
  have hN_gt1' : 2 * C1 * X1 < cb * N := by
    have := (div_lt_iff₀ hcb).mp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt)
    linarith
  have hN_gt2' : 2 * (pool.B / pool.A) < params.κ * cb * N := by
    have := (div_lt_iff₀ (mul_pos hparams.κ_pos hcb)).mp (lt_of_le_of_lt
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN_gt)
    linarith
  have hN_gt3' : 4 * Mnum * C1 * Dmax < cb ^ 2 * X1 * cQ * N := by
    have := (div_lt_iff₀ (show 0 < cb ^ 2 * X1 * cQ by positivity)).mp (lt_of_le_of_lt
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN_gt)
    linarith
  have hstep_all : ∀ j ≤ m,
      healthFactor (discreteTrajectoryPosition pos pool params (List.replicate j h))
        (discreteTrajectoryPool pool params (List.replicate j h)) ≤ params.CF ∧
      cb * (X1 / (N : ℝ)) / 2 ≤
        (discreteTrajectoryPosition pos pool params (List.replicate j h)).b ∧
      pool.B / pool.A * h ≤
        params.κ * (discreteTrajectoryPosition pos pool params (List.replicate j h)).b := by
    intro j hj
    set t := (j : ℝ) * h
    have ht0 : 0 ≤ t := by positivity
    have ht_le : t ≤ X1 * (1 - 1 / (N : ℝ)) := by
      rw [← hm_eq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh_pos.le
    have ht_le_X1 : t ≤ X1 := by
      nlinarith only [ht_le, hX1_pos, hN_pos, div_nonneg one_pos.le hN_pos.le]
    have hdebt_gap := (replicate_profit_and_debt_gap hpool hparams.ℓ_nonneg hh_pos.le pos j).2
    have hcb_diff : cb * (X1 / (N : ℝ)) ≤ pos.b - contDebtRepaid pool params.ℓ t := by
      have hsub : contDebtRepaid pool params.ℓ X1 - contDebtRepaid pool params.ℓ t =
          pool.A * pool.B * (X1 - t) / ((pool.A + X1 * u) * (pool.A + t * u)) := by
        rw [contDebtRepaid_def, contDebtRepaid_def,
          show X1 * (1 - pool.γ) * (1 + params.ℓ) = X1 * u by dsimp [u]; ring,
          show t * (1 - pool.γ) * (1 + params.ℓ) = t * u by dsimp [u]; ring]
        have hd1 : 0 < pool.A + X1 * u := by positivity
        have hd2 : 0 < pool.A + t * u := by positivity
        field_simp [hd1.ne', hd2.ne']; ring
      have hge : cb * (X1 - t) ≤ pool.A * pool.B * (X1 - t) /
          ((pool.A + X1 * u) * (pool.A + t * u)) := by
        dsimp [cb]; rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr ht_le_X1))
          (by positivity) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (by linarith only [mul_le_mul_of_nonneg_right ht_le_X1 hu.le]) (by positivity)
      have hXt : X1 / (N : ℝ) ≤ X1 - t := by
        linarith only [ht_le, show X1 * (1 - 1 / (N : ℝ)) = X1 - X1 / (N : ℝ) by ring]
      linarith only [hX1_debt, hsub, hge, mul_le_mul_of_nonneg_left hXt hcb.le]
    have herr_le : (j : ℝ) * C1 * h ^ 2 ≤ t * (C1 * X1 / (N : ℝ) ^ 4) := by
      dsimp [t, h]; rw [hM_cast]; linarith [show (j : ℝ) * C1 * (X1 / (N : ℝ) ^ 4) ^ 2 =
        (j : ℝ) * (X1 / (N : ℝ) ^ 4) * (C1 * X1 / (N : ℝ) ^ 4) by ring]
    have herr_half : (j : ℝ) * C1 * h ^ 2 ≤ cb * (X1 / (N : ℝ)) / 2 := by
      have hj_le_M : (j : ℝ) ≤ (N : ℝ) ^ 4 := by
        rw [← hM_cast]; exact Nat.cast_le.mpr (hj.trans hm_lt_M.le)
      have hsq : C1 * X1 ^ 2 / (N : ℝ) ^ 4 ≤ cb * X1 / (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hN_gt1'.le (mul_nonneg hX1_pos.le hN_pos.le)
        have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_ge1]
        have hN24 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by nlinarith only [hN2, sq_nonneg (N : ℝ)]
        have h2 := mul_le_mul_of_nonneg_left hN24 (mul_pos hcb hX1_pos).le
        linarith only [h1, h2, show 2 * C1 * X1 * (X1 * (N : ℝ)) =
          C1 * X1 ^ 2 * (2 * (N : ℝ)) by ring,
          show cb * (N : ℝ) * (X1 * (N : ℝ)) = cb * X1 * (N : ℝ) ^ 2 by ring]
      have hjm : (j : ℝ) * C1 * h ^ 2 ≤ C1 * X1 ^ 2 / (N : ℝ) ^ 4 := by
        dsimp [h]; rw [hM_cast, show (X1 / (N : ℝ) ^ 4) ^ 2 = X1 ^ 2 / (N : ℝ) ^ 8 by ring]
        calc (j : ℝ) * C1 * (X1 ^ 2 / (N : ℝ) ^ 8)
          _ ≤ (N : ℝ) ^ 4 * C1 * (X1 ^ 2 / (N : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le_M hC1.le) (by positivity)
          _ = C1 * X1 ^ 2 / (N : ℝ) ^ 4 := by field_simp [hN_pos.ne']
      linarith only [hsq, hjm, show cb * X1 / (2 * (N : ℝ)) = cb * (X1 / (N : ℝ)) / 2 by ring]
    have hbj_ge : cb * (X1 / (N : ℝ)) / 2 ≤
        (discreteTrajectoryPosition pos pool params (List.replicate j h)).b := by
      linarith only [hdebt_gap, hcb_diff, herr_half]
    refine ⟨replicate_step_hf_le_CF hpos hpool hparams hcQ hh_pos hcb hDmax hMnum (by omega)
      hhf0 hX1_pos hX1_xc rfl rfl (hQ_bnd N (by omega) t ht0 ht_le) ht_le_X1 hbj_ge
      (hdebt_gap.trans herr_le) hN_gt3', hbj_ge, ?_⟩
    have hh_eq : h = X1 / (N : ℝ) ^ 4 := by dsimp [h]; rw [hM_cast]
    conv_lhs => rw [hh_eq]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc pool.B / pool.A * X1
      _ ≤ (params.κ * cb * (N : ℝ)) * X1 / 2 := by nlinarith only [hN_gt2', hX1_pos]
      _ ≤ params.κ * (cb * (X1 / (N : ℝ)) / 2) * (N : ℝ) ^ 4 := by
        rw [show params.κ * (cb * (X1 / (N : ℝ)) / 2) * (N : ℝ) ^ 4 =
            (params.κ * cb * (N : ℝ) * X1 / 2) * (N : ℝ) ^ 2 by field_simp [hN_pos.ne']]
        have hκ := hparams.κ_pos
        have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_ge1]
        have hfac : 0 ≤ params.κ * cb * (N : ℝ) * X1 / 2 := by positivity
        nlinarith only [hN2, hfac]
      _ ≤ params.κ * (discreteTrajectoryPosition pos pool params (List.replicate j h)).b *
            (N : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbj_ge hparams.κ_pos.le)
          (by positivity)
  have hadm : AdmissibleDiscreteTrajectory pos pool params (List.replicate m h) := by
    refine admissible_replicate_of_bounds hh_pos.le m pos pool params hpool hparams (fun j hj => ?_)
    obtain ⟨hhfj, _, hxbj⟩ := hstep_all j hj.le
    have ht1_le : ((j + 1 : ℕ) : ℝ) * h ≤ X1 * (1 - 1 / (N : ℝ)) := by
      rw [← hm_eq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)) hh_pos.le
    exact ⟨hhfj, ht1_le.trans ((by nlinarith only [hX1_pos, div_nonneg one_pos.le hN_pos.le] :
      X1 * (1 - 1 / (N : ℝ)) ≤ X1).trans hX1_xc), hxbj⟩
  obtain ⟨hhfm, hbm_ge, _⟩ := hstep_all m (le_refl m)
  obtain ⟨hpgap, hdgap⟩ := replicate_profit_and_debt_gap hpool hparams.ℓ_nonneg hh_pos.le pos m
  rw [hm_eq] at hpgap hdgap
  have hm_err : (m : ℝ) * C1 * h ^ 2 ≤ C1 * X1 ^ 2 / (N : ℝ) ^ 4 := by
    have hm_le_M : (m : ℝ) ≤ (N : ℝ) ^ 4 := by rw [← hM_cast]; exact Nat.cast_le.mpr hm_lt_M.le
    dsimp [h]; rw [hM_cast, show (X1 / (N : ℝ) ^ 4) ^ 2 = X1 ^ 2 / (N : ℝ) ^ 8 by ring]
    calc (m : ℝ) * C1 * (X1 ^ 2 / (N : ℝ) ^ 8)
      _ ≤ (N : ℝ) ^ 4 * C1 * (X1 ^ 2 / (N : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le_M hC1.le) (by positivity)
      _ = C1 * X1 ^ 2 / (N : ℝ) ^ 4 := by field_simp [hN_pos.ne']
  exact ⟨hadm, hhfm, lt_of_lt_of_le (by positivity) hbm_ge, hm_eq,
    hpgap.trans hm_err, hdgap.trans hm_err⟩

private theorem contLiqProfit_tail_le {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ X1 : ℝ} (hℓ : 0 ≤ ℓ) (hprof : 1 ≤ (1 - pool.γ) * (1 + ℓ)) (hX1 : 0 ≤ X1)
    {N : ℕ} (hN : 1 ≤ N) :
    contLiqProfit pool ℓ X1 - contLiqProfit pool ℓ (X1 * (1 - 1 / (N : ℝ))) ≤
      pool.B * ((1 - pool.γ) * (1 + ℓ) - 1) / pool.A * (X1 / (N : ℝ)) := by
  set u := (1 - pool.γ) * (1 + ℓ)
  set t := X1 * (1 - 1 / (N : ℝ))
  have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hu : 0 < u := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1N : 0 ≤ 1 - 1 / (N : ℝ) :=
    sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.one_le_cast.mpr hN))
  have ht0 : 0 ≤ t := mul_nonneg hX1 h1N
  have hd1 : 0 < pool.A + t * u := by positivity
  have hd2 : 0 < pool.A + X1 * u := by positivity
  have hid : contLiqProfit pool ℓ X1 - contLiqProfit pool ℓ t =
      pool.B * (u - 1) * pool.A * (X1 - t) / ((pool.A + X1 * u) * (pool.A + t * u)) := by
    rw [contLiqProfit_def, contLiqProfit_def,
      show X1 * (1 - pool.γ) * (1 + ℓ) = X1 * u by dsimp [u]; ring,
      show t * (1 - pool.γ) * (1 + ℓ) = t * u by dsimp [u]; ring]
    field_simp [hd1.ne', hd2.ne']; dsimp [u]; ring
  have hXt : X1 - t = X1 / (N : ℝ) := by dsimp [t]; ring
  rw [hid, hXt, show pool.B * (u - 1) / pool.A * (X1 / (N : ℝ)) =
      pool.B * (u - 1) * pool.A * (X1 / (N : ℝ)) / (pool.A * pool.A) by field_simp [hA.ne']]
  have hu1 : 0 ≤ u - 1 := sub_nonneg.mpr hprof
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by nlinarith only [hX1, hu])
      (by nlinarith only [ht0, hu]) hA.le (by positivity))

private theorem singleStepProfit_contPostPool_gap {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ X1 X2 x_last' : ℝ} (hℓ : 0 ≤ ℓ) (hX1 : 0 ≤ X1) (hx0 : 0 ≤ x_last') (hxle : x_last' ≤ X2)
    {N : ℕ} (hN : 1 ≤ N) :
    let u := (1 - pool.γ) * (1 + ℓ)
    singleStepProfit (contPostPool pool ℓ X1) ℓ X2 -
        singleStepProfit (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))) ℓ x_last' ≤
      X2 * (2 * pool.B * X1 * u / (pool.A * (pool.A + X1 * u))) / (N : ℝ) +
        (pool.B * u / pool.A) * (X2 - x_last') := by
  dsimp only; set u := (1 - pool.γ) * (1 + ℓ)
  have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hu : 0 < u := by positivity
  have hX2 : 0 ≤ X2 := hx0.trans hxle
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1N : 0 ≤ 1 - 1 / (N : ℝ) :=
    sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.one_le_cast.mpr hN))
  set Abar := pool.A + X1 * u; set Am := pool.A + X1 * (1 - 1 / (N : ℝ)) * u
  have hAm_ge_A : pool.A ≤ Am := by dsimp [Am]; nlinarith [mul_nonneg hX1 h1N]
  have hAm_le_Abar : Am ≤ Abar := by
    dsimp [Am, Abar]
    nlinarith [mul_nonneg (mul_nonneg hX1 hu.le) (div_nonneg one_pos.le hN_pos.le)]
  have hAm_pos : 0 < Am := lt_of_lt_of_le hA hAm_ge_A
  have hAbar_pos : 0 < Abar := lt_of_lt_of_le hAm_pos hAm_le_Abar
  have hAbar_sub_Am : Abar - Am = X1 * u / (N : ℝ) := by
    dsimp [Abar, Am]; field_simp [hN_pos.ne']; ring
  have hpoolBar_A : (contPostPool pool ℓ X1).A = Abar := by
    rw [contPostPool_def, CpmmPool.swapA_A]; dsimp [Abar, u]; ring
  have hpoolBar_B : (contPostPool pool ℓ X1).B = pool.A * pool.B / Abar := by
    rw [contPostPool_def, CpmmPool.swapA_B]; dsimp [Abar, u]
    rw [show X1 * (1 + ℓ) * (1 - pool.γ) = X1 * ((1 - pool.γ) * (1 + ℓ)) by ring]
  have hpoolm_A : (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))).A = Am := by
    rw [contPostPool_def, CpmmPool.swapA_A]; dsimp [Am, u]; ring
  have hpoolm_B : (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))).B = pool.A * pool.B / Am := by
    rw [contPostPool_def, CpmmPool.swapA_B]; dsimp [Am, u]
    rw [show X1 * (1 - 1 / (N : ℝ)) * (1 + ℓ) * (1 - pool.γ) =
      X1 * (1 - 1 / (N : ℝ)) * ((1 - pool.γ) * (1 + ℓ)) by ring]
  have hγ1 : (contPostPool pool ℓ X1).γ = pool.γ := rfl
  have hγ2 : (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))).γ = pool.γ := rfl
  have hshift1 : singleStepProfit (contPostPool pool ℓ X1) ℓ X2 -
      singleStepProfit (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))) ℓ X2 ≤
      X2 * (2 * pool.B * X1 * u / (pool.A * Abar)) / (N : ℝ) := by
    rw [singleStepProfit_eq, singleStepProfit_eq, hγ1, hγ2,
      hpoolBar_A, hpoolBar_B, hpoolm_A, hpoolm_B]
    rw [show X2 * (1 + ℓ) * (1 - pool.γ) = X2 * u by dsimp [u]; ring,
      show pool.A * pool.B / Abar * X2 * (1 + ℓ) * (1 - pool.γ) =
        pool.A * pool.B / Abar * (X2 * u) by dsimp [u]; ring,
      show pool.A * pool.B / Am * X2 * (1 + ℓ) * (1 - pool.γ) =
        pool.A * pool.B / Am * (X2 * u) by dsimp [u]; ring]
    have ht1 : pool.A * pool.B / Abar * (X2 * u) / (Abar + X2 * u) ≤
        pool.A * pool.B / Am * (X2 * u) / (Am + X2 * u) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hAm_pos hAm_le_Abar)
          (by positivity)) (by positivity) (by linarith)
    have ht2 : pool.A * pool.B / Am * X2 / Am - pool.A * pool.B / Abar * X2 / Abar ≤
        X2 * (2 * pool.B * X1 * u / (pool.A * Abar)) / (N : ℝ) := by
      rw [show pool.A * pool.B / Am * X2 / Am - pool.A * pool.B / Abar * X2 / Abar =
          X2 * (pool.A * pool.B * (Abar + Am) * (Abar - Am)) / (Am ^ 2 * Abar ^ 2) by
            field_simp [hAm_pos.ne', hAbar_pos.ne']; ring, hAbar_sub_Am,
        show X2 * (2 * pool.B * X1 * u / (pool.A * Abar)) / (N : ℝ) =
          X2 * (pool.A * pool.B * (2 * Abar) * (X1 * u / (N : ℝ))) / (pool.A ^ 2 * Abar ^ 2) by
            field_simp [hA.ne', hAbar_pos.ne', hN_pos.ne']]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)) hX2)
        (by positivity)
        (mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_of_pos hA,
            abs_of_pos hAm_pos]; exact hAm_ge_A)) (by positivity))
    linarith
  have hshift2 : singleStepProfit (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))) ℓ X2 -
      singleStepProfit (contPostPool pool ℓ (X1 * (1 - 1 / (N : ℝ)))) ℓ x_last' ≤
      (pool.B * u / pool.A) * (X2 - x_last') := by
    rw [singleStepProfit_eq, singleStepProfit_eq, hγ2, hpoolm_A, hpoolm_B,
      show X2 * (1 + ℓ) * (1 - pool.γ) = X2 * u by dsimp [u]; ring,
      show x_last' * (1 + ℓ) * (1 - pool.γ) = x_last' * u by dsimp [u]; ring,
      show pool.A * pool.B / Am * X2 * (1 + ℓ) * (1 - pool.γ) =
        pool.A * pool.B / Am * (X2 * u) by dsimp [u]; ring,
      show pool.A * pool.B / Am * x_last' * (1 + ℓ) * (1 - pool.γ) =
        pool.A * pool.B / Am * (x_last' * u) by dsimp [u]; ring]
    have h2nd : pool.A * pool.B / Am * x_last' / Am ≤ pool.A * pool.B / Am * X2 / Am :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxle (by positivity)) hAm_pos.le
    have h1st : pool.A * pool.B / Am * (X2 * u) / (Am + X2 * u) -
        pool.A * pool.B / Am * (x_last' * u) / (Am + x_last' * u) ≤
        (pool.B * u / pool.A) * (X2 - x_last') := by
      have hd1 : 0 < Am + X2 * u := by positivity
      have hd2 : 0 < Am + x_last' * u := by positivity
      rw [show pool.A * pool.B / Am * (X2 * u) / (Am + X2 * u) -
          pool.A * pool.B / Am * (x_last' * u) / (Am + x_last' * u) =
          pool.A * pool.B * u * (X2 - x_last') / ((Am + X2 * u) * (Am + x_last' * u)) by
            field_simp [hAm_pos.ne', hd1.ne', hd2.ne']; ring,
        show (pool.B * u / pool.A) * (X2 - x_last') =
          pool.A * pool.B * u * (X2 - x_last') / (pool.A * pool.A) by field_simp [hA.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hxle))
        (by positivity) (mul_le_mul (by nlinarith) (by nlinarith) hA.le (by positivity))
    linarith
  linarith

private theorem debtCapActual_contPost_gap {pos pos_m : LendingPosition}
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {X1 : ℝ} (hX1 : 0 < X1) {N : ℕ} (hN : 1 ≤ N)
    (hposBar : (contPostPosition pos pool params.ℓ X1).Valid)
    (hdgap : (pos.b - pos_m.b) - contDebtRepaid pool params.ℓ (X1 * (1 - 1 / (N : ℝ))) ≤
        (pool.B * ((1 - pool.γ) * (1 + params.ℓ)) / pool.A ^ 2) * X1 ^ 2 / (N : ℝ)) :
    let u := (1 - pool.γ) * (1 + params.ℓ)
    let C1 := pool.B * u / pool.A ^ 2
    let Abar := pool.A + X1 * u
    debtCapActual (contPostPosition pos pool params.ℓ X1) (contPostPool pool params.ℓ X1) params -
        debtCapActual pos_m (contPostPool pool params.ℓ (X1 * (1 - 1 / (N : ℝ)))) params ≤
      (params.κ / (pool.A * pool.B)) *
        (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N : ℝ) := by
  dsimp only; set u := (1 - pool.γ) * (1 + params.ℓ); set C1 := pool.B * u / pool.A ^ 2
  set Abar := pool.A + X1 * u; set Am := pool.A + X1 * (1 - 1 / (N : ℝ)) * u
  have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
  have h1ℓ := hparams.one_add_ℓ_pos; have hu : 0 < u := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1N : 0 ≤ 1 - 1 / (N : ℝ) :=
    sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.one_le_cast.mpr hN))
  have hAm_le_Abar : Am ≤ Abar := by
    dsimp [Am, Abar]
    nlinarith [mul_nonneg (mul_nonneg hX1.le hu.le) (div_nonneg one_pos.le hN_pos.le)]
  have hAm_pos : 0 < Am := by dsimp [Am]; positivity
  have hAbar_pos : 0 < Abar := lt_of_lt_of_le hAm_pos hAm_le_Abar
  have hAbar_eq : (contPostPool pool params.ℓ X1).A = Abar := by
    rw [contPostPool_def, CpmmPool.swapA_A]; dsimp [Abar, u]; ring
  have hBbar_eq : (contPostPool pool params.ℓ X1).B = pool.A * pool.B / Abar := by
    rw [contPostPool_def, CpmmPool.swapA_B]; dsimp [Abar, u]
    rw [show X1 * (1 + params.ℓ) * (1 - pool.γ) = X1 * ((1 - pool.γ) * (1 + params.ℓ)) by ring]
  have hAm_eq : (contPostPool pool params.ℓ (X1 * (1 - 1 / (N : ℝ)))).A = Am := by
    rw [contPostPool_def, CpmmPool.swapA_A]; dsimp [Am, u]; ring
  have hBm_eq : (contPostPool pool params.ℓ (X1 * (1 - 1 / (N : ℝ)))).B = pool.A * pool.B / Am := by
    rw [contPostPool_def, CpmmPool.swapA_B]; dsimp [Am, u]
    rw [show X1 * (1 - 1 / (N : ℝ)) * (1 + params.ℓ) * (1 - pool.γ) =
      X1 * (1 - 1 / (N : ℝ)) * ((1 - pool.γ) * (1 + params.ℓ)) by ring]
  rw [debtCapActual_def, debtCapActual_def, hAbar_eq, hBbar_eq, hAm_eq, hBm_eq,
    show params.κ * (contPostPosition pos pool params.ℓ X1).b * Abar / (pool.A * pool.B / Abar) -
      params.κ * pos_m.b * Am / (pool.A * pool.B / Am) =
      (params.κ / (pool.A * pool.B)) *
        ((contPostPosition pos pool params.ℓ X1).b * (Abar ^ 2 - Am ^ 2) +
          ((contPostPosition pos pool params.ℓ X1).b - pos_m.b) * Am ^ 2) by
      field_simp [hA.ne', hB.ne', hAbar_pos.ne', hAm_pos.ne']; ring]
  have hposBar_b_le : (contPostPosition pos pool params.ℓ X1).b ≤ pos.b := by
    rw [contPostPosition_def, contDebtRepaid_def]
    linarith [show 0 ≤ pool.B * X1 / (pool.A + X1 * (1 - pool.γ) * (1 + params.ℓ)) by positivity]
  have hrep_mono : contDebtRepaid pool params.ℓ (X1 * (1 - 1 / (N : ℝ))) ≤
      contDebtRepaid pool params.ℓ X1 := by
    rw [contDebtRepaid_def, contDebtRepaid_def,
      show X1 * (1 - 1 / (N : ℝ)) * (1 - pool.γ) * (1 + params.ℓ) =
        X1 * (1 - 1 / (N : ℝ)) * u by dsimp [u]; ring,
      show X1 * (1 - pool.γ) * (1 + params.ℓ) = X1 * u by dsimp [u]; ring,
      div_le_div_iff₀ hAm_pos hAbar_pos]
    have : X1 * (1 - 1 / (N : ℝ)) ≤ X1 := by nlinarith [div_nonneg one_pos.le hN_pos.le]
    nlinarith [mul_pos hA hB]
  have hb_diff : (contPostPosition pos pool params.ℓ X1).b - pos_m.b ≤ C1 * X1 ^ 2 / (N : ℝ) := by
    rw [contPostPosition_def]; linarith
  have hsq_diff : Abar ^ 2 - Am ^ 2 ≤ 2 * Abar * (X1 * u / (N : ℝ)) := by
    rw [show Abar ^ 2 - Am ^ 2 = (Abar + Am) * (Abar - Am) by ring,
      show Abar - Am = X1 * u / (N : ℝ) by dsimp [Abar, Am]; field_simp [hN_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ht1 : (contPostPosition pos pool params.ℓ X1).b * (Abar ^ 2 - Am ^ 2) ≤
      pos.b * (2 * Abar * (X1 * u / (N : ℝ))) :=
    (mul_le_mul_of_nonneg_left hsq_diff hposBar.b_pos.le).trans
      (mul_le_mul_of_nonneg_right hposBar_b_le (by positivity))
  have ht2 : ((contPostPosition pos pool params.ℓ X1).b - pos_m.b) * Am ^ 2 ≤
      (C1 * X1 ^ 2 / (N : ℝ)) * Abar ^ 2 :=
    (mul_le_mul_of_nonneg_right hb_diff (sq_nonneg Am)).trans
      (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_pos hAm_pos, abs_of_pos hAbar_pos]; exact hAm_le_Abar))
        (by positivity))
  have hterm : (contPostPosition pos pool params.ℓ X1).b * (Abar ^ 2 - Am ^ 2) +
      ((contPostPosition pos pool params.ℓ X1).b - pos_m.b) * Am ^ 2 ≤
      (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N : ℝ) := by
    linarith [show pos.b * (2 * Abar * (X1 * u / (N : ℝ))) + (C1 * X1 ^ 2 / (N : ℝ)) * Abar ^ 2 =
      (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N : ℝ) by ring]
  have := mul_le_mul_of_nonneg_left hterm
    (show 0 ≤ params.κ / (pool.A * pool.B) by have := hparams.κ_pos; positivity)
  linarith [show params.κ / (pool.A * pool.B) *
      ((pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N : ℝ)) =
      params.κ / (pool.A * pool.B) *
        (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N : ℝ) by ring]

/-- Asymptotic attainability of `algoProfitDiscrete` by admissible discrete liquidation
trajectories (Lemma 1 / Appendix A.1). -/
theorem exists_admissibleDiscreteTrajectory_near_algoProfitDiscrete {pos : LendingPosition}
    (hpos : pos.Valid) {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) {ε : ℝ} (hε : 0 < ε) :
    ∃ xs : List ℝ, AdmissibleDiscreteTrajectory pos pool params xs ∧
      algoProfitDiscrete pos pool params - ε < trajectoryProfit pool params.ℓ xs := by
  by_cases hcond : healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ
  · refine ⟨[], trivial, ?_⟩
    rw [algoProfitDiscrete_def, ite_eq_left_iff.mpr (fun h => absurd hcond h),
      trajectoryProfit_nil]; linarith
  · push Not at hcond; obtain ⟨hhf0, hγ⟩ := hcond
    have hnot_cond : ¬(healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ) :=
      not_or.mpr ⟨not_lt.mpr hhf0, not_le.mpr hγ⟩
    have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
      ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hγ).le
    set X1 := stageOneCap pos pool params; set X2 := stageTwoCapDiscrete pos pool params
    set u := (1 - pool.γ) * (1 + params.ℓ)
    have hX1_nonneg : 0 ≤ X1 := stageOneCap_nonneg hpos hpool hparams
    have hX2_nonneg : 0 ≤ X2 := stageTwoCapDiscrete_nonneg pos pool params
    have hA := hpool.A_pos; have hB := hpool.B_pos; have hret := hpool.one_sub_γ_pos
    have h1ℓ := hparams.one_add_ℓ_pos; have hu : 0 < u := by positivity
    by_cases hX1_zero : X1 = 0
    · by_cases hX2_zero : X2 = 0
      · refine ⟨[], trivial, ?_⟩
        rw [algoProfitDiscrete_def, ite_eq_right_iff.mpr (fun h => absurd h hnot_cond),
          show stageOneCap pos pool params = X1 from rfl,
          show stageTwoCapDiscrete pos pool params = X2 from rfl,
          hX1_zero, hX2_zero, contLiqProfit_zero, singleStepProfit_zero, trajectoryProfit_nil]
        linarith
      · have hX2_pos : 0 < X2 := lt_of_le_of_ne hX2_nonneg (Ne.symm hX2_zero)
        cases hcf : closingFactorCap pos pool params with
        | top => exfalso; apply hX2_zero; dsimp [X2]; rw [stageTwoCapDiscrete_def, hcf]
        | coe r =>
          have hr_le0 : r ≤ 0 := by
            by_contra hr_pos; push Not at hr_pos
            have hmin_pos : 0 < minRealWithTop (collateralCap pos params)
                (fullDebtCapLiteral pos pool params) := by
              dsimp [X2] at hX2_pos; rw [stageTwoCapDiscrete_def, hcf] at hX2_pos
              dsimp only at hX2_pos; split_ifs at hX2_pos with hbr
              · exact lt_of_le_of_lt (le_max_left 0 r) hbr
              · linarith
            have : 0 < X1 := by
              dsimp [X1]; rw [stageOneCap_def, hcf, WithTop.map_coe, minRealWithTop_coe]
              exact lt_min hmin_pos (lt_max_of_lt_right hr_pos)
            linarith
          have hr0 : max 0 r = 0 := max_eq_left hr_le0
          dsimp [X2] at hX2_pos; rw [stageTwoCapDiscrete_def, hcf] at hX2_pos
          dsimp only at hX2_pos; rw [hr0] at hX2_pos
          split_ifs at hX2_pos with hbr
          · have hpoolBar0 : contPostPool pool params.ℓ 0 = pool := by
              rw [contPostPool_def, zero_mul, CpmmPool.swapA_zero pool hA.ne']
            have hposBar0 : contPostPosition pos pool params.ℓ 0 = pos := by
              ext <;> simp [contPostPosition_def, contDebtRepaid_def]
            rw [hpoolBar0, hposBar0, sub_zero] at hX2_pos
            have hX2_eq : X2 =
              min (min (collateralCap pos params) (optimalTerminalStep pool params.ℓ))
                (debtCapActual pos pool params) := by
              dsimp [X2]; rw [stageTwoCapDiscrete_def, hcf]; dsimp only
              rw [hr0, ite_eq_left_iff.mpr (fun h => absurd hbr h), hpoolBar0, hposBar0, sub_zero]
              exact max_eq_right ((lt_max_iff.mp hX2_pos).resolve_left (lt_irrefl 0)).le
            refine ⟨[X2], ?_, ?_⟩
            · rw [admissibleDiscreteTrajectory_cons, admissibleDiscreteTrajectory_nil]
              refine ⟨hhf0, hX2_nonneg, ?_, ?_, trivial⟩
              · rw [hX2_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
              · rw [discreteStepDebt_le_iff hpool, hX2_eq]; exact min_le_right _ _
            · rw [algoProfitDiscrete_def, ite_eq_right_iff.mpr (fun h => absurd h hnot_cond),
                show stageOneCap pos pool params = X1 from rfl,
                show stageTwoCapDiscrete pos pool params = X2 from rfl,
                hX1_zero, contLiqProfit_zero, zero_add, hcf]; dsimp only
              rw [hr0, hpoolBar0, trajectoryProfit_cons, trajectoryProfit_nil, add_zero]; linarith
          · linarith
    · have hX1_pos : 0 < X1 := lt_of_le_of_ne hX1_nonneg (Ne.symm hX1_zero)
      obtain ⟨N_adm, hN_adm_ge4, hpref⟩ :=
        replicate_prefix_admissible_and_bounds hpos hpool hparams hliq hhf0 hX1_pos
      set C1 := pool.B * u / pool.A ^ 2; have hC1 : 0 < C1 := by positivity
      by_cases hX2_zero : X2 = 0
      · obtain ⟨N0, hN0⟩ := exists_nat_gt (max (N_adm : ℝ) (max (2 * C1 * X1 ^ 2 / ε)
          (2 * (pool.B * (u - 1) / pool.A) * X1 / ε)))
        have hN_ge : N_adm ≤ N0 := by
          have : (N_adm : ℝ) < N0 := lt_of_le_of_lt (le_max_left _ _) hN0; exact_mod_cast this.le
        have hN_ge4 : 4 ≤ N0 := le_trans hN_adm_ge4 hN_ge
        have hN_pos : (0 : ℝ) < N0 := Nat.cast_pos.mpr (by omega)
        obtain ⟨hadm, _, _, _, hpgap, _⟩ := hpref N0 hN_ge
        refine ⟨List.replicate (N0 ^ 3 * (N0 - 1)) (X1 / ((N0 ^ 4 : ℕ) : ℝ)), hadm, ?_⟩
        rw [algoProfitDiscrete_def, ite_eq_right_iff.mpr (fun h => absurd h hnot_cond),
          show stageOneCap pos pool params = X1 from rfl,
          show stageTwoCapDiscrete pos pool params = X2 from rfl,
          hX2_zero, singleStepProfit_zero, add_zero]
        have h1 : 2 * C1 * X1 ^ 2 < ε * N0 := by
          have := (div_lt_iff₀ hε).mp
            (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN0)
          linarith
        have h2 : 2 * (pool.B * (u - 1) / pool.A) * X1 < ε * N0 := by
          have := (div_lt_iff₀ hε).mp
            (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN0)
          linarith
        have hquad_err : C1 * X1 ^ 2 / (N0 : ℝ) ^ 4 < ε / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have hN3 : (1 : ℝ) ≤ (N0 : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
          have hN4 : (N0 : ℝ) ^ 4 = (N0 : ℝ) * (N0 : ℝ) ^ 3 := by ring
          nlinarith [mul_le_mul_of_nonneg_left hN3 (mul_pos hε hN_pos).le]
        have hlin_err : pool.B * (u - 1) / pool.A * (X1 / (N0 : ℝ)) < ε / 2 := by
          rw [show pool.B * (u - 1) / pool.A * (X1 / (N0 : ℝ)) =
            (pool.B * (u - 1) / pool.A * X1) / (N0 : ℝ) by ring,
            div_lt_div_iff₀ hN_pos two_pos]; linarith
        linarith [contLiqProfit_tail_le hpool hparams.ℓ_nonneg hprof hX1_pos.le (by omega : 1 ≤ N0)]
      · have hX2_pos : 0 < X2 := lt_of_le_of_ne hX2_nonneg (Ne.symm hX2_zero)
        cases hcf : closingFactorCap pos pool params with
        | top => exfalso; apply hX2_zero; dsimp [X2]; rw [stageTwoCapDiscrete_def, hcf]
        | coe r =>
          have hX2_def : X2 =
              if max 0 r < minRealWithTop (collateralCap pos params)
                  (fullDebtCapLiteral pos pool params) then
                max 0 (min (min (collateralCap pos params - max 0 r)
                    (optimalTerminalStep (contPostPool pool params.ℓ (max 0 r)) params.ℓ))
                  (debtCapActual (contPostPosition pos pool params.ℓ (max 0 r))
                    (contPostPool pool params.ℓ (max 0 r)) params))
              else 0 := by dsimp [X2]; rw [stageTwoCapDiscrete_def, hcf]
          have hbr : max 0 r < minRealWithTop (collateralCap pos params)
              (fullDebtCapLiteral pos pool params) := by
            by_contra hnbr; rw [ite_eq_right_iff.mpr (fun h => absurd h hnbr)] at hX2_def; linarith
          have hX1_eq_r0 : X1 = max 0 r := by
            dsimp [X1]; rw [stageOneCap_def, hcf, WithTop.map_coe, minRealWithTop_coe,
              min_eq_right hbr.le]
          have hX2_eq : X2 = min (min (collateralCap pos params - X1)
                (optimalTerminalStep (contPostPool pool params.ℓ X1) params.ℓ))
              (debtCapActual (contPostPosition pos pool params.ℓ X1)
                (contPostPool pool params.ℓ X1) params) := by
            rw [hX2_def, ite_eq_left_iff.mpr (fun h => absurd hbr h), ← hX1_eq_r0] at hX2_pos ⊢
            exact max_eq_right ((lt_max_iff.mp hX2_pos).resolve_left (lt_irrefl 0)).le
          have hX2_xc : X2 ≤ collateralCap pos params - X1 := by
            rw [hX2_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
          have hX2_debt : X2 ≤ debtCapActual (contPostPosition pos pool params.ℓ X1)
              (contPostPool pool params.ℓ X1) params := by rw [hX2_eq]; exact min_le_right _ _
          have hposBar : (contPostPosition pos pool params.ℓ X1).Valid :=
            contPostPosition_valid_of_lt_fullDebt hpos hpool hparams hX1_pos.le
              (hX1_eq_r0.symm ▸ hbr.le.trans (minRealWithTop_le_left _ _))
              (hX1_eq_r0.symm ▸ (WithTop.coe_lt_coe.mpr hbr).trans_le
                (coe_minRealWithTop_le_right _ _))
          set Abar := pool.A + X1 * u
          set K1 := C1 * X1 ^ 2 + pool.B * (u - 1) / pool.A * X1
          set K2 := X2 * (2 * pool.B * X1 * u / (pool.A * Abar)) +
            (pool.B * u / pool.A) * (params.κ / (pool.A * pool.B)) *
              (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2)
          obtain ⟨N0, hN0⟩ := exists_nat_gt (max (N_adm : ℝ) ((K1 + K2) / ε))
          have hN_ge : N_adm ≤ N0 := by
            have : (N_adm : ℝ) < N0 := lt_of_le_of_lt (le_max_left _ _) hN0; exact_mod_cast this.le
          have hN_ge4 : 4 ≤ N0 := le_trans hN_adm_ge4 hN_ge
          have hN_pos : (0 : ℝ) < N0 := Nat.cast_pos.mpr (by omega)
          have hN_ge1 : (1 : ℝ) ≤ N0 := Nat.one_le_cast.mpr (by omega)
          obtain ⟨hadm1, hhfm, hbm_pos, hm_eq, hpgap, hdgap⟩ := hpref N0 hN_ge
          set xs1 := List.replicate (N0 ^ 3 * (N0 - 1)) (X1 / ((N0 ^ 4 : ℕ) : ℝ))
          set pos_m := discreteTrajectoryPosition pos pool params xs1
          set pool_m := discreteTrajectoryPool pool params xs1
          set x_last' := min X2 (debtCapActual pos_m pool_m params)
          have hh_pos : 0 < X1 / ((N0 ^ 4 : ℕ) : ℝ) := div_pos hX1_pos (by positivity)
          have hxs1_nonneg : ∀ x ∈ xs1, 0 ≤ x :=
            fun _ hx => (List.mem_replicate.mp hx).2 ▸ hh_pos.le
          have hxs1_sum : xs1.sum = X1 * (1 - 1 / (N0 : ℝ)) := by
            simp only [xs1, List.sum_replicate, nsmul_eq_mul]; exact hm_eq
          have hpool_m_eq : pool_m = contPostPool pool params.ℓ (X1 * (1 - 1 / (N0 : ℝ))) := by
            dsimp [pool_m]
            rw [discreteTrajectoryPool_eq_contPostPool hpool hparams.ℓ_nonneg hxs1_nonneg, hxs1_sum]
          have h1N : 0 ≤ 1 - 1 / (N0 : ℝ) := sub_nonneg.mpr ((div_le_one hN_pos).mpr hN_ge1)
          have hpool_m_valid : pool_m.Valid := by
            rw [hpool_m_eq]
            exact CpmmPool.swapA_valid hpool (mul_nonneg (mul_nonneg hX1_pos.le h1N) h1ℓ.le)
          have hxlast_nonneg : 0 ≤ x_last' := le_min hX2_nonneg (by
            rw [debtCapActual_def]; have := hparams.κ_pos; have := hpool_m_valid.A_pos
            have := hpool_m_valid.B_pos; positivity)
          have hadm_full : AdmissibleDiscreteTrajectory pos pool params (xs1 ++ [x_last']) := by
            rw [admissibleDiscreteTrajectory_append_singleton]
            refine ⟨hadm1, hhfm, hxlast_nonneg, ?_,
              (discreteStepDebt_le_iff hpool_m_valid pos_m params x_last').mpr (min_le_right _ _)⟩
            rw [collateralCap_def, discreteTrajectoryPosition_c, hxs1_sum, le_div_iff₀ h1ℓ]
            have hx_le : x_last' ≤ collateralCap pos params - X1 * (1 - 1 / (N0 : ℝ)) :=
              (min_le_left _ _).trans (by nlinarith [div_nonneg one_pos.le hN_pos.le])
            rw [collateralCap_def] at hx_le
            have := mul_le_mul_of_nonneg_right hx_le h1ℓ.le
            rw [sub_mul, div_mul_cancel₀ _ h1ℓ.ne'] at this; linarith
          refine ⟨xs1 ++ [x_last'], hadm_full, ?_⟩
          rw [algoProfitDiscrete_def, ite_eq_right_iff.mpr (fun h => absurd h hnot_cond),
            show stageOneCap pos pool params = X1 from rfl,
            show stageTwoCapDiscrete pos pool params = X2 from rfl, hcf]; dsimp only
          rw [← hX1_eq_r0,
            trajectoryProfit_append_singleton hpool hparams.ℓ_nonneg x_last' hxs1_nonneg, hxs1_sum]
          have hpow_le : C1 * X1 ^ 2 / (N0 : ℝ) ^ 4 ≤ C1 * X1 ^ 2 / (N0 : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hN_pos]
            have hN3 : (1 : ℝ) ≤ (N0 : ℝ) ^ 3 := one_le_pow₀ hN_ge1
            have := mul_le_mul_of_nonneg_left hN3
              (mul_pos (mul_pos hC1 (sq_pos_of_pos hX1_pos)) hN_pos).le
            linarith [show (N0 : ℝ) ^ 4 = (N0 : ℝ) * (N0 : ℝ) ^ 3 by ring]
          have hstage1_gap : contLiqProfit pool params.ℓ X1 -
              trajectoryProfit pool params.ℓ xs1 ≤ K1 / (N0 : ℝ) := by
            have := contLiqProfit_tail_le hpool hparams.ℓ_nonneg hprof hX1_pos.le (by omega : 1 ≤
              N0)
            linarith [show K1 / (N0 : ℝ) = C1 * X1 ^ 2 / (N0 : ℝ) +
              pool.B * (u - 1) / pool.A * (X1 / (N0 : ℝ)) by dsimp [K1]; ring]
          have hx_gap : X2 - x_last' ≤ (params.κ / (pool.A * pool.B)) *
              (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N0 : ℝ) := by
            by_cases hmin : X2 ≤ debtCapActual pos_m pool_m params
            · rw [show x_last' = X2 from min_eq_left hmin, sub_self]
              have := hparams.κ_pos; have := hpos.b_pos; positivity
            · push Not at hmin
              have hd_gap := debtCapActual_contPost_gap hpool hparams hX1_pos
                (by omega : 1 ≤ N0) hposBar (hdgap.trans hpow_le)
              rw [show x_last' = debtCapActual pos_m pool_m params from min_eq_right hmin.le,
                hpool_m_eq]
              linarith
          have hstage2_gap := singleStepProfit_contPostPool_gap hpool hparams.ℓ_nonneg hX1_pos.le
            hxlast_nonneg (min_le_left _ _) (by omega : 1 ≤ N0)
          have hmul_arg :=
            mul_le_mul_of_nonneg_left hx_gap (show 0 ≤ pool.B * u / pool.A by positivity)
          have htot_lt : (K1 + K2) / (N0 : ℝ) < ε := by
            rw [div_lt_iff₀ hN_pos]
            have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hN0); linarith
          linarith [show K2 / (N0 : ℝ) = X2 * (2 * pool.B * X1 * u / (pool.A * Abar)) / (N0 : ℝ) +
              (pool.B * u / pool.A) * ((params.κ / (pool.A * pool.B)) *
                (pos.b * (2 * Abar * X1 * u) + C1 * X1 ^ 2 * Abar ^ 2) / (N0 : ℝ)) by
              dsimp [K2]; ring,
            show K1 / (N0 : ℝ) + K2 / (N0 : ℝ) = (K1 + K2) / (N0 : ℝ) by ring]

private theorem algoProfit_eq_algoProfitDiscrete {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hcap : stageTwoCap pos pool params ≤ stageTwoCapDiscrete pos pool params) :
    algoProfit pos pool params = algoProfitDiscrete pos pool params := by
  by_cases hcond : healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ
  · rw [algoProfit_def, algoProfitDiscrete_def,
      ite_eq_left_iff.mpr (fun h => absurd hcond h),
      ite_eq_left_iff.mpr (fun h => absurd hcond h)]
  · push Not at hcond
    have hnot : ¬(healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ) :=
      not_or.mpr ⟨not_lt.mpr hcond.1, not_le.mpr hcond.2⟩
    rw [← twoStageObjective_stageCaps_eq_algoProfit pos pool params hcond.1 hcond.2,
      twoStageObjective_def, algoProfitDiscrete_def,
      ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    dsimp only
    rw [le_antisymm hcap (stageTwoCapDiscrete_le_stageTwoCap hpos hpool hparams)]
    rfl

/-- Asymptotic attainability of `algoProfit` by admissible discrete liquidation trajectories
whenever the terminal step respects the discrete debt cap (`stageTwoCap ≤ stageTwoCapDiscrete`). -/
theorem exists_admissibleDiscreteTrajectory_near_algoProfit {pos : LendingPosition}
    (hpos : pos.Valid) {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params)
    (hcap : stageTwoCap pos pool params ≤ stageTwoCapDiscrete pos pool params)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ xs : List ℝ, AdmissibleDiscreteTrajectory pos pool params xs ∧
      algoProfit pos pool params - ε < trajectoryProfit pool params.ℓ xs := by
  rw [algoProfit_eq_algoProfitDiscrete hpos hpool hparams hcap]
  exact exists_admissibleDiscreteTrajectory_near_algoProfitDiscrete hpos hpool hparams hliq hε

/-- Multi-step discrete Bellman trajectory value function (Eq. (2) and Lemma 1,
`arxiv.tex:273,324`): `0` when `HF > CF`, and otherwise the supremum of cumulative profit
`trajectoryProfit pool params.ℓ xs` over all admissible finite sequences `xs : List ℝ` of discrete
liquidation steps. -/
@[expose] noncomputable def bellmanTrajectoryValue (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  if healthFactor pos pool > params.CF then
    0
  else
    sSup (trajectoryProfit pool params.ℓ '' {xs | AdmissibleDiscreteTrajectory pos pool params xs})

/-- Unfolding lemma for `bellmanTrajectoryValue`. -/
theorem bellmanTrajectoryValue_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    bellmanTrajectoryValue pos pool params =
      if healthFactor pos pool > params.CF then
        (0 : ℝ)
      else
        sSup (trajectoryProfit pool params.ℓ ''
          {xs | AdmissibleDiscreteTrajectory pos pool params xs}) :=
  rfl

/-- Bellman fixed-point recursion (Eq. (2), `arxiv.tex:273`) for `bellmanTrajectoryValue`: under
Remark 1's liquidity condition `0 ≤ cfGamma pos pool params`, `bellmanTrajectoryValue` satisfies
the exact single-step Bellman equation (with the `HF = CF` boundary repair and discrete single-step
debt cap `discreteStepDebt pool x ≤ params.κ * pos.b`). -/
theorem bellmanTrajectoryValue_bellman_eq {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) :
    bellmanTrajectoryValue pos pool params =
      if healthFactor pos pool > params.CF then
        (0 : ℝ)
      else
        sSup {v : ℝ | ∃ x : ℝ,
          0 ≤ x ∧
          x ≤ collateralCap pos params ∧
          discreteStepDebt pool x ≤ params.κ * pos.b ∧
          v = singleStepProfit pool params.ℓ x +
            bellmanTrajectoryValue (discretePostPosition pos pool params x)
              (discretePostPool pool params x) params} := by
  by_cases hhf : healthFactor pos pool > params.CF
  · rw [bellmanTrajectoryValue_def]; simp only [hhf, ↓reduceIte]
  · have hhf_le : healthFactor pos pool ≤ params.CF := not_lt.mp hhf
    simp only [hhf, ↓reduceIte]
    set S : Set ℝ :=
      trajectoryProfit pool params.ℓ '' {xs | AdmissibleDiscreteTrajectory pos pool params xs}
    set T : Set ℝ :=
      {v : ℝ | ∃ x : ℝ,
        0 ≤ x ∧
        x ≤ collateralCap pos params ∧
        discreteStepDebt pool x ≤ params.κ * pos.b ∧
        v = singleStepProfit pool params.ℓ x +
          bellmanTrajectoryValue (discretePostPosition pos pool params x)
            (discretePostPool pool params x) params}
    have hval_eq : bellmanTrajectoryValue pos pool params = sSup S := by
      rw [bellmanTrajectoryValue_def]; simp only [hhf, ↓reduceIte]; rfl
    have hS_bdd : BddAbove S :=
      ⟨algoProfitDiscrete pos pool params, fun _ ⟨_, hy, hEq⟩ =>
        hEq ▸ discreteTrajectoryProfit_le_algoProfitDiscrete hpos hpool hparams hliq hy⟩
    have hmem : bellmanTrajectoryValue pos pool params ∈ T := by
      refine ⟨0, le_refl 0, div_nonneg hpos.c_nonneg hparams.one_add_ℓ_pos.le, ?_, ?_⟩
      · rw [discreteStepDebt_def, mul_zero, zero_div]
        exact mul_nonneg hparams.κ_pos.le hpos.b_pos.le
      · have hd0 := discretePost_zero pos hpool.A_pos.ne' params
        rw [hd0.1, hd0.2, singleStepProfit_zero, zero_add]
    have hle : ∀ v ∈ T, v ≤ bellmanTrajectoryValue pos pool params := by
      rintro v ⟨x, hx0, hxc, hxb, rfl⟩
      rw [hval_eq]
      set pos' := discretePostPosition pos pool params x
      set pool' := discretePostPool pool params x
      have hpool'_eq : pool' = contPostPool pool params.ℓ x := rfl
      have hstep : ∀ ys : List ℝ, AdmissibleDiscreteTrajectory pos' pool' params ys →
          singleStepProfit pool params.ℓ x + trajectoryProfit pool' params.ℓ ys ≤ sSup S := by
        intro ys hys
        have hadm : AdmissibleDiscreteTrajectory pos pool params (x :: ys) :=
          ⟨hhf_le, hx0, hxc, hxb, hys⟩
        rw [hpool'_eq, ← trajectoryProfit_cons pool params.ℓ x ys]
        exact le_csSup hS_bdd ⟨x :: ys, hadm, rfl⟩
      rw [bellmanTrajectoryValue_def]
      split_ifs with hhf'
      · simpa [trajectoryProfit_nil] using hstep [] trivial
      · set S' : Set ℝ :=
          trajectoryProfit pool' params.ℓ ''
            {ys | AdmissibleDiscreteTrajectory pos' pool' params ys}
        have hS'_ne : S'.Nonempty := ⟨0, [], trivial, trajectoryProfit_nil _ _⟩
        have hS'_le : sSup S' ≤ sSup S - singleStepProfit pool params.ℓ x := by
          refine csSup_le hS'_ne ?_
          rintro w ⟨ys, hys, rfl⟩
          linarith [hstep ys hys]
        linarith
    exact le_antisymm (le_csSup ⟨bellmanTrajectoryValue pos pool params, hle⟩ hmem)
      (csSup_le ⟨bellmanTrajectoryValue pos pool params, hmem⟩ hle)

/-- Unconditional discrete-debt-cap Bellman trajectory optimality (Lemma 1, `arxiv.tex:324`):
under Remark 1's liquidity condition `0 ≤ cfGamma pos pool params`, `bellmanTrajectoryValue`
equals `algoProfitDiscrete pos pool params` without requiring
`stageTwoCap ≤ stageTwoCapDiscrete`. -/
theorem bellmanTrajectoryValue_eq_algoProfitDiscrete {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) :
    bellmanTrajectoryValue pos pool params = algoProfitDiscrete pos pool params := by
  rw [bellmanTrajectoryValue_def]
  split_ifs with hhf
  · rw [algoProfitDiscrete_def, ite_eq_left_iff.mpr (fun h => absurd (Or.inl hhf) h)]
  · have hbdd : BddAbove (trajectoryProfit pool params.ℓ ''
        {ys | AdmissibleDiscreteTrajectory pos pool params ys}) :=
      ⟨algoProfitDiscrete pos pool params, fun _ ⟨_, hy, hEq⟩ =>
        hEq ▸ discreteTrajectoryProfit_le_algoProfitDiscrete hpos hpool hparams hliq hy⟩
    refine le_antisymm
      (csSup_le ⟨0, [], trivial, trajectoryProfit_nil _ _⟩ fun _ ⟨_, hadm, hEq⟩ =>
        hEq ▸ discreteTrajectoryProfit_le_algoProfitDiscrete hpos hpool hparams hliq hadm)
      (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨xs, hadm, hgt⟩ := exists_admissibleDiscreteTrajectory_near_algoProfitDiscrete
      hpos hpool hparams hliq hε
    linarith [le_csSup hbdd ⟨xs, hadm, rfl⟩]

/-- Unconditional sandwich bounds for `bellmanTrajectoryValue`: the supremum over admissible
finite discrete liquidation trajectories always lies between `algoProfitDiscrete` and
`algoProfit`. -/
theorem bellmanTrajectoryValue_bounds {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) :
    algoProfitDiscrete pos pool params ≤ bellmanTrajectoryValue pos pool params ∧
      bellmanTrajectoryValue pos pool params ≤ algoProfit pos pool params := by
  rw [bellmanTrajectoryValue_eq_algoProfitDiscrete hpos hpool hparams hliq]
  exact ⟨le_refl _, algoProfitDiscrete_le_algoProfit hpos hpool hparams⟩

/-- **Lemma 1 (`arxiv.tex:324`, multi-step discrete trajectory optimality)**: whenever the terminal
step respects the discrete debt cap (`stageTwoCap ≤ stageTwoCapDiscrete`), the supremum value
`bellmanTrajectoryValue` over arbitrary finite sequences of discrete liquidation steps equals
`algoProfit pos pool params`. -/
theorem lemma1_bellman_trajectory_optimality {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params)
    (hcap : stageTwoCap pos pool params ≤ stageTwoCapDiscrete pos pool params) :
    bellmanTrajectoryValue pos pool params = algoProfit pos pool params := by
  have ⟨hlb, hub⟩ := bellmanTrajectoryValue_bounds hpos hpool hparams hliq
  rw [← algoProfit_eq_algoProfitDiscrete hpos hpool hparams hcap] at hlb
  exact le_antisymm hub hlb

/-- Non-vacuity witness for Lemma 1 (`lemma1_bellman_trajectory_optimality`): there exist valid
position, pool, and liquidation parameters in the active two-stage regime where both `stageOneCap`
and `stageTwoCap` are strictly positive and `stageTwoCap ≤ stageTwoCapDiscrete`. -/
theorem exists_lemma1_bellman_trajectory_instance :
    ∃ (pos : LendingPosition) (pool : CpmmPool) (params : LiquidationParams),
      pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      healthFactor pos pool < params.CF ∧
      pool.γ < feeThreshold params.ℓ ∧
      0 < cfGamma pos pool params ∧
      0 < stageOneCap pos pool params ∧
      0 < stageTwoCap pos pool params ∧
      stageTwoCap pos pool params ≤ stageTwoCapDiscrete pos pool params := by
  refine ⟨{ c := 241, b := 320, θ := 1 / 3 }, { A := 324, B := 1215, γ := 0 },
    { ℓ := 17 / 64, CF := 1, κ := 1 }, ?_⟩
  set pos : LendingPosition := { c := 241, b := 320, θ := 1 / 3 }
  set pool : CpmmPool := { A := 324, B := 1215, γ := 0 }
  set params : LiquidationParams := { ℓ := 17 / 64, CF := 1, κ := 1 }
  have hpos : pos.Valid := by rw [LendingPosition.valid_iff]; norm_num [pos]
  have hpool : pool.Valid := by rw [CpmmPool.valid_iff]; norm_num [pool]
  have hparams : params.Valid := by rw [LiquidationParams.valid_iff]; norm_num [params]
  have hhf : healthFactor pos pool < params.CF := by
    rw [healthFactor_def]; norm_num [pos, pool, params]
  have hfee : pool.γ < feeThreshold params.ℓ := by rw [feeThreshold_def]; norm_num [pool, params]
  have hΓ : cfGamma pos pool params = 32805 / 32 := by
    rw [cfGamma_def]; norm_num [pos, pool, params]
  have hΛ : cfLambda pos pool params = 557685 / 16 := by
    rw [cfLambda_def]; norm_num [pos, pool, params]
  have hD : cfDiscriminant pos pool params = (1541835 / 16) ^ 2 := by
    rw [cfDiscriminant_def, hΛ, hΓ]; norm_num [pos, pool, params]
  have hcf : closingFactorCap pos pool params = ↑(64 : ℝ) := by
    rw [closingFactorCap_def]; dsimp only; rw [hΓ, hΛ, hD, Real.sqrt_sq (by norm_num)]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]; congr 1; norm_num [params]
  have hxc : collateralCap pos params = 15424 / 81 := by
    rw [collateralCap_def]; norm_num [pos, params]
  have hxb : fullDebtCapLiteral pos pool params = ↑(128 : ℝ) := by
    rw [fullDebtCapLiteral_def, debtCapLiteral_def]; dsimp [pos, pool, params]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]; congr 1; norm_num
  have hmin : minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) =
    128 := by
    rw [hxc, hxb, minRealWithTop_coe]; norm_num
  have hst1 : stageOneCap pos pool params = 64 := by
    rw [stageOneCap_def, hcf, hmin, WithTop.map_coe, minRealWithTop_coe]; norm_num
  have hpool64 : contPostPool pool params.ℓ 64 = { A := 405, B := 972, γ := 0 } := by
    rw [contPostPool_def]
    ext <;> simp only [CpmmPool.swapA_A, CpmmPool.swapA_B, CpmmPool.swapA_γ] <;> norm_num [pool,
      params]
  have hpos64 : contPostPosition pos pool params.ℓ 64 = { c := 160, b := 128, θ := 1 / 3 } := by
    rw [contPostPosition_def, contDebtRepaid_def]; ext <;> norm_num [pos, pool, params]
  have hopt64 : optimalTerminalStep (contPostPool pool params.ℓ 64) params.ℓ = 40 := by
    rw [hpool64, optimalTerminalStep_def]; dsimp [params]
    rw [show (1 - (0 : ℝ)) * (1 + 17 / 64) = (9 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hdact64 : debtCapActual (contPostPosition pos pool params.ℓ 64)
      (contPostPool pool params.ℓ 64) params = 160 / 3 := by
    rw [hpos64, hpool64, debtCapActual_def]; norm_num [params]
  have hdlit64 : debtCapLiteral (contPostPosition pos pool params.ℓ 64)
      (contPostPool pool params.ℓ 64) params = ↑(64 : ℝ) := by
    rw [hpos64, hpool64, debtCapLiteral_def]; dsimp [params]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]; congr 1; norm_num
  have hst2 : stageTwoCap pos pool params = 40 := by
    rw [stageTwoCap_def, hcf]; dsimp only
    rw [show max (0 : ℝ) 64 = 64 by norm_num, hmin,
      ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (64 : ℝ) < 128) h),
      hxc, hopt64, hdlit64, minRealWithTop_coe]; norm_num
  have hst2d : stageTwoCapDiscrete pos pool params = 40 := by
    rw [stageTwoCapDiscrete_def, hcf]; dsimp only
    rw [show max (0 : ℝ) 64 = 64 by norm_num, hmin,
      ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (64 : ℝ) < 128) h),
      hxc, hopt64, hdact64]; norm_num
  exact ⟨hpos, hpool, hparams, hhf, hfee, by linarith, by linarith, by linarith, by linarith⟩

/-- Sharpness counterexample for the discrete-debt-cap condition in Lemma 1: Algorithm 1 Step 5
(`stageTwoCap`, using `debtCapLiteral`) can strictly exceed the discrete single-step debt cap
`debtCapActual`, causing `bellmanTrajectoryValue < algoProfit`. -/
theorem erratum7_algo1_step5_discrete_debt_cap :
    let pos : LendingPosition := ⟨10, 10, 1 / 10⟩
    let pool : CpmmPool := ⟨100, 1000, 0⟩
    let params : LiquidationParams := ⟨1, 1, 1⟩
    pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      healthFactor pos pool = params.CF ∧
      0 < cfGamma pos pool params ∧
      pool.γ < feeThreshold params.ℓ ∧
      stageTwoCapDiscrete pos pool params < stageTwoCap pos pool params ∧
      params.κ * pos.b < discreteStepDebt pool (stageTwoCap pos pool params) ∧
      bellmanTrajectoryValue pos pool params < algoProfit pos pool params := by
  intro pos pool params
  have hpos : pos.Valid := by rw [LendingPosition.valid_iff]; norm_num [pos]
  have hpool : pool.Valid := by rw [CpmmPool.valid_iff]; norm_num [pool]
  have hparams : params.Valid := by rw [LiquidationParams.valid_iff]; norm_num [params]
  have hhf : healthFactor pos pool = params.CF := by
    rw [healthFactor_def]; norm_num [pos, pool, params]
  have hΓ : cfGamma pos pool params = 1960 := by rw [cfGamma_def]; norm_num [pos, pool, params]
  have hfee : pool.γ < feeThreshold params.ℓ := by rw [feeThreshold_def]; norm_num [pool, params]
  have hΛ : cfLambda pos pool params = -76000 := by rw [cfLambda_def]; norm_num [pos, pool, params]
  have hD : cfDiscriminant pos pool params = 76000 ^ 2 := by
    rw [cfDiscriminant_def, hΛ, hΓ]; norm_num [pos, pool, params]
  have hcf : closingFactorCap pos pool params = ↑(0 : ℝ) := by
    rw [closingFactorCap_def]; dsimp only; rw [hΓ, hΛ, hD, Real.sqrt_sq (by norm_num)]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]; congr 1; norm_num [params]
  have hxc : collateralCap pos params = 5 := by rw [collateralCap_def]; norm_num [pos, params]
  have hdlit : debtCapLiteral pos pool params = ↑(50 / 49 : ℝ) := by
    rw [debtCapLiteral_def]; dsimp [pos, pool, params]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]; congr 1; norm_num
  have hxb : fullDebtCapLiteral pos pool params = ↑(50 / 49 : ℝ) := by
    rw [fullDebtCapLiteral_def]; exact hdlit
  have hdact : debtCapActual pos pool params = 1 := by
    rw [debtCapActual_def]; norm_num [pos, pool, params]
  have hopt_gt : (20 : ℝ) < optimalTerminalStep pool params.ℓ := by
    rw [optimalTerminalStep_def]; dsimp [pool, params]
    have hsq2 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [show (1 - (0 : ℝ)) * (1 + 1) = 2 by norm_num]; linarith
  have hpool0 : contPostPool pool params.ℓ 0 = pool := by
    rw [contPostPool_def, zero_mul, CpmmPool.swapA_zero pool hpool.A_pos.ne']
  have hpos0 : contPostPosition pos pool params.ℓ 0 = pos := by
    ext <;> simp [contPostPosition_def, contDebtRepaid_def]
  have hmin : minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) =
      50 / 49 := by rw [hxc, hxb, minRealWithTop_coe]; norm_num
  have hst1 : stageOneCap pos pool params = 0 := by
    rw [stageOneCap_def, hcf, hmin, WithTop.map_coe, minRealWithTop_coe]; norm_num
  have hmin5 : min (5 : ℝ) (optimalTerminalStep pool params.ℓ) = 5 := min_eq_left (by linarith)
  have hst2 : stageTwoCap pos pool params = 50 / 49 := by
    rw [stageTwoCap_def, hcf]; dsimp only
    rw [show max (0 : ℝ) 0 = 0 by norm_num, hmin,
      ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) < 50 / 49) h),
      hpool0, hpos0, hxc, hdlit, sub_zero, minRealWithTop_coe, hmin5]; norm_num
  have hst2d : stageTwoCapDiscrete pos pool params = 1 := by
    rw [stageTwoCapDiscrete_def, hcf]; dsimp only
    rw [show max (0 : ℝ) 0 = 0 by norm_num, hmin,
      ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) < 50 / 49) h),
      hpool0, hpos0, hxc, hdact, sub_zero, hmin5]; norm_num
  have hdebt_exceeds : params.κ * pos.b < discreteStepDebt pool (stageTwoCap pos pool params) := by
    rw [hst2, discreteStepDebt_def]; norm_num [pos, pool, params]
  have halgo : algoProfit pos pool params = 480 / 49 := by
    rw [← twoStageObjective_stageCaps_eq_algoProfit pos pool params hhf.le hfee,
      twoStageObjective_def]; dsimp only; rw [hcf]; dsimp only
    rw [show max (0 : ℝ) 0 = 0 by norm_num, hpool0, hst1, hst2, contLiqProfit_zero, zero_add,
      singleStepProfit_eq]; norm_num [pool, params]
  have hzero_b_traj : ∀ (p : LendingPosition) (pl : CpmmPool), pl.Valid → p.b = 0 →
      ∀ ys : List ℝ, AdmissibleDiscreteTrajectory p pl params ys →
        trajectoryProfit pl params.ℓ ys = 0 := by
    intro p pl hpl hpb ys
    induction ys generalizing p pl with
    | nil => intro _; exact trajectoryProfit_nil pl params.ℓ
    | cons y zs ih =>
      intro hadm; rw [admissibleDiscreteTrajectory_cons] at hadm
      have hy0 : y = 0 := by
        have hstep := hadm.2.2.2.1; rw [discreteStepDebt_def, hpb, mul_zero] at hstep
        have hnonneg := div_nonneg (mul_nonneg hpl.B_pos.le hadm.2.1) hpl.A_pos.le
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp
          (le_antisymm hstep hnonneg)).resolve_right hpl.A_pos.ne')).resolve_left hpl.B_pos.ne'
      subst hy0
      have hpl' : discretePostPool pl params 0 = pl := by
        rw [discretePostPool_def, discreteStepCollateral_def, zero_mul,
          CpmmPool.swapA_zero pl hpl.A_pos.ne']
      rw [trajectoryProfit_cons, singleStepProfit_zero, zero_add,
        show contPostPool pl params.ℓ 0 = pl by
          rw [contPostPool_def, zero_mul, CpmmPool.swapA_zero pl hpl.A_pos.ne']]
      rw [hpl'] at hadm
      exact ih (discretePostPosition p pl params 0) pl hpl
        (by simp [discretePostPosition_def, discreteStepDebt_def, hpb]) hadm.2.2.2.2
  have htraj_le : ∀ xs : List ℝ, AdmissibleDiscreteTrajectory pos pool params xs →
      trajectoryProfit pool params.ℓ xs ≤ 490 / 51 := by
    intro xs; induction xs with
    | nil => intro _; rw [trajectoryProfit_nil]; norm_num
    | cons x ys ih =>
      intro hadm; rw [admissibleDiscreteTrajectory_cons] at hadm
      obtain ⟨_, hx0, _, hxb, hadm_ys⟩ := hadm
      by_cases hx_zero : x = 0
      · subst hx_zero
        have hp0 : discretePostPosition pos pool params 0 = pos := by
          ext <;> simp [discretePostPosition_def, discreteStepDebt_def, discreteStepCollateral_def]
        rw [show discretePostPool pool params 0 = pool from hpool0, hp0] at hadm_ys
        rw [trajectoryProfit_cons, singleStepProfit_zero, zero_add, hpool0]; exact ih hadm_ys
      · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
        have hx_le1 : x ≤ 1 := by
          rw [discreteStepDebt_def] at hxb; dsimp [pos, pool, params] at hxb; linarith
        have hprof_x : singleStepProfit pool params.ℓ x ≤ 490 / 51 := by
          have := singleStepProfit_mono_le_optimal hpool hparams.ℓ_nonneg hx0 hx_le1 (by linarith)
          linarith [show singleStepProfit pool params.ℓ 1 = 490 / 51 by
            rw [singleStepProfit_eq]; norm_num [pool, params]]
        have hys_zero : trajectoryProfit (contPostPool pool params.ℓ x) params.ℓ ys = 0 := by
          by_cases hx1 : x = 1
          · subst hx1
            exact hzero_b_traj (discretePostPosition pos pool params 1)
              (discretePostPool pool params 1)
              (CpmmPool.swapA_valid hpool (mul_nonneg hx0 hparams.one_add_ℓ_pos.le))
              (by simp only [discretePostPosition_def, discreteStepDebt_def]; norm_num [pos, pool])
              ys hadm_ys
          · have hx_lt1 : x < 1 := lt_of_le_of_ne hx_le1 hx1
            cases ys with
            | nil => exact trajectoryProfit_nil _ _
            | cons y zs =>
              exfalso; rw [admissibleDiscreteTrajectory_cons] at hadm_ys
              have hhf1 := hadm_ys.1
              rw [healthFactor_def, discretePostPosition_def, discretePostPool_def,
                discreteStepCollateral_def, discreteStepDebt_def,
                CpmmPool.swapA_A, CpmmPool.swapA_B] at hhf1
              dsimp [pos, pool, params] at hhf1
              have hA1 : 0 < 100 + x * (1 + 1) * (1 - 0) := by linarith
              have hb1 : 0 < 10 - 1000 * x / 100 := by linarith
              rw [div_le_iff₀ (mul_pos hA1 hb1)] at hhf1
              have hmul := mul_le_mul_of_nonneg_right hhf1 hA1.le
              rw [show 1 / 10 * (100 * 1000 / (100 + x * (1 + 1) * (1 - 0))) *
                  (10 - x * (1 + 1)) * (100 + x * (1 + 1) * (1 - 0)) = 10000 * (10 - 2 * x) by
                    field_simp [hA1.ne']; ring,
                show 1 * ((100 + x * (1 + 1) * (1 - 0)) * (10 - 1000 * x / 100)) *
                  (100 + x * (1 + 1) * (1 - 0)) = (100 + 2 * x) ^ 2 * (10 - 10 * x) by ring] at hmul
              have : 10000 * (10 - 2 * x) - (100 + 2 * x) ^ 2 * (10 - 10 * x) =
                  x * (76000 + 3960 * x + 40 * x ^ 2) := by ring
              nlinarith [sq_nonneg x]
        rw [trajectoryProfit_cons, hys_zero, add_zero]; exact hprof_x
  have hval_le : bellmanTrajectoryValue pos pool params ≤ 490 / 51 := by
    rw [bellmanTrajectoryValue_def, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hhf.le))]
    exact csSup_le ⟨0, [], trivial, trajectoryProfit_nil _ _⟩ fun _ ⟨xs, hadm, hEq⟩ =>
      hEq ▸ htraj_le xs hadm
  exact ⟨hpos, hpool, hparams, hhf, by linarith, hfee, by linarith, hdebt_exceeds, by linarith⟩

end Papers.arxiv_2602_12104
