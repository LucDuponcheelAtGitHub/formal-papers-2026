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

public import Papers.arxiv_2602_12104.OptimalLiquidation

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Value Function and Lemma 1 Optimality

Formalization of the dynamic programming formulation (Eq. (2), `arxiv.tex:273`), multi-step
discrete liquidation trajectories, monotonicity of continuous and terminal liquidation profits, and
Lemma 1 (`arxiv.tex:324`) proving equivalence with Algorithm 1 (`algoProfit`) from Sadeghi and
Feinstein, *Liquidation Dynamics in DeFi and the Role of Transaction Fees* (`arXiv:2602.12104v1`),
proved under standard Lean axioms.

## Main declarations
- `bellmanAdmissibleSetLiteral`, `bellmanOperatorLiteral`: literal Bellman operator from Eq. (2)
  (`arxiv.tex:273`), plus `bellmanOperatorLiteral_self_loop` showing the `x = 0` self-loop and
  `CF` boundary blockage.
- `trajectoryProfit`, `trajectoryProfit_le_contLiqProfit`: cumulative profit of an arbitrary
  finite sequence of discrete liquidation steps and its upper bound by `contLiqProfit`.
- `contLiqProfit_mono`, `singleStepProfit_mono_le_optimal`: monotonicity of stage-1 continuous
  profit and stage-2 terminal profit up to `x*`.
- `bellmanValueRepaired`, `lemma1_dp_optimality`: two-stage dynamic programming value function
  and equivalence with `algoProfit` (see `Papers/arxiv_2602_12104/BellmanOptimality.lean` for the
  full multi-step discrete trajectory value function `bellmanTrajectoryValue`, its Bellman
  fixed-point equation `bellmanTrajectoryValue_bellman_eq`, and
  `lemma1_bellman_trajectory_optimality`).
- `singleStepProfit_le_algoProfit`: incremental liquidation dominates any single lump-sum step.
- `algoProfit_nonneg`, `algoProfit_le_two_mul_B`: non-negativity and reserve-proportional upper
  bound on `algoProfit` used in the limiting sandwich-attack analysis.
-/

public section

namespace Papers.arxiv_2602_12104

/-- Literal admissible action set `[0, min {x_c, x_{κb}, x_{cf}}]` from Eq. (2)
(`arxiv.tex:273`). -/
@[expose] noncomputable def bellmanAdmissibleSetLiteral (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧
    x ≤ collateralCap pos params ∧
    (x : WithTop ℝ) ≤ debtCapLiteral pos pool params ∧
    (x : WithTop ℝ) ≤ closingFactorCap pos pool params}

/-- Unfolding lemma for `bellmanAdmissibleSetLiteral`. -/
theorem bellmanAdmissibleSetLiteral_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    bellmanAdmissibleSetLiteral pos pool params =
      {x : ℝ | 0 ≤ x ∧
        x ≤ collateralCap pos params ∧
        (x : WithTop ℝ) ≤ debtCapLiteral pos pool params ∧
        (x : WithTop ℝ) ≤ closingFactorCap pos pool params} :=
  rfl

/-- Zero belongs to `bellmanAdmissibleSetLiteral` whenever all three threshold caps are
non-negative. -/
theorem zero_mem_bellmanAdmissibleSetLiteral {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams}
    (hc : 0 ≤ collateralCap pos params)
    (hb : (0 : WithTop ℝ) ≤ debtCapLiteral pos pool params)
    (hcf : (0 : WithTop ℝ) ≤ closingFactorCap pos pool params) :
    (0 : ℝ) ∈ bellmanAdmissibleSetLiteral pos pool params :=
  ⟨le_refl 0, hc, hb, hcf⟩

/-- Literal Bellman operator from Eq. (2) (`arxiv.tex:273`). -/
@[expose] noncomputable def bellmanOperatorLiteral (params : LiquidationParams)
    (V : LendingPosition → CpmmPool → ℝ) (pos : LendingPosition) (pool : CpmmPool) : ℝ :=
  if healthFactor pos pool ≤ params.CF then
    sSup ((fun x => singleStepProfit pool params.ℓ x +
      V (discretePostPosition pos pool params x) (discretePostPool pool params x)) ''
      bellmanAdmissibleSetLiteral pos pool params)
  else
    0

/-- Unfolding lemma for `bellmanOperatorLiteral`. -/
theorem bellmanOperatorLiteral_def (params : LiquidationParams)
    (V : LendingPosition → CpmmPool → ℝ) (pos : LendingPosition) (pool : CpmmPool) :
    bellmanOperatorLiteral params V pos pool =
      if healthFactor pos pool ≤ params.CF then
        sSup ((fun x => singleStepProfit pool params.ℓ x +
          V (discretePostPosition pos pool params x) (discretePostPool pool params x)) ''
          bellmanAdmissibleSetLiteral pos pool params)
      else
        0 :=
  rfl

/-- At `x = 0`, the discrete transition leaves `(pos, pool)` unchanged (`discretePostPosition`
and `discretePostPool` reduce to `pos` and `pool` when `pool.A ≠ 0`). -/
theorem discretePost_zero (pos : LendingPosition) {pool : CpmmPool} (hA : pool.A ≠ 0)
    (params : LiquidationParams) :
    discretePostPosition pos pool params 0 = pos ∧
      discretePostPool pool params 0 = pool := by
  refine ⟨?_, ?_⟩
  · ext <;> simp [discretePostPosition_def, discreteStepCollateral_def, discreteStepDebt_def]
  · simp [discretePostPool_def, discreteStepCollateral_def, CpmmPool.swapA_zero pool hA]

/-- Tautological `x = 0` self-loop in Eq. (2) (`arxiv.tex:273`): whenever
`0 ∈ bellmanAdmissibleSetLiteral`, `healthFactor pos pool ≤ params.CF`, and the Bellman image is
bounded above, `V pos pool ≤ bellmanOperatorLiteral params V pos pool`. -/
theorem bellmanOperatorLiteral_self_loop {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams} (V : LendingPosition → CpmmPool → ℝ)
    (hA : pool.A ≠ 0) (hhf : healthFactor pos pool ≤ params.CF)
    (h0 : (0 : ℝ) ∈ bellmanAdmissibleSetLiteral pos pool params)
    (hbdd : BddAbove ((fun x => singleStepProfit pool params.ℓ x +
      V (discretePostPosition pos pool params x) (discretePostPool pool params x)) ''
      bellmanAdmissibleSetLiteral pos pool params)) :
    V pos pool ≤ bellmanOperatorLiteral params V pos pool := by
  rw [bellmanOperatorLiteral_def]
  split_ifs
  have hmem : V pos pool ∈ (fun x => singleStepProfit pool params.ℓ x +
      V (discretePostPosition pos pool params x) (discretePostPool pool params x)) ''
      bellmanAdmissibleSetLiteral pos pool params := by
    refine ⟨0, h0, ?_⟩
    dsimp only
    obtain ⟨hpos0, hpool0⟩ := discretePost_zero pos hA params
    rw [hpos0, hpool0, singleStepProfit_zero, zero_add]
  exact le_csSup hbdd hmem

/-- Cumulative profit generated by executing a finite sequence `xs : List ℝ` of sequential
discrete liquidation steps starting from CPMM pool `pool` with bonus `ℓ`. -/
@[expose] noncomputable def trajectoryProfit (pool : CpmmPool) (ℓ : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => singleStepProfit pool ℓ x + trajectoryProfit (contPostPool pool ℓ x) ℓ xs

@[simp]
theorem trajectoryProfit_nil (pool : CpmmPool) (ℓ : ℝ) :
    trajectoryProfit pool ℓ [] = 0 :=
  rfl

@[simp]
theorem trajectoryProfit_cons (pool : CpmmPool) (ℓ x : ℝ) (xs : List ℝ) :
    trajectoryProfit pool ℓ (x :: xs) =
      singleStepProfit pool ℓ x + trajectoryProfit (contPostPool pool ℓ x) ℓ xs :=
  rfl

/-- Every finite sequence of non-negative discrete liquidation steps `xs` achieves cumulative
profit bounded above by the continuous infinitesimal liquidation profit `contLiqProfit` at
total liquidated size `xs.sum` (Lemma 1 / Appendix A.1 multi-step dominance). -/
theorem trajectoryProfit_le_contLiqProfit {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ {xs : List ℝ}, (∀ x ∈ xs, 0 ≤ x) →
      trajectoryProfit pool ℓ xs ≤ contLiqProfit pool ℓ xs.sum
  | [], _ => by simp
  | x :: xs, hxs => by
    have hx : 0 ≤ x := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy => hxs y (by simp [hy])
    have h1ℓ : 0 < 1 + ℓ := by linarith
    have hpool1 : (contPostPool pool ℓ x).Valid :=
      CpmmPool.swapA_valid hpool (mul_nonneg hx h1ℓ.le)
    have hsum_nonneg : 0 ≤ xs.sum := List.sum_nonneg hxs'
    have hstep : singleStepProfit pool ℓ x ≤ contLiqProfit pool ℓ x :=
      singleStepProfit_le_contLiqProfit hpool hℓ hx
    have hrec : trajectoryProfit (contPostPool pool ℓ x) ℓ xs ≤
        contLiqProfit (contPostPool pool ℓ x) ℓ xs.sum :=
      trajectoryProfit_le_contLiqProfit hpool1 hℓ hxs'
    have hadd : contLiqProfit pool ℓ x + contLiqProfit (contPostPool pool ℓ x) ℓ xs.sum ≤
        contLiqProfit pool ℓ (x + xs.sum) := by
      have hd₁ : 0 < pool.A + x * (1 - pool.γ) * (1 + ℓ) := by
        have hA : 0 < pool.A := hpool.A_pos
        have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
        positivity
      have hd₁₂ : 0 < pool.A + (x + xs.sum) * (1 - pool.γ) * (1 + ℓ) := by
        have hA : 0 < pool.A := hpool.A_pos
        have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
        positivity
      exact (contLiqProfit_twoStep_eq pool ℓ x xs.sum hd₁.ne' hd₁₂.ne').le
    rw [trajectoryProfit_cons, List.sum_cons]
    linarith

/-- Continuous liquidation profit `contLiqProfit pool ℓ` is monotone non-decreasing on `[0, ∞)`
whenever `(1 - γ) * (1 + ℓ) ≥ 1`. -/
theorem contLiqProfit_mono {pool : CpmmPool} (hpool : pool.Valid) {ℓ x₁ x₂ : ℝ}
    (hℓ : 0 ≤ ℓ) (hprof : 1 ≤ (1 - pool.γ) * (1 + ℓ)) (hx₁ : 0 ≤ x₁) (h12 : x₁ ≤ x₂) :
    contLiqProfit pool ℓ x₁ ≤ contLiqProfit pool ℓ x₂ := by
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hsub : 0 ≤ x₂ - x₁ := sub_nonneg.mpr h12
  have hsum : 0 ≤ x₁ + (x₂ - x₁) := add_nonneg hx₁ hsub
  have hd₁ : 0 < pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) := by positivity
  have hd₁₂ : 0 < pool.A + (x₁ + (x₂ - x₁)) * (1 - pool.γ) * (1 + ℓ) := by
    rw [add_sub_cancel]
    have hx₂ : 0 ≤ x₂ := hx₁.trans h12
    positivity
  have hpool1 : (contPostPool pool ℓ x₁).Valid :=
    CpmmPool.swapA_valid hpool (mul_nonneg hx₁ h1ℓ.le)
  have heq : contLiqProfit pool ℓ x₁ + contLiqProfit (contPostPool pool ℓ x₁) ℓ (x₂ - x₁) =
      contLiqProfit pool ℓ x₂ := by
    convert contLiqProfit_twoStep_eq pool ℓ x₁ (x₂ - x₁) hd₁.ne' hd₁₂.ne' using 2
    ring
  have htail : 0 ≤ contLiqProfit (contPostPool pool ℓ x₁) ℓ (x₂ - x₁) :=
    contLiqProfit_nonneg hpool1 hℓ hprof hsub
  linarith

/-- Single-step profit `singleStepProfit pool ℓ` is monotone non-decreasing on
`[0, optimalTerminalStep pool ℓ]` whenever `(1 - γ) * (1 + ℓ) ≥ 1`. -/
theorem singleStepProfit_mono_le_optimal {pool : CpmmPool} (hpool : pool.Valid) {ℓ x₁ x₂ : ℝ}
    (hℓ : 0 ≤ ℓ) (hx₁ : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (hx₂ : x₂ ≤ optimalTerminalStep pool ℓ) :
    singleStepProfit pool ℓ x₁ ≤ singleStepProfit pool ℓ x₂ := by
  set u := (1 - pool.γ) * (1 + ℓ)
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hu : 0 < u := by positivity
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hx₂0 : 0 ≤ x₂ := hx₁.trans h12
  have hd₁ : 0 < pool.A + x₁ * u := by positivity
  have hd₂ : 0 < pool.A + x₂ * u := by positivity
  have hopt_bound : x₂ * u ≤ pool.A * (Real.sqrt u - 1) := by
    rw [optimalTerminalStep_def] at hx₂
    exact (le_div_iff₀ hu).mp hx₂
  have hgap2 : 0 ≤ pool.A * (Real.sqrt u - 1) - x₂ * u := sub_nonneg.mpr hopt_bound
  have hgap_le : pool.A * (Real.sqrt u - 1) - x₂ * u ≤
      pool.A * (Real.sqrt u - 1) - x₁ * u := by
    nlinarith
  have hgap1 : 0 ≤ pool.A * (Real.sqrt u - 1) - x₁ * u := hgap2.trans hgap_le
  have hrew1 : singleStepProfit pool ℓ x₁ =
      pool.B * (Real.sqrt u - 1) ^ 2 / u -
        pool.B * (pool.A * (Real.sqrt u - 1) - x₁ * u) ^ 2 /
          (pool.A * u * (pool.A + x₁ * u)) := by
    rw [singleStepProfit_eq]
    have hu' : (1 + ℓ) * (1 - pool.γ) = u := by dsimp [u]; ring
    rw [mul_assoc (pool.B * x₁) (1 + ℓ), hu', mul_assoc x₁ (1 + ℓ), hu']
    field_simp [hA.ne', hu.ne', hd₁.ne']
    ring_nf
    rw [hsq]
    dsimp only [u]
    ring
  have hrew2 : singleStepProfit pool ℓ x₂ =
      pool.B * (Real.sqrt u - 1) ^ 2 / u -
        pool.B * (pool.A * (Real.sqrt u - 1) - x₂ * u) ^ 2 /
          (pool.A * u * (pool.A + x₂ * u)) := by
    rw [singleStepProfit_eq]
    have hu' : (1 + ℓ) * (1 - pool.γ) = u := by dsimp [u]; ring
    rw [mul_assoc (pool.B * x₂) (1 + ℓ), hu', mul_assoc x₂ (1 + ℓ), hu']
    field_simp [hA.ne', hu.ne', hd₂.ne']
    ring_nf
    rw [hsq]
    dsimp only [u]
    ring
  rw [hrew1, hrew2, sub_le_sub_iff_left]
  have hnum_le : pool.B * (pool.A * (Real.sqrt u - 1) - x₂ * u) ^ 2 ≤
      pool.B * (pool.A * (Real.sqrt u - 1) - x₁ * u) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rw [abs_of_nonneg hgap2, abs_of_nonneg hgap1]
      exact hgap_le)) hB.le
  have hden_le : pool.A * u * (pool.A + x₁ * u) ≤ pool.A * u * (pool.A + x₂ * u) :=
    mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right h12 hu.le) pool.A)
      (mul_nonneg hA.le hu.le)
  exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_le

/-- Effective first-stage continuous liquidation cap `x_liq = min {x_c, x_b, max(0, x_{cf})}` in
Algorithm 1 Step 3 (`arxiv.tex:354`). -/
@[expose] noncomputable def stageOneCap (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  minRealWithTop
    (minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params))
    ((closingFactorCap pos pool params).map (max 0))

/-- Unfolding lemma for `stageOneCap`. -/
theorem stageOneCap_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    stageOneCap pos pool params =
      minRealWithTop
        (minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params))
        ((closingFactorCap pos pool params).map (max 0)) :=
  rfl

/-- Effective second-stage terminal liquidation cap `x_last` in Algorithm 1 Step 5
(`arxiv.tex:363`) when `max(0, x_{cf}) < min {x_c, x_b}`, and `0` otherwise. -/
@[expose] noncomputable def stageTwoCap (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  let xc := collateralCap pos params
  let xb := fullDebtCapLiteral pos pool params
  match closingFactorCap pos pool params with
  | ⊤ => 0
  | (r : ℝ) =>
    let r0 := max 0 r
    if r0 < minRealWithTop xc xb then
      let poolBar := contPostPool pool params.ℓ r0
      let posBar := contPostPosition pos pool params.ℓ r0
      let xkb := debtCapLiteral posBar poolBar params
      let xstar := optimalTerminalStep poolBar params.ℓ
      max 0 (minRealWithTop (min (xc - r0) xstar) xkb)
    else
      0

/-- Unfolding lemma for `stageTwoCap`. -/
theorem stageTwoCap_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    stageTwoCap pos pool params =
      let xc := collateralCap pos params
      let xb := fullDebtCapLiteral pos pool params
      match closingFactorCap pos pool params with
      | ⊤ => 0
      | (r : ℝ) =>
        let r0 := max 0 r
        if r0 < minRealWithTop xc xb then
          let poolBar := contPostPool pool params.ℓ r0
          let posBar := contPostPosition pos pool params.ℓ r0
          let xkb := debtCapLiteral posBar poolBar params
          let xstar := optimalTerminalStep poolBar params.ℓ
          max 0 (minRealWithTop (min (xc - r0) xstar) xkb)
        else
          0 :=
  rfl

/-- `stageOneCap` is non-negative for all valid positions, valid pools, and valid parameters. -/
theorem stageOneCap_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ stageOneCap pos pool params := by
  have hxc : 0 ≤ collateralCap pos params :=
    div_nonneg hpos.c_nonneg hparams.one_add_ℓ_pos.le
  have hxb :
      0 ≤ minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) := by
    rw [minRealWithTop_def, fullDebtCapLiteral_def, debtCapLiteral_def]
    dsimp only
    split_ifs with hd
    · exact hxc
    · push Not at hd
      refine le_min hxc ?_
      have hB : 0 < pool.B := hpool.B_pos
      have hb : 0 < pos.b := hpos.b_pos
      have hA : 0 < pool.A := hpool.A_pos
      positivity
  rw [stageOneCap_def]
  cases closingFactorCap pos pool params with
  | top => exact hxb
  | coe r => exact le_min hxb (le_max_left 0 r)

/-- `stageTwoCap` is unconditionally non-negative. -/
theorem stageTwoCap_nonneg (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    0 ≤ stageTwoCap pos pool params := by
  rw [stageTwoCap_def]
  cases closingFactorCap pos pool params with
  | top => exact le_refl 0
  | coe r =>
    dsimp only
    split_ifs
    · exact le_max_left 0 _
    · exact le_refl 0

/-- `stageTwoCap` is bounded above by `optimalTerminalStep` of the `x_{cf}` post-pool whenever
`(1 - γ) * (1 + ℓ) ≥ 1`. -/
theorem stageTwoCap_le_optimalTerminalStep {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hparams : params.Valid)
    (hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ)) (pos : LendingPosition) :
    match closingFactorCap pos pool params with
    | ⊤ => stageTwoCap pos pool params = 0
    | (r : ℝ) =>
      stageTwoCap pos pool params ≤
        optimalTerminalStep (contPostPool pool params.ℓ (max 0 r)) params.ℓ := by
  rw [stageTwoCap_def]
  cases closingFactorCap pos pool params with
  | top => rfl
  | coe r =>
    dsimp only
    set r0 := max 0 r
    have hr0 : 0 ≤ r0 := le_max_left 0 r
    have hpoolBar : (contPostPool pool params.ℓ r0).Valid :=
      CpmmPool.swapA_valid hpool (mul_nonneg hr0 hparams.one_add_ℓ_pos.le)
    have hopt_nonneg : 0 ≤ optimalTerminalStep (contPostPool pool params.ℓ r0) params.ℓ :=
      optimalTerminalStep_nonneg hpoolBar hparams.ℓ_nonneg hprof
    split_ifs with hr
    · rw [max_le_iff]
      exact ⟨hopt_nonneg, (minRealWithTop_le_left _ _).trans (min_le_right _ _)⟩
    · exact hopt_nonneg

/-- Admissible two-stage strategy space
`{(x₁, x₂) : 0 ≤ x₁ ≤ stageOneCap ∧ 0 ≤ x₂ ≤ stageTwoCap}` for the two-stage DP formulation. -/
@[expose] noncomputable def admissibleStrategyPairs (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ stageOneCap pos pool params ∧
    0 ≤ p.2 ∧ p.2 ≤ stageTwoCap pos pool params}

/-- Unfolding lemma for `admissibleStrategyPairs`. -/
theorem admissibleStrategyPairs_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    admissibleStrategyPairs pos pool params =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ stageOneCap pos pool params ∧
        0 ≤ p.2 ∧ p.2 ≤ stageTwoCap pos pool params} :=
  rfl

/-- Objective value `π_liq(x₁) + π_last(x₂)` of a two-stage strategy `(x₁, x₂)` where stage 1
executes up to `stageOneCap` and stage 2 executes from the `x_{cf}` post-state when
`max(0, x_{cf}) < min {x_c, x_b}`. -/
@[expose] noncomputable def twoStageObjective (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (p : ℝ × ℝ) : ℝ :=
  let terminalPool :=
    match closingFactorCap pos pool params with
    | ⊤ => pool
    | (r : ℝ) => contPostPool pool params.ℓ (max 0 r)
  contLiqProfit pool params.ℓ p.1 + singleStepProfit terminalPool params.ℓ p.2

/-- Unfolding lemma for `twoStageObjective`. -/
theorem twoStageObjective_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (p : ℝ × ℝ) :
    twoStageObjective pos pool params p =
      let terminalPool :=
        match closingFactorCap pos pool params with
        | ⊤ => pool
        | (r : ℝ) => contPostPool pool params.ℓ (max 0 r)
      contLiqProfit pool params.ℓ p.1 + singleStepProfit terminalPool params.ℓ p.2 :=
  rfl

/-- Two-stage dynamic programming value function `V(c, b, A, B)` (cf. Eq. (2), Lemma 1,
`arxiv.tex:273,324`): returns `0` when `HF(c, b, A, B) > CF` or `γ ≥ ℓ / (1 + ℓ)`, and otherwise
equals the supremum of `twoStageObjective` over all admissible two-stage liquidation strategies. -/
@[expose] noncomputable def bellmanValueRepaired (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
    0
  else
    sSup (twoStageObjective pos pool params '' admissibleStrategyPairs pos pool params)

/-- Unfolding lemma for `bellmanValueRepaired`. -/
theorem bellmanValueRepaired_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    bellmanValueRepaired pos pool params =
      if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
        0
      else
        sSup (twoStageObjective pos pool params '' admissibleStrategyPairs pos pool params) :=
  rfl

/-- The canonical Algorithm 1 pair `(stageOneCap, stageTwoCap)` belongs to
`admissibleStrategyPairs`. -/
theorem stageCaps_mem_admissibleStrategyPairs {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    (stageOneCap pos pool params, stageTwoCap pos pool params) ∈
      admissibleStrategyPairs pos pool params :=
  ⟨stageOneCap_nonneg hpos hpool hparams, le_refl _, stageTwoCap_nonneg pos pool params, le_refl _⟩

/-- Evaluating `twoStageObjective` at `(stageOneCap, stageTwoCap)` reproduces `algoProfit`
whenever `healthFactor pos pool ≤ params.CF` and `pool.γ < feeThreshold params.ℓ`. -/
theorem twoStageObjective_stageCaps_eq_algoProfit (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams)
    (hhf : healthFactor pos pool ≤ params.CF) (hγ : pool.γ < feeThreshold params.ℓ) :
    twoStageObjective pos pool params (stageOneCap pos pool params, stageTwoCap pos pool params) =
      algoProfit pos pool params := by
  have hcond : ¬(healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ) := by
    push Not
    exact ⟨hhf, hγ⟩
  rw [algoProfit_def]
  split_ifs
  rw [twoStageObjective_def, stageOneCap_def, stageTwoCap_def]
  cases closingFactorCap pos pool params with
  | top => simp [singleStepProfit_zero]
  | coe r =>
    dsimp only
    split_ifs with hr
    · rfl
    · simp [singleStepProfit_zero]

/-- Every admissible two-stage strategy `p ∈ admissibleStrategyPairs` achieves profit bounded
above by `algoProfit pos pool params` when `healthFactor pos pool ≤ params.CF` and
`pool.γ < feeThreshold params.ℓ`. -/
theorem twoStageObjective_le_algoProfit (pos : LendingPosition)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hhf : healthFactor pos pool ≤ params.CF) (hγ : pool.γ < feeThreshold params.ℓ)
    {p : ℝ × ℝ} (hp : p ∈ admissibleStrategyPairs pos pool params) :
    twoStageObjective pos pool params p ≤ algoProfit pos pool params := by
  have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
    ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hγ).le
  have h1 : contLiqProfit pool params.ℓ p.1 ≤
      contLiqProfit pool params.ℓ (stageOneCap pos pool params) :=
    contLiqProfit_mono hpool hparams.ℓ_nonneg hprof hp.1 hp.2.1
  have h2 : singleStepProfit
      (match closingFactorCap pos pool params with
      | ⊤ => pool
      | (r : ℝ) => contPostPool pool params.ℓ (max 0 r)) params.ℓ p.2 ≤
      singleStepProfit
        (match closingFactorCap pos pool params with
        | ⊤ => pool
        | (r : ℝ) => contPostPool pool params.ℓ (max 0 r)) params.ℓ
        (stageTwoCap pos pool params) := by
    have hopt := stageTwoCap_le_optimalTerminalStep hpool hparams hprof pos
    cases hcf : closingFactorCap pos pool params with
    | top =>
      rw [hcf] at hopt
      have hp2 : p.2 = 0 := le_antisymm (hp.2.2.2.trans hopt.le) hp.2.2.1
      rw [hp2, hopt]
    | coe r =>
      rw [hcf] at hopt
      have hpoolBar : (contPostPool pool params.ℓ (max 0 r)).Valid :=
        CpmmPool.swapA_valid hpool (mul_nonneg (le_max_left 0 r) hparams.one_add_ℓ_pos.le)
      exact singleStepProfit_mono_le_optimal hpoolBar hparams.ℓ_nonneg
        hp.2.2.1 hp.2.2.2 hopt
  rw [← twoStageObjective_stageCaps_eq_algoProfit pos pool params hhf hγ,
    twoStageObjective_def, twoStageObjective_def]
  linarith

/-- **Two-stage DP equivalence (Lemma 1, `arxiv.tex:324`)**: the two-stage dynamic programming
value function `bellmanValueRepaired` equals `algoProfit` of Algorithm 1 (`L(CF, κ)`). -/
theorem lemma1_dp_optimality {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    bellmanValueRepaired pos pool params = algoProfit pos pool params := by
  rw [bellmanValueRepaired_def]
  split_ifs with hcond
  · rw [algoProfit_def]
    split_ifs
    rfl
  · push Not at hcond
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨twoStageObjective pos pool params
        (stageOneCap pos pool params, stageTwoCap pos pool params),
        ⟨_, stageCaps_mem_admissibleStrategyPairs hpos hpool hparams, rfl⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact twoStageObjective_le_algoProfit pos hpool hparams hcond.1 hcond.2 hp
    · rw [← twoStageObjective_stageCaps_eq_algoProfit pos pool params hcond.1 hcond.2]
      refine le_csSup ⟨algoProfit pos pool params, ?_⟩
        ⟨_, stageCaps_mem_admissibleStrategyPairs hpos hpool hparams, rfl⟩
      rintro _ ⟨p, hp, rfl⟩
      exact twoStageObjective_le_algoProfit pos hpool hparams hcond.1 hcond.2 hp

/-- **Footnote 4 / Appendix A.1 Lump-Sum vs. Incremental Dominance**: any single admissible
lump-sum liquidation step `0 ≤ x ≤ stageOneCap` yields profit bounded above by `algoProfit`
(and hence by `bellmanValueRepaired`). -/
theorem singleStepProfit_le_algoProfit {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hhf : healthFactor pos pool ≤ params.CF) (hγ : pool.γ < feeThreshold params.ℓ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx_cap : x ≤ stageOneCap pos pool params) :
    singleStepProfit pool params.ℓ x ≤ algoProfit pos pool params := by
  have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
    ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hγ).le
  have h1 : singleStepProfit pool params.ℓ x ≤ contLiqProfit pool params.ℓ x :=
    singleStepProfit_le_contLiqProfit hpool hparams.ℓ_nonneg hx0
  have h2 : contLiqProfit pool params.ℓ x ≤
      contLiqProfit pool params.ℓ (stageOneCap pos pool params) :=
    contLiqProfit_mono hpool hparams.ℓ_nonneg hprof hx0 hx_cap
  have hmem : (stageOneCap pos pool params, 0) ∈ admissibleStrategyPairs pos pool params :=
    ⟨stageOneCap_nonneg hpos hpool hparams, le_refl _, le_refl 0,
      stageTwoCap_nonneg pos pool params⟩
  have h3 := twoStageObjective_le_algoProfit pos hpool hparams hhf hγ hmem
  rw [twoStageObjective_def] at h3
  dsimp only at h3
  rw [singleStepProfit_zero, add_zero] at h3
  linarith

/-- `algoProfit` is non-negative for every valid lending position, valid CPMM pool, and valid
liquidation parameter set. -/
theorem algoProfit_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ algoProfit pos pool params := by
  rw [← lemma1_dp_optimality hpos hpool hparams, bellmanValueRepaired_def]
  split_ifs with hcond
  · exact le_refl 0
  · push Not at hcond
    have h0mem : (0, 0) ∈ admissibleStrategyPairs pos pool params :=
      ⟨le_refl 0, stageOneCap_nonneg hpos hpool hparams, le_refl 0,
        stageTwoCap_nonneg pos pool params⟩
    have h0val : twoStageObjective pos pool params (0, 0) = 0 := by
      simp [twoStageObjective_def]
    rw [← h0val]
    refine le_csSup ⟨algoProfit pos pool params, ?_⟩ ⟨(0, 0), h0mem, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact twoStageObjective_le_algoProfit pos hpool hparams hcond.1 hcond.2 hp

/-- Reserve-proportional upper bound on `algoProfit`: for any valid position, valid pool, and
valid parameters,
`algoProfit pos pool params ≤ 2 * pool.B * max 0 ((1 - pool.γ) * (1 + params.ℓ) - 1)`. -/
theorem algoProfit_le_two_mul_B {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    algoProfit pos pool params ≤
      2 * pool.B * max 0 ((1 - pool.γ) * (1 + params.ℓ) - 1) := by
  have hB : 0 < pool.B := hpool.B_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  set m := max 0 ((1 - pool.γ) * (1 + params.ℓ) - 1)
  have hm : 0 ≤ m := le_max_left 0 _
  rw [algoProfit_def]
  split_ifs with hcond
  · positivity
  · push Not at hcond
    have hprof1 : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
      ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hcond.2).le
    have hprof : 0 ≤ (1 - pool.γ) * (1 + params.ℓ) - 1 := sub_nonneg.mpr hprof1
    have hxliq : 0 ≤ stageOneCap pos pool params := stageOneCap_nonneg hpos hpool hparams
    have hp1 : contLiqProfit pool params.ℓ (stageOneCap pos pool params) ≤ pool.B * m := by
      rw [contLiqProfit_def]
      have hden : 0 < pool.A + stageOneCap pos pool params * (1 - pool.γ) * (1 + params.ℓ) := by
        positivity
      rw [div_le_iff₀ hden, show m = (1 - pool.γ) * (1 + params.ℓ) - 1 from max_eq_right hprof]
      have hxle : stageOneCap pos pool params ≤
          pool.A + stageOneCap pos pool params * (1 - pool.γ) * (1 + params.ℓ) := by
        nlinarith
      exact mul_le_mul_of_nonneg_left hxle (mul_nonneg hB.le hprof)
    have hp2 :
        (match closingFactorCap pos pool params with
        | ⊤ => 0
        | (r : ℝ) =>
          let r0 := max 0 r
          if r0 <
              minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) then
            let poolBar := contPostPool pool params.ℓ r0
            let posBar := contPostPosition pos pool params.ℓ r0
            let xkb := debtCapLiteral posBar poolBar params
            let xstar := optimalTerminalStep poolBar params.ℓ
            let xlast := max 0 (minRealWithTop (min (collateralCap pos params - r0) xstar) xkb)
            singleStepProfit poolBar params.ℓ xlast
          else
            0) ≤ pool.B * m := by
      cases closingFactorCap pos pool params with
      | top => positivity
      | coe r =>
        dsimp only
        split_ifs with hr
        · set r0 := max 0 r
          have hr0 : 0 ≤ r0 := le_max_left 0 r
          have hpoolBar : (contPostPool pool params.ℓ r0).Valid :=
            CpmmPool.swapA_valid hpool (mul_nonneg hr0 h1ℓ.le)
          set xlast := max 0 (minRealWithTop
            (min (collateralCap pos params - r0)
              (optimalTerminalStep (contPostPool pool params.ℓ r0) params.ℓ))
            (debtCapLiteral (contPostPosition pos pool params.ℓ r0)
              (contPostPool pool params.ℓ r0) params))
          have hxl0 : 0 ≤ xlast := le_max_left 0 _
          have hstep_le : singleStepProfit (contPostPool pool params.ℓ r0) params.ℓ xlast ≤
              contLiqProfit (contPostPool pool params.ℓ r0) params.ℓ xlast :=
            singleStepProfit_le_contLiqProfit hpoolBar hparams.ℓ_nonneg hxl0
          have hcont_le : contLiqProfit (contPostPool pool params.ℓ r0) params.ℓ xlast ≤
              (contPostPool pool params.ℓ r0).B * m := by
            rw [contLiqProfit_def]
            have hB' : 0 < (contPostPool pool params.ℓ r0).B := hpoolBar.B_pos
            have hA' : 0 < (contPostPool pool params.ℓ r0).A := hpoolBar.A_pos
            have hret' : 0 < 1 - (contPostPool pool params.ℓ r0).γ := hpoolBar.one_sub_γ_pos
            have hden' : 0 < (contPostPool pool params.ℓ r0).A +
                xlast * (1 - (contPostPool pool params.ℓ r0).γ) * (1 + params.ℓ) := by
              positivity
            rw [div_le_iff₀ hden',
              show m = (1 - pool.γ) * (1 + params.ℓ) - 1 from max_eq_right hprof]
            have hγ' : (contPostPool pool params.ℓ r0).γ = pool.γ := rfl
            rw [hγ']
            have hxle' : xlast ≤ (contPostPool pool params.ℓ r0).A +
                xlast * (1 - pool.γ) * (1 + params.ℓ) := by
              nlinarith
            exact mul_le_mul_of_nonneg_left hxle' (mul_nonneg hB'.le hprof)
          have hB_le : (contPostPool pool params.ℓ r0).B ≤ pool.B :=
            CpmmPool.swapA_B_le hpool (mul_nonneg hr0 h1ℓ.le)
          nlinarith
        · positivity
    have hgoal : contLiqProfit pool params.ℓ (stageOneCap pos pool params) +
        (match closingFactorCap pos pool params with
        | ⊤ => 0
        | (r : ℝ) =>
          let r0 := max 0 r
          if r0 <
              minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) then
            let poolBar := contPostPool pool params.ℓ r0
            let posBar := contPostPosition pos pool params.ℓ r0
            let xkb := debtCapLiteral posBar poolBar params
            let xstar := optimalTerminalStep poolBar params.ℓ
            let xlast := max 0 (minRealWithTop (min (collateralCap pos params - r0) xstar) xkb)
            singleStepProfit poolBar params.ℓ xlast
          else
            0) ≤ 2 * pool.B * m := by linarith
    exact hgoal

end Papers.arxiv_2602_12104
