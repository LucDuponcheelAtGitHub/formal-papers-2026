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

public import Papers.arxiv_2602_12104.BellmanDP

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Step Discrete Liquidation Trajectories and Upper Bound

Formalization of arbitrary finite sequences of discrete liquidation steps (Eq. (2), Lemma 1,
and Appendix A.1, `arxiv.tex:273,324,622`) from Sadeghi and Feinstein, *Liquidation Dynamics in
DeFi and the Role of Transaction Fees* (`arXiv:2602.12104v1`), proved under standard Lean axioms.

## Main declarations
- `discreteTrajectoryPosition`, `discreteTrajectoryPool`: state evolution along an arbitrary
  finite sequence `xs : List ℝ` of discrete liquidation step sizes.
- `discreteTrajectoryPool_eq_contPostPool`, `discreteTrajectoryPosition_c`: semigroup collapse
  of CPMM reserves and linear collateral depletion along discrete trajectories.
- `contDebtRepaid_le_discreteTrajectory_debt_repaid`, `contPostHealthFactor_le_discreteTrajectory`:
  Riemann-sum debt repayment dominance and Health Factor comparison against continuous liquidation.
- `AdmissibleDiscreteTrajectory`: step-by-step feasibility predicate (`HF ≤ CF`, `0 ≤ x ≤ x_c`,
  and `B * x / A ≤ κ * b`).
- `stageTwoCapDiscrete`, `algoProfitDiscrete`: discrete-debt-cap counterpart of the terminal
  liquidation step in Algorithm 1 Step 5 (`arxiv.tex:362-364`).
- `discreteTrajectoryProfit_le_algoProfitDiscrete`, `discreteTrajectoryProfit_le_algoProfit`:
  upper bounds showing every admissible discrete liquidation trajectory achieves profit at most
  `algoProfitDiscrete` (and hence at most `algoProfit`).
-/

public section

namespace Papers.arxiv_2602_12104

/-- Borrower lending position reached after executing a finite sequence `xs : List ℝ` of
discrete liquidation steps. -/
@[expose] noncomputable def discreteTrajectoryPosition (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : List ℝ → LendingPosition
  | [] => pos
  | x :: xs =>
    discreteTrajectoryPosition (discretePostPosition pos pool params x)
      (discretePostPool pool params x) params xs

@[simp]
theorem discreteTrajectoryPosition_nil (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    discreteTrajectoryPosition pos pool params [] = pos :=
  rfl

@[simp]
theorem discreteTrajectoryPosition_cons (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) (xs : List ℝ) :
    discreteTrajectoryPosition pos pool params (x :: xs) =
      discreteTrajectoryPosition (discretePostPosition pos pool params x)
        (discretePostPool pool params x) params xs :=
  rfl

/-- CPMM pool state reached after executing a finite sequence `xs : List ℝ` of discrete
liquidation steps. -/
@[expose] noncomputable def discreteTrajectoryPool (pool : CpmmPool) (params : LiquidationParams) :
    List ℝ → CpmmPool
  | [] => pool
  | x :: xs => discreteTrajectoryPool (discretePostPool pool params x) params xs

@[simp]
theorem discreteTrajectoryPool_nil (pool : CpmmPool) (params : LiquidationParams) :
    discreteTrajectoryPool pool params [] = pool :=
  rfl

@[simp]
theorem discreteTrajectoryPool_cons (pool : CpmmPool) (params : LiquidationParams)
    (x : ℝ) (xs : List ℝ) :
    discreteTrajectoryPool pool params (x :: xs) =
      discreteTrajectoryPool (discretePostPool pool params x) params xs :=
  rfl

/-- Executing non-negative discrete liquidation steps leaves the CPMM pool in the exact same
state `contPostPool pool params.ℓ xs.sum` as continuous liquidation of size `xs.sum`. -/
theorem discreteTrajectoryPool_eq_contPostPool {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hℓ : 0 ≤ params.ℓ) :
    ∀ {xs : List ℝ}, (∀ x ∈ xs, 0 ≤ x) →
      discreteTrajectoryPool pool params xs = contPostPool pool params.ℓ xs.sum
  | [], _ => by simp [contPostPool_def, CpmmPool.swapA_zero pool hpool.A_pos.ne']
  | x :: xs, hxs => by
    have hx : 0 ≤ x := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy => hxs y (by simp [hy])
    have hpool1 : (contPostPool pool params.ℓ x).Valid :=
      CpmmPool.swapA_valid hpool (mul_nonneg hx (by linarith))
    rw [discreteTrajectoryPool_cons,
      show discretePostPool pool params x = contPostPool pool params.ℓ x from rfl,
      discreteTrajectoryPool_eq_contPostPool hpool1 hℓ hxs',
      contPostPool_def, contPostPool_def, contPostPool_def,
      CpmmPool.swapA_add hpool (mul_nonneg hx (by linarith)), List.sum_cons, add_mul]

/-- Remaining borrower collateral after trajectory `xs` is `pos.c - xs.sum * (1 + params.ℓ)`. -/
theorem discreteTrajectoryPosition_c (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    ∀ xs : List ℝ,
      (discreteTrajectoryPosition pos pool params xs).c = pos.c - xs.sum * (1 + params.ℓ) := by
  intro xs
  induction xs generalizing pos pool with
  | nil => simp
  | cons x xs ih =>
    rw [discreteTrajectoryPosition_cons,
      ih (discretePostPosition pos pool params x) (discretePostPool pool params x)]
    simp only [discretePostPosition_def, discreteStepCollateral_def, List.sum_cons]
    ring

/-- Borrower haircut `θ` is invariant along any discrete liquidation trajectory. -/
theorem discreteTrajectoryPosition_θ (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    ∀ xs : List ℝ, (discreteTrajectoryPosition pos pool params xs).θ = pos.θ := by
  intro xs
  induction xs generalizing pos pool with
  | nil => rfl
  | cons x xs ih =>
    exact ih (discretePostPosition pos pool params x) (discretePostPool pool params x)

/-- Exact additivity of continuous debt repayment `contDebtRepaid` across two stages. -/
theorem contDebtRepaid_twoStep_eq (pool : CpmmPool) (ℓ x₁ x₂ : ℝ)
    (hd₁ : pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) ≠ 0)
    (hd₁₂ : pool.A + (x₁ + x₂) * (1 - pool.γ) * (1 + ℓ) ≠ 0) :
    contDebtRepaid pool ℓ x₁ + contDebtRepaid (contPostPool pool ℓ x₁) ℓ x₂ =
      contDebtRepaid pool ℓ (x₁ + x₂) := by
  rw [contDebtRepaid_def, contDebtRepaid_def, contDebtRepaid_def, contPostPool_def,
    CpmmPool.swapA_A, CpmmPool.swapA_B, CpmmPool.swapA_γ]
  have heq1 : pool.A + x₁ * (1 + ℓ) * (1 - pool.γ) =
      pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) := by ring
  have heq2 : pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) + x₂ * (1 - pool.γ) * (1 + ℓ) =
      pool.A + (x₁ + x₂) * (1 - pool.γ) * (1 + ℓ) := by ring
  rw [heq1, heq2, div_mul_eq_mul_div, div_div]
  have hdrel : pool.A + (x₁ + x₂) * ((1 - pool.γ) * (1 + ℓ)) =
      (pool.A + x₁ * ((1 - pool.γ) * (1 + ℓ))) + x₂ * ((1 - pool.γ) * (1 + ℓ)) := by ring
  have hd₁' : pool.A + x₁ * ((1 - pool.γ) * (1 + ℓ)) ≠ 0 := by simpa [mul_assoc] using hd₁
  have hd₁₂' : pool.A + (x₁ + x₂) * ((1 - pool.γ) * (1 + ℓ)) ≠ 0 := by
    simpa [mul_assoc] using hd₁₂
  simp only [mul_assoc] at *
  generalize hd₁_def : pool.A + x₁ * ((1 - pool.γ) * (1 + ℓ)) = d₁ at hdrel hd₁' ⊢
  generalize pool.A + (x₁ + x₂) * ((1 - pool.γ) * (1 + ℓ)) = d₁₂ at hdrel hd₁₂' ⊢
  rw [← mul_div_mul_right _ d₁ hd₁₂', ← add_div, ← mul_div_mul_left _ d₁₂ hd₁']
  congr 1; rw [hdrel, ← hd₁_def]; ring

/-- Single-step continuous debt repayment never exceeds single-step discrete debt repayment. -/
theorem contDebtRepaid_le_discreteStepDebt {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hx : 0 ≤ x) :
    contDebtRepaid pool ℓ x ≤ discreteStepDebt pool x := by
  rw [contDebtRepaid_def, discreteStepDebt_def]
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  exact div_le_div_of_nonneg_left (mul_nonneg hB.le hx) hpool.A_pos
    (by linarith [show 0 ≤ x * (1 - pool.γ) * (1 + ℓ) by positivity])

/-- Continuous debt repayment `contDebtRepaid pool params.ℓ xs.sum` is bounded above by the
cumulative discrete debt repaid `pos.b - (discreteTrajectoryPosition pos pool params xs).b`. -/
theorem contDebtRepaid_le_discreteTrajectory_debt_repaid (pos : LendingPosition)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hℓ : 0 ≤ params.ℓ) :
    ∀ {xs : List ℝ}, (∀ x ∈ xs, 0 ≤ x) →
      contDebtRepaid pool params.ℓ xs.sum ≤
        pos.b - (discreteTrajectoryPosition pos pool params xs).b
  | [], _ => by simp [contDebtRepaid_def]
  | x :: xs, hxs => by
    have hx : 0 ≤ x := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy => hxs y (by simp [hy])
    have h1ℓ : 0 < 1 + params.ℓ := by linarith
    have hA : 0 < pool.A := hpool.A_pos
    have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
    have hpool1 : (contPostPool pool params.ℓ x).Valid :=
      CpmmPool.swapA_valid hpool (mul_nonneg hx h1ℓ.le)
    have hsum_nonneg : 0 ≤ xs.sum := List.sum_nonneg hxs'
    have h1 := contDebtRepaid_le_discreteStepDebt hpool hℓ hx
    have h2 := contDebtRepaid_le_discreteTrajectory_debt_repaid
      (discretePostPosition pos pool params x) hpool1 hℓ hxs'
    have hd₁ : 0 < pool.A + x * (1 - pool.γ) * (1 + params.ℓ) := by positivity
    have hd₁₂ : 0 < pool.A + (x + xs.sum) * (1 - pool.γ) * (1 + params.ℓ) := by positivity
    rw [discreteTrajectoryPosition_cons, List.sum_cons,
      ← contDebtRepaid_twoStep_eq pool params.ℓ x xs.sum hd₁.ne' hd₁₂.ne']
    have hsplit : pos.b - (discreteTrajectoryPosition (discretePostPosition pos pool params x)
          (contPostPool pool params.ℓ x) params xs).b =
        discreteStepDebt pool x + ((discretePostPosition pos pool params x).b -
          (discreteTrajectoryPosition (discretePostPosition pos pool params x)
            (contPostPool pool params.ℓ x) params xs).b) := by
      simp only [discretePostPosition_def]; ring
    rw [show discretePostPool pool params x = contPostPool pool params.ℓ x from rfl]
    linarith

/-- Continuous post-liquidation Health Factor is at most the Health Factor reached along any
non-negative discrete trajectory of the same total liquidation size `xs.sum`. -/
theorem contPostHealthFactor_le_discreteTrajectory {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hc : xs.sum * (1 + params.ℓ) ≤ pos.c)
    (hb : 0 < (discreteTrajectoryPosition pos pool params xs).b) :
    contPostHealthFactor pos pool params.ℓ xs.sum ≤
      healthFactor (discreteTrajectoryPosition pos pool params xs)
        (discreteTrajectoryPool pool params xs) := by
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hpool_eq := discreteTrajectoryPool_eq_contPostPool hpool hparams.ℓ_nonneg hxs
  have hc_eq := discreteTrajectoryPosition_c pos pool params xs
  have hθ_eq := discreteTrajectoryPosition_θ pos pool params xs
  have hdebt := contDebtRepaid_le_discreteTrajectory_debt_repaid pos hpool hparams.ℓ_nonneg hxs
  have hb_le : (discreteTrajectoryPosition pos pool params xs).b ≤
      (contPostPosition pos pool params.ℓ xs.sum).b := by
    rw [contPostPosition_def]; linarith
  have hp_pos : 0 < (contPostPool pool params.ℓ xs.sum).spotPrice :=
    CpmmPool.spotPrice_pos (CpmmPool.swapA_valid hpool
      (mul_nonneg (List.sum_nonneg hxs) h1ℓ.le))
  rw [contPostHealthFactor_def, healthFactor_eq_at_spotPrice, healthFactorAtPrice_def,
    healthFactor_eq_at_spotPrice, healthFactorAtPrice_def, hpool_eq, hc_eq, hθ_eq]
  simp only [contPostPosition_def] at hb_le ⊢
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg hpos.θ_pos.le hp_pos.le) (by linarith)) hb hb_le

/-- Step-by-step admissibility of a finite discrete liquidation trajectory `xs : List ℝ`. -/
@[expose] def AdmissibleDiscreteTrajectory (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : List ℝ → Prop
  | [] => True
  | x :: xs =>
    healthFactor pos pool ≤ params.CF ∧
      0 ≤ x ∧
      x ≤ collateralCap pos params ∧
      discreteStepDebt pool x ≤ params.κ * pos.b ∧
      AdmissibleDiscreteTrajectory (discretePostPosition pos pool params x)
        (discretePostPool pool params x) params xs

@[simp]
theorem admissibleDiscreteTrajectory_nil (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    AdmissibleDiscreteTrajectory pos pool params [] ↔ True := by rfl

@[simp]
theorem admissibleDiscreteTrajectory_cons (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) (xs : List ℝ) :
    AdmissibleDiscreteTrajectory pos pool params (x :: xs) ↔
      healthFactor pos pool ≤ params.CF ∧
        0 ≤ x ∧
        x ≤ collateralCap pos params ∧
        discreteStepDebt pool x ≤ params.κ * pos.b ∧
        AdmissibleDiscreteTrajectory (discretePostPosition pos pool params x)
          (discretePostPool pool params x) params xs := by rfl

/-- Every step in an admissible discrete trajectory is non-negative. -/
theorem admissibleDiscreteTrajectory_nonneg {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams} :
    ∀ {xs : List ℝ}, AdmissibleDiscreteTrajectory pos pool params xs → ∀ x ∈ xs, 0 ≤ x
  | [], _, _, hx => by simp at hx
  | x :: xs, hadm, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hadm.2.1
    · exact admissibleDiscreteTrajectory_nonneg hadm.2.2.2.2 y hy

private theorem admissibleDiscreteTrajectory_collateral_bound_aux {pos : LendingPosition}
    (hc : 0 ≤ pos.c) {pool : CpmmPool} {params : LiquidationParams} (hparams : params.Valid) :
    ∀ {xs : List ℝ}, AdmissibleDiscreteTrajectory pos pool params xs →
      xs.sum * (1 + params.ℓ) ≤ pos.c
  | [], _ => by simpa using hc
  | x :: xs, hadm => by
    have hcol : x * (1 + params.ℓ) ≤ pos.c :=
      (le_div_iff₀ hparams.one_add_ℓ_pos).mp hadm.2.2.1
    have hc' : 0 ≤ (discretePostPosition pos pool params x).c := by
      simp only [discretePostPosition_def, discreteStepCollateral_def]; linarith
    have hrec := admissibleDiscreteTrajectory_collateral_bound_aux hc' hparams hadm.2.2.2.2
    simp only [discretePostPosition_def, discreteStepCollateral_def] at hrec
    rw [List.sum_cons]; linarith

/-- Total collateral liquidated along an admissible discrete trajectory never exceeds `pos.c`. -/
theorem admissibleDiscreteTrajectory_collateral_bound {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} {params : LiquidationParams} (hparams : params.Valid)
    {xs : List ℝ} (hadm : AdmissibleDiscreteTrajectory pos pool params xs) :
    xs.sum * (1 + params.ℓ) ≤ pos.c :=
  admissibleDiscreteTrajectory_collateral_bound_aux hpos.c_nonneg hparams hadm

private theorem admissibleDiscreteTrajectory_b_nonneg_aux {pos : LendingPosition}
    (hb : 0 ≤ pos.b) {pool : CpmmPool} {params : LiquidationParams} (hparams : params.Valid) :
    ∀ {xs : List ℝ}, AdmissibleDiscreteTrajectory pos pool params xs →
      0 ≤ (discreteTrajectoryPosition pos pool params xs).b
  | [], _ => hb
  | x :: _, hadm => by
    have hb' : 0 ≤ (discretePostPosition pos pool params x).b := by
      simp only [discretePostPosition_def]
      nlinarith [hb, hparams.κ_le_one, hadm.2.2.2.1]
    exact admissibleDiscreteTrajectory_b_nonneg_aux hb' hparams hadm.2.2.2.2

/-- Remaining borrower debt stays non-negative along any admissible discrete trajectory. -/
theorem admissibleDiscreteTrajectory_b_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} {params : LiquidationParams} (hparams : params.Valid)
    {xs : List ℝ} (hadm : AdmissibleDiscreteTrajectory pos pool params xs) :
    0 ≤ (discreteTrajectoryPosition pos pool params xs).b :=
  admissibleDiscreteTrajectory_b_nonneg_aux hpos.b_pos.le hparams hadm

/-- Characterization of admissibility for `init ++ [last]`. -/
theorem admissibleDiscreteTrajectory_append_singleton (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (last : ℝ) :
    ∀ init : List ℝ,
      AdmissibleDiscreteTrajectory pos pool params (init ++ [last]) ↔
        AdmissibleDiscreteTrajectory pos pool params init ∧
          healthFactor (discreteTrajectoryPosition pos pool params init)
            (discreteTrajectoryPool pool params init) ≤ params.CF ∧
          0 ≤ last ∧
          last ≤ collateralCap (discreteTrajectoryPosition pos pool params init) params ∧
          discreteStepDebt (discreteTrajectoryPool pool params init) last ≤
            params.κ * (discreteTrajectoryPosition pos pool params init).b := by
  intro init
  induction init generalizing pos pool with
  | nil => simp
  | cons x init ih =>
    rw [List.cons_append, admissibleDiscreteTrajectory_cons,
      ih (discretePostPosition pos pool params x) (discretePostPool pool params x),
      admissibleDiscreteTrajectory_cons, discreteTrajectoryPosition_cons,
      discreteTrajectoryPool_cons]
    tauto

/-- Decomposition of `trajectoryProfit` on `init ++ [last]`. -/
theorem trajectoryProfit_append_singleton {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (last : ℝ) :
    ∀ {init : List ℝ}, (∀ x ∈ init, 0 ≤ x) →
      trajectoryProfit pool ℓ (init ++ [last]) =
        trajectoryProfit pool ℓ init +
          singleStepProfit (contPostPool pool ℓ init.sum) ℓ last
  | [], _ => by simp [contPostPool_def, CpmmPool.swapA_zero pool hpool.A_pos.ne']
  | x :: init, hinit => by
    have hx : 0 ≤ x := hinit x (by simp)
    have hinit' : ∀ y ∈ init, 0 ≤ y := fun y hy => hinit y (by simp [hy])
    have hpool1 : (contPostPool pool ℓ x).Valid :=
      CpmmPool.swapA_valid hpool (mul_nonneg hx (by linarith))
    rw [List.cons_append, trajectoryProfit_cons,
      trajectoryProfit_append_singleton hpool1 hℓ last hinit',
      trajectoryProfit_cons, List.sum_cons, contPostPool_def, contPostPool_def,
      contPostPool_def, CpmmPool.swapA_add hpool (mul_nonneg hx (by linarith)), add_mul]
    ring

/-- If `CF > 0`, `Γ ≥ 0`, and the closing-factor quadratic `Q(x) ≤ 0`, then
`(x : WithTop ℝ) ≤ closingFactorCap pos pool params`. -/
theorem le_closingFactorCap_of_quad_nonpos {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams} (hCF : 0 < params.CF) (hliq : 0 ≤ cfGamma pos pool params)
    {x : ℝ}
    (hQ : params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
      (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) ≤ 0) :
    (x : WithTop ℝ) ≤ closingFactorCap pos pool params := by
  rw [closingFactorCap_def]
  dsimp only
  split_ifs with hdeg
  · exact le_top
  · push Not at hdeg
    have hΓ : 0 < cfGamma pos pool params := lt_of_le_of_ne hliq (Ne.symm hdeg.1)
    set a := params.CF * cfGamma pos pool params
    set Λ := cfLambda pos pool params
    set D := cfDiscriminant pos pool params
    have ha : 0 < a := mul_pos hCF hΓ
    have hsq_id : (2 * a * x - Λ) ^ 2 - D = 4 * a * (a * x ^ 2 - Λ * x -
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)) := by
      dsimp only [D, a, Λ]; rw [cfDiscriminant_def]; ring
    have hsq_le : (2 * a * x - Λ) ^ 2 ≤ Real.sqrt D ^ 2 := by
      rw [Real.sq_sqrt hdeg.2]; nlinarith
    have habs : |2 * a * x - Λ| ≤ Real.sqrt D := by
      simpa [abs_of_nonneg (Real.sqrt_nonneg D)] using sq_le_sq.mp hsq_le
    rw [WithTop.coe_le_coe, le_div_iff₀ (by positivity)]
    linarith [le_abs_self (2 * a * x - Λ)]

/-- If continuous post-liquidation Health Factor at `x ≥ 0` (with remaining debt `> 0`) satisfies
`contPostHealthFactor ≤ CF` under `0 ≤ cfGamma`, then `(x : WithTop ℝ) ≤ closingFactorCap`. -/
theorem contPostHealthFactor_le_CF_imp_le_closingFactorCap {pos : LendingPosition}
    {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) {x : ℝ} (hx : 0 ≤ x)
    (hb : contDebtRepaid pool params.ℓ x < pos.b)
    (hhf : contPostHealthFactor pos pool params.ℓ x ≤ params.CF) :
    (x : WithTop ℝ) ≤ closingFactorCap pos pool params := by
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + params.ℓ) := by positivity
  rw [contPostHealthFactor_expanded pos pool params.ℓ x hden.ne'] at hhf
  have hden2 : 0 < pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
      pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) := by
    rw [contDebtRepaid_def, div_lt_iff₀ hden] at hb
    have hfac : pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
        pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) =
        (pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) - pool.B * x) *
          (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) := by ring
    rw [hfac]; exact mul_pos (by linarith) hden
  rw [div_le_iff₀ hden2] at hhf
  apply le_closingFactorCap_of_quad_nonpos hparams.CF_pos hliq
  rw [cfQuadratic_identity]; linarith

/-- Discrete-debt-cap counterpart of `stageTwoCap`, bounding the terminal step by
`debtCapActual posBar poolBar params = κ * b̄ * Ā / B̄` rather than `debtCapLiteral`. -/
@[expose] noncomputable def stageTwoCapDiscrete (pos : LendingPosition) (pool : CpmmPool)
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
      max 0 (min (min (xc - r0) (optimalTerminalStep poolBar params.ℓ))
        (debtCapActual posBar poolBar params))
    else 0

/-- Unfolding lemma for `stageTwoCapDiscrete`. -/
theorem stageTwoCapDiscrete_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    stageTwoCapDiscrete pos pool params =
      let xc := collateralCap pos params
      let xb := fullDebtCapLiteral pos pool params
      match closingFactorCap pos pool params with
      | ⊤ => 0
      | (r : ℝ) =>
        let r0 := max 0 r
        if r0 < minRealWithTop xc xb then
          let poolBar := contPostPool pool params.ℓ r0
          let posBar := contPostPosition pos pool params.ℓ r0
          max 0 (min (min (xc - r0) (optimalTerminalStep poolBar params.ℓ))
            (debtCapActual posBar poolBar params))
        else 0 :=
  rfl

/-- `stageTwoCapDiscrete` is unconditionally non-negative. -/
theorem stageTwoCapDiscrete_nonneg (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    0 ≤ stageTwoCapDiscrete pos pool params := by
  rw [stageTwoCapDiscrete_def]
  cases closingFactorCap pos pool params with
  | top => exact le_refl 0
  | coe r => dsimp only; split_ifs <;> [exact le_max_left 0 _; exact le_refl 0]

/-- The continuous post-liquidation position remains valid for any liquidation volume `r0 ≥ 0`
at most `collateralCap` and strictly below `fullDebtCapLiteral`. -/
theorem contPostPosition_valid_of_lt_fullDebt {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {r0 : ℝ} (hr0 : 0 ≤ r0) (hxc : r0 ≤ collateralCap pos params)
    (hxb : (r0 : WithTop ℝ) < fullDebtCapLiteral pos pool params) :
    (contPostPosition pos pool params.ℓ r0).Valid := by
  rw [LendingPosition.valid_iff]
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hcol : r0 * (1 + params.ℓ) ≤ pos.c := (le_div_iff₀ h1ℓ).mp hxc
  refine ⟨?_, ?_, hpos.θ_pos, hpos.θ_le_one⟩
  · simp only [contPostPosition_def]; linarith
  · simp only [contPostPosition_def, sub_pos]
    by_contra hnb; push Not at hnb
    have hrep := (contDebtRepaid_le_iff hpos hpool hparams hr0).mpr hxb.le
    have heq : contDebtRepaid pool params.ℓ r0 = pos.b := le_antisymm hrep hnb
    have hd : 0 < pool.A + r0 * (1 - pool.γ) * (1 + params.ℓ) := by
      have := hpool.A_pos; have := hpool.one_sub_γ_pos; positivity
    rw [fullDebtCapLiteral_def, debtCapLiteral_def] at hxb
    dsimp only at hxb
    split_ifs at hxb with hden
    · rw [contDebtRepaid_def, div_eq_iff hd.ne'] at heq
      have hr0_pos : 0 < r0 := by
        by_contra h0; have : r0 = 0 := le_antisymm (not_lt.mp h0) hr0
        rw [this] at heq; nlinarith [hpos.b_pos, hpool.A_pos]
      nlinarith [hpos.b_pos, hpool.A_pos, mul_nonpos_of_nonpos_of_nonneg hden hr0_pos.le]
    · push Not at hden
      rw [WithTop.coe_lt_coe, lt_div_iff₀ hden] at hxb
      rw [contDebtRepaid_def, div_eq_iff hd.ne'] at heq
      nlinarith

/-- `stageTwoCapDiscrete` never exceeds `stageTwoCap` on valid inputs. -/
theorem stageTwoCapDiscrete_le_stageTwoCap {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    stageTwoCapDiscrete pos pool params ≤ stageTwoCap pos pool params := by
  rw [stageTwoCapDiscrete_def, stageTwoCap_def]
  cases closingFactorCap pos pool params with
  | top => exact le_refl 0
  | coe r =>
    dsimp only
    split_ifs with hr
    · refine max_le_max_left 0 ?_
      set r0 := max 0 r
      set poolBar := contPostPool pool params.ℓ r0
      set posBar := contPostPosition pos pool params.ℓ r0
      have hr0 : 0 ≤ r0 := le_max_left 0 r
      have hpoolBar : poolBar.Valid :=
        CpmmPool.swapA_valid hpool (mul_nonneg hr0 hparams.one_add_ℓ_pos.le)
      have hposBar : posBar.Valid := contPostPosition_valid_of_lt_fullDebt hpos hpool hparams hr0
        (hr.le.trans (minRealWithTop_le_left _ _))
        ((WithTop.coe_lt_coe.mpr hr).trans_le (coe_minRealWithTop_le_right _ _))
      have hact_le : (debtCapActual posBar poolBar params : WithTop ℝ) ≤
          debtCapLiteral posBar poolBar params := by
        rw [debtCapLiteral_def, debtCapActual_def]; dsimp only
        split_ifs with hd
        · exact le_top
        · push Not at hd
          rw [WithTop.coe_le_coe]
          have hκ : 0 < params.κ := hparams.κ_pos
          have hb' : 0 < posBar.b := hposBar.b_pos
          have hA' : 0 < poolBar.A := hpoolBar.A_pos
          have hret' : 0 < 1 - poolBar.γ := hpoolBar.one_sub_γ_pos
          have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
          have hterm : 0 < params.κ * posBar.b * (1 - poolBar.γ) * (1 + params.ℓ) := by positivity
          exact div_le_div_of_nonneg_left (by positivity) hd (by linarith)
      rw [minRealWithTop_def]
      cases hkb : debtCapLiteral posBar poolBar params with
      | top => exact min_le_left _ _
      | coe w =>
        rw [hkb] at hact_le
        exact min_le_min_left _ (WithTop.coe_le_coe.mp hact_le)
    · exact le_refl 0

/-- Discrete-debt-cap counterpart of `algoProfit`, replacing `stageTwoCap` with
`stageTwoCapDiscrete`. -/
@[expose] noncomputable def algoProfitDiscrete (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
    0
  else
    contLiqProfit pool params.ℓ (stageOneCap pos pool params) +
      singleStepProfit
        (match closingFactorCap pos pool params with
        | ⊤ => pool
        | (r : ℝ) => contPostPool pool params.ℓ (max 0 r))
        params.ℓ (stageTwoCapDiscrete pos pool params)

/-- Unfolding lemma for `algoProfitDiscrete`. -/
theorem algoProfitDiscrete_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    algoProfitDiscrete pos pool params =
      if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
        (0 : ℝ)
      else
        contLiqProfit pool params.ℓ (stageOneCap pos pool params) +
          singleStepProfit
            (match closingFactorCap pos pool params with
            | ⊤ => pool
            | (r : ℝ) => contPostPool pool params.ℓ (max 0 r))
            params.ℓ (stageTwoCapDiscrete pos pool params) :=
  rfl

/-- `algoProfitDiscrete` is bounded above by `algoProfit`. -/
theorem algoProfitDiscrete_le_algoProfit {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    algoProfitDiscrete pos pool params ≤ algoProfit pos pool params := by
  rw [algoProfitDiscrete_def]
  split_ifs with hcond
  · rw [algoProfit_def]; split_ifs; exact le_refl 0
  · push Not at hcond
    rw [← twoStageObjective_stageCaps_eq_algoProfit pos pool params hcond.1 hcond.2,
      twoStageObjective_def]
    have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
      ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hcond.2).le
    have hopt := stageTwoCap_le_optimalTerminalStep hpool hparams hprof pos
    have hle := stageTwoCapDiscrete_le_stageTwoCap hpos hpool hparams
    cases hcf : closingFactorCap pos pool params with
    | top =>
      rw [hcf] at hopt
      have h0 : stageTwoCapDiscrete pos pool params = 0 :=
        le_antisymm (hle.trans hopt.le) (stageTwoCapDiscrete_nonneg pos pool params)
      rw [h0, hopt]
    | coe r =>
      rw [hcf] at hopt
      have hpoolBar : (contPostPool pool params.ℓ (max 0 r)).Valid :=
        CpmmPool.swapA_valid hpool (mul_nonneg (le_max_left 0 r) hparams.one_add_ℓ_pos.le)
      linarith [singleStepProfit_mono_le_optimal hpoolBar hparams.ℓ_nonneg
        (stageTwoCapDiscrete_nonneg pos pool params) hle hopt]

private lemma algoProfitDiscrete_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ algoProfitDiscrete pos pool params := by
  rw [algoProfitDiscrete_def]
  split_ifs with hcond
  · norm_num
  · push Not at hcond
    have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
      ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hcond.2).le
    have h1 := contLiqProfit_nonneg hpool hparams.ℓ_nonneg hprof
      (stageOneCap_nonneg hpos hpool hparams)
    have h2 : (0 : ℝ) ≤ singleStepProfit
        (match closingFactorCap pos pool params with
        | ⊤ => pool
        | (r : ℝ) => contPostPool pool params.ℓ (max 0 r))
        params.ℓ (stageTwoCapDiscrete pos pool params) := by
      cases hcf : closingFactorCap pos pool params with
      | top =>
        have h0 : stageTwoCapDiscrete pos pool params = 0 := by
          rw [stageTwoCapDiscrete_def, hcf]
        rw [h0, singleStepProfit_zero]
      | coe r =>
        dsimp only
        have hpoolBar : (contPostPool pool params.ℓ (max 0 r)).Valid :=
          CpmmPool.swapA_valid hpool (mul_nonneg (le_max_left 0 r) hparams.one_add_ℓ_pos.le)
        have hst2_le : stageTwoCapDiscrete pos pool params ≤
            optimalTerminalStep (contPostPool pool params.ℓ (max 0 r)) params.ℓ := by
          rw [stageTwoCapDiscrete_def, hcf]; dsimp only
          split_ifs
          · rw [max_le_iff]
            exact ⟨optimalTerminalStep_nonneg hpoolBar hparams.ℓ_nonneg hprof,
              (min_le_left _ _).trans (min_le_right _ _)⟩
          · exact optimalTerminalStep_nonneg hpoolBar hparams.ℓ_nonneg hprof
        have hmono := singleStepProfit_mono_le_optimal hpoolBar hparams.ℓ_nonneg (le_refl 0)
          (stageTwoCapDiscrete_nonneg pos pool params) hst2_le
        rw [singleStepProfit_zero] at hmono
        simpa using hmono
    simpa using add_nonneg h1 h2

/-- Every admissible finite discrete liquidation trajectory `xs` achieves cumulative profit
bounded above by `algoProfitDiscrete pos pool params` (sharp Lemma 1 upper bound including the
`κ`-capped terminal regime). -/
theorem discreteTrajectoryProfit_le_algoProfitDiscrete {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) :
    ∀ {xs : List ℝ}, AdmissibleDiscreteTrajectory pos pool params xs →
      trajectoryProfit pool params.ℓ xs ≤ algoProfitDiscrete pos pool params := by
  suffices hlen : ∀ (n : ℕ) (xs : List ℝ), xs.length = n →
      AdmissibleDiscreteTrajectory pos pool params xs →
      trajectoryProfit pool params.ℓ xs ≤ algoProfitDiscrete pos pool params from
    fun {xs} hadm => hlen xs.length xs rfl hadm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen hadm
    rcases List.eq_nil_or_concat xs with rfl | ⟨init, last, rfl⟩
    · rw [trajectoryProfit_nil]; exact algoProfitDiscrete_nonneg hpos hpool hparams
    · rw [List.concat_eq_append] at hlen hadm ⊢
      by_cases hlast0 : last = 0
      · subst hlast0
        have hadm_init :=
          ((admissibleDiscreteTrajectory_append_singleton pos pool params 0 init).mp hadm).1
        rw [trajectoryProfit_append_singleton hpool hparams.ℓ_nonneg 0
          (admissibleDiscreteTrajectory_nonneg hadm_init), singleStepProfit_zero, add_zero]
        refine ih init.length ?_ init rfl hadm_init
        rw [← hlen, List.length_append, List.length_singleton]; omega
      · obtain ⟨hadm_init, hhf_init, hlast_nonneg, _, hlast_debt⟩ :=
          (admissibleDiscreteTrajectory_append_singleton pos pool params last init).mp hadm
        have hlast_pos : 0 < last := lt_of_le_of_ne hlast_nonneg (Ne.symm hlast0)
        have hinit_nonneg := admissibleDiscreteTrajectory_nonneg hadm_init
        have hxs_nonneg := admissibleDiscreteTrajectory_nonneg hadm
        have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
        have hpool_init_eq := discreteTrajectoryPool_eq_contPostPool hpool hparams.ℓ_nonneg
          hinit_nonneg
        have hpool_init_valid : (discreteTrajectoryPool pool params init).Valid := by
          rw [hpool_init_eq]
          exact CpmmPool.swapA_valid hpool (mul_nonneg (List.sum_nonneg hinit_nonneg) h1ℓ.le)
        have hb_init_pos : 0 < (discreteTrajectoryPosition pos pool params init).b := by
          have hstep_pos : 0 < discreteStepDebt (discreteTrajectoryPool pool params init) last := by
            rw [discreteStepDebt_def]
            exact div_pos (mul_pos hpool_init_valid.B_pos hlast_pos) hpool_init_valid.A_pos
          have hκ : 0 < params.κ := hparams.κ_pos
          nlinarith
        have hinit_col := admissibleDiscreteTrajectory_collateral_bound hpos hparams hadm_init
        have hxs_col := admissibleDiscreteTrajectory_collateral_bound hpos hparams hadm
        have hinit_debt_lt : contDebtRepaid pool params.ℓ init.sum < pos.b := by
          have := contDebtRepaid_le_discreteTrajectory_debt_repaid pos hpool
            hparams.ℓ_nonneg hinit_nonneg
          linarith
        have hxs_debt_le : contDebtRepaid pool params.ℓ (init ++ [last]).sum ≤ pos.b := by
          have h1 := contDebtRepaid_le_discreteTrajectory_debt_repaid pos hpool
            hparams.ℓ_nonneg hxs_nonneg
          have h2 := admissibleDiscreteTrajectory_b_nonneg hpos hparams hadm
          linarith
        have hxs_xb : ((init ++ [last]).sum : WithTop ℝ) ≤ fullDebtCapLiteral pos pool params :=
          (contDebtRepaid_le_iff hpos hpool hparams (List.sum_nonneg hxs_nonneg)).mp hxs_debt_le
        have hinit_cf : (init.sum : WithTop ℝ) ≤ closingFactorCap pos pool params := by
          apply contPostHealthFactor_le_CF_imp_le_closingFactorCap hpool hparams hliq
            (List.sum_nonneg hinit_nonneg) hinit_debt_lt
          exact (contPostHealthFactor_le_discreteTrajectory hpos hpool hparams hinit_nonneg
            hinit_col hb_init_pos).trans hhf_init
        have hhf0 : healthFactor pos pool ≤ params.CF := by
          cases init with
          | nil => rw [List.nil_append, admissibleDiscreteTrajectory_cons] at hadm; exact hadm.1
          | cons y ys =>
            rw [List.cons_append, admissibleDiscreteTrajectory_cons] at hadm; exact hadm.1
        by_cases hγ : pool.γ ≥ feeThreshold params.ℓ
        · have hunprof : (1 - pool.γ) * (1 + params.ℓ) ≤ 1 := by
            by_contra hlt; push Not at hlt
            exact not_lt.mpr hγ
              ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mp hlt)
          rw [algoProfitDiscrete_def]; split_ifs with hcond
          · exact (trajectoryProfit_le_contLiqProfit hpool hparams.ℓ_nonneg hxs_nonneg).trans
              (contLiqProfit_nonpos hpool hparams.ℓ_nonneg hunprof (List.sum_nonneg hxs_nonneg))
          · exact absurd (Or.inr hγ) hcond
        · push Not at hγ
          have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
            ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hγ).le
          have hxs_xc : (init ++ [last]).sum ≤ collateralCap pos params :=
            (le_div_iff₀ h1ℓ).mpr hxs_col
          have hxs_min : (init ++ [last]).sum ≤
              minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) := by
            rw [minRealWithTop_def]
            cases hfb : fullDebtCapLiteral pos pool params with
            | top => exact hxs_xc
            | coe w => rw [hfb] at hxs_xb; exact le_min hxs_xc (WithTop.coe_le_coe.mp hxs_xb)
          have htraj_split : trajectoryProfit pool params.ℓ (init ++ [last]) ≤
              contLiqProfit pool params.ℓ init.sum +
                singleStepProfit (contPostPool pool params.ℓ init.sum) params.ℓ last := by
            rw [trajectoryProfit_append_singleton hpool hparams.ℓ_nonneg last hinit_nonneg]
            linarith [trajectoryProfit_le_contLiqProfit hpool hparams.ℓ_nonneg hinit_nonneg]
          have hnot : ¬(healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ) :=
            not_or.mpr ⟨not_lt.mpr hhf0, not_le.mpr hγ⟩
          rw [algoProfitDiscrete_def, ite_eq_right_iff.mpr (fun h => absurd h hnot)]
          have hA : 0 < pool.A := hpool.A_pos
          have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
          have hinit_sum_nonneg : 0 ≤ init.sum := List.sum_nonneg hinit_nonneg
          have hpool_s : (contPostPool pool params.ℓ init.sum).Valid :=
            CpmmPool.swapA_valid hpool (mul_nonneg hinit_sum_nonneg h1ℓ.le)
          have hd1 : 0 < pool.A + init.sum * (1 - pool.γ) * (1 + params.ℓ) := by positivity
          have hd12 : 0 < pool.A + (init.sum + last) * (1 - pool.γ) * (1 + params.ℓ) := by
            positivity
          have hsum_eq : (init ++ [last]).sum = init.sum + last := by simp
          cases hcf : closingFactorCap pos pool params with
          | top =>
            dsimp only
            have hstage1 : stageOneCap pos pool params =
                minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) := by
              rw [stageOneCap_def, hcf]; rfl
            have hstage2 : stageTwoCapDiscrete pos pool params = 0 := by
              rw [stageTwoCapDiscrete_def, hcf]
            rw [hstage1, hstage2, singleStepProfit_zero, add_zero]
            have hstep_le := singleStepProfit_le_contLiqProfit hpool_s hparams.ℓ_nonneg hlast_nonneg
            have h2step := contLiqProfit_twoStep_eq pool params.ℓ init.sum last hd1.ne' hd12.ne'
            have hmono := contLiqProfit_mono hpool hparams.ℓ_nonneg hprof
              (List.sum_nonneg hxs_nonneg) hxs_min
            rw [hsum_eq] at hmono; linarith
          | coe r =>
            dsimp only
            rw [hcf] at hinit_cf
            have hr_nonneg : 0 ≤ r :=
              hinit_sum_nonneg.trans (WithTop.coe_le_coe.mp hinit_cf)
            have hr0 : max 0 r = r := max_eq_right hr_nonneg
            by_cases hbranch : r <
                minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params)
            · have hstage1 : stageOneCap pos pool params = r := by
                rw [stageOneCap_def, hcf, WithTop.map_coe, hr0, minRealWithTop_coe,
                  min_eq_right hbranch.le]
              have hstage2 : stageTwoCapDiscrete pos pool params =
                  max 0 (min (min (collateralCap pos params - r)
                      (optimalTerminalStep (contPostPool pool params.ℓ r) params.ℓ))
                    (debtCapActual (contPostPosition pos pool params.ℓ r)
                      (contPostPool pool params.ℓ r) params)) := by
                rw [stageTwoCapDiscrete_def, hcf]; dsimp only
                rw [hr0, ite_eq_left_iff.mpr (fun h => absurd hbranch h)]
              have hpool_r : (contPostPool pool params.ℓ r).Valid :=
                CpmmPool.swapA_valid hpool (mul_nonneg hr_nonneg h1ℓ.le)
              have hopt_r : stageTwoCapDiscrete pos pool params ≤
                  optimalTerminalStep (contPostPool pool params.ℓ r) params.ℓ := by
                rw [hstage2, max_le_iff]
                exact ⟨optimalTerminalStep_nonneg hpool_r hparams.ℓ_nonneg hprof,
                  (min_le_left _ _).trans (min_le_right _ _)⟩
              rw [hr0, hstage1]
              by_cases hsum_le_r : init.sum + last ≤ r
              · have hstep_le := singleStepProfit_le_contLiqProfit hpool_s hparams.ℓ_nonneg
                  hlast_nonneg
                have h2step := contLiqProfit_twoStep_eq pool params.ℓ init.sum last
                  hd1.ne' hd12.ne'
                have hmono := contLiqProfit_mono hpool hparams.ℓ_nonneg hprof
                  (add_nonneg (List.sum_nonneg hinit_nonneg) hlast_nonneg) hsum_le_r
                have hst2_nonneg : 0 ≤ singleStepProfit (contPostPool pool params.ℓ r) params.ℓ
                    (stageTwoCapDiscrete pos pool params) := by
                  rw [← singleStepProfit_zero (contPostPool pool params.ℓ r) params.ℓ]
                  exact singleStepProfit_mono_le_optimal hpool_r hparams.ℓ_nonneg (le_refl 0)
                    (stageTwoCapDiscrete_nonneg pos pool params) hopt_r
                linarith
              · push Not at hsum_le_r
                set y1 := r - init.sum
                set y2 := init.sum + last - r
                have hy1 : 0 ≤ y1 := sub_nonneg.mpr (WithTop.coe_le_coe.mp hinit_cf)
                have hy2 : 0 ≤ y2 := sub_nonneg.mpr hsum_le_r.le
                have hsubadd := singleStepProfit_subadditive hpool_s hparams.ℓ_nonneg hy1 hy2
                have hpool_sr : contPostPool (contPostPool pool params.ℓ init.sum) params.ℓ y1 =
                    contPostPool pool params.ℓ r := by
                  rw [contPostPool_def, contPostPool_def, contPostPool_def,
                    CpmmPool.swapA_add hpool (mul_nonneg (List.sum_nonneg hinit_nonneg) h1ℓ.le)]
                  congr 1; dsimp [y1]; ring
                rw [show y1 + y2 = last by dsimp [y1, y2]; ring, hpool_sr] at hsubadd
                have hy1_le := singleStepProfit_le_contLiqProfit hpool_s hparams.ℓ_nonneg hy1
                have hd_r : 0 < pool.A + r * (1 - pool.γ) * (1 + params.ℓ) := by positivity
                have h2step_r : contLiqProfit pool params.ℓ init.sum +
                    contLiqProfit (contPostPool pool params.ℓ init.sum) params.ℓ y1 =
                    contLiqProfit pool params.ℓ r := by
                  convert contLiqProfit_twoStep_eq pool params.ℓ init.sum y1 hd1.ne'
                    (by convert hd_r.ne' using 2; dsimp [y1]; ring) using 2
                  dsimp [y1]; ring
                have hy2_xc : y2 ≤ collateralCap pos params - r := by
                  rw [hsum_eq] at hxs_xc; dsimp [y2]; linarith
                have hy2_dact : y2 ≤
                    debtCapActual (contPostPosition pos pool params.ℓ r)
                      (contPostPool pool params.ℓ r) params := by
                  rw [← discreteStepDebt_le_iff hpool_r (contPostPosition pos pool params.ℓ r)
                    params y2]
                  have hrep_s_y1 : contDebtRepaid pool params.ℓ init.sum +
                      contDebtRepaid (contPostPool pool params.ℓ init.sum) params.ℓ y1 =
                      contDebtRepaid pool params.ℓ r := by
                    convert contDebtRepaid_twoStep_eq pool params.ℓ init.sum y1 hd1.ne'
                      (by convert hd_r.ne' using 2; dsimp [y1]; ring) using 2
                    dsimp [y1]; ring
                  have hrep_y1_nonneg :
                      0 ≤ contDebtRepaid (contPostPool pool params.ℓ init.sum) params.ℓ y1 := by
                    rw [contDebtRepaid_def]
                    have hBs : 0 < (contPostPool pool params.ℓ init.sum).B := hpool_s.B_pos
                    have hAs : 0 < (contPostPool pool params.ℓ init.sum).A := hpool_s.A_pos
                    have hrets : 0 < 1 - (contPostPool pool params.ℓ init.sum).γ :=
                      hpool_s.one_sub_γ_pos
                    positivity
                  have hrep_y1_le :
                      params.κ *
                          contDebtRepaid (contPostPool pool params.ℓ init.sum) params.ℓ y1 ≤
                        discreteStepDebt (contPostPool pool params.ℓ init.sum) y1 := by
                    have h1 := contDebtRepaid_le_discreteStepDebt hpool_s hparams.ℓ_nonneg hy1
                    have h2 : params.κ *
                          contDebtRepaid (contPostPool pool params.ℓ init.sum) params.ℓ y1 ≤
                        1 * contDebtRepaid (contPostPool pool params.ℓ init.sum) params.ℓ y1 :=
                      mul_le_mul_of_nonneg_right hparams.κ_le_one hrep_y1_nonneg
                    linarith
                  have hp_le : (contPostPool pool params.ℓ r).spotPrice ≤
                      (contPostPool pool params.ℓ init.sum).spotPrice := by
                    rw [← hpool_sr, contPostPool_def]
                    exact CpmmPool.swapA_spotPrice_le hpool_s (mul_nonneg hy1 h1ℓ.le)
                  have hd_bar_le : discreteStepDebt (contPostPool pool params.ℓ r) y2 ≤
                      discreteStepDebt (contPostPool pool params.ℓ init.sum) y2 := by
                    rw [discreteStepDebt_def, discreteStepDebt_def, mul_div_right_comm,
                      mul_div_right_comm, ← CpmmPool.spotPrice_def, ← CpmmPool.spotPrice_def]
                    exact mul_le_mul_of_nonneg_right hp_le hy2
                  have hd_s_split : discreteStepDebt (contPostPool pool params.ℓ init.sum) y2 =
                      discreteStepDebt (contPostPool pool params.ℓ init.sum) last -
                        discreteStepDebt (contPostPool pool params.ℓ init.sum) y1 := by
                    simp only [discreteStepDebt_def,
                      show y2 = last - y1 by dsimp [y1, y2]; ring]
                    ring
                  rw [hpool_init_eq] at hlast_debt
                  have hb_init_le : (discreteTrajectoryPosition pos pool params init).b ≤
                      pos.b - contDebtRepaid pool params.ℓ init.sum := by
                    have := contDebtRepaid_le_discreteTrajectory_debt_repaid pos hpool
                      hparams.ℓ_nonneg hinit_nonneg
                    linarith
                  simp only [contPostPosition_def]
                  nlinarith [hparams.κ_pos]
                have hy2_step : singleStepProfit (contPostPool pool params.ℓ r) params.ℓ y2 ≤
                    singleStepProfit (contPostPool pool params.ℓ r) params.ℓ
                      (stageTwoCapDiscrete pos pool params) := by
                  by_cases hy2_opt : y2 ≤
                    optimalTerminalStep (contPostPool pool params.ℓ r) params.ℓ
                  · refine singleStepProfit_mono_le_optimal hpool_r hparams.ℓ_nonneg hy2 ?_ hopt_r
                    rw [hstage2]
                    exact le_trans (le_min (le_min hy2_xc hy2_opt) hy2_dact) (le_max_right 0 _)
                  · push Not at hy2_opt
                    have hst2_eq : stageTwoCapDiscrete pos pool params =
                        optimalTerminalStep (contPostPool pool params.ℓ r) params.ℓ := by
                      have hopt_nonneg := optimalTerminalStep_nonneg hpool_r hparams.ℓ_nonneg hprof
                      rw [hstage2, min_eq_right (hy2_opt.le.trans hy2_xc),
                        min_eq_left (hy2_opt.le.trans hy2_dact), max_eq_right hopt_nonneg]
                    rw [hst2_eq]
                    exact singleStepProfit_le_optimalTerminalStep hpool_r hparams.ℓ_nonneg hy2
                linarith
            · push Not at hbranch
              have hstage1 : stageOneCap pos pool params =
                  minRealWithTop (collateralCap pos params)
                    (fullDebtCapLiteral pos pool params) := by
                rw [stageOneCap_def, hcf, WithTop.map_coe, hr0, minRealWithTop_coe,
                  min_eq_left hbranch]
              have hstage2 : stageTwoCapDiscrete pos pool params = 0 := by
                rw [stageTwoCapDiscrete_def, hcf]; dsimp only
                rw [hr0, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hbranch))]
              rw [hstage1, hstage2, singleStepProfit_zero, add_zero]
              have hstep_le :=
                singleStepProfit_le_contLiqProfit hpool_s hparams.ℓ_nonneg hlast_nonneg
              have h2step := contLiqProfit_twoStep_eq pool params.ℓ init.sum last hd1.ne' hd12.ne'
              have hmono := contLiqProfit_mono hpool hparams.ℓ_nonneg hprof
                (List.sum_nonneg hxs_nonneg) hxs_min
              rw [hsum_eq] at hmono; linarith

/-- Every admissible finite discrete liquidation trajectory `xs` achieves cumulative profit
bounded above by `algoProfit pos pool params` (Lemma 1 upper bound). -/
theorem discreteTrajectoryProfit_le_algoProfit {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) :
    ∀ {xs : List ℝ}, AdmissibleDiscreteTrajectory pos pool params xs →
      trajectoryProfit pool params.ℓ xs ≤ algoProfit pos pool params :=
  fun hadm =>
    (discreteTrajectoryProfit_le_algoProfitDiscrete hpos hpool hparams hliq hadm).trans
      (algoProfitDiscrete_le_algoProfit hpos hpool hparams)

end Papers.arxiv_2602_12104
