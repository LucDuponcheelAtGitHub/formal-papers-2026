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

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant Product Market Maker (CPMM) Mechanics

Formalization of the constant-product decentralized exchange (Uniswap v2 style CPMM) model with
transaction fees from Sadeghi and Feinstein, *Liquidation Dynamics in DeFi and the Role of
Transaction Fees* (`arXiv:2602.12104v1`), proved under standard Lean axioms.

## Main declarations
- `CpmmPool`, `CpmmPool.Valid`: CPMM reserve and fee state `(A, B, γ)` and positivity/fee bounds.
- `CpmmPool.spotPrice`, `CpmmPool.invariant`: spot price `B / A` and constant-product invariant
  `A * B`.
- `CpmmPool.swapOutA`, `CpmmPool.swapA`: collateral-to-debt swap output and post-swap pool state.
- `CpmmPool.buyInCostA`: debt-asset cost required to purchase collateral from the pool.
- `CpmmPool.roundtrip_loss_le`, `CpmmPool.roundtrip_loss_lt`: exact fee-induced roundtrip loss
  for selling and immediately repurchasing the same collateral quantity.
- `CpmmPool.sandwichMid`, `CpmmPool.sandwichPost`: three-stage sandwich-attack pool states.
-/

public section

namespace Papers.arxiv_2602_12104

/-- Constant-product market maker (CPMM) liquidity pool holding `A` units of collateral token,
`B` units of debt/stablecoin token, and charging proportional input fee rate `γ`. -/
@[ext]
structure CpmmPool where
  /-- Collateral (token `A`) reserve held by the pool. -/
  A : ℝ
  /-- Debt / stablecoin (token `B`) reserve held by the pool. -/
  B : ℝ
  /-- Proportional transaction fee rate on incoming swaps. -/
  γ : ℝ

namespace CpmmPool

/-- A CPMM pool is valid when both asset reserves are strictly positive and `γ ∈ [0, 1)`. -/
@[expose] def Valid (pool : CpmmPool) : Prop :=
  0 < pool.A ∧ 0 < pool.B ∧ 0 ≤ pool.γ ∧ pool.γ < 1

@[simp]
theorem valid_iff (pool : CpmmPool) :
    pool.Valid ↔ 0 < pool.A ∧ 0 < pool.B ∧ 0 ≤ pool.γ ∧ pool.γ < 1 := by rfl

/-- Collateral reserve positivity extracted from pool validity. -/
theorem Valid.A_pos {pool : CpmmPool} (h : pool.Valid) : 0 < pool.A :=
  h.1

/-- Debt reserve positivity extracted from pool validity. -/
theorem Valid.B_pos {pool : CpmmPool} (h : pool.Valid) : 0 < pool.B :=
  h.2.1

/-- Fee non-negativity extracted from pool validity. -/
theorem Valid.γ_nonneg {pool : CpmmPool} (h : pool.Valid) : 0 ≤ pool.γ :=
  h.2.2.1

/-- Strict upper bound `γ < 1` extracted from pool validity. -/
theorem Valid.γ_lt_one {pool : CpmmPool} (h : pool.Valid) : pool.γ < 1 :=
  h.2.2.2

/-- Strict positivity of the post-fee retention factor `1 - γ`. -/
theorem Valid.one_sub_γ_pos {pool : CpmmPool} (h : pool.Valid) : 0 < 1 - pool.γ :=
  sub_pos.mpr h.γ_lt_one

/-- Upper bound `1 - γ ≤ 1` for a valid pool. -/
theorem Valid.one_sub_γ_le_one {pool : CpmmPool} (h : pool.Valid) : 1 - pool.γ ≤ 1 :=
  sub_le_self 1 h.γ_nonneg

/-- The post-swap collateral reserve `A + a * (1 - γ)` is strictly positive for `a ≥ 0`. -/
theorem Valid.add_mul_one_sub_γ_pos {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    0 < pool.A + a * (1 - pool.γ) := by
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hA : 0 < pool.A := h.A_pos
  positivity

/-- Concrete valid Uniswap v2 style pool with 30 bps fee rate. -/
example : CpmmPool.Valid ⟨1000, 2000000, 3 / 1000⟩ := by
  rw [valid_iff]
  norm_num

/-- Spot price of collateral in units of the debt asset, `B / A`. -/
@[expose] noncomputable def spotPrice (pool : CpmmPool) : ℝ :=
  pool.B / pool.A

/-- Unfolding lemma for `CpmmPool.spotPrice`. -/
theorem spotPrice_def (pool : CpmmPool) : pool.spotPrice = pool.B / pool.A :=
  rfl

/-- Spot price is strictly positive for any valid CPMM pool. -/
theorem spotPrice_pos {pool : CpmmPool} (h : pool.Valid) : 0 < pool.spotPrice :=
  div_pos h.B_pos h.A_pos

/-- Multiplying spot price by collateral reserve recovers the debt reserve. -/
theorem spotPrice_mul_A {pool : CpmmPool} (h : pool.Valid) : pool.spotPrice * pool.A = pool.B := by
  rw [spotPrice_def, div_mul_cancel₀ _ h.A_pos.ne']

/-- Constant-product invariant `A * B`. -/
@[expose] def invariant (pool : CpmmPool) : ℝ :=
  pool.A * pool.B

/-- Unfolding lemma for `CpmmPool.invariant`. -/
theorem invariant_def (pool : CpmmPool) : pool.invariant = pool.A * pool.B :=
  rfl

/-- Constant-product invariant is strictly positive for any valid pool. -/
theorem invariant_pos {pool : CpmmPool} (h : pool.Valid) : 0 < pool.invariant :=
  mul_pos h.A_pos h.B_pos

/-- Amount of debt asset received when selling `a` units of collateral into the CPMM. -/
@[expose] noncomputable def swapOutA (pool : CpmmPool) (a : ℝ) : ℝ :=
  pool.B * a * (1 - pool.γ) / (pool.A + a * (1 - pool.γ))

/-- Unfolding lemma for `CpmmPool.swapOutA`. -/
theorem swapOutA_def (pool : CpmmPool) (a : ℝ) :
    pool.swapOutA a = pool.B * a * (1 - pool.γ) / (pool.A + a * (1 - pool.γ)) :=
  rfl

@[simp]
theorem swapOutA_zero (pool : CpmmPool) : pool.swapOutA 0 = 0 := by
  simp [swapOutA_def]

/-- Exact formula for the remaining debt reserve `B - swapOutA a`. -/
theorem B_sub_swapOutA (pool : CpmmPool) {a : ℝ} (hden : pool.A + a * (1 - pool.γ) ≠ 0) :
    pool.B - pool.swapOutA a = pool.A * pool.B / (pool.A + a * (1 - pool.γ)) := by
  rw [swapOutA_def]
  field_simp [hden]
  ring

/-- Selling a non-negative amount of collateral produces non-negative debt output. -/
theorem swapOutA_nonneg {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ pool.swapOutA a := by
  rw [swapOutA_def]
  have hB : 0 < pool.B := h.B_pos
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hden : 0 < pool.A + a * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha
  positivity

/-- Selling a strictly positive amount of collateral produces strictly positive debt output. -/
theorem swapOutA_pos {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 < a) :
    0 < pool.swapOutA a := by
  rw [swapOutA_def]
  have hB : 0 < pool.B := h.B_pos
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hden : 0 < pool.A + a * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha.le
  positivity

/-- Swap output cannot exhaust the pool's entire debt reserve `B`. -/
theorem swapOutA_lt_B {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    pool.swapOutA a < pool.B := by
  have hden : 0 < pool.A + a * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha
  have hdiff : 0 < pool.B - pool.swapOutA a := by
    rw [B_sub_swapOutA pool hden.ne']
    exact div_pos (mul_pos h.A_pos h.B_pos) hden
  linarith

/-- Exact difference between two collateral-to-debt swap outputs. -/
theorem swapOutA_sub_swapOutA (pool : CpmmPool) {a₁ a₂ : ℝ}
    (hd₁ : pool.A + a₁ * (1 - pool.γ) ≠ 0) (hd₂ : pool.A + a₂ * (1 - pool.γ) ≠ 0) :
    pool.swapOutA a₂ - pool.swapOutA a₁ =
      pool.A * pool.B * (1 - pool.γ) * (a₂ - a₁) /
        ((pool.A + a₁ * (1 - pool.γ)) * (pool.A + a₂ * (1 - pool.γ))) := by
  rw [swapOutA_def, swapOutA_def, div_sub_div _ _ hd₂ hd₁,
    div_eq_div_iff (mul_ne_zero hd₂ hd₁) (mul_ne_zero hd₁ hd₂)]
  ring

/-- Swap output is monotone non-decreasing for non-negative swap sizes. -/
theorem swapOutA_le_of_le {pool : CpmmPool} (h : pool.Valid) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (h12 : a₁ ≤ a₂) : pool.swapOutA a₁ ≤ pool.swapOutA a₂ := by
  have hd₁ : 0 < pool.A + a₁ * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha₁
  have hd₂ : 0 < pool.A + a₂ * (1 - pool.γ) := h.add_mul_one_sub_γ_pos (ha₁.trans h12)
  have hdiff : 0 ≤ pool.swapOutA a₂ - pool.swapOutA a₁ := by
    rw [swapOutA_sub_swapOutA pool hd₁.ne' hd₂.ne']
    have hA : 0 < pool.A := h.A_pos
    have hB : 0 < pool.B := h.B_pos
    have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
    have ha : 0 ≤ a₂ - a₁ := sub_nonneg.mpr h12
    positivity
  linarith

/-- Swap output is strictly increasing for non-negative swap sizes. -/
theorem swapOutA_lt_of_lt {pool : CpmmPool} (h : pool.Valid) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (h12 : a₁ < a₂) : pool.swapOutA a₁ < pool.swapOutA a₂ := by
  have hd₁ : 0 < pool.A + a₁ * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha₁
  have hd₂ : 0 < pool.A + a₂ * (1 - pool.γ) := h.add_mul_one_sub_γ_pos (ha₁.trans h12.le)
  have hdiff : 0 < pool.swapOutA a₂ - pool.swapOutA a₁ := by
    rw [swapOutA_sub_swapOutA pool hd₁.ne' hd₂.ne']
    have hA : 0 < pool.A := h.A_pos
    have hB : 0 < pool.B := h.B_pos
    have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
    have ha : 0 < a₂ - a₁ := sub_pos.mpr h12
    positivity
  linarith

/-- Actual swap output never exceeds the frictionless spot-price valuation `spotPrice * a`. -/
theorem swapOutA_le_spotPrice_mul {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    pool.swapOutA a ≤ pool.spotPrice * a := by
  rw [swapOutA_def, spotPrice_def]
  have hd : 0 < pool.A + a * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha
  have hA : 0 < pool.A := h.A_pos
  have hB : 0 < pool.B := h.B_pos
  have hret0 : 0 ≤ 1 - pool.γ := h.one_sub_γ_pos.le
  have hret1 : 1 - pool.γ ≤ 1 := h.one_sub_γ_le_one
  have hle : (1 - pool.γ) * pool.A ≤ pool.A + a * (1 - pool.γ) := by nlinarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hA]
  nlinarith [mul_nonneg hB.le ha]

/-- Updated CPMM pool state after selling `a` units of collateral token `A`. -/
@[expose] noncomputable def swapA (pool : CpmmPool) (a : ℝ) : CpmmPool where
  A := pool.A + a * (1 - pool.γ)
  B := pool.A * pool.B / (pool.A + a * (1 - pool.γ))
  γ := pool.γ

@[simp]
theorem swapA_A (pool : CpmmPool) (a : ℝ) :
    (pool.swapA a).A = pool.A + a * (1 - pool.γ) :=
  rfl

@[simp]
theorem swapA_B (pool : CpmmPool) (a : ℝ) :
    (pool.swapA a).B = pool.A * pool.B / (pool.A + a * (1 - pool.γ)) :=
  rfl

@[simp]
theorem swapA_γ (pool : CpmmPool) (a : ℝ) : (pool.swapA a).γ = pool.γ :=
  rfl

@[simp]
theorem swapA_zero (pool : CpmmPool) (hA : pool.A ≠ 0) : pool.swapA 0 = pool := by
  ext <;> simp [hA]

/-- Selling non-negative collateral preserves pool validity. -/
theorem swapA_valid {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    (pool.swapA a).Valid := by
  rw [valid_iff]
  have hden : 0 < pool.A + a * (1 - pool.γ) := h.add_mul_one_sub_γ_pos ha
  refine ⟨hden, div_pos (mul_pos h.A_pos h.B_pos) hden, h.γ_nonneg, h.γ_lt_one⟩

/-- Post-swap debt reserve equals `B - swapOutA a`. -/
theorem swapA_B_eq_sub_swapOutA (pool : CpmmPool) {a : ℝ}
    (hden : pool.A + a * (1 - pool.γ) ≠ 0) :
    (pool.swapA a).B = pool.B - pool.swapOutA a := by
  rw [swapA_B, B_sub_swapOutA pool hden]

/-- A swap along the CPMM curve preserves the constant-product invariant `A * B`. -/
theorem swapA_invariant (pool : CpmmPool) {a : ℝ} (hden : pool.A + a * (1 - pool.γ) ≠ 0) :
    (pool.swapA a).invariant = pool.invariant := by
  rw [invariant_def, invariant_def, swapA_A, swapA_B, mul_div_cancel₀ _ hden]

/-- Constant-product identity written explicitly in terms of `swapOutA`. -/
theorem invariant_sub_swapOutA (pool : CpmmPool) {a : ℝ} (hden : pool.A + a * (1 - pool.γ) ≠ 0) :
    (pool.A + a * (1 - pool.γ)) * (pool.B - pool.swapOutA a) = pool.A * pool.B := by
  rw [← swapA_A pool a, ← swapA_B_eq_sub_swapOutA pool hden]
  exact swapA_invariant pool hden

/-- Sequential swaps compose additively whenever the intermediate reserve denominator is nonzero. -/
theorem swapA_add_of_ne_zero (pool : CpmmPool) {a₁ : ℝ} (a₂ : ℝ)
    (hden : pool.A + a₁ * (1 - pool.γ) ≠ 0) :
    (pool.swapA a₁).swapA a₂ = pool.swapA (a₁ + a₂) := by
  ext <;> simp only [swapA_A, swapA_B, swapA_γ]
  · ring
  · rw [mul_div_cancel₀ _ hden]
    ring_nf

/-- Sequential non-negative swaps compose additively on a valid CPMM pool. -/
theorem swapA_add {pool : CpmmPool} (h : pool.Valid) {a₁ : ℝ} (ha₁ : 0 ≤ a₁) (a₂ : ℝ) :
    (pool.swapA a₁).swapA a₂ = pool.swapA (a₁ + a₂) :=
  swapA_add_of_ne_zero pool a₂ (h.add_mul_one_sub_γ_pos ha₁).ne'

/-- Cumulative debt output of two sequential non-negative swaps equals the single combined swap. -/
theorem swapOutA_add {pool : CpmmPool} (h : pool.Valid) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    pool.swapOutA (a₁ + a₂) = pool.swapOutA a₁ + (pool.swapA a₁).swapOutA a₂ := by
  have hd₁ : pool.A + a₁ * (1 - pool.γ) ≠ 0 := (h.add_mul_one_sub_γ_pos ha₁).ne'
  have hd₂ : pool.A + (a₁ + a₂) * (1 - pool.γ) ≠ 0 :=
    (h.add_mul_one_sub_γ_pos (add_nonneg ha₁ ha₂)).ne'
  have hdmid : (pool.swapA a₁).A + a₂ * (1 - (pool.swapA a₁).γ) ≠ 0 := by
    rw [swapA_A, swapA_γ]
    convert hd₂ using 1
    ring
  have h1 : (pool.swapA a₁).B = pool.B - pool.swapOutA a₁ :=
    swapA_B_eq_sub_swapOutA pool hd₁
  have h2 : ((pool.swapA a₁).swapA a₂).B = (pool.swapA a₁).B - (pool.swapA a₁).swapOutA a₂ :=
    swapA_B_eq_sub_swapOutA (pool.swapA a₁) hdmid
  have h12 : (pool.swapA (a₁ + a₂)).B = pool.B - pool.swapOutA (a₁ + a₂) :=
    swapA_B_eq_sub_swapOutA pool hd₂
  rw [swapA_add h ha₁ a₂] at h2
  linarith

/-- Collateral reserve is non-decreasing under a non-negative collateral sale. -/
theorem swapA_A_le {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    pool.A ≤ (pool.swapA a).A := by
  rw [swapA_A]
  exact le_add_of_nonneg_right (mul_nonneg ha h.one_sub_γ_pos.le)

/-- Collateral reserve strictly increases under a strictly positive collateral sale. -/
theorem swapA_A_lt {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 < a) :
    pool.A < (pool.swapA a).A := by
  rw [swapA_A]
  exact lt_add_of_pos_right _ (mul_pos ha h.one_sub_γ_pos)

/-- Debt reserve is non-increasing under a non-negative collateral sale. -/
theorem swapA_B_le {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    (pool.swapA a).B ≤ pool.B := by
  rw [swapA_B_eq_sub_swapOutA pool (h.add_mul_one_sub_γ_pos ha).ne']
  exact sub_le_self _ (swapOutA_nonneg h ha)

/-- Debt reserve strictly decreases under a strictly positive collateral sale. -/
theorem swapA_B_lt {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 < a) :
    (pool.swapA a).B < pool.B := by
  rw [swapA_B_eq_sub_swapOutA pool (h.add_mul_one_sub_γ_pos ha.le).ne']
  exact sub_lt_self _ (swapOutA_pos h ha)

/-- Closed-form spot price after selling `a` units of collateral. -/
theorem swapA_spotPrice (pool : CpmmPool) (a : ℝ) :
    (pool.swapA a).spotPrice = pool.A * pool.B / (pool.A + a * (1 - pool.γ)) ^ 2 := by
  rw [spotPrice_def, swapA_A, swapA_B, div_div, sq]

/-- Selling non-negative collateral does not increase the spot price. -/
theorem swapA_spotPrice_le {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 ≤ a) :
    (pool.swapA a).spotPrice ≤ pool.spotPrice := by
  rw [spotPrice_def, spotPrice_def]
  exact div_le_div₀ h.B_pos.le (swapA_B_le h ha) h.A_pos (swapA_A_le h ha)

/-- Selling strictly positive collateral strictly depresses the spot price. -/
theorem swapA_spotPrice_lt {pool : CpmmPool} (h : pool.Valid) {a : ℝ} (ha : 0 < a) :
    (pool.swapA a).spotPrice < pool.spotPrice := by
  rw [spotPrice_def, spotPrice_def]
  have h1 : (pool.swapA a).B / (pool.swapA a).A < pool.B / (pool.swapA a).A :=
    div_lt_div_of_pos_right (swapA_B_lt h ha) (swapA_valid h ha.le).A_pos
  have h2 : pool.B / (pool.swapA a).A < pool.B / pool.A :=
    div_lt_div_of_pos_left h.B_pos h.A_pos (swapA_A_lt h ha)
  exact h1.trans h2

/-- Spot price is antitone along non-negative collateral sales. -/
theorem swapA_spotPrice_le_of_le {pool : CpmmPool} (h : pool.Valid) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (h12 : a₁ ≤ a₂) :
    (pool.swapA a₂).spotPrice ≤ (pool.swapA a₁).spotPrice := by
  have ha : 0 ≤ a₂ - a₁ := sub_nonneg.mpr h12
  have hsub : pool.swapA a₂ = (pool.swapA a₁).swapA (a₂ - a₁) := by
    rw [swapA_add h ha₁]
    ring_nf
  rw [hsub]
  exact swapA_spotPrice_le (swapA_valid h ha₁) ha

/-- Debt-asset cost required to purchase `Δ` units of collateral out of the pool. -/
@[expose] noncomputable def buyInCostA (pool : CpmmPool) (Δ : ℝ) : ℝ :=
  pool.B * Δ / ((1 - pool.γ) * (pool.A - Δ))

/-- Unfolding lemma for `CpmmPool.buyInCostA`. -/
theorem buyInCostA_def (pool : CpmmPool) (Δ : ℝ) :
    pool.buyInCostA Δ = pool.B * Δ / ((1 - pool.γ) * (pool.A - Δ)) :=
  rfl

@[simp]
theorem buyInCostA_zero (pool : CpmmPool) : pool.buyInCostA 0 = 0 := by
  simp [buyInCostA_def]

/-- Buying a feasible quantity `0 ≤ Δ < A` of collateral requires non-negative debt payment. -/
theorem buyInCostA_nonneg {pool : CpmmPool} (h : pool.Valid) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔA : Δ < pool.A) : 0 ≤ pool.buyInCostA Δ := by
  rw [buyInCostA_def]
  have hB : 0 < pool.B := h.B_pos
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hrem : 0 < pool.A - Δ := sub_pos.mpr hΔA
  positivity

/-- Buying a strictly positive feasible quantity `0 < Δ < A` requires strictly positive payment. -/
theorem buyInCostA_pos {pool : CpmmPool} (h : pool.Valid) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔA : Δ < pool.A) : 0 < pool.buyInCostA Δ := by
  rw [buyInCostA_def]
  have hB : 0 < pool.B := h.B_pos
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hrem : 0 < pool.A - Δ := sub_pos.mpr hΔA
  positivity

/-- Adding `(1 - γ) * buyInCostA Δ` to `B` and removing `Δ` from `A` preserves `A * B`. -/
theorem buyInCostA_invariant (pool : CpmmPool) {Δ : ℝ}
    (hγ : pool.γ ≠ 1) (hΔ : Δ ≠ pool.A) :
    (pool.A - Δ) * (pool.B + pool.buyInCostA Δ * (1 - pool.γ)) = pool.A * pool.B := by
  have hret : 1 - pool.γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hrem : pool.A - Δ ≠ 0 := sub_ne_zero.mpr hΔ.symm
  rw [buyInCostA_def]
  field_simp [hret, hrem]
  ring

/-- Exact closed-form expression for the profit/loss of selling `Δ` and immediately buying `Δ`
back from the post-swap pool. -/
theorem roundtrip_loss_eq (pool : CpmmPool) (Δ : ℝ)
    (hγ : pool.γ ≠ 1) (hden : pool.A + Δ * (1 - pool.γ) ≠ 0)
    (hrem : (pool.swapA Δ).A - Δ ≠ 0) :
    pool.swapOutA Δ - (pool.swapA Δ).buyInCostA Δ =
      -(pool.B * Δ * pool.γ * ((2 - pool.γ) * pool.A + (1 - pool.γ) ^ 2 * Δ)) /
        ((1 - pool.γ) * (pool.A + Δ * (1 - pool.γ)) * ((pool.swapA Δ).A - Δ)) := by
  have hret : 1 - pool.γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hrem' : pool.A + Δ * (1 - pool.γ) - Δ ≠ 0 := by simpa [swapA_A] using hrem
  rw [swapOutA_def, buyInCostA_def, swapA_A, swapA_B, swapA_γ]
  field_simp [hret, hden, hrem']
  ring

/-- With zero fee (`γ = 0`), a sell-then-buy roundtrip breaks even whenever the initial and
intermediate pool collateral reserves are nonzero (`A ≠ 0` and `A + Δ ≠ 0`). -/
theorem roundtrip_loss_eq_zero_of_fee_zero (pool : CpmmPool) (Δ : ℝ)
    (hγ : pool.γ = 0) (hA : pool.A ≠ 0) (hden : pool.A + Δ ≠ 0) :
    pool.swapOutA Δ - (pool.swapA Δ).buyInCostA Δ = 0 := by
  rw [swapOutA_def, buyInCostA_def, swapA_A, swapA_B, swapA_γ, hγ]
  simp only [sub_zero, mul_one, one_mul, add_sub_cancel_right]
  field_simp [hA, hden]
  ring

/-- Selling `Δ ≥ 0` and immediately repurchasing `Δ` yields non-positive net profit. -/
theorem roundtrip_loss_le {pool : CpmmPool} (h : pool.Valid) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hfeas : Δ < (pool.swapA Δ).A) :
    pool.swapOutA Δ - (pool.swapA Δ).buyInCostA Δ ≤ 0 := by
  have hden : 0 < pool.A + Δ * (1 - pool.γ) := h.add_mul_one_sub_γ_pos hΔ
  have hrem : 0 < (pool.swapA Δ).A - Δ := sub_pos.mpr hfeas
  rw [roundtrip_loss_eq pool Δ h.γ_lt_one.ne hden.ne' hrem.ne']
  have hA : 0 < pool.A := h.A_pos
  have hB : 0 < pool.B := h.B_pos
  have hγ : 0 ≤ pool.γ := h.γ_nonneg
  have h2γ : 0 < 2 - pool.γ := by linarith [h.γ_lt_one]
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hnum : 0 ≤ pool.B * Δ * pool.γ * ((2 - pool.γ) * pool.A + (1 - pool.γ) ^ 2 * Δ) := by
    positivity
  have hden_pos : 0 < (1 - pool.γ) * (pool.A + Δ * (1 - pool.γ)) * ((pool.swapA Δ).A - Δ) := by
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden_pos.le

/-- With positive fee `γ > 0`, any positive roundtrip `Δ > 0` incurs a strict loss. -/
theorem roundtrip_loss_lt {pool : CpmmPool} (h : pool.Valid) (hγ : 0 < pool.γ) {Δ : ℝ}
    (hΔ : 0 < Δ) (hfeas : Δ < (pool.swapA Δ).A) :
    pool.swapOutA Δ - (pool.swapA Δ).buyInCostA Δ < 0 := by
  have hden : 0 < pool.A + Δ * (1 - pool.γ) := h.add_mul_one_sub_γ_pos hΔ.le
  have hrem : 0 < (pool.swapA Δ).A - Δ := sub_pos.mpr hfeas
  rw [roundtrip_loss_eq pool Δ h.γ_lt_one.ne hden.ne' hrem.ne']
  have hA : 0 < pool.A := h.A_pos
  have hB : 0 < pool.B := h.B_pos
  have h2γ : 0 < 2 - pool.γ := by linarith [h.γ_lt_one]
  have hret : 0 < 1 - pool.γ := h.one_sub_γ_pos
  have hnum : 0 < pool.B * Δ * pool.γ * ((2 - pool.γ) * pool.A + (1 - pool.γ) ^ 2 * Δ) := by
    positivity
  have hden_pos : 0 < (1 - pool.γ) * (pool.A + Δ * (1 - pool.γ)) * ((pool.swapA Δ).A - Δ) := by
    positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden_pos

/-- Intermediate CPMM pool `(A₁(Δ), B₁(Δ))` after frontrunning sale of `Δ` collateral. -/
@[expose] noncomputable def sandwichMid (pool : CpmmPool) (Δ : ℝ) : CpmmPool :=
  pool.swapA Δ

/-- Unfolding lemma for `CpmmPool.sandwichMid`. -/
theorem sandwichMid_def (pool : CpmmPool) (Δ : ℝ) : pool.sandwichMid Δ = pool.swapA Δ :=
  rfl

@[simp]
theorem sandwichMid_A (pool : CpmmPool) (Δ : ℝ) :
    (pool.sandwichMid Δ).A = pool.A + Δ * (1 - pool.γ) :=
  rfl

@[simp]
theorem sandwichMid_B (pool : CpmmPool) (Δ : ℝ) :
    (pool.sandwichMid Δ).B = pool.A * pool.B / (pool.A + Δ * (1 - pool.γ)) :=
  rfl

@[simp]
theorem sandwichMid_γ (pool : CpmmPool) (Δ : ℝ) : (pool.sandwichMid Δ).γ = pool.γ :=
  rfl

@[simp]
theorem sandwichMid_zero (pool : CpmmPool) (hA : pool.A ≠ 0) : pool.sandwichMid 0 = pool :=
  swapA_zero pool hA

/-- Frontrunning preserves pool validity for `Δ ≥ 0`. -/
theorem sandwichMid_valid {pool : CpmmPool} (h : pool.Valid) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (pool.sandwichMid Δ).Valid :=
  swapA_valid h hΔ

/-- Frontrunning preserves the constant-product invariant. -/
theorem sandwichMid_invariant (pool : CpmmPool) {Δ : ℝ}
    (hden : pool.A + Δ * (1 - pool.γ) ≠ 0) :
    (pool.sandwichMid Δ).invariant = pool.invariant :=
  swapA_invariant pool hden

/-- Post-liquidation CPMM pool `(A₂(Δ, x), B₂(Δ, x))` after frontrunning `Δ` and liquidating
`x` base collateral units (transferred with bonus `(1 + ℓ)`). -/
@[expose] noncomputable def sandwichPost (pool : CpmmPool) (Δ x ℓ : ℝ) : CpmmPool :=
  (pool.swapA Δ).swapA (x * (1 + ℓ))

/-- Unfolding lemma for `CpmmPool.sandwichPost`. -/
theorem sandwichPost_def (pool : CpmmPool) (Δ x ℓ : ℝ) :
    pool.sandwichPost Δ x ℓ = (pool.swapA Δ).swapA (x * (1 + ℓ)) :=
  rfl

@[simp]
theorem sandwichPost_A (pool : CpmmPool) (Δ x ℓ : ℝ) :
    (pool.sandwichPost Δ x ℓ).A = (pool.sandwichMid Δ).A + x * (1 + ℓ) * (1 - pool.γ) :=
  rfl

/-- Expanded formula for `A₂(Δ, x)` in terms of the initial pool reserves. -/
theorem sandwichPost_A_eq (pool : CpmmPool) (Δ x ℓ : ℝ) :
    (pool.sandwichPost Δ x ℓ).A =
      pool.A + Δ * (1 - pool.γ) + x * (1 + ℓ) * (1 - pool.γ) :=
  rfl

@[simp]
theorem sandwichPost_B (pool : CpmmPool) (Δ x ℓ : ℝ) :
    (pool.sandwichPost Δ x ℓ).B =
      (pool.sandwichMid Δ).A * (pool.sandwichMid Δ).B /
        ((pool.sandwichMid Δ).A + x * (1 + ℓ) * (1 - pool.γ)) :=
  rfl

@[simp]
theorem sandwichPost_γ (pool : CpmmPool) (Δ x ℓ : ℝ) :
    (pool.sandwichPost Δ x ℓ).γ = pool.γ :=
  rfl

/-- Expanded formula for `B₂(Δ, x)` in terms of the initial pool reserves. -/
theorem sandwichPost_B_eq (pool : CpmmPool) (Δ x ℓ : ℝ)
    (hden : pool.A + Δ * (1 - pool.γ) ≠ 0) :
    (pool.sandwichPost Δ x ℓ).B =
      pool.A * pool.B / (pool.A + Δ * (1 - pool.γ) + x * (1 + ℓ) * (1 - pool.γ)) := by
  rw [sandwichPost_def, swapA_add_of_ne_zero pool (x * (1 + ℓ)) hden, swapA_B]
  ring_nf

/-- Two-step sandwich transition collapses to a single combined swap of `Δ + x * (1 + ℓ)`. -/
theorem sandwichPost_eq_swapA_add {pool : CpmmPool} (h : pool.Valid) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (x ℓ : ℝ) :
    pool.sandwichPost Δ x ℓ = pool.swapA (Δ + x * (1 + ℓ)) :=
  swapA_add h hΔ (x * (1 + ℓ))

/-- Non-negative frontrunning and liquidation preserve pool validity. -/
theorem sandwichPost_valid {pool : CpmmPool} (h : pool.Valid) {Δ x ℓ : ℝ}
    (hΔ : 0 ≤ Δ) (hx : 0 ≤ x) (hℓ : -1 ≤ ℓ) :
    (pool.sandwichPost Δ x ℓ).Valid := by
  have h1ℓ : 0 ≤ 1 + ℓ := by linarith
  exact swapA_valid (swapA_valid h hΔ) (mul_nonneg hx h1ℓ)

/-- Two-step sandwich transition preserves the constant-product invariant. -/
theorem sandwichPost_invariant (pool : CpmmPool) (Δ x ℓ : ℝ)
    (h₁ : pool.A + Δ * (1 - pool.γ) ≠ 0)
    (h₂ : pool.A + Δ * (1 - pool.γ) + x * (1 + ℓ) * (1 - pool.γ) ≠ 0) :
    (pool.sandwichPost Δ x ℓ).invariant = pool.invariant := by
  rw [sandwichPost_def, swapA_add_of_ne_zero pool (x * (1 + ℓ)) h₁]
  apply swapA_invariant
  convert h₂ using 1
  ring

end CpmmPool

end Papers.arxiv_2602_12104
