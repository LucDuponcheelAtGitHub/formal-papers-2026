module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Momentum and Hybrid Recurrence Estimates

This file establishes the characteristic-root algebra, two-step momentum recurrence bounds,
hybrid switching recurrence bounds, and asymptotic geometric rate estimates used in the
convergence analysis of average block nonlinear Kaczmarz methods with adaptive momentum.

## Main declarations

* `NonlinearKaczmarz.momentumRate`: positive characteristic root
  `q = (a₁ + √(a₁² + 4a₂)) / 2` of `x² - a₁ x - a₂ = 0`.
* `NonlinearKaczmarz.momentumAux`: auxiliary shift `ξ = q - a₁`.
* `NonlinearKaczmarz.caseTwoCount`: count of fallback (case-two) steps in `{1, ..., k}`.
* `NonlinearKaczmarz.hybridBoundFactor`: hybrid geometric prefactor `q^(k - t) * r^t * (1 + ξ)`.
* `NonlinearKaczmarz.two_step_recurrence_potential_bound_upto`,
  `NonlinearKaczmarz.two_step_recurrence_bound_upto`,
  `NonlinearKaczmarz.two_step_recurrence_bound`: finite-horizon and global two-step
  momentum recurrence estimates.
* `NonlinearKaczmarz.hybrid_recurrence_potential_bound_upto`,
  `NonlinearKaczmarz.hybrid_recurrence_bound_upto`,
  `NonlinearKaczmarz.hybrid_recurrence_bound`: finite-horizon and global hybrid switching
  recurrence estimates.
* `NonlinearKaczmarz.hybridBoundFactor_tendsto_zero`,
  `NonlinearKaczmarz.eventually_hybridBoundFactor_le`,
  `NonlinearKaczmarz.pow_sub_mul_pow_le_sqrt_pow`,
  `NonlinearKaczmarz.pow_sub_mul_pow_le_right_pow`,
  `NonlinearKaczmarz.sqrt_mul_lt_of_lt_sq`,
  `NonlinearKaczmarz.tendsto_hybridBoundFactor_rpow_inv`: asymptotic decay and per-iteration
  geometric rate estimates for the hybrid factor.

## Source correspondence

Formalizes `Lemma 3.7` (`ex_article.tex:523–528`), `Lemma 3.10` (`ex_article.tex:748–762`),
and the asymptotic rate bounds in part (iii) of `Theorem 3.12` (`ex_article.tex:879–888`)
from `arXiv:2603.26381v1`.
-/

public section

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### Definitions and Basic API -/

/-- Characteristic contraction root `q = (a₁ + √(a₁² + 4a₂)) / 2` associated with the two-step
linear recurrence `E_{k+1} ≤ a₁ E_k + a₂ E_{k-1}`. -/
noncomputable def momentumRate (a₁ a₂ : ℝ) : ℝ :=
  (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₂)) / 2

theorem momentumRate_def (a₁ a₂ : ℝ) :
    momentumRate a₁ a₂ = (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₂)) / 2 := by rfl

/-- Auxiliary shift `ξ = q - a₁` pairing with `momentumRate a₁ a₂` in the Lyapunov potential
`E_{k+1} + ξ E_k`. -/
noncomputable def momentumAux (a₁ a₂ : ℝ) : ℝ :=
  momentumRate a₁ a₂ - a₁

theorem momentumAux_def (a₁ a₂ : ℝ) :
    momentumAux a₁ a₂ = momentumRate a₁ a₂ - a₁ := by rfl

/-- Number of step indices `j ∈ {1, ..., k}` at which the fallback condition `isCaseTwo j` holds. -/
noncomputable def caseTwoCount (isCaseTwo : ℕ → Prop) (k : ℕ) : ℕ :=
  ({j : ℕ | 1 ≤ j ∧ j ≤ k ∧ isCaseTwo j}).ncard

theorem caseTwoCount_def (isCaseTwo : ℕ → Prop) (k : ℕ) :
    caseTwoCount isCaseTwo k = ({j : ℕ | 1 ≤ j ∧ j ≤ k ∧ isCaseTwo j}).ncard := by rfl

/-- Hybrid geometric bound factor `q^(k - t) * r^t * (1 + ξ)` for `k` total steps with `t`
fallback steps. -/
noncomputable def hybridBoundFactor (q r ξ : ℝ) (k t : ℕ) : ℝ :=
  q ^ (k - t) * r ^ t * (1 + ξ)

theorem hybridBoundFactor_def (q r ξ : ℝ) (k t : ℕ) :
    hybridBoundFactor q r ξ k t = q ^ (k - t) * r ^ t * (1 + ξ) := by rfl

@[simp]
theorem hybridBoundFactor_zero_right (q r ξ : ℝ) (k : ℕ) :
    hybridBoundFactor q r ξ k 0 = q ^ k * (1 + ξ) := by
  rw [hybridBoundFactor_def, Nat.sub_zero, pow_zero, mul_one]

@[simp]
theorem hybridBoundFactor_self (q r ξ : ℝ) (k : ℕ) :
    hybridBoundFactor q r ξ k k = r ^ k * (1 + ξ) := by
  rw [hybridBoundFactor_def, Nat.sub_self, pow_zero, one_mul]

/-- The hybrid bound factor `q^(k - t) * r^t * (1 + ξ)` is nonnegative whenever `q, r, ξ ≥ 0`. -/
theorem hybridBoundFactor_nonneg {q r ξ : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hξ : 0 ≤ ξ) (k t : ℕ) :
    0 ≤ hybridBoundFactor q r ξ k t := by
  rw [hybridBoundFactor_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg hq _) (pow_nonneg hr _)) (by linarith)

@[simp]
theorem caseTwoCount_zero (isCaseTwo : ℕ → Prop) :
    caseTwoCount isCaseTwo 0 = 0 := by
  rw [caseTwoCount_def]
  have hEmpty : {j : ℕ | 1 ≤ j ∧ j ≤ 0 ∧ isCaseTwo j} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hEmpty, Set.ncard_empty]

/-- For a decidable predicate `isCaseTwo`, `caseTwoCount isCaseTwo k` equals the cardinality of
the filtered interval `(Finset.Icc 1 k).filter isCaseTwo`. -/
theorem caseTwoCount_eq_card_filter (isCaseTwo : ℕ → Prop) [DecidablePred isCaseTwo] (k : ℕ) :
    caseTwoCount isCaseTwo k = ((Finset.Icc 1 k).filter isCaseTwo).card := by
  rw [caseTwoCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp [and_assoc]

/-- Stepping `caseTwoCount` from `k` to `k + 1` increments the count by `1` when `isCaseTwo (k + 1)`
holds. -/
theorem caseTwoCount_succ_of_pos {isCaseTwo : ℕ → Prop} {k : ℕ} (h : isCaseTwo (k + 1)) :
    caseTwoCount isCaseTwo (k + 1) = caseTwoCount isCaseTwo k + 1 := by
  rw [caseTwoCount_def, caseTwoCount_def]
  have hFin : ({j : ℕ | 1 ≤ j ∧ j ≤ k ∧ isCaseTwo j}).Finite :=
    (Set.finite_Icc 1 k).subset fun j hj ↦ ⟨hj.1, hj.2.1⟩
  have hNotMem : k + 1 ∉ {j : ℕ | 1 ≤ j ∧ j ≤ k ∧ isCaseTwo j} := by
    simp only [Set.mem_ofPred_eq]
    omega
  have hSet : {j : ℕ | 1 ≤ j ∧ j ≤ k + 1 ∧ isCaseTwo j} =
      insert (k + 1) {j : ℕ | 1 ≤ j ∧ j ≤ k ∧ isCaseTwo j} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hj1, hjk, hjc⟩
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hj1, Nat.lt_succ_iff.mp hlt, hjc⟩
    · rintro (rfl | ⟨hj1, hjk, hjc⟩)
      · exact ⟨Nat.succ_pos k, le_rfl, h⟩
      · exact ⟨hj1, Nat.le_succ_of_le hjk, hjc⟩
  rw [hSet, Set.ncard_insert_of_notMem hNotMem hFin]

/-- Stepping `caseTwoCount` from `k` to `k + 1` leaves the count unchanged when
`¬ isCaseTwo (k + 1)`. -/
theorem caseTwoCount_succ_of_neg {isCaseTwo : ℕ → Prop} {k : ℕ} (h : ¬ isCaseTwo (k + 1)) :
    caseTwoCount isCaseTwo (k + 1) = caseTwoCount isCaseTwo k := by
  rw [caseTwoCount_def, caseTwoCount_def]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hj1, hjk, hjc⟩
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact absurd hjc h
    · exact ⟨hj1, Nat.lt_succ_iff.mp hlt, hjc⟩
  · rintro ⟨hj1, hjk, hjc⟩
    exact ⟨hj1, Nat.le_succ_of_le hjk, hjc⟩

/-- The count of fallback steps in `{1, ..., k}` is at most `k`. -/
theorem caseTwoCount_le (isCaseTwo : ℕ → Prop) (k : ℕ) :
    caseTwoCount isCaseTwo k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : isCaseTwo (k + 1)
    · rw [caseTwoCount_succ_of_pos h]
      exact Nat.succ_le_succ ih
    · rw [caseTwoCount_succ_of_neg h]
      exact Nat.le_succ_of_le ih

/-! ### Algebraic Properties of `momentumRate` and `momentumAux` -/

/-- The auxiliary shift `momentumAux a₁ a₂` is nonnegative whenever `a₂ ≥ 0`. -/
theorem momentumAux_nonneg {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    0 ≤ momentumAux a₁ a₂ := by
  rw [momentumAux_def, momentumRate_def]
  have hle : a₁ ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) :=
    Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- The characteristic root `momentumRate a₁ a₂` is nonnegative whenever `a₂ ≥ 0`. -/
theorem momentumRate_nonneg {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    0 ≤ momentumRate a₁ a₂ := by
  rw [momentumRate_def]
  have hle : -a₁ ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- The characteristic root `momentumRate a₁ a₂` is strictly positive whenever `a₂ ≥ 0` and at
least one of `a₁, a₂` is strictly positive. -/
theorem momentumRate_pos {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) (hpos : 0 < a₁ ∨ 0 < a₂) :
    0 < momentumRate a₁ a₂ := by
  rw [momentumRate_def]
  rcases hpos with ha₁ | ha₂pos
  · have hle : a₁ ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith
  · have hlt : Real.sqrt (a₁ ^ 2) < Real.sqrt (a₁ ^ 2 + 4 * a₂) :=
      Real.sqrt_lt_sqrt (sq_nonneg a₁) (by linarith)
    have habs : -a₁ ≤ Real.sqrt (a₁ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]
      exact neg_le_abs a₁
    linarith

/-- Product identity `q * ξ = a₂` for `q = momentumRate a₁ a₂` and `ξ = momentumAux a₁ a₂`
when `a₂ ≥ 0`. -/
theorem momentumRate_mul_momentumAux {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    momentumRate a₁ a₂ * momentumAux a₁ a₂ = a₂ := by
  rw [momentumAux_def, momentumRate_def]
  have hsq : Real.sqrt (a₁ ^ 2 + 4 * a₂) ^ 2 = a₁ ^ 2 + 4 * a₂ :=
    Real.sq_sqrt (by nlinarith)
  nlinarith

/-- Characteristic quadratic equation `q² = a₁ * q + a₂` for `q = momentumRate a₁ a₂` when
`a₂ ≥ 0`. -/
theorem momentumRate_sq {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    momentumRate a₁ a₂ ^ 2 = a₁ * momentumRate a₁ a₂ + a₂ := by
  have hmul := momentumRate_mul_momentumAux (a₁ := a₁) ha₂
  rw [momentumAux_def] at hmul
  linarith

/-- When `a₂ ≥ 0` and `a₁ + a₂ < 1`, the characteristic root `q = momentumRate a₁ a₂` satisfies
`a₁ + a₂ ≤ q`. -/
theorem add_le_momentumRate {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ < 1) :
    a₁ + a₂ ≤ momentumRate a₁ a₂ := by
  rw [momentumRate_def]
  have hle : a₁ + 2 * a₂ ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- When `a₂ ≥ 0` and `a₁ + a₂ < 1`, the characteristic root `momentumRate a₁ a₂` is strictly
less than `1`. -/
theorem momentumRate_lt_one {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ < 1) :
    momentumRate a₁ a₂ < 1 := by
  rw [momentumRate_def]
  have hsq : Real.sqrt (a₁ ^ 2 + 4 * a₂) ^ 2 = a₁ ^ 2 + 4 * a₂ :=
    Real.sq_sqrt (by nlinarith)
  have hnn : 0 ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) := Real.sqrt_nonneg _
  nlinarith

/-- Under `a₂ ≥ 0`, `a₁ + a₂ < 1`, and `0 < a₁ ∨ 0 < a₂`, equality `momentumRate a₁ a₂ = a₁ + a₂`
holds if and only if `a₂ = 0`. -/
theorem momentumRate_eq_add_iff {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ < 1)
    (hpos : 0 < a₁ ∨ 0 < a₂) :
    momentumRate a₁ a₂ = a₁ + a₂ ↔ a₂ = 0 := by
  constructor
  · intro heq
    have hsq := momentumRate_sq (a₁ := a₁) ha₂
    rw [heq] at hsq
    have hfac : a₂ * (a₁ + a₂ - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with ha₂0 | hzero
    · exact ha₂0
    · linarith
  · intro ha₂0
    subst ha₂0
    have ha₁ : 0 < a₁ := hpos.resolve_right (lt_irrefl 0)
    rw [momentumRate_def]
    simp only [mul_zero, add_zero, Real.sqrt_sq ha₁.le]
    ring

/-- Upper bound criterion for `momentumRate`: if `a₂ ≥ 0`, `r > 0`, and `a₁ * r + a₂ < r²`,
then `momentumRate a₁ a₂ < r`. -/
theorem momentumRate_lt_of_quadratic {a₁ a₂ r : ℝ} (ha₂ : 0 ≤ a₂) (hr : 0 < r)
    (hquad : a₁ * r + a₂ < r ^ 2) :
    momentumRate a₁ a₂ < r := by
  rw [momentumRate_def]
  have hsq : Real.sqrt (a₁ ^ 2 + 4 * a₂) ^ 2 = a₁ ^ 2 + 4 * a₂ :=
    Real.sq_sqrt (by nlinarith)
  have hnn : 0 ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) := Real.sqrt_nonneg _
  have ha₁r : a₁ < r := by nlinarith
  nlinarith

/-- Upper bound criterion for `momentumAux`: if `a₂ ≥ 0`, `s > 0`, `s + a₁ > 0`, and
`a₂ < s * (s + a₁)`, then `momentumAux a₁ a₂ < s`. -/
theorem momentumAux_lt_of_quadratic {a₁ a₂ s : ℝ} (ha₂ : 0 ≤ a₂) (hs : 0 < s)
    (hsa : 0 < s + a₁) (hquad : a₂ < s * (s + a₁)) :
    momentumAux a₁ a₂ < s := by
  rw [momentumAux_def, momentumRate_def]
  have hsq : Real.sqrt (a₁ ^ 2 + 4 * a₂) ^ 2 = a₁ ^ 2 + 4 * a₂ :=
    Real.sq_sqrt (by nlinarith)
  have hnn : 0 ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) := Real.sqrt_nonneg _
  have hpos : 0 < 2 * s + a₁ := by linarith
  nlinarith

/-- When `a₁ ≥ 0` and `a₂ ≥ 0`, the shift `momentumAux a₁ a₂` is at most `√a₂`. -/
theorem momentumAux_le_sqrt {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    momentumAux a₁ a₂ ≤ Real.sqrt a₂ := by
  rw [momentumAux_def, momentumRate_def]
  have hsq : Real.sqrt (a₁ ^ 2 + 4 * a₂) ^ 2 = a₁ ^ 2 + 4 * a₂ :=
    Real.sq_sqrt (by nlinarith)
  have hsq₂ : Real.sqrt a₂ ^ 2 = a₂ := Real.sq_sqrt ha₂
  have hnn₁ : 0 ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) := Real.sqrt_nonneg _
  have hnn₂ : 0 ≤ Real.sqrt a₂ := Real.sqrt_nonneg _
  nlinarith

/-- Identity `q * (1 + ξ) = q + a₂` for `q = momentumRate a₁ a₂` and `ξ = momentumAux a₁ a₂`
when `a₂ ≥ 0`. -/
theorem momentumRate_mul_one_add_momentumAux {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    momentumRate a₁ a₂ * (1 + momentumAux a₁ a₂) = momentumRate a₁ a₂ + a₂ := by
  rw [mul_add, mul_one, momentumRate_mul_momentumAux ha₂]

/-! ### Two-Step Momentum Recurrence Estimates -/

/-- Finite-horizon Lyapunov potential bound for the two-step recurrence
`E_{j+1} ≤ a₁ E_j + a₂ E_{j-1}` up to step `N`. -/
theorem two_step_recurrence_potential_bound_upto {E : ℕ → ℝ} {a₁ a₂ : ℝ} {N : ℕ}
    (hE1 : E 1 ≤ E 0) (ha₂ : 0 ≤ a₂)
    (hrec : ∀ j, 1 ≤ j → j ≤ N → E (j + 1) ≤ a₁ * E j + a₂ * E (j - 1)) :
    ∀ k ≤ N, E (k + 1) + momentumAux a₁ a₂ * E k ≤
      momentumRate a₁ a₂ ^ k * (1 + momentumAux a₁ a₂) * E 0 := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_zero, one_mul]
    linarith
  | succ k ih =>
    have hstep := hrec (k + 1) (Nat.succ_pos k) hk
    simp only [Nat.add_sub_cancel] at hstep
    have hq_nn : 0 ≤ momentumRate a₁ a₂ := momentumRate_nonneg ha₂
    have hmul : momentumRate a₁ a₂ * momentumAux a₁ a₂ = a₂ :=
      momentumRate_mul_momentumAux ha₂
    have hdef : momentumAux a₁ a₂ = momentumRate a₁ a₂ - a₁ := momentumAux_def a₁ a₂
    have hid : a₁ * E (k + 1) + a₂ * E k + momentumAux a₁ a₂ * E (k + 1) =
        momentumRate a₁ a₂ * (E (k + 1) + momentumAux a₁ a₂ * E k) := by
      rw [mul_add, ← mul_assoc, hmul, hdef]
      ring
    have hpot : E (k + 1 + 1) + momentumAux a₁ a₂ * E (k + 1) ≤
        momentumRate a₁ a₂ * (E (k + 1) + momentumAux a₁ a₂ * E k) := by
      linarith
    have hih := ih (Nat.le_of_succ_le hk)
    calc
      E (k + 1 + 1) + momentumAux a₁ a₂ * E (k + 1)
        ≤ momentumRate a₁ a₂ * (E (k + 1) + momentumAux a₁ a₂ * E k) := hpot
      _ ≤ momentumRate a₁ a₂ * (momentumRate a₁ a₂ ^ k * (1 + momentumAux a₁ a₂) * E 0) :=
          mul_le_mul_of_nonneg_left hih hq_nn
      _ = momentumRate a₁ a₂ ^ (k + 1) * (1 + momentumAux a₁ a₂) * E 0 := by ring

/-- Finite-horizon two-step momentum recurrence estimate: if `E` is nonnegative on `{0, ..., N+1}`
with `E 1 ≤ E 0` and satisfies `E (j + 1) ≤ a₁ * E j + a₂ * E (j - 1)` for `1 ≤ j ≤ N`, then
`E (k + 1) ≤ momentumRate a₁ a₂ ^ k * (1 + momentumAux a₁ a₂) * E 0` for all `k ≤ N`. -/
theorem two_step_recurrence_bound_upto {E : ℕ → ℝ} {a₁ a₂ : ℝ} {N : ℕ}
    (hE1 : E 1 ≤ E 0) (hEnn : ∀ j ≤ N + 1, 0 ≤ E j) (ha₂ : 0 ≤ a₂)
    (hrec : ∀ j, 1 ≤ j → j ≤ N → E (j + 1) ≤ a₁ * E j + a₂ * E (j - 1)) :
    ∀ k ≤ N, E (k + 1) ≤ momentumRate a₁ a₂ ^ k * (1 + momentumAux a₁ a₂) * E 0 := by
  intro k hk
  have hpot := two_step_recurrence_potential_bound_upto hE1 ha₂ hrec k hk
  have hξ : 0 ≤ momentumAux a₁ a₂ := momentumAux_nonneg ha₂
  have hEk : 0 ≤ E k := hEnn k (Nat.le_succ_of_le hk)
  nlinarith

/-- Global two-step momentum recurrence estimate: if `E` is a nonnegative real sequence with
`E 1 = E 0` satisfying `E (k + 1) ≤ a₁ * E k + a₂ * E (k - 1)` for all `k ≥ 1`, where `a₂ ≥ 0`,
`a₁ + a₂ < 1`, and `0 < a₁ ∨ 0 < a₂`, then `E (k + 1) ≤ q^k (1 + ξ) E 0` for all `k ≥ 1`,
`a₁ + a₂ ≤ q < 1`, and `q = a₁ + a₂ ↔ a₂ = 0`. -/
theorem two_step_recurrence_bound {E : ℕ → ℝ} {a₁ a₂ : ℝ}
    (hE1 : E 1 = E 0) (hEnn : ∀ k, 0 ≤ E k) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ < 1) (hpos : 0 < a₁ ∨ 0 < a₂)
    (hrec : ∀ k, 1 ≤ k → E (k + 1) ≤ a₁ * E k + a₂ * E (k - 1)) :
    (∀ k, 1 ≤ k → E (k + 1) ≤ momentumRate a₁ a₂ ^ k * (1 + momentumAux a₁ a₂) * E 0) ∧
      a₁ + a₂ ≤ momentumRate a₁ a₂ ∧ momentumRate a₁ a₂ < 1 ∧
      (momentumRate a₁ a₂ = a₁ + a₂ ↔ a₂ = 0) := by
  refine ⟨?_, add_le_momentumRate ha₂ hsum, momentumRate_lt_one ha₂ hsum,
    momentumRate_eq_add_iff ha₂ hsum hpos⟩
  intro k _
  exact two_step_recurrence_bound_upto hE1.le (fun j _ ↦ hEnn j) ha₂
    (fun j hj _ ↦ hrec j hj) k le_rfl

/-! ### Hybrid Switching Recurrence Estimates -/

/-- Finite-horizon Lyapunov potential bound for the hybrid switching recurrence combining
two-step momentum steps (`¬ isCaseTwo j`) and one-step contraction fallbacks (`isCaseTwo j`). -/
theorem hybrid_recurrence_potential_bound_upto {E : ℕ → ℝ} {a₁ a₂ a₃ : ℝ} {N : ℕ}
    (isCaseTwo : ℕ → Prop)
    (hE1 : E 1 ≤ E 0) (hEnn : ∀ j ≤ N + 1, 0 ≤ E j) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hrec : ∀ j, 1 ≤ j → j ≤ N →
      (isCaseTwo j → E (j + 1) ≤ a₃ * E j) ∧
      (¬ isCaseTwo j → E (j + 1) ≤ a₁ * E j + a₂ * E (j - 1))) :
    ∀ k ≤ N, E (k + 1) + momentumAux a₁ a₂ * E k ≤
      hybridBoundFactor (momentumRate a₁ a₂) (a₃ + momentumAux a₁ a₂) (momentumAux a₁ a₂)
        k (caseTwoCount isCaseTwo k) * E 0 := by
  intro k hk
  induction k with
  | zero =>
    rw [caseTwoCount_zero, hybridBoundFactor_def]
    simp only [Nat.zero_add, Nat.sub_zero, pow_zero, one_mul]
    linarith
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hk)
    have hξ : 0 ≤ momentumAux a₁ a₂ := momentumAux_nonneg ha₂
    have hq_nn : 0 ≤ momentumRate a₁ a₂ := momentumRate_nonneg ha₂
    have hstep := hrec (k + 1) (Nat.succ_pos k) hk
    by_cases hcase : isCaseTwo (k + 1)
    · have hfb := hstep.1 hcase
      have hEk : 0 ≤ E k := hEnn k (Nat.le_trans (Nat.le_succ k) (Nat.le_succ_of_le hk))
      have hnn_term : 0 ≤ (a₃ + momentumAux a₁ a₂) * momentumAux a₁ a₂ * E k :=
        mul_nonneg (mul_nonneg (by linarith) hξ) hEk
      have hid : a₃ * E (k + 1) + momentumAux a₁ a₂ * E (k + 1) +
          (a₃ + momentumAux a₁ a₂) * momentumAux a₁ a₂ * E k =
          (a₃ + momentumAux a₁ a₂) * (E (k + 1) + momentumAux a₁ a₂ * E k) := by ring
      have hpot : E (k + 1 + 1) + momentumAux a₁ a₂ * E (k + 1) ≤
          (a₃ + momentumAux a₁ a₂) * (E (k + 1) + momentumAux a₁ a₂ * E k) := by
        linarith
      rw [caseTwoCount_succ_of_pos hcase, hybridBoundFactor_def]
      rw [hybridBoundFactor_def] at hih
      have hsub : k + 1 - (caseTwoCount isCaseTwo k + 1) = k - caseTwoCount isCaseTwo k :=
        Nat.succ_sub_succ k (caseTwoCount isCaseTwo k)
      rw [hsub]
      calc
        E (k + 1 + 1) + momentumAux a₁ a₂ * E (k + 1)
          ≤ (a₃ + momentumAux a₁ a₂) * (E (k + 1) + momentumAux a₁ a₂ * E k) := hpot
        _ ≤ (a₃ + momentumAux a₁ a₂) *
            (momentumRate a₁ a₂ ^ (k - caseTwoCount isCaseTwo k) *
              (a₃ + momentumAux a₁ a₂) ^ caseTwoCount isCaseTwo k *
              (1 + momentumAux a₁ a₂) * E 0) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
        _ = momentumRate a₁ a₂ ^ (k - caseTwoCount isCaseTwo k) *
            (a₃ + momentumAux a₁ a₂) ^ (caseTwoCount isCaseTwo k + 1) *
            (1 + momentumAux a₁ a₂) * E 0 := by ring
    · have hmom := hstep.2 hcase
      simp only [Nat.add_sub_cancel] at hmom
      have hmul : momentumRate a₁ a₂ * momentumAux a₁ a₂ = a₂ :=
        momentumRate_mul_momentumAux ha₂
      have hdef : momentumAux a₁ a₂ = momentumRate a₁ a₂ - a₁ := momentumAux_def a₁ a₂
      have hid : a₁ * E (k + 1) + a₂ * E k + momentumAux a₁ a₂ * E (k + 1) =
          momentumRate a₁ a₂ * (E (k + 1) + momentumAux a₁ a₂ * E k) := by
        rw [mul_add, ← mul_assoc, hmul, hdef]
        ring
      have hpot : E (k + 1 + 1) + momentumAux a₁ a₂ * E (k + 1) ≤
          momentumRate a₁ a₂ * (E (k + 1) + momentumAux a₁ a₂ * E k) := by
        linarith
      rw [caseTwoCount_succ_of_neg hcase, hybridBoundFactor_def]
      rw [hybridBoundFactor_def] at hih
      have hsub : k + 1 - caseTwoCount isCaseTwo k = (k - caseTwoCount isCaseTwo k) + 1 :=
        Nat.succ_sub (caseTwoCount_le isCaseTwo k)
      rw [hsub]
      calc
        E (k + 1 + 1) + momentumAux a₁ a₂ * E (k + 1)
          ≤ momentumRate a₁ a₂ * (E (k + 1) + momentumAux a₁ a₂ * E k) := hpot
        _ ≤ momentumRate a₁ a₂ *
            (momentumRate a₁ a₂ ^ (k - caseTwoCount isCaseTwo k) *
              (a₃ + momentumAux a₁ a₂) ^ caseTwoCount isCaseTwo k *
              (1 + momentumAux a₁ a₂) * E 0) :=
            mul_le_mul_of_nonneg_left hih hq_nn
        _ = momentumRate a₁ a₂ ^ ((k - caseTwoCount isCaseTwo k) + 1) *
            (a₃ + momentumAux a₁ a₂) ^ caseTwoCount isCaseTwo k *
            (1 + momentumAux a₁ a₂) * E 0 := by ring

/-- Finite-horizon hybrid switching recurrence estimate: for every `k ≤ N`,
`E (k + 1) ≤ hybridBoundFactor q (a₃ + ξ) ξ k (caseTwoCount isCaseTwo k) * E 0`. -/
theorem hybrid_recurrence_bound_upto {E : ℕ → ℝ} {a₁ a₂ a₃ : ℝ} {N : ℕ}
    (isCaseTwo : ℕ → Prop)
    (hE1 : E 1 ≤ E 0) (hEnn : ∀ j ≤ N + 1, 0 ≤ E j) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hrec : ∀ j, 1 ≤ j → j ≤ N →
      (isCaseTwo j → E (j + 1) ≤ a₃ * E j) ∧
      (¬ isCaseTwo j → E (j + 1) ≤ a₁ * E j + a₂ * E (j - 1))) :
    ∀ k ≤ N, E (k + 1) ≤
      hybridBoundFactor (momentumRate a₁ a₂) (a₃ + momentumAux a₁ a₂) (momentumAux a₁ a₂)
        k (caseTwoCount isCaseTwo k) * E 0 := by
  intro k hk
  have hpot := hybrid_recurrence_potential_bound_upto isCaseTwo hE1 hEnn ha₂ ha₃ hrec k hk
  have hξ : 0 ≤ momentumAux a₁ a₂ := momentumAux_nonneg ha₂
  have hEk : 0 ≤ E k := hEnn k (Nat.le_succ_of_le hk)
  nlinarith

/-- Global hybrid switching recurrence estimate: if `E` is a nonnegative real sequence with
`E 1 = E 0` satisfying either `E (k + 1) ≤ a₃ * E k` (when `isCaseTwo k` holds) or
`E (k + 1) ≤ a₁ * E k + a₂ * E (k - 1)` (otherwise) for all `k ≥ 1`, where `a₂ ≥ 0`,
`a₁ + a₂ < 1`, `0 < a₁ ∨ 0 < a₂`, and `a₃ > 0`, then
`E (k + 1) ≤ hybridBoundFactor q (a₃ + ξ) ξ k (caseTwoCount isCaseTwo k) * E 0` for all `k ≥ 1`,
`a₁ + a₂ ≤ q < 1`, and `q = a₁ + a₂ ↔ a₂ = 0`. -/
theorem hybrid_recurrence_bound {E : ℕ → ℝ} {a₁ a₂ a₃ : ℝ}
    (isCaseTwo : ℕ → Prop)
    (hE1 : E 1 = E 0) (hEnn : ∀ k, 0 ≤ E k) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ < 1) (hpos : 0 < a₁ ∨ 0 < a₂) (ha₃ : 0 < a₃)
    (hrec : ∀ k, 1 ≤ k →
      (isCaseTwo k → E (k + 1) ≤ a₃ * E k) ∧
      (¬ isCaseTwo k → E (k + 1) ≤ a₁ * E k + a₂ * E (k - 1))) :
    (∀ k, 1 ≤ k → E (k + 1) ≤
        hybridBoundFactor (momentumRate a₁ a₂) (a₃ + momentumAux a₁ a₂) (momentumAux a₁ a₂)
          k (caseTwoCount isCaseTwo k) * E 0) ∧
      a₁ + a₂ ≤ momentumRate a₁ a₂ ∧ momentumRate a₁ a₂ < 1 ∧
      (momentumRate a₁ a₂ = a₁ + a₂ ↔ a₂ = 0) := by
  refine ⟨?_, add_le_momentumRate ha₂ hsum, momentumRate_lt_one ha₂ hsum,
    momentumRate_eq_add_iff ha₂ hsum hpos⟩
  intro k _
  exact hybrid_recurrence_bound_upto isCaseTwo hE1.le (fun j _ ↦ hEnn j) ha₂ ha₃.le
    (fun j hj _ ↦ hrec j hj) k le_rfl

/-! ### Asymptotic and Geometric Rate Bounds for `hybridBoundFactor` -/

/-- When both contraction rates `q, r ∈ [0, 1)` and `t k ≤ k`, the hybrid bound factor
`hybridBoundFactor q r ξ k (t k)` converges to `0` as `k → ∞`. -/
theorem hybridBoundFactor_tendsto_zero {q r ξ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hξ : 0 ≤ ξ)
    {t : ℕ → ℕ} (ht : ∀ k, t k ≤ k) :
    Filter.Tendsto (fun k ↦ hybridBoundFactor q r ξ k (t k)) Filter.atTop (nhds 0) := by
  set m : ℝ := max q r
  have hm0 : 0 ≤ m := le_max_of_le_left hq0
  have hm1 : m < 1 := max_lt hq1 hr1
  have htop : Filter.Tendsto (fun k : ℕ ↦ m ^ k * (1 + ξ)) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1).mul_const (1 + ξ)
  refine squeeze_zero (fun k ↦ hybridBoundFactor_nonneg hq0 hr0 hξ k (t k)) (fun k ↦ ?_) htop
  rw [hybridBoundFactor_def]
  have h1 : q ^ (k - t k) ≤ m ^ (k - t k) := pow_le_pow_left₀ hq0 (le_max_left q r) _
  have h2 : r ^ t k ≤ m ^ t k := pow_le_pow_left₀ hr0 (le_max_right q r) _
  have hprod : q ^ (k - t k) * r ^ t k ≤ m ^ k := by
    calc
      q ^ (k - t k) * r ^ t k
        ≤ m ^ (k - t k) * m ^ t k :=
          mul_le_mul h1 h2 (pow_nonneg hr0 _) (pow_nonneg hm0 _)
      _ = m ^ (k - t k + t k) := (pow_add m (k - t k) (t k)).symm
      _ = m ^ k := by rw [Nat.sub_add_cancel (ht k)]
  exact mul_le_mul_of_nonneg_right hprod (by linarith)

/-- When `q, r ∈ [0, 1)`, `ξ ≥ 0`, and `t k ≤ k`, the hybrid bound factor is eventually
bounded above by any positive constant `c`. -/
theorem eventually_hybridBoundFactor_le {q r ξ c : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hξ : 0 ≤ ξ)
    {t : ℕ → ℕ} (ht : ∀ k, t k ≤ k) (hc : 0 < c) :
    ∀ᶠ k in Filter.atTop, hybridBoundFactor q r ξ k (t k) ≤ c :=
  (hybridBoundFactor_tendsto_zero hq0 hq1 hr0 hr1 hξ ht).eventually (Iic_mem_nhds hc)

/-- Geometric-mean rate bound: for `0 ≤ q ≤ r` and `2 * t ≤ k`, the mixed power
`q^(k - t) * r^t` is bounded above by `(√(q * r))^k`. -/
theorem pow_sub_mul_pow_le_sqrt_pow {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    {k t : ℕ} (h2t : 2 * t ≤ k) :
    q ^ (k - t) * r ^ t ≤ (Real.sqrt (q * r)) ^ k := by
  have hr : 0 ≤ r := hq.trans hqr
  have hsq : (q ^ (k - t) * r ^ t) ^ 2 ≤ ((Real.sqrt (q * r)) ^ k) ^ 2 := by
    have h1 : (q ^ (k - t) * r ^ t) ^ 2 = q ^ (2 * (k - t)) * r ^ (2 * t) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - t) 2, mul_comm t 2]
    have h2 : ((Real.sqrt (q * r)) ^ k) ^ 2 = q ^ k * r ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (mul_nonneg hq hr), mul_pow]
    rw [h1, h2]
    have hsplit1 : 2 * (k - t) = k + (k - 2 * t) := by omega
    have hsplit2 : k = (k - 2 * t) + 2 * t := by omega
    calc
      q ^ (2 * (k - t)) * r ^ (2 * t)
        = q ^ k * (q ^ (k - 2 * t) * r ^ (2 * t)) := by rw [hsplit1, pow_add, mul_assoc]
      _ ≤ q ^ k * (r ^ (k - 2 * t) * r ^ (2 * t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq k)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqr (k - 2 * t))
            (pow_nonneg hr (2 * t))
      _ = q ^ k * r ^ k := by rw [← pow_add, ← hsplit2]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (pow_nonneg (Real.sqrt_nonneg _) k) hsq

/-- Worst-case per-iteration geometric bound: for `0 ≤ q ≤ r` and `t ≤ k`,
`q^(k - t) * r^t ≤ r^k`. -/
theorem pow_sub_mul_pow_le_right_pow {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    {k t : ℕ} (ht : t ≤ k) :
    q ^ (k - t) * r ^ t ≤ r ^ k := by
  calc
    q ^ (k - t) * r ^ t
      ≤ r ^ (k - t) * r ^ t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqr (k - t))
          (pow_nonneg (hq.trans hqr) t)
    _ = r ^ (k - t + t) := (pow_add r (k - t) t).symm
    _ = r ^ k := by rw [Nat.sub_add_cancel ht]

/-- Strict geometric-mean bound: if `0 ≤ q < d²`, `0 < d`, and `0 ≤ r < 1`, then
`√(q * r) < d`. -/
theorem sqrt_mul_lt_of_lt_sq {q r d : ℝ}
    (hq0 : 0 ≤ q) (hqd : q < d ^ 2) (hd : 0 < d) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.sqrt (q * r) < d := by
  have hsq : Real.sqrt (q * r) ^ 2 = q * r := Real.sq_sqrt (mul_nonneg hq0 hr0)
  have hnn : 0 ≤ Real.sqrt (q * r) := Real.sqrt_nonneg _
  have hqr_lt : q * r < d ^ 2 := by nlinarith
  nlinarith

/-- Asymptotic root rate of the hybrid factor: when `q > 0`, `r > 0`, `ξ ≥ 0`, `t k ≤ k`, and
`t k / k → 0` as `k → ∞`, the per-iteration root `(hybridBoundFactor q r ξ k (t k))^(1 / k)`
converges to `q`. -/
theorem tendsto_hybridBoundFactor_rpow_inv {q r ξ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hξ : 0 ≤ ξ) {t : ℕ → ℕ} (ht : ∀ k, t k ≤ k)
    (hlim : Filter.Tendsto (fun k : ℕ ↦ (t k : ℝ) / k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ (hybridBoundFactor q r ξ k (t k)) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds q) := by
  have h1ξ_pos : 0 < 1 + ξ := by linarith
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq_exp : Filter.Tendsto (fun k : ℕ ↦ 1 - (t k : ℝ) / k) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim
  have hq_lim : Filter.Tendsto (fun k : ℕ ↦ q ^ (1 - (t k : ℝ) / k)) Filter.atTop (nhds q) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (Real.continuousAt_const_rpow hq.ne').tendsto.comp hq_exp
  have hr_lim : Filter.Tendsto (fun k : ℕ ↦ r ^ ((t k : ℝ) / k)) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hr.ne').tendsto.comp hlim
  have hξ_lim : Filter.Tendsto (fun k : ℕ ↦ (1 + ξ) ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow h1ξ_pos.ne').tendsto.comp hinv
  have hprod : Filter.Tendsto
      (fun k : ℕ ↦ q ^ (1 - (t k : ℝ) / k) * r ^ ((t k : ℝ) / k) * (1 + ξ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds q) := by
    simpa only [mul_one] using (hq_lim.mul hr_lim).mul hξ_lim
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  rw [hybridBoundFactor_def]
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg hr.le _)) h1ξ_pos.le]
  rw [Real.mul_rpow (pow_nonneg hq.le _) (pow_nonneg hr.le _)]
  rw [← Real.rpow_natCast q (k - t k), ← Real.rpow_mul hq.le]
  rw [← Real.rpow_natCast r (t k), ← Real.rpow_mul hr.le]
  rw [Nat.cast_sub (ht k)]
  have hexp1 : ((k : ℝ) - (t k : ℝ)) * (k : ℝ)⁻¹ = 1 - (t k : ℝ) / k := by
    rw [sub_mul, mul_inv_cancel₀ hk_ne, div_eq_mul_inv]
  have hexp2 : (t k : ℝ) * (k : ℝ)⁻¹ = (t k : ℝ) / k := (div_eq_mul_inv _ _).symm
  rw [hexp1, hexp2]

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
