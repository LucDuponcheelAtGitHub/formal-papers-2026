module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Esteban G. Tabak, "Constrained
   Density Estimation via Optimal Transport", arXiv:2601.06830 (v2),
   https://arxiv.org/abs/2601.06830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06830.Formulation
import Mathlib.Topology.Order.Monotone

/-!
# Multi-ReLU Constrained Optimal Transport and Global Dual Optimality

Formalization of the multi-ReLU constrained optimal transport theory from
*Constrained Density Estimation via Optimal Transport* (`arXiv:2601.06830v2`) on canonical
`Mathlib` and `TauCeti` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.multiRelu`,
  `Papers.arxiv_2601_06830.not_isConsistentConstraints_multiRelu_of_neg`,
  `Papers.arxiv_2601_06830.cumSlope`, `Papers.arxiv_2601_06830.lagrangianPot`: multi-ReLU
  observables, negative-target infeasibility, cumulative slopes, and piecewise-linear Lagrangian
  potentials.
* `Papers.arxiv_2601_06830.multiRelu_sub_multiRelu`,
  `Papers.arxiv_2601_06830.multiRelu_interval_telescoping`,
  `Papers.arxiv_2601_06830.multiRelu_tail_telescoping`,
  `Papers.arxiv_2601_06830.multiRelu_interval_telescoping_atomless`: telescoping interval and
  tail decompositions of the multi-ReLU expectation constraints.
* `Papers.arxiv_2601_06830.clampedShift`,
  `Papers.arxiv_2601_06830.clampedShift_sub_eq_piecewise`,
  `Papers.arxiv_2601_06830.clampedShift_interval_optimal`: three-piece clamped-shift map and
  fixed-interval optimality.
* `Papers.arxiv_2601_06830.pointwiseObj`, `Papers.arxiv_2601_06830.pointwiseInf`,
  `Papers.arxiv_2601_06830.dualOptimalMap`,
  `Papers.arxiv_2601_06830.dualOptimalMap_isConstrainedMinimizers`: pointwise dual minimization,
  monotonicity, piecewise clamped-shift structure, `a.e.` uniqueness, and global constrained Monge
  and Kantorovich optimality.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 3.3, `func:relu` (lines 360–370): `multiRelu`.
  * Section 3.3 and Appendix C, Proposition 3 (`prop:relu_K`, `opt:K_constraints_separation`,
    `eq:tau_final_solution_case1`, lines 395–451, 1092–1482):
    `not_isConsistentConstraints_multiRelu_of_neg`, `multiRelu_interval_telescoping`,
    `multiRelu_tail_telescoping`, `clampedShift_sub_eq_piecewise`,
    `clampedShift_interval_optimal`, `dualOptimalMap`, and
    `dualOptimalMap_isConstrainedMinimizers`.

## Formalization Notes

* The backward dynamic programming formulation in Proposition 3 (`prop:relu_K`, lines 397–449,
  1092–1482) has formula discrepancies between the statement and Step 2 proof for `Δ f̃_k` and
  can produce infeasible or strictly suboptimal maps (counterexamples in `Counterexamples.lean`).
  Global optimality is obtained via the dual formulation (`dualOptimalMap_isConstrainedMinimizers`)
  and proved to attain feasibility unconditionally under Slater / strict no-arbitrage conditions in
  `MultiReluDuality.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/-! ### 1. Multi-ReLU observables and piecewise-linear Lagrangian potential -/

section MultiReluPotentials
variable {K : ℕ}

/-- Multi-ReLU observable `f_k(x) = max (x - ω_k) 0`. -/
def multiRelu (ω : Fin K → ℝ) (k : Fin K) (x : ℝ) : ℝ := max (x - ω k) 0
/-- Defining identity for `multiRelu`. -/
theorem multiRelu_def (ω : Fin K → ℝ) (k : Fin K) (x : ℝ) :
    multiRelu ω k x = max (x - ω k) 0 := by rfl
/-- Every `multiRelu` observable is everywhere nonnegative, so any negative target coordinate
makes the constraints inconsistent. -/
theorem not_isConsistentConstraints_multiRelu_of_neg {ω fBar : Fin K → ℝ}
    (hf : ∃ k : Fin K, fBar k < 0) :
    ¬ IsConsistentConstraints (multiRelu ω) fBar := by
  intro h
  rw [isConsistentConstraints_iff] at h
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨k, hk⟩ := hf
  have hnn : 0 ≤ ∫ y, multiRelu ω k y ∂μ := integral_nonneg fun y ↦ by
    rw [multiRelu_def]; exact le_max_right _ _
  linarith [hμ.integral_eq k]
/-- Below the strike `ω k`, `multiRelu ω k` vanishes. -/
theorem multiRelu_eq_zero_of_le {ω : Fin K → ℝ} {k : Fin K} {x : ℝ} (hx : x ≤ ω k) :
    multiRelu ω k x = 0 := by rw [multiRelu_def, max_eq_right (sub_nonpos.mpr hx)]
/-- Above the strike `ω k`, `multiRelu ω k x = x - ω k`. -/
theorem multiRelu_eq_sub_of_le {ω : Fin K → ℝ} {k : Fin K} {x : ℝ} (hx : ω k ≤ x) :
    multiRelu ω k x = x - ω k := by rw [multiRelu_def, max_eq_left (sub_nonneg.mpr hx)]
/-- Each `multiRelu` observable is `1`-Lipschitz on `ℝ`. -/
theorem abs_multiRelu_sub_le (ω : Fin K → ℝ) (k : Fin K) (x y : ℝ) :
    |multiRelu ω k x - multiRelu ω k y| ≤ |x - y| := by
  rw [multiRelu_def, multiRelu_def]
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (max_le
      (by linarith [le_abs_self (x - y), le_max_left (y - ω k) 0])
      (by linarith [le_max_right (y - ω k) 0, abs_nonneg (x - y)])),
    sub_le_iff_le_add'.mpr (max_le (by linarith [neg_le_abs (x - y), le_max_left (x - ω k) 0])
      (by linarith [le_max_right (x - ω k) 0, abs_nonneg (x - y)]))⟩
/-- Continuity of `multiRelu ω k`. -/
theorem continuous_multiRelu (ω : Fin K → ℝ) (k : Fin K) : Continuous (multiRelu ω k) := by
  rw [show multiRelu ω k = fun x ↦ max (x - ω k) 0 from funext (multiRelu_def ω k)]; fun_prop
/-- Measurability of `multiRelu ω k`. -/
theorem measurable_multiRelu (ω : Fin K → ℝ) (k : Fin K) : Measurable (multiRelu ω k) :=
  (continuous_multiRelu ω k).measurable

/-- Cumulative dual slope `∑_{k < j} λ_k` across the first `j` strikes. -/
def cumSlope (lam : Fin K → ℝ) (j : ℕ) : ℝ := ∑ k : Fin K, if k.1 < j then lam k else 0
/-- Defining identity for `cumSlope`. -/
theorem cumSlope_def (lam : Fin K → ℝ) (j : ℕ) :
    cumSlope lam j = ∑ k : Fin K, if k.1 < j then lam k else 0 := by rfl
/-- At `j = 0`, the cumulative dual slope vanishes. -/
@[simp] theorem cumSlope_zero (lam : Fin K → ℝ) : cumSlope lam 0 = 0 := by rw [cumSlope_def]; simp
/-- Advancing one strike adds `lam ⟨j, hj⟩` to `cumSlope`. -/
theorem cumSlope_succ (lam : Fin K → ℝ) {j : ℕ} (hj : j < K) :
    cumSlope lam (j + 1) = cumSlope lam j + lam ⟨j, hj⟩ := by
  rw [cumSlope_def, cumSlope_def]
  have hsplit : ∀ k : Fin K, (if k.1 < j + 1 then lam k else 0) =
      (if k.1 < j then lam k else 0) + (if k = ⟨j, hj⟩ then lam k else 0) := fun k ↦ by
    by_cases hlt : k.1 < j
    · simp [hlt, Nat.lt_succ_of_lt hlt, show k ≠ ⟨j, hj⟩ from fun h ↦ hlt.ne (congrArg Fin.val h)]
    · by_cases heq : k = ⟨j, hj⟩
      · subst heq; simp
      · have : k.1 ≠ j := fun hv ↦ heq (Fin.ext hv); simp [hlt, heq, show ¬ k.1 < j + 1 by omega]
  simp_rw [hsplit, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
/-- Above `K`, the cumulative slope equals the total sum `∑ k, lam k`. -/
theorem cumSlope_of_le (lam : Fin K → ℝ) {j : ℕ} (hj : K ≤ j) :
    cumSlope lam j = ∑ k : Fin K, lam k := by
  rw [cumSlope_def]; exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt.trans_le hj]

/-- Piecewise-linear Lagrangian potential `∑ k, λ_k * max (y - ω_k) 0`. -/
def lagrangianPot (ω lam : Fin K → ℝ) (y : ℝ) : ℝ := ∑ k : Fin K, lam k * multiRelu ω k y
/-- Defining identity for `lagrangianPot`. -/
theorem lagrangianPot_def (ω lam : Fin K → ℝ) (y : ℝ) :
    lagrangianPot ω lam y = ∑ k : Fin K, lam k * multiRelu ω k y := by rfl
/-- Continuity of `lagrangianPot ω lam`. -/
theorem continuous_lagrangianPot (ω lam : Fin K → ℝ) : Continuous (lagrangianPot ω lam) := by
  rw [show lagrangianPot ω lam = fun y ↦ ∑ k : Fin K, lam k * multiRelu ω k y from
    funext (lagrangianPot_def ω lam)]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_multiRelu ω k)
/-- Global Lipschitz bound for `lagrangianPot ω lam` with constant `∑ k, |lam k|`. -/
theorem abs_lagrangianPot_sub_le (ω lam : Fin K → ℝ) (x y : ℝ) :
    |lagrangianPot ω lam x - lagrangianPot ω lam y| ≤ (∑ k : Fin K, |lam k|) * |x - y| := by
  rw [lagrangianPot_def, lagrangianPot_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_multiRelu_sub_le ω k x y) (abs_nonneg _)
private lemma lagrangianPot_eq_affine_of_cut (ω lam : Fin K → ℝ) (j : ℕ) {y : ℝ}
    (hlo : ∀ k : Fin K, k.1 < j → ω k ≤ y) (hhi : ∀ k : Fin K, j ≤ k.1 → y ≤ ω k) :
    lagrangianPot ω lam y =
      cumSlope lam j * y - ∑ k : Fin K, if k.1 < j then lam k * ω k else 0 := by
  rw [lagrangianPot_def, cumSlope_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k.1 < j
  · simp [hk, multiRelu_eq_sub_of_le (hlo k hk)]; ring
  · simp [hk, multiRelu_eq_zero_of_le (hhi k (not_lt.mp hk))]
/-- Left-tail formula: `lagrangianPot` vanishes on `(-∞, ω 0]`. -/
theorem lagrangianPot_eq_zero_of_le (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) {y : ℝ} (hy : y ≤ ω ⟨0, hK⟩) : lagrangianPot ω lam y = 0 := by
  simpa using lagrangianPot_eq_affine_of_cut ω lam 0 (y := y)
    (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
    (fun k _ ↦ hy.trans (hω (Fin.mk_le_mk.mpr (Nat.zero_le k.1))))
/-- Strike-interval affine formula for `lagrangianPot` on `[ω_j, ω_{j+1}]`. -/
theorem lagrangianPot_eq_on_Icc {ω : Fin K → ℝ} (hω : Monotone ω) (lam : Fin K → ℝ)
    {j : ℕ} (hj : j + 1 < K) {y : ℝ}
    (hy : y ∈ Set.Icc (ω ⟨j, Nat.lt_of_succ_lt hj⟩) (ω ⟨j + 1, hj⟩)) :
    lagrangianPot ω lam y =
      cumSlope lam (j + 1) * y - ∑ k : Fin K, if k.1 < j + 1 then lam k * ω k else 0 :=
  lagrangianPot_eq_affine_of_cut ω lam (j + 1)
    (fun _ hk ↦ (hω (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hk))).trans hy.1)
    (fun _ hk ↦ hy.2.trans (hω (Fin.mk_le_mk.mpr hk)))
/-- Right-tail affine formula for `lagrangianPot` on `[ω_{K-1}, ∞)`. -/
theorem lagrangianPot_eq_of_ge (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) {y : ℝ} (hy : ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ y) :
    lagrangianPot ω lam y = cumSlope lam K * y - ∑ k : Fin K, lam k * ω k := by
  simpa [Fin.isLt] using lagrangianPot_eq_affine_of_cut ω lam K (y := y)
    (fun k _ ↦ (hω (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))).trans hy)
    (fun k hk ↦ absurd hk (not_le.mpr k.isLt))
end MultiReluPotentials

/-! ### 2. Telescoping interval decomposition (`opt:K_constraints_separation`) -/

section Telescoping
variable {K : ℕ}

/-- Fundamental telescoping difference identity between consecutive ReLU observables:
`multiRelu ω k y - multiRelu ω (k + 1) y = min (max (y - ω k) 0) (ω (k + 1) - ω k)`. -/
theorem multiRelu_sub_multiRelu {ω : Fin K → ℝ} (hω : Monotone ω) {k : ℕ} (hk : k + 1 < K)
    (y : ℝ) :
    multiRelu ω ⟨k, Nat.lt_of_succ_lt hk⟩ y - multiRelu ω ⟨k + 1, hk⟩ y =
      min (max (y - ω ⟨k, Nat.lt_of_succ_lt hk⟩) 0)
        (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hab : ω ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ ω ⟨k + 1, hk⟩ := hω (Fin.mk_le_mk.mpr (Nat.le_succ k))
  rw [multiRelu_def, multiRelu_def]
  rcases le_total y (ω ⟨k, Nat.lt_of_succ_lt hk⟩) with hy0 | hy0
  · rw [max_eq_right (sub_nonpos.mpr hy0), max_eq_right (sub_nonpos.mpr (hy0.trans hab)),
      sub_zero, min_eq_left (sub_nonneg.mpr hab)]
  · rcases le_total y (ω ⟨k + 1, hk⟩) with hy1 | hy1
    · rw [max_eq_left (sub_nonneg.mpr hy0), max_eq_right (sub_nonpos.mpr hy1), sub_zero,
        min_eq_left (sub_le_sub_right hy1 _)]
    · rw [max_eq_left (sub_nonneg.mpr (hab.trans hy1)), max_eq_left (sub_nonneg.mpr hy1),
        min_eq_right (sub_le_sub_right hy1 _)]; ring
/-- Three-branch piecewise form of `multiRelu_sub_multiRelu`. -/
theorem multiRelu_sub_multiRelu_piecewise {ω : Fin K → ℝ} (hω : Monotone ω)
    {k : ℕ} (hk : k + 1 < K) (y : ℝ) :
    multiRelu ω ⟨k, Nat.lt_of_succ_lt hk⟩ y - multiRelu ω ⟨k + 1, hk⟩ y =
      if y ≤ ω ⟨k, Nat.lt_of_succ_lt hk⟩ then 0
      else if y ≤ ω ⟨k + 1, hk⟩ then y - ω ⟨k, Nat.lt_of_succ_lt hk⟩
      else ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have hab : ω ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ ω ⟨k + 1, hk⟩ := hω (Fin.mk_le_mk.mpr (Nat.le_succ k))
  rw [multiRelu_sub_multiRelu hω hk y]; split_ifs with h0 h1
  · rw [max_eq_right (sub_nonpos.mpr h0), min_eq_left (sub_nonneg.mpr hab)]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h0)), min_eq_left (sub_le_sub_right h1 _)]
  · rw [max_eq_left (sub_nonneg.mpr (hab.trans (le_of_not_ge h1))),
      min_eq_right (sub_le_sub_right (le_of_not_ge h1) _)]
private lemma le_strike_of_lt_xStar (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    {xStar : Fin K → ℝ} {T : ℝ → ℝ} (hlo : ∀ x < xStar ⟨0, hK⟩, T x ≤ ω ⟨0, hK⟩)
    (hmid : ∀ j (hj : j + 1 < K), ∀ x ∈ Set.Ico (xStar ⟨j, Nat.lt_of_succ_lt hj⟩)
      (xStar ⟨j + 1, hj⟩), ω ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ T x ∧ T x ≤ ω ⟨j + 1, hj⟩) :
    ∀ m (hm : m < K), ∀ x < xStar ⟨m, hm⟩, T x ≤ ω ⟨m, hm⟩ := by
  intro m; induction m with
  | zero => exact fun _ x hx ↦ hlo x hx
  | succ m ih =>
    intro hm x hx; rcases lt_or_ge x (xStar ⟨m, Nat.lt_of_succ_lt hm⟩) with hlt | hge
    · exact (ih (Nat.lt_of_succ_lt hm) x hlt).trans (hω (Fin.mk_le_mk.mpr (Nat.le_succ m)))
    · exact (hmid m hm x ⟨hge, hx⟩).2
private lemma strike_le_of_xStar_le (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    {xStar : Fin K → ℝ} {T : ℝ → ℝ} (hmid : ∀ j (hj : j + 1 < K),
      ∀ x ∈ Set.Ico (xStar ⟨j, Nat.lt_of_succ_lt hj⟩) (xStar ⟨j + 1, hj⟩),
        ω ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ T x ∧ T x ≤ ω ⟨j + 1, hj⟩)
    (hhi : ∀ x ∈ Set.Ici (xStar ⟨K - 1, Nat.sub_lt hK one_pos⟩),
      ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ T x) :
    ∀ r (hr : r < K), ∀ x, xStar ⟨K - 1 - r, by omega⟩ ≤ x →
      ω ⟨K - 1 - r, by omega⟩ ≤ T x := by
  intro r; induction r with
  | zero => exact fun _ x hx ↦ hhi x hx
  | succ r ih =>
    intro hr x hx; rcases lt_or_ge x (xStar ⟨K - 1 - r, by omega⟩) with hlt | hge
    · have hsucc : K - 1 - (r + 1) + 1 < K := by omega
      have hfin : (⟨K - 1 - (r + 1) + 1, hsucc⟩ : Fin K) = ⟨K - 1 - r, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact (hmid (K - 1 - (r + 1)) hsucc x ⟨hx, by rwa [hfin]⟩).1
    · exact (hω (Fin.mk_le_mk.mpr (by omega))).trans (ih (by omega) x hge)
/-- Threshold telescoping theorem: for monotone thresholds `xStar` partitioning `ℝ` into
strike-bounded regions, the `k`-th interval integral of `T x - ω_k` equals the difference of
consecutive multi-ReLU pushforward expectations minus
`(ω_{k+1} - ω_k) * ρ.real (Set.Ici (xStar (k+1)))`. -/
theorem multiRelu_interval_telescoping (hK : 0 < K) {ω : Fin K → ℝ} (hω : StrictMono ω)
    {xStar : Fin K → ℝ} (hx : Monotone xStar) {ρ : Measure ℝ} {T : ℝ → ℝ}
    (hT : AEMeasurable T ρ) (hint : ∀ k : Fin K, Integrable (fun x ↦ multiRelu ω k (T x)) ρ)
    (hlo : ∀ x < xStar ⟨0, hK⟩, T x ≤ ω ⟨0, hK⟩) (hmid : ∀ j (hj : j + 1 < K),
      ∀ x ∈ Set.Ico (xStar ⟨j, Nat.lt_of_succ_lt hj⟩) (xStar ⟨j + 1, hj⟩),
        ω ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ T x ∧ T x ≤ ω ⟨j + 1, hj⟩)
    (hhi : ∀ x ∈ Set.Ici (xStar ⟨K - 1, Nat.sub_lt hK one_pos⟩),
      ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ T x) {k : ℕ} (hk : k + 1 < K) :
    ∫ x in Set.Ico (xStar ⟨k, Nat.lt_of_succ_lt hk⟩) (xStar ⟨k + 1, hk⟩),
        (T x - ω ⟨k, Nat.lt_of_succ_lt hk⟩) ∂ρ =
      ∫ y, multiRelu ω ⟨k, Nat.lt_of_succ_lt hk⟩ y ∂(ρ.map T) -
        ∫ y, multiRelu ω ⟨k + 1, hk⟩ y ∂(ρ.map T) -
        (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) * ρ.real (Set.Ici (xStar ⟨k + 1, hk⟩)) := by
  let k₀ : Fin K := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin K := ⟨k + 1, hk⟩
  let g : ℝ → ℝ := fun x ↦ multiRelu ω k₀ (T x) - multiRelu ω k₁ (T x)
  have hg : Integrable g ρ := (hint k₀).sub (hint k₁)
  have h1 : ∀ x ∈ Set.Iio (xStar k₀), g x = 0 := fun x hxk ↦ by
    have hle := le_strike_of_lt_xStar hK hω.monotone hlo hmid k (Nat.lt_of_succ_lt hk) x hxk
    dsimp only [g]; rw [multiRelu_eq_zero_of_le hle, multiRelu_eq_zero_of_le
      (hle.trans (hω.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)))), sub_zero]
  have h2 : ∀ x ∈ Set.Ico (xStar k₀) (xStar k₁), g x = T x - ω k₀ := fun x hxk ↦ by
    have hm := hmid k hk x hxk
    dsimp only [g]; rw [multiRelu_eq_sub_of_le hm.1, multiRelu_eq_zero_of_le hm.2, sub_zero]
  have h3 : ∀ x ∈ Set.Ici (xStar k₁), g x = ω k₁ - ω k₀ := fun x hxk ↦ by
    have hfin : (⟨K - 1 - (K - 1 - (k + 1)), by omega⟩ : Fin K) = k₁ := by
      ext; change K - 1 - (K - 1 - (k + 1)) = k + 1; omega
    have hge' : ω k₁ ≤ T x := by
      rw [← hfin]
      exact strike_le_of_xStar_le hK hω.monotone hmid hhi _ (by omega) x (by rwa [hfin])
    dsimp only [g]; rw [multiRelu_eq_sub_of_le ((hω.monotone (Fin.mk_le_mk.mpr
      (Nat.le_succ k))).trans hge'), multiRelu_eq_sub_of_le hge']; ring
  have hunion : Set.Iio (xStar k₀) ∪ Set.Ico (xStar k₀) (xStar k₁) = Set.Iio (xStar k₁) := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ hlt.trans_le (hx (Fin.mk_le_mk.mpr (Nat.le_succ k))))
      And.right, fun h ↦ (lt_or_ge x (xStar k₀)).imp_right fun hge ↦ ⟨hge, h⟩⟩
  have hdisj : Disjoint (Set.Iio (xStar k₀)) (Set.Ico (xStar k₀) (xStar k₁)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ absurd hx1 (not_lt.mpr hx2.1)
  have hsplit : ∫ x, g x ∂ρ = (∫ x in Set.Iio (xStar k₀), g x ∂ρ) +
      (∫ x in Set.Ico (xStar k₀) (xStar k₁), g x ∂ρ) + ∫ x in Set.Ici (xStar k₁), g x ∂ρ := by
    rw [← integral_add_compl measurableSet_Iio hg, Set.compl_Iio, ← hunion,
      setIntegral_union hdisj measurableSet_Ico hg.integrableOn hg.integrableOn]
  rw [setIntegral_eq_zero_of_forall_eq_zero h1, setIntegral_congr_fun measurableSet_Ico h2,
    setIntegral_congr_fun measurableSet_Ici h3, setIntegral_const, smul_eq_mul, mul_comm,
    zero_add] at hsplit
  have hlhs : ∫ x, g x ∂ρ = ∫ y, multiRelu ω k₀ y ∂(ρ.map T) -
      ∫ y, multiRelu ω k₁ y ∂(ρ.map T) := by
    simp only [g, integral_sub (hint k₀) (hint k₁)]
    rw [integral_map hT (measurable_multiRelu ω k₀).aestronglyMeasurable,
      integral_map hT (measurable_multiRelu ω k₁).aestronglyMeasurable]
  linarith
/-- Right-tail telescoping identity on `[xStar (K - 1), ∞)`. -/
theorem multiRelu_tail_telescoping (hK : 0 < K) {ω : Fin K → ℝ} (hω : StrictMono ω)
    {xStar : Fin K → ℝ} {ρ : Measure ℝ} {T : ℝ → ℝ} (hT : AEMeasurable T ρ)
    (hint : Integrable (fun x ↦ multiRelu ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ (T x)) ρ)
    (hlo : ∀ x < xStar ⟨0, hK⟩, T x ≤ ω ⟨0, hK⟩) (hmid : ∀ j (hj : j + 1 < K),
      ∀ x ∈ Set.Ico (xStar ⟨j, Nat.lt_of_succ_lt hj⟩) (xStar ⟨j + 1, hj⟩),
        ω ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ T x ∧ T x ≤ ω ⟨j + 1, hj⟩)
    (hhi : ∀ x ∈ Set.Ici (xStar ⟨K - 1, Nat.sub_lt hK one_pos⟩),
      ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ T x) :
    ∫ x in Set.Ici (xStar ⟨K - 1, Nat.sub_lt hK one_pos⟩),
        (T x - ω ⟨K - 1, Nat.sub_lt hK one_pos⟩) ∂ρ =
      ∫ y, multiRelu ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ y ∂(ρ.map T) := by
  rw [integral_map hT (measurable_multiRelu ω ⟨K - 1, Nat.sub_lt hK one_pos⟩).aestronglyMeasurable,
    ← integral_add_compl measurableSet_Iio hint, Set.compl_Iio,
    setIntegral_eq_zero_of_forall_eq_zero fun x hxl ↦ multiRelu_eq_zero_of_le
      (le_strike_of_lt_xStar hK hω.monotone hlo hmid (K - 1) (Nat.sub_lt hK one_pos) x hxl),
    zero_add,
    setIntegral_congr_fun measurableSet_Ici fun x hxl ↦ multiRelu_eq_sub_of_le (hhi x hxl)]
/-- Atomless (`[NullSingletonClass ρ]`) `Icc`/`Ioi` form of `multiRelu_interval_telescoping` and
`multiRelu_tail_telescoping`. -/
theorem multiRelu_interval_telescoping_atomless (hK : 0 < K) {ω : Fin K → ℝ} (hω : StrictMono ω)
    {xStar : Fin K → ℝ} (hx : Monotone xStar) {ρ : Measure ℝ} [NullSingletonClass ρ] {T : ℝ → ℝ}
    (hT : AEMeasurable T ρ) (hint : ∀ k : Fin K, Integrable (fun x ↦ multiRelu ω k (T x)) ρ)
    (hlo : ∀ x < xStar ⟨0, hK⟩, T x ≤ ω ⟨0, hK⟩) (hmid : ∀ j (hj : j + 1 < K),
      ∀ x ∈ Set.Ico (xStar ⟨j, Nat.lt_of_succ_lt hj⟩) (xStar ⟨j + 1, hj⟩),
        ω ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ T x ∧ T x ≤ ω ⟨j + 1, hj⟩)
    (hhi : ∀ x ∈ Set.Ici (xStar ⟨K - 1, Nat.sub_lt hK one_pos⟩),
      ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ T x) :
    (∀ k (hk : k + 1 < K), ∫ x in Set.Icc (xStar ⟨k, Nat.lt_of_succ_lt hk⟩) (xStar ⟨k + 1, hk⟩),
        (T x - ω ⟨k, Nat.lt_of_succ_lt hk⟩) ∂ρ =
      ∫ y, multiRelu ω ⟨k, Nat.lt_of_succ_lt hk⟩ y ∂(ρ.map T) -
        ∫ y, multiRelu ω ⟨k + 1, hk⟩ y ∂(ρ.map T) -
        (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) * ρ.real (Set.Ioi (xStar ⟨k + 1, hk⟩))) ∧
      ∫ x in Set.Ioi (xStar ⟨K - 1, Nat.sub_lt hK one_pos⟩),
          (T x - ω ⟨K - 1, Nat.sub_lt hK one_pos⟩) ∂ρ =
        ∫ y, multiRelu ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ y ∂(ρ.map T) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [integral_Icc_eq_integral_Ico,
      show ρ.real (Set.Ioi (xStar ⟨k + 1, hk⟩)) = ρ.real (Set.Ici (xStar ⟨k + 1, hk⟩)) by
        simp only [Measure.real, measure_congr Ioi_ae_eq_Ici]]
    exact multiRelu_interval_telescoping hK hω hx hT hint hlo hmid hhi hk
  · rw [setIntegral_congr_set Ioi_ae_eq_Ici]
    exact multiRelu_tail_telescoping hK hω hT (hint _) hlo hmid hhi
end Telescoping

/-! ### 3. Interval clamped-shift optimality (`eq:tau_final_solution_case1`) -/

section ClampedShift
/-- Interval clamped-shift map `max a (min b (x + s))` on `[a, b]`. -/
def clampedShift (a b s x : ℝ) : ℝ := max a (min b (x + s))
/-- Defining identity for `clampedShift`. -/
theorem clampedShift_def (a b s x : ℝ) : clampedShift a b s x = max a (min b (x + s)) := by rfl
/-- For `a ≤ b`, `clampedShift a b s x` lies in `[a, b]`. -/
theorem clampedShift_mem_Icc {a b : ℝ} (hab : a ≤ b) (s x : ℝ) :
    clampedShift a b s x ∈ Set.Icc a b := by
  rw [clampedShift_def]; exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
/-- Exact three-piece formula for `clampedShift a b s x - x`. -/
theorem clampedShift_sub_eq_piecewise {a b s x : ℝ} (hab : a ≤ b) :
    clampedShift a b s x - x =
      if b - s ≤ x then b - x else if a - s ≤ x then s else a - x := by
  rw [clampedShift_def]; split_ifs with hb ha
  · rw [min_eq_left (by linarith), max_eq_right hab]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
/-- Pointwise Lagrangian optimality and quadratic coercivity gap for `clampedShift a b s x`
over all `y ∈ [a, b]`. -/
theorem clampedShift_sq_gap {a b s x y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (clampedShift a b s x - x) ^ 2 - 2 * s * (clampedShift a b s x - a) +
        (y - clampedShift a b s x) ^ 2 ≤ (y - x) ^ 2 - 2 * s * (y - a) := by
  set c := clampedShift a b s x
  have hprod : 0 ≤ (c - (x + s)) * (y - c) := by
    rcases le_total (x + s) a with ha | ha
    · rw [show c = a by simp only [c, clampedShift_def, min_eq_right (ha.trans hab),
        max_eq_left ha]]; exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hy.1)
    · rcases le_total (x + s) b with hb | hb
      · rw [show c = x + s by simp only [c, clampedShift_def, min_eq_right hb, max_eq_right ha],
          sub_self, zero_mul]
      · rw [show c = b by simp only [c, clampedShift_def, min_eq_left hb, max_eq_right hab]]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr hy.2)
  linarith
/-- **Fixed-interval constrained optimality**: on any measurable subset `I ⊆ ℝ`,
`clampedShift a b s` minimizes quadratic displacement among maps into `[a, b]` on `I`
with the same constrained integral `∫ x in I, (T x - a) ∂ρ`. -/
theorem clampedShift_interval_optimal {ρ : Measure ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    {a b s : ℝ} (hab : a ≤ b) {T : ℝ → ℝ} (hT_mem : ∀ x ∈ I, T x ∈ Set.Icc a b)
    (hT_int : IntegrableOn (fun x ↦ T x - a) I ρ)
    (hC_int : IntegrableOn (fun x ↦ clampedShift a b s x - a) I ρ)
    (hT_sq : IntegrableOn (fun x ↦ (T x - x) ^ 2) I ρ)
    (hC_sq : IntegrableOn (fun x ↦ (clampedShift a b s x - x) ^ 2) I ρ)
    (heq : ∫ x in I, (T x - a) ∂ρ = ∫ x in I, (clampedShift a b s x - a) ∂ρ) :
    ∫ x in I, (clampedShift a b s x - x) ^ 2 ∂ρ ≤ ∫ x in I, (T x - x) ^ 2 ∂ρ := by
  have hmono : ∫ x in I, ((clampedShift a b s x - x) ^ 2 - 2 * s * (clampedShift a b s x - a)) ∂ρ ≤
      ∫ x in I, ((T x - x) ^ 2 - 2 * s * (T x - a)) ∂ρ :=
    setIntegral_mono_on (hC_sq.sub (hC_int.const_mul (2 * s)))
      (hT_sq.sub (hT_int.const_mul (2 * s))) hI fun x hx ↦ by
        linarith [clampedShift_sq_gap hab (s := s) (x := x) (hT_mem x hx),
          sq_nonneg (T x - clampedShift a b s x)]
  rw [integral_sub hC_sq (hC_int.const_mul (2 * s)), integral_sub hT_sq (hT_int.const_mul (2 * s)),
    integral_const_mul, integral_const_mul, heq] at hmono; linarith
end ClampedShift

/-! ### 4. Pointwise dual problem, monotonicity, piecewise-clamped form, and global optimality -/

section DualOptimality
variable {K : ℕ}

/-- Pointwise dual Lagrangian integrand `(y - x)^2 / 2 - lagrangianPot ω lam y`. -/
def pointwiseObj (ω lam : Fin K → ℝ) (x y : ℝ) : ℝ := (y - x) ^ 2 / 2 - lagrangianPot ω lam y
/-- Defining identity for `pointwiseObj`. -/
theorem pointwiseObj_def (ω lam : Fin K → ℝ) (x y : ℝ) :
    pointwiseObj ω lam x y = (y - x) ^ 2 / 2 - lagrangianPot ω lam y := by rfl
/-- Pointwise dual value function `inf_y pointwiseObj ω lam x y`. -/
def pointwiseInf (ω lam : Fin K → ℝ) (x : ℝ) : ℝ := sInf (Set.range (pointwiseObj ω lam x))
/-- Defining identity for `pointwiseInf`. -/
theorem pointwiseInf_def (ω lam : Fin K → ℝ) (x : ℝ) :
    pointwiseInf ω lam x = sInf (Set.range (pointwiseObj ω lam x)) := by rfl
/-- Continuity of `y ↦ pointwiseObj ω lam x y`. -/
theorem continuous_pointwiseObj (ω lam : Fin K → ℝ) (x : ℝ) :
    Continuous (pointwiseObj ω lam x) := by
  rw [show pointwiseObj ω lam x = fun y ↦ (y - x) ^ 2 / 2 - lagrangianPot ω lam y from
    funext (pointwiseObj_def ω lam x)]
  exact (((continuous_id.sub continuous_const).pow 2).div_const 2).sub
    (continuous_lagrangianPot ω lam)
/-- Any point with `pointwiseObj ω lam x y ≤ pointwiseObj ω lam x x` lies within distance
`2 * ∑ k, |lam k|` of `x`. -/
theorem abs_sub_le_of_pointwiseObj_le (ω lam : Fin K → ℝ) {x y : ℝ}
    (hy : pointwiseObj ω lam x y ≤ pointwiseObj ω lam x x) :
    |y - x| ≤ 2 * ∑ k : Fin K, |lam k| := by
  rw [pointwiseObj_def, pointwiseObj_def, sub_self, zero_pow two_ne_zero, zero_div, zero_sub] at hy
  have hsq : |y - x| ^ 2 ≤ (2 * ∑ k : Fin K, |lam k|) * |y - x| := by
    have := (le_abs_self (lagrangianPot ω lam y - lagrangianPot ω lam x)).trans
      (abs_lagrangianPot_sub_le ω lam y x)
    rw [sq_abs]; linarith
  rcases eq_or_lt_of_le (abs_nonneg (y - x)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
/-- Existence of a global minimizer of `pointwiseObj ω lam x`. -/
theorem exists_isMin_pointwiseObj (ω lam : Fin K → ℝ) (x : ℝ) :
    ∃ y : ℝ, IsMinOn (pointwiseObj ω lam x) Set.univ y := by
  let R : ℝ := 2 * ∑ k : Fin K, |lam k|
  have hR : 0 ≤ R := mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hxmem : x ∈ Set.Icc (x - R) (x + R) := ⟨by linarith, by linarith⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMinOn ⟨x, hxmem⟩
    (continuous_pointwiseObj ω lam x).continuousOn
  refine ⟨y₀, fun y _ ↦ ?_⟩; by_cases hy : y ∈ Set.Icc (x - R) (x + R)
  · exact hy₀ hy
  · refine (hy₀ hxmem).trans (lt_of_not_ge fun hle ↦ ?_).le
    have := abs_sub_le_of_pointwiseObj_le ω lam hle
    exact hy ⟨by linarith [neg_le_abs (y - x)], by linarith [le_abs_self (y - x)]⟩
/-- Every point bounds `pointwiseInf` from above. -/
theorem pointwiseInf_le (ω lam : Fin K → ℝ) (x y : ℝ) :
    pointwiseInf ω lam x ≤ pointwiseObj ω lam x y := by
  obtain ⟨y₀, hy₀⟩ := exists_isMin_pointwiseObj ω lam x; rw [pointwiseInf_def]
  exact csInf_le ⟨pointwiseObj ω lam x y₀, fun _ ⟨z, hz⟩ ↦ hz ▸ hy₀ (Set.mem_univ z)⟩ ⟨y, rfl⟩
/-- Characterization of global minimizers of `pointwiseObj ω lam x`. -/
theorem isMinOn_pointwiseObj_iff (ω lam : Fin K → ℝ) (x y : ℝ) :
    IsMinOn (pointwiseObj ω lam x) Set.univ y ↔ pointwiseObj ω lam x y = pointwiseInf ω lam x := by
  refine ⟨fun hy ↦ le_antisymm ?_ (pointwiseInf_le ω lam x y), fun heq z _ ↦ ?_⟩
  · rw [pointwiseInf_def]
    exact le_csInf ⟨pointwiseObj ω lam x y, ⟨y, rfl⟩⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ hy (Set.mem_univ z)
  · rw [heq]; exact pointwiseInf_le ω lam x z
/-- **Monotonicity of pointwise argmins (Rockafellar cyclic monotonicity)**: if `x₁ < x₂`, any
minimizer at `x₁` lies at or below any minimizer at `x₂`. -/
theorem monotone_argmin_pointwiseObj (ω lam : Fin K → ℝ) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂)
    (hy₁ : IsMinOn (pointwiseObj ω lam x₁) Set.univ y₁)
    (hy₂ : IsMinOn (pointwiseObj ω lam x₂) Set.univ y₂) : y₁ ≤ y₂ := by
  have h1 : pointwiseObj ω lam x₁ y₁ ≤ pointwiseObj ω lam x₁ y₂ := hy₁ (Set.mem_univ y₂)
  have h2 : pointwiseObj ω lam x₂ y₂ ≤ pointwiseObj ω lam x₂ y₁ := hy₂ (Set.mem_univ y₁)
  rw [pointwiseObj_def, pointwiseObj_def] at h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by nlinarith) (sub_pos.mpr hx))
/-- Canonical monotone measurable selector for the pointwise dual problem: the least global
minimizer of `pointwiseObj ω lam x`. -/
def dualOptimalMap (ω lam : Fin K → ℝ) (x : ℝ) : ℝ :=
  sInf {y : ℝ | pointwiseObj ω lam x y = pointwiseInf ω lam x}
/-- Defining identity for `dualOptimalMap`. -/
theorem dualOptimalMap_def (ω lam : Fin K → ℝ) (x : ℝ) :
    dualOptimalMap ω lam x = sInf {y : ℝ | pointwiseObj ω lam x y = pointwiseInf ω lam x} := by rfl
private lemma bddBelow_argmin_pointwiseObj (ω lam : Fin K → ℝ) (x : ℝ) :
    BddBelow {y : ℝ | pointwiseObj ω lam x y = pointwiseInf ω lam x} := by
  refine ⟨x - 2 * ∑ k : Fin K, |lam k|, fun y hy ↦ ?_⟩
  have hle : pointwiseObj ω lam x y ≤ pointwiseObj ω lam x x := by
    rw [Set.mem_ofPred_eq.mp hy]; exact pointwiseInf_le ω lam x x
  linarith [neg_le_abs (y - x), abs_sub_le_of_pointwiseObj_le ω lam hle]
/-- `dualOptimalMap ω lam x` attains `pointwiseInf ω lam x`. -/
theorem dualOptimalMap_eq_pointwiseInf (ω lam : Fin K → ℝ) (x : ℝ) :
    pointwiseObj ω lam x (dualOptimalMap ω lam x) = pointwiseInf ω lam x := by
  obtain ⟨y₀, hy₀⟩ := exists_isMin_pointwiseObj ω lam x; rw [dualOptimalMap_def]
  exact (isClosed_singleton.preimage (continuous_pointwiseObj ω lam x)).csInf_mem
    ⟨y₀, (isMinOn_pointwiseObj_iff ω lam x y₀).mp hy₀⟩ (bddBelow_argmin_pointwiseObj ω lam x)
/-- `dualOptimalMap ω lam x` is a global minimizer of `pointwiseObj ω lam x`. -/
theorem dualOptimalMap_isMinOn (ω lam : Fin K → ℝ) (x : ℝ) :
    IsMinOn (pointwiseObj ω lam x) Set.univ (dualOptimalMap ω lam x) :=
  (isMinOn_pointwiseObj_iff ω lam x _).mpr (dualOptimalMap_eq_pointwiseInf ω lam x)
/-- Uniform displacement bound `|dualOptimalMap ω lam x - x| ≤ 2 * ∑ k, |lam k|`. -/
theorem abs_dualOptimalMap_sub_le (ω lam : Fin K → ℝ) (x : ℝ) :
    |dualOptimalMap ω lam x - x| ≤ 2 * ∑ k : Fin K, |lam k| :=
  abs_sub_le_of_pointwiseObj_le ω lam (dualOptimalMap_isMinOn ω lam x (Set.mem_univ x))
/-- Global monotonicity of `dualOptimalMap ω lam` on `ℝ`. -/
theorem monotone_dualOptimalMap (ω lam : Fin K → ℝ) : Monotone (dualOptimalMap ω lam) :=
  fun _ _ hx ↦ hx.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦ monotone_argmin_pointwiseObj
    ω lam hlt (dualOptimalMap_isMinOn ω lam _) (dualOptimalMap_isMinOn ω lam _)
/-- Borel measurability of `dualOptimalMap ω lam`. -/
theorem measurable_dualOptimalMap (ω lam : Fin K → ℝ) : Measurable (dualOptimalMap ω lam) :=
  (monotone_dualOptimalMap ω lam).measurable
/-- Left-tail characterization: if `dualOptimalMap ω lam x ≤ ω 0`, it equals `min x (ω 0)`. -/
theorem dualOptimalMap_le_strike_eq (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) {x : ℝ} (hx : dualOptimalMap ω lam x ≤ ω ⟨0, hK⟩) :
    dualOptimalMap ω lam x = min x (ω ⟨0, hK⟩) := by
  set y₀ := dualOptimalMap ω lam x; set a := ω ⟨0, hK⟩; set c := min x a
  have hmin : pointwiseObj ω lam x y₀ ≤ pointwiseObj ω lam x c :=
    dualOptimalMap_isMinOn ω lam x (Set.mem_univ c)
  rw [pointwiseObj_def, pointwiseObj_def, lagrangianPot_eq_zero_of_le hK hω lam hx,
    lagrangianPot_eq_zero_of_le hK hω lam (min_le_right x a), sub_zero, sub_zero] at hmin
  have hprod : 0 ≤ (c - x) * (y₀ - c) := by
    rcases le_total x a with hxa | hxa
    · rw [show c = x from min_eq_left hxa, sub_self, zero_mul]
    · rw [show c = a from min_eq_right hxa]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa) (sub_nonpos.mpr hx)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
/-- Local piecewise-clamped characterization: whenever `dualOptimalMap ω lam x` lies in
`[ω k, ω (k+1)]`, it equals `clampedShift (ω k) (ω (k+1)) (cumSlope lam (k+1)) x`. -/
theorem dualOptimalMap_mem_Icc_eq_clampedShift {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) {k : ℕ} (hk : k + 1 < K) {x : ℝ}
    (hx : dualOptimalMap ω lam x ∈ Set.Icc (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩)) :
    dualOptimalMap ω lam x =
      clampedShift (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩) (cumSlope lam (k + 1)) x := by
  set a := ω ⟨k, Nat.lt_of_succ_lt hk⟩; set b := ω ⟨k + 1, hk⟩
  set s := cumSlope lam (k + 1); set c := clampedShift a b s x; set y₀ := dualOptimalMap ω lam x
  have hab : a ≤ b := hω (Fin.mk_le_mk.mpr (Nat.le_succ k))
  have hmin : pointwiseObj ω lam x y₀ ≤ pointwiseObj ω lam x c :=
    dualOptimalMap_isMinOn ω lam x (Set.mem_univ c)
  rw [pointwiseObj_def, pointwiseObj_def, lagrangianPot_eq_on_Icc hω lam hk hx,
    lagrangianPot_eq_on_Icc hω lam hk (clampedShift_mem_Icc hab s x)] at hmin
  have := clampedShift_sq_gap hab (s := s) (x := x) hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
/-- Right-tail characterization: whenever `ω (K - 1) ≤ dualOptimalMap ω lam x`, it equals
`max (x + cumSlope lam K) (ω (K - 1))`. -/
theorem dualOptimalMap_ge_strike_eq (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) {x : ℝ} (hx : ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ dualOptimalMap ω lam x) :
    dualOptimalMap ω lam x = max (x + cumSlope lam K) (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩) := by
  set a := ω ⟨K - 1, Nat.sub_lt hK one_pos⟩; set s := cumSlope lam K
  set c := max (x + s) a; set y₀ := dualOptimalMap ω lam x
  have hmin : pointwiseObj ω lam x y₀ ≤ pointwiseObj ω lam x c :=
    dualOptimalMap_isMinOn ω lam x (Set.mem_univ c)
  rw [pointwiseObj_def, pointwiseObj_def, lagrangianPot_eq_of_ge hK hω lam hx,
    lagrangianPot_eq_of_ge hK hω lam (le_max_right _ _)] at hmin
  have hprod : 0 ≤ (c - (x + s)) * (y₀ - c) := by
    rcases le_total a (x + s) with hxs | hxs
    · rw [show c = x + s from max_eq_left hxs, sub_self, zero_mul]
    · rw [show c = a from max_eq_right hxs]
      exact mul_nonneg (sub_nonneg.mpr hxs) (sub_nonneg.mpr hx)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
/-- Points where `pointwiseObj ω lam x` admits more than one global minimizer are at most
countable (each forces a discontinuity of the monotone function `dualOptimalMap ω lam`). -/
theorem countable_nonunique_pointwiseObj (ω lam : Fin K → ℝ) :
    Set.Countable {x : ℝ |
      ∃ y : ℝ, IsMinOn (pointwiseObj ω lam x) Set.univ y ∧ y ≠ dualOptimalMap ω lam x} := by
  refine (monotone_dualOptimalMap ω lam).countable_not_continuousAt.mono ?_
  rintro x ⟨y, hy, hne⟩ hcont; apply hne
  have hle : dualOptimalMap ω lam x ≤ y := by
    rw [dualOptimalMap_def]
    exact csInf_le (bddBelow_argmin_pointwiseObj ω lam x)
      ((isMinOn_pointwiseObj_iff ω lam x y).mp hy)
  have hge : y ≤ dualOptimalMap ω lam x :=
    ge_of_tendsto hcont.continuousWithinAt (eventually_mem_nhdsWithin.mono fun z hz ↦
      monotone_argmin_pointwiseObj ω lam (Set.mem_Ioi.mp hz) hy (dualOptimalMap_isMinOn ω lam z))
  exact le_antisymm hge hle
/-- **Almost-everywhere uniqueness**: for any atomless measure `ρ`, every selector minimizing
`pointwiseObj ω lam x` `ρ`-a.e. agrees `ρ`-a.e. with `dualOptimalMap ω lam`. -/
theorem dualOptimalMap_ae_unique {ρ : Measure ℝ} [NullSingletonClass ρ] (ω lam : Fin K → ℝ)
    {T : ℝ → ℝ} (hT : ∀ᵐ x ∂ρ, IsMinOn (pointwiseObj ω lam x) Set.univ (T x)) :
    T =ᵐ[ρ] dualOptimalMap ω lam := by
  have huniq : ∀ᵐ x ∂ρ, ¬ ∃ y : ℝ,
      IsMinOn (pointwiseObj ω lam x) Set.univ y ∧ y ≠ dualOptimalMap ω lam x :=
    ae_iff.mpr (by simpa using (countable_nonunique_pointwiseObj ω lam).measure_zero ρ)
  filter_upwards [hT, huniq] with x hxT hxU; by_contra hne; exact hxU ⟨T x, hxT, hne⟩
private lemma integral_lagrangianPot_eq {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (ω lam fBar : Fin K → ℝ) {g : α → ℝ}
    (h : ∀ k : Fin K, Integrable (fun a ↦ multiRelu ω k (g a)) σ ∧
      ∫ a, multiRelu ω k (g a) ∂σ = fBar k) :
    Integrable (fun a ↦ lagrangianPot ω lam (g a)) σ ∧
      ∫ a, lagrangianPot ω lam (g a) ∂σ = ∑ k : Fin K, lam k * fBar k := by
  simp_rw [lagrangianPot_def]
  refine ⟨integrable_finsetSum _ fun k _ ↦ (h k).1.const_mul (lam k), ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ (h k).1.const_mul (lam k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, (h k).2]
/-- **Global Monge & Kantorovich Optimality**: if `dualOptimalMap ω lam` pushes a
finite-second-moment probability measure `ρ` to a measure satisfying
`ExpectationConstrained (multiRelu ω) fBar`, then `dualOptimalMap ω lam` is a constrained Monge
minimizer and `ρ.map (dualOptimalMap ω lam)` is a constrained Kantorovich minimizer for both
`edist ^ 2` and `(x - y)^2 / 2` costs. -/
theorem dualOptimalMap_isConstrainedMinimizers {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω lam fBar : Fin K → ℝ)
    (hfeas : ExpectationConstrained (multiRelu ω) fBar (ρ.map (dualOptimalMap ω lam))) :
    (IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (multiRelu ω) fBar (dualOptimalMap ω lam) ∧
      IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (multiRelu ω) fBar (ρ.map (dualOptimalMap ω lam))) ∧
    (IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
        ρ (multiRelu ω) fBar (dualOptimalMap ω lam) ∧
      IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
        ρ (multiRelu ω) fBar (ρ.map (dualOptimalMap ω lam))) := by
  let T := dualOptimalMap ω lam
  let cSq : ℝ × ℝ → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  let cHalf : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)
  have hT_meas : Measurable T := measurable_dualOptimalMap ω lam
  have hhalf_eq : cHalf = fun z : ℝ × ℝ ↦ ((2 : ℝ≥0∞)⁻¹) * cSq z := by
    ext z; simp only [cHalf, cSq]
    rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos]; simp
  have hhalf_opt : IsConstrainedMongeMinimizer cHalf ρ (multiRelu ω) fBar T ∧
      IsConstrainedKantorovichMinimizer cHalf ρ (multiRelu ω) fBar (ρ.map T) := by
    refine isConstrainedMinimizers_of_coupling_lower_bound hT_meas.aemeasurable hfeas
      fun ν π hν hπ ↦ ?_
    have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    by_cases hν2 : TauCeti.HasFiniteMoment 2 ν
    · have hT_sq_int : Integrable (fun x ↦ (T x - x) ^ 2 / 2) ρ := by
        refine (integrable_const (2 * (∑ k : Fin K, |lam k|) ^ 2)).mono'
          (((hT_meas.sub measurable_id).pow_const 2).div_const 2).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity), ← sq_abs (T x - x)]
        linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_dualOptimalMap_sub_le ω lam x) 2]
      have ⟨hT_pot_int, hT_pot_eq⟩ := integral_lagrangianPot_eq ω lam fBar
        ((expectationConstrained_map_iff hT_meas.aemeasurable (measurable_multiRelu ω)).mp hfeas)
      have hπ_sq_int : Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2 / 2) π := by
        rw [show (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2 / 2) = fun z ↦ ‖z.1 - z.2‖ ^ 2 / 2 by
          ext z; rw [Real.norm_eq_abs, sq_abs, sub_sq_comm]]
        exact (TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (by rw [hπ.fst_eq]; exact hρ)
          (by rw [hπ.snd_eq]; exact hν2)).div_const 2
      have ⟨hπ_pot_int, hπ_pot_eq⟩ := integral_lagrangianPot_eq (σ := π) ω lam fBar fun k ↦
        ⟨hπ.measurePreserving_snd.integrable_comp_of_integrable (hν.integrable k), by
          rw [← integral_map measurable_snd.aemeasurable
            (measurable_multiRelu ω k).aestronglyMeasurable]
          change ∫ y, multiRelu ω k y ∂π.snd = _; rw [hπ.snd_eq, hν.integral_eq k]⟩
      have hmono : ∫ x, pointwiseObj ω lam x (T x) ∂ρ ≤
          ∫ z : ℝ × ℝ, pointwiseObj ω lam z.1 z.2 ∂π := by
        have h1 : ∫ z : ℝ × ℝ, pointwiseObj ω lam z.1 (T z.1) ∂π ≤
            ∫ z : ℝ × ℝ, pointwiseObj ω lam z.1 z.2 ∂π :=
          integral_mono (by simpa only [Function.comp_def, pointwiseObj_def, Pi.sub_def] using
              hπ.measurePreserving_fst.integrable_comp_of_integrable (hT_sq_int.sub hT_pot_int))
            (by simpa only [pointwiseObj_def, Pi.sub_def] using hπ_sq_int.sub hπ_pot_int)
            fun z ↦ dualOptimalMap_isMinOn ω lam z.1 (Set.mem_univ z.2)
        have hobj_meas : Measurable (fun x ↦ pointwiseObj ω lam x (T x)) :=
          (((hT_meas.sub measurable_id).pow_const 2).div_const 2).sub
            ((continuous_lagrangianPot ω lam).measurable.comp hT_meas)
        rw [← integral_map measurable_fst.aemeasurable hobj_meas.aestronglyMeasurable] at h1
        change ∫ x, pointwiseObj ω lam x (T x) ∂π.fst ≤ _ at h1; rwa [hπ.fst_eq] at h1
      simp_rw [pointwiseObj_def] at hmono
      rw [integral_sub hT_sq_int hT_pot_int, hT_pot_eq,
        integral_sub hπ_sq_int hπ_pot_int, hπ_pot_eq] at hmono
      rw [TauCeti.transportMapCost_def,
        show ∫⁻ x, cHalf (x, T x) ∂ρ = ENNReal.ofReal (∫ x, (T x - x) ^ 2 / 2 ∂ρ) by
          rw [ofReal_integral_eq_lintegral_ofReal hT_sq_int (.of_forall fun _ ↦ by positivity)]
          exact lintegral_congr fun x ↦ by simp only [cHalf, sub_sq_comm],
        show ∫⁻ z, cHalf z ∂π = ENNReal.ofReal (∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 / 2 ∂π) by
          rw [ofReal_integral_eq_lintegral_ofReal hπ_sq_int (.of_forall fun _ ↦ by positivity)]
          exact lintegral_congr fun z ↦ by simp only [cHalf, sub_sq_comm]]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hnot : ¬ MemLp (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2 π := fun hm ↦
        hν2 ((TauCeti.memLp_edist_iff_hasFiniteMoment_of_isCoupling measurable_edist hπ
          (hρ.memLp (x := (0 : ℝ)) measurable_edist_right.aestronglyMeasurable)).mp hm)
      have hr := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π)
        (f := fun z : ℝ × ℝ ↦ edist z.1 z.2) (p := 2) two_ne_zero (by simp)
        measurable_edist.aemeasurable
      rw [show eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2 π = ⊤ from
        by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)] at hr
      rw [show ∫⁻ z, cHalf z ∂π = ⊤ by
        rw [hhalf_eq, lintegral_const_mul' _ _ (by simp),
          show ∫⁻ z : ℝ × ℝ, cSq z ∂π = ⊤ from by simpa [cSq] using hr.symm, ENNReal.mul_top]
        exact ENNReal.inv_ne_zero.mpr (by simp)]
      exact le_top
  exact ⟨⟨(isConstrainedMongeMinimizer_const_mul_iff (a := (2 : ℝ≥0∞)⁻¹)
      (ENNReal.inv_ne_zero.mpr (by simp)) (by simp)).mp (hhalf_eq ▸ hhalf_opt.1),
    (isConstrainedKantorovichMinimizer_const_mul_iff (a := (2 : ℝ≥0∞)⁻¹)
      (ENNReal.inv_ne_zero.mpr (by simp)) (by simp)).mp (hhalf_eq ▸ hhalf_opt.2)⟩, hhalf_opt⟩
end DualOptimality
end Papers.arxiv_2601_06830
