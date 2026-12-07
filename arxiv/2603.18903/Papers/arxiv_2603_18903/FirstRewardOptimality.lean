module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_18903.AuxiliaryMDP
public import PaperLib.Optimization.Control.DiscountedMDP
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal Policy Characterization for Hitting-Time Reward `r̂₁` (Theorem 2.2)

Formalizes Theorem 2.2 (`Final_2.0__October_2025_.tex:713-723`) and Section 3.1 (`lines 747–885`)
of Baldassarri and de Jongh (`arXiv:2603.18903v1`):

1. **Closed-form optimal value function** `optValue1 L lam`: exact rational-power solution of
   the Bellman optimality equations for `auxMDP1 L lam` (equations `(3.1)–(3.4)` and
   `(3.15)–(3.21)`).
2. **Boundary-consistent optimal action correspondence** `optActions1 L`: assigns `{0}` at
   `(L, L)`, `{b₁}` on `i = L` (`j ≤ L - 2`) and `j = 2` (`3 ≤ i ≤ L - 2`), `{b₂}` on `j = L`
   (`i ≤ L - 2`) and `i = 2` (`3 ≤ j ≤ L - 2`), `{b₁', b₂'}` at `(2, 2)`, and `{b₁, b₂}` on
   `3 ≤ i, j ≤ L - 2`.
3. **Bellman optimality verification & characterization** `thm1_optimal_policy_iff`: for all
   `5 ≤ L` and `lam ∈ (0, 1)`, a stationary deterministic policy `d*` is optimal for `r̂₁` if and
   only if `d*(s) ∈ optActions1 L s` for every `s ∈ Ŝ`, together with a boundary availability
   counterexample showing why `b₁` is inadmissible at `(2, 2)`.

## Main declarations

- `Papers.arxiv_2603_18903.stepRatio1`, `Papers.arxiv_2603_18903.optValue1`: Closed-form
  optimal value function `v^*_λ` for `r̂₁`.
- `Papers.arxiv_2603_18903.optActions1`: Boundary-consistent optimal action set `A^*_1(s)`.
- `Papers.arxiv_2603_18903.optActions1_subset_auxAvail`,
  `Papers.arxiv_2603_18903.bellmanOptOp_optValue1_eq`,
  `Papers.arxiv_2603_18903.optimalActions_auxMDP1_eq`,
  `Papers.arxiv_2603_18903.thm1_optimal_policy_iff`: Full characterization of optimal policies
  under `r̂₁`.
- `Papers.arxiv_2603_18903.not_thm1_literal_boundary_example`: Boundary availability
  counterexample at `(2, 2)`.

## Source correspondence

Anchored to `Final_2.0__October_2025_.tex` (`arXiv:2603.18903v1`):
- Theorem 2.2 (lines 713–723): `optActions1`, `thm1_optimal_policy_iff`.
- Section 3.1 (lines 747–885, equations `(3.1)–(3.21)`):
  `optValue1`, `bellmanOptOp_optValue1_eq`, `optimalActions_auxMDP1_eq`.

## Formalization Notes

Theorem 2.2 (lines 716–721) omits `(L, L)` (where `Â(L, L) = {0}`) and assigns `{b₁, b₂}` on
`i = 2` or `j = 2` despite `b₁ ∉ Â(2, j)` and `b₂ ∉ Â(i, 2)` in Section 2.3 (lines 575–585);
`optActions1` intersects with `Â(s)`, while `not_thm1_literal_boundary_example` and
`not_thm1_literal` record the literal boundary incompatibility.
-/

public section

namespace Papers.arxiv_2603_18903

open Optimization
open scoped Papers.arxiv_2603_18903 Papers.arxiv_2603_18903.AuxAction

/-- Geometric step ratio `α(λ) = 5λ / (7 - 2λ)` appearing in the recursive value function
expressions of Section 3.1. -/
noncomputable def stepRatio1 (lam : ℝ) : ℝ :=
  (5 * lam) / (7 - 2 * lam)

theorem stepRatio1_def (lam : ℝ) :
    stepRatio1 lam = (5 * lam) / (7 - 2 * lam) := by rfl

theorem stepRatio1_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < stepRatio1 lam := by
  unfold stepRatio1
  have hden : 0 < 7 - 2 * lam := by linarith
  exact div_pos (by linarith) hden

/-- Closed-form optimal value function `v^*_λ` for the hitting-time reward `r̂₁` on `AuxState L`.
-/
noncomputable def optValue1 (L : ℕ) (lam : ℝ) (s : AuxState L) : ℝ :=
  if s.i = L ∧ s.j = L then
    1 / (1 - lam)
  else if s.i = L then
    (6 * lam / ((1 - lam) * (7 - lam))) * (stepRatio1 lam) ^ (L - 2 - s.j)
  else if s.j = L then
    (6 * lam / ((1 - lam) * (7 - lam))) * (stepRatio1 lam) ^ (L - 2 - s.i)
  else if s.i = 2 ∧ s.j = 2 then
    (lam / (2 - lam)) * (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
      (stepRatio1 lam) ^ (2 * L - 9)
  else
    (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
      (stepRatio1 lam) ^ ((L - 2 - s.i) + (L - 2 - s.j))

theorem optValue1_def (L : ℕ) (lam : ℝ) (s : AuxState L) :
    optValue1 L lam s =
      if s.i = L ∧ s.j = L then
        1 / (1 - lam)
      else if s.i = L then
        (6 * lam / ((1 - lam) * (7 - lam))) * (stepRatio1 lam) ^ (L - 2 - s.j)
      else if s.j = L then
        (6 * lam / ((1 - lam) * (7 - lam))) * (stepRatio1 lam) ^ (L - 2 - s.i)
      else if s.i = 2 ∧ s.j = 2 then
        (lam / (2 - lam)) * (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
          (stepRatio1 lam) ^ (2 * L - 9)
      else
        (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
          (stepRatio1 lam) ^ ((L - 2 - s.i) + (L - 2 - s.j)) := by rfl

theorem optValue1_swap (L : ℕ) (lam : ℝ) (s : AuxState L) :
    optValue1 L lam s.swap = optValue1 L lam s := by
  unfold optValue1
  simp only [AuxState.i_swap, AuxState.j_swap]
  by_cases hi : s.i = L <;> by_cases hj : s.j = L <;>
    by_cases hi2 : s.i = 2 <;> by_cases hj2 : s.j = 2 <;>
    simp_all [add_comm]

/-- Boundary-consistent optimal action set `A^*_1(i, j)` for `r̂₁`, matching Theorem 2.2 on
`3 ≤ i, j ≤ L - 2` and respecting the availability constraints of Section 2.3 (lines 575–585) on
`i = 2`, `j = 2`, and `(L, L)`. -/
def optActions1 (L : ℕ) (s : AuxState L) : Finset AuxAction :=
  if s.i = L ∧ s.j = L then {AuxAction.zero}
  else if s.i = L then {AuxAction.b1}
  else if s.j = L then {AuxAction.b2}
  else if s.i = 2 ∧ s.j = 2 then {AuxAction.b1', AuxAction.b2'}
  else if s.i = 2 then {AuxAction.b2}
  else if s.j = 2 then {AuxAction.b1}
  else {AuxAction.b1, AuxAction.b2}

theorem optActions1_def (L : ℕ) (s : AuxState L) :
    optActions1 L s =
      if s.i = L ∧ s.j = L then {AuxAction.zero}
      else if s.i = L then {AuxAction.b1}
      else if s.j = L then {AuxAction.b2}
      else if s.i = 2 ∧ s.j = 2 then {AuxAction.b1', AuxAction.b2'}
      else if s.i = 2 then {AuxAction.b2}
      else if s.j = 2 then {AuxAction.b1}
      else {AuxAction.b1, AuxAction.b2} := by rfl

theorem optActions1_nonempty (L : ℕ) (s : AuxState L) :
    (optActions1 L s).Nonempty := by
  unfold optActions1
  split_ifs <;> simp

theorem optActions1_subset_auxAvail (L : ℕ) (s : AuxState L) :
    optActions1 L s ⊆ auxAvail L s := by
  unfold optActions1
  rw [auxAvail_def]
  split_ifs <;> simp [Finset.insert_subset_iff]

private theorem sum_optValue1_auxTrans_zero {L : ℕ} (s : AuxState L) (v : AuxState L → ℝ) :
    ∑ s' : AuxState L, auxTrans L s .zero s' * v s' = v s := by
  simp

private theorem sum_optValue1_auxTrans_b1 {L : ℕ} (hL : 5 ≤ L) {s : AuxState L}
    (hjL2 : s.j ≤ L - 2) (v : AuxState L → ℝ) :
    ∑ s' : AuxState L, auxTrans L s .b1 s' * v s' =
      if hj : s.j = L - 2 then
        (1 / 7 : ℝ) * v s +
          (6 / 7 : ℝ) * v (AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L))
      else
        (2 / 7 : ℝ) * v s +
          (5 / 7 : ℝ) * v (AuxState.mk' s.i (s.j + 1) s.i_mem
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega))) := by
  have hj2 := s.two_le_j (by omega)
  simp only [auxTrans_b1_apply]
  split_ifs with hj
  · let t := AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)
    have hst : t ≠ s := by
      intro h; have : t.j = s.j := congrArg AuxState.j h; simp [t] at this; omega
    have hcongr : ∀ s' : AuxState L,
        (if s' = s then (1 / 7 : ℝ) else if s'.i = s.i ∧ s'.j = L then 6 / 7 else 0) * v s' =
        (if s' = s then (1 / 7 : ℝ) * v s else 0) +
          (if s' = t then (6 / 7 : ℝ) * v t else 0) := by
      intro s'
      have heq : (s'.i = s.i ∧ s'.j = L) ↔ s' = t := by
        constructor
        · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
        · intro h; subst h; simp [t]
      simp_rw [heq]
      split_ifs <;> simp_all
    simp_rw [hcongr, Finset.sum_add_distrib]
    simp
    rfl
  · let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 (by omega))
    have hst : t ≠ s := by
      intro h; have : t.j = s.j := congrArg AuxState.j h; simp [t] at this
    have hcongr : ∀ s' : AuxState L,
        (if s' = s then (2 / 7 : ℝ) else if s'.i = s.i ∧ s'.j = s.j + 1 then 5 / 7 else 0) *
          v s' =
        (if s' = s then (2 / 7 : ℝ) * v s else 0) +
          (if s' = t then (5 / 7 : ℝ) * v t else 0) := by
      intro s'
      have heq : (s'.i = s.i ∧ s'.j = s.j + 1) ↔ s' = t := by
        constructor
        · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
        · intro h; subst h; simp [t]
      simp_rw [heq]
      split_ifs <;> simp_all
    simp_rw [hcongr, Finset.sum_add_distrib]
    simp
    rfl

private theorem sum_optValue1_auxTrans_b1' {L : ℕ} (hL : 5 ≤ L) {s : AuxState L}
    (hiL2 : s.i ≤ L - 2) (hjL2 : s.j ≤ L - 2) (v : AuxState L → ℝ) :
    ∑ s' : AuxState L, auxTrans L s .b1' s' * v s' =
      if hj : s.j = L - 2 then
        (1 / 3 : ℝ) * v s +
          (2 / 3 : ℝ) * v (AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L))
      else if hij : s.i ≤ s.j then
        (1 / 2 : ℝ) * v s +
          (1 / 2 : ℝ) * v (AuxState.mk' s.i (s.j + 1) s.i_mem
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega)))
      else
        (1 / 2 : ℝ) * v s +
          (1 / 3 : ℝ) * v (AuxState.mk' s.i (s.j + 1) s.i_mem
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega))) +
          (1 / 6 : ℝ) * v (AuxState.mk' (s.i - 1) (s.j + 1)
            (sub_one_mem_auxIndexSet (by have := s.two_le_j (by omega); omega) hiL2)
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega))) := by
  have hj2 := s.two_le_j (by omega)
  simp only [auxTrans_b1'_apply]
  split_ifs with hj hij
  · let t := AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)
    have hst : t ≠ s := by
      intro h; have : t.j = s.j := congrArg AuxState.j h; simp [t] at this; omega
    have hcongr : ∀ s' : AuxState L,
        (if s' = s then (1 / 3 : ℝ) else if s'.i = s.i ∧ s'.j = L then 2 / 3 else 0) * v s' =
        (if s' = s then (1 / 3 : ℝ) * v s else 0) +
          (if s' = t then (2 / 3 : ℝ) * v t else 0) := by
      intro s'
      have heq : (s'.i = s.i ∧ s'.j = L) ↔ s' = t := by
        constructor
        · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
        · intro h; subst h; simp [t]
      simp_rw [heq]
      split_ifs <;> simp_all
    simp_rw [hcongr, Finset.sum_add_distrib]
    simp
    rfl
  · let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 (by omega))
    have hst : t ≠ s := by
      intro h; have : t.j = s.j := congrArg AuxState.j h; simp [t] at this
    have hcongr : ∀ s' : AuxState L,
        (if s' = s then (1 / 2 : ℝ) else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 2 else 0) *
          v s' =
        (if s' = s then (1 / 2 : ℝ) * v s else 0) +
          (if s' = t then (1 / 2 : ℝ) * v t else 0) := by
      intro s'
      have heq : (s'.i = s.i ∧ s'.j = s.j + 1) ↔ s' = t := by
        constructor
        · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
        · intro h; subst h; simp [t]
      simp_rw [heq]
      split_ifs <;> simp_all
    simp_rw [hcongr, Finset.sum_add_distrib]
    simp
    rfl
  · let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 (by omega))
    let u := AuxState.mk' (s.i - 1) (s.j + 1)
      (sub_one_mem_auxIndexSet (by omega) hiL2) (add_one_mem_auxIndexSet hj2 (by omega))
    have hst : t ≠ s := by intro h; have : t.j = s.j := congrArg AuxState.j h; simp [t] at this
    have hsu : u ≠ s := by intro h; have : u.j = s.j := congrArg AuxState.j h; simp [u] at this
    have htu : u ≠ t := by
      intro h; have : u.i = t.i := congrArg AuxState.i h; simp [u, t] at this; omega
    have hcongr : ∀ s' : AuxState L,
        (if s' = s then (1 / 2 : ℝ)
         else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 3
         else if s'.i = s.i - 1 ∧ s'.j = s.j + 1 then 1 / 6
         else 0) * v s' =
        (if s' = s then (1 / 2 : ℝ) * v s else 0) +
          (if s' = t then (1 / 3 : ℝ) * v t else 0) +
          (if s' = u then (1 / 6 : ℝ) * v u else 0) := by
      intro s'
      have heq1 : (s'.i = s.i ∧ s'.j = s.j + 1) ↔ s' = t := by
        constructor
        · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
        · intro h; subst h; simp [t]
      have heq2 : (s'.i = s.i - 1 ∧ s'.j = s.j + 1) ↔ s' = u := by
        constructor
        · intro ⟨h1, h2⟩; ext <;> simp [u, h1, h2]
        · intro h; subst h; simp [u]
      simp_rw [heq1, heq2]
      split_ifs <;> simp_all
    simp_rw [hcongr, Finset.sum_add_distrib]
    simp
    rfl

private theorem optValue1_b1_eq {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi3 : 3 ≤ s.i) (hjL2 : s.j ≤ L - 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1 = optValue1 L lam s := by
  have h1m : 1 - lam ≠ 0 := by linarith
  have h7m : 7 - lam ≠ 0 := by linarith
  have h72m : 7 - 2 * lam ≠ 0 := by linarith
  have h72m' : 7 - lam * 2 ≠ 0 := by linarith
  have hi_ne_2 : s.i ≠ 2 := by omega
  simp only [DiscountedMDP.qValue_apply, auxMDP1_reward, auxMDP1_discount, auxMDP1_trans]
  rw [sum_optValue1_auxTrans_b1 hL hjL2]
  have hnotLL : ¬(s.i = L ∧ s.j = L) := by omega
  simp only [auxReward1_apply, hnotLL, ↓reduceIte, zero_add]
  split_ifs with hj
  · have hL2_ne_L : L - 2 ≠ L := by omega
    by_cases hiL : s.i = L
    · unfold optValue1
      simp [hj, hiL, hL2_ne_L]
      field_simp
      ring
    · unfold optValue1
      simp [hj, hiL, hL2_ne_L, hi_ne_2]
      field_simp
      ring
  · have hjL3 : s.j ≤ L - 3 := by omega
    have hj_ne_L : s.j ≠ L := by omega
    have hj1_ne_L : s.j + 1 ≠ L := by omega
    have hexp : L - 2 - s.j = (L - 2 - (s.j + 1)) + 1 := by omega
    by_cases hiL : s.i = L
    · unfold optValue1
      simp [hiL, hj_ne_L, hj1_ne_L, hexp, pow_succ, stepRatio1]
      field_simp
      ring
    · have hexp' : (L - 2 - s.i) + (L - 2 - s.j) =
          ((L - 2 - s.i) + (L - 2 - (s.j + 1))) + 1 := by omega
      unfold optValue1
      simp [hiL, hj_ne_L, hj1_ne_L, hi_ne_2, hexp', pow_succ, stepRatio1]
      field_simp
      ring

private theorem optValue1_b1'_strict_lt_b1 {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi3 : 3 ≤ s.i) (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1' <
      (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1 := by
  rw [optValue1_b1_eq hL hlam0 hlam1 hi3 hjL2]
  have h1m : 0 < 1 - lam := by linarith
  have h7m : 0 < 7 - lam := by linarith
  have h72m : 0 < 7 - 2 * lam := by linarith
  have h72m' : 7 - lam * 2 ≠ 0 := by linarith
  have hα : 0 < stepRatio1 lam := stepRatio1_pos hlam0 hlam1
  simp only [DiscountedMDP.qValue_apply, auxMDP1_reward, auxMDP1_discount, auxMDP1_trans]
  rw [sum_optValue1_auxTrans_b1' hL hiL2 hjL2]
  have hnotLL : ¬(s.i = L ∧ s.j = L) := by omega
  have hi_ne_L : s.i ≠ L := by omega
  have hi_ne_2 : s.i ≠ 2 := by omega
  simp only [auxReward1_apply, hnotLL, ↓reduceIte, zero_add]
  split_ifs with hj hij
  · have hL2_ne_L : L - 2 ≠ L := by omega
    have hdiff :
        (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ (L - 2 - s.i) -
          lam * (1 / 3 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
            stepRatio1 lam ^ (L - 2 - s.i)) +
            2 / 3 * ((6 * lam / ((1 - lam) * (7 - lam))) *
              stepRatio1 lam ^ (L - 2 - s.i))) =
        (8 * lam ^ 2 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2)) *
          stepRatio1 lam ^ (L - 2 - s.i) := by
      field_simp
      ring
    have hpos : 0 < (8 * lam ^ 2 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2)) *
        stepRatio1 lam ^ (L - 2 - s.i) :=
      mul_pos (div_pos (by positivity) (by positivity)) (pow_pos hα _)
    unfold optValue1
    simp only [hj, hi_ne_L, hL2_ne_L, hi_ne_2, AuxState.i_mk', AuxState.j_mk', false_and,
      and_false, ↓reduceIte, Nat.sub_self]
    ring_nf at hdiff hpos ⊢
    linarith
  · have hjL3 : s.j ≤ L - 3 := by omega
    have hj_ne_L : s.j ≠ L := by omega
    have hj1_ne_L : s.j + 1 ≠ L := by omega
    have hexp : (L - 2 - s.i) + (L - 2 - s.j) =
        ((L - 2 - s.i) + (L - 2 - (s.j + 1))) + 1 := by omega
    set k := (L - 2 - s.i) + (L - 2 - (s.j + 1))
    have hdiff :
        (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * (stepRatio1 lam ^ k * stepRatio1 lam) -
          lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
            (stepRatio1 lam ^ k * stepRatio1 lam)) +
            1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ k)) =
        (54 * lam ^ 3 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2 * (7 - 2 * lam))) *
          stepRatio1 lam ^ k := by
      have hfac :
          (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * (stepRatio1 lam ^ k * stepRatio1 lam) -
            lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
              (stepRatio1 lam ^ k * stepRatio1 lam)) +
              1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ k)) =
          ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam -
            lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam) +
              1 / 2 * (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)))) * stepRatio1 lam ^ k := by
        ring
      rw [hfac]
      congr 1
      unfold stepRatio1
      field_simp
      ring
    have hpos : 0 < (54 * lam ^ 3 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2 * (7 - 2 * lam))) *
        stepRatio1 lam ^ k :=
      mul_pos (div_pos (by positivity) (by positivity)) (pow_pos hα _)
    unfold optValue1
    simp only [hi_ne_L, hj_ne_L, hj1_ne_L, hi_ne_2, AuxState.i_mk', AuxState.j_mk', false_and,
      ↓reduceIte, hexp, pow_succ]
    rw [show (L - 2 - s.i) + (L - 2 - (s.j + 1)) = k from rfl]
    ring_nf at hdiff hpos ⊢
    linarith
  · have hj2 := s.two_le_j (by omega)
    have hjL3 : s.j ≤ L - 3 := by omega
    have hj_ne_L : s.j ≠ L := by omega
    have hj1_ne_L : s.j + 1 ≠ L := by omega
    have hi1_ne_L : s.i - 1 ≠ L := by omega
    have hj1_ne_2 : s.j + 1 ≠ 2 := by omega
    have hexp1 : (L - 2 - s.i) + (L - 2 - s.j) =
        ((L - 2 - s.i) + (L - 2 - (s.j + 1))) + 1 := by omega
    have hexp2 : (L - 2 - (s.i - 1)) + (L - 2 - (s.j + 1)) =
        ((L - 2 - s.i) + (L - 2 - (s.j + 1))) + 1 := by omega
    set k := (L - 2 - s.i) + (L - 2 - (s.j + 1))
    have hdiff :
        (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * (stepRatio1 lam ^ k * stepRatio1 lam) -
          lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
            (stepRatio1 lam ^ k * stepRatio1 lam)) +
            1 / 3 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ k) +
            1 / 6 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
              (stepRatio1 lam ^ k * stepRatio1 lam))) =
        (96 * lam ^ 3 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2 * (7 - 2 * lam))) *
          stepRatio1 lam ^ k := by
      have hfac :
          (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * (stepRatio1 lam ^ k * stepRatio1 lam) -
            lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
              (stepRatio1 lam ^ k * stepRatio1 lam)) +
              1 / 3 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ k) +
              1 / 6 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
                (stepRatio1 lam ^ k * stepRatio1 lam))) =
          ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam -
            lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam) +
              1 / 3 * (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) +
              1 / 6 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam))) *
            stepRatio1 lam ^ k := by
        ring
      rw [hfac]
      congr 1
      unfold stepRatio1
      field_simp
      ring
    have hpos : 0 < (96 * lam ^ 3 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2 * (7 - 2 * lam))) *
        stepRatio1 lam ^ k :=
      mul_pos (div_pos (by positivity) (by positivity)) (pow_pos hα _)
    unfold optValue1
    simp only [hi_ne_L, hj_ne_L, hj1_ne_L, hi1_ne_L, hi_ne_2, hj1_ne_2, AuxState.i_mk',
      AuxState.j_mk', false_and, and_false, ↓reduceIte, hexp1, hexp2, pow_succ]
    rw [show (L - 2 - s.i) + (L - 2 - (s.j + 1)) = k from rfl]
    ring_nf at hdiff hpos ⊢
    linarith

private theorem qValue_auxMDP1_swap (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (s : AuxState L) (a : AuxAction) :
    (auxMDP1 L lam hL hlam0 hlam1).qValue (optValue1 L lam) s.swap a.swap =
      (auxMDP1 L lam hL hlam0 hlam1).qValue (optValue1 L lam) s a := by
  simp only [DiscountedMDP.qValue_apply, auxMDP1_reward, auxMDP1_discount, auxMDP1_trans,
    auxReward1_swap]
  congr 2
  refine (Fintype.sum_bijective AuxState.swap
    (Function.Involutive.bijective AuxState.swap_swap) _ _ fun s' ↦ ?_).symm
  rw [auxTrans_swap, optValue1_swap]

private theorem optValue1_b2_eq {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2) (hj3 : 3 ≤ s.j) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2 = optValue1 L lam s := by
  have h1 := optValue1_b1_eq hL hlam0 hlam1 (s := s.swap)
    (by simpa using hj3) (by simpa using hiL2)
  have h2 := qValue_auxMDP1_swap L lam hL hlam0.le hlam1 s .b2
  simp only [AuxAction.swap_b2, optValue1_swap] at h1 h2
  linarith

private theorem optValue1_b2'_strict_lt_b2 {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2) (hj3 : 3 ≤ s.j)
    (hjL2 : s.j ≤ L - 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2' <
      (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2 := by
  have h1 := optValue1_b1'_strict_lt_b1 hL hlam0 hlam1 (s := s.swap)
    (by simpa using hj3) (by simpa using hjL2) (by simpa using hiL2)
  have h2 := qValue_auxMDP1_swap L lam hL hlam0.le hlam1 s .b2'
  have h3 := qValue_auxMDP1_swap L lam hL hlam0.le hlam1 s .b2
  simp only [AuxAction.swap_b2', AuxAction.swap_b2] at h2 h3
  linarith

private theorem optValue1_b2'_strict_lt_b1 {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi3 : 3 ≤ s.i) (hiL2 : s.i ≤ L - 2)
    (hj3 : 3 ≤ s.j) (hjL2 : s.j ≤ L - 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2' <
      (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1 := by
  rw [optValue1_b1_eq hL hlam0 hlam1 hi3 hjL2, ← optValue1_b2_eq hL hlam0 hlam1 hiL2 hj3]
  exact optValue1_b2'_strict_lt_b2 hL hlam0 hlam1 hiL2 hj3 hjL2

private theorem optValue1_b1'_strict_lt_b2_of_two {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi2 : s.i = 2) (hj3 : 3 ≤ s.j)
    (hjL2 : s.j ≤ L - 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1' <
      (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2 := by
  have hiL2 : s.i ≤ L - 2 := by omega
  rw [optValue1_b2_eq hL hlam0 hlam1 hiL2 hj3]
  have h1m : 0 < 1 - lam := by linarith
  have h7m : 0 < 7 - lam := by linarith
  have h72m : 0 < 7 - 2 * lam := by linarith
  have h72m' : 7 - lam * 2 ≠ 0 := by linarith
  have hα : 0 < stepRatio1 lam := stepRatio1_pos hlam0 hlam1
  simp only [DiscountedMDP.qValue_apply, auxMDP1_reward, auxMDP1_discount, auxMDP1_trans]
  rw [sum_optValue1_auxTrans_b1' hL hiL2 hjL2]
  have hnotLL : ¬(s.i = L ∧ s.j = L) := by omega
  have hi_ne_L : s.i ≠ L := by omega
  have hj_ne_2 : s.j ≠ 2 := by omega
  simp only [auxReward1_apply, hnotLL, ↓reduceIte, zero_add]
  split_ifs with hj hij
  · have hL2_ne_L : L - 2 ≠ L := by omega
    have hL2_ne_2 : L - 2 ≠ 2 := by omega
    have hdiff :
        (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ (L - 2 - s.i) -
          lam * (1 / 3 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
            stepRatio1 lam ^ (L - 2 - s.i)) +
            2 / 3 * ((6 * lam / ((1 - lam) * (7 - lam))) *
              stepRatio1 lam ^ (L - 2 - s.i))) =
        (8 * lam ^ 2 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2)) *
          stepRatio1 lam ^ (L - 2 - s.i) := by
      field_simp
      ring
    have hpos : 0 < (8 * lam ^ 2 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2)) *
        stepRatio1 lam ^ (L - 2 - s.i) :=
      mul_pos (div_pos (by positivity) (by positivity)) (pow_pos hα _)
    unfold optValue1
    simp only [hj, hi_ne_L, hL2_ne_L, hL2_ne_2, AuxState.i_mk', AuxState.j_mk', false_and,
      and_false, ↓reduceIte, Nat.sub_self]
    ring_nf at hdiff hpos ⊢
    linarith
  · have hjL3 : s.j ≤ L - 3 := by omega
    have hj_ne_L : s.j ≠ L := by omega
    have hj1_ne_L : s.j + 1 ≠ L := by omega
    have hj1_ne_2 : s.j + 1 ≠ 2 := by omega
    have hexp : (L - 2 - s.i) + (L - 2 - s.j) =
        ((L - 2 - s.i) + (L - 2 - (s.j + 1))) + 1 := by omega
    set k := (L - 2 - s.i) + (L - 2 - (s.j + 1))
    have hdiff :
        (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * (stepRatio1 lam ^ k * stepRatio1 lam) -
          lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
            (stepRatio1 lam ^ k * stepRatio1 lam)) +
            1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ k)) =
        (54 * lam ^ 3 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2 * (7 - 2 * lam))) *
          stepRatio1 lam ^ k := by
      have hfac :
          (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * (stepRatio1 lam ^ k * stepRatio1 lam) -
            lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) *
              (stepRatio1 lam ^ k * stepRatio1 lam)) +
              1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam ^ k)) =
          ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam -
            lam * (1 / 2 * ((36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)) * stepRatio1 lam) +
              1 / 2 * (36 * lam ^ 2 / ((1 - lam) * (7 - lam) ^ 2)))) * stepRatio1 lam ^ k := by
        ring
      rw [hfac]
      congr 1
      unfold stepRatio1
      field_simp
      ring
    have hpos : 0 < (54 * lam ^ 3 * (1 - lam) / ((1 - lam) * (7 - lam) ^ 2 * (7 - 2 * lam))) *
        stepRatio1 lam ^ k :=
      mul_pos (div_pos (by positivity) (by positivity)) (pow_pos hα _)
    unfold optValue1
    simp only [hi_ne_L, hj_ne_L, hj1_ne_L, hj_ne_2, hj1_ne_2, AuxState.i_mk', AuxState.j_mk',
      and_false, ↓reduceIte, hexp, pow_succ]
    rw [show (L - 2 - s.i) + (L - 2 - (s.j + 1)) = k from rfl]
    ring_nf at hdiff hpos ⊢
    linarith
  · omega

private theorem optValue1_b2'_strict_lt_b1_of_two {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi3 : 3 ≤ s.i) (hiL2 : s.i ≤ L - 2)
    (hj2 : s.j = 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2' <
      (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1 := by
  have h1 := optValue1_b1'_strict_lt_b2_of_two hL hlam0 hlam1 (s := s.swap)
    (by simpa using hj2) (by simpa using hi3) (by simpa using hiL2)
  have h2 := qValue_auxMDP1_swap L lam hL hlam0.le hlam1 s .b2'
  have h3 := qValue_auxMDP1_swap L lam hL hlam0.le hlam1 s .b1
  simp only [AuxAction.swap_b2', AuxAction.swap_b1] at h2 h3
  linarith

private theorem optValue1_at_two_two {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi2 : s.i = 2) (hj2 : s.j = 2) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1' = optValue1 L lam s ∧
      (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2' = optValue1 L lam s := by
  have hiL2 : s.i ≤ L - 2 := by omega
  have hjL2 : s.j ≤ L - 2 := by omega
  have h2_ne_L : (2 : ℕ) ≠ L := by omega
  have h3_ne_L : (3 : ℕ) ≠ L := by omega
  have h2_ne_L2 : (2 : ℕ) ≠ L - 2 := by omega
  have h1m : 1 - lam ≠ 0 := by linarith
  have h2m : 2 - lam ≠ 0 := by linarith
  have h7m : 7 - lam ≠ 0 := by linarith
  have h72m : 7 - 2 * lam ≠ 0 := by linarith
  have h72m' : 7 - lam * 2 ≠ 0 := by linarith
  have hexp : (L - 2 - 2) + (L - 2 - 3) = 2 * L - 9 := by omega
  have hnotLL : ¬(s.i = L ∧ s.j = L) := by omega
  have hb1' : (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b1' =
      optValue1 L lam s := by
    simp only [DiscountedMDP.qValue_apply, auxMDP1_reward, auxMDP1_discount, auxMDP1_trans,
      auxReward1_apply, hnotLL, ↓reduceIte, zero_add]
    rw [sum_optValue1_auxTrans_b1' hL hiL2 hjL2]
    unfold optValue1
    simp [hi2, hj2, h2_ne_L, h3_ne_L, h2_ne_L2, hexp, stepRatio1]
    field_simp
    ring
  have hb2' : (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s .b2' =
      optValue1 L lam s := by
    have hsw : s.swap = s := by apply AuxState.ext <;> simp [hi2, hj2]
    have hq := qValue_auxMDP1_swap L lam hL hlam0.le hlam1 s .b2'
    simp only [AuxAction.swap_b2', hsw] at hq
    linarith
  exact ⟨hb1', hb2'⟩

/-- Every action `a ∈ optActions1 L s` achieves `Q_{optValue1}(s, a) = optValue1(s)`. -/
theorem qValue_optValue1_eq_of_mem {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (s : AuxState L) {a : AuxAction} (ha : a ∈ optActions1 L s) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s a = optValue1 L lam s := by
  unfold optActions1 at ha
  split_ifs at ha with h1 h2 h3 h4 h5 h6
  · simp only [Finset.mem_singleton] at ha; subst ha
    have h1m : 1 - lam ≠ 0 := by linarith
    simp only [DiscountedMDP.qValue_apply, auxMDP1_reward, auxMDP1_discount, auxMDP1_trans,
      auxReward1_apply, h1, and_self, ↓reduceIte, auxTrans_zero_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    unfold optValue1
    simp only [h1, and_self, ↓reduceIte]
    field_simp
    ring
  · simp only [Finset.mem_singleton] at ha; subst ha
    have hjL2 : s.j ≤ L - 2 := by
      rcases s.j_eq_L_or_le_sub_two with hjL | hjL
      · exact absurd ⟨h2, hjL⟩ h1
      · exact hjL
    exact optValue1_b1_eq hL hlam0 hlam1 (by omega) hjL2
  · simp only [Finset.mem_singleton] at ha; subst ha
    have hiL2 : s.i ≤ L - 2 := by
      rcases s.i_eq_L_or_le_sub_two with hiL | hiL
      · exact absurd hiL h2
      · exact hiL
    exact optValue1_b2_eq hL hlam0 hlam1 hiL2 (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (optValue1_at_two_two hL hlam0 hlam1 h4.1 h4.2).1
    · exact (optValue1_at_two_two hL hlam0 hlam1 h4.1 h4.2).2
  · simp only [Finset.mem_singleton] at ha; subst ha
    have hj_ne_2 : s.j ≠ 2 := fun hj2 ↦ h4 ⟨h5, hj2⟩
    have hj2 := s.two_le_j (by omega)
    have hjL2 : s.j ≤ L - 2 := by
      rcases s.j_eq_L_or_le_sub_two with hjL | hjL
      · exact absurd hjL h3
      · exact hjL
    exact optValue1_b2_eq hL hlam0 hlam1 (by omega) (by omega)
  · simp only [Finset.mem_singleton] at ha; subst ha
    have hi_ne_2 : s.i ≠ 2 := fun hi2 ↦ h4 ⟨hi2, h6⟩
    have hi2 := s.two_le_i (by omega)
    have hiL2 : s.i ≤ L - 2 := by
      rcases s.i_eq_L_or_le_sub_two with hiL | hiL
      · exact absurd hiL h2
      · exact hiL
    exact optValue1_b1_eq hL hlam0 hlam1 (by omega) (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    have hi2 := s.two_le_i (by omega)
    have hj2 := s.two_le_j (by omega)
    have hiL2 : s.i ≤ L - 2 := by
      rcases s.i_eq_L_or_le_sub_two with hiL | hiL
      · exact absurd hiL h2
      · exact hiL
    have hjL2 : s.j ≤ L - 2 := by
      rcases s.j_eq_L_or_le_sub_two with hjL | hjL
      · exact absurd hjL h3
      · exact hjL
    rcases ha with rfl | rfl
    · exact optValue1_b1_eq hL hlam0 hlam1 (by omega) hjL2
    · exact optValue1_b2_eq hL hlam0 hlam1 hiL2 (by omega)

/-- Every available action `a ∈ Â(s) \ optActions1 L s` is strictly suboptimal for `optValue1`. -/
theorem qValue_optValue1_lt_of_not_mem {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (s : AuxState L) {a : AuxAction}
    (hav : a ∈ auxAvail L s) (hnot : a ∉ optActions1 L s) :
    (auxMDP1 L lam hL hlam0.le hlam1).qValue (optValue1 L lam) s a < optValue1 L lam s := by
  unfold optActions1 at hnot
  rw [auxAvail_def] at hav
  split_ifs at hnot hav with h1 h2 h3 h4 h5 h6
  · exact absurd hav hnot
  · exact absurd hav hnot
  · exact absurd hav hnot
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hav hnot
    rcases hav with rfl | rfl
    · exact absurd rfl hnot.1
    · exact absurd rfl hnot.2
  · have hj_ne_2 : s.j ≠ 2 := fun hj2 ↦ h4 ⟨h5, hj2⟩
    have hj2 := s.two_le_j (by omega)
    have hjL2 : s.j ≤ L - 2 := by
      rcases s.j_eq_L_or_le_sub_two with hjL | hjL
      · exact absurd hjL h3
      · exact hjL
    have hj3 : 3 ≤ s.j := by omega
    have hiL2 : s.i ≤ L - 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hav hnot
    rw [← optValue1_b2_eq hL hlam0 hlam1 hiL2 hj3]
    rcases hav with rfl | rfl | rfl
    · exact optValue1_b1'_strict_lt_b2_of_two hL hlam0 hlam1 h5 hj3 hjL2
    · exact absurd rfl hnot
    · exact optValue1_b2'_strict_lt_b2 hL hlam0 hlam1 hiL2 hj3 hjL2
  · have hi_ne_2 : s.i ≠ 2 := fun hi2 ↦ h4 ⟨hi2, h6⟩
    have hi2 := s.two_le_i (by omega)
    have hiL2 : s.i ≤ L - 2 := by
      rcases s.i_eq_L_or_le_sub_two with hiL | hiL
      · exact absurd hiL h2
      · exact hiL
    have hi3 : 3 ≤ s.i := by omega
    have hjL2 : s.j ≤ L - 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hav hnot
    rw [← optValue1_b1_eq hL hlam0 hlam1 hi3 hjL2]
    rcases hav with rfl | rfl | rfl
    · exact absurd rfl hnot
    · exact optValue1_b1'_strict_lt_b1 hL hlam0 hlam1 hi3 hiL2 hjL2
    · exact optValue1_b2'_strict_lt_b1_of_two hL hlam0 hlam1 hi3 hiL2 h6
  · have hiL2 : s.i ≤ L - 2 := by
      rcases s.i_eq_L_or_le_sub_two with hiL | hiL
      · exact absurd hiL h2
      · exact hiL
    have hjL2 : s.j ≤ L - 2 := by
      rcases s.j_eq_L_or_le_sub_two with hjL | hjL
      · exact absurd hjL h3
      · exact hjL
    have hi2 := s.two_le_i (by omega)
    have hj2 := s.two_le_j (by omega)
    have hi3 : 3 ≤ s.i := by omega
    have hj3 : 3 ≤ s.j := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hav hnot
    rw [← optValue1_b1_eq hL hlam0 hlam1 hi3 hjL2]
    rcases hav with rfl | rfl | rfl | rfl
    · exact absurd rfl hnot.1
    · exact optValue1_b1'_strict_lt_b1 hL hlam0 hlam1 hi3 hiL2 hjL2
    · exact absurd rfl hnot.2
    · exact optValue1_b2'_strict_lt_b1 hL hlam0 hlam1 hi3 hiL2 hj3 hjL2

/-- `optValue1 L lam` solves the Bellman optimality equation `T^* v = v` for `auxMDP1 L lam`. -/
theorem bellmanOptOp_optValue1_eq {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    (auxMDP1 L lam hL hlam0.le hlam1).bellmanOptOp (optValue1 L lam) = optValue1 L lam := by
  ext s
  apply le_antisymm
  · rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_le_iff]
    intro a ha
    rw [auxMDP1_avail] at ha
    by_cases hmem : a ∈ optActions1 L s
    · exact (qValue_optValue1_eq_of_mem hL hlam0 hlam1 s hmem).le
    · exact (qValue_optValue1_lt_of_not_mem hL hlam0 hlam1 s ha hmem).le
  · obtain ⟨a, ha⟩ := optActions1_nonempty L s
    rw [← qValue_optValue1_eq_of_mem hL hlam0 hlam1 s ha]
    refine (auxMDP1 L lam hL hlam0.le hlam1).qValue_le_bellmanOptOp _ ?_
    rw [auxMDP1_avail]
    exact optActions1_subset_auxAvail L s ha

/-- Exact identification of the Bellman-optimal action set for `r̂₁`:
`A^*_{v^*_λ}(s) = optActions1 L s` at every state `s ∈ Ŝ`. -/
theorem optimalActions_auxMDP1_eq {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (s : AuxState L) :
    (auxMDP1 L lam hL hlam0.le hlam1).optimalActions (optValue1 L lam) s = optActions1 L s := by
  have hbell := congrFun (bellmanOptOp_optValue1_eq hL hlam0 hlam1) s
  ext a
  rw [DiscountedMDP.mem_optimalActions_iff, auxMDP1_avail, hbell]
  constructor
  · intro ⟨hav, hq⟩
    by_contra hnot
    linarith [qValue_optValue1_lt_of_not_mem hL hlam0 hlam1 s hav hnot]
  · intro hmem
    exact ⟨optActions1_subset_auxAvail L s hmem, qValue_optValue1_eq_of_mem hL hlam0 hlam1 s hmem⟩

/-- **Theorem 2.2 (`Final_2.0__October_2025_.tex:713-723`)** — Exact characterization of optimal
policies for the efficiency reward `r̂₁`: for all `5 ≤ L` and `λ ∈ (0, 1)`, a stationary
deterministic decision rule `d* : AuxState L → AuxAction` is optimal in `auxMDP1 L λ` if and
only if `d*(s) ∈ optActions1 L s` for every state `s ∈ Ŝ` (with optimal value function
`optValue1 L λ`). -/
theorem thm1_optimal_policy_iff {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (dStar : AuxState L → AuxAction) :
    (auxMDP1 L lam hL hlam0.le hlam1).IsOptimal dStar ↔ ∀ s, dStar s ∈ optActions1 L s := by
  constructor
  · intro hopt s
    have hdPol : (auxMDP1 L lam hL hlam0.le hlam1).IsPolicy dStar :=
      ((auxMDP1 L lam hL hlam0.le hlam1).isOptimal_iff dStar).mp hopt |>.1
    have hmem := ((auxMDP1 L lam hL hlam0.le hlam1).isOptimal_iff_of_bellmanOptOp_eq
      (bellmanOptOp_optValue1_eq hL hlam0 hlam1) hdPol).mp hopt s
    rwa [optimalActions_auxMDP1_eq hL hlam0 hlam1 s] at hmem
  · intro hmem
    have hdPol : (auxMDP1 L lam hL hlam0.le hlam1).IsPolicy dStar := by
      rw [DiscountedMDP.isPolicy_iff, auxMDP1_avail]
      exact fun s ↦ optActions1_subset_auxAvail L s (hmem s)
    refine ((auxMDP1 L lam hL hlam0.le hlam1).isOptimal_iff_of_bellmanOptOp_eq
      (bellmanOptOp_optValue1_eq hL hlam0 hlam1) hdPol).mpr fun s ↦ ?_
    rw [optimalActions_auxMDP1_eq hL hlam0 hlam1 s]
    exact hmem s

/-- Boundary counterexample to the literal formula of Theorem 2.2
(`Final_2.0__October_2025_.tex:720`): for `L = 5` and `s = (2, 2)`, the literal set `{b₁, b₂}`
assigns actions outside `Â(2, 2) = {b₁', b₂'}`, so choosing `d(2, 2) = b₁` is not an admissible
policy. -/
theorem not_thm1_literal_boundary_example :
    ∃ s : AuxState 5, s.i = 2 ∧ s.j = 2 ∧ AuxAction.b1 ∉ auxAvail 5 s ∧
      AuxAction.b2 ∉ auxAvail 5 s := by
  let s := AuxState.mk' 2 2 (two_mem_auxIndexSet (L := 5) (by decide))
    (two_mem_auxIndexSet (L := 5) (by decide))
  refine ⟨s, AuxState.i_mk' _ _ _ _, AuxState.j_mk' _ _ _ _, ?_, ?_⟩
  · rw [mem_auxAvail_b1_iff (by decide)]
    simp [s]
  · rw [mem_auxAvail_b2_iff (by decide)]
    simp [s]

/-- Any optimal stationary policy `d*` for `auxMDP1 L lam` has discounted value function equal to
`optValue1 L lam`. -/
theorem valueFunction_eq_optValue1_of_isOptimal {L : ℕ} (hL : 5 ≤ L) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {dStar : AuxState L → AuxAction}
    (hopt : (auxMDP1 L lam hL hlam0.le hlam1).IsOptimal dStar) :
    (auxMDP1 L lam hL hlam0.le hlam1).valueFunction dStar = optValue1 L lam := by
  let M := auxMDP1 L lam hL hlam0.le hlam1
  have hpol : M.IsPolicy dStar := ((M.isOptimal_iff dStar).mp hopt).1
  have hbell := (M.isOptimal_iff_bellmanOptOp hpol).mp hopt
  exact M.contractingWith_bellmanOptOp.fixedPoint_unique' hbell
    (bellmanOptOp_optValue1_eq hL hlam0 hlam1)

/-- There exists an optimal stationary deterministic policy for `auxMDP1 L lam`. -/
theorem exists_optimal_auxMDP1 {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ dStar : AuxState L → AuxAction,
      (auxMDP1 L lam hL hlam0.le hlam1).IsOptimal dStar := by
  classical
  have hex : ∀ s : AuxState L, ∃ a, a ∈ optActions1 L s := fun s ↦ optActions1_nonempty L s
  choose dStar hdStar using hex
  exact ⟨dStar, (thm1_optimal_policy_iff hL hlam0 hlam1 dStar).mpr hdStar⟩

/-- Literal action set `A^*(i, j)` stated in Theorem 2.2 (`Final_2.0__October_2025_.tex:716-721`),
omitting `(L, L)` and assigning `{b₁, b₂}` for all `2 ≤ i, j ≤ L - 2`. -/
def literalOptActions1 (L : ℕ) (s : AuxState L) : Finset AuxAction :=
  if s.i = L ∧ s.j = L then ∅
  else if s.i = L then {AuxAction.b1}
  else if s.j = L then {AuxAction.b2}
  else {AuxAction.b1, AuxAction.b2}

theorem literalOptActions1_def (L : ℕ) (s : AuxState L) :
    literalOptActions1 L s =
      if s.i = L ∧ s.j = L then ∅
      else if s.i = L then {AuxAction.b1}
      else if s.j = L then {AuxAction.b2}
      else {AuxAction.b1, AuxAction.b2} := by rfl

/-- Literal action set of Theorem 2.2 augmented with `(L, L) ↦ {0}`, still assigning `{b₁, b₂}`
at `(2, 2)`. -/
def literalOptActions1WithTerminal (L : ℕ) (s : AuxState L) : Finset AuxAction :=
  if s.i = L ∧ s.j = L then {AuxAction.zero}
  else if s.i = L then {AuxAction.b1}
  else if s.j = L then {AuxAction.b2}
  else {AuxAction.b1, AuxAction.b2}

theorem literalOptActions1WithTerminal_def (L : ℕ) (s : AuxState L) :
    literalOptActions1WithTerminal L s =
      if s.i = L ∧ s.j = L then {AuxAction.zero}
      else if s.i = L then {AuxAction.b1}
      else if s.j = L then {AuxAction.b2}
      else {AuxAction.b1, AuxAction.b2} := by rfl

/-- Formal refutation of the literal display of Theorem 2.2 (`Final_2.0__October_2025_.tex:716-721`)
for every `5 ≤ L` and `0 < lam < 1`: an optimal policy exists by `exists_optimal_auxMDP1`,
whereas `literalOptActions1 L (L, L)` is empty. -/
theorem not_thm1_literal {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ¬ (∀ dStar : AuxState L → AuxAction,
      (auxMDP1 L lam hL hlam0.le hlam1).IsOptimal dStar ↔
        ∀ s, dStar s ∈ literalOptActions1 L s) := by
  intro h
  obtain ⟨dStar, hdStar⟩ := exists_optimal_auxMDP1 hL hlam0 hlam1
  have hmem := ((h dStar).mp hdStar)
    (AuxState.mk' L L (self_mem_auxIndexSet L) (self_mem_auxIndexSet L))
  simp [literalOptActions1] at hmem

/-- Formal refutation of Theorem 2.2 even when `(L, L) ↦ {0}` is supplied: at `s = (2, 2)`, an
optimal policy must choose `d*(2, 2) ∈ {b₁', b₂'}` (`optActions1 L (2, 2)`), outside `{b₁, b₂}`. -/
theorem not_thm1_literal_with_terminal {L : ℕ} (hL : 5 ≤ L) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ¬ (∀ dStar : AuxState L → AuxAction,
      (auxMDP1 L lam hL hlam0.le hlam1).IsOptimal dStar ↔
        ∀ s, dStar s ∈ literalOptActions1WithTerminal L s) := by
  intro h
  obtain ⟨dStar, hdStar⟩ := exists_optimal_auxMDP1 hL hlam0 hlam1
  have h4 : 4 ≤ L := by omega
  let s22 := AuxState.mk' 2 2 (two_mem_auxIndexSet h4) (two_mem_auxIndexSet h4)
  have hopt1 := (thm1_optimal_policy_iff hL hlam0 hlam1 dStar).mp hdStar s22
  have hmem := ((h dStar).mp hdStar) s22
  have h2_ne_L : (2 : ℕ) ≠ L := by omega
  have hs22i : s22.i = 2 := AuxState.i_mk' _ _ _ _
  have hs22j : s22.j = 2 := AuxState.j_mk' _ _ _ _
  have hopt1' : dStar s22 = .b1' ∨ dStar s22 = .b2' := by
    rw [optActions1, hs22i, hs22j] at hopt1
    simpa [h2_ne_L] using hopt1
  have hmem' : dStar s22 = .b1 ∨ dStar s22 = .b2 := by
    rw [literalOptActions1WithTerminal, hs22i, hs22j] at hmem
    simpa [h2_ne_L] using hmem
  rcases hopt1' with h1 | h1 <;> rcases hmem' with h2 | h2 <;>
    (rw [h1] at h2; cases h2)

end Papers.arxiv_2603_18903
