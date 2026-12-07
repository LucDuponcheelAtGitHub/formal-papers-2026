module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_18903.AuxiliaryMDP
public import PaperLib.Optimization.Control.DiscountedMDP
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Optimal Policy Structure for Energy-Cost Reward `r̂₂` (Theorem 2.3)

Formalizes Theorem 2.3 (`Final_2.0__October_2025_.tex:726-737`) and Section 3.2 (`lines 888–1028`)
of Baldassarri and de Jongh (`arXiv:2603.18903v1`):

1. **Value-function properties and corner-action dominance**:
   For all `5 ≤ L`, `0 < U`, and `0 < λ < 1`, the optimal value function `optValue2` is
   nonpositive, vanishes at `(L, L)`, is symmetric under `(i, j) ↦ (j, i)`, and satisfies
   `Q^*(s, b₁) < v^*(s)` and `Q^*(s, b₂) < v^*(s)` at every interior state `s.i, s.j ≤ L - 2`.
2. **Corner-action optimality and diagonal characterization (`thm2_corner_optimality`)**:
   Every optimal policy `d^*` selects `0` at `(L, L)`, `b₁` on `{i = L, j ≤ L - 2}`, `b₂` on
   `{i ≤ L - 2, j = L}`, and belongs strictly to `{b₁', b₂'}` on `{i ≤ L - 2, j ≤ L - 2}`,
   with both `b₁'` and `b₂'` optimal along the diagonal `i = j ≤ L - 2`.

## Main declarations

- `Papers.arxiv_2603_18903.optValue2`, `Papers.arxiv_2603_18903.optValue2_def`,
  `Papers.arxiv_2603_18903.bellmanOptOp_optValue2_eq`,
  `Papers.arxiv_2603_18903.optValue2_nonpos`, `Papers.arxiv_2603_18903.optValue2_terminal`,
  `Papers.arxiv_2603_18903.optValue2_swap`: Optimal value function for `r̂₂` and its core
  properties.
- `Papers.arxiv_2603_18903.optimalActions_auxMDP2_interior_subset`,
  `Papers.arxiv_2603_18903.optimalActions_auxMDP2_diagonal`,
  `Papers.arxiv_2603_18903.thm2_corner_optimality`: Main corner-optimality characterization.

## Source correspondence

Anchored to `Final_2.0__October_2025_.tex` (`arXiv:2603.18903v1`):
- Theorem 2.3 (lines 726–737): `thm2_corner_optimality` (see also
  `Papers.arxiv_2603_18903.SecondRewardCounterexamples` for the exact off-diagonal and
  `i = L - 2` counterexamples).
- Section 3.2 (lines 888–1028, equations `(3.22)–(3.35)`): `optValue2`,
  `optimalActions_auxMDP2_interior_subset`, `optimalActions_auxMDP2_diagonal`.
-/

public section

namespace Papers.arxiv_2603_18903

open Optimization
open scoped Papers.arxiv_2603_18903 Papers.arxiv_2603_18903.AuxAction

section QValueHelpers

private theorem sum_two_weighted {L : ℕ} (s t : AuxState L) (hts : t ≠ s) (c₁ c₂ : ℝ)
    (v : AuxState L → ℝ) :
    ∑ s' : AuxState L, (if s' = s then c₁ else if s' = t then c₂ else 0) * v s' =
      c₁ * v s + c₂ * v t := by
  have hcongr : ∀ s' : AuxState L,
      (if s' = s then c₁ else if s' = t then c₂ else 0) * v s' =
      (if s' = s then c₁ * v s else 0) + (if s' = t then c₂ * v t else 0) := by
    intro s'; split_ifs <;> simp_all
  simp_rw [hcongr, Finset.sum_add_distrib]
  simp

private theorem sum_three_weighted {L : ℕ} (s t u : AuxState L) (hts : t ≠ s) (htu : u ≠ t)
    (hus : u ≠ s) (c₁ c₂ c₃ : ℝ) (v : AuxState L → ℝ) :
    ∑ s' : AuxState L,
      (if s' = s then c₁ else if s' = t then c₂ else if s' = u then c₃ else 0) * v s' =
      c₁ * v s + c₂ * v t + c₃ * v u := by
  have hcongr : ∀ s' : AuxState L,
      (if s' = s then c₁ else if s' = t then c₂ else if s' = u then c₃ else 0) * v s' =
      (if s' = s then c₁ * v s else 0) + (if s' = t then c₂ * v t else 0) +
        (if s' = u then c₃ * v u else 0) := by
    intro s'; split_ifs <;> simp_all
  simp_rw [hcongr, Finset.sum_add_distrib]
  simp

private theorem auxAction_sup'_le {s : Finset AuxAction} (hne : s.Nonempty) (f : AuxAction → ℝ)
    (b : ℝ) (h0 : .zero ∈ s → f .zero ≤ b) (h1 : .b1 ∈ s → f .b1 ≤ b)
    (h2 : .b2 ∈ s → f .b2 ≤ b) (h1' : .b1' ∈ s → f .b1' ≤ b) (h2' : .b2' ∈ s → f .b2' ≤ b) :
    s.sup' hne f ≤ b := by
  rw [Finset.sup'_le_iff]
  intro a ha
  cases a <;> simp_all

private theorem qValue_auxMDP2_swap (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) {v : AuxState L → ℝ} (hv : ∀ s, v s.swap = v s)
    (s : AuxState L) (a : AuxAction) :
    (auxMDP2 L U lam hL hlam0 hlam1).qValue v s.swap a.swap =
      (auxMDP2 L U lam hL hlam0 hlam1).qValue v s a := by
  simp only [DiscountedMDP.qValue_apply, auxMDP2_reward, auxMDP2_trans, auxMDP2_discount,
    auxReward2_swap]
  congr 2
  refine (Fintype.sum_bijective AuxState.swap
    (Function.Involutive.bijective AuxState.swap_swap) _ _ fun s' ↦ ?_).symm
  rw [auxTrans_swap, hv]

private theorem state_eq_iff {L : ℕ} (t : AuxState L) {i j : ℕ} (hi : t.i = i) (hj : t.j = j)
    (s' : AuxState L) :
    (s'.i = i ∧ s'.j = j) ↔ s' = t :=
  ⟨fun ⟨h1, h2⟩ ↦ by ext <;> simp [h1, h2, hi, hj], fun h ↦ by subst h; simp [hi, hj]⟩

private theorem qValue_auxMDP2_zero (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) (s : AuxState L) :
    (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .zero = lam * v s := by
  simp [DiscountedMDP.qValue_apply]

private theorem qValue_auxMDP2_b1 {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) {s : AuxState L} (hjL2 : s.j ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b1 =
      if hj : s.j = L - 2 then
        -3 * U + lam * ((1 / 7 : ℝ) * v s +
          (6 / 7 : ℝ) * v (AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)))
      else
        -3 * U + lam * ((2 / 7 : ℝ) * v s +
          (5 / 7 : ℝ) * v (AuxState.mk' s.i (s.j + 1) s.i_mem
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega)))) := by
  have hj2 := s.two_le_j (by omega)
  simp only [DiscountedMDP.qValue_apply, auxMDP2_reward, auxMDP2_trans, auxMDP2_discount,
    auxReward2_b1, auxTrans_b1_apply]
  split_ifs with hj
  · let t := AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.j h; simp [t] at this; omega
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-3 * U + lam * ·) (sum_two_weighted s t hts (1 / 7) (6 / 7) v)
  · let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 (by omega))
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.j h; simp [t] at this
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-3 * U + lam * ·) (sum_two_weighted s t hts (2 / 7) (5 / 7) v)

private theorem qValue_auxMDP2_b2 {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) {s : AuxState L} (hiL2 : s.i ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b2 =
      if hi : s.i = L - 2 then
        -3 * U + lam * ((1 / 7 : ℝ) * v s +
          (6 / 7 : ℝ) * v (AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem))
      else
        -3 * U + lam * ((2 / 7 : ℝ) * v s +
          (5 / 7 : ℝ) * v (AuxState.mk' (s.i + 1) s.j
            (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega)) s.j_mem)) := by
  have hi2 := s.two_le_i (by omega)
  simp only [DiscountedMDP.qValue_apply, auxMDP2_reward, auxMDP2_trans, auxMDP2_discount,
    auxReward2_b2, auxTrans_b2_apply]
  split_ifs with hi
  · let t := AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.i h; simp [t] at this; omega
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-3 * U + lam * ·) (sum_two_weighted s t hts (1 / 7) (6 / 7) v)
  · let t := AuxState.mk' (s.i + 1) s.j (add_one_mem_auxIndexSet hi2 (by omega)) s.j_mem
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.i h; simp [t] at this
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-3 * U + lam * ·) (sum_two_weighted s t hts (2 / 7) (5 / 7) v)

private theorem qValue_auxMDP2_b1' {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b1' =
      if hj : s.j = L - 2 then
        -2 * U + lam * ((1 / 3 : ℝ) * v s +
          (2 / 3 : ℝ) * v (AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)))
      else if hij : s.i ≤ s.j then
        -2 * U + lam * ((1 / 2 : ℝ) * v s +
          (1 / 2 : ℝ) * v (AuxState.mk' s.i (s.j + 1) s.i_mem
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega))))
      else
        -2 * U + lam * ((1 / 2 : ℝ) * v s +
          (1 / 3 : ℝ) * v (AuxState.mk' s.i (s.j + 1) s.i_mem
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega))) +
          (1 / 6 : ℝ) * v (AuxState.mk' (s.i - 1) (s.j + 1)
            (sub_one_mem_auxIndexSet (by have := s.two_le_j (by omega); omega) hiL2)
            (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega)))) := by
  have hj2 := s.two_le_j (by omega)
  simp only [DiscountedMDP.qValue_apply, auxMDP2_reward, auxMDP2_trans, auxMDP2_discount,
    auxReward2_b1', auxTrans_b1'_apply]
  split_ifs with hj hij
  · let t := AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.j h; simp [t] at this; omega
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-2 * U + lam * ·) (sum_two_weighted s t hts (1 / 3) (2 / 3) v)
  · let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 (by omega))
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.j h; simp [t] at this
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-2 * U + lam * ·) (sum_two_weighted s t hts (1 / 2) (1 / 2) v)
  · have hi3 : 3 ≤ s.i := by omega
    let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 (by omega))
    let u := AuxState.mk' (s.i - 1) (s.j + 1)
      (sub_one_mem_auxIndexSet hi3 hiL2) (add_one_mem_auxIndexSet hj2 (by omega))
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.j h; simp [t] at this
    have htu : u ≠ t := fun h ↦ by have := congrArg AuxState.i h; simp [u, t] at this; omega
    have hus : u ≠ s := fun h ↦ by have := congrArg AuxState.j h; simp [u] at this
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..),
      state_eq_iff u (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-2 * U + lam * ·)
      (sum_three_weighted s t u hts htu hus (1 / 2) (1 / 3) (1 / 6) v)

private theorem qValue_auxMDP2_b2' {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b2' =
      if hi : s.i = L - 2 then
        -2 * U + lam * ((1 / 3 : ℝ) * v s +
          (2 / 3 : ℝ) * v (AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem))
      else if hji : s.j ≤ s.i then
        -2 * U + lam * ((1 / 2 : ℝ) * v s +
          (1 / 2 : ℝ) * v (AuxState.mk' (s.i + 1) s.j
            (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega)) s.j_mem))
      else
        -2 * U + lam * ((1 / 2 : ℝ) * v s +
          (1 / 3 : ℝ) * v (AuxState.mk' (s.i + 1) s.j
            (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega)) s.j_mem) +
          (1 / 6 : ℝ) * v (AuxState.mk' (s.i + 1) (s.j - 1)
            (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega))
            (sub_one_mem_auxIndexSet (by have := s.two_le_i (by omega); omega) hjL2))) := by
  have hi2 := s.two_le_i (by omega)
  simp only [DiscountedMDP.qValue_apply, auxMDP2_reward, auxMDP2_trans, auxMDP2_discount,
    auxReward2_b2', auxTrans_b2'_apply]
  split_ifs with hi hji
  · let t := AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.i h; simp [t] at this; omega
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-2 * U + lam * ·) (sum_two_weighted s t hts (1 / 3) (2 / 3) v)
  · let t := AuxState.mk' (s.i + 1) s.j (add_one_mem_auxIndexSet hi2 (by omega)) s.j_mem
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.i h; simp [t] at this
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-2 * U + lam * ·) (sum_two_weighted s t hts (1 / 2) (1 / 2) v)
  · have hj3 : 3 ≤ s.j := by omega
    let t := AuxState.mk' (s.i + 1) s.j (add_one_mem_auxIndexSet hi2 (by omega)) s.j_mem
    let u := AuxState.mk' (s.i + 1) (s.j - 1)
      (add_one_mem_auxIndexSet hi2 (by omega)) (sub_one_mem_auxIndexSet hj3 hjL2)
    have hts : t ≠ s := fun h ↦ by have := congrArg AuxState.i h; simp [t] at this
    have htu : u ≠ t := fun h ↦ by have := congrArg AuxState.j h; simp [u, t] at this; omega
    have hus : u ≠ s := fun h ↦ by have := congrArg AuxState.i h; simp [u] at this
    simp_rw [state_eq_iff t (AuxState.i_mk' ..) (AuxState.j_mk' ..),
      state_eq_iff u (AuxState.i_mk' ..) (AuxState.j_mk' ..)]
    exact congrArg (-2 * U + lam * ·)
      (sum_three_weighted s t u hts htu hus (1 / 2) (1 / 3) (1 / 6) v)

private theorem bellmanOptOp_auxMDP2_eq_of_singleton {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (v : AuxState L → ℝ) (s : AuxState L)
    (a : AuxAction) (hav : auxAvail L s = {a}) :
    (auxMDP2 L U lam hL hlam0 hlam1).bellmanOptOp v s =
      (auxMDP2 L U lam hL hlam0 hlam1).qValue v s a := by
  simp only [DiscountedMDP.bellmanOptOp_apply, auxMDP2_avail, hav, Finset.sup'_singleton]

end QValueHelpers

section CornerOptimality

/-- Optimal discounted value function `v^*_λ` for the energy-cost reward `r̂₂`. -/
noncomputable def optValue2 (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) : AuxState L → ℝ :=
  ContractingWith.fixedPoint (auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp
    (auxMDP2 L U lam hL hlam0.le hlam1).contractingWith_bellmanOptOp

theorem optValue2_def (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    optValue2 L U lam hL hlam0 hlam1 =
      ContractingWith.fixedPoint (auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp
        (auxMDP2 L U lam hL hlam0.le hlam1).contractingWith_bellmanOptOp := by
  unfold optValue2
  rfl

/-- `optValue2` satisfies the Bellman optimality equation `T^* v^* = v^*`. -/
theorem bellmanOptOp_optValue2_eq {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    (auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp (optValue2 L U lam hL hlam0 hlam1) =
      optValue2 L U lam hL hlam0 hlam1 :=
  (auxMDP2 L U lam hL hlam0.le hlam1).contractingWith_bellmanOptOp.fixedPoint_isFixedPt

private theorem iterate_bellmanOptOp_nonpos {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (s : AuxState L) :
    (((auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp)^[n]) (fun _ ↦ 0) s ≤ 0 := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', DiscountedMDP.bellmanOptOp_apply, Finset.sup'_le_iff]
    intro a _
    simp only [DiscountedMDP.qValue_apply, auxMDP2_reward, auxMDP2_trans, auxMDP2_discount]
    have hrew : auxReward2 U a ≤ 0 := by cases a <;> simp <;> linarith
    have hsum : ∑ s', auxTrans L s a s' *
        (((auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp)^[n]) (fun _ ↦ 0) s' ≤ 0 :=
      Finset.sum_nonpos fun s' _ ↦
        mul_nonpos_of_nonneg_of_nonpos (auxTrans_nonneg L s a s') (ih s')
    nlinarith

/-- Since all energy-cost rewards `r̂₂` are nonpositive, `optValue2 ≤ 0` everywhere. -/
theorem optValue2_nonpos {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (s : AuxState L) :
    optValue2 L U lam hL hlam0 hlam1 s ≤ 0 := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  have htend := M.contractingWith_bellmanOptOp.tendsto_iterate_fixedPoint (fun _ ↦ 0)
  exact le_of_tendsto (tendsto_pi_nhds.mp htend s)
    (Filter.Eventually.of_forall fun n ↦ iterate_bellmanOptOp_nonpos hL hU hlam0 hlam1 n s)

/-- At the absorbing full-box state `(L, L)`, `optValue2` vanishes. -/
theorem optValue2_terminal {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi : s.i = L) (hj : s.j = L) :
    optValue2 L U lam hL hlam0 hlam1 s = 0 := by
  have hbell := congrFun (bellmanOptOp_optValue2_eq hL (U := U) hlam0 hlam1) s
  have hav : auxAvail L s = {AuxAction.zero} := by
    rw [auxAvail_def]; split_ifs with h1 <;> simp_all
  rw [bellmanOptOp_auxMDP2_eq_of_singleton hL U lam hlam0.le hlam1 _ s .zero hav,
    qValue_auxMDP2_zero] at hbell
  have h1m : 1 - lam ≠ 0 := by linarith
  have hmul : (1 - lam) * optValue2 L U lam hL hlam0 hlam1 s = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left h1m

private theorem iterate_bellmanOptOp_swap {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (n : ℕ) (s : AuxState L) :
    (((auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp)^[n]) (fun _ ↦ 0) s.swap =
      (((auxMDP2 L U lam hL hlam0.le hlam1).bellmanOptOp)^[n]) (fun _ ↦ 0) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact bellmanOptOp_auxMDP2_swap L U lam hL hlam0.le hlam1 _ ih s

/-- `optValue2` is symmetric under the coordinate swap `(i, j) ↦ (j, i)`. -/
theorem optValue2_swap {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (s : AuxState L) :
    optValue2 L U lam hL hlam0 hlam1 s.swap = optValue2 L U lam hL hlam0 hlam1 s := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  have htend := M.contractingWith_bellmanOptOp.tendsto_iterate_fixedPoint (fun _ ↦ 0)
  have h1 := tendsto_pi_nhds.mp htend s.swap
  have h2 := tendsto_pi_nhds.mp htend s
  dsimp only [M] at h1
  simp_rw [iterate_bellmanOptOp_swap hL U lam hlam0 hlam1] at h1
  exact tendsto_nhds_unique h1 h2

private theorem optValue2_sub_right_ge {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) (hji : s.j ≤ s.i) :
    if hi : s.i = L - 2 then
      optValue2 L U lam hL hlam0 hlam1 s -
        optValue2 L U lam hL hlam0 hlam1 (AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem) ≥
        -6 * U / (3 - lam)
    else
      optValue2 L U lam hL hlam0 hlam1 s -
        optValue2 L U lam hL hlam0 hlam1
          (AuxState.mk' (s.i + 1) s.j
            (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega)) s.j_mem) ≥
        -4 * U / (2 - lam) := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  have hvBell : M.bellmanOptOp vStar = vStar := bellmanOptOp_optValue2_eq hL hlam0 hlam1
  have hb2' : M.qValue vStar s .b2' ≤ vStar s := by
    rw [← congrFun hvBell s]
    exact M.qValue_le_bellmanOptOp vStar
      (by rw [auxMDP2_avail]; exact (mem_auxAvail_b2'_iff hL s).mpr ⟨hiL2, hjL2⟩)
  rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar hiL2 hjL2] at hb2'
  split_ifs at hb2' ⊢ with hi
  · set t := AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem
    have htNonpos : vStar t ≤ 0 := optValue2_nonpos hL hU hlam0 hlam1 t
    have h3m : 0 < 3 - lam := by linarith
    rw [ge_iff_le, div_le_iff₀ h3m]
    nlinarith
  · set t := AuxState.mk' (s.i + 1) s.j
      (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega)) s.j_mem
    have htNonpos : vStar t ≤ 0 := optValue2_nonpos hL hU hlam0 hlam1 t
    have h2m : 0 < 2 - lam := by linarith
    rw [ge_iff_le, div_le_iff₀ h2m]
    nlinarith

private theorem qValue_optValue2_b2_lt_b2' {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) (hji : s.j ≤ s.i) :
    (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b2 <
      (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b2' := by
  have hdiff := optValue2_sub_right_ge hL hU hlam0 hlam1 hiL2 hjL2 hji
  rw [qValue_auxMDP2_b2 hL U lam hlam0.le hlam1 _ hiL2,
    qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 _ hiL2 hjL2]
  split_ifs at hdiff ⊢ with hi
  · have h3m : 0 < 3 - lam := by linarith
    have hbound := (div_le_iff₀ h3m).mp hdiff
    nlinarith
  · have h2m : 0 < 2 - lam := by linarith
    have hbound := (div_le_iff₀ h2m).mp hdiff
    nlinarith

private theorem qValue_optValue2_b1_lt_b1' {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) (hij : s.i ≤ s.j) :
    (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b1 <
      (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b1' := by
  have hsw := qValue_optValue2_b2_lt_b2' hL hU hlam0 hlam1 (s := s.swap)
    (by simpa using hjL2) (by simpa using hiL2) (by simpa using hij)
  have h1 :=
    qValue_auxMDP2_swap L U lam hL hlam0.le hlam1 (optValue2_swap hL U lam hlam0 hlam1) s .b1
  have h2 :=
    qValue_auxMDP2_swap L U lam hL hlam0.le hlam1 (optValue2_swap hL U lam hlam0 hlam1) s .b1'
  rw [AuxAction.swap_b1] at h1
  rw [AuxAction.swap_b1'] at h2
  linarith

private def intState (L i j : ℕ) (hi2 : 2 ≤ i) (hiL2 : i ≤ L - 2)
    (hj2 : 2 ≤ j) (hjL2 : j ≤ L - 2) : AuxState L :=
  AuxState.mk' i j ((mem_auxIndexSet_iff L i).mpr (Or.inl ⟨hi2, hiL2⟩))
    ((mem_auxIndexSet_iff L j).mpr (Or.inl ⟨hj2, hjL2⟩))

@[simp] private theorem intState_i (L i j : ℕ) (hi2 : 2 ≤ i) (hiL2 : i ≤ L - 2)
    (hj2 : 2 ≤ j) (hjL2 : j ≤ L - 2) : (intState L i j hi2 hiL2 hj2 hjL2).i = i :=
  AuxState.i_mk' ..

@[simp] private theorem intState_j (L i j : ℕ) (hi2 : 2 ≤ i) (hiL2 : i ≤ L - 2)
    (hj2 : 2 ≤ j) (hjL2 : j ≤ L - 2) : (intState L i j hi2 hiL2 hj2 hjL2).j = j :=
  AuxState.j_mk' ..

private theorem qValue_optValue2_le {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} {a : AuxAction} (ha : a ∈ auxAvail L s) :
    (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s a ≤
      optValue2 L U lam hL hlam0 hlam1 s := by
  rw [← congrFun (bellmanOptOp_optValue2_eq hL (U := U) hlam0 hlam1) s]
  exact (auxMDP2 L U lam hL hlam0.le hlam1).qValue_le_bellmanOptOp _ (by rwa [auxMDP2_avail])

private theorem optValue2_right_edge_step {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {y : ℕ} (hy2 : 2 ≤ y) (hyL3 : y ≤ L - 3) :
    (7 - 2 * lam) * optValue2 L U lam hL hlam0 hlam1
        (AuxState.mk' L y (self_mem_auxIndexSet L)
          ((mem_auxIndexSet_iff L y).mpr (Or.inl ⟨hy2, by omega⟩))) =
      -21 * U + 5 * lam * optValue2 L U lam hL hlam0 hlam1
        (AuxState.mk' L (y + 1) (self_mem_auxIndexSet L)
          (add_one_mem_auxIndexSet hy2 hyL3)) := by
  let sy := AuxState.mk' L y (self_mem_auxIndexSet L)
    ((mem_auxIndexSet_iff L y).mpr (Or.inl ⟨hy2, by omega⟩))
  have hsyi : sy.i = L := AuxState.i_mk' ..
  have hsyj : sy.j = y := AuxState.j_mk' ..
  have hb := congrFun (bellmanOptOp_optValue2_eq hL (U := U) hlam0 hlam1) sy
  have hav : auxAvail L sy = {AuxAction.b1} := by
    rw [auxAvail_def]; split_ifs with h1 <;> simp_all; omega
  rw [bellmanOptOp_auxMDP2_eq_of_singleton hL U lam hlam0.le hlam1 _ sy .b1 hav,
    qValue_auxMDP2_b1 hL U lam hlam0.le hlam1 _ (by omega)] at hb
  split_ifs at hb with hyEq
  · omega
  · simp only [sy, AuxState.i_mk', AuxState.j_mk'] at hb; linarith

private theorem optValue2_eq_qValue_b2'_of_diag {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hij : s.i = s.j) :
    optValue2 L U lam hL hlam0 hlam1 s =
      (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b2' := by
  have hjL2 : s.j ≤ L - 2 := hij ▸ hiL2
  have hsw : s.swap = s := by ext <;> simp [hij]
  have hsym :=
    qValue_auxMDP2_swap L U lam hL hlam0.le hlam1 (optValue2_swap hL U lam hlam0 hlam1) s .b1'
  rw [AuxAction.swap_b1', hsw] at hsym
  apply le_antisymm _
    (qValue_optValue2_le hL (U := U) hlam0 hlam1 ((mem_auxAvail_b2'_iff hL s).mpr ⟨hiL2, hjL2⟩))
  rw [← congrFun (bellmanOptOp_optValue2_eq hL (U := U) hlam0 hlam1) s,
    DiscountedMDP.bellmanOptOp_apply]
  refine auxAction_sup'_le _ _ _
    (fun ha ↦ absurd ((mem_auxAvail_zero_iff L s).mp (by rwa [auxMDP2_avail] at ha)) (by omega))
    (fun _ ↦ by
      have h1 := qValue_optValue2_b1_lt_b1' hL hU hlam0 hlam1 hiL2 hjL2 (le_of_eq hij)
      linarith)
    (fun _ ↦ (qValue_optValue2_b2_lt_b2' hL hU hlam0 hlam1 hiL2 hjL2 (le_of_eq hij.symm)).le)
    (fun _ ↦ hsym.symm.le) (fun _ ↦ le_rfl)

private theorem mul_add_lt_of_lt {L a b c d : ℕ} (hab : a < b) (hc : c < 2 * L + d) :
    2 * L * a + c < 2 * L * b + d := by
  have h1 : 2 * L * a + 2 * L ≤ 2 * L * b := by
    calc 2 * L * a + 2 * L = 2 * L * (a + 1) := by ring
      _ ≤ 2 * L * b := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt hab)
  calc 2 * L * a + c < 2 * L * a + (2 * L + d) := Nat.add_lt_add_left hc _
    _ = (2 * L * a + 2 * L) + d := by ring
    _ ≤ 2 * L * b + d := Nat.add_le_add_right h1 d

private theorem measure_border_diag_lt {L y : ℕ} (hL : 5 ≤ L) (hy2 : 2 ≤ y)
    (hyLt : y + 1 < L - 3) :
    2 * L * (2 * (L - 3) - ((L - 3) + (y + 1))) + ((L - 3) - (y + 1)) + L <
      2 * L * ((L - 3) - y) + L := by
  rw [Nat.add_assoc]
  exact @mul_add_lt_of_lt L _ _ _ L (by omega) (by omega)

private theorem intState_sub_three_succ {L y : ℕ} (hL : 5 ≤ L) (hy2 : 2 ≤ y) (hyL3 : y ≤ L - 3) :
    intState L (L - 3 + 1) (y + 1) (by omega) (by omega) (by omega) (by omega) =
      intState L (L - 2) (y + 1) (by omega) le_rfl (by omega) (by omega) := by
  ext <;> simp only [intState_i, intState_j]; omega

private theorem auxState_mk'_sub_two_sub_one {L y : ℕ} (hL : 5 ≤ L) (hy2 : 2 ≤ y)
    (hyL3 : y ≤ L - 3) :
    AuxState.mk' (L - 2 - 1) (y + 1) (sub_one_mem_auxIndexSet (by omega) (by omega))
      (add_one_mem_auxIndexSet hy2 (by omega)) =
      intState L (L - 3) (y + 1) (by omega) (by omega) (by omega) (by omega) := by
  ext <;> simp only [intState_i, intState_j, AuxState.i_mk', AuxState.j_mk']; omega

private theorem auxState_mk'_sub_three_succ {L y : ℕ} (hL : 5 ≤ L) (hy2 : 2 ≤ y)
    (hyL3 : y ≤ L - 3) :
    AuxState.mk' (L - 3 + 1) (y + 1) (add_one_mem_auxIndexSet (by omega) (by omega))
      (add_one_mem_auxIndexSet hy2 (by omega)) =
      intState L (L - 2) (y + 1) (by omega) le_rfl (by omega) (by omega) := by
  ext <;> simp only [intState_i, intState_j, AuxState.i_mk', AuxState.j_mk']; omega

private abbrev BilinearInteriorBound (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (m : ℕ) : Prop :=
  ∀ (i j : ℕ) (hj2 : 2 ≤ j) (hji : j < i) (hiL3 : i ≤ L - 3),
    2 * L * (2 * (L - 3) - (i + j)) + ((L - 3) - j) + L = m →
    5 * (2 - lam) * optValue2 L U lam hL hlam0 hlam1
        (intState L i (j + 1) (by omega) (by omega) (by omega) (by omega)) -
      (7 - 2 * lam) * optValue2 L U lam hL hlam0 hlam1
        (intState L (i + 1) j (by omega) (by omega) hj2 (by omega)) ≤ U

private abbrev BilinearBorderBound (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (m : ℕ) : Prop :=
  ∀ (y : ℕ) (hy2 : 2 ≤ y) (hyL3 : y ≤ L - 3), 2 * L * ((L - 3) - y) + L = m →
    5 * lam * optValue2 L U lam hL hlam0 hlam1
        (intState L (L - 2) (y + 1) (by omega) le_rfl (by omega) (by omega)) -
      (7 - 2 * lam) * optValue2 L U lam hL hlam0 hlam1
        (intState L (L - 2) y (by omega) le_rfl hy2 (by omega)) < 21 * U

private theorem optValue2_bilinear_interior_step {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : ℕ)
    (ih : ∀ m' < m,
      BilinearInteriorBound L U lam hL hlam0 hlam1 m' ∧
      BilinearBorderBound L U lam hL hlam0 hlam1 m') :
    BilinearInteriorBound L U lam hL hlam0 hlam1 m := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  have hvBell : M.bellmanOptOp vStar = vStar := bellmanOptOp_optValue2_eq hL hlam0 hlam1
  have h1m : 0 < 1 - lam := by linarith
  have h2m : 0 < 2 - lam := by linarith
  have h3m : 0 < 3 - lam := by linarith
  have h6m : 0 < 6 - lam := by linarith
  have h72 : 0 < 7 - 2 * lam := by linarith
  intro i j hj2 hji hiL3 hm
  let s1 := intState L i (j + 1) (by omega) (by omega) (by omega) (by omega)
  let s2 := intState L (i + 1) j (by omega) (by omega) (by omega) (by omega)
  have hs1i : s1.i = i := intState_i ..
  have hs1j : s1.j = j + 1 := intState_j ..
  have hs2i : s2.i = i + 1 := intState_i ..
  have hs2j : s2.j = j := intState_j ..
  have hb2'_step : vStar s1 = M.qValue vStar s1 .b2' →
      5 * (2 - lam) * vStar s1 - (7 - 2 * lam) * vStar s2 ≤ U := by
    intro hmax
    by_cases hiLast : i = L - 3
    · have heqDim : 2 * (L - 3) - (i + j) = (L - 3) - j := by omega
      have hbord := (ih (2 * L * ((L - 3) - j) + L)
        (by rw [← hm, heqDim]; omega)).2
        j hj2 (by omega) rfl
      have heqS2 : intState L (L - 2) j (by omega) le_rfl (by omega) (by omega) = s2 := by
        ext <;> simp [s2, *]; omega
      rw [heqS2] at hbord
      rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)] at hmax
      split_ifs at hmax
      · omega
      · have heqB : AuxState.mk' (s1.i + 1) s1.j
            (add_one_mem_auxIndexSet (s1.two_le_i (by omega)) (by omega)) s1.j_mem =
            intState L (L - 2) (j + 1) (by omega) le_rfl (by omega) (by omega) := by
          ext <;> simp [*]; omega
        rw [heqB] at hmax
        linarith
      · omega
    · have hb2'_2 := qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b2'_iff hL s2).mpr ⟨by omega, by omega⟩)
      rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)]
        at hmax hb2'_2
      simp only [hs1i, hs1j, hs2i, hs2j] at hmax hb2'_2
      rw [dite_eq_right (by omega), dite_eq_left (by omega)] at hmax
      rw [dite_eq_right (by omega), dite_eq_left (by omega)] at hb2'_2
      have hsum : i + (1 + j) = i + 1 + j := by omega
      have hrec :=
        (ih (2 * L * (2 * (L - 3) - (i + (1 + j))) + ((L - 3) - j) + L)
          (by rw [← hm, add_assoc, add_assoc]
              have hlt : 2 * (L - 3) - (i + (1 + j)) < 2 * (L - 3) - (i + j) := by omega
              exact mul_add_lt_of_lt hlt (by omega))).1
          (i + 1) j hj2 (by omega) (by omega) (by rw [hsum])
      have heq1 : AuxState.mk' (i + 1) (j + 1)
          (add_one_mem_auxIndexSet (by omega) (by omega)) (hs1j ▸ s1.j_mem) =
          intState L (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) := by
        ext <;> simp [*]
      have heq2 : AuxState.mk' (i + 1 + 1) j
          (add_one_mem_auxIndexSet (by omega) (by omega)) (hs2j ▸ s2.j_mem) =
          intState L (i + 1 + 1) j (by omega) (by omega) hj2 (by omega) := by
        ext <;> simp [*]
      rw [heq1] at hmax; rw [heq2] at hb2'_2
      have h1 : 5 * ((2 - lam) * vStar s1) = 5 * (-4 * U + lam *
          vStar (intState L (i + 1) (j + 1)
            (by omega) (by omega) (by omega) (by omega))) := by
        linarith
      have h2 : (7 - 2 * lam) * (-4 * U + lam *
          vStar (intState L (i + 1 + 1) j (by omega) (by omega) hj2 (by omega))) ≤
          (7 - 2 * lam) * ((2 - lam) * vStar s2) :=
        mul_le_mul_of_nonneg_left (by linarith) h72.le
      have h3 : lam * (5 * (2 - lam) * vStar (intState L (i + 1) (j + 1)
          (by omega) (by omega) (by omega) (by omega)) - (7 - 2 * lam) *
          vStar (intState L (i + 1 + 1) j (by omega) (by omega) hj2 (by omega))) ≤
          lam * U :=
        mul_le_mul_of_nonneg_left hrec hlam0.le
      have h52 : 5 * (lam * vStar (intState L (i + 1) (j + 1) (by omega) (by omega)
          (by omega) (by omega))) = 5 * lam * vStar (intState L (i + 1) (j + 1)
          (by omega) (by omega) (by omega) (by omega)) := by ring
      have h2m14 : (2 - lam) * U ≥ 0 := by positivity
      nlinarith
  have hb1'_lt : M.qValue vStar s1 .b1 ≤ M.qValue vStar s1 .b2' ∨
      M.qValue vStar s1 .b1 < M.qValue vStar s1 .b1' := by
    by_cases hij1 : i = j + 1
    · exact Or.inr (qValue_optValue2_b1_lt_b1' hL hU hlam0 hlam1
        (by omega) (by omega) (by omega))
    · have hj1i : j + 1 < i := by omega
      have hrec_self :=
        (ih (2 * L * (2 * (L - 3) - (i + (j + 1))) + ((L - 3) - (j + 1)) + L)
          (by rw [← hm, add_assoc, add_assoc]
              have hlt : 2 * (L - 3) - (i + (j + 1)) < 2 * (L - 3) - (i + j) := by omega
              exact mul_add_lt_of_lt hlt (by omega))).1
          i (j + 1) (by omega) hj1i hiL3 rfl
      let s1Up := intState L i (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      let s1Right := intState L (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
      have hb2'_1 := qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b2'_iff hL s1).mpr ⟨by omega, by omega⟩)
      rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)] at hb2'_1
      simp only [hs1i, hs1j] at hb2'_1
      rw [dite_eq_right (by omega), dite_eq_left (by omega)] at hb2'_1
      have heqR : AuxState.mk' (i + 1) (j + 1)
          (add_one_mem_auxIndexSet (by omega) (by omega)) (hs1j ▸ s1.j_mem) =
          s1Right := by ext <;> simp [s1Right, *]
      rw [heqR] at hb2'_1
      apply Or.inl
      rw [qValue_auxMDP2_b1 hL U lam hlam0.le hlam1 vStar (by omega),
        qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)]
      simp only [hs1i, hs1j]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have heqU : AuxState.mk' i (j + 1 + 1)
          ((mem_auxIndexSet_iff L i).mpr (Or.inl ⟨by omega, by omega⟩))
          ((mem_auxIndexSet_iff L (j + 1 + 1)).mpr (Or.inl ⟨by omega, by omega⟩)) =
          s1Up := by
        ext <;> simp [s1Up, *]
      rw [heqU, heqR]
      have hb2'_s1_val : -4 * U + lam * vStar s1Right ≤ (2 - lam) * vStar s1 := by
        linarith
      have h1 : 3 * lam * (-4 * U + lam * vStar s1Right) ≤
          3 * lam * ((2 - lam) * vStar s1) :=
        mul_le_mul_of_nonneg_left hb2'_s1_val (by linarith)
      have h2 : 2 * lam * (5 * (2 - lam) * vStar s1Up - (7 - 2 * lam) * vStar s1Right) ≤
          2 * lam * U := mul_le_mul_of_nonneg_left hrec_self (by linarith)
      have hm0 : 0 ≤ 28 * (1 - lam) * U := by positivity
      have hfin : (2 - lam) * (-3 * U + lam * (2 / 7 * vStar s1 + 5 / 7 * vStar s1Up)) ≤
          (2 - lam) * (-2 * U + lam * (1 / 2 * vStar s1 + 1 / 2 * vStar s1Right)) := by
        nlinarith
      exact le_of_mul_le_mul_left hfin h2m
  have hb2'_lt : M.qValue vStar s1 .b2 < M.qValue vStar s1 .b2' :=
    qValue_optValue2_b2_lt_b2' hL hU hlam0 hlam1 (by omega) (by omega) (by omega)
  by_cases hle12 : M.qValue vStar s1 .b1' ≤ M.qValue vStar s1 .b2'
  · have hmax : vStar s1 = M.qValue vStar s1 .b2' := by
      apply le_antisymm _ (qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b2'_iff hL s1).mpr ⟨by omega, by omega⟩))
      change vStar s1 ≤ _
      rw [← congrFun hvBell s1, DiscountedMDP.bellmanOptOp_apply]
      refine auxAction_sup'_le _ _ _
        (fun ha ↦ absurd ((mem_auxAvail_zero_iff L s1).mp (by rwa [auxMDP2_avail] at ha))
          (by omega))
        (fun _ ↦ by rcases hb1'_lt with h | h <;> linarith)
        (fun _ ↦ hb2'_lt.le) (fun _ ↦ hle12) (fun _ ↦ le_rfl)
    exact hb2'_step hmax
  · push Not at hle12
    by_cases hij1 : i = j + 1
    · exfalso
      have hsw : s1.swap = s1 := by ext <;> simp [*]
      have hq := qValue_auxMDP2_swap L U lam hL hlam0.le hlam1
        (optValue2_swap hL U lam hlam0 hlam1) s1 .b1'
      rw [AuxAction.swap_b1', hsw] at hq
      linarith
    · have hmax : vStar s1 = M.qValue vStar s1 .b1' := by
        apply le_antisymm _ (qValue_optValue2_le hL (U := U) hlam0 hlam1
          ((mem_auxAvail_b1'_iff hL s1).mpr ⟨by omega, by omega⟩))
        change vStar s1 ≤ _
        rw [← congrFun hvBell s1, DiscountedMDP.bellmanOptOp_apply]
        refine auxAction_sup'_le _ _ _
          (fun ha ↦ absurd ((mem_auxAvail_zero_iff L s1).mp (by rwa [auxMDP2_avail] at ha))
            (by omega))
          (fun _ ↦ by rcases hb1'_lt with h | h <;> linarith)
          (fun _ ↦ hb2'_lt.le.trans hle12.le) (fun _ ↦ le_rfl) (fun _ ↦ hle12.le)
      have hb1'_2 := qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b1'_iff hL s2).mpr ⟨by omega, by omega⟩)
      rw [qValue_auxMDP2_b1' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)]
        at hmax hb1'_2
      simp only [hs1i, hs1j, hs2i, hs2j] at hmax hb1'_2
      rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hmax
      rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hb1'_2
      let s1Up := intState L i (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      let s1Left :=
        intState L (i - 1) (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      have heq1 : AuxState.mk' i (j + 1 + 1)
          ((mem_auxIndexSet_iff L i).mpr (Or.inl ⟨by omega, by omega⟩))
          ((mem_auxIndexSet_iff L (j + 1 + 1)).mpr (Or.inl ⟨by omega, by omega⟩)) = s1Up := by
        ext <;> simp [s1Up, *]
      have heq1L : AuxState.mk' (i - 1) (j + 1 + 1)
          (sub_one_mem_auxIndexSet (by omega) (by omega))
          (add_one_mem_auxIndexSet (by omega) (by omega)) = s1Left := by
        ext <;> simp [s1Left, *]
      have heq2 : AuxState.mk' (i + 1) (j + 1)
          ((mem_auxIndexSet_iff L (i + 1)).mpr (Or.inl ⟨by omega, by omega⟩))
          (add_one_mem_auxIndexSet (by omega) (by omega)) =
          intState L (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) := by
        ext <;> simp [*]
      have heq3 : AuxState.mk' (i + 1 - 1) (j + 1)
          (sub_one_mem_auxIndexSet (by omega) (by omega))
          (add_one_mem_auxIndexSet (by omega) (by omega)) = s1 := by
        ext <;> simp [*]
      rw [heq1, heq1L] at hmax
      rw [heq2, heq3] at hb1'_2
      have hrecUp :=
        (ih (2 * L * (2 * (L - 3) - (i + (j + 1))) + ((L - 3) - (j + 1)) + L)
          (by rw [← hm, add_assoc, add_assoc]
              have hlt : 2 * (L - 3) - (i + (j + 1)) < 2 * (L - 3) - (i + j) := by omega
              exact mul_add_lt_of_lt hlt (by omega))).1
          i (j + 1) (by omega) (by omega) hiL3 rfl
      have hdiagL : 5 * (2 - lam) * vStar s1Left - (7 - 2 * lam) * vStar s1 ≤ U := by
        by_cases hij2 : i = j + 2
        · have hsw : s1Left = s1.swap := by ext <;> simp [s1Left, *]
          rw [hsw]; dsimp only [vStar]; rw [optValue2_swap]
          have hnp1 : optValue2 L U lam hL hlam0 hlam1 s1 ≤ 0 :=
            optValue2_nonpos hL hU hlam0 hlam1 s1
          nlinarith
        · have hsumL : i - 1 + (j + 1) = i + j := by omega
          have hrecL := (ih (2 * L * (2 * (L - 3) - (i - 1 + (j + 1))) +
                ((L - 3) - (j + 1)) + L)
                (by rw [← hm, hsumL]; omega)).1
                (i - 1) (j + 1) (by omega) (by omega) (by omega) rfl
          have heqB : intState L (i - 1 + 1) (j + 1) (by omega) (by omega) (by omega)
              (by omega) = s1 := by ext <;> simp [*]; omega
          rwa [heqB] at hrecL
      let s1Right := intState L (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
      have h1' : (6 - lam) * vStar s1 =
          -12 * U + 2 * lam * vStar s1 + 2 * lam * vStar s1Up + lam * vStar s1Left := by
        calc (6 - lam) * vStar s1
            = 6 * vStar s1 - lam * vStar s1 := by ring
          _ = 6 * (-2 * U + lam * (1 / 2 * vStar s1 + 1 / 3 * vStar s1Up +
                1 / 6 * vStar s1Left)) - lam * vStar s1 := by rw [← hmax]
          _ = -12 * U + 2 * lam * vStar s1 + 2 * lam * vStar s1Up + lam * vStar s1Left := by
              ring
      have h2' : -12 * U + 2 * lam * vStar s1Right + lam * vStar s1 + 2 * lam * vStar s2 ≤
          (6 - lam) * vStar s2 := by
        have hsc : 6 * (-2 * U + lam * (1 / 2 * vStar s2 + 1 / 3 * vStar s1Right +
            1 / 6 * vStar s1)) ≤ 6 * optValue2 L U lam hL hlam0 hlam1 s2 :=
          mul_le_mul_of_nonneg_left hb1'_2 (by norm_num)
        have heqL : 6 * (-2 * U + lam * (1 / 2 * vStar s2 + 1 / 3 * vStar s1Right +
            1 / 6 * vStar s1)) =
            -12 * U + 2 * lam * vStar s1Right + lam * vStar s1 + 3 * (lam * vStar s2) := by
          ring
        have heqR : (6 - lam) * vStar s2 = 6 * vStar s2 - lam * vStar s2 := by ring
        change _ ≤ (6 - lam) * optValue2 L U lam hL hlam0 hlam1 s2
        linarith only [hsc, heqL, heqR]
      have h3 : 2 * lam * (5 * (2 - lam) * vStar s1Up - (7 - 2 * lam) * vStar s1Right) ≤
          2 * lam * U :=
        mul_le_mul_of_nonneg_left hrecUp (by linarith only [hlam0])
      have h4 : lam * (5 * (2 - lam) * vStar s1Left - (7 - 2 * lam) * vStar s1) ≤
          lam * U :=
        mul_le_mul_of_nonneg_left hdiagL hlam0.le
      have hcomb : (6 - 3 * lam) *
          (5 * (2 - lam) * vStar s1 - (7 - 2 * lam) * vStar s2) ≤
          (6 - 3 * lam) * U := by
        have hstep1 : 5 * (2 - lam) * ((6 - lam) * vStar s1) =
            5 * (2 - lam) * (-12 * U + 2 * lam * vStar s1 + 2 * lam * vStar s1Up +
              lam * vStar s1Left) := by rw [h1']
        have hstep2 : (7 - 2 * lam) * (-12 * U + 2 * lam * vStar s1Right +
            lam * vStar s1 + 2 * lam * vStar s2) ≤ (7 - 2 * lam) * ((6 - lam) * vStar s2) :=
          mul_le_mul_of_nonneg_left h2' h72.le
        have h42 : 0 ≤ 42 * (1 - lam) * U := by positivity
        have hid : (6 - 3 * lam) * (5 * (2 - lam) * vStar s1 - (7 - 2 * lam) * vStar s2) -
            (6 - 3 * lam) * U =
            (5 * (2 - lam) * ((6 - lam) * vStar s1) -
              5 * (2 - lam) * (-12 * U + 2 * lam * vStar s1 + 2 * lam * vStar s1Up +
                lam * vStar s1Left)) +
            ((7 - 2 * lam) * (-12 * U + 2 * lam * vStar s1Right + lam * vStar s1 +
                2 * lam * vStar s2) - (7 - 2 * lam) * ((6 - lam) * vStar s2)) +
            (2 * lam * (5 * (2 - lam) * vStar s1Up - (7 - 2 * lam) * vStar s1Right) -
              2 * lam * U) +
            (lam * (5 * (2 - lam) * vStar s1Left - (7 - 2 * lam) * vStar s1) - lam * U) -
            42 * (1 - lam) * U := by ring
        linarith only [hstep1, hstep2, h3, h4, h42, hid]
      have h63 : 0 < 6 - 3 * lam := by linarith only [hlam1]
      exact le_of_mul_le_mul_left hcomb h63

private theorem optValue2_bilinear_border_step {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : ℕ)
    (ih : ∀ m' < m,
      BilinearInteriorBound L U lam hL hlam0 hlam1 m' ∧
      BilinearBorderBound L U lam hL hlam0 hlam1 m') :
    BilinearBorderBound L U lam hL hlam0 hlam1 m := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  have hvBell : M.bellmanOptOp vStar = vStar := bellmanOptOp_optValue2_eq hL hlam0 hlam1
  have h1m : 0 < 1 - lam := by linarith
  have h2m : 0 < 2 - lam := by linarith
  have h3m : 0 < 3 - lam := by linarith
  have h6m : 0 < 6 - lam := by linarith
  have h72 : 0 < 7 - 2 * lam := by linarith
  intro y hy2 hyL3 hm
  let sb := intState L (L - 2) y (by omega) le_rfl hy2 (by omega)
  let sb1 := intState L (L - 2) (y + 1) (by omega) le_rfl (by omega) (by omega)
  have hsbi : sb.i = L - 2 := intState_i ..
  have hsbj : sb.j = y := intState_j ..
  have hsb1i : sb1.i = L - 2 := intState_i ..
  have hsb1j : sb1.j = y + 1 := intState_j ..
  have hb2'_step : vStar sb1 = M.qValue vStar sb1 .b2' →
      5 * lam * vStar sb1 - (7 - 2 * lam) * vStar sb < 21 * U := by
    intro hmax
    have hb2'_sb := qValue_optValue2_le hL (U := U) hlam0 hlam1
      ((mem_auxAvail_b2'_iff hL sb).mpr ⟨by omega, by omega⟩)
    rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)]
      at hmax hb2'_sb
    split_ifs at hmax hb2'_sb
    have htop : (7 - 2 * lam) * vStar (AuxState.mk' L y (self_mem_auxIndexSet L)
        ((mem_auxIndexSet_iff L y).mpr (Or.inl ⟨hy2, by omega⟩))) =
        -21 * U + 5 * lam * vStar (AuxState.mk' L (y + 1) (self_mem_auxIndexSet L)
          (add_one_mem_auxIndexSet hy2 hyL3)) :=
      optValue2_right_edge_step hL (U := U) hlam0 hlam1 hy2 hyL3
    have heq1 : AuxState.mk' L sb1.j (self_mem_auxIndexSet L) sb1.j_mem =
        AuxState.mk' L (y + 1) (self_mem_auxIndexSet L)
          (add_one_mem_auxIndexSet hy2 hyL3) := by ext <;> simp [*]
    have heq2 : AuxState.mk' L sb.j (self_mem_auxIndexSet L) sb.j_mem =
        AuxState.mk' L y (self_mem_auxIndexSet L)
          ((mem_auxIndexSet_iff L y).mpr (Or.inl ⟨hy2, by omega⟩)) := by
      ext <;> simp [*]
    rw [heq1] at hmax; rw [heq2] at hb2'_sb
    set T1 := vStar (AuxState.mk' L (y + 1) (self_mem_auxIndexSet L)
      (add_one_mem_auxIndexSet hy2 hyL3))
    set T0 := vStar (AuxState.mk' L y (self_mem_auxIndexSet L)
      ((mem_auxIndexSet_iff L y).mpr (Or.inl ⟨hy2, by omega⟩)))
    have h1 : 5 * lam * ((3 - lam) * vStar sb1) = 5 * lam * (-6 * U + 2 * lam * T1) :=
      congrArg (5 * lam * ·) (by linarith)
    have h2 : (7 - 2 * lam) * (-6 * U + 2 * lam * T0) ≤
        (7 - 2 * lam) * ((3 - lam) * vStar sb) :=
      mul_le_mul_of_nonneg_left (by linarith) h72.le
    have hcomb : (3 - lam) * (5 * lam * vStar sb1 - (7 - 2 * lam) * vStar sb) ≤ 42 * U := by
      have hring : (3 - lam) * (5 * lam * vStar sb1 - (7 - 2 * lam) * vStar sb) =
          5 * lam * ((3 - lam) * vStar sb1) - (7 - 2 * lam) * ((3 - lam) * vStar sb) := by
        ring
      have hring2 : 5 * lam * (-6 * U + 2 * lam * T1) -
          (7 - 2 * lam) * (-6 * U + 2 * lam * T0) =
          42 * (1 - lam) * U + 2 * lam * (5 * lam * T1 - (7 - 2 * lam) * T0) := by ring
      have htop' : 2 * lam * (5 * lam * T1 - (7 - 2 * lam) * T0) = 2 * lam * (21 * U) :=
        congrArg (2 * lam * ·) (by linarith)
      linarith
    have hm4 : 0 < 21 * (1 - lam) * U := by positivity
    have hlt3 : (3 - lam) * (5 * lam * vStar sb1 - (7 - 2 * lam) * vStar sb) <
        (3 - lam) * (21 * U) := by linarith
    exact lt_of_mul_lt_mul_left hlt3 h3m.le
  have hb1_lt_sb1 : M.qValue vStar sb1 .b1 < vStar sb1 := by
    by_cases hyTop : y + 1 = L - 2
    · exact (qValue_optValue2_b1_lt_b1' hL hU hlam0 hlam1 (by omega) (by omega)
        (by omega)).trans_le (qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b1'_iff hL sb1).mpr ⟨by omega, by omega⟩))
    · have hrec1 := (ih (2 * L * ((L - 3) - (y + 1)) + L)
        (by rw [← hm]
            have hlt : (L - 3) - (y + 1) < (L - 3) - y := by omega
            exact mul_add_lt_of_lt hlt (by omega))).2
        (y + 1) (by omega) (by omega) rfl
      rw [qValue_auxMDP2_b1 hL U lam hlam0.le hlam1 vStar (by omega)]
      split_ifs
      · omega
      · have heqU : AuxState.mk' sb1.i (sb1.j + 1) sb1.i_mem
            (add_one_mem_auxIndexSet (sb1.two_le_j (by omega)) (by omega)) =
            intState L (L - 2) (y + 1 + 1) (by omega) le_rfl (by omega) (by omega) := by
          ext <;> simp [sb1, *]
        rw [heqU]
        dsimp only [vStar]
        linarith
  have hb2_lt_sb1 : M.qValue vStar sb1 .b2 < M.qValue vStar sb1 .b2' :=
    qValue_optValue2_b2_lt_b2' hL hU hlam0 hlam1 (by omega) (by omega) (by omega)
  by_cases hle12 : M.qValue vStar sb1 .b1' ≤ M.qValue vStar sb1 .b2'
  · have hmax : vStar sb1 = M.qValue vStar sb1 .b2' := by
      apply le_antisymm _ (qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b2'_iff hL sb1).mpr ⟨by omega, by omega⟩))
      by_contra hnot
      push Not at hnot
      change M.qValue vStar sb1 .b2' < vStar sb1 at hnot
      have hlt : M.bellmanOptOp vStar sb1 < vStar sb1 := by
        rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_lt_iff]
        intro a ha
        rw [auxMDP2_avail] at ha
        cases a with
        | zero => exact absurd ((mem_auxAvail_zero_iff L sb1).mp ha) (by omega)
        | b1 => exact hb1_lt_sb1
        | b2 => exact hb2_lt_sb1.trans hnot
        | b1' => exact hle12.trans_lt hnot
        | b2' => exact hnot
      rw [congrFun hvBell sb1] at hlt
      exact lt_irrefl _ hlt
    exact hb2'_step hmax
  · push Not at hle12
    by_cases hyTop : y + 1 = L - 2
    · exfalso
      have hsw : sb1.swap = sb1 := by ext <;> simp [*]
      have hq := qValue_auxMDP2_swap L U lam hL hlam0.le hlam1
        (optValue2_swap hL U lam hlam0 hlam1) sb1 .b1'
      rw [AuxAction.swap_b1', hsw] at hq
      linarith
    · have hmax : vStar sb1 = M.qValue vStar sb1 .b1' := by
        apply le_antisymm _ (qValue_optValue2_le hL (U := U) hlam0 hlam1
          ((mem_auxAvail_b1'_iff hL sb1).mpr ⟨by omega, by omega⟩))
        by_contra hnot
        push Not at hnot
        change M.qValue vStar sb1 .b1' < vStar sb1 at hnot
        have hlt : M.bellmanOptOp vStar sb1 < vStar sb1 := by
          rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_lt_iff]
          intro a ha
          rw [auxMDP2_avail] at ha
          cases a with
          | zero => exact absurd ((mem_auxAvail_zero_iff L sb1).mp ha) (by omega)
          | b1 => exact hb1_lt_sb1
          | b2 => exact hb2_lt_sb1.trans (hle12.trans_le hnot.le)
          | b1' => exact hnot
          | b2' => exact hle12.trans_le hnot.le
        rw [congrFun hvBell sb1] at hlt
        exact lt_irrefl _ hlt
      have hrec := (ih (2 * L * ((L - 3) - (y + 1)) + L)
        (by rw [← hm]
            have hlt : (L - 3) - (y + 1) < (L - 3) - y := by omega
            exact mul_add_lt_of_lt hlt (by omega))).2
        (y + 1) (by omega) (by omega) rfl
      have hb1'_sb := qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b1'_iff hL sb).mpr ⟨by omega, by omega⟩)
      rw [qValue_auxMDP2_b1' hL U lam hlam0.le hlam1 vStar (by omega) (by omega)]
        at hmax hb1'_sb
      simp only [hsbi, hsbj, hsb1i, hsb1j] at hmax hb1'_sb
      rw [dite_eq_right hyTop, dite_eq_right (by omega)] at hmax
      rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hb1'_sb
      let sb1Up := intState L (L - 2) (y + 1 + 1) (by omega) le_rfl (by omega) (by omega)
      let sb1Left :=
        intState L (L - 2 - 1) (y + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      let sL1 := intState L (L - 3) (y + 1) (by omega) (by omega) (by omega) (by omega)
      have hsL1i : sL1.i = L - 3 := intState_i ..
      have hsL1j : sL1.j = y + 1 := intState_j ..
      have heqU : AuxState.mk' (L - 2) (y + 1 + 1)
          ((mem_auxIndexSet_iff L (L - 2)).mpr (Or.inl ⟨by omega, le_rfl⟩))
          ((mem_auxIndexSet_iff L (y + 1 + 1)).mpr (Or.inl ⟨by omega, by omega⟩)) =
          sb1Up := by
        ext <;> simp [sb1Up, *]
      have heqUL : AuxState.mk' (L - 2 - 1) (y + 1 + 1)
          (sub_one_mem_auxIndexSet (by omega) (by omega))
          (add_one_mem_auxIndexSet (by omega) (by omega)) = sb1Left := by
        ext <;> simp [sb1Left, *]
      rw [heqU, heqUL] at hmax
      have hdiagL : 5 * (2 - lam) * vStar sb1Left - (7 - 2 * lam) * vStar sb1 ≤ U := by
        by_cases hy3 : y + 1 = L - 3
        · have hsw : sb1Left = sb1.swap := by ext <;> simp [sb1Left, *] <;> omega
          rw [hsw]; dsimp only [vStar]; rw [optValue2_swap]
          have hnp : optValue2 L U lam hL hlam0 hlam1 sb1 ≤ 0 :=
            optValue2_nonpos hL hU hlam0 hlam1 sb1
          have hprod : (3 - 3 * lam) * optValue2 L U lam hL hlam0 hlam1 sb1 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith only [hlam1]) hnp
          have hid : 5 * (2 - lam) * optValue2 L U lam hL hlam0 hlam1 sb1 -
              (7 - 2 * lam) * optValue2 L U lam hL hlam0 hlam1 sb1 =
              (3 - 3 * lam) * optValue2 L U lam hL hlam0 hlam1 sb1 := by ring
          linarith only [hprod, hid, hU]
        · have hrecD := (ih _ (hm ▸ measure_border_diag_lt hL hy2 (by omega))).1
              (L - 3) (y + 1) (by omega) (by omega) le_rfl rfl
          have heqA : intState L (L - 3) (y + 1 + 1) (by omega) (by omega) (by omega)
              (by omega) = sb1Left :=
            AuxState.ext (by simp only [sb1Left, intState_i]; rw [Nat.sub_sub])
              (by simp only [sb1Left, intState_j])
          have heqB : intState L (L - 3 + 1) (y + 1) (by omega) (by omega) (by omega)
              (by omega) = sb1 :=
            AuxState.ext (by simp only [sb1, intState_i]; omega) (by simp only [sb1, intState_j])
          exact heqA ▸ heqB ▸ hrecD
      have heqSb1 : AuxState.mk' (L - 2) (y + 1) (hsbi ▸ sb.i_mem)
          (add_one_mem_auxIndexSet hy2 (by omega)) = sb1 := by
        ext <;> simp only [sb1, intState_i, intState_j, AuxState.i_mk', AuxState.j_mk']
      rw [heqSb1, auxState_mk'_sub_two_sub_one hL hy2 hyL3] at hb1'_sb
      have hj1L2 : y + 1 ≤ L - 2 := by omega
      have hsL1_avail : AuxAction.b2' ∈ auxAvail L sL1 :=
        (mem_auxAvail_b2'_iff hL sL1).mpr
          ⟨hsL1i ▸ Nat.sub_le_sub_left (by decide) L, hsL1j ▸ hj1L2⟩
      have hb2'_sL1 := qValue_optValue2_le hL (U := U) hlam0 hlam1 hsL1_avail
      rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar
        (hsL1i ▸ Nat.sub_le_sub_left (by decide) L) (hsL1j ▸ hj1L2)]
        at hb2'_sL1
      simp only [hsL1i, hsL1j] at hb2'_sL1
      rw [dite_eq_right (by omega), dite_eq_left (by omega)] at hb2'_sL1
      rw [auxState_mk'_sub_three_succ hL hy2 hyL3] at hb2'_sL1
      have h1' : (6 - lam) * vStar sb1 =
          -12 * U + 2 * lam * vStar sb1 + 2 * lam * vStar sb1Up + lam * vStar sb1Left := by
        calc (6 - lam) * vStar sb1
            = 6 * vStar sb1 - lam * vStar sb1 := by ring
          _ = 6 * (-2 * U + lam * (1 / 2 * vStar sb1 + 1 / 3 * vStar sb1Up +
                1 / 6 * vStar sb1Left)) - lam * vStar sb1 := by rw [← hmax]
          _ = -12 * U + 2 * lam * vStar sb1 + 2 * lam * vStar sb1Up + lam * vStar sb1Left := by
              ring
      have h2' : -12 * U + 2 * lam * vStar sb1 + lam * vStar sL1 + 2 * lam * vStar sb ≤
          (6 - lam) * vStar sb := by
        have hsc : 6 * (-2 * U + lam * (1 / 2 * vStar sb + 1 / 3 * vStar sb1 +
            1 / 6 * vStar sL1)) ≤ 6 * optValue2 L U lam hL hlam0 hlam1 sb :=
          mul_le_mul_of_nonneg_left hb1'_sb (by norm_num)
        have heqL : 6 * (-2 * U + lam * (1 / 2 * vStar sb + 1 / 3 * vStar sb1 +
            1 / 6 * vStar sL1)) =
            -12 * U + 2 * lam * vStar sb1 + lam * vStar sL1 + 3 * (lam * vStar sb) := by
          ring
        have heqR : (6 - lam) * vStar sb = 6 * vStar sb - lam * vStar sb := by ring
        change _ ≤ (6 - lam) * optValue2 L U lam hL hlam0 hlam1 sb
        linarith only [hsc, heqL, heqR]
      have hstep1 : (2 - lam) * (5 * lam * ((6 - lam) * vStar sb1)) =
          (2 - lam) * (5 * lam * (-12 * U + 2 * lam * vStar sb1 + 2 * lam * vStar sb1Up +
            lam * vStar sb1Left)) := by rw [h1']
      have hstep2 : (2 - lam) * ((7 - 2 * lam) * (-12 * U + 2 * lam * vStar sb1 +
          lam * vStar sL1 + 2 * lam * vStar sb)) ≤
          (2 - lam) * ((7 - 2 * lam) * ((6 - lam) * vStar sb)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' h72.le) h2m.le
      have h3 : 2 * lam * (2 - lam) * (5 * lam * vStar sb1Up - (7 - 2 * lam) * vStar sb1) ≤
          2 * lam * (2 - lam) * (21 * U) :=
        mul_le_mul_of_nonneg_left hrec.le (by positivity)
      have h5 : lam * (5 * (2 - lam) * vStar sb1Left) ≤
          lam * ((7 - 2 * lam) * vStar sb1 + U) := by
        have h5' : 5 * (2 - lam) * vStar sb1Left ≤ (7 - 2 * lam) * vStar sb1 + U := by
          linarith only [hdiagL]
        exact mul_le_mul_of_nonneg_left h5' hlam0.le
      have h6 : (7 - 2 * lam) * (-(2 - lam) * vStar sL1) ≤
          (7 - 2 * lam) * (4 * U - lam * vStar sb1) := by
        have heq1 : -(2 - lam) * vStar sL1 = -2 * vStar sL1 + lam * vStar sL1 := by ring
        have heq2 : (2 - lam) * vStar sL1 = 2 * vStar sL1 - lam * vStar sL1 := by ring
        have h6' : -(2 - lam) * vStar sL1 ≤ 4 * U - lam * vStar sb1 := by
          linarith only [hb2'_sL1, heq1, heq2]
        exact mul_le_mul_of_nonneg_left h6' h72.le
      have h56 : lam * (5 * (2 - lam) * vStar sb1Left) +
          (7 - 2 * lam) * (-(2 - lam) * vStar sL1) ≤ (28 - 7 * lam) * U := by
        have hsum : lam * ((7 - 2 * lam) * vStar sb1 + U) +
            (7 - 2 * lam) * (4 * U - lam * vStar sb1) = (28 - 7 * lam) * U := by ring
        linarith only [h5, h6, hsum]
      have h7 : lam * (lam * (5 * (2 - lam) * vStar sb1Left) +
          (7 - 2 * lam) * (-(2 - lam) * vStar sL1)) ≤ lam * ((28 - 7 * lam) * U) :=
        mul_le_mul_of_nonneg_left h56 hlam0.le
      have hm5 : 0 < 28 * (1 - lam) * (3 - lam) * U := by positivity
      have hid : (2 - lam) * (6 - 3 * lam) * (5 * lam * vStar sb1 - (7 - 2 * lam) * vStar sb) -
          (2 - lam) * (6 - 3 * lam) * (21 * U) =
          ((2 - lam) * (5 * lam * ((6 - lam) * vStar sb1)) -
            (2 - lam) * (5 * lam * (-12 * U + 2 * lam * vStar sb1 + 2 * lam * vStar sb1Up +
              lam * vStar sb1Left))) +
          ((2 - lam) * ((7 - 2 * lam) * (-12 * U + 2 * lam * vStar sb1 + lam * vStar sL1 +
              2 * lam * vStar sb)) -
            (2 - lam) * ((7 - 2 * lam) * ((6 - lam) * vStar sb))) +
          (2 * lam * (2 - lam) * (5 * lam * vStar sb1Up - (7 - 2 * lam) * vStar sb1) -
            2 * lam * (2 - lam) * (21 * U)) +
          (lam * (lam * (5 * (2 - lam) * vStar sb1Left) +
              (7 - 2 * lam) * (-(2 - lam) * vStar sL1)) -
            lam * ((28 - 7 * lam) * U)) -
          28 * (1 - lam) * (3 - lam) * U := by ring
      have hfin : (2 - lam) * (6 - 3 * lam) * (5 * lam * vStar sb1 - (7 - 2 * lam) * vStar sb) <
          (2 - lam) * (6 - 3 * lam) * (21 * U) := by
        linarith only [hstep1, hstep2, h3, h7, hm5, hid]
      have hpos : 0 < (2 - lam) * (6 - 3 * lam) :=
        mul_pos h2m (by linarith only [hlam1])
      exact lt_of_mul_lt_mul_left hfin hpos.le

private theorem optValue2_bilinear_bounds {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : ℕ) :
    BilinearInteriorBound L U lam hL hlam0 hlam1 m ∧
    BilinearBorderBound L U lam hL hlam0 hlam1 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    exact ⟨optValue2_bilinear_interior_step hL hU hlam0 hlam1 m ih,
      optValue2_bilinear_border_step hL hU hlam0 hlam1 m ih⟩

private theorem qValue_optValue2_b1_lt_at_L_sub_two {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hi : s.i = L - 2) (hjL3 : s.j ≤ L - 3) :
    (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b1 <
      optValue2 L U lam hL hlam0 hlam1 s := by
  have hj2 := s.two_le_j (by omega)
  have hbil := (optValue2_bilinear_bounds hL hU hlam0 hlam1
    (2 * L * ((L - 3) - s.j) + L)).2 s.j hj2 hjL3 rfl
  rw [qValue_auxMDP2_b1 hL U lam hlam0.le hlam1 _ (by omega)]
  split_ifs
  · omega
  · have heq1 : AuxState.mk' s.i (s.j + 1) s.i_mem
        (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega)) =
        intState L (L - 2) (s.j + 1) (by omega) le_rfl (by omega) (by omega) := by
      ext <;> simp [*]
    have heq2 : intState L (L - 2) s.j (by omega) le_rfl hj2 (by omega) = s := by
      ext <;> simp [*]
    rw [heq1]
    rw [heq2] at hbil
    linarith

private theorem qValue_optValue2_b1_lt_optValue2 {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hi3 : 3 ≤ s.i)
    (hiL2 : s.i ≤ L - 2) (hjL2 : s.j ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b1 <
      optValue2 L U lam hL hlam0 hlam1 s := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  have hb1'Le := qValue_optValue2_le hL (U := U) hlam0 hlam1
    ((mem_auxAvail_b1'_iff hL s).mpr ⟨hiL2, hjL2⟩)
  by_cases hij : s.i ≤ s.j
  · exact (qValue_optValue2_b1_lt_b1' hL hU hlam0 hlam1 hiL2 hjL2 hij).trans_le hb1'Le
  · have hjlt : s.j < s.i := by omega
    by_cases hiTop : s.i = L - 2
    · exact qValue_optValue2_b1_lt_at_L_sub_two hL hU hlam0 hlam1 hiTop (by omega)
    · have hj2 := s.two_le_j (by omega)
      have hiL3 : s.i ≤ L - 3 := by omega
      have hjL3 : s.j ≤ L - 3 := by omega
      let sUp := intState L s.i (s.j + 1) (by omega) hiL2 (by omega) (by omega)
      let sRight := intState L (s.i + 1) s.j (by omega) (by omega) hj2 hjL2
      have hb2'Le := qValue_optValue2_le hL (U := U) hlam0 hlam1
        ((mem_auxAvail_b2'_iff hL s).mpr ⟨hiL2, hjL2⟩)
      rw [qValue_auxMDP2_b2' hL U lam hlam0.le hlam1 vStar hiL2 hjL2] at hb2'Le
      split_ifs at hb2'Le
      · have heqR : AuxState.mk' (s.i + 1) s.j
            (add_one_mem_auxIndexSet (s.two_le_i (by omega)) (by omega)) s.j_mem = sRight := by
          ext <;> simp [sRight]
        rw [heqR] at hb2'Le
        have hbil :=
          (optValue2_bilinear_bounds hL hU hlam0 hlam1
            (2 * L * (2 * (L - 3) - (s.i + s.j)) + ((L - 3) - s.j) + L)).1
            s.i s.j hj2 hjlt hiL3 rfl
        by_contra hnot
        push Not at hnot
        rw [qValue_auxMDP2_b1 hL U lam hlam0.le hlam1 vStar hjL2] at hnot
        split_ifs at hnot
        · omega
        · have heqU : AuxState.mk' s.i (s.j + 1) s.i_mem
              (add_one_mem_auxIndexSet (s.two_le_j (by omega)) (by omega)) = sUp := by
            ext <;> simp [sUp]
          rw [heqU] at hnot
          have h1 : (7 - 2 * lam) * vStar s ≤ -21 * U + 5 * lam * vStar sUp := by linarith
          have h2 : -4 * U + lam * vStar sRight ≤ (2 - lam) * vStar s := by linarith
          have h2m : 0 < 2 - lam := by linarith
          have h72 : 0 < 7 - 2 * lam := by linarith
          have h1m : 0 < 1 - lam := by linarith
          have h3 : (2 - lam) * ((7 - 2 * lam) * vStar s) ≤
              (2 - lam) * (-21 * U + 5 * lam * vStar sUp) :=
            mul_le_mul_of_nonneg_left h1 h2m.le
          have h4 : (7 - 2 * lam) * (-4 * U + lam * vStar sRight) ≤
              (7 - 2 * lam) * ((2 - lam) * vStar s) :=
            mul_le_mul_of_nonneg_left h2 h72.le
          have h5 : lam * (5 * (2 - lam) * vStar sUp - (7 - 2 * lam) * vStar sRight) ≤ lam * U :=
            mul_le_mul_of_nonneg_left hbil hlam0.le
          have hm : 0 < 14 * (1 - lam) * U := by positivity
          linarith
      · omega

private theorem qValue_optValue2_b2_lt_optValue2 {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hj3 : 3 ≤ s.j) (hjL2 : s.j ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0.le hlam1).qValue (optValue2 L U lam hL hlam0 hlam1) s .b2 <
      optValue2 L U lam hL hlam0 hlam1 s := by
  have h1 := qValue_optValue2_b1_lt_optValue2 hL hU hlam0 hlam1 (s := s.swap)
    (by simpa using hj3) (by simpa using hjL2) (by simpa using hiL2)
  have h2 :=
    qValue_auxMDP2_swap L U lam hL hlam0.le hlam1 (optValue2_swap hL U lam hlam0 hlam1) s .b2
  rw [AuxAction.swap_b2] at h2
  rw [optValue2_swap] at h1
  linarith

private theorem optimalActions_auxMDP2_of_avail_singleton {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} {a : AuxAction}
    (hav : auxAvail L s = {a}) :
    (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions (optValue2 L U lam hL hlam0 hlam1) s =
      {a} := by
  ext b
  rw [DiscountedMDP.mem_optimalActions_iff, auxMDP2_avail, hav, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, (bellmanOptOp_auxMDP2_eq_of_singleton hL U lam hlam0.le hlam1 _ s b hav).symm⟩

/-- At `(L, L)`, the unique optimal action is `0`. -/
theorem optimalActions_auxMDP2_terminal {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi : s.i = L) (hj : s.j = L) :
    (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions (optValue2 L U lam hL hlam0 hlam1) s =
      {AuxAction.zero} :=
  optimalActions_auxMDP2_of_avail_singleton hL hlam0 hlam1
    (by rw [auxAvail_def]; split_ifs <;> simp_all)

/-- On the right boundary `i = L, j ≤ L - 2`, the unique optimal action is `b₁`. -/
theorem optimalActions_auxMDP2_right_edge {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hi : s.i = L) (hjL2 : s.j ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions (optValue2 L U lam hL hlam0 hlam1) s =
      {AuxAction.b1} :=
  optimalActions_auxMDP2_of_avail_singleton hL hlam0 hlam1
    (by rw [auxAvail_def]; split_ifs <;> simp_all; omega)

/-- On the top boundary `i ≤ L - 2, j = L`, the unique optimal action is `b₂`. -/
theorem optimalActions_auxMDP2_top_edge {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2) (hj : s.j = L) :
    (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions (optValue2 L U lam hL hlam0 hlam1) s =
      {AuxAction.b2} :=
  optimalActions_auxMDP2_of_avail_singleton hL hlam0 hlam1
    (by rw [auxAvail_def]; split_ifs <;> simp_all; omega)

/-- At every interior state `i, j ≤ L - 2`, the Bellman-optimal action set is nonempty and
contained strictly in the corner actions `{b₁', b₂'}`. -/
theorem optimalActions_auxMDP2_interior_subset {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2) :
    ((auxMDP2 L U lam hL hlam0.le hlam1).optimalActions
      (optValue2 L U lam hL hlam0 hlam1) s).Nonempty ∧
      (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions (optValue2 L U lam hL hlam0 hlam1) s ⊆
        {AuxAction.b1', AuxAction.b2'} := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  refine ⟨M.optimalActions_nonempty vStar s, fun a ha ↦ ?_⟩
  rw [DiscountedMDP.mem_optimalActions_iff, auxMDP2_avail,
    congrFun (bellmanOptOp_optValue2_eq hL (U := U) hlam0 hlam1) s] at ha
  cases a with
  | zero => have := (mem_auxAvail_zero_iff L s).mp ha.1; omega
  | b1 =>
    obtain ⟨hi3, _⟩ := (mem_auxAvail_b1_iff hL s).mp ha.1
    linarith [qValue_optValue2_b1_lt_optValue2 hL hU hlam0 hlam1 hi3 hiL2 hjL2]
  | b2 =>
    obtain ⟨_, hj3⟩ := (mem_auxAvail_b2_iff hL s).mp ha.1
    linarith [qValue_optValue2_b2_lt_optValue2 hL hU hlam0 hlam1 hiL2 hj3 hjL2]
  | b1' => simp
  | b2' => simp

/-- Along the diagonal `i = j ≤ L - 2`, both corner actions `{b₁', b₂'}` are Bellman-optimal. -/
theorem optimalActions_auxMDP2_diagonal {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : AuxState L} (hij : s.i = s.j)
    (hiL2 : s.i ≤ L - 2) :
    (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions (optValue2 L U lam hL hlam0 hlam1) s =
      {AuxAction.b1', AuxAction.b2'} := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  obtain ⟨⟨b, hb⟩, hsub⟩ :=
    optimalActions_auxMDP2_interior_subset hL hU hlam0 hlam1 hiL2 (hij ▸ hiL2)
  have hsw : s.swap = s := by ext <;> simp [hij]
  have hqSym : M.qValue vStar s .b1' = M.qValue vStar s .b2' := by
    have h :=
      qValue_auxMDP2_swap L U lam hL hlam0.le hlam1 (optValue2_swap hL U lam hlam0 hlam1) s .b1'
    rw [AuxAction.swap_b1', hsw] at h
    exact h.symm
  have hbSub := hsub hb
  ext a
  refine ⟨fun ha ↦ hsub ha, fun ha ↦ ?_⟩
  rw [DiscountedMDP.mem_optimalActions_iff, auxMDP2_avail] at hb ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hbSub
  rcases ha with rfl | rfl <;> rcases hbSub with rfl | rfl
  · exact hb
  · exact ⟨(mem_auxAvail_b1'_iff hL s).mpr ⟨hiL2, hij ▸ hiL2⟩, hqSym.trans hb.2⟩
  · exact ⟨(mem_auxAvail_b2'_iff hL s).mpr ⟨hiL2, hij ▸ hiL2⟩, hqSym.symm.trans hb.2⟩
  · exact hb

/-- **Theorem 2.3 (`Final_2.0__October_2025_.tex:726-737`, sound core)** — Corner-action optimality
and diagonal characterization for the energy-cost reward `r̂₂`: for all `5 ≤ L`, `0 < U`,
`0 < λ < 1`, and any optimal stationary deterministic policy `d*` in `auxMDP2 L U λ`:
1. `d*(L, L) = 0`;
2. `d*(L, j) = b₁` for `j ≤ L - 2`, and `d*(i, L) = b₂` for `i ≤ L - 2`;
3. `d*(i, j) ∈ {b₁', b₂'}` for all interior states `i, j ≤ L - 2`;
4. On the diagonal `i = j ≤ L - 2`, both `b₁'` and `b₂'` belong to the Bellman-optimal action
   set `A^*_{v^*_λ}(i, i)`. -/
theorem thm2_corner_optimality {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hU : 0 < U)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {dStar : AuxState L → AuxAction}
    (hopt : (auxMDP2 L U lam hL hlam0.le hlam1).IsOptimal dStar) :
    (∀ s : AuxState L, s.i = L → s.j = L → dStar s = .zero) ∧
    (∀ s : AuxState L, s.i = L → s.j ≤ L - 2 → dStar s = .b1) ∧
    (∀ s : AuxState L, s.i ≤ L - 2 → s.j = L → dStar s = .b2) ∧
    (∀ s : AuxState L, s.i ≤ L - 2 → s.j ≤ L - 2 →
      dStar s ∈ ({AuxAction.b1', AuxAction.b2'} : Finset AuxAction)) ∧
    (∀ s : AuxState L, s.i = s.j → s.i ≤ L - 2 →
      ({AuxAction.b1', AuxAction.b2'} : Finset AuxAction) ⊆
        (auxMDP2 L U lam hL hlam0.le hlam1).optimalActions
          (optValue2 L U lam hL hlam0 hlam1) s) := by
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  have hpol := ((M.isOptimal_iff dStar).mp hopt).1
  have hmem : ∀ s, dStar s ∈ M.optimalActions (optValue2 L U lam hL hlam0 hlam1) s :=
    (M.isOptimal_iff_of_bellmanOptOp_eq (bellmanOptOp_optValue2_eq hL hlam0 hlam1) hpol).mp hopt
  refine ⟨fun s hi hj ↦ ?_, fun s hi hjL2 ↦ ?_, fun s hiL2 hj ↦ ?_, fun s hiL2 hjL2 ↦ ?_,
    fun s hij hiL2 ↦ ?_⟩
  · simpa only [M, optimalActions_auxMDP2_terminal hL hlam0 hlam1 hi hj, Finset.mem_singleton]
      using hmem s
  · simpa only [M, optimalActions_auxMDP2_right_edge hL hlam0 hlam1 hi hjL2, Finset.mem_singleton]
      using hmem s
  · simpa only [M, optimalActions_auxMDP2_top_edge hL hlam0 hlam1 hiL2 hj, Finset.mem_singleton]
      using hmem s
  · exact (optimalActions_auxMDP2_interior_subset hL hU hlam0 hlam1 hiL2 hjL2).2 (hmem s)
  · rw [optimalActions_auxMDP2_diagonal hL hU hlam0 hlam1 hij hiL2]

end CornerOptimality

end Papers.arxiv_2603_18903
