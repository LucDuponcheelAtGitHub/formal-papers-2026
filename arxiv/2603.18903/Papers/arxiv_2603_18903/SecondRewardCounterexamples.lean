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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Off-Diagonal Counterexamples for Energy-Cost Reward `r̂₂` (Theorem 2.3)

Formalizes exact rational Bellman fixed-point counterexamples to the literal off-diagonal tie and
`i = L - 2` column formulas in Theorem 2.3 (`Final_2.0__October_2025_.tex:726-737`) and Section 3.2
(`lines 888–1029`) of Baldassarri and de Jongh (`arXiv:2603.18903v1`):

1. `Papers.arxiv_2603_18903.not_thm2_off_diagonal_tie_example`: For `L = 6`, `U = 1`, `λ = 1 / 2`
   at `s = (3, 2)` (`2 ≤ j < i < L - 2`), the `1 / 6` corner-sliding penalty in `(2.21)` causes
   `Q^*(s, b₁') < Q^*(s, b₂')`, refuting `A^*(i, j) = {b₁', b₂'}` for off-diagonal interior
   states.
2. `Papers.arxiv_2603_18903.not_thm2_L_minus_2_col_example`: For `L = 5`, `U = 1`, `λ = 9 / 10`
   at `s = (3, 2)` where `i = L - 2 = 3`, `Q^*(s, b₁') < Q^*(s, b₂')`, refuting
   `A^*(L - 2, j) = {b₁'}`.

## Source correspondence

Anchored to `Final_2.0__October_2025_.tex` (`arXiv:2603.18903v1`):
- Theorem 2.3 (lines 726–737) and Section 3.2 (equation `(3.27)`, line 899).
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

section LiteralCounterexamples

private noncomputable def ceVal6 (s : AuxState 6) : ℝ :=
  if s.i = 2 then
    if s.j = 2 then -12629 / 3159 else if s.j = 3 then -4205 / 1053
    else if s.j = 4 then -1397 / 351 else -287 / 52
  else if s.i = 3 then
    if s.j = 2 then -4205 / 1053 else if s.j = 3 then -155 / 39
    else if s.j = 4 then -51 / 13 else -63 / 13
  else if s.i = 4 then
    if s.j = 2 then -1397 / 351 else if s.j = 3 then -51 / 13
    else if s.j = 4 then -48 / 13 else -42 / 13
  else
    if s.j = 2 then -287 / 52 else if s.j = 3 then -63 / 13
    else if s.j = 4 then -42 / 13 else 0

private theorem bellmanOptOp_eq_of_grid {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ)
    (hint : ∀ s : AuxState L, s.i ≤ L - 2 → s.j ≤ L - 2 →
      (auxMDP2 L U lam hL hlam0 hlam1).bellmanOptOp v s = v s)
    (htop : ∀ s : AuxState L, s.i ≤ L - 2 → s.j = L →
      (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b2 = v s)
    (hright : ∀ s : AuxState L, s.i = L → s.j ≤ L - 2 →
      (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b1 = v s)
    (hterm : ∀ s : AuxState L, s.i = L → s.j = L → lam * v s = v s) :
    (auxMDP2 L U lam hL hlam0 hlam1).bellmanOptOp v = v := by
  ext s
  have hi' := (mem_auxIndexSet_iff L s.i).mp s.i_mem
  have hj' := (mem_auxIndexSet_iff L s.j).mp s.j_mem
  rcases hi' with ⟨_, hi2⟩ | hiL <;> rcases hj' with ⟨_, hj2⟩ | hjL
  · exact hint s hi2 hj2
  · have hno0 : AuxAction.zero ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_zero_iff L s).mp h).1 (by omega)
    have hno1 : AuxAction.b1 ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b1_iff hL s).mp h).2 (by omega)
    have hno1' : AuxAction.b1' ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b1'_iff hL s).mp h).2 (by omega)
    have hno2' : AuxAction.b2' ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b2'_iff hL s).mp h).2 (by omega)
    have h2 : AuxAction.b2 ∈ auxAvail L s := (mem_auxAvail_b2_iff hL s).mpr ⟨hi2, by omega⟩
    have hav : auxAvail L s = {AuxAction.b2} := by
      ext a; cases a <;> simp [hno0, hno1, h2, hno1', hno2']
    rw [bellmanOptOp_auxMDP2_eq_of_singleton hL U lam hlam0 hlam1 v s .b2 hav]; exact htop s hi2 hjL
  · have hno0 : AuxAction.zero ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_zero_iff L s).mp h).2 (by omega)
    have h1 : AuxAction.b1 ∈ auxAvail L s := (mem_auxAvail_b1_iff hL s).mpr ⟨by omega, hj2⟩
    have hno2 : AuxAction.b2 ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b2_iff hL s).mp h).1 (by omega)
    have hno1' : AuxAction.b1' ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b1'_iff hL s).mp h).1 (by omega)
    have hno2' : AuxAction.b2' ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b2'_iff hL s).mp h).1 (by omega)
    have hav : auxAvail L s = {AuxAction.b1} := by
      ext a; cases a <;> simp [hno0, h1, hno2, hno1', hno2']
    rw [bellmanOptOp_auxMDP2_eq_of_singleton hL U lam hlam0 hlam1 v s .b1 hav]
    exact hright s hiL hj2
  · have h0 : AuxAction.zero ∈ auxAvail L s := (mem_auxAvail_zero_iff L s).mpr ⟨hiL, hjL⟩
    have hno1 : AuxAction.b1 ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b1_iff hL s).mp h).2 (by omega)
    have hno2 : AuxAction.b2 ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b2_iff hL s).mp h).1 (by omega)
    have hno1' : AuxAction.b1' ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b1'_iff hL s).mp h).1 (by omega)
    have hno2' : AuxAction.b2' ∉ auxAvail L s := fun h ↦
      absurd ((mem_auxAvail_b2'_iff hL s).mp h).1 (by omega)
    have hav : auxAvail L s = {AuxAction.zero} := by
      ext a; cases a <;> simp [h0, hno1, hno2, hno1', hno2']
    rw [bellmanOptOp_auxMDP2_eq_of_singleton hL U lam hlam0 hlam1 v s .zero hav,
      qValue_auxMDP2_zero]
    exact hterm s hiL hjL

private theorem ce_lower_helper {L : ℕ} (hL : 5 ≤ L) (U lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) {s : AuxState L} (hiL2 : s.i ≤ L - 2)
    (hjL2 : s.j ≤ L - 2)
    (h : (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b1' = v s ∨
      (auxMDP2 L U lam hL hlam0 hlam1).qValue v s .b2' = v s) :
    v s ≤ (auxMDP2 L U lam hL hlam0 hlam1).bellmanOptOp v s := by
  rcases h with h | h <;> rw [← h]
  · exact (auxMDP2 L U lam hL hlam0 hlam1).qValue_le_bellmanOptOp v
      (by rw [auxMDP2_avail]; exact (mem_auxAvail_b1'_iff hL s).mpr ⟨hiL2, hjL2⟩)
  · exact (auxMDP2 L U lam hL hlam0 hlam1).qValue_le_bellmanOptOp v
      (by rw [auxMDP2_avail]; exact (mem_auxAvail_b2'_iff hL s).mpr ⟨hiL2, hjL2⟩)

private theorem bellmanOptOp_ceVal6 :
    (auxMDP2 6 1 (1 / 2) (by decide) (by norm_num) (by norm_num)).bellmanOptOp ceVal6 =
      ceVal6 := by
  refine bellmanOptOp_eq_of_grid (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
    (fun s hi4 hj4 ↦ ?_) (fun s hi4 hjL ↦ ?_) (fun s hiL hj4 ↦ ?_) (fun s hiL hjL ↦ ?_)
  · have hi2 := s.two_le_i (by omega)
    have hj2 := s.two_le_j (by omega)
    interval_cases hsi : s.i <;> interval_cases hsj : s.j
    all_goals
      apply le_antisymm
      · rw [DiscountedMDP.bellmanOptOp_apply]
        refine auxAction_sup'_le _ _ _
          (fun ha ↦ absurd ((mem_auxAvail_zero_iff 6 s).mp (by rwa [auxMDP2_avail] at ha))
            (by omega))
          (fun ha ↦ ?_) (fun ha ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        · first
          | (have := (mem_auxAvail_b1_iff (by decide) s).mp (by rwa [auxMDP2_avail] at ha);
              omega)
          | (rw [qValue_auxMDP2_b1 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
              (by omega)]; simp [ceVal6, hsi, hsj]; norm_num)
        · first
          | (have := (mem_auxAvail_b2_iff (by decide) s).mp (by rwa [auxMDP2_avail] at ha);
              omega)
          | (rw [qValue_auxMDP2_b2 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
              (by omega)]; simp [ceVal6, hsi, hsj]; norm_num)
        · rw [qValue_auxMDP2_b1' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
            (by omega) (by omega)]; simp [ceVal6, hsi, hsj]; norm_num
        · rw [qValue_auxMDP2_b2' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
            (by omega) (by omega)]; simp [ceVal6, hsi, hsj]; norm_num
      · refine ce_lower_helper (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
          (by omega) (by omega) ?_
        solve
        | apply Or.inl
          rw [qValue_auxMDP2_b1' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
            (by omega) (by omega)]
          simp [ceVal6, hsi, hsj]; norm_num
        | apply Or.inr
          rw [qValue_auxMDP2_b2' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
            (by omega) (by omega)]
          simp [ceVal6, hsi, hsj]; norm_num
  · have hi2 := s.two_le_i (by omega)
    interval_cases hsi : s.i <;>
      (rw [qValue_auxMDP2_b2 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
        (by omega)]; split_ifs <;> simp [ceVal6, hsi, hjL] at *; norm_num at *)
  · have hj2 := s.two_le_j (by omega)
    interval_cases hsj : s.j <;>
      (rw [qValue_auxMDP2_b1 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
        (by omega)]; split_ifs <;> simp [ceVal6, hiL, hsj] at *; norm_num at *)
  · simp [ceVal6, hiL, hjL]

/-- Counterexample to the literal off-diagonal tie claim of Theorem 2.3
(`Final_2.0__October_2025_.tex:734`): for `L = 6`, `U = 1`, `λ = 1 / 2` at the interior
off-diagonal state `s = (3, 2)` (`2 ≤ j < i ≤ L - 3`),
`Q^*(s, b₁') = -25231 / 6318 < -4205 / 1053 = Q^*(s, b₂')`, so any decision rule choosing
`d(3, 2) = b₁'` violates `IsOptimal d`. -/
theorem not_thm2_off_diagonal_tie_example :
    let M := auxMDP2 6 1 (1 / 2) (by decide) (by norm_num) (by norm_num)
    let vStar := ContractingWith.fixedPoint M.bellmanOptOp M.contractingWith_bellmanOptOp
    ∃ s : AuxState 6, s.i = 3 ∧ s.j = 2 ∧
      M.qValue vStar s .b1' < M.qValue vStar s .b2' ∧
      ∀ d : AuxState 6 → AuxAction, d s = .b1' → ¬ M.IsOptimal d := by
  intro M vStar
  have hvEq : vStar = ceVal6 :=
    M.contractingWith_bellmanOptOp.fixedPoint_unique'
      M.contractingWith_bellmanOptOp.fixedPoint_isFixedPt bellmanOptOp_ceVal6
  let s := AuxState.mk' 3 2
    ((mem_auxIndexSet_iff 6 3).mpr (Or.inl ⟨by decide, by decide⟩))
    (two_mem_auxIndexSet (L := 6) (by decide))
  have hlt : M.qValue vStar s .b1' < M.qValue vStar s .b2' := by
    rw [hvEq,
      qValue_auxMDP2_b1' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
        (by simp [s]) (by simp [s]),
      qValue_auxMDP2_b2' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal6
        (by simp [s]) (by simp [s])]
    simp [s, ceVal6]; norm_num
  refine ⟨s, by simp [s], by simp [s], hlt, fun d hds hopt ↦ ?_⟩
  have hpol := ((M.isOptimal_iff d).mp hopt).1
  have hmem := (M.isOptimal_iff_of_bellmanOptOp_eq bellmanOptOp_ceVal6 hpol).mp hopt s
  rw [DiscountedMDP.mem_optimalActions_iff] at hmem
  have hle := M.qValue_le_bellmanOptOp ceVal6
    (by
      rw [auxMDP2_avail]
      exact (mem_auxAvail_b2'_iff (by decide) s).mpr ⟨by simp [s], by simp [s]⟩)
  rw [hvEq] at hlt
  rw [hds] at hmem
  linarith [hmem.2, hle]

private noncomputable def ceVal5 (s : AuxState 5) : ℝ :=
  if s.i = 2 then
    if s.j = 2 then -665290 / 61061 else if s.j = 3 then -49250 / 5551 else -5565 / 793
  else if s.i = 3 then
    if s.j = 2 then -49250 / 5551 else if s.j = 3 then -2480 / 427 else -210 / 61
  else
    if s.j = 2 then -5565 / 793 else if s.j = 3 then -210 / 61 else 0

private theorem bellmanOptOp_ceVal5 :
    (auxMDP2 5 1 (9 / 10) (by decide) (by norm_num) (by norm_num)).bellmanOptOp ceVal5 =
      ceVal5 := by
  refine bellmanOptOp_eq_of_grid (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
    (fun s hi3 hj3 ↦ ?_) (fun s hi3 hjL ↦ ?_) (fun s hiL hj3 ↦ ?_) (fun s hiL hjL ↦ ?_)
  · have hi2 := s.two_le_i (by omega)
    have hj2 := s.two_le_j (by omega)
    interval_cases hsi : s.i <;> interval_cases hsj : s.j
    all_goals
      apply le_antisymm
      · rw [DiscountedMDP.bellmanOptOp_apply]
        refine auxAction_sup'_le _ _ _
          (fun ha ↦ absurd ((mem_auxAvail_zero_iff 5 s).mp (by rwa [auxMDP2_avail] at ha))
            (by omega))
          (fun ha ↦ ?_) (fun ha ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        · first
          | (have := (mem_auxAvail_b1_iff (by decide) s).mp (by rwa [auxMDP2_avail] at ha);
              omega)
          | (rw [qValue_auxMDP2_b1 (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
              (by omega)]; simp [ceVal5, hsi, hsj]; norm_num)
        · first
          | (have := (mem_auxAvail_b2_iff (by decide) s).mp (by rwa [auxMDP2_avail] at ha);
              omega)
          | (rw [qValue_auxMDP2_b2 (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
              (by omega)]; simp [ceVal5, hsi, hsj]; norm_num)
        · rw [qValue_auxMDP2_b1' (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
            (by omega) (by omega)]; simp [ceVal5, hsi, hsj]; norm_num
        · rw [qValue_auxMDP2_b2' (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
            (by omega) (by omega)]; simp [ceVal5, hsi, hsj]; norm_num
      · refine ce_lower_helper (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
          (by omega) (by omega) ?_
        solve
        | apply Or.inl
          rw [qValue_auxMDP2_b1' (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
            (by omega) (by omega)]
          simp [ceVal5, hsi, hsj]; norm_num
        | apply Or.inr
          rw [qValue_auxMDP2_b2' (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
            (by omega) (by omega)]
          simp [ceVal5, hsi, hsj]; norm_num
  · have hi2 := s.two_le_i (by omega)
    interval_cases hsi : s.i <;>
      (rw [qValue_auxMDP2_b2 (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
        (by omega)]; split_ifs <;> simp [ceVal5, hsi, hjL] at *; norm_num at *)
  · have hj2 := s.two_le_j (by omega)
    interval_cases hsj : s.j <;>
      (rw [qValue_auxMDP2_b1 (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
        (by omega)]; split_ifs <;> simp [ceVal5, hiL, hsj] at *; norm_num at *)
  · simp [ceVal5, hiL, hjL]

/-- Counterexample to the literal `i = L - 2` column formula of Theorem 2.3
(`Final_2.0__October_2025_.tex:732`): for `L = 5`, `U = 1`, `λ = 9 / 10` at `s = (3, 2)`
(`i = L - 2 = 3`, `j = 2`), `Q^*(s, b₁') = -50324 / 5551 < -49250 / 5551 = Q^*(s, b₂')`, so
choosing `d(L - 2, 2) = b₁'` is strictly suboptimal. -/
theorem not_thm2_L_minus_2_col_example :
    let M := auxMDP2 5 1 (9 / 10) (by decide) (by norm_num) (by norm_num)
    let vStar := ContractingWith.fixedPoint M.bellmanOptOp M.contractingWith_bellmanOptOp
    ∃ s : AuxState 5, s.i = 5 - 2 ∧ s.j = 2 ∧
      M.qValue vStar s .b1' < M.qValue vStar s .b2' ∧
      ∀ d : AuxState 5 → AuxAction, d s = .b1' → ¬ M.IsOptimal d := by
  intro M vStar
  have hvEq : vStar = ceVal5 :=
    M.contractingWith_bellmanOptOp.fixedPoint_unique'
      M.contractingWith_bellmanOptOp.fixedPoint_isFixedPt bellmanOptOp_ceVal5
  let s := AuxState.mk' 3 2
    (sub_two_mem_auxIndexSet (L := 5) (by decide))
    (two_mem_auxIndexSet (L := 5) (by decide))
  have hlt : M.qValue vStar s .b1' < M.qValue vStar s .b2' := by
    rw [hvEq,
      qValue_auxMDP2_b1' (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
        (by simp [s]) (by simp [s]),
      qValue_auxMDP2_b2' (by decide) 1 (9 / 10) (by norm_num) (by norm_num) ceVal5
        (by simp [s]) (by simp [s])]
    simp [s, ceVal5]; norm_num
  refine ⟨s, by simp [s], by simp [s], hlt, fun d hds hopt ↦ ?_⟩
  have hpol := ((M.isOptimal_iff d).mp hopt).1
  have hmem := (M.isOptimal_iff_of_bellmanOptOp_eq bellmanOptOp_ceVal5 hpol).mp hopt s
  rw [DiscountedMDP.mem_optimalActions_iff] at hmem
  have hle := M.qValue_le_bellmanOptOp ceVal5
    (by
      rw [auxMDP2_avail]
      exact (mem_auxAvail_b2'_iff (by decide) s).mpr ⟨by simp [s], by simp [s]⟩)
  rw [hvEq] at hlt
  rw [hds] at hmem
  linarith [hmem.2, hle]

/-- Literal action set `A^*(i, j)` written in Theorem 2.3 (`Final_2.0__October_2025_.tex:729-735`),
omitting `(L, L)` (yielding `∅` at `(L, L)`). -/
def literalOptActions2 (L : ℕ) (s : AuxState L) : Finset AuxAction :=
  if s.i = L ∧ s.j = L then ∅
  else if s.i = L then {AuxAction.b1}
  else if s.j = L then {AuxAction.b2}
  else if s.i = L - 2 then {AuxAction.b1'}
  else if s.j = L - 2 then {AuxAction.b2'}
  else {AuxAction.b1', AuxAction.b2'}

theorem literalOptActions2_def (L : ℕ) (s : AuxState L) :
    literalOptActions2 L s =
      if s.i = L ∧ s.j = L then ∅
      else if s.i = L then {AuxAction.b1}
      else if s.j = L then {AuxAction.b2}
      else if s.i = L - 2 then {AuxAction.b1'}
      else if s.j = L - 2 then {AuxAction.b2'}
      else {AuxAction.b1', AuxAction.b2'} := by rfl

/-- Literal action set `A^*(i, j)` of Theorem 2.3 (`Final_2.0__October_2025_.tex:729-735`)
augmented with the absorbing terminal branch `(L, L) ↦ {0}`. -/
def literalOptActions2WithTerminal (L : ℕ) (s : AuxState L) : Finset AuxAction :=
  if s.i = L ∧ s.j = L then {AuxAction.zero}
  else if s.i = L then {AuxAction.b1}
  else if s.j = L then {AuxAction.b2}
  else if s.i = L - 2 then {AuxAction.b1'}
  else if s.j = L - 2 then {AuxAction.b2'}
  else {AuxAction.b1', AuxAction.b2'}

theorem literalOptActions2WithTerminal_def (L : ℕ) (s : AuxState L) :
    literalOptActions2WithTerminal L s =
      if s.i = L ∧ s.j = L then {AuxAction.zero}
      else if s.i = L then {AuxAction.b1}
      else if s.j = L then {AuxAction.b2}
      else if s.i = L - 2 then {AuxAction.b1'}
      else if s.j = L - 2 then {AuxAction.b2'}
      else {AuxAction.b1', AuxAction.b2'} := by rfl

/-- Formal refutation of Theorem 2.3 (`Final_2.0__October_2025_.tex:726-737`) even when `(L, L)` is
assigned `{0}`: at `L = 6, U = 1, lam = 1 / 2`, choosing `b₁'` at `(3, 2)` lies in
`literalOptActions2WithTerminal 6 (3, 2)` yet violates `IsOptimal`. -/
theorem not_thm2_literal_interior :
    let M := auxMDP2 6 1 (1 / 2) (by decide) (by norm_num) (by norm_num)
    ¬ (∀ dStar : AuxState 6 → AuxAction,
      M.IsOptimal dStar ↔ ∀ s, dStar s ∈ literalOptActions2WithTerminal 6 s) := by
  intro M h
  obtain ⟨s, hsi, hsj, _, hnot⟩ := not_thm2_off_diagonal_tie_example
  let d : AuxState 6 → AuxAction := fun t ↦
    if t.i = 6 ∧ t.j = 6 then .zero
    else if t.i = 6 then .b1
    else if t.j = 6 then .b2
    else if t.i = 4 then .b1'
    else if t.j = 4 then .b2'
    else .b1'
  have hmem : ∀ t : AuxState 6, d t ∈ literalOptActions2WithTerminal 6 t := by
    intro t
    unfold literalOptActions2WithTerminal d
    split_ifs <;> simp
  have hd_opt : M.IsOptimal d := (h d).mpr hmem
  have hds : d s = .b1' := by
    dsimp only [d]
    simp [hsi, hsj]
  exact hnot d hds hd_opt

/-- Formal refutation of the literal display of Theorem 2.3
(`Final_2.0__October_2025_.tex:726-737`): at `L = 6, U = 1, lam = 1 / 2`, an optimal policy exists
via `bellmanOptOp_ceVal6`, whereas `literalOptActions2 6 (6, 6)` is empty. -/
theorem not_thm2_literal :
    let M := auxMDP2 6 1 (1 / 2) (by decide) (by norm_num) (by norm_num)
    ¬ (∀ dStar : AuxState 6 → AuxAction,
      M.IsOptimal dStar ↔ ∀ s, dStar s ∈ literalOptActions2 6 s) := by
  intro M h
  classical
  have hex : ∀ t : AuxState 6, ∃ a, a ∈ M.optimalActions ceVal6 t :=
    fun t ↦ M.optimalActions_nonempty ceVal6 t
  choose dStar hdStar using hex
  have hpol : M.IsPolicy dStar := (M.isPolicy_iff dStar).mpr fun t ↦
    (M.mem_optimalActions_iff ceVal6 t (dStar t)).mp (hdStar t) |>.1
  have hopt : M.IsOptimal dStar :=
    (M.isOptimal_iff_of_bellmanOptOp_eq bellmanOptOp_ceVal6 hpol).mpr hdStar
  have hmem := ((h dStar).mp hopt)
    (AuxState.mk' 6 6 (self_mem_auxIndexSet 6) (self_mem_auxIndexSet 6))
  simp [literalOptActions2] at hmem

private noncomputable def ceVal5Half (s : AuxState 5) : ℝ :=
  if s.i = 2 then
    if s.j = 2 then -155 / 39 else if s.j = 3 then -51 / 13 else -63 / 13
  else if s.i = 3 then
    if s.j = 2 then -51 / 13 else if s.j = 3 then -48 / 13 else -42 / 13
  else
    if s.j = 2 then -63 / 13 else if s.j = 3 then -42 / 13 else 0

private theorem bellmanOptOp_ceVal5Half :
    (auxMDP2 5 1 (1 / 2) (by decide) (by norm_num) (by norm_num)).bellmanOptOp ceVal5Half =
      ceVal5Half := by
  refine bellmanOptOp_eq_of_grid (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
    (fun s hi3 hj3 ↦ ?_) (fun s hi3 hjL ↦ ?_) (fun s hiL hj3 ↦ ?_) (fun s hiL hjL ↦ ?_)
  · have hi2 := s.two_le_i (by omega)
    have hj2 := s.two_le_j (by omega)
    interval_cases hsi : s.i <;> interval_cases hsj : s.j
    all_goals
      apply le_antisymm
      · rw [DiscountedMDP.bellmanOptOp_apply]
        refine auxAction_sup'_le _ _ _
          (fun ha ↦ absurd ((mem_auxAvail_zero_iff 5 s).mp (by rwa [auxMDP2_avail] at ha))
            (by omega))
          (fun ha ↦ ?_) (fun ha ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        · first
          | (have := (mem_auxAvail_b1_iff (by decide) s).mp (by rwa [auxMDP2_avail] at ha);
              omega)
          | (rw [qValue_auxMDP2_b1 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
              (by omega)]; simp [ceVal5Half, hsi, hsj]; norm_num)
        · first
          | (have := (mem_auxAvail_b2_iff (by decide) s).mp (by rwa [auxMDP2_avail] at ha);
              omega)
          | (rw [qValue_auxMDP2_b2 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
              (by omega)]; simp [ceVal5Half, hsi, hsj]; norm_num)
        · rw [qValue_auxMDP2_b1' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
            (by omega) (by omega)]; simp [ceVal5Half, hsi, hsj]; norm_num
        · rw [qValue_auxMDP2_b2' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
            (by omega) (by omega)]; simp [ceVal5Half, hsi, hsj]; norm_num
      · refine ce_lower_helper (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
          (by omega) (by omega) ?_
        solve
        | apply Or.inl
          rw [qValue_auxMDP2_b1' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
            (by omega) (by omega)]
          simp [ceVal5Half, hsi, hsj]; norm_num
        | apply Or.inr
          rw [qValue_auxMDP2_b2' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
            (by omega) (by omega)]
          simp [ceVal5Half, hsi, hsj]; norm_num
  · have hi2 := s.two_le_i (by omega)
    interval_cases hsi : s.i <;>
      (rw [qValue_auxMDP2_b2 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
        (by omega)]; split_ifs <;> simp [ceVal5Half, hsi, hjL] at *; norm_num at *)
  · have hj2 := s.two_le_j (by omega)
    interval_cases hsj : s.j <;>
      (rw [qValue_auxMDP2_b1 (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
        (by omega)]; split_ifs <;> simp [ceVal5Half, hiL, hsj] at *; norm_num at *)
  · simp [ceVal5Half, hiL, hjL]

/-- At `L = 5, U = 1, λ = 1 / 2` and `s = (3, 2)`, `b₁'` strictly dominates `b₂'`
(`Q^*(s, b₂') = -111 / 26 < -51 / 13 = Q^*(s, b₁')`). Combined with
`not_thm2_L_minus_2_col_example` (`λ = 9 / 10`, where `b₂'` strictly dominates `b₁'`), this shows
that off-diagonal optimal actions for `r̂₂` depend genuinely on `λ` and admit no `λ`-independent
policy set characterization. -/
theorem not_thm2_lambda_dependent_example :
    ∃ s : AuxState 5, s.i = 3 ∧ s.j = 2 ∧
      (∀ d : AuxState 5 → AuxAction, d s = .b2' →
        ¬ (auxMDP2 5 1 (1 / 2) (by decide) (by norm_num) (by norm_num)).IsOptimal d) ∧
      (∀ d : AuxState 5 → AuxAction, d s = .b1' →
        ¬ (auxMDP2 5 1 (9 / 10) (by decide) (by norm_num) (by norm_num)).IsOptimal d) := by
  let M1 := auxMDP2 5 1 (1 / 2) (by decide) (by norm_num) (by norm_num)
  let s := AuxState.mk' 3 2
    (sub_two_mem_auxIndexSet (L := 5) (by decide))
    (two_mem_auxIndexSet (L := 5) (by decide))
  have hlt1 : M1.qValue ceVal5Half s .b2' < M1.qValue ceVal5Half s .b1' := by
    rw [qValue_auxMDP2_b2' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
        (by simp [s]) (by simp [s]),
      qValue_auxMDP2_b1' (by decide) 1 (1 / 2) (by norm_num) (by norm_num) ceVal5Half
        (by simp [s]) (by simp [s])]
    simp [s, ceVal5Half]; norm_num
  have hnot1 : ∀ d : AuxState 5 → AuxAction, d s = .b2' → ¬ M1.IsOptimal d := by
    intro d hds hopt
    have hpol := ((M1.isOptimal_iff d).mp hopt).1
    have hmem := (M1.isOptimal_iff_of_bellmanOptOp_eq bellmanOptOp_ceVal5Half hpol).mp hopt s
    rw [DiscountedMDP.mem_optimalActions_iff] at hmem
    have hle := M1.qValue_le_bellmanOptOp ceVal5Half
      (by
        rw [auxMDP2_avail]
        exact (mem_auxAvail_b1'_iff (by decide) s).mpr ⟨by simp [s], by simp [s]⟩)
    rw [hds] at hmem
    linarith [hmem.2, hle, hlt1]
  obtain ⟨s', hsi', hsj', _, hnot2⟩ := not_thm2_L_minus_2_col_example
  have hs_eq : s' = s := by ext <;> simp [s, hsi', hsj']
  exact ⟨s, by simp [s], by simp [s], hnot1, fun d hds hopt ↦ hnot2 d (hs_eq ▸ hds) hopt⟩

end LiteralCounterexamples

end Papers.arxiv_2603_18903
