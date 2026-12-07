module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Finite Stabilization and Extremal Stabilization Time on `InversionSequence n`

Formalization of Section 3 of `arXiv:2608.24476v2`:

1. **Pointwise monotonicity and stability under $\Theta$**: zero preservation
   (`prop:zeros_preserved`), entrywise non-decrease $\sigma_p \le \Theta(\sigma)_p$
   (`prop:value_increase`), local stability $\sigma_p = \Theta(\sigma)_p \implies \Theta^2(\sigma)_p
   = \Theta(\sigma)_p$ (`prop:local_stability`), and the threshold criterion
   $\Theta^k(\sigma)_p \le k \implies \Theta^{k-1}(\sigma)_p = \Theta^k(\sigma)_p$
   (`prop:stabilization_criterion`).
2. **Universal stabilization in $n - 2$ iterations** (`prop:finite_stabilization`): for every
   $n \ge 2$ and $\sigma \in I_n$, $\Theta^{n-2}(\sigma) \in FP_n$, whence $I_{n,k} = I_n$ for
   $k \ge n - 2$ and $S_{n,k} = S_n$ for $k \ge n - 1$ (and trivially for $n \le 2$, where
   $FP_n = I_n$).
3. **Sharpness** (`ex:extremal_orbit`, `prop:sharp_stabilization`): explicit $n = 5$ orbit of
   `(0, 1, 2, 0, 1)` and the general extremal family $\sigma = (0, 1, \dots, n - 3, 0, 1)$ for
   $n \ge 3$ satisfying $\Theta^k(\sigma) = (0, 1, \dots, n - 3, 0, k + 1)$ for $0 \le k \le n - 2$
   and $\Theta^{n-3}(\sigma) \neq \Theta^{n-2}(\sigma)$, showing $S_{n, n-2} \neq S_n$.

## Source correspondence

- `v1.tex`, Section 3:
  - `\label{prop:zeros_preserved}`:
    `Papers.arxiv_2608_24476.invSeqTheta_eq_zero_of_eq_zero`.
  - `\label{prop:value_increase}`: `Papers.arxiv_2608_24476.val_le_invSeqTheta`,
    `Papers.arxiv_2608_24476.le_invSeqTheta`.
  - `\label{prop:local_stability}`: `Papers.arxiv_2608_24476.invSeqTheta_sq_eq_of_eq`.
  - `\label{prop:stabilization_criterion}`:
    `Papers.arxiv_2608_24476.invSeqTheta_iterate_eq_of_le`.
  - `\label{prop:finite_stabilization}`:
    `Papers.arxiv_2608_24476.invSeqTheta_iterate_sub_two_mem_fixedPoints`,
    `Papers.arxiv_2608_24476.invSeqStabilizeSet_eq_univ`,
    `Papers.arxiv_2608_24476.permStabilizeSet_eq_univ`.
  - `\label{ex:extremal_orbit}`:
    `Papers.arxiv_2608_24476.example_extremal_orbit_five`.
  - `\label{prop:sharp_stabilization}`:
    `Papers.arxiv_2608_24476.extremalInvSeq`,
    `Papers.arxiv_2608_24476.invSeqTheta_iterate_extremalInvSeq`,
    `Papers.arxiv_2608_24476.invSeqTheta_iterate_extremalInvSeq_ne`,
    `Papers.arxiv_2608_24476.permStabilizeSet_sub_two_ne_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Combinatorics
open Combinatorics.InversionSequence

section PointwiseStability

variable {n : ℕ}

/-- `prop:zeros_preserved`: if `σ p = 0`, then `invSeqTheta σ p = 0`. -/
theorem invSeqTheta_eq_zero_of_eq_zero (σ : InversionSequence n) {p : Fin n}
    (hp : (σ p : ℕ) = 0) : (invSeqTheta σ p : ℕ) = 0 := by
  rw [val_invSeqTheta, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨_, hlt⟩
  omega

/-- `prop:value_increase`: for every `σ : InversionSequence n` and `p : Fin n`,
`σ p ≤ invSeqTheta σ p`. -/
theorem val_le_invSeqTheta (σ : InversionSequence n) (p : Fin n) :
    (σ p : ℕ) ≤ (invSeqTheta σ p : ℕ) := by
  rw [val_invSeqTheta]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (σ p : ℕ)
  have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ i < p ∧ (σ i : ℕ) < (σ p : ℕ) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hσp : (σ p : ℕ) ≤ (p : ℕ) := val_le_coe σ p
    have hσi : (σ i : ℕ) ≤ (i : ℕ) := val_le_coe σ i
    exact ⟨Fin.lt_def.mpr (lt_of_lt_of_le hi hσp), lt_of_le_of_lt hσi hi⟩
  have hcard : S.card = (σ p : ℕ) := by
    rw [show S = Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (σ p : ℕ)) from rfl,
      Fin.card_filter_val_lt]
    exact Nat.min_eq_right ((val_le_coe σ p).trans_lt p.isLt).le
  calc
    (σ p : ℕ) = S.card := hcard.symm
    _ ≤ (Finset.univ.filter fun i : Fin n ↦ i < p ∧ (σ i : ℕ) < (σ p : ℕ)).card :=
      Finset.card_le_card hsub

/-- Order-theoretic form of `prop:value_increase`: `σ ≤ invSeqTheta σ`. -/
theorem le_invSeqTheta (σ : InversionSequence n) : σ ≤ invSeqTheta σ :=
  fun p ↦ val_le_invSeqTheta σ p

/-- Monotonicity along iterates: `invSeqTheta^[k] σ ≤ invSeqTheta^[m] σ` whenever `k ≤ m`. -/
theorem invSeqTheta_iterate_le_of_le (σ : InversionSequence n) {k m : ℕ} (hkm : k ≤ m) :
    invSeqTheta^[k] σ ≤ invSeqTheta^[m] σ := by
  induction hkm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact le_invSeqTheta _)

/-- `prop:local_stability`: if `σ p = invSeqTheta σ p`, then
`invSeqTheta (invSeqTheta σ) p = invSeqTheta σ p`. -/
theorem invSeqTheta_sq_eq_of_eq (σ : InversionSequence n) {p : Fin n}
    (heq : (σ p : ℕ) = (invSeqTheta σ p : ℕ)) :
    (invSeqTheta (invSeqTheta σ) p : ℕ) = (invSeqTheta σ p : ℕ) := by
  rw [val_invSeqTheta, val_invSeqTheta]
  congr 2
  ext i
  simp only [and_congr_right_iff]
  intro hip
  constructor
  · intro hlt
    rw [← val_invSeqTheta] at hlt
    by_contra hge
    have hle : (σ p : ℕ) ≤ (σ i : ℕ) := by omega
    have h1 := val_le_invSeqTheta σ i
    omega
  · intro hlt
    rw [← val_invSeqTheta]
    exact invSeqTheta_lt_of_lt hip hlt

/-- `prop:stabilization_criterion`: for any `p : Fin n` and `k ≥ 1`, if
`(invSeqTheta^[k] σ p : ℕ) ≤ k`, then `(invSeqTheta^[k - 1] σ p : ℕ) =
(invSeqTheta^[k] σ p : ℕ)`. -/
theorem invSeqTheta_iterate_eq_of_le (σ : InversionSequence n) {p : Fin n} {k : ℕ}
    (hk : 1 ≤ k) (hle : (invSeqTheta^[k] σ p : ℕ) ≤ k) :
    (invSeqTheta^[k - 1] σ p : ℕ) = (invSeqTheta^[k] σ p : ℕ) := by
  induction k generalizing σ with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hle ⊢
      rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one] at hle ⊢
      have h1 := val_le_invSeqTheta σ p
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h1.trans hle) with h0 | _
      · rw [h0, invSeqTheta_eq_zero_of_eq_zero σ h0]
      · omega
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hinc : (invSeqTheta^[m + 1] σ p : ℕ) ≤ (invSeqTheta^[m + 1 + 1] σ p : ℕ) := by
        rw [Function.iterate_succ_apply' (f := invSeqTheta) (m + 1) σ]
        exact val_le_invSeqTheta (invSeqTheta^[m + 1] σ) p
      rcases eq_or_lt_of_le hinc with heq | hlt
      · exact heq
      · exfalso
        have hle1 : (invSeqTheta^[m + 1] σ p : ℕ) ≤ m + 1 := by omega
        have hprev := ih (σ := σ) (by omega) hle1
        rw [Nat.add_sub_cancel] at hprev
        have hprev' : (invSeqTheta^[m] σ p : ℕ) = (invSeqTheta (invSeqTheta^[m] σ) p : ℕ) := by
          simpa only [Function.iterate_succ_apply'] using hprev
        have hloc := invSeqTheta_sq_eq_of_eq (invSeqTheta^[m] σ) hprev'
        have hloc' : (invSeqTheta^[m + 1 + 1] σ p : ℕ) = (invSeqTheta^[m + 1] σ p : ℕ) := by
          simpa only [Function.iterate_succ_apply'] using hloc
        omega

end PointwiseStability

section FiniteStabilization

/-- For `n ≤ 2`, every inversion sequence of length `n` is already fixed by `invSeqTheta`. -/
theorem mem_invSeqFixedPoints_of_le_two {n : ℕ} (hn : n ≤ 2) (σ : InversionSequence n) :
    σ ∈ invSeqFixedPoints n := by
  rw [mem_invSeqFixedPoints]
  ext i
  rcases Nat.lt_or_eq_of_le (val_le_coe σ i) with hlt | heq
  · have hi : (i : ℕ) < 2 := i.isLt.trans_le hn
    have h0 : (σ i : ℕ) = 0 := by omega
    rw [invSeqTheta_eq_zero_of_eq_zero σ h0, h0]
  · have hle := val_le_invSeqTheta σ i
    have hup := val_le_coe (invSeqTheta σ) i
    omega

/-- `prop:finite_stabilization`: for every `n ≥ 2` and every `σ : InversionSequence n`,
`invSeqTheta^[n - 2] σ` is a fixed point of `invSeqTheta`. -/
theorem invSeqTheta_iterate_sub_two_mem_fixedPoints {n : ℕ} (hn : 2 ≤ n)
    (σ : InversionSequence n) : invSeqTheta^[n - 2] σ ∈ invSeqFixedPoints n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using mem_invSeqFixedPoints_of_le_two le_rfl σ
  · rw [mem_invSeqFixedPoints]
    ext p
    have hstab :
        (invSeqTheta^[n - 2] σ p : ℕ) = (invSeqTheta^[n - 1] σ p : ℕ) := by
      have hk : 1 ≤ n - 1 := by omega
      have hle : (invSeqTheta^[n - 1] σ p : ℕ) ≤ n - 1 := by
        have := val_le_coe (invSeqTheta^[n - 1] σ) p
        have := p.isLt
        omega
      simpa [show n - 1 - 1 = n - 2 by omega] using
        invSeqTheta_iterate_eq_of_le σ hk hle
    have hsucc : (n - 2).succ = n - 1 := by omega
    rw [← Function.iterate_succ_apply' (f := invSeqTheta) (n - 2) σ, hsucc]
    exact hstab.symm

/-- Universal stabilization holds for all `n : ℕ` (already at step `0` when `n ≤ 2`, and by step
`n - 2` when `2 ≤ n`). -/
theorem invSeqTheta_iterate_sub_two_mem_fixedPoints_all (n : ℕ) (σ : InversionSequence n) :
    invSeqTheta^[n - 2] σ ∈ invSeqFixedPoints n := by
  by_cases hn : 2 ≤ n
  · exact invSeqTheta_iterate_sub_two_mem_fixedPoints hn σ
  · rw [show n - 2 = 0 by omega, Function.iterate_zero, id_eq]
    exact mem_invSeqFixedPoints_of_le_two (by omega) σ

end FiniteStabilization

section ExtremalOrbitAndSharpness

/-- The extremal inversion sequence $\sigma = (0, 1, \dots, n - 3, 0, 1) \in I_n$ for `n ≥ 3`. -/
@[expose] def extremalInvSeq (n : ℕ) : InversionSequence n :=
  ofBound (fun i : Fin n ↦ if i.1 < n - 2 then i.1 else if i.1 = n - 2 then 0 else 1)
    (fun i ↦ by split_ifs <;> omega)

theorem extremalInvSeq_def (n : ℕ) :
    extremalInvSeq n =
      ofBound (fun i : Fin n ↦ if i.1 < n - 2 then i.1 else if i.1 = n - 2 then 0 else 1)
        (fun i ↦ by split_ifs <;> omega) := rfl

@[simp, grind =]
theorem val_extremalInvSeq (n : ℕ) (i : Fin n) :
    (extremalInvSeq n i : ℕ) =
      if i.1 < n - 2 then i.1 else if i.1 = n - 2 then 0 else 1 := rfl

private lemma invSeqTheta_extremalStep {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < n - 2)
    (τ : InversionSequence n)
    (hτ : ∀ i : Fin n, (τ i : ℕ) =
      if i.1 < n - 2 then i.1 else if i.1 = n - 2 then 0 else k + 1) :
    ∀ i : Fin n, (invSeqTheta τ i : ℕ) =
      if i.1 < n - 2 then i.1 else if i.1 = n - 2 then 0 else k + 2 := by
  intro i
  rw [val_invSeqTheta]
  by_cases hi1 : i.1 < n - 2
  · simp only [hi1, ↓reduceIte]
    have hset : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ (τ j : ℕ) < (τ i : ℕ)) =
        Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · intro h; exact h.1
      · intro hji
        refine ⟨hji, ?_⟩
        rw [hτ j, hτ i]
        simp only [hji.trans hi1, hi1, ↓reduceIte]
        exact hji
    rw [hset, Fin.card_filter_val_lt]
    exact Nat.min_eq_right i.2.le
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i.1 = n - 2
    · simp only [hi2, ↓reduceIte]
      have h0 : (τ i : ℕ) = 0 := by rw [hτ i]; simp [hi2]
      rw [← val_invSeqTheta]
      exact invSeqTheta_eq_zero_of_eq_zero τ h0
    · simp only [hi2, ↓reduceIte]
      have hilast : i.1 = n - 1 := by have := i.isLt; omega
      have hτi : (τ i : ℕ) = k + 1 := by rw [hτ i]; simp [hi1, hi2]
      have hset : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ (τ j : ℕ) < (τ i : ℕ)) =
          insert (⟨n - 2, by omega⟩ : Fin n)
            (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
        rw [hτ j, hτi]
        constructor
        · rintro ⟨hji, hjlt⟩
          by_cases hj1 : j.1 < n - 2
          · simp only [hj1, ↓reduceIte] at hjlt
            exact Or.inr hjlt
          · simp only [hj1, ↓reduceIte] at hjlt
            by_cases hj2 : j.1 = n - 2
            · exact Or.inl (Fin.ext hj2)
            · simp only [hj2, ↓reduceIte] at hjlt
              omega
        · rintro (rfl | hjlt)
          · refine ⟨by dsimp; omega, ?_⟩
            simp
          · refine ⟨by omega, ?_⟩
            simp [show (j : ℕ) < n - 2 by omega, hjlt]
      have hnot : (⟨n - 2, by omega⟩ : Fin n) ∉
          Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k + 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        omega
      rw [hset, Finset.card_insert_of_notMem hnot, Fin.card_filter_val_lt,
        Nat.min_eq_right (by omega : k + 1 ≤ n)]

/-- Exact orbit formula for `extremalInvSeq n` (`prop:sharp_stabilization`): for every `n ≥ 3` and
`0 ≤ k ≤ n - 2`, `invSeqTheta^[k] (extremalInvSeq n)` equals `(0, 1, ..., n - 3, 0, k + 1)`. -/
theorem invSeqTheta_iterate_extremalInvSeq {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k ≤ n - 2)
    (i : Fin n) :
    (invSeqTheta^[k] (extremalInvSeq n) i : ℕ) =
      if i.1 < n - 2 then i.1 else if i.1 = n - 2 then 0 else k + 1 := by
  induction k generalizing i with
  | zero => exact val_extremalInvSeq n i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact invSeqTheta_extremalStep hn (by omega) _ (fun j ↦ ih (by omega) j) i

/-- `prop:sharp_stabilization`: for every `n ≥ 3`, `invSeqTheta^[n - 3] (extremalInvSeq n) ≠
invSeqTheta^[n - 2] (extremalInvSeq n)`. -/
theorem invSeqTheta_iterate_extremalInvSeq_ne {n : ℕ} (hn : 3 ≤ n) :
    invSeqTheta^[n - 3] (extremalInvSeq n) ≠
      invSeqTheta^[n - 2] (extremalInvSeq n) := by
  intro heq
  let last : Fin n := ⟨n - 1, by omega⟩
  have hval := congrArg (fun τ : InversionSequence n ↦ (τ last : ℕ)) heq
  rw [invSeqTheta_iterate_extremalInvSeq hn (by omega) last,
    invSeqTheta_iterate_extremalInvSeq hn le_rfl last] at hval
  simp only [last, show ¬ (n - 1 < n - 2) by omega, ↓reduceIte,
    show n - 1 ≠ n - 2 by omega] at hval
  omega

/-- `ex:extremal_orbit`: for `n = 5`, iterating `invSeqTheta` on `(0, 1, 2, 0, 1)` produces
`(0, 1, 2, 0, 2)`, `(0, 1, 2, 0, 3)`, and `(0, 1, 2, 0, 4)`, stabilizing at step `3 = n - 2`. -/
theorem example_extremal_orbit_five :
    let σ := extremalInvSeq 5
    invSeqTheta σ = ofBound (![0, 1, 2, 0, 2]) (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta^[2] σ = ofBound (![0, 1, 2, 0, 3]) (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta^[3] σ = ofBound (![0, 1, 2, 0, 4]) (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta^[3] σ ∈ invSeqFixedPoints 5 ∧
      invSeqTheta^[2] σ ≠ invSeqTheta^[3] σ := by
  intro σ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> decide
  · ext i
    fin_cases i <;> decide
  · ext i
    fin_cases i <;> decide
  · exact invSeqTheta_iterate_sub_two_mem_fixedPoints (n := 5) (by decide) σ
  · exact invSeqTheta_iterate_extremalInvSeq_ne (n := 5) (by decide)

end ExtremalOrbitAndSharpness

/-- Consequence of `prop:finite_stabilization`:
$I_{n,k} = I_n$ for every `n ≥ 2` and `k ≥ n - 2`. -/
theorem invSeqStabilizeSet_eq_univ {n k : ℕ} (hn : 2 ≤ n) (hk : n - 2 ≤ k) :
    invSeqStabilizeSet n k = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro σ
  have h0 : σ ∈ invSeqStabilizeSet n (n - 2) :=
    mem_invSeqStabilizeSet.mpr (invSeqTheta_iterate_sub_two_mem_fixedPoints hn σ)
  exact invSeqStabilizeSet_subset_of_le hk h0

/-- Consequence of `prop:finite_stabilization`:
$S_{n,k} = S_n$ for every `n ≥ 2` and `k ≥ n - 1`. -/
theorem permStabilizeSet_eq_univ {n k : ℕ} (hn : 2 ≤ n) (hk : n - 1 ≤ k) :
    permStabilizeSet n k = Finset.univ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.eq_univ_iff_forall]
  intro ω
  rw [mem_permStabilizeSet_succ_iff, invSeqStabilizeSet_eq_univ hn (by omega)]
  exact Finset.mem_univ _

/-- Universal permutation stabilization: $S_{n,k} = S_n$ for all `n ≥ 1` and `k ≥ n - 1`. -/
theorem permStabilizeSet_eq_univ_of_one_le {n k : ℕ} (hn : 1 ≤ n) (hk : n - 1 ≤ k) :
    permStabilizeSet n k = Finset.univ := by
  by_cases hn2 : 2 ≤ n
  · exact permStabilizeSet_eq_univ hn2 hk
  · obtain rfl : n = 1 := by omega
    have h0 : permStabilizeSet 1 0 = Finset.univ := by
      ext ω
      simp [Subsingleton.elim ω (1 : Equiv.Perm (Fin 1))]
    exact Finset.eq_univ_iff_forall.mpr fun ω ↦
      permStabilizeSet_subset_of_le (Nat.zero_le k) (h0.symm ▸ Finset.mem_univ ω)

/-- Consequence of `prop:sharp_stabilization`: for `n ≥ 3`, $S_{n, n-2} \neq S_n$. -/
theorem permStabilizeSet_sub_two_ne_univ {n : ℕ} (hn : 3 ≤ n) :
    permStabilizeSet n (n - 2) ≠ Finset.univ := by
  intro hEq
  obtain ⟨ω, hω⟩ := (bijective_lehmerTheta n).surjective (extremalInvSeq n)
  dsimp only at hω
  have hmem : ω ∈ permStabilizeSet n (n - 2) := hEq.symm ▸ Finset.mem_univ ω
  have hsucc : (n - 3).succ = n - 2 := by omega
  rw [show n - 2 = (n - 3) + 1 by omega, mem_permStabilizeSet_succ_iff, hω,
    mem_invSeqStabilizeSet, mem_invSeqFixedPoints,
    ← Function.iterate_succ_apply' (f := invSeqTheta) (n - 3), hsucc] at hmem
  exact invSeqTheta_iterate_extremalInvSeq_ne hn hmem.symm

end Papers.arxiv_2608_24476
