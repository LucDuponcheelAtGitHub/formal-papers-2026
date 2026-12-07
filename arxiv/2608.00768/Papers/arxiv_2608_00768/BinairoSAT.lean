module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Zandomeneghi, Rainhard Dieter
   Findling, Marc Kurz, "Taming the Search Space: Solving and Generating Hitori and Binairo
   Puzzles", arXiv:2608.00768, https://arxiv.org/abs/2608.00768. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DPLL
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2608_00768.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# SAT-Based Binairo Solver and Polynomial-Size CNF Encoding

This module formalizes the direct SAT-based Binairo solver in Section 4.1 (`main.tex:204-207`) of
Lukas Zandomeneghi, Rainhard Dieter Findling, and Marc Kurz,
*Taming the Search Space: Solving and Generating Hitori and Binairo Puzzles*
(`arXiv:2608.00768`), built on `Cslib.Logic.PL.CNF` and the verified upstream DPLL solver
`Cslib.Algorithms.Lean.DPLL.solve`, under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2608.00768».exactCountCNF`: polynomial-size unary dynamic-programming CNF
  gadget enforcing that exactly `k` of `n` Boolean variables are `true`, with unique auxiliary
  variable extensions.
- `Papers.«arxiv-2608.00768».vecNeqCNF`: polynomial-size Tseitin XOR + disjunction CNF gadget
  enforcing pairwise inequality between two `n`-bit vectors.
- `Papers.«arxiv-2608.00768».BinairoVar`, `Papers.«arxiv-2608.00768».binairoCNF`,
  `Papers.«arxiv-2608.00768».binairoExtend`: complete polynomial-size CNF encoding of Binairo
  clues, no-three-consecutive rules, row/column balance, and pairwise row/column distinctness.
- `Papers.«arxiv-2608.00768».binairoSatSolve`: verified executable Binairo SAT solver invoking
  `Cslib.Algorithms.Lean.DPLL.solve`.

## Main results

- `Papers.«arxiv-2608.00768».exactCountCNF_eval_iff`: exact unique-extension semantics of
  `exactCountCNF`.
- `Papers.«arxiv-2608.00768».vecNeqCNF_eval_iff`: exact unique-extension semantics of
  `vecNeqCNF`.
- `Papers.«arxiv-2608.00768».binairoCNF_sound`,
  `Papers.«arxiv-2608.00768».binairoCNF_complete`,
  `Papers.«arxiv-2608.00768».binairoCNF_unique_extension`,
  `Papers.«arxiv-2608.00768».binairoCNF_satisfiable_iff`: complete semantic equivalence and
  bijective model correspondence on occurring variables.
- `Papers.«arxiv-2608.00768».binairoSatSolve_sound`,
  `Papers.«arxiv-2608.00768».binairoSatSolve_complete`: soundness and completeness of
  `binairoSatSolve`.
- `Papers.«arxiv-2608.00768».binairoCNF_length_le`: explicit `O(n ^ 3)` polynomial clause-count
  bound.
-/

public section

namespace Papers.arxiv_2608_00768

open Cslib.Logic.PL
open Cslib.Algorithms.Lean

/-! ### Polynomial-Size Exact-Count CNF Gadget (`exactCountCNF`) -/

/-- Variable type for the unary DP exact-count CNF gadget over `n` input variables:
`.inl i` is input bit `i`, and `.inr (i, j)` encodes "at least `j` of the first `i` inputs are
`true`". -/
abbrev CountVar (n : ℕ) : Type :=
  Fin n ⊕ (Fin (n + 1) × Fin (n + 1))

/-- Number of `true` inputs among indices `< i`. -/
@[expose] def prefixTrueCount {n : ℕ} (x : Fin n → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ t.val < i ∧ x t = true).card

private theorem prefixTrueCount_zero {n : ℕ} (x : Fin n → Bool) :
    prefixTrueCount x 0 = 0 := by
  simp [prefixTrueCount]

private theorem prefixTrueCount_succ {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    prefixTrueCount x (i.val + 1) = prefixTrueCount x i.val + if x i = true then 1 else 0 := by
  unfold prefixTrueCount
  by_cases hxi : x i = true
  · have hEq : (Finset.univ.filter fun t : Fin n ↦ t.val < i.val + 1 ∧ x t = true) =
        insert i (Finset.univ.filter fun t : Fin n ↦ t.val < i.val ∧ x t = true) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hxt⟩
        by_cases heq : t.val = i.val
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨by omega, hxt⟩
      · rintro (rfl | ⟨hlt, hxt⟩)
        · exact ⟨by omega, hxi⟩
        · exact ⟨by omega, hxt⟩
    have hnotmem : i ∉ Finset.univ.filter fun t : Fin n ↦ t.val < i.val ∧ x t = true := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hnotmem]
    simp only [hxi, ↓reduceIte]
  · have hEq : (Finset.univ.filter fun t : Fin n ↦ t.val < i.val + 1 ∧ x t = true) =
        Finset.univ.filter fun t : Fin n ↦ t.val < i.val ∧ x t = true := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hxt⟩
        refine ⟨?_, hxt⟩
        have hne : t ≠ i := fun heq ↦ hxi (heq ▸ hxt)
        have hne' : t.val ≠ i.val := fun heq ↦ hne (Fin.ext heq)
        omega
      · rintro ⟨hlt, hxt⟩
        exact ⟨by omega, hxt⟩
    rw [hEq]
    have hxf : x i = false := Bool.eq_false_iff.mpr hxi
    simp [hxf]

private theorem prefixTrueCount_full {n : ℕ} (x : Fin n → Bool) :
    prefixTrueCount x n = (Finset.univ.filter fun t : Fin n ↦ x t = true).card := by
  unfold prefixTrueCount
  congr 1
  ext t
  simp

/-- Canonical auxiliary extension for `exactCountCNF`: sets `dp(i, j)` to
`decide (j ≤ prefixTrueCount x i)`. -/
@[expose] def exactCountExtend {n : ℕ} (x : Fin n → Bool) : CountVar n → Bool
  | .inl i => x i
  | .inr (i, j) => decide (j.val ≤ prefixTrueCount x i.val)

/-- Four clauses encoding `a ↔ (b ∨ (c ∧ d))`. -/
@[expose] def dpStepClauses {V : Type*} (a b c d : V) : CNF V :=
  [ [(b, false), (a, true)],
    [(c, false), (d, false), (a, true)],
    [(a, false), (b, true), (c, true)],
    [(a, false), (b, true), (d, true)] ]

private theorem eval_dpStepClauses_iff {V : Type*} (σ : V → Bool) (a b c d : V) :
    (dpStepClauses a b c d).eval σ = true ↔ σ a = (σ b || (σ c && σ d)) := by
  simp only [dpStepClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ a <;> cases σ b <;> cases σ c <;> cases σ d <;> decide

/-- Base-row clauses of `exactCountCNF`: `dp(0, 0) = true` and `dp(0, j) = false` for `j > 0`. -/
@[expose] def exactCountBaseCNF (n : ℕ) : CNF (CountVar n) :=
  (List.finRange (n + 1)).map fun j ↦
    if j.val = 0 then [(.inr (⟨0, Nat.zero_lt_succ n⟩, j), true)]
    else [(.inr (⟨0, Nat.zero_lt_succ n⟩, j), false)]

/-- Transition clauses of `exactCountCNF` for all `i < n` and `j ≤ n`. -/
@[expose] def exactCountTransCNF (n : ℕ) : CNF (CountVar n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange (n + 1)).flatMap fun j ↦
      if hj : j.val = 0 then
        [[(.inr (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, j), true)]]
      else
        dpStepClauses
          (.inr (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, j))
          (.inr (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, j))
          (.inl i)
          (.inr (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val - 1, by omega⟩))

/-- Target clauses of `exactCountCNF` enforcing that the total count equals `k`. -/
@[expose] def exactCountTargetCNF (n k : ℕ) : CNF (CountVar n) :=
  if hk : k ≤ n then
    [(.inr (⟨n, Nat.lt_succ_self n⟩, ⟨k, Nat.lt_succ_of_le hk⟩), true)] ::
      if hk1 : k + 1 ≤ n then
        [[(.inr (⟨n, Nat.lt_succ_self n⟩, ⟨k + 1, Nat.lt_succ_of_le hk1⟩), false)]]
      else []
  else [[]]

/-- Polynomial-size CNF formula enforcing that exactly `k` of `n` Boolean inputs are `true`. -/
@[expose] def exactCountCNF (n k : ℕ) : CNF (CountVar n) :=
  exactCountBaseCNF n ++ exactCountTransCNF n ++ exactCountTargetCNF n k

/-- Exact unique-extension characterization of `exactCountCNF n k`. -/
theorem exactCountCNF_eval_iff (n k : ℕ) (σ : CountVar n → Bool) :
    (exactCountCNF n k).eval σ = true ↔
      (Finset.univ.filter fun i : Fin n ↦ σ (.inl i) = true).card = k ∧
        σ = exactCountExtend (fun i ↦ σ (.inl i)) := by
  let x : Fin n → Bool := fun i ↦ σ (.inl i)
  have hbase : (exactCountBaseCNF n).eval σ = true ↔
      ∀ j : Fin (n + 1), σ (.inr (⟨0, Nat.zero_lt_succ n⟩, j)) =
        decide (j.val ≤ prefixTrueCount x 0) := by
    rw [exactCountBaseCNF, CNF.eval_map_eq_true_iff]
    simp only [List.mem_finRange, true_imp_iff, prefixTrueCount_zero]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j.val = 0
    · simp [hj, Clause.eval, Literal.eval]
    · have hnot : ¬(j.val ≤ 0) := by omega
      simp [hj, hnot, Clause.eval, Literal.eval]
  have htrans : (exactCountTransCNF n).eval σ = true ↔
      ∀ (i : Fin n) (j : Fin (n + 1)),
        if hj : j.val = 0 then
          σ (.inr (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, j)) = true
        else
          σ (.inr (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, j)) =
            (σ (.inr (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, j)) ||
              (x i && σ (.inr (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val - 1, by omega⟩)))) := by
    rw [exactCountTransCNF, CNF.eval_flatMap_eq_true_iff]
    simp only [List.mem_finRange, true_imp_iff]
    refine forall_congr' fun i ↦ ?_
    rw [CNF.eval_flatMap_eq_true_iff]
    simp only [List.mem_finRange, true_imp_iff]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j.val = 0
    · simp [hj, Clause.eval, Literal.eval]
    · simp only [hj, ↓reduceDIte]
      exact eval_dpStepClauses_iff σ _ _ _ _
  have hdp_eq :
      (exactCountBaseCNF n).eval σ = true ∧ (exactCountTransCNF n).eval σ = true ↔
      ∀ (i j : Fin (n + 1)), σ (.inr (i, j)) = decide (j.val ≤ prefixTrueCount x i.val) := by
    rw [hbase, htrans]
    constructor
    · rintro ⟨hb, ht⟩ ⟨i, hi⟩
      induction i with
      | zero => exact hb
      | succ i' ih =>
        intro j
        have hi' : i' < n := Nat.lt_of_succ_lt_succ hi
        have hstep := ht ⟨i', hi'⟩ j
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte] at hstep
          simp [hj, hstep]
        · simp only [hj, ↓reduceDIte] at hstep
          rw [hstep, ih (Nat.lt_succ_of_lt hi') j,
            ih (Nat.lt_succ_of_lt hi') ⟨j.val - 1, by omega⟩, prefixTrueCount_succ x ⟨i', hi'⟩]
          cases hx : x ⟨i', hi'⟩ with
          | false =>
            simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          | true =>
            simp only [Bool.true_and, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            omega
    · intro hall
      refine ⟨fun j ↦ hall ⟨0, Nat.zero_lt_succ n⟩ j, fun i j ↦ ?_⟩
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceDIte]
        rw [hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j]
        simp [hj]
      · simp only [hj, ↓reduceDIte]
        rw [hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j,
          hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j,
          hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val - 1, by omega⟩,
          prefixTrueCount_succ x i]
        cases hx : x i with
        | false =>
          simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega
  simp only [exactCountCNF, CNF.eval_append, Bool.and_eq_true]
  rw [hdp_eq]
  constructor
  · rintro ⟨hall, htgt⟩
    have hext : σ = exactCountExtend x := by
      funext v
      cases v with
      | inl i => rfl
      | inr ij => exact hall ij.1 ij.2
    refine ⟨?_, hext⟩
    unfold exactCountTargetCNF at htgt
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte, CNF.eval_cons, Bool.and_eq_true] at htgt
      have hge : k ≤ (Finset.univ.filter fun i : Fin n ↦ σ (.inl i) = true).card := by
        have h1 := htgt.1
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          beq_true] at h1
        rw [hall ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_of_le hk⟩, decide_eq_true_eq,
          prefixTrueCount_full] at h1
        exact h1
      by_cases hk1 : k + 1 ≤ n
      · have h2 := htgt.2
        simp only [hk1, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_false] at h2
        rw [hall ⟨n, Nat.lt_succ_self n⟩ ⟨k + 1, Nat.lt_succ_of_le hk1⟩,
          Bool.not_eq_true', decide_eq_false_iff_not, prefixTrueCount_full] at h2
        dsimp only [x] at h2
        omega
      · have hle : (Finset.univ.filter fun i : Fin n ↦ σ (.inl i) = true).card ≤ n := by
          calc
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := Finset.card_fin n
        omega
    · simp [hk] at htgt
  · rintro ⟨hcard, hext⟩
    have hall : ∀ (i j : Fin (n + 1)), σ (.inr (i, j)) = decide (j.val ≤ prefixTrueCount x i.val) :=
      fun i j ↦ by rw [hext]; rfl
    refine ⟨hall, ?_⟩
    unfold exactCountTargetCNF
    have hk : k ≤ n := by
      rw [← hcard]
      calc
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n
    simp only [hk, ↓reduceDIte, CNF.eval_cons, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_true]
      rw [hall ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_of_le hk⟩, decide_eq_true_eq,
        prefixTrueCount_full]
      dsimp only [x]
      omega
    · by_cases hk1 : k + 1 ≤ n
      · simp only [hk1, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_false]
        rw [hall ⟨n, Nat.lt_succ_self n⟩ ⟨k + 1, Nat.lt_succ_of_le hk1⟩,
          Bool.not_eq_true', decide_eq_false_iff_not, prefixTrueCount_full]
        dsimp only [x]
        omega
      · simp [hk1]

/-! ### Polynomial-Size Pairwise Vector-Inequality CNF Gadget (`vecNeqCNF`) -/

/-- Variable type for `vecNeqCNF n`: left vector `x`, right vector `y`, and XOR witnesses `d`. -/
abbrev NeqVar (n : ℕ) : Type :=
  Fin n ⊕ (Fin n ⊕ Fin n)

/-- Four 3-clauses encoding `d ↔ (x ≠ y)`. -/
@[expose] def xorClauses {V : Type*} (d x y : V) : CNF V :=
  [ [(d, false), (x, true), (y, true)],
    [(d, false), (x, false), (y, false)],
    [(d, true), (x, false), (y, true)],
    [(d, true), (x, true), (y, false)] ]

private theorem eval_xorClauses_iff {V : Type*} (σ : V → Bool) (d x y : V) :
    (xorClauses d x y).eval σ = true ↔ σ d = (σ x != σ y) := by
  simp only [xorClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ d <;> cases σ x <;> cases σ y <;> decide

/-- Polynomial-size CNF formula enforcing that two `n`-bit vectors differ in at least one
coordinate (`main.tex:206`). -/
@[expose] def vecNeqCNF (n : ℕ) : CNF (NeqVar n) :=
  ((List.finRange n).flatMap fun i ↦
    xorClauses (.inr (.inr i)) (.inl i) (.inr (.inl i))) ++
    [(List.finRange n).map fun i ↦ (.inr (.inr i), true)]

/-- Exact unique-extension characterization of `vecNeqCNF n`. -/
theorem vecNeqCNF_eval_iff (n : ℕ) (σ : NeqVar n → Bool) :
    (vecNeqCNF n).eval σ = true ↔
      (∃ i : Fin n, σ (.inl i) ≠ σ (.inr (.inl i))) ∧
        ∀ i : Fin n, σ (.inr (.inr i)) = (σ (.inl i) != σ (.inr (.inl i))) := by
  simp only [vecNeqCNF, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_imp_iff]
  have hxor : (∀ i : Fin n,
      (xorClauses (.inr (.inr i)) (.inl i) (.inr (.inl i))).eval σ = true) ↔
      ∀ i : Fin n, σ (.inr (.inr i)) = (σ (.inl i) != σ (.inr (.inl i))) :=
    forall_congr' fun i ↦ eval_xorClauses_iff σ _ _ _
  rw [hxor, Clause.eval_eq_true_iff]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨hd, _, ⟨i, rfl⟩, hi⟩
    refine ⟨⟨i, ?_⟩, hd⟩
    rw [hd i] at hi
    simpa using hi
  · rintro ⟨⟨i, hi⟩, hd⟩
    refine ⟨hd, (.inr (.inr i), true), ⟨i, rfl⟩, ?_⟩
    rw [hd i]
    simpa using hi

/-! ### Complete Binairo CNF Encoding (`main.tex:204-207`) -/

/-- Variable type for the Binairo SAT encoding (`main.tex:204-207`). -/
inductive BinairoVar (n : ℕ) : Type
  | cell (p : Fin n × Fin n) : BinairoVar n
  | rowDP (r : Fin n) (i j : Fin (n + 1)) : BinairoVar n
  | colDP (c : Fin n) (i j : Fin (n + 1)) : BinairoVar n
  | rowDiff (r₁ r₂ c : Fin n) : BinairoVar n
  | colDiff (c₁ c₂ r : Fin n) : BinairoVar n
  deriving DecidableEq, Repr

/-- Clue unit clauses for `binairoCNF`. -/
@[expose] def binairoClueCNF {n : ℕ} (P : BinairoPuzzle n) : CNF (BinairoVar n) :=
  (allCells n).filterMap fun p ↦
    match P.clues p with
    | none => none
    | some b => some [(.cell p, b)]

/-- Row no-three-consecutive 3-clauses for `binairoCNF` (`main.tex:205`). -/
@[expose] def binairoRowTripleCNF (n : ℕ) : CNF (BinairoVar n) :=
  (List.finRange n).flatMap fun r ↦
    (List.finRange n).flatMap fun c ↦
      if hc : c.val + 2 < n then
        let p₀ : BinairoVar n := .cell (r, c)
        let p₁ : BinairoVar n := .cell (r, ⟨c.val + 1, by omega⟩)
        let p₂ : BinairoVar n := .cell (r, ⟨c.val + 2, by omega⟩)
        [[(p₀, true), (p₁, true), (p₂, true)], [(p₀, false), (p₁, false), (p₂, false)]]
      else []

/-- Column no-three-consecutive 3-clauses for `binairoCNF` (`main.tex:205`). -/
@[expose] def binairoColTripleCNF (n : ℕ) : CNF (BinairoVar n) :=
  (List.finRange n).flatMap fun c ↦
    (List.finRange n).flatMap fun r ↦
      if hr : r.val + 2 < n then
        let p₀ : BinairoVar n := .cell (r, c)
        let p₁ : BinairoVar n := .cell (⟨r.val + 1, by omega⟩, c)
        let p₂ : BinairoVar n := .cell (⟨r.val + 2, by omega⟩, c)
        [[(p₀, true), (p₁, true), (p₂, true)], [(p₀, false), (p₁, false), (p₂, false)]]
      else []

/-- Embedding of `CountVar n` into row `r` of `BinairoVar n`. -/
@[expose] def rowCountMap {n : ℕ} (r : Fin n) : CountVar n → BinairoVar n
  | .inl c => .cell (r, c)
  | .inr (i, j) => .rowDP r i j

/-- Embedding of `CountVar n` into column `c` of `BinairoVar n`. -/
@[expose] def colCountMap {n : ℕ} (c : Fin n) : CountVar n → BinairoVar n
  | .inl r => .cell (r, c)
  | .inr (i, j) => .colDP c i j

/-- Embedding of `NeqVar n` into row pair `(r₁, r₂)` of `BinairoVar n`. -/
@[expose] def rowDiffMap {n : ℕ} (r₁ r₂ : Fin n) : NeqVar n → BinairoVar n
  | .inl c => .cell (r₁, c)
  | .inr (.inl c) => .cell (r₂, c)
  | .inr (.inr c) => .rowDiff r₁ r₂ c

/-- Embedding of `NeqVar n` into column pair `(c₁, c₂)` of `BinairoVar n`. -/
@[expose] def colDiffMap {n : ℕ} (c₁ c₂ : Fin n) : NeqVar n → BinairoVar n
  | .inl r => .cell (r, c₁)
  | .inr (.inl r) => .cell (r, c₂)
  | .inr (.inr r) => .colDiff c₁ c₂ r

/-- Row and column balance CNF clauses (`main.tex:205`). For odd `n`, emits an empty clause
reflecting that no balanced assignment exists (`even_of_binairoRowBalanced`). -/
@[expose] def binairoBalanceCNF (n : ℕ) : CNF (BinairoVar n) :=
  if n % 2 = 0 then
    ((List.finRange n).flatMap fun r ↦ (exactCountCNF n (n / 2)).relabel (rowCountMap r)) ++
      ((List.finRange n).flatMap fun c ↦ (exactCountCNF n (n / 2)).relabel (colCountMap c))
  else [[]]

/-- Pairwise row-inequality CNF clauses (`main.tex:206`). -/
@[expose] def binairoRowDistCNF (n : ℕ) : CNF (BinairoVar n) :=
  (List.finRange n).flatMap fun r₁ ↦
    (List.finRange n).flatMap fun r₂ ↦
      if r₁.val < r₂.val then (vecNeqCNF n).relabel (rowDiffMap r₁ r₂) else []

/-- Pairwise column-inequality CNF clauses (`main.tex:206`). -/
@[expose] def binairoColDistCNF (n : ℕ) : CNF (BinairoVar n) :=
  (List.finRange n).flatMap fun c₁ ↦
    (List.finRange n).flatMap fun c₂ ↦
      if c₁.val < c₂.val then (vecNeqCNF n).relabel (colDiffMap c₁ c₂) else []

/-- Complete polynomial-size Binairo CNF encoding (`main.tex:204-207`). -/
@[expose] def binairoCNF {n : ℕ} (P : BinairoPuzzle n) : CNF (BinairoVar n) :=
  binairoClueCNF P ++ binairoRowTripleCNF n ++ binairoColTripleCNF n ++
    binairoBalanceCNF n ++ binairoRowDistCNF n ++ binairoColDistCNF n

/-- Canonical extension of a cell assignment `sol : Fin n × Fin n → Bool` to all auxiliary
variables of `BinairoVar n`. -/
@[expose] def binairoExtend {n : ℕ} (sol : Fin n × Fin n → Bool) : BinairoVar n → Bool
  | .cell p => sol p
  | .rowDP r i j => decide (j.val ≤ prefixTrueCount (fun c ↦ sol (r, c)) i.val)
  | .colDP c i j => decide (j.val ≤ prefixTrueCount (fun r ↦ sol (r, c)) i.val)
  | .rowDiff r₁ r₂ c => sol (r₁, c) != sol (r₂, c)
  | .colDiff c₁ c₂ r => sol (r, c₁) != sol (r, c₂)

private theorem eval_triplePair_iff {V : Type*} (σ : V → Bool) (a b c : V) :
    CNF.eval σ [[ (a, true), (b, true), (c, true) ], [ (a, false), (b, false), (c, false) ]] =
      true ↔ ¬(σ a = σ b ∧ σ b = σ c) := by
  simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ a <;> cases σ b <;> cases σ c <;> decide

/-- **Soundness of `binairoCNF` (`main.tex:204-207`)**: every satisfying assignment `τ` of
`binairoCNF P` restricts on `.cell` variables to a genuine `IsBinairoSolution P`. -/
theorem binairoCNF_sound {n : ℕ} (P : BinairoPuzzle n) {τ : BinairoVar n → Bool}
    (hτ : (binairoCNF P).eval τ = true) :
    IsBinairoSolution P (fun p ↦ τ (.cell p)) := by
  let sol : Fin n × Fin n → Bool := fun p ↦ τ (.cell p)
  simp only [binairoCNF, CNF.eval_append, Bool.and_eq_true] at hτ
  rcases hτ with ⟨⟨⟨⟨⟨hclue, hrtrip⟩, hctrip⟩, hbal⟩, hrdist⟩, hcdist⟩
  rw [isBinairoSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binairoRespectsClues_iff]
    intro p b hpb
    rw [binairoClueCNF, CNF.eval_eq_true_iff] at hclue
    have hc := hclue [(.cell p, b)] (List.mem_filterMap.mpr ⟨p, mem_allCells p, by simp [hpb]⟩)
    simpa [Clause.eval, Literal.eval] using hc
  · rw [binairoBalanced_iff]
    unfold binairoBalanceCNF at hbal
    by_cases hev : n % 2 = 0
    · have heven : Even n := ⟨n / 2, by omega⟩
      simp only [hev, ↓reduceIte, CNF.eval_append, Bool.and_eq_true,
        CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_imp_iff, CNF.eval_relabel] at hbal
      refine ⟨(binairoRowBalanced_iff_card_true heven).mpr fun r ↦ ?_,
        (binairoColBalanced_iff_card_true heven).mpr fun c ↦ ?_⟩
      · exact ((exactCountCNF_eval_iff n (n / 2) (τ ∘ rowCountMap r)).mp (hbal.1 r)).1
      · exact ((exactCountCNF_eval_iff n (n / 2) (τ ∘ colCountMap c)).mp (hbal.2 c)).1
    · simp [hev] at hbal
  · rw [binairoNoTriple_iff, binairoNoTripleRow_iff, binairoNoTripleCol_iff]
    refine ⟨?_, ?_⟩
    · rw [binairoRowTripleCNF, CNF.eval_flatMap_eq_true_iff] at hrtrip
      intro r c
      split_ifs with hc
      have h1 := hrtrip r (List.mem_finRange r)
      rw [CNF.eval_flatMap_eq_true_iff] at h1
      have h2 := h1 c (List.mem_finRange c)
      simp only [hc, ↓reduceDIte] at h2
      exact (eval_triplePair_iff τ _ _ _).mp h2
    · rw [binairoColTripleCNF, CNF.eval_flatMap_eq_true_iff] at hctrip
      intro c r
      split_ifs with hr
      have h1 := hctrip c (List.mem_finRange c)
      rw [CNF.eval_flatMap_eq_true_iff] at h1
      have h2 := h1 r (List.mem_finRange r)
      simp only [hr, ↓reduceDIte] at h2
      exact (eval_triplePair_iff τ _ _ _).mp h2
  · rw [binairoDistinct_iff, binairoRowsDistinct_iff, binairoColsDistinct_iff]
    refine ⟨?_, ?_⟩
    · rw [binairoRowDistCNF, CNF.eval_flatMap_eq_true_iff] at hrdist
      intro r₁ r₂ hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := hrdist r₁ (List.mem_finRange r₁)
        rw [CNF.eval_flatMap_eq_true_iff] at h1
        have h2 := h1 r₂ (List.mem_finRange r₂)
        simp only [hlt, ↓reduceIte, CNF.eval_relabel] at h2
        exact ((vecNeqCNF_eval_iff n (τ ∘ rowDiffMap r₁ r₂)).mp h2).1
      · have h1 := hrdist r₂ (List.mem_finRange r₂)
        rw [CNF.eval_flatMap_eq_true_iff] at h1
        have h2 := h1 r₁ (List.mem_finRange r₁)
        simp only [hgt, ↓reduceIte, CNF.eval_relabel] at h2
        obtain ⟨c, hc⟩ := ((vecNeqCNF_eval_iff n (τ ∘ rowDiffMap r₂ r₁)).mp h2).1
        exact ⟨c, hc.symm⟩
    · rw [binairoColDistCNF, CNF.eval_flatMap_eq_true_iff] at hcdist
      intro c₁ c₂ hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := hcdist c₁ (List.mem_finRange c₁)
        rw [CNF.eval_flatMap_eq_true_iff] at h1
        have h2 := h1 c₂ (List.mem_finRange c₂)
        simp only [hlt, ↓reduceIte, CNF.eval_relabel] at h2
        exact ((vecNeqCNF_eval_iff n (τ ∘ colDiffMap c₁ c₂)).mp h2).1
      · have h1 := hcdist c₂ (List.mem_finRange c₂)
        rw [CNF.eval_flatMap_eq_true_iff] at h1
        have h2 := h1 c₁ (List.mem_finRange c₁)
        simp only [hgt, ↓reduceIte, CNF.eval_relabel] at h2
        obtain ⟨r, hr⟩ := ((vecNeqCNF_eval_iff n (τ ∘ colDiffMap c₂ c₁)).mp h2).1
        exact ⟨r, hr.symm⟩

/-- **Completeness of `binairoCNF` (`main.tex:204-207`)**: every Binairo solution extends via
`binairoExtend` to a satisfying assignment of `binairoCNF P`. -/
theorem binairoCNF_complete {n : ℕ} (P : BinairoPuzzle n) {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) :
    (binairoCNF P).eval (binairoExtend sol) = true := by
  rcases isBinairoSolution_iff.mp hsol with ⟨hclue, hbal, htrip, hdist⟩
  simp only [binairoCNF, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [binairoClueCNF, CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hc
    cases hcl : P.clues p with
    | none => simp [hcl] at hp
    | some b =>
      simp only [hcl, Option.some.injEq] at hp
      subst hp
      simpa [Clause.eval, Literal.eval, binairoExtend] using
        binairoRespectsClues_iff.mp hclue p b hcl
  · rw [binairoRowTripleCNF, CNF.eval_flatMap_eq_true_iff]
    intro r _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro c _
    by_cases hc : c.val + 2 < n
    · simp only [hc, ↓reduceDIte]
      rw [eval_triplePair_iff]
      have hrt := binairoNoTripleRow_iff.mp (binairoNoTriple_iff.mp htrip).1 r c
      simp only [hc, ↓reduceDIte] at hrt
      exact hrt
    · simp [hc]
  · rw [binairoColTripleCNF, CNF.eval_flatMap_eq_true_iff]
    intro c _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro r _
    by_cases hr : r.val + 2 < n
    · simp only [hr, ↓reduceDIte]
      rw [eval_triplePair_iff]
      have hct := binairoNoTripleCol_iff.mp (binairoNoTriple_iff.mp htrip).2 c r
      simp only [hr, ↓reduceDIte] at hct
      exact hct
    · simp [hr]
  · unfold binairoBalanceCNF
    have heven : Even n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, rfl⟩
      · exact even_of_binairoRowBalanced hpos (binairoBalanced_iff.mp hbal).1
    have hmod : n % 2 = 0 := by rcases heven with ⟨m, rfl⟩; omega
    simp only [hmod, ↓reduceIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_finRange, true_imp_iff, CNF.eval_relabel]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rw [exactCountCNF_eval_iff]
      refine ⟨(binairoRowBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).1 r, ?_⟩
      funext v
      cases v with
      | inl _ => rfl
      | inr ij => rfl
    · rw [exactCountCNF_eval_iff]
      refine ⟨(binairoColBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).2 c, ?_⟩
      funext v
      cases v with
      | inl _ => rfl
      | inr ij => rfl
  · rw [binairoRowDistCNF, CNF.eval_flatMap_eq_true_iff]
    intro r₁ _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro r₂ _
    by_cases hlt : r₁.val < r₂.val
    · simp only [hlt, ↓reduceIte, CNF.eval_relabel]
      rw [vecNeqCNF_eval_iff]
      exact ⟨binairoRowsDistinct_iff.mp (binairoDistinct_iff.mp hdist).1 r₁ r₂
        (Fin.ne_of_val_ne (Nat.ne_of_lt hlt)), fun _ ↦ rfl⟩
    · simp [hlt]
  · rw [binairoColDistCNF, CNF.eval_flatMap_eq_true_iff]
    intro c₁ _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro c₂ _
    by_cases hlt : c₁.val < c₂.val
    · simp only [hlt, ↓reduceIte, CNF.eval_relabel]
      rw [vecNeqCNF_eval_iff]
      exact ⟨binairoColsDistinct_iff.mp (binairoDistinct_iff.mp hdist).2 c₁ c₂
        (Fin.ne_of_val_ne (Nat.ne_of_lt hlt)), fun _ ↦ rfl⟩
    · simp [hlt]

/-- **Equisatisfiability of `binairoCNF` (`main.tex:204-207`)**: `binairoCNF P` is satisfiable
if and only if `P` has a valid Binairo solution. -/
theorem binairoCNF_satisfiable_iff {n : ℕ} (P : BinairoPuzzle n) :
    (binairoCNF P).Satisfiable ↔ ∃ sol, IsBinairoSolution P sol :=
  ⟨fun ⟨τ, hτ⟩ ↦ ⟨fun p ↦ τ (.cell p), binairoCNF_sound P hτ⟩,
   fun ⟨sol, hsol⟩ ↦ ⟨binairoExtend sol, binairoCNF_complete P hsol⟩⟩

/-- **Unique auxiliary variable extension**: any satisfying assignment `τ` of `binairoCNF P`
agrees with `binairoExtend (fun p ↦ τ (.cell p))` on every cell, DP counter variable, and
ordered row/column difference variable (`r₁ < r₂`, `c₁ < c₂`). -/
theorem binairoCNF_unique_extension {n : ℕ} (P : BinairoPuzzle n) {τ : BinairoVar n → Bool}
    (hτ : (binairoCNF P).eval τ = true) :
    (∀ r i j, τ (.rowDP r i j) = binairoExtend (fun p ↦ τ (.cell p)) (.rowDP r i j)) ∧
    (∀ c i j, τ (.colDP c i j) = binairoExtend (fun p ↦ τ (.cell p)) (.colDP c i j)) ∧
    (∀ r₁ r₂ c, r₁.val < r₂.val →
      τ (.rowDiff r₁ r₂ c) = binairoExtend (fun p ↦ τ (.cell p)) (.rowDiff r₁ r₂ c)) ∧
    (∀ c₁ c₂ r, c₁.val < c₂.val →
      τ (.colDiff c₁ c₂ r) = binairoExtend (fun p ↦ τ (.cell p)) (.colDiff c₁ c₂ r)) := by
  simp only [binairoCNF, CNF.eval_append, Bool.and_eq_true] at hτ
  rcases hτ with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hbal⟩, hrdist⟩, hcdist⟩
  unfold binairoBalanceCNF at hbal
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_finRange, true_imp_iff, CNF.eval_relabel] at hbal
    refine ⟨fun r i j ↦ ?_, fun c i j ↦ ?_, fun r₁ r₂ c hlt ↦ ?_, fun c₁ c₂ r hlt ↦ ?_⟩
    · have h := ((exactCountCNF_eval_iff n (n / 2) (τ ∘ rowCountMap r)).mp (hbal.1 r)).2
      exact congrFun h (.inr (i, j))
    · have h := ((exactCountCNF_eval_iff n (n / 2) (τ ∘ colCountMap c)).mp (hbal.2 c)).2
      exact congrFun h (.inr (i, j))
    · rw [binairoRowDistCNF, CNF.eval_flatMap_eq_true_iff] at hrdist
      have h1 := hrdist r₁ (List.mem_finRange r₁)
      rw [CNF.eval_flatMap_eq_true_iff] at h1
      have h2 := h1 r₂ (List.mem_finRange r₂)
      simp only [hlt, ↓reduceIte, CNF.eval_relabel] at h2
      exact ((vecNeqCNF_eval_iff n (τ ∘ rowDiffMap r₁ r₂)).mp h2).2 c
    · rw [binairoColDistCNF, CNF.eval_flatMap_eq_true_iff] at hcdist
      have h1 := hcdist c₁ (List.mem_finRange c₁)
      rw [CNF.eval_flatMap_eq_true_iff] at h1
      have h2 := h1 c₂ (List.mem_finRange c₂)
      simp only [hlt, ↓reduceIte, CNF.eval_relabel] at h2
      exact ((vecNeqCNF_eval_iff n (τ ∘ colDiffMap c₁ c₂)).mp h2).2 r
  · simp [hev] at hbal

/-! ### Executable Verified Binairo SAT Solver (`main.tex:204-207`) -/

/-- Injective encoding of `BinairoVar n` into `ℕ` using mixed-radix base `n + 1` and 5 tags. -/
@[expose] def binairoVarToNat (n : ℕ) : BinairoVar n → ℕ
  | .cell (r, c) => 5 * (r.val * (n + 1) + c.val)
  | .rowDP r i j => 5 * ((r.val * (n + 1) + i.val) * (n + 1) + j.val) + 1
  | .colDP c i j => 5 * ((c.val * (n + 1) + i.val) * (n + 1) + j.val) + 2
  | .rowDiff r₁ r₂ c => 5 * ((r₁.val * (n + 1) + r₂.val) * (n + 1) + c.val) + 3
  | .colDiff c₁ c₂ r => 5 * ((c₁.val * (n + 1) + c₂.val) * (n + 1) + r.val) + 4

private theorem pair_encode_inj {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (heq : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (a₁ + 1) * M ≤ a₂ * M := Nat.mul_le_mul_right M hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · have h1 : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst ha
  exact ⟨rfl, by omega⟩

/-- `binairoVarToNat n` is injective on `BinairoVar n`. -/
theorem binairoVarToNat_injective (n : ℕ) : Function.Injective (binairoVarToNat n) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂ <;> simp only [binairoVarToNat] at h
  · rename_i p₁ p₂
    rcases p₁ with ⟨r₁, c₁⟩; rcases p₂ with ⟨r₂, c₂⟩
    dsimp only at h
    have h0 : r₁.val * (n + 1) + c₁.val = r₂.val * (n + 1) + c₂.val := by omega
    obtain ⟨hr, hc⟩ := pair_encode_inj (Nat.lt_succ_of_lt c₁.isLt) (Nat.lt_succ_of_lt c₂.isLt) h0
    rw [Fin.ext hr, Fin.ext hc]
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i r₁ i₁ j₁ r₂ i₂ j₂
    have h0 : (r₁.val * (n + 1) + i₁.val) * (n + 1) + j₁.val =
        (r₂.val * (n + 1) + i₂.val) * (n + 1) + j₂.val := by omega
    obtain ⟨hri, hj⟩ := pair_encode_inj j₁.isLt j₂.isLt h0
    obtain ⟨hr, hi⟩ := pair_encode_inj i₁.isLt i₂.isLt hri
    rw [Fin.ext hr, Fin.ext hi, Fin.ext hj]
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i c₁ i₁ j₁ c₂ i₂ j₂
    have h0 : (c₁.val * (n + 1) + i₁.val) * (n + 1) + j₁.val =
        (c₂.val * (n + 1) + i₂.val) * (n + 1) + j₂.val := by omega
    obtain ⟨hci, hj⟩ := pair_encode_inj j₁.isLt j₂.isLt h0
    obtain ⟨hc, hi⟩ := pair_encode_inj i₁.isLt i₂.isLt hci
    rw [Fin.ext hc, Fin.ext hi, Fin.ext hj]
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i r₁ r₂ c₁ r₃ r₄ c₂
    have h0 : (r₁.val * (n + 1) + r₂.val) * (n + 1) + c₁.val =
        (r₃.val * (n + 1) + r₄.val) * (n + 1) + c₂.val := by omega
    obtain ⟨hrr, hc⟩ := pair_encode_inj (Nat.lt_succ_of_lt c₁.isLt) (Nat.lt_succ_of_lt c₂.isLt) h0
    obtain ⟨hr₁, hr₂⟩ := pair_encode_inj (Nat.lt_succ_of_lt r₂.isLt) (Nat.lt_succ_of_lt r₄.isLt) hrr
    rw [Fin.ext hr₁, Fin.ext hr₂, Fin.ext hc]
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i c₁ c₂ r₁ c₃ c₄ r₂
    have h0 : (c₁.val * (n + 1) + c₂.val) * (n + 1) + r₁.val =
        (c₃.val * (n + 1) + c₄.val) * (n + 1) + r₂.val := by omega
    obtain ⟨hcc, hr⟩ := pair_encode_inj (Nat.lt_succ_of_lt r₁.isLt) (Nat.lt_succ_of_lt r₂.isLt) h0
    obtain ⟨hc₁, hc₂⟩ := pair_encode_inj (Nat.lt_succ_of_lt c₂.isLt) (Nat.lt_succ_of_lt c₄.isLt) hcc
    rw [Fin.ext hc₁, Fin.ext hc₂, Fin.ext hr]

/-- Verified executable Binairo SAT solver delegating the relabeled CNF encoding directly to
`Cslib.Algorithms.Lean.DPLL.solve` (`main.tex:204-207`). -/
@[expose] def binairoSatSolve {n : ℕ} (P : BinairoPuzzle n) : Option (Fin n × Fin n → Bool) :=
  match DPLL.solve ((binairoCNF P).relabel (binairoVarToNat n)) with
  | .unsat _ => none
  | .sat τ => some fun p ↦ τ (binairoVarToNat n (.cell p))

/-- **Soundness of `binairoSatSolve`**: any grid returned by `binairoSatSolve P` is a valid
Binairo solution (`main.tex:204-207`). -/
theorem binairoSatSolve_sound {n : ℕ} (P : BinairoPuzzle n) {sol : Fin n × Fin n → Bool}
    (h : binairoSatSolve P = some sol) : IsBinairoSolution P sol := by
  unfold binairoSatSolve at h
  cases hsolve : DPLL.solve ((binairoCNF P).relabel (binairoVarToNat n)) with
  | unsat _ => simp [hsolve] at h
  | sat τ =>
    simp only [hsolve, Option.some.injEq] at h
    subst h
    have heval : ((binairoCNF P).relabel (binairoVarToNat n)).eval τ = true :=
      DPLL.solve_sat hsolve
    rw [CNF.eval_relabel] at heval
    exact binairoCNF_sound P heval

/-- **Completeness of `binairoSatSolve`**: `binairoSatSolve P` succeeds if and only if `P` has a
valid Binairo solution (`main.tex:204-207`). -/
theorem binairoSatSolve_complete {n : ℕ} (P : BinairoPuzzle n) :
    (∃ sol, binairoSatSolve P = some sol) ↔ ∃ sol, IsBinairoSolution P sol := by
  constructor
  · rintro ⟨sol, hsol⟩
    exact ⟨sol, binairoSatSolve_sound P hsol⟩
  · intro hsol
    have hsat : ((binairoCNF P).relabel (binairoVarToNat n)).Satisfiable :=
      (CNF.satisfiable_relabel (binairoVarToNat_injective n) _).mpr
        ((binairoCNF_satisfiable_iff P).mpr hsol)
    have htrue := (DPLL.isSat_solve_iff _).mpr hsat
    unfold binairoSatSolve
    cases hsolve : DPLL.solve ((binairoCNF P).relabel (binairoVarToNat n)) with
    | unsat _ => simp [hsolve, DPLL.Result.isSat] at htrue
    | sat τ => exact ⟨fun p ↦ τ (binairoVarToNat n (.cell p)), rfl⟩

/-! ### Polynomial Clause-Count Bound (`O(n ^ 3)`) -/

private theorem length_flatMap_le_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hf a List.mem_cons_self
    have hl := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    omega

private theorem length_filterMap_le_self {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp <;> omega

/-- Polynomial clause-count bound for `exactCountCNF n k`: at most `4 * n * (n + 1) + n + 3`
clauses. -/
theorem exactCountCNF_length_le (n k : ℕ) :
    (exactCountCNF n k).length ≤ 4 * n * (n + 1) + n + 3 := by
  have hb : (exactCountBaseCNF n).length = n + 1 := by
    simp [exactCountBaseCNF]
  have ht : (exactCountTransCNF n).length ≤ n * ((n + 1) * 4) := by
    unfold exactCountTransCNF
    refine (length_flatMap_le_const (List.finRange n) _ ((n + 1) * 4) fun i _ ↦ ?_).trans
      (by simp)
    refine (length_flatMap_le_const (List.finRange (n + 1)) _ 4 fun j _ ↦ ?_).trans
      (by simp)
    split_ifs <;> simp [dpStepClauses]
  have htg : (exactCountTargetCNF n k).length ≤ 2 := by
    unfold exactCountTargetCNF
    split_ifs <;> simp
  simp only [exactCountCNF, List.length_append]
  have hmul : n * ((n + 1) * 4) = 4 * n * (n + 1) := by
    rw [Nat.mul_comm (n + 1) 4, ← Nat.mul_assoc, Nat.mul_comm n 4]
  omega

/-- Exact clause count for `vecNeqCNF n`: `4 * n + 1` clauses. -/
theorem vecNeqCNF_length (n : ℕ) : (vecNeqCNF n).length = 4 * n + 1 := by
  unfold vecNeqCNF
  have h1 : ((List.finRange n).flatMap fun i ↦
      xorClauses (V := NeqVar n) (.inr (.inr i)) (.inl i) (.inr (.inl i))).length = 4 * n := by
    simp only [List.length_flatMap, xorClauses, List.length_cons, List.length_nil,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  simp [h1]

/-- Polynomial `O(n ^ 3)` clause-count bound for `binairoCNF P`. -/
theorem binairoCNF_length_le {n : ℕ} (P : BinairoPuzzle n) :
    (binairoCNF P).length ≤
      5 * n ^ 2 + 2 * n * (4 * n * (n + 1) + n + 3) + 2 * n ^ 2 * (4 * n + 1) + 1 := by
  have hcl : (binairoClueCNF P).length ≤ n ^ 2 := by
    unfold binairoClueCNF
    have h1 : ((allCells n).filterMap fun p ↦
        match P.clues p with
        | none => none
        | some b => some [(BinairoVar.cell p, b)]).length ≤ (allCells n).length :=
      length_filterMap_le_self _ (allCells n)
    rw [allCells_length] at h1
    rwa [pow_two]
  have hrt : (binairoRowTripleCNF n).length ≤ 2 * n ^ 2 := by
    unfold binairoRowTripleCNF
    have h1 : ((List.finRange n).flatMap fun r ↦
        (List.finRange n).flatMap fun c ↦
          if hc : c.val + 2 < n then
            let p₀ : BinairoVar n := .cell (r, c)
            let p₁ : BinairoVar n := .cell (r, ⟨c.val + 1, by omega⟩)
            let p₂ : BinairoVar n := .cell (r, ⟨c.val + 2, by omega⟩)
            [[(p₀, true), (p₁, true), (p₂, true)], [(p₀, false), (p₁, false), (p₂, false)]]
          else []).length ≤ (List.finRange n).length * (n * 2) := by
      refine length_flatMap_le_const (List.finRange n) _ (n * 2) fun r _ ↦ ?_
      refine (length_flatMap_le_const (List.finRange n) _ 2 fun c _ ↦ ?_).trans (by simp)
      split_ifs <;> simp
    simp only [List.length_finRange] at h1
    calc
      _ ≤ n * (n * 2) := h1
      _ = 2 * n ^ 2 := by rw [pow_two, ← Nat.mul_assoc, Nat.mul_comm (n * n) 2]
  have hct : (binairoColTripleCNF n).length ≤ 2 * n ^ 2 := by
    unfold binairoColTripleCNF
    have h1 : ((List.finRange n).flatMap fun c ↦
        (List.finRange n).flatMap fun r ↦
          if hr : r.val + 2 < n then
            let p₀ : BinairoVar n := .cell (r, c)
            let p₁ : BinairoVar n := .cell (⟨r.val + 1, by omega⟩, c)
            let p₂ : BinairoVar n := .cell (⟨r.val + 2, by omega⟩, c)
            [[(p₀, true), (p₁, true), (p₂, true)], [(p₀, false), (p₁, false), (p₂, false)]]
          else []).length ≤ (List.finRange n).length * (n * 2) := by
      refine length_flatMap_le_const (List.finRange n) _ (n * 2) fun c _ ↦ ?_
      refine (length_flatMap_le_const (List.finRange n) _ 2 fun r _ ↦ ?_).trans (by simp)
      split_ifs <;> simp
    simp only [List.length_finRange] at h1
    calc
      _ ≤ n * (n * 2) := h1
      _ = 2 * n ^ 2 := by rw [pow_two, ← Nat.mul_assoc, Nat.mul_comm (n * n) 2]
  have hbal : (binairoBalanceCNF n).length ≤ 2 * n * (4 * n * (n + 1) + n + 3) + 1 := by
    unfold binairoBalanceCNF
    split_ifs
    · rw [List.length_append]
      have hr := length_flatMap_le_const (List.finRange n)
        (fun r ↦ (exactCountCNF n (n / 2)).relabel (rowCountMap r))
        (4 * n * (n + 1) + n + 3) fun r _ ↦ by
        simpa [CNF.relabel] using exactCountCNF_length_le n (n / 2)
      have hc := length_flatMap_le_const (List.finRange n)
        (fun c ↦ (exactCountCNF n (n / 2)).relabel (colCountMap c))
        (4 * n * (n + 1) + n + 3) fun c _ ↦ by
        simpa [CNF.relabel] using exactCountCNF_length_le n (n / 2)
      simp only [List.length_finRange] at hr hc
      have hmul : 2 * n * (4 * n * (n + 1) + n + 3) =
          n * (4 * n * (n + 1) + n + 3) + n * (4 * n * (n + 1) + n + 3) := by
        rw [Nat.mul_assoc, Nat.two_mul]
      omega
    · simp
  have hrd : (binairoRowDistCNF n).length ≤ n ^ 2 * (4 * n + 1) := by
    unfold binairoRowDistCNF
    have h1 : ((List.finRange n).flatMap fun r₁ ↦
        (List.finRange n).flatMap fun r₂ ↦
          if r₁.val < r₂.val then (vecNeqCNF n).relabel (rowDiffMap r₁ r₂) else []).length ≤
        (List.finRange n).length * (n * (4 * n + 1)) := by
      refine length_flatMap_le_const (List.finRange n) _ (n * (4 * n + 1)) fun r₁ _ ↦ ?_
      refine (length_flatMap_le_const (List.finRange n) _ (4 * n + 1) fun r₂ _ ↦ ?_).trans
        (by simp)
      split_ifs
      · simp [CNF.relabel, vecNeqCNF_length]
      · simp
    simp only [List.length_finRange] at h1
    calc
      _ ≤ n * (n * (4 * n + 1)) := h1
      _ = n ^ 2 * (4 * n + 1) := by rw [pow_two, Nat.mul_assoc]
  have hcd : (binairoColDistCNF n).length ≤ n ^ 2 * (4 * n + 1) := by
    unfold binairoColDistCNF
    have h1 : ((List.finRange n).flatMap fun c₁ ↦
        (List.finRange n).flatMap fun c₂ ↦
          if c₁.val < c₂.val then (vecNeqCNF n).relabel (colDiffMap c₁ c₂) else []).length ≤
        (List.finRange n).length * (n * (4 * n + 1)) := by
      refine length_flatMap_le_const (List.finRange n) _ (n * (4 * n + 1)) fun c₁ _ ↦ ?_
      refine (length_flatMap_le_const (List.finRange n) _ (4 * n + 1) fun c₂ _ ↦ ?_).trans
        (by simp)
      split_ifs
      · simp [CNF.relabel, vecNeqCNF_length]
      · simp
    simp only [List.length_finRange] at h1
    calc
      _ ≤ n * (n * (4 * n + 1)) := h1
      _ = n ^ 2 * (4 * n + 1) := by rw [pow_two, Nat.mul_assoc]
  simp only [binairoCNF, List.length_append]
  have h2 : 2 * n ^ 2 * (4 * n + 1) = n ^ 2 * (4 * n + 1) + n ^ 2 * (4 * n + 1) := by
    rw [Nat.mul_assoc, Nat.two_mul]
  omega

end Papers.arxiv_2608_00768
