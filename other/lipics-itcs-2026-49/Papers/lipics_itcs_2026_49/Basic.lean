module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Partitions, Young Tableaux, Bitableaux, Bideterminants, and Multidegrees

This file formalizes the combinatorial and algebraic preliminaries of Sections 2.2–2.3:
* Partitions and Young diagrams (`YoungDiagram`) and the lexicographic order `≤_lex`
  (Definitions 10 and 11).
* Young tableaux with entries in `Fin n`, conjugate semistandard tableaux, tableau size `|T|`,
  and canonical / anti-canonical tableaux `K_{σ, n}` and `\bar K_{σ, n}` (Definitions 12–14).
* Bitableaux, bideterminants `(S | T)(X)`, standard bitableaux, and the monomial-as-bideterminant
  lemma (Definitions 15, 17 and Lemma 16).
* The `(ℕ^n ⊕ ℕ^m)`-multidegree grading on `F[X]` and multihomogeneity of bideterminants,
  including distinctness of multidegrees for canonical and anti-canonical bideterminants of
  distinct shapes (Definition 21 and Lemma 22).
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial

/-! ### Partitions and lexicographic order (Definitions 10 and 11) -/

/-- Encode a row length into `WithTop ℕ` sending `0` (empty row) to `⊤` so that extending a
partition makes it strictly smaller in the induced lexicographic order (Definition 11). -/
@[expose] def rowLenCode (k : ℕ) : WithTop ℕ :=
  if k = 0 then ⊤ else (k : WithTop ℕ)

theorem rowLenCode_eq (k : ℕ) :
    rowLenCode k = if k = 0 then ⊤ else (k : WithTop ℕ) := rfl

theorem rowLenCode_inj : Function.Injective rowLenCode := by
  intro a b h
  simp only [rowLenCode] at h
  split_ifs at h with ha hb hb
  · exact ha.trans hb.symm
  · exact absurd h (by simp)
  · exact absurd h.symm (by simp)
  · exact WithTop.coe_injective h

/-- **Definition 11**: the lexicographic order `σ ≤_lex τ` on Young diagrams (partitions), where
extending a partition makes it strictly smaller. -/
@[expose] def partitionLexLe (σ τ : YoungDiagram) : Prop :=
  σ = τ ∨ ∃ k : ℕ, (∀ i < k, σ.rowLen i = τ.rowLen i) ∧
    rowLenCode (σ.rowLen k) < rowLenCode (τ.rowLen k)

/-- Strict lexicographic order `σ <_lex τ` on Young diagrams. -/
@[expose] def partitionLexLt (σ τ : YoungDiagram) : Prop :=
  ∃ k : ℕ, (∀ i < k, σ.rowLen i = τ.rowLen i) ∧
    rowLenCode (σ.rowLen k) < rowLenCode (τ.rowLen k)

theorem partitionLexLe_refl (σ : YoungDiagram) : partitionLexLe σ σ := Or.inl rfl

theorem partitionLexLt_irrefl (σ : YoungDiagram) : ¬ partitionLexLt σ σ := by
  rintro ⟨k, _, hlt⟩
  exact lt_irrefl _ hlt

theorem partitionLexLt_trans {σ τ υ : YoungDiagram}
    (h1 : partitionLexLt σ τ) (h2 : partitionLexLt τ υ) : partitionLexLt σ υ := by
  obtain ⟨k1, heq1, hlt1⟩ := h1
  obtain ⟨k2, heq2, hlt2⟩ := h2
  rcases lt_trichotomy k1 k2 with hk | rfl | hk
  · refine ⟨k1, fun i hi ↦ (heq1 i hi).trans (heq2 i (lt_trans hi hk)), ?_⟩
    rwa [heq2 k1 hk] at hlt1
  · exact ⟨k1, fun i hi ↦ (heq1 i hi).trans (heq2 i hi), lt_trans hlt1 hlt2⟩
  · refine ⟨k2, fun i hi ↦ (heq1 i (lt_trans hi hk)).trans (heq2 i hi), ?_⟩
    rwa [← heq1 k2 hk] at hlt2

theorem partitionLexLe_trans {σ τ υ : YoungDiagram}
    (h1 : partitionLexLe σ τ) (h2 : partitionLexLe τ υ) : partitionLexLe σ υ := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (partitionLexLt_trans h1 h2)

theorem partitionLexLe_antisymm {σ τ : YoungDiagram}
    (h1 : partitionLexLe σ τ) (h2 : partitionLexLe τ σ) : σ = τ := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd (partitionLexLt_trans h1 h2) (partitionLexLt_irrefl σ)

/-- If `σ` and `τ` have the same size `|σ| = |τ|` and `σ ≤_lex τ`, then
`σ.rowLen 0 ≤ τ.rowLen 0`. -/
theorem rowLen_zero_le_of_partitionLexLe {σ τ : YoungDiagram} (hcard : σ.card = τ.card)
    (hle : partitionLexLe σ τ) : σ.rowLen 0 ≤ τ.rowLen 0 := by
  rcases hle with rfl | ⟨k, heq, hlt⟩
  · exact le_rfl
  · cases k with
    | zero =>
      simp only [rowLenCode] at hlt
      split_ifs at hlt with hσ hτ hτ
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt not_top_lt
      · have hτ0 : τ.card = 0 := by
          rw [YoungDiagram.card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ⟨i, j⟩ hij
          have hmem : j < τ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).1 hij
          have hanti : τ.rowLen i ≤ τ.rowLen 0 := τ.rowLen_anti 0 i (Nat.zero_le i)
          omega
        have hσ0 : σ.rowLen 0 = 0 := by
          by_contra hpos
          have hmem : (0, 0) ∈ σ.cells := by
            rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
            omega
          have hposcard : 0 < σ.card := Finset.card_pos.2 ⟨(0, 0), hmem⟩
          omega
        exact absurd hσ0 hσ
      · exact le_of_lt (WithTop.coe_lt_coe.1 hlt)
    | succ k' =>
      exact le_of_eq (heq 0 (Nat.zero_lt_succ k'))

/-- The sum of row lengths over `Finset.range (σ.colLen 0)` equals `σ.card`. -/
theorem sum_rowLen_eq_card (σ : YoungDiagram) :
    ∑ i ∈ Finset.range (σ.colLen 0), σ.rowLen i = σ.card := by
  have hdisj : σ.cells = (Finset.range (σ.colLen 0)).biUnion (fun i ↦ σ.row i) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_row_iff]
    constructor
    · intro h
      refine ⟨i, ?_, h, rfl⟩
      rw [← YoungDiagram.mem_iff_lt_colLen]
      exact σ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le j⟩) h
    · rintro ⟨_, _, h, rfl⟩
      exact h
  rw [YoungDiagram.card, hdisj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ YoungDiagram.rowLen_eq_card σ
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    rw [YoungDiagram.mem_row_iff] at ha hb
    exact hij (ha.2.symm.trans hb.2)

theorem rowLen_eq_zero_of_colLen_le (σ : YoungDiagram) {i : ℕ} (hi : σ.colLen 0 ≤ i) :
    σ.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ σ := (YoungDiagram.mem_iff_lt_rowLen).2 (Nat.pos_of_ne_zero hne)
  have hlt : i < σ.colLen 0 := (YoungDiagram.mem_iff_lt_colLen).1 hmem
  omega

theorem rowLen_pos_of_lt_colLen (σ : YoungDiagram) {i : ℕ} (hi : i < σ.colLen 0) :
    0 < σ.rowLen i := by
  have hmem : (i, 0) ∈ σ := (YoungDiagram.mem_iff_lt_colLen).2 hi
  exact (YoungDiagram.mem_iff_lt_rowLen).1 hmem

theorem colLen_zero_le_card (σ : YoungDiagram) : σ.colLen 0 ≤ σ.card := by
  rw [← sum_rowLen_eq_card σ]
  calc σ.colLen 0 = ∑ _i ∈ Finset.range (σ.colLen 0), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (σ.colLen 0), σ.rowLen i :=
        Finset.sum_le_sum fun i hi ↦ rowLen_pos_of_lt_colLen σ (Finset.mem_range.1 hi)

/-! ### Young tableaux, conjugate semistandard tableaux, and canonical tableaux (Defs 12–14) -/

/-- **Definition 12**: a Young tableau of shape `σ` with entries in `Fin n` (representing `[n]`),
stored row by row as `row i : Fin (σ.rowLen i) → Fin n`. -/
structure Tableau (σ : YoungDiagram) (n : ℕ) where
  /-- Entries of the `i`-th row of the tableau. -/
  row : (i : ℕ) → Fin (σ.rowLen i) → Fin n

@[ext]
theorem Tableau.ext {σ : YoungDiagram} {n : ℕ} {S T : Tableau σ n}
    (h : ∀ i (j : Fin (σ.rowLen i)), S.row i j = T.row i j) : S = T := by
  cases S; cases T; congr; funext i j; exact h i j

theorem Tableau.ext_of_lt_colLen {σ : YoungDiagram} {n : ℕ} {S T : Tableau σ n}
    (h : ∀ i < σ.colLen 0, ∀ (j : Fin (σ.rowLen i)), S.row i j = T.row i j) : S = T := by
  apply Tableau.ext
  intro i j
  by_cases hi : i < σ.colLen 0
  · exact h i hi j
  · have h0 : σ.rowLen i = 0 := rowLen_eq_zero_of_colLen_le σ (Nat.le_of_not_lt hi)
    exact absurd j.isLt (by omega)

/-- Equivalence between `Tableau σ n` and finite dependent functions on `Fin (σ.colLen 0)`. -/
def Tableau.equivFinFun (σ : YoungDiagram) (n : ℕ) :
    Tableau σ n ≃ ((i : Fin (σ.colLen 0)) → Fin (σ.rowLen i.val) → Fin n) where
  toFun S i j := S.row i.val j
  invFun f := ⟨fun i j ↦
    if hi : i < σ.colLen 0 then f ⟨i, hi⟩ j
    else Fin.elim0 (j.cast (rowLen_eq_zero_of_colLen_le σ (Nat.le_of_not_lt hi)))⟩
  left_inv S := by
    apply Tableau.ext_of_lt_colLen
    intro i hi j
    simp [hi]
  right_inv f := by
    funext ⟨i, hi⟩ j
    simp [hi]

instance Tableau.instFintype (σ : YoungDiagram) (n : ℕ) : Fintype (Tableau σ n) :=
  Fintype.ofEquiv _ (Tableau.equivFinFun σ n).symm

instance Tableau.instDecidableEq (σ : YoungDiagram) (n : ℕ) : DecidableEq (Tableau σ n) :=
  fun S T ↦ decidable_of_iff (Tableau.equivFinFun σ n S = Tableau.equivFinFun σ n T)
    (Tableau.equivFinFun σ n).injective.eq_iff

/-- **Definition 12 (Conjugate semistandard)**: a tableau whose entries are strictly increasing
along each row and nondecreasing down each column. -/
@[expose] def Tableau.IsConjSemistandard {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) : Prop :=
  (∀ i, StrictMono (S.row i)) ∧
  (∀ i₁ i₂ (j : ℕ) (h₁ : j < σ.rowLen i₁) (h₂ : j < σ.rowLen i₂),
    i₁ ≤ i₂ → S.row i₁ ⟨j, h₁⟩ ≤ S.row i₂ ⟨j, h₂⟩)

theorem Tableau.isConjSemistandard_iff {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) :
    S.IsConjSemistandard ↔
      (∀ i, StrictMono (S.row i)) ∧
      (∀ i₁ i₂ (j : ℕ) (h₁ : j < σ.rowLen i₁) (h₂ : j < σ.rowLen i₂),
        i₁ ≤ i₂ → S.row i₁ ⟨j, h₁⟩ ≤ S.row i₂ ⟨j, h₂⟩) := Iff.rfl

/-- **Definition 13**: the size `|T|` of a tableau, defined as the sum of all its 1-based entries
`(T(i, j).val + 1)`. -/
@[expose] def Tableau.entrySum {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) : ℕ :=
  ∑ i ∈ Finset.range (σ.colLen 0), ∑ j : Fin (σ.rowLen i), ((S.row i j).val + 1)

theorem Tableau.entrySum_eq {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) :
    S.entrySum =
      ∑ i ∈ Finset.range (σ.colLen 0), ∑ j : Fin (σ.rowLen i), ((S.row i j).val + 1) := rfl

/-- **Definition 14 (Canonical tableau `K_{σ, n}`)**: row `i` has entries `0, 1, ..., σ_i - 1`
(corresponding to `1, 2, ..., σ_i`). -/
@[expose] def canonicalTableau (σ : YoungDiagram) (n : ℕ) (hσ : σ.rowLen 0 ≤ n) : Tableau σ n where
  row i j := ⟨j.val, lt_of_lt_of_le j.isLt ((σ.rowLen_anti 0 i (Nat.zero_le i)).trans hσ)⟩

theorem canonicalTableau_row (σ : YoungDiagram) (n : ℕ) (hσ : σ.rowLen 0 ≤ n)
    (i : ℕ) (j : Fin (σ.rowLen i)) :
    ((canonicalTableau σ n hσ).row i j).val = j.val := rfl

/-- **Definition 14 (Anti-canonical tableau `\bar K_{σ, n}`)**: row `i` has entries
`n - σ_i, ..., n - 1` (corresponding to `n - σ_i + 1, ..., n`). -/
@[expose] def antiCanonicalTableau (σ : YoungDiagram) (n : ℕ) (hσ : σ.rowLen 0 ≤ n) :
    Tableau σ n where
  row i j := ⟨n - σ.rowLen i + j.val, by
    have hle : σ.rowLen i ≤ n := (σ.rowLen_anti 0 i (Nat.zero_le i)).trans hσ
    omega⟩

theorem antiCanonicalTableau_row (σ : YoungDiagram) (n : ℕ) (hσ : σ.rowLen 0 ≤ n)
    (i : ℕ) (j : Fin (σ.rowLen i)) :
    ((antiCanonicalTableau σ n hσ).row i j).val = n - σ.rowLen i + j.val := rfl

theorem isConjSemistandard_canonicalTableau (σ : YoungDiagram) (n : ℕ) (hσ : σ.rowLen 0 ≤ n) :
    (canonicalTableau σ n hσ).IsConjSemistandard :=
  ⟨fun _ _ _ hab ↦ hab, fun _ _ _ _ _ _ ↦ le_rfl⟩

theorem isConjSemistandard_antiCanonicalTableau (σ : YoungDiagram) (n : ℕ) (hσ : σ.rowLen 0 ≤ n) :
    (antiCanonicalTableau σ n hσ).IsConjSemistandard := by
  refine ⟨fun i a b hab ↦ ?_, fun i₁ i₂ j h₁ h₂ hle ↦ ?_⟩
  · simp only [antiCanonicalTableau, Fin.lt_def]
    omega
  · simp only [antiCanonicalTableau, Fin.le_def]
    have hanti : σ.rowLen i₂ ≤ σ.rowLen i₁ := σ.rowLen_anti i₁ i₂ hle
    have h1 : σ.rowLen i₁ ≤ n := (σ.rowLen_anti 0 i₁ (Nat.zero_le i₁)).trans hσ
    omega

/-- In any row-strictly-increasing tableau `S` of shape `σ`, entry `(i, j)` is at least `j`. -/
theorem le_row_of_strictMono {σ : YoungDiagram} {n : ℕ} {S : Tableau σ n}
    (hstrict : ∀ i, StrictMono (S.row i)) (i : ℕ) (j : Fin (σ.rowLen i)) :
    j.val ≤ (S.row i j).val := by
  obtain ⟨jv, hjv⟩ := j
  induction jv with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < σ.rowLen i := Nat.lt_of_succ_lt hjv
    have hlt : (S.row i ⟨k, hk⟩).val < (S.row i ⟨k + 1, hjv⟩).val :=
      hstrict i (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
    have hih : k ≤ (S.row i ⟨k, hk⟩).val := ih hk
    simp only []
    omega

/-- Among all row-strictly-increasing tableaux of shape `σ`, the canonical tableau `K_{σ, n}`
uniquely minimizes `entrySum`. -/
theorem entrySum_canonicalTableau_le {σ : YoungDiagram} {n : ℕ} (hσ : σ.rowLen 0 ≤ n)
    {S : Tableau σ n} (hstrict : ∀ i, StrictMono (S.row i)) :
    (canonicalTableau σ n hσ).entrySum ≤ S.entrySum := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h := le_row_of_strictMono hstrict i j
  simp only [canonicalTableau]
  omega

/-- Equality `S.entrySum = (canonicalTableau σ n hσ).entrySum` for a row-strictly-increasing
tableau holds if and only if `S = canonicalTableau σ n hσ`. -/
theorem entrySum_eq_canonicalTableau_iff {σ : YoungDiagram} {n : ℕ} (hσ : σ.rowLen 0 ≤ n)
    {S : Tableau σ n} (hstrict : ∀ i, StrictMono (S.row i)) :
    S.entrySum = (canonicalTableau σ n hσ).entrySum ↔ S = canonicalTableau σ n hσ := by
  constructor
  · intro heq
    have hrow_eq : ∀ i ∈ Finset.range (σ.colLen 0),
        ∑ j : Fin (σ.rowLen i), (((canonicalTableau σ n hσ).row i j).val + 1) =
          ∑ j : Fin (σ.rowLen i), ((S.row i j).val + 1) := by
      intro i hi
      exact (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ Finset.sum_le_sum fun j _ ↦ by
        have h := le_row_of_strictMono hstrict a j; simp only [canonicalTableau]; omega)).1
        heq.symm i hi
    apply Tableau.ext_of_lt_colLen
    intro i hi j
    have hcell_eq := (Finset.sum_eq_sum_iff_of_le (fun (k : Fin (σ.rowLen i)) _ ↦ by
      have h := le_row_of_strictMono hstrict i k; simp only [canonicalTableau]; omega)).1
      (hrow_eq i (Finset.mem_range.2 hi)) j (Finset.mem_univ j)
    apply Fin.ext
    simp only [canonicalTableau] at hcell_eq ⊢
    omega
  · rintro rfl; rfl

/-- Upper bound `S.entrySum ≤ σ.card * n`. -/
theorem entrySum_le_card_mul {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) :
    S.entrySum ≤ σ.card * n := by
  rw [Tableau.entrySum, ← sum_rowLen_eq_card σ, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ j : Fin (σ.rowLen i), ((S.row i j).val + 1)
      ≤ ∑ _j : Fin (σ.rowLen i), n := Finset.sum_le_sum fun j _ ↦ Nat.succ_le_of_lt (S.row i j).isLt
    _ = σ.rowLen i * n := by simp

/-! ### Bitableaux, bideterminants, and Lemma 16 (Definitions 15, 17, Lemma 16) -/

/-- **Definition 15**: an `(n, m)`-bitableau `(S | T)` of shape `σ`. -/
structure Bitableau (σ : YoungDiagram) (n m : ℕ) where
  /-- Left tableau (row indices in `Fin n`). -/
  left : Tableau σ n
  /-- Right tableau (column indices in `Fin m`). -/
  right : Tableau σ m

@[ext]
theorem Bitableau.ext {σ : YoungDiagram} {n m : ℕ} {B₁ B₂ : Bitableau σ n m}
    (hl : B₁.left = B₂.left) (hr : B₁.right = B₂.right) : B₁ = B₂ := by
  cases B₁; cases B₂; simp_all

instance Bitableau.instFintype (σ : YoungDiagram) (n m : ℕ) : Fintype (Bitableau σ n m) :=
  Fintype.ofEquiv (Tableau σ n × Tableau σ m)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun b ↦ (b.left, b.right), fun _ ↦ rfl, fun _ ↦ rfl⟩

instance Bitableau.instDecidableEq (σ : YoungDiagram) (n m : ℕ) : DecidableEq (Bitableau σ n m) :=
  fun b₁ b₂ ↦ decidable_of_iff (b₁.left = b₂.left ∧ b₁.right = b₂.right)
    ⟨fun h ↦ Bitableau.ext h.1 h.2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- **Definition 17**: a bitableau `(S | T)` is standard if both `S` and `T` are conjugate
semistandard Young tableaux. -/
@[expose] def Bitableau.IsStandard {σ : YoungDiagram} {n m : ℕ} (B : Bitableau σ n m) : Prop :=
  B.left.IsConjSemistandard ∧ B.right.IsConjSemistandard

/-- **Definition 15 (Bideterminant)**: the product of the `σ_i × σ_i` minors of the generic
`n × m` matrix `Matrix.mvPolynomialX` indexed by the rows of `S` and `T`. -/
@[expose] noncomputable def bideterminant (R : Type*) [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) : MvPolynomial (Fin n × Fin m) R :=
  ∏ i ∈ Finset.range (σ.colLen 0), Matrix.mvPolynomialMinor R (S.row i) (T.row i)

theorem bideterminant_eq (R : Type*) [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) :
    bideterminant R S T =
      ∏ i ∈ Finset.range (σ.colLen 0), Matrix.mvPolynomialMinor R (S.row i) (T.row i) := rfl

/-- Every bideterminant of shape `σ` is homogeneous of total degree `|σ|`. -/
theorem isHomogeneous_bideterminant (R : Type*) [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) :
    (bideterminant R S T).IsHomogeneous σ.card := by
  rw [bideterminant, ← sum_rowLen_eq_card σ]
  exact MvPolynomial.IsHomogeneous.prod (Finset.range (σ.colLen 0))
    (fun i ↦ Matrix.mvPolynomialMinor R (S.row i) (T.row i))
    (fun i ↦ σ.rowLen i)
    fun i _ ↦ by simpa using Matrix.isHomogeneous_mvPolynomialMinor R (S.row i) (T.row i)

/-- Evaluating a bideterminant at a concrete matrix `A` gives the product of the corresponding
minors of `A`. -/
theorem aeval_bideterminant {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {σ : YoungDiagram} {n m : ℕ} (M : Matrix (Fin n) (Fin m) A)
    (S : Tableau σ n) (T : Tableau σ m) :
    MvPolynomial.aeval (fun ij : Fin n × Fin m ↦ M ij.1 ij.2) (bideterminant R S T) =
      ∏ i ∈ Finset.range (σ.colLen 0), (M.submatrix (S.row i) (T.row i)).det := by
  rw [bideterminant, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Matrix.aeval_mvPolynomialMinor R M (S.row i) (T.row i)

/-- The canonical bideterminant `(K_σ | K_σ)(X)` evaluates to `1` on the padded identity matrix,
and is therefore nonzero over any nontrivial commutative ring. -/
theorem bideterminant_canonical_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    {σ : YoungDiagram} {n m : ℕ} (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m) :
    bideterminant R (canonicalTableau σ n hn) (canonicalTableau σ m hm) ≠ 0 := by
  intro hzero
  let I : Matrix (Fin n) (Fin m) R := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  have heval := congrArg (MvPolynomial.aeval (fun ij : Fin n × Fin m ↦ I ij.1 ij.2)) hzero
  rw [map_zero, aeval_bideterminant] at heval
  have hprod : ∏ i ∈ Finset.range (σ.colLen 0),
      (I.submatrix ((canonicalTableau σ n hn).row i)
        ((canonicalTableau σ m hm).row i)).det = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hsub : I.submatrix ((canonicalTableau σ n hn).row i) ((canonicalTableau σ m hm).row i) =
        (1 : Matrix (Fin (σ.rowLen i)) (Fin (σ.rowLen i)) R) := by
      ext a b
      simp only [I, Matrix.submatrix_apply, Matrix.of_apply, canonicalTableau, Matrix.one_apply,
        Fin.ext_iff]
    rw [hsub, Matrix.det_one]
  rw [hprod] at heval
  exact one_ne_zero heval

/-- **Lemma 16**: any degree-`d` monomial `∏ i : Fin d, X (r i, c i)` is a bideterminant of the
single-column shape `(1, 1, ..., 1)` (`d` rows of length `1`). -/
theorem lemma_16_monomial_eq_bideterminant (R : Type*) [CommRing R] {n m d : ℕ}
    (r : Fin d → Fin n) (c : Fin d → Fin m) :
    ∃ (σ : YoungDiagram) (S : Tableau σ n) (T : Tableau σ m),
      σ.card = d ∧ bideterminant R S T = ∏ i : Fin d, MvPolynomial.X (r i, c i) := by
  let σ : YoungDiagram :=
    { cells := (Finset.range d) ×ˢ {0}
      isLowerSet := by
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton] at hmem ⊢
        obtain ⟨hi, hj⟩ := Prod.mk_le_mk.1 hle
        exact ⟨lt_of_le_of_lt hi hmem.1, Nat.eq_zero_of_le_zero (hj.trans hmem.2.le)⟩ }
  have hrowLen : ∀ i, σ.rowLen i = if i < d then 1 else 0 := by
    intro i
    by_cases hi : i < d
    · simp only [hi, ↓reduceIte]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hmem : (i, 1) ∈ σ.cells := by
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
        simp [σ] at hmem
      · have hmem : (i, 0) ∈ σ.cells := by simp [σ, hi]
        exact (YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 hmem)
    · simp only [hi, ↓reduceIte]
      by_contra hne
      have hmem : (i, 0) ∈ σ.cells :=
        (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_rowLen).2 (Nat.pos_of_ne_zero hne))
      simp [σ, hi] at hmem
  have hcolLen : σ.colLen 0 = d := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have hpos := rowLen_pos_of_lt_colLen σ hgt
      rw [hrowLen] at hpos
      simp at hpos
    · by_contra hlt
      push Not at hlt
      have h0 := rowLen_eq_zero_of_colLen_le σ (le_refl (σ.colLen 0))
      rw [hrowLen] at h0
      simp [hlt] at h0
  let S : Tableau σ n := ⟨fun i j ↦
    if hi : i < d then r ⟨i, hi⟩ else Fin.elim0 (j.cast (by rw [hrowLen]; simp [hi]))⟩
  let T : Tableau σ m := ⟨fun i j ↦
    if hi : i < d then c ⟨i, hi⟩ else Fin.elim0 (j.cast (by rw [hrowLen]; simp [hi]))⟩
  refine ⟨σ, S, T, ?_, ?_⟩
  · simp [YoungDiagram.card, σ]
  · rw [bideterminant, hcolLen, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : σ.rowLen i.val = 1 := by simp [hrowLen, i.isLt]
    let : Unique (Fin (σ.rowLen i.val)) := h1 ▸ inferInstance
    rw [Matrix.mvPolynomialMinor_one]
    simp [S, T, i.isLt]

/-! ### Multidegree grading on `F[X]` (Definition 21 and Lemma 22) -/

/-- **Definition 21**: the row-and-column multidegree `(s, t) ∈ (Fin n → ℕ) × (Fin m → ℕ)` of a
monomial exponent `e : (Fin n × Fin m) →₀ ℕ`. -/
@[expose] def monomialMultidegree {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) :
    (Fin n → ℕ) × (Fin m → ℕ) :=
  (fun i ↦ ∑ j : Fin m, e (i, j), fun j ↦ ∑ i : Fin n, e (i, j))

/-- **Definition 21**: a polynomial `f ∈ R[X]` is multihomogeneous of multidegree `(s, t)` if
every monomial in its support has multidegree `(s, t)`. -/
@[expose] def IsMultihomogeneous {R : Type*} [CommSemiring R] {n m : ℕ}
    (s : Fin n → ℕ) (t : Fin m → ℕ) (f : MvPolynomial (Fin n × Fin m) R) : Prop :=
  ∀ e ∈ f.support, monomialMultidegree e = (s, t)

/-- Content (occurrence count) of a tableau `S : Tableau σ n`: `content S a` is the number of
cells of `S` carrying entry `a : Fin n`. -/
@[expose] def Tableau.content {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) (a : Fin n) : ℕ :=
  ∑ i ∈ Finset.range (σ.colLen 0),
    (Finset.univ.filter fun j : Fin (σ.rowLen i) ↦ S.row i j = a).card

theorem Tableau.content_eq {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) (a : Fin n) :
    S.content a = ∑ i ∈ Finset.range (σ.colLen 0),
      (Finset.univ.filter fun j : Fin (σ.rowLen i) ↦ S.row i j = a).card := rfl

theorem isMultihomogeneous_prod {R : Type*} [CommSemiring R] {n m : ℕ} {ι : Type*}
    (I : Finset ι) (f : ι → MvPolynomial (Fin n × Fin m) R)
    (s : ι → Fin n → ℕ) (t : ι → Fin m → ℕ)
    (hf : ∀ k ∈ I, IsMultihomogeneous (s k) (t k) (f k)) :
    IsMultihomogeneous (fun i ↦ ∑ k ∈ I, s k i) (fun j ↦ ∑ k ∈ I, t k j) (∏ k ∈ I, f k) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro e he
    simp only [Finset.prod_empty] at he
    have he0 : e = 0 := by
      have h1 : (1 : MvPolynomial (Fin n × Fin m) R) = MvPolynomial.monomial 0 1 := rfl
      rw [h1] at he
      simpa using MvPolynomial.support_monomial_subset he
    subst he0
    ext <;> simp [monomialMultidegree]
  | insert a I ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a I)
    have hfI := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    intro e he
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ he)
    have h1 := hfa e₁ he₁
    have h2 := hfI e₂ he₂
    ext i
    · have h1i := congrFun (congrArg Prod.fst h1) i
      have h2i := congrFun (congrArg Prod.fst h2) i
      simp only [monomialMultidegree, Finsupp.add_apply, Finset.sum_add_distrib,
        Finset.sum_insert ha] at h1i h2i ⊢
      rw [h1i, h2i]
    · have h1j := congrFun (congrArg Prod.snd h1) i
      have h2j := congrFun (congrArg Prod.snd h2) i
      simp only [monomialMultidegree, Finsupp.add_apply, Finset.sum_add_distrib,
        Finset.sum_insert ha] at h1j h2j ⊢
      rw [h1j, h2j]

/-- Every minor `Matrix.mvPolynomialMinor R r c` is multihomogeneous with multidegree given by
the fiber counts of `r` and `c`. -/
theorem isMultihomogeneous_mvPolynomialMinor (R : Type*) [CommRing R] {n m k : ℕ}
    (r : Fin k → Fin n) (c : Fin k → Fin m) :
    IsMultihomogeneous
      (fun a ↦ (Finset.univ.filter fun u : Fin k ↦ r u = a).card)
      (fun b ↦ (Finset.univ.filter fun u : Fin k ↦ c u = b).card)
      (Matrix.mvPolynomialMinor R r c) := by
  intro e he
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_apply] at he
  obtain ⟨π, _, hπ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum he)
  have hprod_mem : e ∈ (∏ u : Fin k, MvPolynomial.X (R := R) (r (π u), c u)).support := by
    by_contra hnot
    have hcoeff0 : (∏ u : Fin k, MvPolynomial.X (R := R) (r (π u), c u)).coeff e = 0 :=
      MvPolynomial.notMem_support_iff.1 hnot
    have hterm0 : (Equiv.Perm.sign π •
        ∏ u : Fin k, MvPolynomial.X (R := R) (r (π u), c u)).coeff e = 0 := by
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : R →+* _),
        MvPolynomial.coeff_C_mul, hcoeff0, mul_zero]
    exact MvPolynomial.mem_support_iff.1 hπ hterm0
  have hprod_eq : (∏ u : Fin k, MvPolynomial.X (R := R) (r (π u), c u)) =
      MvPolynomial.monomial (∑ u : Fin k, Finsupp.single (r (π u), c u) 1) (1 : R) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_sum_one]
  rw [hprod_eq] at hprod_mem
  have he_eq : e = ∑ u : Fin k, Finsupp.single (r (π u), c u) 1 := by
    simpa using MvPolynomial.support_monomial_subset hprod_mem
  subst he_eq
  ext a
  · simp only [monomialMultidegree, Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin k,
        (∑ j : Fin m, (Finsupp.single (r (π u), c u) 1) (a, j)) = if r (π u) = a then 1 else 0 := by
      intro u
      rw [Finset.sum_eq_single (c u)]
      · by_cases h : r (π u) = a
        · subst h; simp
        · simp [h]
      · intro j _ hj
        exact Finsupp.single_eq_of_ne fun heq ↦ hj (congrArg Prod.snd heq)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    rw [Equiv.sum_comp π (fun u ↦ if r u = a then 1 else 0), Finset.sum_boole, Nat.cast_id]
  · simp only [monomialMultidegree, Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin k,
        (∑ i : Fin n, (Finsupp.single (r (π u), c u) 1) (i, a)) = if c u = a then 1 else 0 := by
      intro u
      rw [Finset.sum_eq_single (r (π u))]
      · by_cases h : c u = a
        · subst h; simp
        · simp [h]
      · intro i _ hi
        exact Finsupp.single_eq_of_ne fun heq ↦ hi (congrArg Prod.fst heq)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    rw [Finset.sum_boole, Nat.cast_id]

/-- **Lemma 22 (Part 1)**: every bideterminant `(S | T)(X)` is multihomogeneous of multidegree
`(S.content, T.content)`. -/
theorem lemma_22_isMultihomogeneous_bideterminant (R : Type*) [CommRing R] {σ : YoungDiagram}
    {n m : ℕ} (S : Tableau σ n) (T : Tableau σ m) :
    IsMultihomogeneous S.content T.content (bideterminant R S T) :=
  isMultihomogeneous_prod (Finset.range (σ.colLen 0))
    (fun i ↦ Matrix.mvPolynomialMinor R (S.row i) (T.row i))
    (fun i a ↦ (Finset.univ.filter fun u : Fin (σ.rowLen i) ↦ S.row i u = a).card)
    (fun i b ↦ (Finset.univ.filter fun u : Fin (σ.rowLen i) ↦ T.row i u = b).card)
    fun i _ ↦ isMultihomogeneous_mvPolynomialMinor R (S.row i) (T.row i)

/-- **Lemma 22 (Part 2)**: the content of the canonical tableau `K_{σ, n}` at index `a : Fin n`
equals the column length `σ.colLen a.val` (i.e. `\widehat σ_{a+1}`). -/
theorem content_canonicalTableau {σ : YoungDiagram} {n : ℕ} (hσ : σ.rowLen 0 ≤ n) (a : Fin n) :
    (canonicalTableau σ n hσ).content a = σ.colLen a.val := by
  rw [Tableau.content]
  have hterm : ∀ i ∈ Finset.range (σ.colLen 0),
      (Finset.univ.filter fun j : Fin (σ.rowLen i) ↦
        (canonicalTableau σ n hσ).row i j = a).card = if a.val < σ.rowLen i then 1 else 0 := by
    intro i _
    by_cases ha : a.val < σ.rowLen i
    · simp only [ha, ↓reduceIte]
      have hset : (Finset.univ.filter fun j : Fin (σ.rowLen i) ↦
          (canonicalTableau σ n hσ).row i j = a) = {⟨a.val, ha⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          canonicalTableau, Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      have hval : j.val = a.val := congrArg Fin.val h
      exact ha (hval ▸ j.isLt)
  rw [Finset.sum_congr rfl hterm]
  have hsub : (Finset.range (σ.colLen 0)).filter (fun i ↦ a.val < σ.rowLen i) =
      Finset.range (σ.colLen a.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, ha⟩
      exact (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 ha)
    · intro hi
      have hmem : (i, a.val) ∈ σ := (YoungDiagram.mem_iff_lt_colLen).2 hi
      have hcol0 : i < σ.colLen 0 :=
        (YoungDiagram.mem_iff_lt_colLen).1
          (σ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le a.val⟩) hmem)
      exact ⟨hcol0, (YoungDiagram.mem_iff_lt_rowLen).1 hmem⟩
  rw [Finset.sum_boole, Nat.cast_id, hsub, Finset.card_range]

/-- **Lemma 22 (Part 3)**: the content of the anti-canonical tableau `\bar K_{σ, n}` at index
`a : Fin n` equals `σ.colLen (n - 1 - a.val)`. -/
theorem content_antiCanonicalTableau {σ : YoungDiagram} {n : ℕ} (hσ : σ.rowLen 0 ≤ n) (a : Fin n) :
    (antiCanonicalTableau σ n hσ).content a = σ.colLen (n - 1 - a.val) := by
  rw [Tableau.content]
  have hterm : ∀ i ∈ Finset.range (σ.colLen 0),
      (Finset.univ.filter fun j : Fin (σ.rowLen i) ↦
        (antiCanonicalTableau σ n hσ).row i j = a).card =
        if n - 1 - a.val < σ.rowLen i then 1 else 0 := by
    intro i _
    have hle : σ.rowLen i ≤ n := (σ.rowLen_anti 0 i (Nat.zero_le i)).trans hσ
    by_cases ha : n - 1 - a.val < σ.rowLen i
    · simp only [ha, ↓reduceIte]
      let j₀ : Fin (σ.rowLen i) := ⟨a.val - (n - σ.rowLen i), by omega⟩
      have hset : (Finset.univ.filter fun j : Fin (σ.rowLen i) ↦
          (antiCanonicalTableau σ n hσ).row i j = a) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          antiCanonicalTableau, Fin.ext_iff, j₀]
        omega
      rw [hset, Finset.card_singleton]
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      have hval : n - σ.rowLen i + j.val = a.val := congrArg Fin.val h
      have hj := j.isLt
      omega
  rw [Finset.sum_congr rfl hterm]
  have hsub : (Finset.range (σ.colLen 0)).filter (fun i ↦ n - 1 - a.val < σ.rowLen i) =
      Finset.range (σ.colLen (n - 1 - a.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, ha⟩
      exact (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 ha)
    · intro hi
      have hmem : (i, n - 1 - a.val) ∈ σ := (YoungDiagram.mem_iff_lt_colLen).2 hi
      have hcol0 : i < σ.colLen 0 :=
        (YoungDiagram.mem_iff_lt_colLen).1
          (σ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le _⟩) hmem)
      exact ⟨hcol0, (YoungDiagram.mem_iff_lt_rowLen).1 hmem⟩
  rw [Finset.sum_boole, Nat.cast_id, hsub, Finset.card_range]

/-- **Lemma 22 (Part 4)**: distinct shapes `σ ≠ τ` with row lengths `≤ n` have distinct canonical
contents and distinct anti-canonical contents. -/
theorem canonicalTableau_content_injective {σ τ : YoungDiagram} {n : ℕ}
    (hσ : σ.rowLen 0 ≤ n) (hτ : τ.rowLen 0 ≤ n)
    (heq : (canonicalTableau σ n hσ).content = (canonicalTableau τ n hτ).content) :
    σ = τ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_colLen]
  by_cases hj : j < n
  · have hcol : σ.colLen j = τ.colLen j := by
      have h := congrFun heq ⟨j, hj⟩
      simpa [content_canonicalTableau] using h
    rw [hcol]
  · have hσ0 : σ.colLen j = 0 := by
      by_contra hpos
      have hmem : (0, j) ∈ σ := (YoungDiagram.mem_iff_lt_colLen).2 (Nat.pos_of_ne_zero hpos)
      have := (YoungDiagram.mem_iff_lt_rowLen).1 hmem
      omega
    have hτ0 : τ.colLen j = 0 := by
      by_contra hpos
      have hmem : (0, j) ∈ τ := (YoungDiagram.mem_iff_lt_colLen).2 (Nat.pos_of_ne_zero hpos)
      have := (YoungDiagram.mem_iff_lt_rowLen).1 hmem
      omega
    rw [hσ0, hτ0]

theorem antiCanonicalTableau_content_injective {σ τ : YoungDiagram} {n : ℕ}
    (hσ : σ.rowLen 0 ≤ n) (hτ : τ.rowLen 0 ≤ n)
    (heq : (antiCanonicalTableau σ n hσ).content = (antiCanonicalTableau τ n hτ).content) :
    σ = τ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_colLen]
  by_cases hj : j < n
  · have hcol : σ.colLen j = τ.colLen j := by
      have h := congrFun heq ⟨n - 1 - j, by omega⟩
      simp only [content_antiCanonicalTableau] at h
      have hsub : n - 1 - (n - 1 - j) = j := by omega
      rwa [hsub] at h
    rw [hcol]
  · have hσ0 : σ.colLen j = 0 := by
      by_contra hpos
      have hmem : (0, j) ∈ σ := (YoungDiagram.mem_iff_lt_colLen).2 (Nat.pos_of_ne_zero hpos)
      have := (YoungDiagram.mem_iff_lt_rowLen).1 hmem
      omega
    have hτ0 : τ.colLen j = 0 := by
      by_contra hpos
      have hmem : (0, j) ∈ τ := (YoungDiagram.mem_iff_lt_colLen).2 (Nat.pos_of_ne_zero hpos)
      have := (YoungDiagram.mem_iff_lt_rowLen).1 hmem
      omega
    rw [hσ0, hτ0]

attribute [nolint defsWithUnderscore]
  Bitableau.IsStandard Bitableau.instDecidableEq Bitableau.instFintype Bitableau.left
  Bitableau.right IsMultihomogeneous Tableau.IsConjSemistandard Tableau.content Tableau.entrySum
  Tableau.equivFinFun Tableau.instDecidableEq Tableau.instFintype Tableau.row antiCanonicalTableau
  bideterminant canonicalTableau monomialMultidegree partitionLexLe partitionLexLt rowLenCode

end Papers.lipics_itcs_2026_49
