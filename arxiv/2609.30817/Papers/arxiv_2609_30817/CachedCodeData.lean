module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.CodeDeficiency
public import Papers.arxiv_2609_30817.CachedLinearAlgebra

/-!
# Cached Suffix-Automaton Compression Data (`arXiv:2609.30817v2`)

Cached counterparts of the suffix-automaton transition matrices, cycle compression matrices
(`cycleLeft`, `cycleRight`), endpoint weight vectors (`compressedRow`, `compressedColumn`), and
compressed word matrices (`compressed`) over a linearly ordered alphabet, together with extensional
agreement proofs verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.cachedTransition`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedTransition_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedTransition_eq`
* `Papers.arxiv_2609_30817.CodeAutomaton.cachedLeft`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedLeft_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedLeft_eq`
* `Papers.arxiv_2609_30817.CodeAutomaton.cachedRight`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedRight_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedRight_eq`
* `Papers.arxiv_2609_30817.CodeAutomaton.cachedRow`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedRow_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedRow_eq`
* `Papers.arxiv_2609_30817.CodeAutomaton.cachedColumn`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedColumn_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedColumn_eq`
* `Papers.arxiv_2609_30817.CodeAutomaton.cachedCompressed`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedCompressed_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cachedCompressed_eq`

## Source correspondence

* `code-bounds-proof.tex` (cached suffix-automaton transitions
  and cycle-compression vectors/matrices in Section ,
  , and ).
* `anc/proof/Proof/CachedCodeData.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators

section CachedData

variable {α : Type*} [LinearOrder α]

/-- Materialized suffix-automaton transition matrix for `w` via cached word-matrix
multiplication. -/
def cachedTransition (C : Finset (List α)) (w : List α) : Matrix (State C) (State C) ℕ :=
  PrefixExtraction.cachedWordMatrix (letterTransition C) w

/-- Definitional unfolding of `cachedTransition`. -/
theorem cachedTransition_def (C : Finset (List α)) (w : List α) :
    cachedTransition C w = PrefixExtraction.cachedWordMatrix (letterTransition C) w := rfl

/-- `cachedTransition C w` agrees extensionally with `transition C w`. -/
@[simp] theorem cachedTransition_eq (C : Finset (List α)) (w : List α) :
    cachedTransition C w = transition C w := by
  rw [cachedTransition_def, PrefixExtraction.cachedWordMatrix_correct]
  convert wordMatrix_letterTransition C w using 1

/-- Cached left compression matrix `L₀` mapping cycle coordinates into suffix states. -/
def cachedLeft (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (State C) (Fin (r + 1)) ℕ :=
  let power := cachedTransition C (List.replicate (longPowerLength k r) a)
  cacheMatrix (Matrix.of (fun s i => power s (cycleState C a r hpow i)))

/-- Definitional unfolding of `cachedLeft`. -/
theorem cachedLeft_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedLeft C a k r hpow =
      let power := cachedTransition C (List.replicate (longPowerLength k r) a)
      cacheMatrix (Matrix.of (fun s i => power s (cycleState C a r hpow i))) := rfl

/-- Cached right compression matrix `H` mapping suffix states onto cycle coordinates. -/
def cachedRight (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (Fin (r + 1)) (State C) ℕ :=
  let power := cachedTransition C (List.replicate (longPowerLength k r) a)
  cacheMatrix (Matrix.of (fun i s => power (cycleState C a r hpow i) s))

/-- Definitional unfolding of `cachedRight`. -/
theorem cachedRight_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRight C a k r hpow =
      let power := cachedTransition C (List.replicate (longPowerLength k r) a)
      cacheMatrix (Matrix.of (fun i s => power (cycleState C a r hpow i) s)) := rfl

/-- `cachedLeft` agrees extensionally with `cycleLeft`. -/
@[simp] theorem cachedLeft_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedLeft C a k r hpow = cycleLeft C a k r hpow := by
  simp only [cachedLeft_def, cacheMatrix_eq, cachedTransition_eq, cycleLeft_def]
  rfl

/-- `cachedRight` agrees extensionally with `cycleRight`. -/
@[simp] theorem cachedRight_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRight C a k r hpow = cycleRight C a k r hpow := by
  simp only [cachedRight_def, cacheMatrix_eq, cachedTransition_eq, cycleRight_def]
  rfl

/-- Cached initial row weight vector `compressedRow`. -/
def cachedRow (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  let H := cachedRight C a k r hpow
  cache (fun s => ∑ i, H i s)

/-- Definitional unfolding of `cachedRow`. -/
theorem cachedRow_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRow C a k r hpow =
      let H := cachedRight C a k r hpow
      cache (fun s => ∑ i, H i s) := rfl

/-- Cached terminal column weight vector `compressedColumn`. -/
def cachedColumn (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  let L := cachedLeft C a k r hpow
  cache (fun s => ∑ i, L s i)

/-- Definitional unfolding of `cachedColumn`. -/
theorem cachedColumn_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedColumn C a k r hpow =
      let L := cachedLeft C a k r hpow
      cache (fun s => ∑ i, L s i) := rfl

/-- `cachedRow` agrees extensionally with `compressedRow`. -/
@[simp] theorem cachedRow_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRow C a k r hpow = compressedRow C a k r hpow := by
  rw [cachedRow_def]
  dsimp only
  rw [cache_eq, cachedRight_eq, compressedRow_def]

/-- `cachedColumn` agrees extensionally with `compressedColumn`. -/
@[simp] theorem cachedColumn_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedColumn C a k r hpow = compressedColumn C a k r hpow := by
  rw [cachedColumn_def]
  dsimp only
  rw [cache_eq, cachedLeft_eq, compressedColumn_def]

/-- Cached cycle-compressed matrix product `H * B_w * L₀` on cycle coordinates. -/
def cachedCompressed (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
  let H := cachedRight C a k r hpow
  let L := cachedLeft C a k r hpow
  let V := cachedTransition C w
  cacheMatrix (cacheMatrix (H * V) * L)

/-- Definitional unfolding of `cachedCompressed`. -/
theorem cachedCompressed_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    cachedCompressed C a k r hpow w =
      let H := cachedRight C a k r hpow
      let L := cachedLeft C a k r hpow
      let V := cachedTransition C w
      cacheMatrix (cacheMatrix (H * V) * L) := rfl

/-- `cachedCompressed` agrees extensionally with `compressed`. -/
@[simp] theorem cachedCompressed_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    cachedCompressed C a k r hpow w = compressed C a k r hpow w := by
  rw [cachedCompressed_def]
  dsimp only
  rw [cacheMatrix_eq, cacheMatrix_eq, cachedRight_eq, cachedLeft_eq, cachedTransition_eq,
    compressed_def]

end CachedData

end CodeAutomaton

end Papers.arxiv_2609_30817
