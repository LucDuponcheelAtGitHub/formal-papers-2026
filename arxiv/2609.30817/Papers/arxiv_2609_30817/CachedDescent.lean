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

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2609_30817.FiniteCache
public import Papers.arxiv_2609_30817.MatrixCore

/-!
# Cached Mass-Descent Rotation Selection (`arXiv:2609.30817v2`)

Deterministic mass-descent rotation search with matrix caching at each step. Repeatedly chooses
the smallest index `i` whose inserted rotation strictly reduces the matrix mass until the product
vanishes, yielding fewer than `Fintype.card ι` rotations.

## Main declarations

* `Papers.arxiv_2609_30817.CachedDescent.chooseDrop`,
  `Papers.arxiv_2609_30817.CachedDescent.chooseDrop_def`,
  `Papers.arxiv_2609_30817.CachedDescent.chooseDrop_good`
* `Papers.arxiv_2609_30817.CachedDescent.rotations`,
  `Papers.arxiv_2609_30817.CachedDescent.rotations_def`,
  `Papers.arxiv_2609_30817.CachedDescent.rotations_spec`,
  `Papers.arxiv_2609_30817.CachedDescent.rotations_length_lt_card`,
  `Papers.arxiv_2609_30817.CachedDescent.rotations_product_zero`

## Source correspondence

* `code-bounds-proof.tex` (deterministic rotation selection in
  Section 3, `thm:algorithm`, and Section 2.3).
* `anc/proof/Proof/CachedDescent.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

open scoped BigOperators

namespace CachedDescent

section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Choose the least rotation index `i` strictly reducing the mass of `A * R i * T`. -/
def chooseDrop (A T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (hA : 0 < mass A) : ι :=
  let good := Finset.univ.filter (fun i ↦ mass (A * R i * T) < mass A)
  good.min' (by
    obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

/-- Definitional unfolding of `chooseDrop`. -/
theorem chooseDrop_def (A T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (hA : 0 < mass A) :
    chooseDrop A T R hR hT hA =
      let good := Finset.univ.filter (fun i ↦ mass (A * R i * T) < mass A)
      good.min' (by
        obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT hA
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) := rfl

/-- The index selected by `chooseDrop` strictly decreases matrix mass. -/
lemma chooseDrop_good (A T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (hA : 0 < mass A) :
    mass (A * R (chooseDrop A T R hR hT hA) * T) < mass A := by
  rw [chooseDrop_def]
  let good := Finset.univ.filter (fun i ↦ mass (A * R i * T) < mass A)
  have hgood : good.Nonempty := by
    obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem good hgood)).2

/-- Executable rotation search: repeatedly select the first rotation that strictly decreases mass,
caching the intermediate product matrix and stopping once mass reaches `0`. -/
def rotations (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (A : Matrix ι ι ℕ) : List ι :=
  if hA : mass A = 0 then []
  else
    let i := chooseDrop A T R hR hT (Nat.pos_of_ne_zero hA)
    i :: rotations T R hR hT (cacheMatrix (A * R i * T))
termination_by mass A
decreasing_by simpa only [cacheMatrix_eq] using chooseDrop_good A T R hR hT (Nat.pos_of_ne_zero hA)

/-- Definitional unfolding of `rotations`. -/
theorem rotations_def (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (A : Matrix ι ι ℕ) :
    rotations T R hR hT A =
      if hA : mass A = 0 then []
      else
        let i := chooseDrop A T R hR hT (Nat.pos_of_ne_zero hA)
        i :: rotations T R hR hT (cacheMatrix (A * R i * T)) := by
  rw [rotations]

/-- `rotations` returns at most `mass A` indices whose `rotatedProduct` vanishes. -/
lemma rotations_spec (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (A : Matrix ι ι ℕ) :
    (rotations T R hR hT A).length ≤ mass A ∧
      rotatedProduct T R A (rotations T R hR hT A) = 0 := by
  have aux : ∀ n, ∀ A : Matrix ι ι ℕ, mass A = n →
      (rotations T R hR hT A).length ≤ mass A ∧
        rotatedProduct T R A (rotations T R hR hT A) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn
      by_cases hz : mass A = 0
      · rw [rotations_def]
        simp only [hz, ↓reduceDIte, List.length_nil, Nat.zero_le, rotatedProduct_nil, true_and]
        exact (mass_eq_zero_iff A).mp hz
      · let hp : 0 < mass A := Nat.pos_of_ne_zero hz
        let i := chooseDrop A T R hR hT hp
        have hi : mass (A * R i * T) < mass A :=
          chooseDrop_good A T R hR hT hp
        have hin : mass (A * R i * T) < n := by simpa [hn] using hi
        have hrec := ih (mass (A * R i * T)) hin (A * R i * T) rfl
        rw [rotations_def]
        simp only [hz, ↓reduceDIte, cacheMatrix_eq]
        change (i :: rotations T R hR hT (A * R i * T)).length ≤ mass A ∧
          rotatedProduct T R A (i :: rotations T R hR hT (A * R i * T)) = 0
        constructor
        · simp only [List.length_cons]
          omega
        · rw [rotatedProduct_cons]
          exact hrec.2
  exact aux (mass A) A rfl

/-- Starting from a deficient matrix `T`, `rotations` returns strictly fewer than `Fintype.card ι`
indices. -/
lemma rotations_length_lt_card (T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) :
    (rotations T R hR hT T).length < Fintype.card ι :=
  (rotations_spec T R hR hT T).1.trans_lt hT

/-- Starting from a deficient matrix `T`, the product over the selected rotations is zero. -/
lemma rotations_product_zero [DecidableEq ι] (T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) :
    T * ((rotations T R hR hT T).map (fun i ↦ R i * T)).prod = 0 := by
  rw [← rotatedProduct_eq]
  exact (rotations_spec T R hR hT T).2

end

end CachedDescent

end Papers.arxiv_2609_30817
