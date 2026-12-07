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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.List.Basic

/-!
# Finite Association-List Caching (`arXiv:2609.30817v2`)

Transparent association-list caching for finite functions and matrices over linearly ordered index
types, used by the polynomial-time decision and construction algorithm so that memoized table
lookups remain definitionally equal to the underlying functions.

## Main declarations

* `Papers.arxiv_2609_30817.cache`, `Papers.arxiv_2609_30817.cache_def`,
  `Papers.arxiv_2609_30817.cache_eq`
* `Papers.arxiv_2609_30817.cacheMatrix`, `Papers.arxiv_2609_30817.cacheMatrix_def`,
  `Papers.arxiv_2609_30817.cacheMatrix_eq`

## Source correspondence

* `anc/proof/Proof/FiniteCache.lean` (supporting infrastructure
  for the polynomial-time construction in Section 3 and the formal verification appendix).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

/-- Materialize a finite function in a sorted association list before returning its lookup
function. Lookup is linear, trading speed for a transparent polynomial representation. -/
def cache {ι β : Type*} [Fintype ι] [LinearOrder ι] [Inhabited β]
    (f : ι → β) : ι → β :=
  let table := (Finset.univ.sort (· ≤ ·)).map (fun i => (i, f i))
  fun i => (table.lookup i).getD default

/-- Definitional unfolding of `cache`. -/
theorem cache_def {ι β : Type*} [Fintype ι] [LinearOrder ι] [Inhabited β]
    (f : ι → β) :
    cache f =
      let table := (Finset.univ.sort (· ≤ ·)).map (fun i => (i, f i))
      fun i => (table.lookup i).getD default := rfl

/-- Looking up any index in `cache f` recovers `f`. -/
@[simp] theorem cache_eq {ι β : Type*} [Fintype ι] [LinearOrder ι] [Inhabited β]
    (f : ι → β) : cache f = f := by
  funext i
  rw [cache_def]
  dsimp only
  have hi : i ∈ Finset.univ.sort (· ≤ ·) := by simp
  rw [List.lookup_graph f hi]
  rfl

/-- Materialize a natural-number matrix row-by-row via `cache`. -/
def cacheMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (M : Matrix ι κ ℕ) : Matrix ι κ ℕ :=
  let table := cache (fun i => cache (M i))
  fun i j => table i j

/-- Definitional unfolding of `cacheMatrix`. -/
theorem cacheMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (M : Matrix ι κ ℕ) :
    cacheMatrix M =
      let table := cache (fun i => cache (M i))
      fun i j => table i j := rfl

/-- Caching a matrix preserves every entry. -/
@[simp] theorem cacheMatrix_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (M : Matrix ι κ ℕ) : cacheMatrix M = M := by
  funext i j
  rw [cacheMatrix_def]
  simp only [cache_eq]

end Papers.arxiv_2609_30817
