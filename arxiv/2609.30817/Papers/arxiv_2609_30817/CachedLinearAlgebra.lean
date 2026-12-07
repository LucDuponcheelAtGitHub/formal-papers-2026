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

public import Papers.arxiv_2609_30817.ExtractionDescent
public import Papers.arxiv_2609_30817.FiniteCache

/-!
# Cached Linear Algebra and Prefix Extraction (`arXiv:2609.30817v2`)

Cached variants of the conditional-expectation suffix table, row update, word-matrix product, and
prefix extraction over finite alphabets and linearly ordered index types, together with proofs
that cached evaluation agrees extensionally with `PrefixExtraction.future`, `step`, `wordMatrix`,
and `extractAux`.

## Main declarations

* `Papers.arxiv_2609_30817.PrefixExtraction.futureTable`,
  `Papers.arxiv_2609_30817.PrefixExtraction.futureTable_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.futureTable_zero`,
  `Papers.arxiv_2609_30817.PrefixExtraction.futureTable_succ`,
  `Papers.arxiv_2609_30817.PrefixExtraction.futureTable_correct`
* `Papers.arxiv_2609_30817.PrefixExtraction.cachedStep`,
  `Papers.arxiv_2609_30817.PrefixExtraction.cachedStep_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.cachedStep_correct`
* `Papers.arxiv_2609_30817.PrefixExtraction.cachedWordMatrix`,
  `Papers.arxiv_2609_30817.PrefixExtraction.cachedWordMatrix_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.cachedWordMatrix_nil`,
  `Papers.arxiv_2609_30817.PrefixExtraction.cachedWordMatrix_cons`,
  `Papers.arxiv_2609_30817.PrefixExtraction.cachedWordMatrix_correct`
* `Papers.arxiv_2609_30817.PrefixExtraction.chooseCachedLetter`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseCachedLetter_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseCachedLetter_eq`
* `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedAux`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedAux_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedAux_eq`
* `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedRange`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedRange_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedRange_spec`

## Source correspondence

* `code-bounds-proof.tex` (reused suffix-vector table and
  conditional-expectation extraction in Section 3, `thm:algorithm`, and the formal verification
  appendix).
* `anc/proof/Proof/CachedLinearAlgebra.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

open scoped BigOperators

namespace PrefixExtraction

section FutureTable

variable {α ι : Type*} [Fintype α] [Fintype ι] [LinearOrder ι]

/-- Materialized table of all suffix vectors up to length `n`, caching each column once. -/
def futureTable (B : α → Matrix ι ι ℕ) (y : ι → ℕ) :
    (n : ℕ) → Fin (n + 1) → ι → ℕ
  | 0 => fun _ ↦ cache y
  | n + 1 =>
    let previous := futureTable B y n
    let last := cache (Matrix.mulVec (∑ a, B a) (previous (Fin.last n)))
    Fin.lastCases last previous

/-- Definitional unfolding of `futureTable`. -/
theorem futureTable_def (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (n : ℕ) :
    futureTable B y n =
      match n with
      | 0 => fun _ ↦ cache y
      | m + 1 =>
        let previous := futureTable B y m
        let last := cache (Matrix.mulVec (∑ a, B a) (previous (Fin.last m)))
        Fin.lastCases last previous := by
  cases n <;> rfl

/-- `futureTable` at length `0` caches `y` at the single index `0`. -/
@[simp] theorem futureTable_zero (B : α → Matrix ι ι ℕ) (y : ι → ℕ) :
    futureTable B y 0 = fun _ ↦ cache y := rfl

/-- `futureTable` at length `n + 1` appends the cached next suffix vector onto
`futureTable B y n`. -/
@[simp] theorem futureTable_succ (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (n : ℕ) :
    futureTable B y (n + 1) =
      let previous := futureTable B y n
      let last := cache (Matrix.mulVec (∑ a, B a) (previous (Fin.last n)))
      Fin.lastCases last previous := rfl

/-- Every column of `futureTable B y n` equals `future B y j.val`. -/
@[simp] theorem futureTable_correct (B : α → Matrix ι ι ℕ) (y : ι → ℕ)
    (n : ℕ) (j : Fin (n + 1)) : futureTable B y n j = future B y j.val := by
  induction n with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp [futureTable_zero, future_zero]
  | succ n ih =>
    induction j using Fin.lastCases with
    | last => simp [futureTable_succ, ih, future_succ]
    | cast j => simpa [futureTable_succ] using ih j

end FutureTable

section CachedStep

variable {α ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Materialized single-letter row update via `cache`. -/
def cachedStep (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (a : α) : ι → ℕ :=
  cache (step B u a)

/-- Definitional unfolding of `cachedStep`. -/
theorem cachedStep_def (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (a : α) :
    cachedStep B u a = cache (step B u a) := rfl

/-- `cachedStep` agrees extensionally with `step`. -/
@[simp] theorem cachedStep_correct (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (a : α) :
    cachedStep B u a = step B u a := by
  rw [cachedStep_def, cache_eq]

end CachedStep

section CachedWordMatrix

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- Materialized matrix product along a word, caching every intermediate matrix. -/
def cachedWordMatrix (B : α → Matrix ι ι ℕ) : List α → Matrix ι ι ℕ
  | [] => cacheMatrix 1
  | a :: w => cacheMatrix (B a * cachedWordMatrix B w)

/-- Definitional unfolding of `cachedWordMatrix`. -/
theorem cachedWordMatrix_def (B : α → Matrix ι ι ℕ) (w : List α) :
    cachedWordMatrix B w =
      match w with
      | [] => cacheMatrix 1
      | a :: w => cacheMatrix (B a * cachedWordMatrix B w) := by
  cases w <;> rfl

/-- `cachedWordMatrix` on the empty word caches `1`. -/
@[simp] theorem cachedWordMatrix_nil (B : α → Matrix ι ι ℕ) :
    cachedWordMatrix B [] = cacheMatrix 1 := rfl

/-- `cachedWordMatrix` on `a :: w` caches `B a * cachedWordMatrix B w`. -/
@[simp] theorem cachedWordMatrix_cons (B : α → Matrix ι ι ℕ) (a : α) (w : List α) :
    cachedWordMatrix B (a :: w) = cacheMatrix (B a * cachedWordMatrix B w) := rfl

/-- `cachedWordMatrix` agrees with `wordMatrix`. -/
@[simp] theorem cachedWordMatrix_correct (B : α → Matrix ι ι ℕ) (w : List α) :
    cachedWordMatrix B w = wordMatrix B w := by
  induction w with
  | nil => rw [cachedWordMatrix_nil, cacheMatrix_eq, wordMatrix_nil]
  | cons a w ih => rw [cachedWordMatrix_cons, cacheMatrix_eq, ih, wordMatrix_cons]

end CachedWordMatrix

section CachedExtraction

variable {α ι : Type*} [Fintype α] [Fintype ι] [LinearOrder α]

/-- Choose the least letter strictly below the threshold using a precomputed suffix vector `z`. -/
def chooseCachedLetter (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (z : ι → ℕ) (hz : z = future B y n)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) : α :=
  let good := Finset.univ.filter
    (fun a ↦ scalar (step B u a) z < r * Fintype.card α ^ n)
  good.min' (by
    obtain ⟨a, ha⟩ := exists_good_letter B u y r n h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hz] using ha⟩⟩)

/-- Definitional unfolding of `chooseCachedLetter`. -/
theorem chooseCachedLetter_def (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (z : ι → ℕ) (hz : z = future B y n)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) :
    chooseCachedLetter B u y r n z hz h =
      let good := Finset.univ.filter
        (fun a ↦ scalar (step B u a) z < r * Fintype.card α ^ n)
      good.min' (by
        obtain ⟨a, ha⟩ := exists_good_letter B u y r n h
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hz] using ha⟩⟩) := rfl

/-- `chooseCachedLetter` returns the exact same letter as `chooseLetter`. -/
theorem chooseCachedLetter_eq (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (z : ι → ℕ) (hz : z = future B y n)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) :
    chooseCachedLetter B u y r n z hz h = chooseLetter B u y r n h := by
  subst z
  rw [chooseCachedLetter_def, chooseLetter_def]

end CachedExtraction

section CachedRange

variable {α ι : Type*} [Fintype α] [Fintype ι] [LinearOrder ι] [LinearOrder α]

/-- Prefix extractor reading suffix vectors from a precomputed table `table`. -/
def extractCachedAux (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r limit : ℕ)
    (table : Fin (limit + 1) → ι → ℕ)
    (htable : ∀ j, table j = future B y j.val) :
    (n : ℕ) → n ≤ limit → (u : ι → ℕ) →
      scalar u (future B y n) < r * Fintype.card α ^ n → List α
  | 0, _, _, _ => []
  | n + 1, hn, u, h =>
    let j : Fin (limit + 1) := ⟨n, by omega⟩
    let a := chooseCachedLetter B u y r n (table j) (htable j) h
    a :: extractCachedAux B y r limit table htable n (by omega)
      (cachedStep B u a) (by
        rw [cachedStep_correct, show a = chooseLetter B u y r n h from
          chooseCachedLetter_eq B u y r n (table j) (htable j) h]
        exact chooseLetter_good B u y r n h)

/-- Definitional unfolding of `extractCachedAux`. -/
theorem extractCachedAux_def (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r limit : ℕ)
    (table : Fin (limit + 1) → ι → ℕ)
    (htable : ∀ j, table j = future B y j.val)
    (n : ℕ) (hn : n ≤ limit) (u : ι → ℕ)
    (h : scalar u (future B y n) < r * Fintype.card α ^ n) :
    extractCachedAux B y r limit table htable n hn u h =
      match n, hn, h with
      | 0, _, _ => []
      | n + 1, _, h =>
        let j : Fin (limit + 1) := ⟨n, by omega⟩
        let a := chooseCachedLetter B u y r n (table j) (htable j) h
        a :: extractCachedAux B y r limit table htable n (by omega)
          (cachedStep B u a) (by
            rw [cachedStep_correct, show a = chooseLetter B u y r n h from
              chooseCachedLetter_eq B u y r n (table j) (htable j) h]
            exact chooseLetter_good B u y r n h) := by
  cases n <;> rfl

/-- `extractCachedAux` produces the exact same word as `extractAux`. -/
theorem extractCachedAux_eq (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r limit : ℕ)
    (table : Fin (limit + 1) → ι → ℕ)
    (htable : ∀ j, table j = future B y j.val)
    (n : ℕ) (hn : n ≤ limit) (u : ι → ℕ)
    (h : scalar u (future B y n) < r * Fintype.card α ^ n) :
    extractCachedAux B y r limit table htable n hn u h = extractAux B y r n u h := by
  induction n generalizing u with
  | zero => rw [extractCachedAux_def, extractAux_def]
  | succ n ih =>
    rw [extractCachedAux_def, extractAux_def]
    dsimp only
    simp only [chooseCachedLetter_eq, cachedStep_correct]
    congr 1
    apply ih

/-- Build `futureTable` once, select the smallest deficient length below `bound`, and extract a
deficient word using the cached suffix table. -/
def extractCachedRange (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) : List α :=
  let B' := fun a ↦ cacheMatrix (B a)
  let table := futureTable B' y bound
  let good := Finset.univ.filter (fun j : Fin (bound + 1) ↦
    j.val < bound ∧ scalar x (table j) < r * Fintype.card α ^ j.val)
  have hg : good.Nonempty := by
    obtain ⟨n, hn, hh⟩ := h
    refine ⟨⟨n, by omega⟩, ?_⟩
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [table, B', futureTable_correct] using And.intro hn hh
  let j := good.min' hg
  have hj : j.val < bound ∧ scalar x (table j) < r * Fintype.card α ^ j.val :=
    (Finset.mem_filter.mp (Finset.min'_mem good hg)).2
  extractCachedAux B' y r bound table (futureTable_correct B' y bound)
    j.val (by omega) x (by simpa [table] using hj.2)

/-- Definitional unfolding of `extractCachedRange`. -/
theorem extractCachedRange_def (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    extractCachedRange B x y r bound h =
      let B' := fun a ↦ cacheMatrix (B a)
      let table := futureTable B' y bound
      let good := Finset.univ.filter (fun j : Fin (bound + 1) ↦
        j.val < bound ∧ scalar x (table j) < r * Fintype.card α ^ j.val)
      have hg : good.Nonempty := by
        obtain ⟨n, hn, hh⟩ := h
        refine ⟨⟨n, by omega⟩, ?_⟩
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [table, B', futureTable_correct] using And.intro hn hh
      let j := good.min' hg
      have hj : j.val < bound ∧ scalar x (table j) < r * Fintype.card α ^ j.val :=
        (Finset.mem_filter.mp (Finset.min'_mem good hg)).2
      extractCachedAux B' y r bound table (futureTable_correct B' y bound)
        j.val (by omega) x (by simpa [table] using hj.2) := rfl

/-- `extractCachedRange` returns a word shorter than `bound` whose pairing is below `r`. -/
theorem extractCachedRange_spec (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    (extractCachedRange B x y r bound h).length < bound ∧
      scalar (run B x (extractCachedRange B x y r bound h)) y < r := by
  rw [extractCachedRange_def]
  dsimp only
  rw [extractCachedAux_eq]
  constructor
  · rw [extractAux_length]
    apply (show ∀ (s : Finset (Fin (bound + 1))) (hs : s.Nonempty),
      (∀ j ∈ s, j.val < bound) → (s.min' hs).val < bound from
      fun s hs hh ↦ hh _ (Finset.min'_mem s hs))
    intro j hj
    exact (Finset.mem_filter.mp hj).2.1
  · simp only [cacheMatrix_eq]
    apply extractAux_correct

end CachedRange

end PrefixExtraction

end Papers.arxiv_2609_30817
