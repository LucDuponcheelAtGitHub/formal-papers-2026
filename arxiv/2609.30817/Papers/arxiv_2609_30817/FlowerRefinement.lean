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

public import Papers.arxiv_2609_30817.FlowerSolver
import Batteries.Tactic.GeneralizeProofs

/-!
# Equality of Literal Flower and Quotient Solvers (`arXiv:2609.30817v2`)

Congruence theorems for conditional-expectation prefix extraction under arbitrary coordinate
systems sharing word scalar weights (`future_scalar_congr`, `chooseLetter_congr`,
`extractAux_congr`, `extractCachedRange_congr`), proving that `FlowerAutomaton.solve` returns the
exact same optional witness word (`solve_word_eq_suffix`) as `CodeAutomaton.solve`, including
deterministic tie-breaking choices, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.PrefixExtraction.future_scalar_congr`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseLetter_congr`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractAux_congr`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractCachedRange_congr`
* `Papers.arxiv_2609_30817.FlowerAutomaton.scalar_word_eq_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.coefficient_eq_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.extraction_eq_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.certifiedCycle_word_eq_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.solveCycle_word_eq_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.solve_word_eq_suffix`

## Source correspondence

* `code-bounds-proof.tex` (,
  , , and ).
* `anc/proof/Proof/FlowerRefinement.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace PrefixExtraction

open scoped BigOperators

section Congruence

/-- Future scalar pairings coincide whenever two transition systems assign equal scalar weights
to every word. -/
theorem future_scalar_congr {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (B : α → Matrix ι ι ℕ) (D : α → Matrix κ κ ℕ)
    (u y : ι → ℕ) (u' y' : κ → ℕ)
    (hw : ∀ w, scalar (run B u w) y = scalar (run D u' w) y') (n : ℕ) :
    scalar u (future B y n) = scalar u' (future D y' n) := by
  rw [scalar_future_eq_sum_words, scalar_future_eq_sum_words]
  exact Finset.sum_congr rfl (fun w _ => hw (List.ofFn w))

/-- Deterministic `chooseLetter` makes identical choices on transition systems with equal word
scalar weights. -/
theorem chooseLetter_congr {α ι κ : Type*} [Fintype α] [LinearOrder α]
    [Fintype ι] [Fintype κ]
    (B : α → Matrix ι ι ℕ) (D : α → Matrix κ κ ℕ)
    (u y : ι → ℕ) (u' y' : κ → ℕ) (r n : ℕ)
    (hw : ∀ w, scalar (run B u w) y = scalar (run D u' w) y')
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1))
    (h' : scalar u' (future D y' (n + 1)) < r * Fintype.card α ^ (n + 1)) :
    chooseLetter B u y r n h = chooseLetter D u' y' r n h' := by
  have hs (a : α) : scalar (step B u a) (future B y n) =
      scalar (step D u' a) (future D y' n) :=
    future_scalar_congr B D _ y _ y' (fun w => hw (a :: w)) n
  rw [chooseLetter_def, chooseLetter_def]
  simp_rw [hs]

/-- `extractAux` returns identical words on transition systems with equal word scalar weights. -/
theorem extractAux_congr {α ι κ : Type*} [Fintype α] [LinearOrder α]
    [Fintype ι] [Fintype κ]
    (B : α → Matrix ι ι ℕ) (D : α → Matrix κ κ ℕ)
    (y : ι → ℕ) (y' : κ → ℕ) (r n : ℕ)
    (u : ι → ℕ) (u' : κ → ℕ)
    (hw : ∀ w, scalar (run B u w) y = scalar (run D u' w) y')
    (h : scalar u (future B y n) < r * Fintype.card α ^ n)
    (h' : scalar u' (future D y' n) < r * Fintype.card α ^ n) :
    extractAux B y r n u h = extractAux D y' r n u' h' := by
  induction n generalizing u u' with
  | zero => rw [extractAux_def, extractAux_def]
  | succ n ih =>
    have ha := chooseLetter_congr B D u y u' y' r n hw h h'
    rw [extractAux_def, extractAux_def]
    dsimp only
    congr 1
    apply ih
    intro w
    change scalar (run B u (_ :: w)) y = scalar (run D u' (_ :: w)) y'
    rw [ha]
    exact hw _

/-- `extractCachedRange` returns identical words on transition systems with equal word scalar
weights. -/
theorem extractCachedRange_congr {α ι κ : Type*} [Fintype α] [LinearOrder α]
    [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (B : α → Matrix ι ι ℕ) (D : α → Matrix κ κ ℕ)
    (x y : ι → ℕ) (x' y' : κ → ℕ) (r bound : ℕ)
    (hw : ∀ w, scalar (run B x w) y = scalar (run D x' w) y')
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n)
    (h' : ∃ n < bound, scalar x' (future D y' n) < r * Fintype.card α ^ n) :
    extractCachedRange B x y r bound h = extractCachedRange D x' y' r bound h' := by
  rw [extractCachedRange_def, extractCachedRange_def]
  dsimp only
  simp only [extractCachedAux_eq, cacheMatrix_eq, futureTable_correct]
  have hf := future_scalar_congr B D x y x' y' hw
  simp only [hf]
  apply extractAux_congr B D y y' r _ x x' hw

end Congruence

end PrefixExtraction

namespace FlowerAutomaton

open scoped BigOperators
open Target

section WordAgreement

/-- Scalar word weights on the literal flower automaton equal those on the suffix quotient. -/
theorem scalar_word_eq_suffix {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    PrefixExtraction.scalar
      (PrefixExtraction.run (letterTransition C) (compressedRow C a k r hpow) w)
      (compressedColumn C a k r hpow) =
    PrefixExtraction.scalar
      (PrefixExtraction.run (CodeAutomaton.letterTransition C)
        (CodeAutomaton.compressedRow C a k r hpow) w)
      (CodeAutomaton.compressedColumn C a k r hpow) := by
  rw [← compressed_mass_eq_scalar, compressed_eq_suffix, CodeAutomaton.compressed_mass_eq_scalar]

/-- Future scalar pairings on the literal flower automaton equal those on the suffix quotient. -/
theorem coefficient_eq_suffix {α : Type*} [DecidableEq α] [Fintype α]
    (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (n : ℕ) :
    PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) =
    PrefixExtraction.scalar (CodeAutomaton.compressedRow C a k r hpow)
      (PrefixExtraction.future (CodeAutomaton.letterTransition C)
        (CodeAutomaton.compressedColumn C a k r hpow) n) :=
  PrefixExtraction.future_scalar_congr _ _ _ _ _ _ (scalar_word_eq_suffix C a k r hpow) n

end WordAgreement

section Refinement

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Cached prefix extraction returns the exact same word on the literal flower and suffix
quotient automata. -/
theorem extraction_eq_suffix (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C)
    (h : ∃ n < 2 * k, PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) <
        (r + 1) * Fintype.card α ^ n)
    (h' : ∃ n < 2 * k, PrefixExtraction.scalar (CodeAutomaton.compressedRow C a k r hpow)
      (PrefixExtraction.future (CodeAutomaton.letterTransition C)
        (CodeAutomaton.compressedColumn C a k r hpow) n) < (r + 1) * Fintype.card α ^ n) :
    PrefixExtraction.extractCachedRange (letterTransition C)
      (compressedRow C a k r hpow) (compressedColumn C a k r hpow) (r + 1) (2 * k) h =
    PrefixExtraction.extractCachedRange (CodeAutomaton.letterTransition C)
      (CodeAutomaton.compressedRow C a k r hpow) (CodeAutomaton.compressedColumn C a k r hpow)
      (r + 1) (2 * k) h' :=
  PrefixExtraction.extractCachedRange_congr _ _ _ _ _ _ _ _
    (scalar_word_eq_suffix C a k r hpow) h h'

/-- Witness words returned by `certifiedCycle` on the literal flower and suffix quotient automata
are identical. -/
theorem certifiedCycle_word_eq_suffix
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (h : ∃ n < 2 * k, PrefixExtraction.scalar (compressedRow C a k r hpow)
      (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n) <
        (r + 1) * Fintype.card α ^ n)
    (h' : ∃ n < 2 * k, PrefixExtraction.scalar (CodeAutomaton.compressedRow C a k r hpow)
      (PrefixExtraction.future (CodeAutomaton.letterTransition C)
        (CodeAutomaton.compressedColumn C a k r hpow) n) < (r + 1) * Fintype.card α ^ n) :
    (certifiedCycle C hcode a k r hk hpow hbound h).val =
    (CodeAutomaton.certifiedCycle C hcode a k r hk hpow hpos hbound h').val := by
  rw [certifiedCycle_val, CodeAutomaton.certifiedCycle_val]
  dsimp only
  simp only [cachedRow_eq, cachedColumn_eq, cachedCompressed_eq, compressed_eq_suffix,
    CodeAutomaton.cachedRow_eq, CodeAutomaton.cachedColumn_eq, CodeAutomaton.cachedCompressed_eq,
    extraction_eq_suffix C a k r hpow h h']

/-- `solveCycle` returns the same optional witness word on the literal flower and suffix quotient
automata. -/
theorem solveCycle_word_eq_suffix
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k) :
    resultWord (solveCycle C hcode a k r hk hpow hpos hbound) =
      CodeAutomaton.resultWord (CodeAutomaton.solveCycle C hcode a k r hk hpow hpos hbound) := by
  rw [solveCycle_def, CodeAutomaton.solveCycle_def]
  dsimp only
  let good₁ := Finset.univ.filter (fun n : Fin (2 * k + 1) => n.val < 2 * k ∧
    PrefixExtraction.scalar (cachedRow C a k r hpow)
      (PrefixExtraction.futureTable (letterTransition C) (cachedColumn C a k r hpow) (2 * k) n) <
      (r + 1) * Fintype.card α ^ n.val)
  let good₂ := Finset.univ.filter (fun n : Fin (2 * k + 1) => n.val < 2 * k ∧
    PrefixExtraction.scalar (CodeAutomaton.cachedRow C a k r hpow)
      (PrefixExtraction.futureTable (CodeAutomaton.letterTransition C)
        (CodeAutomaton.cachedColumn C a k r hpow) (2 * k) n) <
      (r + 1) * Fintype.card α ^ n.val)
  have hgood : good₁ = good₂ := by
    ext n
    simp only [good₁, good₂, Finset.mem_filter, Finset.mem_univ, true_and,
      cachedRow_eq, cachedColumn_eq, CodeAutomaton.cachedRow_eq, CodeAutomaton.cachedColumn_eq,
      PrefixExtraction.futureTable_correct, coefficient_eq_suffix]
  by_cases h1 : good₁.Nonempty
  · have h2 : good₂.Nonempty := hgood ▸ h1
    change resultWord (if hscan : good₁.Nonempty then _ else _) =
      CodeAutomaton.resultWord (if hscan : good₂.Nonempty then _ else _)
    simp only [h1, h2, ↓reduceDIte, resultWord_inr, CodeAutomaton.resultWord_inr]
    congr 1
    apply certifiedCycle_word_eq_suffix
  · have h2 : ¬ good₂.Nonempty := hgood ▸ h1
    change resultWord (if hscan : good₁.Nonempty then _ else _) =
      CodeAutomaton.resultWord (if hscan : good₂.Nonempty then _ else _)
    simp only [h1, h2, ↓reduceDIte, resultWord_inl, CodeAutomaton.resultWord_inl]

/-- The quotient implementation returns the exact same word as the literal flower implementation,
including its deterministic tie-breaking choices. -/
theorem solve_word_eq_suffix
    (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    resultWord (solve C k hk hne hwords hcode) =
      CodeAutomaton.resultWord (CodeAutomaton.solve C k hk hne hwords hcode) := by
  have hc := hwords (C.min' hne) (Finset.min'_mem C hne)
  rw [solve_def, CodeAutomaton.solve_def]
  dsimp only
  generalize_proofs
  generalize hmin : C.min' hne = chosen at *
  cases chosen with
  | nil => simp at hc
  | cons a tail =>
    let _ : Nonempty α := ⟨a⟩
    dsimp only
    by_cases hp : ((Finset.range k).filter (fun s => List.replicate (s + 1) a ∈ C)).Nonempty
    · simp only [hp, ↓reduceDIte]
      apply solveCycle_word_eq_suffix
    · simp only [hp, ↓reduceDIte, resultWord_inr, CodeAutomaton.resultWord_inr]

end Refinement

end FlowerAutomaton

end Papers.arxiv_2609_30817
