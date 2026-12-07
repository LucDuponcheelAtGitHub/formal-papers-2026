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

public import Papers.arxiv_2609_30817.CostPrefixMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Work Bounds for the Stored-Matrix Prefix Search (`arXiv:2609.30817v2`)

Explicit register-work budgets and end-to-end execution cost bounds for every stage of
`CostPrefix.searchW`, including matrix summation, forward suffix-table construction, table-backed
coefficient tests, and prefix extraction, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostPrefix.aggregateBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.aggregateBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.sumLettersW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.updateBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.updateBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.updateW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.advanceBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.advanceBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.advanceW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.lookupBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.lookupBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.comparisonBits`,
  `Papers.arxiv_2609_30817.CostPrefix.comparisonBits_def`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.storedCoefficient_cost`,
  `Papers.arxiv_2609_30817.CostPrefix.storedTable_cost`
* `Papers.arxiv_2609_30817.CostPrefix.run_append_one`,
  `Papers.arxiv_2609_30817.CostPrefix.extractionBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.extractionBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.storedExtraction_cost`
* `Papers.arxiv_2609_30817.CostPrefix.searchBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.searchBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.searchW_cost`

## Source correspondence

* `code-bounds-proof.tex` (work bounds for computing $z_j$,
  scanning coefficients, and extracting a deficient word in Section 3, `thm:algorithm`, and
  the formal verification appendix).
* `anc/proof/Proof/CostPrefixBounds.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostPrefix

open CostModel PrefixExtraction
open scoped BigOperators

/-- Work budget for materializing the sum of `d` stored `N × N` letter matrices bounded by
`V`. -/
def aggregateBudget (d N V : ℕ) : ℕ :=
  N * (N * (d * (4 + Nat.size d + 2 * Nat.size N + Nat.size V) +
    1 + d * (2 + 2 * Nat.size (d * V)) + 1) + 1)

/-- Definitional unfolding of `aggregateBudget`. -/
theorem aggregateBudget_def (d N V : ℕ) :
    aggregateBudget d N V =
      N * (N * (d * (4 + Nat.size d + 2 * Nat.size N + Nat.size V) +
        1 + d * (2 + 2 * Nat.size (d * V)) + 1) + 1) := rfl

/-- Work bound for `sumLettersW B` when every letter matrix entry is at most `V`. -/
theorem sumLettersW_cost {d N : ℕ} (B : LetterMatrices d N) (V : ℕ)
    (hB : ∀ a i j, lettersDenote B a i j ≤ V) :
    (sumLettersW B).cost ≤ aggregateBudget d N V := by
  rw [sumLettersW_def, aggregateBudget_def]
  apply tabulate_cost_le
  intro i
  apply tabulate_cost_le
  intro j
  let entries := tabulate d
    (fun a ↦ bind (getLetterW B a) (fun M ↦ getMatW M i j))
  have hc : entries.cost ≤ d * (4 + Nat.size d + 2 * Nat.size N + Nat.size V) := by
    apply (tabulate_cost_le d _ (3 + Nat.size d + 2 * Nat.size N + Nat.size V) _).trans
    · exact le_of_eq (by ring)
    · intro a
      have hm := getMatW_cost_le B[a.val] i j V (hB a i j)
      rw [bind_cost, getLetterW_def]
      dsimp only
      omega
  have hv : ∀ a ∈ entries.value.toList, a ≤ V := by
    intro a ha
    have hlist : entries.value.toList =
        List.ofFn (fun b ↦ lettersDenote B b i j) := by
      dsimp only [entries]
      rw [tabulate_def]
      simp [Vector.toList_ofFn, Function.comp_def, getLetterW_def, getMatW_value,
        lettersDenote_def]
    rw [hlist, List.mem_ofFn] at ha
    obtain ⟨b, rfl⟩ := ha
    exact hB b i j
  have hs := sumW_cost_le entries.value.toList V d hv (by simp)
  simp only [Vector.length_toList] at hs
  change entries.cost + (sumW entries.value.toList).cost ≤ _
  omega

/-- Work budget for one charged row-vector update `updateW`. -/
def updateBudget (d N V : ℕ) : ℕ := 1 + Nat.size d + vectorMulBudget N V

/-- Definitional unfolding of `updateBudget`. -/
theorem updateBudget_def (d N V : ℕ) :
    updateBudget d N V = 1 + Nat.size d + vectorMulBudget N V := rfl

/-- Work bound for `updateW B u a` when vector and matrix entries are at most `V`. -/
theorem updateW_cost {d N : ℕ} (B : LetterMatrices d N) (u : Vec N) (a : Fin d) (V : ℕ)
    (hu : ∀ i, vecDenote u i ≤ V) (hB : ∀ i j, lettersDenote B a i j ≤ V) :
    (updateW B u a).cost ≤ updateBudget d N V := by
  have hv := vecMulW_cost_le u B[a.val] V hu hB
  rw [updateW_def, bind_cost, getLetterW_def, updateBudget_def]
  dsimp only
  omega

/-- Work budget for one forward table step `advanceW`. -/
def advanceBudget (N V : ℕ) : ℕ := vectorMulBudget N V + (1 + Nat.size V) ^ 2 + 1

/-- Definitional unfolding of `advanceBudget`. -/
theorem advanceBudget_def (N V : ℕ) :
    advanceBudget N V = vectorMulBudget N V + (1 + Nat.size V) ^ 2 + 1 := rfl

/-- Work bound for `advanceW A d entry` when all operands are bounded by `V`. -/
theorem advanceW_cost {N : ℕ} (A : Mat N) (d : ℕ) (entry : Vec N × ℕ) (V : ℕ)
    (hA : ∀ i j, matDenote A i j ≤ V)
    (hv : ∀ i, vecDenote entry.1 i ≤ V) (ht : entry.2 ≤ V) (hd : d ≤ V) :
    (advanceW A d entry).cost ≤ advanceBudget N V := by
  have hc := mulVecW_cost_le A entry.1 V hA hv
  have hm := natMul_cost_le entry.2 d V ht hd
  rw [advanceW_def, advanceBudget_def]
  dsimp only
  omega

/-- Work budget for list table lookup up to index `bound`. -/
def lookupBudget (bound : ℕ) : ℕ := (bound + 1) * (1 + Nat.size bound)

/-- Definitional unfolding of `lookupBudget`. -/
theorem lookupBudget_def (bound : ℕ) :
    lookupBudget bound = (bound + 1) * (1 + Nat.size bound) := rfl

/-- Bit-size bound for comparing an inner product of length `N` and values `≤ V` with a
threshold `≤ V`. -/
def comparisonBits (N V : ℕ) : ℕ := Nat.size (N * V ^ 2) + Nat.size V

/-- Definitional unfolding of `comparisonBits`. -/
theorem comparisonBits_def (N V : ℕ) :
    comparisonBits N V = Nat.size (N * V ^ 2) + Nat.size V := rfl

/-- Work budget for one table-backed coefficient test. -/
def coefficientBudget (N V bound : ℕ) : ℕ :=
  lookupBudget bound + scalarBudget N V + 1 + 2 * comparisonBits N V

/-- Definitional unfolding of `coefficientBudget`. -/
theorem coefficientBudget_def (N V bound : ℕ) :
    coefficientBudget N V bound =
      lookupBudget bound + scalarBudget N V + 1 + 2 * comparisonBits N V := rfl

/-- Work bound for a single `coefficientTest` querying the stored suffix table at index
`n ≤ bound`. -/
theorem storedCoefficient_cost {d N : ℕ} (B : LetterMatrices d N) (y u : Vec N)
    (r bound V n : ℕ) (hn : n ≤ bound)
    (hu : ∀ i, vecDenote u i ≤ V)
    (hz : ∀ i, future (lettersDenote B) (vecDenote y) n i ≤ V)
    (ht : r * d ^ n ≤ V) :
    let stored := tableW (advanceW (sumLettersW B).value d) bound (y, r)
    (coefficientTest (lookupW (y, r) stored.value) scalarW u n).cost ≤
      coefficientBudget N V bound := by
  dsimp only
  let stored := tableW (advanceW (sumLettersW B).value d) bound (y, r)
  let lookup := lookupW (y, r) stored.value
  have he := storedTable_entry B y r bound n hn
  change vecDenote (lookup n).value.1 = _ ∧ (lookup n).value.2 = _ at he
  have hv : ∀ i, vecDenote (lookup n).value.1 i ≤ V := by
    intro i
    rw [he.1]
    exact hz i
  rw [coefficientBudget_def]
  apply coefficientTest_cost lookup scalarW u n (lookupBudget bound) (scalarBudget N V)
    (comparisonBits N V)
  · exact (lookupW_cost (y, r) stored.value n).trans (by
      rw [lookupBudget_def]
      exact Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.size_le_size hn) 1))
  · exact scalarW_cost_le u (lookup n).value.1 V hu hv
  · have hb := dotWith_value_bound N V (getVecW u) (getVecW (lookup n).value.1) hu hv
    rw [← scalarW_def] at hb
    rw [comparisonBits_def]
    exact (Nat.size_le_size hb).trans (by omega)
  · rw [he.2, comparisonBits_def]
    exact (Nat.size_le_size ht).trans (by omega)

/-- Work bound for constructing the entire forward suffix-vector and threshold table of length
`bound + 1`. -/
theorem storedTable_cost {d N : ℕ} (B : LetterMatrices d N) (y : Vec N) (r bound V : ℕ)
    (hA : ∀ i j, (∑ a, lettersDenote B a) i j ≤ V)
    (hz : ∀ j ≤ bound, ∀ i, future (lettersDenote B) (vecDenote y) j i ≤ V)
    (ht : ∀ j ≤ bound, r * d ^ j ≤ V) (hd : d ≤ V) :
    (tableW (advanceW (sumLettersW B).value d) bound (y, r)).cost ≤
      bound * (advanceBudget N V + 1) + 1 := by
  let Inv := fun n (e : Vec N × ℕ) ↦ ∃ j, j + n = bound ∧
    vecDenote e.1 = future (lettersDenote B) (vecDenote y) j ∧ e.2 = r * d ^ j
  apply tableW_cost (advanceW (sumLettersW B).value d) Inv (advanceBudget N V)
  · intro n e he
    obtain ⟨j, hj, hv, hth⟩ := he
    refine ⟨j + 1, by omega, ?_, ?_⟩
    · rw [advanceW_def]
      dsimp only
      rw [mulVecW_value, sumLettersW_value, hv, future_succ]
    · rw [advanceW_def]
      dsimp only
      rw [natMul_value, hth, pow_succ, Nat.mul_assoc]
  · intro n e he
    obtain ⟨j, hj, hv, hth⟩ := he
    apply advanceW_cost _ d e V
    · simpa only [sumLettersW_value] using hA
    · intro i
      rw [hv]
      exact hz j (by omega) i
    · rw [hth]
      exact ht j (by omega)
    · exact hd
  · exact ⟨0, by omega, rfl, by simp⟩

/-- Appending one letter `a` to word `p` applies one `PrefixExtraction.step`. -/
theorem run_append_one {α ι : Type*} [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x : ι → ℕ) (p : List α) (a : α) :
    run B x (p ++ [a]) = step B (run B x p) a := by
  induction p generalizing x with
  | nil => simp only [List.nil_append, run_cons, run_nil]
  | cons b p ih =>
    rw [List.cons_append, run_cons, run_cons]
    exact ih (step B x b)

/-- Per-step work budget for table-backed prefix extraction over `d` letters. -/
def extractionBudget (d N V bound : ℕ) : ℕ :=
  d * (updateBudget d N V + coefficientBudget N V bound + 1) + updateBudget d N V + 1

/-- Definitional unfolding of `extractionBudget`. -/
theorem extractionBudget_def (d N V bound : ℕ) :
    extractionBudget d N V bound =
      d * (updateBudget d N V + coefficientBudget N V bound + 1) + updateBudget d N V + 1 := rfl

/-- Work bound for the prefix-extraction phase `extractW` against the stored suffix table. -/
theorem storedExtraction_cost {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N)
    (r bound V n : ℕ) (hn : n ≤ bound)
    (hB : ∀ a i j, lettersDenote B a i j ≤ V)
    (hu : ∀ p : List (Fin d), p.length ≤ bound → ∀ i,
      run (lettersDenote B) (vecDenote x) p i ≤ V)
    (hz : ∀ j ≤ bound, ∀ i, future (lettersDenote B) (vecDenote y) j i ≤ V)
    (ht : ∀ j ≤ bound, r * d ^ j ≤ V) :
    let stored := tableW (advanceW (sumLettersW B).value d) bound (y, r)
    let lookup := lookupW (y, r) stored.value
    (extractW (List.finRange d) (letterTest lookup scalarW (updateW B))
      (updateW B) n x).cost ≤ n * extractionBudget d N V bound := by
  dsimp only
  let stored := tableW (advanceW (sumLettersW B).value d) bound (y, r)
  let lookup := lookupW (y, r) stored.value
  let Inv := fun n (u : Vec N) ↦ ∃ p : List (Fin d), p.length + n ≤ bound ∧
    vecDenote u = run (lettersDenote B) (vecDenote x) p
  have hclosed : ∀ j u a, Inv (j + 1) u → a ∈ List.finRange d →
      Inv j (updateW B u a).value := by
    intro j u a he _
    obtain ⟨p, hp, hv⟩ := he
    refine ⟨p ++ [a], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [updateW_value, run_append_one, hv]
  have htest : ∀ j u a, Inv (j + 1) u → a ∈ List.finRange d →
      (letterTest lookup scalarW (updateW B) j u a).cost ≤
        updateBudget d N V + coefficientBudget N V bound := by
    intro j u a he _
    obtain ⟨p, hp, hv⟩ := he
    apply letterTest_cost
    · apply updateW_cost B u a V
      · intro i
        rw [hv]
        exact hu p (by omega) i
      · exact hB a
    · apply storedCoefficient_cost B y (updateW B u a).value r bound V j (by omega)
      · intro i
        rw [updateW_value, hv, ← run_append_one]
        exact hu (p ++ [a]) (by simp only [List.length_append, List.length_singleton]; omega) i
      · exact hz j (by omega)
      · exact ht j (by omega)
  have hup : ∀ j u a, Inv (j + 1) u → a ∈ List.finRange d →
      (updateW B u a).cost ≤ updateBudget d N V := by
    intro j u a he _
    obtain ⟨p, hp, hv⟩ := he
    apply updateW_cost B u a V
    · intro i
      rw [hv]
      exact hu p (by omega) i
    · exact hB a
  have hh := extractW_cost (List.finRange d) (letterTest lookup scalarW (updateW B))
    (updateW B) Inv (updateBudget d N V + coefficientBudget N V bound)
    (updateBudget d N V) hclosed htest hup n x
    ⟨[], by simpa only [List.length_nil, Nat.zero_add] using hn, (run_nil _ _).symm⟩
  rw [extractionBudget_def]
  simpa only [List.length_finRange] using hh

/-- Total work budget for the complete stored-matrix prefix search `searchW`. -/
def searchBudget (d N V bound : ℕ) : ℕ :=
  aggregateBudget d N V + bound * (advanceBudget N V + 1) + 1 +
    rangeBudget bound + bound * (coefficientBudget N V bound + 1) +
    rangeBudget d + bound * extractionBudget d N V bound + 1

/-- Definitional unfolding of `searchBudget`. -/
theorem searchBudget_def (d N V bound : ℕ) :
    searchBudget d N V bound =
      aggregateBudget d N V + bound * (advanceBudget N V + 1) + 1 +
        rangeBudget bound + bound * (coefficientBudget N V bound + 1) +
        rangeBudget d + bound * extractionBudget d N V bound + 1 := rfl

/-- Execution cost bound for `searchW B x y r bound` under uniform value bound `V`. -/
theorem searchW_cost {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N) (r bound V : ℕ)
    (hB : ∀ a i j, lettersDenote B a i j ≤ V)
    (hA : ∀ i j, (∑ a, lettersDenote B a) i j ≤ V)
    (hu : ∀ p : List (Fin d), p.length ≤ bound → ∀ i,
      run (lettersDenote B) (vecDenote x) p i ≤ V)
    (hz : ∀ j ≤ bound, ∀ i, future (lettersDenote B) (vecDenote y) j i ≤ V)
    (ht : ∀ j ≤ bound, r * d ^ j ≤ V) (hd : d ≤ V) :
    (searchW B x y r bound).cost ≤ searchBudget d N V bound := by
  let aggregate := sumLettersW B
  let stored := tableW (advanceW aggregate.value d) bound (y, r)
  let lookup := lookupW (y, r) stored.value
  let test := coefficientTest lookup scalarW x
  have hag : aggregate.cost ≤ aggregateBudget d N V := sumLettersW_cost B V hB
  have hst : stored.cost ≤ bound * (advanceBudget N V + 1) + 1 :=
    storedTable_cost B y r bound V hA hz ht hd
  have hsc : (coefficientScan test bound).cost ≤
      rangeBudget bound + bound * (coefficientBudget N V bound + 1) := by
    apply coefficientScan_cost
    intro n hn
    apply storedCoefficient_cost B y x r bound V n (by omega)
    · exact hu [] (by simp)
    · exact hz n (by omega)
    · exact ht n (by omega)
  cases hs : (coefficientScan test bound).value with
  | none =>
    simp only [test, lookup, stored, aggregate] at hs
    rw [searchW_def]
    dsimp only
    simp only [hs]
    change aggregate.cost + stored.cost + (coefficientScan test bound).cost + 1 ≤ _
    rw [searchBudget_def]
    omega
  | some n =>
    have hn := (coefficientScan_some test bound n hs).1
    have he := storedExtraction_cost B x y r bound V n (by omega) hB hu hz ht
    change (extractW (List.finRange d) (letterTest lookup scalarW (updateW B))
      (updateW B) n x).cost ≤ n * extractionBudget d N V bound at he
    have hnb : n * extractionBudget d N V bound ≤ bound * extractionBudget d N V bound :=
      Nat.mul_le_mul_right _ (by omega)
    have halpha : (finRangeW d).cost ≤ rangeBudget d :=
      (finRangeW_cost d).trans (by rw [rangeBudget_def]; omega)
    simp only [test, lookup, stored, aggregate] at hs
    rw [searchW_def]
    dsimp only
    simp only [hs, finRangeW_value]
    change aggregate.cost + stored.cost + (coefficientScan test bound).cost +
      (finRangeW d).cost +
      (extractW (List.finRange d) (letterTest lookup scalarW (updateW B))
        (updateW B) n x).cost + 1 ≤ _
    rw [searchBudget_def]
    omega

end CostPrefix

end Papers.arxiv_2609_30817
