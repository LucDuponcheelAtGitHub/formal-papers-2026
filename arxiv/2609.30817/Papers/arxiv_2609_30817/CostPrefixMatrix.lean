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

public import Papers.arxiv_2609_30817.CostPrefix
public import Papers.arxiv_2609_30817.CostMatrix
import Mathlib.Tactic.Linarith

/-!
# Stored-Matrix Prefix Search Program (`arXiv:2609.30817v2`)

Stored-array implementation of the aggregate letter-matrix sum, forward suffix-vector and threshold
table construction, coefficient scan, and conditional-expectation prefix extraction over `Work`,
with functional refinement proved against `PrefixExtraction` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostPrefix.LetterMatrices`,
  `Papers.arxiv_2609_30817.CostPrefix.LetterMatrices_def`,
  `Papers.arxiv_2609_30817.CostPrefix.lettersDenote`,
  `Papers.arxiv_2609_30817.CostPrefix.lettersDenote_def`
* `Papers.arxiv_2609_30817.CostPrefix.getLetterW`,
  `Papers.arxiv_2609_30817.CostPrefix.getLetterW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.updateW`,
  `Papers.arxiv_2609_30817.CostPrefix.updateW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.updateW_value`
* `Papers.arxiv_2609_30817.CostPrefix.sumLettersW`,
  `Papers.arxiv_2609_30817.CostPrefix.sumLettersW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.sumLettersW_value`
* `Papers.arxiv_2609_30817.CostPrefix.advanceW`,
  `Papers.arxiv_2609_30817.CostPrefix.advanceW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.entryDenote`,
  `Papers.arxiv_2609_30817.CostPrefix.entryDenote_def`,
  `Papers.arxiv_2609_30817.CostPrefix.advanceW_value`
* `Papers.arxiv_2609_30817.CostPrefix.future_pair_iterate`,
  `Papers.arxiv_2609_30817.CostPrefix.storedTable_entry`
* `Papers.arxiv_2609_30817.CostPrefix.searchW`,
  `Papers.arxiv_2609_30817.CostPrefix.searchW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.searchW_correct`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:prefix-invariant}`, and the stored-array prefix search and table construction in
  Section 3, `thm:algorithm`, and the formal verification appendix).
* `anc/proof/Proof/CostPrefixMatrix.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostPrefix

open CostModel PrefixExtraction
open scoped BigOperators

/-- Stored array holding all `d` transition matrices of dimension `N × N`. -/
abbrev LetterMatrices (d N : ℕ) := Vector (Mat N) d

/-- Definitional unfolding of `LetterMatrices`. -/
theorem LetterMatrices_def (d N : ℕ) : LetterMatrices d N = Vector (Mat N) d := rfl

/-- Mathematical transition matrix denoted by letter `a` in `B`. -/
def lettersDenote {d N : ℕ} (B : LetterMatrices d N) (a : Fin d) :
    Matrix (Fin N) (Fin N) ℕ :=
  matDenote B[a.val]

/-- Definitional unfolding of `lettersDenote`. -/
theorem lettersDenote_def {d N : ℕ} (B : LetterMatrices d N) (a : Fin d) :
    lettersDenote B a = matDenote B[a.val] := rfl

/-- Charged outer-array read returning a reference to the stored matrix for letter `a`. -/
def getLetterW {d N : ℕ} (B : LetterMatrices d N) (a : Fin d) : Work (Mat N) :=
  ⟨B[a.val], 1 + Nat.size d⟩

/-- Definitional unfolding of `getLetterW`. -/
theorem getLetterW_def {d N : ℕ} (B : LetterMatrices d N) (a : Fin d) :
    getLetterW B a = ⟨B[a.val], 1 + Nat.size d⟩ := rfl

/-- Charged row-vector update reading the matrix for `a` and multiplying by `u`. -/
def updateW {d N : ℕ} (B : LetterMatrices d N) (u : Vec N) (a : Fin d) : Work (Vec N) :=
  bind (getLetterW B a) (vecMulW u)

/-- Definitional unfolding of `updateW`. -/
theorem updateW_def {d N : ℕ} (B : LetterMatrices d N) (u : Vec N) (a : Fin d) :
    updateW B u a = bind (getLetterW B a) (vecMulW u) := rfl

/-- Value denoted by `(updateW B u a).value` matches `PrefixExtraction.step`. -/
@[simp] theorem updateW_value {d N : ℕ} (B : LetterMatrices d N) (u : Vec N) (a : Fin d) :
    vecDenote (updateW B u a).value = step (lettersDenote B) (vecDenote u) a := by
  rw [updateW_def, bind_value, getLetterW_def]
  dsimp only
  rw [vecMulW_value, step_def, lettersDenote_def]

/-- Materialize the sum of the stored letter matrices, charging every entry read and addition. -/
def sumLettersW {d N : ℕ} (B : LetterMatrices d N) : Work (Mat N) :=
  tabulate N (fun i ↦ tabulate N (fun j ↦
    let entries := tabulate d (fun a ↦ bind (getLetterW B a) (fun M ↦ getMatW M i j))
    let total := sumW entries.value.toList
    ⟨total.value, entries.cost + total.cost⟩))

/-- Definitional unfolding of `sumLettersW`. -/
theorem sumLettersW_def {d N : ℕ} (B : LetterMatrices d N) :
    sumLettersW B =
      tabulate N (fun i ↦ tabulate N (fun j ↦
        let entries := tabulate d (fun a ↦ bind (getLetterW B a) (fun M ↦ getMatW M i j))
        let total := sumW entries.value.toList
        ⟨total.value, entries.cost + total.cost⟩)) := rfl

/-- Value denoted by `(sumLettersW B).value` is the sum of all letter matrices. -/
@[simp] theorem sumLettersW_value {d N : ℕ} (B : LetterMatrices d N) :
    matDenote (sumLettersW B).value = ∑ a, lettersDenote B a := by
  funext i j
  rw [matDenote_def, sumLettersW_def]
  simp only [tabulate_value, sumW_value]
  rw [tabulate_def]
  simp only [Vector.toList_map, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, bind_value, getLetterW_def, getMatW_value, lettersDenote_def,
    Matrix.sum_apply]

/-- One forward table step updating the suffix column vector and threshold `r * d ^ j`. -/
def advanceW {N : ℕ} (A : Mat N) (d : ℕ) (entry : Vec N × ℕ) : Work (Vec N × ℕ) :=
  let column := mulVecW A entry.1
  let threshold := natMul entry.2 d
  ⟨(column.value, threshold.value), column.cost + threshold.cost + 1⟩

/-- Definitional unfolding of `advanceW`. -/
theorem advanceW_def {N : ℕ} (A : Mat N) (d : ℕ) (entry : Vec N × ℕ) :
    advanceW A d entry =
      let column := mulVecW A entry.1
      let threshold := natMul entry.2 d
      ⟨(column.value, threshold.value), column.cost + threshold.cost + 1⟩ := rfl

/-- Mathematical pair `(vecDenote entry.1, entry.2)` represented by a table entry. -/
def entryDenote {N : ℕ} (entry : Vec N × ℕ) : (Fin N → ℕ) × ℕ :=
  (vecDenote entry.1, entry.2)

/-- Definitional unfolding of `entryDenote`. -/
theorem entryDenote_def {N : ℕ} (entry : Vec N × ℕ) :
    entryDenote entry = (vecDenote entry.1, entry.2) := rfl

/-- Denotation of `(advanceW A d entry).value`. -/
theorem advanceW_value {N : ℕ} (A : Mat N) (d : ℕ) (entry : Vec N × ℕ) :
    entryDenote (advanceW A d entry).value =
      (Matrix.mulVec (matDenote A) (entryDenote entry).1, (entryDenote entry).2 * d) := by
  rw [entryDenote_def, entryDenote_def, advanceW_def]
  dsimp only
  rw [mulVecW_value, natMul_value]

/-- Iterating the specification step `j` times produces `(future B y j, r * d ^ j)`. -/
theorem future_pair_iterate {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℕ)
    (y : Fin N → ℕ) (r j : ℕ) :
    ((fun entry : (Fin N → ℕ) × ℕ ↦
      (Matrix.mulVec (∑ a, B a) entry.1, entry.2 * d))^[j]) (y, r) =
      (future B y j, r * d ^ j) := by
  induction j with
  | zero => simp [future_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [future_succ, pow_succ, Nat.mul_assoc]

/-- Entry `j ≤ limit` of the forward table matches `future (lettersDenote B) (vecDenote y) j`
and threshold `r * d ^ j`. -/
theorem storedTable_entry {d N : ℕ} (B : LetterMatrices d N) (y : Vec N)
    (r limit j : ℕ) (hj : j ≤ limit) :
    let stored := tableW (advanceW (sumLettersW B).value d) limit (y, r)
    let entry := (lookupW (y, r) stored.value j).value
    vecDenote entry.1 = future (lettersDenote B) (vecDenote y) j ∧ entry.2 = r * d ^ j := by
  dsimp only
  rw [lookupW_value _ _ j (by rw [tableW_length]; omega)]
  have hh := tableW_get (advanceW (sumLettersW B).value d) entryDenote
    (fun entry : (Fin N → ℕ) × ℕ ↦
      (Matrix.mulVec (∑ a, lettersDenote B a) entry.1, entry.2 * d))
    (by
      intro s
      simpa only [sumLettersW_value] using advanceW_value (sumLettersW B).value d s)
    limit (y, r) j (by rw [tableW_length]; omega)
  rw [future_pair_iterate, entryDenote_def, entryDenote_def] at hh
  exact Prod.mk.inj hh

/-- End-to-end charged deficient-word search executing aggregate sum, forward table pass,
coefficient scan, and prefix extraction. -/
def searchW {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N) (r bound : ℕ) :
    Work (Option (List (Fin d))) :=
  let aggregate := sumLettersW B
  let stored := tableW (advanceW aggregate.value d) bound (y, r)
  let lookup := lookupW (y, r) stored.value
  let scan := coefficientScan (coefficientTest lookup scalarW x) bound
  match scan.value with
  | none => ⟨none, aggregate.cost + stored.cost + scan.cost + 1⟩
  | some n =>
    let alphabet := finRangeW d
    let extracted := extractW alphabet.value (letterTest lookup scalarW (updateW B))
      (updateW B) n x
    ⟨extracted.value,
      aggregate.cost + stored.cost + scan.cost + alphabet.cost + extracted.cost + 1⟩

/-- Definitional unfolding of `searchW`. -/
theorem searchW_def {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N) (r bound : ℕ) :
    searchW B x y r bound =
      let aggregate := sumLettersW B
      let stored := tableW (advanceW aggregate.value d) bound (y, r)
      let lookup := lookupW (y, r) stored.value
      let scan := coefficientScan (coefficientTest lookup scalarW x) bound
      match scan.value with
      | none => ⟨none, aggregate.cost + stored.cost + scan.cost + 1⟩
      | some n =>
        let alphabet := finRangeW d
        let extracted := extractW alphabet.value (letterTest lookup scalarW (updateW B))
          (updateW B) n x
        ⟨extracted.value,
          aggregate.cost + stored.cost + scan.cost + alphabet.cost + extracted.cost + 1⟩ := rfl

/-- Functional correctness of `searchW`: `none` certifies all prefix aggregates below `bound`
meet their thresholds, while `some w` witnesses a deficient word of length below `bound`. -/
theorem searchW_correct {d N : ℕ} (B : LetterMatrices d N)
    (x y : Vec N) (r bound : ℕ) :
    match (searchW B x y r bound).value with
    | none => ∀ n < bound,
        r * d ^ n ≤ scalar (vecDenote x) (future (lettersDenote B) (vecDenote y) n)
    | some w => w.length < bound ∧
        scalar (run (lettersDenote B) (vecDenote x) w) (vecDenote y) < r := by
  let aggregate := sumLettersW B
  let stored := tableW (advanceW aggregate.value d) bound (y, r)
  let lookup := lookupW (y, r) stored.value
  let test := coefficientTest lookup scalarW x
  have hl : ∀ n < bound, vecDenote (lookup n).value.1 =
      future (lettersDenote B) (vecDenote y) n ∧ (lookup n).value.2 = r * d ^ n := by
    intro n hn
    exact storedTable_entry B y r bound n (by omega)
  have hd : ∀ u z : Vec N, (scalarW u z).value = scalar (vecDenote u) (vecDenote z) := by
    intro u z
    rw [scalarW_value, scalar_def, dotProduct]
  have ht : ∀ n < bound, (test n).value = true ↔
      scalar (vecDenote x) (future (lettersDenote B) (vecDenote y) n) < r * d ^ n := by
    intro n hn
    simpa only [Fintype.card_fin] using coefficientTest_value (lettersDenote B)
      (vecDenote y) r bound vecDenote lookup (by simpa only [Fintype.card_fin] using hl)
      scalarW hd x n hn
  cases hs : (coefficientScan test bound).value with
  | none =>
    simp only [test, lookup, stored, aggregate] at hs
    rw [searchW_def]
    dsimp only
    simp only [hs]
    intro n hn
    have hf := (coefficientScan_none test bound).mp hs n hn
    have hh : ¬ scalar (vecDenote x) (future (lettersDenote B) (vecDenote y) n) < r * d ^ n := by
      intro hh
      have htrue := (ht n hn).mpr hh
      rw [hf] at htrue
      contradiction
    omega
  | some n =>
    obtain ⟨hn, hgood⟩ := coefficientScan_some test bound n hs
    have hp := (ht n hn).mp hgood
    have hletters := letterTest_value (lettersDenote B) (vecDenote y) r bound
      vecDenote lookup (by simpa only [Fintype.card_fin] using hl) scalarW hd
      (updateW B) (updateW_value B)
    obtain ⟨w, hw, hlen, hdef⟩ := extractW_correct_bounded (List.finRange d)
      (by intro a; simp) (lettersDenote B) (vecDenote y) r bound vecDenote
      (letterTest lookup scalarW (updateW B)) (by
        intro j hj u a
        exact hletters u j hj a) (updateW B) (updateW_value B) n (by omega) x
      (by simpa only [Fintype.card_fin] using hp)
    simp only [test, lookup, stored, aggregate] at hs hw
    rw [searchW_def]
    dsimp only
    simp only [hs, finRangeW_value, hw]
    exact ⟨by omega, hdef⟩

end CostPrefix

end Papers.arxiv_2609_30817
