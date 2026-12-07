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

public import Papers.arxiv_2609_30817.CostPrefixBounds
public import Papers.arxiv_2609_30817.AlgorithmBounds
import Mathlib.Tactic.Ring

/-!
# Polynomial Register-Work Bounds for Prefix Search (`arXiv:2609.30817v2`)

Explicit polynomial upper bounds (free of exponential value caps) for every stage of
`CostPrefix.searchW`, together with the binary bit-width bound `valueCap_bits` and the
unambiguous stored-matrix polynomial bound `searchW_polynomial`, verified in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostPrefix.aggregatePolynomial`,
  `Papers.arxiv_2609_30817.CostPrefix.aggregatePolynomial_def`,
  `Papers.arxiv_2609_30817.CostPrefix.aggregateBudget_polynomial`
* `Papers.arxiv_2609_30817.CostPrefix.updatePolynomial`,
  `Papers.arxiv_2609_30817.CostPrefix.updatePolynomial_def`,
  `Papers.arxiv_2609_30817.CostPrefix.updateBudget_polynomial`
* `Papers.arxiv_2609_30817.CostPrefix.advancePolynomial`,
  `Papers.arxiv_2609_30817.CostPrefix.advancePolynomial_def`,
  `Papers.arxiv_2609_30817.CostPrefix.advanceBudget_polynomial`
* `Papers.arxiv_2609_30817.CostPrefix.coefficientPolynomial`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientPolynomial_def`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientBudget_polynomial`
* `Papers.arxiv_2609_30817.CostPrefix.extractionPolynomial`,
  `Papers.arxiv_2609_30817.CostPrefix.extractionPolynomial_def`,
  `Papers.arxiv_2609_30817.CostPrefix.extractionBudget_polynomial`
* `Papers.arxiv_2609_30817.CostPrefix.searchPolynomial`,
  `Papers.arxiv_2609_30817.CostPrefix.searchPolynomial_def`,
  `Papers.arxiv_2609_30817.CostPrefix.searchBudget_polynomial`
* `Papers.arxiv_2609_30817.CostPrefix.valueCap`,
  `Papers.arxiv_2609_30817.CostPrefix.valueCap_def`,
  `Papers.arxiv_2609_30817.CostPrefix.valueBits`,
  `Papers.arxiv_2609_30817.CostPrefix.valueBits_def`,
  `Papers.arxiv_2609_30817.CostPrefix.valueCap_bits`,
  `Papers.arxiv_2609_30817.CostPrefix.power_le_valueCap`,
  `Papers.arxiv_2609_30817.CostPrefix.base_le_valueCap`,
  `Papers.arxiv_2609_30817.CostPrefix.searchW_polynomial`

## Source correspondence

* `code-bounds-proof.tex` (,
  , `\eqref{eq:bits}`, and the formal verification appendix).
* `anc/proof/Proof/CostPrefixPolynomial.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostPrefix

open CostModel PrefixExtraction
open scoped BigOperators

/-- Polynomial register-work bound for materializing the sum of `d` stored `N × N` letter
matrices with `b`-bit entries. -/
def aggregatePolynomial (d N b : ℕ) : ℕ :=
  N * (N * (d * (4 + d + 2 * N + b) + 1 + d * (4 + 2 * d + 2 * b) + 1) + 1)

/-- Definitional unfolding of `aggregatePolynomial`. -/
theorem aggregatePolynomial_def (d N b : ℕ) :
    aggregatePolynomial d N b =
      N * (N * (d * (4 + d + 2 * N + b) + 1 + d * (4 + 2 * d + 2 * b) + 1) + 1) := rfl

/-- Polynomial register-work bound for one row-vector update `updateW`. -/
def updatePolynomial (d N b : ℕ) : ℕ :=
  1 + d + vectorMulPolynomial N b

/-- Definitional unfolding of `updatePolynomial`. -/
theorem updatePolynomial_def (d N b : ℕ) :
    updatePolynomial d N b = 1 + d + vectorMulPolynomial N b := rfl

/-- Polynomial register-work bound for one forward table step `advanceW`. -/
def advancePolynomial (N b : ℕ) : ℕ :=
  vectorMulPolynomial N b + (1 + b) ^ 2 + 1

/-- Definitional unfolding of `advancePolynomial`. -/
theorem advancePolynomial_def (N b : ℕ) :
    advancePolynomial N b = vectorMulPolynomial N b + (1 + b) ^ 2 + 1 := rfl

/-- Polynomial register-work bound for one table-backed coefficient test. -/
def coefficientPolynomial (N b bound : ℕ) : ℕ :=
  (bound + 1) ^ 2 + scalarPolynomial N b + 1 + 2 * (N + 3 * b + 1)

/-- Definitional unfolding of `coefficientPolynomial`. -/
theorem coefficientPolynomial_def (N b bound : ℕ) :
    coefficientPolynomial N b bound =
      (bound + 1) ^ 2 + scalarPolynomial N b + 1 + 2 * (N + 3 * b + 1) := rfl

/-- Polynomial per-step register-work bound for table-backed prefix extraction. -/
def extractionPolynomial (d N b bound : ℕ) : ℕ :=
  d * (updatePolynomial d N b + coefficientPolynomial N b bound + 1) +
    updatePolynomial d N b + 1

/-- Definitional unfolding of `extractionPolynomial`. -/
theorem extractionPolynomial_def (d N b bound : ℕ) :
    extractionPolynomial d N b bound =
      d * (updatePolynomial d N b + coefficientPolynomial N b bound + 1) +
        updatePolynomial d N b + 1 := rfl

/-- Polynomial total register-work bound for `searchW`. -/
def searchPolynomial (d N b bound : ℕ) : ℕ :=
  aggregatePolynomial d N b + bound * (advancePolynomial N b + 1) + 1 +
    rangeBudget bound + bound * (coefficientPolynomial N b bound + 1) +
    rangeBudget d + bound * extractionPolynomial d N b bound + 1

/-- Definitional unfolding of `searchPolynomial`. -/
theorem searchPolynomial_def (d N b bound : ℕ) :
    searchPolynomial d N b bound =
      aggregatePolynomial d N b + bound * (advancePolynomial N b + 1) + 1 +
        rangeBudget bound + bound * (coefficientPolynomial N b bound + 1) +
        rangeBudget d + bound * extractionPolynomial d N b bound + 1 := rfl

/-- `aggregateBudget d N V` is bounded by `aggregatePolynomial d N b` when `Nat.size V ≤ b`. -/
theorem aggregateBudget_polynomial (d N V b : ℕ) (hb : Nat.size V ≤ b) :
    aggregateBudget d N V ≤ aggregatePolynomial d N b := by
  have hd := size_le_self d
  have hN := size_le_self N
  have hp := size_mul_pow_le d V 1
  simp only [pow_one, Nat.one_mul] at hp
  have hp' : 2 + 2 * Nat.size (d * V) ≤ 4 + 2 * d + 2 * b := by omega
  rw [aggregateBudget_def, aggregatePolynomial_def]
  gcongr

/-- `updateBudget d N V` is bounded by `updatePolynomial d N b` when `Nat.size V ≤ b`. -/
theorem updateBudget_polynomial (d N V b : ℕ) (hb : Nat.size V ≤ b) :
    updateBudget d N V ≤ updatePolynomial d N b := by
  have hm := vectorMulBudget_polynomial N V b hb
  have hd := size_le_self d
  rw [updateBudget_def, updatePolynomial_def]
  omega

/-- `advanceBudget N V` is bounded by `advancePolynomial N b` when `Nat.size V ≤ b`. -/
theorem advanceBudget_polynomial (N V b : ℕ) (hb : Nat.size V ≤ b) :
    advanceBudget N V ≤ advancePolynomial N b := by
  have hm := vectorMulBudget_polynomial N V b hb
  have hp := Nat.pow_le_pow_left (Nat.add_le_add_left hb 1) 2
  rw [advanceBudget_def, advancePolynomial_def]
  omega

/-- `coefficientBudget N V bound` is bounded by `coefficientPolynomial N b bound` when
`Nat.size V ≤ b`. -/
theorem coefficientBudget_polynomial (N V b bound : ℕ) (hb : Nat.size V ≤ b) :
    coefficientBudget N V bound ≤ coefficientPolynomial N b bound := by
  have hm := scalarBudget_polynomial N V b hb
  have hs := size_mul_pow_le N V 2
  have hN := size_le_self N
  have hbnd := size_le_self bound
  have hl : lookupBudget bound ≤ (bound + 1) ^ 2 := by
    rw [lookupBudget_def]
    calc
      (bound + 1) * (1 + Nat.size bound) ≤ (bound + 1) * (bound + 1) :=
        Nat.mul_le_mul_left (bound + 1) (by omega)
      _ = _ := by ring
  have hc : comparisonBits N V ≤ N + 3 * b + 1 := by
    rw [comparisonBits_def]
    omega
  rw [coefficientBudget_def, coefficientPolynomial_def]
  omega

/-- `extractionBudget d N V bound` is bounded by `extractionPolynomial d N b bound` when
`Nat.size V ≤ b`. -/
theorem extractionBudget_polynomial (d N V b bound : ℕ) (hb : Nat.size V ≤ b) :
    extractionBudget d N V bound ≤ extractionPolynomial d N b bound := by
  have hu := updateBudget_polynomial d N V b hb
  have hc := coefficientBudget_polynomial N V b bound hb
  rw [extractionBudget_def, extractionPolynomial_def]
  gcongr

/-- `searchBudget d N V bound` is bounded by `searchPolynomial d N b bound` when
`Nat.size V ≤ b`. -/
theorem searchBudget_polynomial (d N V b bound : ℕ) (hb : Nat.size V ≤ b) :
    searchBudget d N V bound ≤ searchPolynomial d N b bound := by
  have ha := aggregateBudget_polynomial d N V b hb
  have hf := advanceBudget_polynomial N V b hb
  have hc := coefficientBudget_polynomial N V b bound hb
  have he := extractionBudget_polynomial d N V b bound hb
  rw [searchBudget_def, searchPolynomial_def]
  gcongr

/-- Common uniform value cap for all operands in `searchW`; the cap itself can grow
exponentially in `bound`, while its binary bit length is bounded polynomially by `valueBits`. -/
def valueCap (d N r bound : ℕ) : ℕ :=
  (d * N + d + 1) ^ bound * (N * r + d + r + 1)

/-- Definitional unfolding of `valueCap`. -/
theorem valueCap_def (d N r bound : ℕ) :
    valueCap d N r bound = (d * N + d + 1) ^ bound * (N * r + d + r + 1) := rfl

/-- Polynomial bit-length upper bound for `valueCap d N r bound`. -/
def valueBits (d N r bound : ℕ) : ℕ :=
  bound * (d * N + d + 1) + (N * r + d + r + 1) + 1

/-- Definitional unfolding of `valueBits`. -/
theorem valueBits_def (d N r bound : ℕ) :
    valueBits d N r bound = bound * (d * N + d + 1) + (N * r + d + r + 1) + 1 := rfl

/-- Binary bit size of `valueCap d N r bound` is bounded by `valueBits d N r bound`. -/
theorem valueCap_bits (d N r bound : ℕ) :
    Nat.size (valueCap d N r bound) ≤ valueBits d N r bound := by
  have hh := AlgorithmBounds.power_value_bit_bound
    (valueCap d N r bound) (d * N + d + 1) (N * r + d + r + 1) bound
    (by rw [valueCap_def])
  have hb := size_le_self (d * N + d + 1)
  have hf := size_le_self (N * r + d + r + 1)
  rw [valueBits_def]
  exact hh.trans (by gcongr)

/-- Monomial value bound `c ^ j * v ≤ valueCap d N r bound` when `c ≤ d * N + d + 1`,
`v ≤ N * r + d + r + 1`, and `j ≤ bound`. -/
theorem power_le_valueCap (d N r bound c v j : ℕ)
    (hc : c ≤ d * N + d + 1) (hv : v ≤ N * r + d + r + 1) (hj : j ≤ bound) :
    c ^ j * v ≤ valueCap d N r bound := by
  have hp := (Nat.pow_le_pow_left hc j).trans
    (Nat.pow_le_pow_right (by omega : 0 < d * N + d + 1) hj)
  rw [valueCap_def]
  exact Nat.mul_le_mul hp hv

/-- Base value bound `v ≤ valueCap d N r bound` when `v ≤ N * r + d + r + 1`. -/
theorem base_le_valueCap (d N r bound v : ℕ) (hv : v ≤ N * r + d + r + 1) :
    v ≤ valueCap d N r bound := by
  simpa using power_le_valueCap d N r bound 1 v 0 (by omega) hv (by omega)

/-- The measured stored-array search has a polynomial bit-work bound under the unambiguity
condition used by the code application. All storage, matrix operations, threshold arithmetic,
coefficient tests, table lookups, and prefix tests in `searchW` are included. -/
theorem searchW_polynomial {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N) (r bound : ℕ)
    (hbinary : ∀ w i j, wordMatrix (lettersDenote B) w i j ≤ 1)
    (hx : ∀ i, vecDenote x i ≤ r) (hy : ∀ i, vecDenote y i ≤ r) :
    (searchW B x y r bound).cost ≤
      searchPolynomial d N (valueBits d N r bound) bound := by
  let V := valueCap d N r bound
  have hletter : ∀ a i j, lettersDenote B a i j ≤ 1 := by
    intro a i j
    simpa [wordMatrix_cons, wordMatrix_nil] using hbinary [a] i j
  apply (searchW_cost B x y r bound V ?_ ?_ ?_ ?_ ?_ ?_).trans
    (searchBudget_polynomial d N V (valueBits d N r bound) bound (valueCap_bits d N r bound))
  · intro a i j
    exact (hletter a i j).trans (base_le_valueCap d N r bound 1 (by omega))
  · intro i j
    calc
      (∑ a, lettersDenote B a) i j = ∑ a, lettersDenote B a i j :=
        Matrix.sum_apply i j Finset.univ (lettersDenote B)
      _ ≤ ∑ _a : Fin d, 1 := Finset.sum_le_sum (fun a _ ↦ hletter a i j)
      _ = d := by simp
      _ ≤ V := base_le_valueCap d N r bound d (by omega)
  · intro p _hp i
    have hh := AlgorithmBounds.row_bound (lettersDenote B) (vecDenote x) r hx hbinary p i
    simp only [Fintype.card_fin] at hh
    exact hh.trans (base_le_valueCap d N r bound (N * r) (by omega))
  · intro j hj i
    have hh := AlgorithmBounds.future_entry_bound (lettersDenote B) (vecDenote y) r
      hletter hy j i
    simp only [Fintype.card_fin] at hh
    exact hh.trans (power_le_valueCap d N r bound (d * N) r j (by omega) (by omega) hj)
  · intro j hj
    simpa only [Nat.mul_comm r] using
      power_le_valueCap d N r bound d r j (by omega) (by omega) hj
  · exact base_le_valueCap d N r bound d (by omega)

end CostPrefix

end Papers.arxiv_2609_30817
