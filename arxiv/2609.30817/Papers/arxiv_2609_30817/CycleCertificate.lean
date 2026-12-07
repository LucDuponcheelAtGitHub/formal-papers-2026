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

public import Papers.arxiv_2609_30817.QuadraticBound

/-!
# Cycle-Branch Witness Certificate (`arXiv:2609.30817v2`)

A standalone certificate theorem for any implementation of the pure-power cycle branch: any short
word `v` (`|v| < 2 * k`) and rotation sequence `is` (`|is| < r + 1`) whose rotated compressed
product vanishes yields an uncompletable padded word of length at most `4 * k ^ 2 - 3 * k`, verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.cycle_certificate`

## Source correspondence

* `code-bounds-proof.tex` (cycle-branch padding and length-bound
  verification in Subsection , `\eqref{eq:killed-product}`,
  `\eqref{eq:output-word}`, and `\eqref{eq:length-count}`).
* `anc/proof/Proof/CycleCertificate.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators
open Target

/-- Any short word `v` and rotation sequence `is` whose rotated compressed product vanishes
yields an uncompletable padded word of length at most `4 * k ^ 2 - 3 * k`. -/
theorem cycle_certificate {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (v : List α) (hv : v.length < 2 * k) (is : List (Fin (r + 1)))
    (his : is.length < r + 1)
    (hkill : rotatedProduct (compressed C a k r hpow v)
      (fun i : Fin (r + 1) => compressed C a k r hpow (List.replicate (k - 1 + i.val) a))
      (compressed C a k r hpow v) is = 0) :
    (paddedWord a (k - 1) v is).length ≤ 4 * k ^ 2 - 3 * k ∧
      ¬ Completable C (paddedWord a (k - 1) v is) := by
  have hzero : transition C (paddedWord a (k - 1) v is) = 0 := by
    rw [paddedWord_transition]
    apply padded_product_zero (cycleLeft C a k r hpow) (cycleRight C a k r hpow)
      (compressed C a k r hpow (List.replicate (k - 1) a)) (transition C v)
      (transition C (List.replicate (k - 1) a))
      (fun i : Fin (r + 1) => transition C (List.replicate (k - 1 + i.val) a))
      (fun i : Fin (r + 1) => compressed C a k r hpow (List.replicate (k - 1 + i.val) a))
      (compressed_padding C hcode a k r (k - 1) hk hpow hbound le_rfl)
      (fun i => compressed_padding C hcode a k r (k - 1 + i.val) hk hpow hbound (by omega)) is
    rw [← rotatedProduct_eq]
    exact hkill
  refine ⟨?_, (transition_zero_iff C hpos _).mp hzero⟩
  have hrk : r + 1 ≤ k := by simpa using hbound _ hpow
  have hq : is.length + 1 ≤ r + 1 := by omega
  have hrot : (is.map Fin.val).sum ≤ ((is.length + 1) - 1) * ((r + 1) - 1) := by
    simpa using rotation_sum_le r is
  rw [paddedWord_length]
  exact (parameterized_length_bound k (r + 1) (is.length + 1) v.length
    (is.map Fin.val).sum hq (by omega) hrot).trans (universal_length_bound k (r + 1) hk hrk)

end CodeAutomaton

end Papers.arxiv_2609_30817
