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

public import Papers.arxiv_2609_30817.AlgorithmBounds
public import Papers.arxiv_2609_30817.InputBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Numeric and Uniform Bit-Width Bounds (`arXiv:2609.30817v2`)

Global scalar value bounds (`prefix_scalar_bound`) and binary representation size bounds
(`prefix_scalar_bits`) for all tested prefix-extension coefficients under unambiguity, together
with the uniform polynomial bit width `uniformBitWidth L d = 4 * (L + d + 1) ^ 4`
(`uniform_bits`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.AlgorithmBounds.prefix_scalar_bound`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.prefix_scalar_bits`
* `Papers.arxiv_2609_30817.AlgorithmBounds.size_le_value`
* `Papers.arxiv_2609_30817.AlgorithmBounds.uniformBitWidth`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.uniformBitWidth_def`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.uniform_bits`

## Source correspondence

* `code-bounds-proof.tex` (,
  , `\eqref{eq:bits}`, and ).
* `anc/proof/Proof/GlobalNumericBounds.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace AlgorithmBounds

open scoped BigOperators
open PrefixExtraction

section ScalarPrefixBounds

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Global scalar value bound for every reachable prefix `p` and suffix length `n` under
unambiguity (`wordMatrix B w i j ≤ 1`). -/
theorem prefix_scalar_bound (B : α → Matrix ι ι ℕ) (x y : ι → ℕ)
    (X Y : ℕ) (hx : ∀ i, x i ≤ X) (hy : ∀ i, y i ≤ Y)
    (hbinary : ∀ w i j, wordMatrix B w i j ≤ 1) (p : List α) (n : ℕ) :
    scalar (run B x p) (future B y n) ≤
      (Fintype.card α * Fintype.card ι) ^ n * (Fintype.card ι ^ 2 * X * Y) := by
  have hletter : ∀ a i j, B a i j ≤ 1 := by
    intro a i j
    simpa [wordMatrix_cons, wordMatrix_nil] using hbinary [a] i j
  have hs := scalar_bound (run B x p) (future B y n)
    (Fintype.card ι * X) ((Fintype.card α * Fintype.card ι) ^ n * Y)
    (fun i => row_bound B x X hx hbinary p i)
    (fun i => future_entry_bound B y Y hletter hy n i)
  convert hs using 1
  ring

/-- Binary bit-length bound for `scalar (run B x p) (future B y n)` under unambiguity. -/
theorem prefix_scalar_bits (B : α → Matrix ι ι ℕ) (x y : ι → ℕ)
    (X Y : ℕ) (hx : ∀ i, x i ≤ X) (hy : ∀ i, y i ≤ Y)
    (hbinary : ∀ w i j, wordMatrix B w i j ≤ 1) (p : List α) (n : ℕ) :
    Nat.size (scalar (run B x p) (future B y n)) ≤
      n * Nat.size (Fintype.card α * Fintype.card ι) +
        Nat.size (Fintype.card ι ^ 2 * X * Y) + 1 :=
  power_value_bit_bound _ _ _ _ (prefix_scalar_bound B x y X Y hx hy hbinary p n)

end ScalarPrefixBounds

section UniformBitWidth

/-- Binary representation length `Nat.size v` never exceeds `v` itself. -/
theorem size_le_value (v : ℕ) : Nat.size v ≤ v :=
  Nat.size_le.mpr v.lt_two_pow_self

/-- Uniform polynomial register bit width `4 * (L + d + 1) ^ 4` covering all arithmetic operands
in terms of total codeword length `L` and alphabet size `d`. -/
def uniformBitWidth (L d : ℕ) : ℕ := 4 * (L + d + 1) ^ 4

/-- Definitional unfolding of `uniformBitWidth`. -/
theorem uniformBitWidth_def (L d : ℕ) :
    uniformBitWidth L d = 4 * (L + d + 1) ^ 4 := rfl

/-- Any intermediate natural number bounded by `(d * N) ^ n * (N ^ 2 * r * r)` with `N, r ≤ L`
and `n ≤ 2 * L` has binary size at most `uniformBitWidth L d`. -/
theorem uniform_bits (v N r n L d : ℕ)
    (hN : N ≤ L) (hr : r ≤ L) (hn : n ≤ 2 * L)
    (hv : v ≤ (d * N) ^ n * (N ^ 2 * r * r)) :
    Nat.size v ≤ uniformBitWidth L d := by
  let U := L + d + 1
  have hL : L ≤ U := by dsimp [U]; omega
  have hd : d ≤ U := by dsimp [U]; omega
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hNU : N ≤ U := hN.trans hL
  have hrU : r ≤ U := hr.trans hL
  have hp3 : U ^ 3 ≤ U ^ 4 := by
    calc U ^ 3 ≤ U ^ 3 * U := Nat.le_mul_of_pos_right _ hU
      _ = U ^ 4 := by ring
  have hp4 : 1 ≤ U ^ 4 := one_le_pow₀ hU
  calc
    Nat.size v ≤ n * Nat.size (d * N) + Nat.size (N ^ 2 * r * r) + 1 :=
      power_value_bit_bound _ _ _ _ hv
    _ ≤ (2 * L) * (d * N) + N ^ 2 * r * r + 1 := by
      gcongr
      · exact size_le_value _
      · exact size_le_value _
    _ ≤ (2 * U) * (U * U) + U ^ 2 * U * U + 1 := by gcongr
    _ ≤ 4 * U ^ 4 := by nlinarith
    _ = uniformBitWidth L d := rfl

end UniformBitWidth

end AlgorithmBounds

end Papers.arxiv_2609_30817
