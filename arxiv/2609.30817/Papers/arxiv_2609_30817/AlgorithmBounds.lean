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

public import Papers.arxiv_2609_30817.ExecutableSolver
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Scalar Value, Bit-Length, and Operation-Count Bounds (`arXiv:2609.30817v2`)

Value, binary representation (`Nat.size`), and operation-count bounds for the suffix-vector scan,
prefix extraction, row propagation, and rotation descent, together with instantiation on the
actual code suffix automaton (`code_future_bits`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.AlgorithmBounds.future_entry_bound`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.power_value_bit_bound`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.future_bit_bound`
* `Papers.arxiv_2609_30817.AlgorithmBounds.prefixTests`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.prefixTests_def`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.prefix_tests_bound`
* `Papers.arxiv_2609_30817.AlgorithmBounds.rotationTests`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.rotationTests_def`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.rotation_tests_bound`
* `Papers.arxiv_2609_30817.AlgorithmBounds.arithmeticBudget`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.arithmeticBudget_def`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.arithmeticBudget_polynomial`
* `Papers.arxiv_2609_30817.AlgorithmBounds.scalar_bound`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.row_bound`,
  `Papers.arxiv_2609_30817.AlgorithmBounds.code_future_bits`

## Source correspondence

* `code-bounds-proof.tex` (,
  , `\eqref{eq:bits}`, and the arithmetic-operation and candidate-test
  counts in Section ).
* `anc/proof/Proof/AlgorithmBounds.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace AlgorithmBounds

open scoped BigOperators
open PrefixExtraction

section BitBounds

/-- Entrywise exponential value bound on `future B y n` when each letter matrix has `0`/`1`
entries (`B a i j ≤ 1`). -/
theorem future_entry_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (Y : ℕ)
    (hB : ∀ a i j, B a i j ≤ 1) (hy : ∀ i, y i ≤ Y) (n : ℕ) (i : ι) :
    future B y n i ≤ (Fintype.card α * Fintype.card ι) ^ n * Y := by
  induction n generalizing i with
  | zero =>
    rw [future_zero]
    simpa using hy i
  | succ n ih =>
    rw [future_succ]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]
    calc
      (∑ j, (∑ a, B a i j) * future B y n j) ≤
          ∑ _j : ι, Fintype.card α * ((Fintype.card α * Fintype.card ι) ^ n * Y) := by
        apply Finset.sum_le_sum
        intro j _
        apply Nat.mul_le_mul _ (ih j)
        calc
          (∑ a, B a i j) ≤ ∑ _a : α, 1 := Finset.sum_le_sum (fun a _ => hB a i j)
          _ = Fintype.card α := by simp
      _ = (Fintype.card α * Fintype.card ι) ^ (n + 1) * Y := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ]
        ring

/-- Binary bit-length bound for any natural number bounded by `c ^ n * Y`. -/
theorem power_value_bit_bound (v c Y n : ℕ) (hv : v ≤ c ^ n * Y) :
    Nat.size v ≤ n * Nat.size c + Nat.size Y + 1 := by
  have hc : c ≤ 2 ^ Nat.size c := (Nat.lt_size_self c).le
  have hy : Y ≤ 2 ^ Nat.size Y := (Nat.lt_size_self Y).le
  have hp : c ^ n * Y ≤ 2 ^ (n * Nat.size c + Nat.size Y) := by
    calc
      c ^ n * Y ≤ (2 ^ Nat.size c) ^ n * 2 ^ Nat.size Y :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hc n) hy
      _ = 2 ^ (n * Nat.size c + Nat.size Y) := by
        rw [← pow_mul, ← pow_add, Nat.mul_comm (Nat.size c) n]
  exact (Nat.size_le_size (hv.trans hp)).trans (by rw [Nat.size_pow])

/-- Polynomial bit-length bound for entries of `future B y n` under binary letter transitions. -/
theorem future_bit_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (Y : ℕ)
    (hB : ∀ a i j, B a i j ≤ 1) (hy : ∀ i, y i ≤ Y) (n : ℕ) (i : ι) :
    Nat.size (future B y n i) ≤
      n * Nat.size (Fintype.card α * Fintype.card ι) + Nat.size Y + 1 :=
  power_value_bit_bound _ _ _ _ (future_entry_bound B y Y hB hy n i)

end BitBounds

section CandidateCounts

/-- Candidate-letter test count `v.length * d` for prefix extraction over an alphabet of size
`d`. -/
def prefixTests {α : Type*} (d : ℕ) (v : List α) : ℕ := v.length * d

/-- Definitional unfolding of `prefixTests`. -/
theorem prefixTests_def {α : Type*} (d : ℕ) (v : List α) :
    prefixTests d v = v.length * d := rfl

/-- Any extracted prefix shorter than `2 * k` requires at most `(2 * k - 1) * d` letter tests.
-/
theorem prefix_tests_bound {α : Type*} (d k : ℕ) (v : List α) (hv : v.length < 2 * k) :
    prefixTests d v ≤ (2 * k - 1) * d := by
  rw [prefixTests_def]
  exact Nat.mul_le_mul_right d (by omega)

/-- Candidate-rotation test count `is.length * r` for `is` emitted over `r` cycle rotations. -/
def rotationTests {ι : Type*} (r : ℕ) (is : List ι) : ℕ := is.length * r

/-- Definitional unfolding of `rotationTests`. -/
theorem rotationTests_def {ι : Type*} (r : ℕ) (is : List ι) :
    rotationTests r is = is.length * r := rfl

/-- Rotation descent performs at most `(Fintype.card ι - 1) * Fintype.card ι` rotation tests. -/
theorem rotation_tests_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι) :
    rotationTests (Fintype.card ι) (CachedDescent.rotations T R hR hT T) ≤
      (Fintype.card ι - 1) * Fintype.card ι := by
  rw [rotationTests_def]
  have hlen := CachedDescent.rotations_length_lt_card T R hR hT
  exact Nat.mul_le_mul_right _ (by omega)

/-- Dense scalar-arithmetic operation budget parameterized by state count `N`, alphabet size `d`,
max codeword length `k`, and cycle length `r`. -/
def arithmeticBudget (N d k r : ℕ) : ℕ :=
  4 * k * N ^ 2 + 4 * k * d * (N ^ 2 + N) + 4 * k * r * N ^ 2 + 2 * r ^ 2 * N +
    r ^ 2 * (4 * r ^ 3 + 2 * r ^ 2) + 4 * k ^ 2 + 2 * k

/-- Definitional unfolding of `arithmeticBudget`. -/
theorem arithmeticBudget_def (N d k r : ℕ) :
    arithmeticBudget N d k r =
      4 * k * N ^ 2 + 4 * k * d * (N ^ 2 + N) + 4 * k * r * N ^ 2 + 2 * r ^ 2 * N +
        r ^ 2 * (4 * r ^ 3 + 2 * r ^ 2) + 4 * k ^ 2 + 2 * k := rfl

/-- Monotonic substitution of `N ≤ L` and `r ≤ k ≤ L` yields a polynomial bound in `L` and `d`.
-/
theorem arithmeticBudget_polynomial (N d k r L : ℕ)
    (hN : N ≤ L) (hk : k ≤ L) (hr : r ≤ k) :
    arithmeticBudget N d k r ≤
      4 * L ^ 3 + 4 * L * d * (L ^ 2 + L) + 4 * L ^ 4 + 2 * L ^ 3 +
        L ^ 2 * (4 * L ^ 3 + 2 * L ^ 2) + 4 * L ^ 2 + 2 * L := by
  have hrL : r ≤ L := hr.trans hk
  calc
    arithmeticBudget N d k r ≤ arithmeticBudget L d L L := by
      rw [arithmeticBudget_def, arithmeticBudget_def]
      gcongr <;> exact Nat.zero_le _
    _ = 4 * L ^ 3 + 4 * L * d * (L ^ 2 + L) + 4 * L ^ 4 + 2 * L ^ 3 +
        L ^ 2 * (4 * L ^ 3 + 2 * L ^ 2) + 4 * L ^ 2 + 2 * L := by
      rw [arithmeticBudget_def]
      ring

end CandidateCounts

section AutomatonBounds

/-- Entrywise upper bounds `u ≤ U` and `z ≤ Z` imply `scalar u z ≤ Fintype.card ι * U * Z`. -/
theorem scalar_bound {ι : Type*} [Fintype ι] (u z : ι → ℕ) (U Z : ℕ)
    (hu : ∀ i, u i ≤ U) (hz : ∀ i, z i ≤ Z) :
    scalar u z ≤ Fintype.card ι * U * Z := by
  rw [scalar_def]
  calc
    (∑ i, u i * z i) ≤ ∑ _i : ι, U * Z :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (hu i) (hz i))
    _ = Fintype.card ι * U * Z := by simp [mul_assoc]

/-- Under unambiguity (`wordMatrix B w i j ≤ 1`), propagated row entries satisfy
`run B x w j ≤ Fintype.card ι * U`. -/
theorem row_bound {α ι : Type*} [Fintype ι] [DecidableEq ι] (B : α → Matrix ι ι ℕ)
    (x : ι → ℕ) (U : ℕ) (hx : ∀ i, x i ≤ U)
    (hbinary : ∀ w i j, wordMatrix B w i j ≤ 1) (w : List α) (j : ι) :
    run B x w j ≤ Fintype.card ι * U := by
  rw [run_eq_vecMul_wordMatrix]
  simp only [Matrix.vecMul, dotProduct]
  calc
    (∑ i, x i * wordMatrix B w i j) ≤ ∑ _i : ι, U * 1 :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (hx i) (hbinary w i j))
    _ = Fintype.card ι * U := by simp

/-- Bit-length bound for suffix future vectors instantiated on the actual code suffix automaton
and its compressed column vector `compressedColumn`. -/
theorem code_future_bits {β : Type*} [Fintype β] [DecidableEq β]
    (C : Finset (List β)) (hcode : Target.IsCode C)
    (a : β) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C)
    (n : ℕ) (s : CodeAutomaton.State C) :
    Nat.size (future (CodeAutomaton.letterTransition C)
      (CodeAutomaton.compressedColumn C a k r hpow) n s) ≤
        n * Nat.size (Fintype.card β * Fintype.card (CodeAutomaton.State C)) +
          Nat.size (r + 1) + 1 := by
  apply future_bit_bound
  · intro b i j
    rw [CodeAutomaton.letterTransition_apply]
    exact CodeAutomaton.transition_binary C hcode [b] i j
  · intro i
    rw [CodeAutomaton.compressedColumn_def]
    simp only [CodeAutomaton.cycleLeft_apply]
    calc
      (∑ j : Fin (r + 1), CodeAutomaton.transition C
          (List.replicate (CodeAutomaton.longPowerLength k r) a) i
          (CodeAutomaton.cycleState C a r hpow j)) ≤ ∑ _j : Fin (r + 1), 1 :=
        Finset.sum_le_sum (fun j _ => CodeAutomaton.transition_binary C hcode _ _ _)
      _ = r + 1 := by simp

end AutomatonBounds

end AlgorithmBounds

end Papers.arxiv_2609_30817
