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

public import Papers.arxiv_2609_30817.CostDescent
public import Papers.arxiv_2609_30817.CostMatrix
public import Papers.arxiv_2609_30817.CostPrefix
public import Papers.arxiv_2609_30817.MatrixCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stored-Matrix Mass Descent and Degree-14 Cost Bound (`arXiv:2609.30817v2`)

Instantiates the generic cost-accounted rank-descent driver (`DescentMachine` / `IsDescentMachine`)
on stored `n × n` matrices over `ℕ`, computing matrix mass via `sumWith`/`massW` and advancing via
two `matMulW` multiplications, and proves a degree-14 polynomial register-work bound.

## Main declarations

* `Papers.arxiv_2609_30817.CostModel.sumWith`,
  `Papers.arxiv_2609_30817.CostModel.sumWith_def`,
  `Papers.arxiv_2609_30817.CostModel.sumWith_value`,
  `Papers.arxiv_2609_30817.CostModel.sumBudget`,
  `Papers.arxiv_2609_30817.CostModel.sumBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.sumWith_cost_le`
* `Papers.arxiv_2609_30817.CostModel.massW`,
  `Papers.arxiv_2609_30817.CostModel.massW_def`,
  `Papers.arxiv_2609_30817.CostModel.massW_value`,
  `Papers.arxiv_2609_30817.CostModel.massBudget`,
  `Papers.arxiv_2609_30817.CostModel.massBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.massW_cost_le`
* `Papers.arxiv_2609_30817.CostDescent.advanceMatrix`,
  `Papers.arxiv_2609_30817.CostDescent.advanceMatrix_def`,
  `Papers.arxiv_2609_30817.CostDescent.advanceMatrix_value`
* `Papers.arxiv_2609_30817.CostDescent.matrixMachine`,
  `Papers.arxiv_2609_30817.CostDescent.matrixMachine_def`,
  `Papers.arxiv_2609_30817.CostDescent.isMatrixMachine`,
  `Papers.arxiv_2609_30817.CostDescent.matrix_follow`,
  `Papers.arxiv_2609_30817.CostDescent.matrix_descent_spec`
* `Papers.arxiv_2609_30817.CostDescent.descentEntryBound`,
  `Papers.arxiv_2609_30817.CostDescent.descentEntryBound_def`,
  `Papers.arxiv_2609_30817.CostDescent.descentBudget`,
  `Papers.arxiv_2609_30817.CostDescent.descentBudget_def`,
  `Papers.arxiv_2609_30817.CostDescent.matrix_descent_cost`,
  `Papers.arxiv_2609_30817.CostDescent.massPolynomial`,
  `Papers.arxiv_2609_30817.CostDescent.massPolynomial_def`,
  `Papers.arxiv_2609_30817.CostDescent.mulPolynomial`,
  `Papers.arxiv_2609_30817.CostDescent.mulPolynomial_def`,
  `Papers.arxiv_2609_30817.CostDescent.descentPolynomial`,
  `Papers.arxiv_2609_30817.CostDescent.descentPolynomial_def`,
  `Papers.arxiv_2609_30817.CostDescent.matrix_descent_polynomial`,
  `Papers.arxiv_2609_30817.CostDescent.descentPolynomial_le_monomial`

## Source correspondence

* `code-bounds-proof.tex` (the stored-matrix rotation descent and
  polynomial register-work bounds in Section 3, `thm:algorithm`, and the formal verification
  appendix).
* `anc/proof/Proof/CostDescentMatrix.lean` (adapted to
  `DescentMachine` and `IsDescentMachine`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostModel

open scoped BigOperators

/-- Sum a charged family `f : Fin n → Work ℕ` by tabulating entries and summing with `sumW`. -/
def sumWith (n : ℕ) (f : Fin n → Work ℕ) : Work ℕ :=
  let entries := tabulate n f
  let total := sumW entries.value.toList
  ⟨total.value, entries.cost + total.cost⟩

/-- Definitional unfolding of `sumWith`. -/
theorem sumWith_def (n : ℕ) (f : Fin n → Work ℕ) :
    sumWith n f =
      let entries := tabulate n f
      let total := sumW entries.value.toList
      ⟨total.value, entries.cost + total.cost⟩ := rfl

/-- Value computed by `sumWith n f`. -/
@[simp] theorem sumWith_value (n : ℕ) (f : Fin n → Work ℕ) :
    (sumWith n f).value = ∑ i, (f i).value := by
  simp [sumWith_def, tabulate_def, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]

/-- Explicit register-work budget for `sumWith`. -/
def sumBudget (n V F : ℕ) : ℕ :=
  n * (F + 1) + 1 + n * (2 + 2 * Nat.size (n * V))

/-- Definitional unfolding of `sumBudget`. -/
theorem sumBudget_def (n V F : ℕ) :
    sumBudget n V F = n * (F + 1) + 1 + n * (2 + 2 * Nat.size (n * V)) := rfl

/-- Upper bound on `(sumWith n f).cost` under uniform value bound `V` and cost bound `F`. -/
theorem sumWith_cost_le (n V F : ℕ) (f : Fin n → Work ℕ)
    (hv : ∀ i, (f i).value ≤ V) (hf : ∀ i, (f i).cost ≤ F) :
    (sumWith n f).cost ≤ sumBudget n V F := by
  have ht := tabulate_cost_le n f F hf
  have he : ∀ a ∈ (tabulate n f).value.toList, a ≤ V := by
    intro a ha
    have hl : (tabulate n f).value.toList = List.ofFn (fun i ↦ (f i).value) := by
      simp [tabulate_def, Vector.toList_ofFn, List.map_ofFn]
      rfl
    rw [hl, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hv i
  have hs := sumW_cost_le (tabulate n f).value.toList V n he (by simp)
  simp only [Vector.length_toList] at hs
  rw [sumWith_def, sumBudget_def]
  dsimp only
  omega

/-- Instrumented matrix mass computing the sum of all stored entries of `M`. -/
def massW {n : ℕ} (M : Mat n) : Work ℕ :=
  sumWith n (fun i ↦ sumWith n (getMatW M i))

/-- Definitional unfolding of `massW`. -/
theorem massW_def {n : ℕ} (M : Mat n) :
    massW M = sumWith n (fun i ↦ sumWith n (getMatW M i)) := rfl

/-- Value computed by `massW M` equals `mass (matDenote M)`. -/
@[simp] theorem massW_value {n : ℕ} (M : Mat n) :
    (massW M).value = mass (matDenote M) := by
  simp [massW_def, mass_def]

/-- Explicit register-work budget for `massW`. -/
def massBudget (n V : ℕ) : ℕ :=
  sumBudget n (n * V) (sumBudget n V (2 + 2 * Nat.size n + Nat.size V))

/-- Definitional unfolding of `massBudget`. -/
theorem massBudget_def (n V : ℕ) :
    massBudget n V =
      sumBudget n (n * V) (sumBudget n V (2 + 2 * Nat.size n + Nat.size V)) := rfl

/-- Upper bound on `(massW M).cost` when entries of `M` are at most `V`. -/
theorem massW_cost_le {n : ℕ} (M : Mat n) (V : ℕ) (hv : ∀ i j, matDenote M i j ≤ V) :
    (massW M).cost ≤ massBudget n V := by
  rw [massW_def, massBudget_def]
  apply sumWith_cost_le
  · intro i
    rw [sumWith_value]
    calc
      (∑ j, (getMatW M i j).value) ≤ ∑ _j : Fin n, V :=
        Finset.sum_le_sum (fun j _ ↦ hv i j)
      _ = n * V := by simp
  · intro i
    exact sumWith_cost_le n V _ _ (hv i) (fun j ↦ getMatW_cost_le M i j V (hv i j))

end CostModel

namespace CostDescent

open CostModel
open scoped BigOperators

section MatrixEngine

/-- Multiply stored matrix `A` by `rotations[i]` and `T`, charging both `matMulW` operations and
index sizing. -/
def advanceMatrix {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (A : Mat n) (i : Fin n) : Work (Mat n) :=
  let intermediate := matMulW A rotations[i.val]
  let final := matMulW intermediate.value T
  ⟨final.value, intermediate.cost + final.cost + 1 + Nat.size n⟩

/-- Definitional unfolding of `advanceMatrix`. -/
theorem advanceMatrix_def {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (A : Mat n) (i : Fin n) :
    advanceMatrix T rotations A i =
      let intermediate := matMulW A rotations[i.val]
      let final := matMulW intermediate.value T
      ⟨final.value, intermediate.cost + final.cost + 1 + Nat.size n⟩ := rfl

/-- Mathematical matrix denoted by `(advanceMatrix T rotations A i).value`. -/
@[simp] theorem advanceMatrix_value {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (A : Mat n) (i : Fin n) :
    matDenote (advanceMatrix T rotations A i).value =
      matDenote A * matDenote rotations[i.val] * matDenote T := by
  simp only [advanceMatrix_def, matMulW_value]

/-- Stored-matrix `DescentMachine` using `massW` for rank measurement and `advanceMatrix` for
rotation transitions over candidate list `CostPrefix.finRangeW n`. -/
def matrixMachine {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n) :
    DescentMachine (Mat n) (Fin n) where
  rank A := mass (matDenote A)
  step A i := (advanceMatrix T rotations A i).value
  measure := massW
  advance := advanceMatrix T rotations
  labels := (CostPrefix.finRangeW n).value

/-- Definitional unfolding of `matrixMachine`. -/
theorem matrixMachine_def {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n) :
    matrixMachine T rotations =
      { rank := fun A ↦ mass (matDenote A)
        step := fun A i ↦ (advanceMatrix T rotations A i).value
        measure := massW
        advance := advanceMatrix T rotations
        labels := (CostPrefix.finRangeW n).value } := rfl

/-- Proof that `matrixMachine T rotations` satisfies `IsDescentMachine` whenever the rotation
matrices sum to `allOnes` and `mass (matDenote T) < n`. -/
theorem isMatrixMachine {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes)
    (hT : mass (matDenote T) < n) :
    IsDescentMachine (matrixMachine T rotations) where
  measure_correct := massW_value
  advance_correct _ _ := rfl
  drop A hA := by
    obtain ⟨i, hi⟩ := exists_mass_drop (matDenote A) (matDenote T)
      (fun i : Fin n ↦ matDenote rotations[i.val]) hR (by simpa using hT) hA
    exact ⟨i, by simp [matrixMachine_def],
      by simpa only [matrixMachine_def, advanceMatrix_value] using hi⟩

/-- Following a rotation list on `matrixMachine` computes `rotatedProduct` on denoted matrices. -/
theorem matrix_follow {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (A : Mat n) (is : List (Fin n)) :
    matDenote ((matrixMachine T rotations).follow A is) =
      rotatedProduct (matDenote T) (fun i : Fin n ↦ matDenote rotations[i.val])
        (matDenote A) is := by
  induction is generalizing A with
  | nil =>
    rw [DescentMachine.follow_def, List.foldl_nil, rotatedProduct_nil]
  | cons i is ih =>
    rw [DescentMachine.follow_def, List.foldl_cons, ← DescentMachine.follow_def]
    have hstep : (matrixMachine T rotations).step A i = (advanceMatrix T rotations A i).value :=
      rfl
    rw [hstep, ih, advanceMatrix_value, rotatedProduct_cons]

/-- Descending on `matrixMachine` yields fewer than or equal to `mass (matDenote A)` rotations
whose `rotatedProduct` vanishes. -/
theorem matrix_descent_spec {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes)
    (hT : mass (matDenote T) < n) (A : Mat n) :
    ((matrixMachine T rotations).descend (isMatrixMachine T rotations hR hT) A).value.length ≤
        mass (matDenote A) ∧
      rotatedProduct (matDenote T) (fun i : Fin n ↦ matDenote rotations[i.val])
        (matDenote A)
        ((matrixMachine T rotations).descend (isMatrixMachine T rotations hR hT) A).value =
          0 := by
  have hs :=
    (matrixMachine T rotations).descend_spec (isMatrixMachine T rotations hR hT) A
  refine ⟨?_, ?_⟩
  · simpa only [matrixMachine_def] using hs.1
  · apply (mass_eq_zero_iff _).mp
    rw [← matrix_follow T rotations A]
    simpa only [matrixMachine_def] using hs.2

/-- Each entry of a nonnegative integer matrix is bounded by its total mass. -/
theorem matrix_entry_le_mass {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    M i j ≤ mass M := by
  rw [mass_def]
  exact (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (M i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (∑ j, M k j)) (Finset.mem_univ i))

/-- Entrywise bound for a product of two `n × n` matrices with entry bounds `U` and `V`. -/
theorem matrix_mul_entries_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) (U V : ℕ)
    (hA : ∀ i j, A i j ≤ U) (hB : ∀ i j, B i j ≤ V) (i j : Fin n) :
    (A * B) i j ≤ n * (U * V) := by
  rw [Matrix.mul_apply]
  calc
    (∑ k, A i k * B k j) ≤ ∑ _k : Fin n, U * V :=
      Finset.sum_le_sum (fun k _ ↦ Nat.mul_le_mul (hA i k) (hB k j))
    _ = n * (U * V) := by simp

/-- Each entry of every rotation matrix in an averaging family summing to `allOnes` is at most
`1`. -/
theorem rotation_entries_le_one {n : ℕ} (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes) (i j k : Fin n) :
    matDenote rotations[i.val] j k ≤ 1 := by
  have hs := congrArg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M j k) hR
  simp only [Matrix.sum_apply, allOnes_apply] at hs
  have hb := Finset.single_le_sum (fun t _ ↦ Nat.zero_le (matDenote rotations[t.val] j k))
    (Finset.mem_univ i)
  simpa only [hs] using hb

/-- Entrywise bound `1 + n + n^2 + n^4` maintained during stored-matrix descent. -/
def descentEntryBound (n : ℕ) : ℕ := 1 + n + n ^ 2 + n ^ 4

/-- Definitional unfolding of `descentEntryBound`. -/
theorem descentEntryBound_def (n : ℕ) :
    descentEntryBound n = 1 + n + n ^ 2 + n ^ 4 := rfl

/-- Every entry of `advanceMatrix T rotations A i` is bounded by `descentEntryBound n` when
`mass (matDenote A) ≤ n`. -/
theorem candidate_entries_bound {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes)
    (hT : mass (matDenote T) < n) (A : Mat n) (hA : mass (matDenote A) ≤ n)
    (i j k : Fin n) :
    matDenote (advanceMatrix T rotations A i).value j k ≤ descentEntryBound n := by
  have ha : ∀ s t, matDenote A s t ≤ n := fun s t ↦ (matrix_entry_le_mass _ s t).trans hA
  have ht : ∀ s t, matDenote T s t ≤ n :=
    fun s t ↦ (matrix_entry_le_mass _ s t).trans hT.le
  have hr := rotation_entries_le_one rotations hR i
  have hab : ∀ s t, (matDenote A * matDenote rotations[i.val]) s t ≤ n ^ 2 := by
    intro s t
    simpa [pow_two] using matrix_mul_entries_le _ _ n 1 ha hr s t
  rw [advanceMatrix_value]
  have hc := matrix_mul_entries_le _ _ (n ^ 2) n hab ht j k
  have he : n * (n ^ 2 * n) = n ^ 4 := by ring
  rw [he] at hc
  rw [descentEntryBound_def]
  omega

/-- Total mass of an `n × n` matrix with entries bounded by `V` is at most `n * n * V`. -/
theorem mass_le_of_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (V : ℕ)
    (hM : ∀ i j, M i j ≤ V) : mass M ≤ n * n * V := by
  rw [mass_def]
  calc
    (∑ i, ∑ j, M i j) ≤ ∑ _i : Fin n, ∑ _j : Fin n, V :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hM i j))
    _ = n * n * V := by simp [mul_assoc]

/-- Register-work bound for a single `advanceMatrix` step. -/
theorem advanceMatrix_cost {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes)
    (hT : mass (matDenote T) < n) (A : Mat n) (hA : mass (matDenote A) ≤ n)
    (i : Fin n) :
    (advanceMatrix T rotations A i).cost ≤
      2 * matrixMulBudget n (descentEntryBound n) + 1 + Nat.size n := by
  have hn : n ≤ descentEntryBound n := by
    rw [descentEntryBound_def]
    omega
  have h1 : 1 ≤ descentEntryBound n := by
    rw [descentEntryBound_def]
    omega
  have hn2 : n ^ 2 ≤ descentEntryBound n := by
    rw [descentEntryBound_def]
    omega
  have ha : ∀ s t, matDenote A s t ≤ n := fun s t ↦ (matrix_entry_le_mass _ s t).trans hA
  have ht : ∀ s t, matDenote T s t ≤ n :=
    fun s t ↦ (matrix_entry_le_mass _ s t).trans hT.le
  have hr := rotation_entries_le_one rotations hR i
  have hc₁ := matMulW_cost_le A rotations[i.val] (descentEntryBound n)
    (fun s t ↦ (ha s t).trans hn) (fun s t ↦ (hr s t).trans h1)
  have hab : ∀ s t, matDenote (matMulW A rotations[i.val]).value s t ≤ descentEntryBound n := by
    intro s t
    rw [matMulW_value]
    have hb := matrix_mul_entries_le _ _ n 1 ha hr s t
    have he : n * (n * 1) = n ^ 2 := by ring
    exact (he ▸ hb).trans hn2
  have hc₂ := matMulW_cost_le (matMulW A rotations[i.val]).value T (descentEntryBound n)
    hab (fun s t ↦ (ht s t).trans hn)
  rw [advanceMatrix_def]
  dsimp only
  omega

/-- Concrete register-work budget for stored-matrix descent on dimension `n`. -/
def descentBudget (n : ℕ) : ℕ :=
  let V := descentEntryBound n
  let M := massBudget n V
  let A := 2 * matrixMulBudget n V + 1 + Nat.size n + M
  let C := 1 + Nat.size (n * n * V) + Nat.size n
  let Z := 1 + Nat.size n
  (n + 1) * (M + Z + 1) + n * (n * (A + C + 1) + 1)

/-- Definitional unfolding of `descentBudget`. -/
theorem descentBudget_def (n : ℕ) :
    descentBudget n =
      let V := descentEntryBound n
      let M := massBudget n V
      let A := 2 * matrixMulBudget n V + 1 + Nat.size n + M
      let C := 1 + Nat.size (n * n * V) + Nat.size n
      let Z := 1 + Nat.size n
      (n + 1) * (M + Z + 1) + n * (n * (A + C + 1) + 1) := rfl

/-- Total register work of stored-matrix descent is bounded by `descentBudget n` whenever
`mass (matDenote A) ≤ n`. -/
theorem matrix_descent_cost {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes)
    (hT : mass (matDenote T) < n) (A : Mat n) (hA : mass (matDenote A) ≤ n) :
    ((matrixMachine T rotations).descend (isMatrixMachine T rotations hR hT) A).cost ≤
      descentBudget n := by
  let E := matrixMachine T rotations
  let hE := isMatrixMachine T rotations hR hT
  let V := descentEntryBound n
  let M := massBudget n V
  let B := 2 * matrixMulBudget n V + 1 + Nat.size n + M
  let C := 1 + Nat.size (n * n * V) + Nat.size n
  let Z := 1 + Nat.size n
  have hM : ∀ S, E.rank S ≤ n → (E.measure S).cost ≤ M := by
    intro S hs
    dsimp only [E] at hs ⊢
    rw [matrixMachine_def] at hs ⊢
    dsimp only at hs ⊢
    apply massW_cost_le
    intro i j
    exact ((matrix_entry_le_mass _ i j).trans hs).trans (by
      rw [show V = descentEntryBound n from rfl, descentEntryBound_def]
      omega)
  have hB : ∀ S i, E.rank S ≤ n → (E.evaluate S i).cost ≤ B := by
    intro S i hs
    dsimp only [E] at hs ⊢
    rw [matrixMachine_def] at hs
    dsimp only at hs
    have hc₁ := advanceMatrix_cost T rotations hR hT S hs i
    have hc₂ := massW_cost_le (advanceMatrix T rotations S i).value V
      (candidate_entries_bound T rotations hR hT S hs i)
    rw [DescentMachine.evaluate_def, matrixMachine_def]
    dsimp only
    exact Nat.add_le_add hc₁ hc₂
  have hC : ∀ S i, E.rank S ≤ n → (natLt (E.rank (E.step S i)) (E.rank S)).cost ≤ C := by
    intro S i hs
    dsimp only [E] at hs ⊢
    rw [matrixMachine_def] at hs ⊢
    dsimp only at hs ⊢
    have hcandidate := mass_le_of_entries _ V (candidate_entries_bound T rotations hR hT S hs i)
    rw [natLt_cost]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.size_le_size hcandidate) 1)
      (Nat.size_le_size hs)
  have hZ : ∀ S, E.rank S ≤ n → (natLt 0 (E.rank S)).cost ≤ Z := by
    intro S hs
    dsimp only [E] at hs ⊢
    rw [matrixMachine_def] at hs ⊢
    dsimp only at hs ⊢
    simpa [natLt_cost, Z] using Nat.add_le_add_left (Nat.size_le_size hs) 1
  have hc := E.descend_cost hE n M B C Z hM hB hC hZ A hA
  calc
    (E.descend hE A).cost ≤ (E.rank A + 1) * (M + Z + 1) +
        E.rank A * (E.labels.length * (B + C + 1) + 1) := hc
    _ ≤ (n + 1) * (M + Z + 1) + n * (n * (B + C + 1) + 1) := by
      have hl : E.labels.length = n := by
        simp [E, matrixMachine_def, CostPrefix.finRangeW_value]
      rw [hl]
      have hrank : E.rank A ≤ n := by simpa [E, matrixMachine_def] using hA
      gcongr
    _ = descentBudget n := by rw [descentBudget_def]

/-- Polynomial upper bound on `massBudget n V`. -/
def massPolynomial (n V : ℕ) : ℕ :=
  n * (n * ((2 + 2 * n + V) + 1) + 1 + n * (2 + 2 * (n * V)) + 1) +
    1 + n * (2 + 2 * (n * (n * V)))

/-- Definitional unfolding of `massPolynomial`. -/
theorem massPolynomial_def (n V : ℕ) :
    massPolynomial n V =
      n * (n * ((2 + 2 * n + V) + 1) + 1 + n * (2 + 2 * (n * V)) + 1) +
        1 + n * (2 + 2 * (n * (n * V))) := rfl

/-- Polynomial upper bound on `matrixMulBudget n V`. -/
def mulPolynomial (n V : ℕ) : ℕ :=
  n * (n * (n * ((2 + 2 * n + V) + (2 + 2 * n + V) + (1 + V) ^ 2 + 1) +
    1 + n * (2 + 2 * (n * V ^ 2)) + 1) + 1)

/-- Definitional unfolding of `mulPolynomial`. -/
theorem mulPolynomial_def (n V : ℕ) :
    mulPolynomial n V =
      n * (n * (n * ((2 + 2 * n + V) + (2 + 2 * n + V) + (1 + V) ^ 2 + 1) +
        1 + n * (2 + 2 * (n * V ^ 2)) + 1) + 1) := rfl

/-- `massBudget n V` is bounded by `massPolynomial n V`. -/
theorem massBudget_le_polynomial (n V : ℕ) : massBudget n V ≤ massPolynomial n V := by
  rw [massBudget_def, sumBudget_def, sumBudget_def, massPolynomial_def]
  gcongr <;> exact CostModel.size_le_self _

/-- `matrixMulBudget n V` is bounded by `mulPolynomial n V`. -/
theorem matrixMulBudget_le_polynomial (n V : ℕ) : matrixMulBudget n V ≤ mulPolynomial n V := by
  have hr : matrixReadBudget n V ≤ 2 + 2 * n + V := by
    have hn := CostModel.size_le_self n
    have hv := CostModel.size_le_self V
    rw [matrixReadBudget_def]
    omega
  have hp : (1 + Nat.size V) ^ 2 ≤ (1 + V) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_left (CostModel.size_le_self V) 1) 2
  have hfirst : n * (matrixReadBudget n V + matrixReadBudget n V + (1 + Nat.size V) ^ 2 + 1) ≤
      n * ((2 + 2 * n + V) + (2 + 2 * n + V) + (1 + V) ^ 2 + 1) :=
    Nat.mul_le_mul_left n (by omega)
  have hlast : n * (2 + 2 * Nat.size (n * V ^ 2)) ≤ n * (2 + 2 * (n * V ^ 2)) :=
    Nat.mul_le_mul_left n (by have := CostModel.size_le_self (n * V ^ 2); omega)
  have hd : dotBudget n V (matrixReadBudget n V) (matrixReadBudget n V) ≤
      n * ((2 + 2 * n + V) + (2 + 2 * n + V) + (1 + V) ^ 2 + 1) +
        1 + n * (2 + 2 * (n * V ^ 2)) := by
    rw [dotBudget_def]
    omega
  rw [matrixMulBudget_def, mulPolynomial_def]
  exact Nat.mul_le_mul_left n (Nat.add_le_add_right
    (Nat.mul_le_mul_left n (Nat.add_le_add_right hd 1)) 1)

/-- Explicit degree-14 polynomial upper bound for stored-matrix descent work. -/
def descentPolynomial (n : ℕ) : ℕ :=
  let V := descentEntryBound n
  let M := massPolynomial n V
  let A := 2 * mulPolynomial n V + 1 + n + M
  let C := 1 + n * n * V + n
  let Z := 1 + n
  (n + 1) * (M + Z + 1) + n * (n * (A + C + 1) + 1)

/-- Definitional unfolding of `descentPolynomial`. -/
theorem descentPolynomial_def (n : ℕ) :
    descentPolynomial n =
      let V := descentEntryBound n
      let M := massPolynomial n V
      let A := 2 * mulPolynomial n V + 1 + n + M
      let C := 1 + n * n * V + n
      let Z := 1 + n
      (n + 1) * (M + Z + 1) + n * (n * (A + C + 1) + 1) := rfl

/-- `descentBudget n` is bounded by `descentPolynomial n`. -/
theorem descentBudget_le_polynomial (n : ℕ) : descentBudget n ≤ descentPolynomial n := by
  rw [descentBudget_def, descentPolynomial_def]
  dsimp only
  gcongr
  all_goals first | exact massBudget_le_polynomial _ _ |
    exact matrixMulBudget_le_polynomial _ _ | exact CostModel.size_le_self _

/-- Stored-matrix descent register work is at most `descentPolynomial n`. -/
theorem matrix_descent_polynomial {n : ℕ} (T : Mat n) (rotations : Vector (Mat n) n)
    (hR : ∑ i : Fin n, matDenote rotations[i.val] = allOnes)
    (hT : mass (matDenote T) < n) (A : Mat n) (hA : mass (matDenote A) ≤ n) :
    ((matrixMachine T rotations).descend (isMatrixMachine T rotations hR hT) A).cost ≤
      descentPolynomial n :=
  (matrix_descent_cost T rotations hR hT A hA).trans (descentBudget_le_polynomial n)

/-- Degree-14 monomial bound `descentPolynomial n ≤ 270 * (n + 1) ^ 14`. -/
theorem descentPolynomial_le_monomial (n : ℕ) :
    descentPolynomial n ≤ 270 * (n + 1) ^ 14 := by
  let Q := (n + 1) ^ 14
  have hp (j : ℕ) (hj : j ≤ 14) : n ^ j ≤ Q :=
    (Nat.pow_le_pow_left (Nat.le_succ n) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hj)
  calc
    descentPolynomial n =
      3 * n ^ 0 + 9 * n ^ 1 + 15 * n ^ 2 + 21 * n ^ 3 + 23 * n ^ 4 +
      43 * n ^ 5 + 35 * n ^ 6 + 31 * n ^ 7 + 22 * n ^ 8 + 26 * n ^ 9 +
      16 * n ^ 10 + 12 * n ^ 11 + 8 * n ^ 12 + 2 * n ^ 13 + 4 * n ^ 14 := by
        rw [descentPolynomial_def, descentEntryBound_def]
        dsimp only
        rw [massPolynomial_def, mulPolynomial_def]
        ring
    _ ≤ 3 * Q + 9 * Q + 15 * Q + 21 * Q + 23 * Q + 43 * Q + 35 * Q +
      31 * Q + 22 * Q + 26 * Q + 16 * Q + 12 * Q + 8 * Q + 2 * Q + 4 * Q := by
        gcongr <;> apply hp <;> omega
    _ = 270 * (n + 1) ^ 14 := by dsimp [Q]; ring

end MatrixEngine

end CostDescent

end Papers.arxiv_2609_30817
