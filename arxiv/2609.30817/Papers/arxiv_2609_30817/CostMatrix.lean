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

public import Papers.arxiv_2609_30817.CostModel
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Stored Vector and Matrix Arithmetic Cost Kernels (`arXiv:2609.30817v2`)

Strict, stored vector and matrix kernels for the binary-arithmetic register model in
`Papers.arxiv_2609_30817.CostModel`. Array reads charge the address and returned integer bit
sizes. `tabulate` evaluates each charged callback once and stores its result; structural units
model bounded pointer/allocation blocks per cell. Cost metadata is instrumentation rather than
part of the object program, and bounds apply to this arithmetic-register model rather than Lean
compiler or Turing-machine instruction counts.

## Main declarations

* `Papers.arxiv_2609_30817.CostModel.Vec`, `Papers.arxiv_2609_30817.CostModel.Vec_def`,
  `Papers.arxiv_2609_30817.CostModel.Mat`, `Papers.arxiv_2609_30817.CostModel.Mat_def`,
  `Papers.arxiv_2609_30817.CostModel.vecDenote`,
  `Papers.arxiv_2609_30817.CostModel.vecDenote_def`,
  `Papers.arxiv_2609_30817.CostModel.matDenote`,
  `Papers.arxiv_2609_30817.CostModel.matDenote_def`
* `Papers.arxiv_2609_30817.CostModel.tabulate`,
  `Papers.arxiv_2609_30817.CostModel.tabulate_def`,
  `Papers.arxiv_2609_30817.CostModel.tabulate_value`,
  `Papers.arxiv_2609_30817.CostModel.tabulate_cost`,
  `Papers.arxiv_2609_30817.CostModel.tabulate_cost_le`
* `Papers.arxiv_2609_30817.CostModel.getVecW`,
  `Papers.arxiv_2609_30817.CostModel.getVecW_def`,
  `Papers.arxiv_2609_30817.CostModel.getVecW_value`,
  `Papers.arxiv_2609_30817.CostModel.getVecW_cost_le`,
  `Papers.arxiv_2609_30817.CostModel.getMatW`,
  `Papers.arxiv_2609_30817.CostModel.getMatW_def`,
  `Papers.arxiv_2609_30817.CostModel.getMatW_value`,
  `Papers.arxiv_2609_30817.CostModel.getMatW_cost_le`
* `Papers.arxiv_2609_30817.CostModel.sumW`, `Papers.arxiv_2609_30817.CostModel.sumW_def`,
  `Papers.arxiv_2609_30817.CostModel.sumW_value`,
  `Papers.arxiv_2609_30817.CostModel.sumW_cost_le`
* `Papers.arxiv_2609_30817.CostModel.dotWith`,
  `Papers.arxiv_2609_30817.CostModel.dotWith_def`,
  `Papers.arxiv_2609_30817.CostModel.dotWith_value`,
  `Papers.arxiv_2609_30817.CostModel.dotBudget`,
  `Papers.arxiv_2609_30817.CostModel.dotBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.dotWith_cost_le`,
  `Papers.arxiv_2609_30817.CostModel.dotWith_value_bound`
* `Papers.arxiv_2609_30817.CostModel.scalarW`,
  `Papers.arxiv_2609_30817.CostModel.scalarW_def`,
  `Papers.arxiv_2609_30817.CostModel.scalarW_value`,
  `Papers.arxiv_2609_30817.CostModel.scalarW_cost_le`,
  `Papers.arxiv_2609_30817.CostModel.vecMulW`,
  `Papers.arxiv_2609_30817.CostModel.vecMulW_def`,
  `Papers.arxiv_2609_30817.CostModel.vecMulW_value`,
  `Papers.arxiv_2609_30817.CostModel.vecMulW_cost_le`,
  `Papers.arxiv_2609_30817.CostModel.vecMulW_entry_bound`,
  `Papers.arxiv_2609_30817.CostModel.mulVecW`,
  `Papers.arxiv_2609_30817.CostModel.mulVecW_def`,
  `Papers.arxiv_2609_30817.CostModel.mulVecW_value`,
  `Papers.arxiv_2609_30817.CostModel.mulVecW_cost_le`,
  `Papers.arxiv_2609_30817.CostModel.mulVecW_entry_bound`,
  `Papers.arxiv_2609_30817.CostModel.matMulW`,
  `Papers.arxiv_2609_30817.CostModel.matMulW_def`,
  `Papers.arxiv_2609_30817.CostModel.matMulW_value`,
  `Papers.arxiv_2609_30817.CostModel.matMulW_cost_le`,
  `Papers.arxiv_2609_30817.CostModel.matMulW_entry_bound`
* `Papers.arxiv_2609_30817.CostModel.vectorReadBudget`,
  `Papers.arxiv_2609_30817.CostModel.vectorReadBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.matrixReadBudget`,
  `Papers.arxiv_2609_30817.CostModel.matrixReadBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.scalarBudget`,
  `Papers.arxiv_2609_30817.CostModel.scalarBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.vectorMulBudget`,
  `Papers.arxiv_2609_30817.CostModel.vectorMulBudget_def`,
  `Papers.arxiv_2609_30817.CostModel.matrixMulBudget`,
  `Papers.arxiv_2609_30817.CostModel.matrixMulBudget_def`
* `Papers.arxiv_2609_30817.CostModel.dotPolynomial`,
  `Papers.arxiv_2609_30817.CostModel.dotPolynomial_def`,
  `Papers.arxiv_2609_30817.CostModel.scalarPolynomial`,
  `Papers.arxiv_2609_30817.CostModel.scalarPolynomial_def`,
  `Papers.arxiv_2609_30817.CostModel.vectorMulPolynomial`,
  `Papers.arxiv_2609_30817.CostModel.vectorMulPolynomial_def`,
  `Papers.arxiv_2609_30817.CostModel.matrixMulPolynomial`,
  `Papers.arxiv_2609_30817.CostModel.matrixMulPolynomial_def`,
  `Papers.arxiv_2609_30817.CostModel.dotBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostModel.scalarBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostModel.vectorMulBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostModel.matrixMulBudget_polynomial`

## Source correspondence

* `anc/proof/Proof/CostMatrix.lean` (stored vector/matrix
  primitives and polynomial work budgets supporting Section 3 and the formal verification
  appendix).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostModel

open scoped BigOperators

/-- Stored natural-number vector of length `n`. -/
abbrev Vec (n : ℕ) := Vector ℕ n

/-- Definitional unfolding of `Vec`. -/
theorem Vec_def (n : ℕ) : Vec n = Vector ℕ n := rfl

/-- Stored `n × n` natural-number matrix represented as a vector of row vectors. -/
abbrev Mat (n : ℕ) := Vector (Vec n) n

/-- Definitional unfolding of `Mat`. -/
theorem Mat_def (n : ℕ) : Mat n = Vector (Vec n) n := rfl

/-- Mathematical entry function denoted by a stored vector `v`. -/
def vecDenote {n : ℕ} (v : Vec n) (i : Fin n) : ℕ := v[i.val]

/-- Definitional unfolding of `vecDenote`. -/
theorem vecDenote_def {n : ℕ} (v : Vec n) (i : Fin n) :
    vecDenote v i = v[i.val] := rfl

/-- Mathematical `Matrix` denoted by a stored matrix `M`. -/
def matDenote {n : ℕ} (M : Mat n) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => M[i.val][j.val]

/-- Definitional unfolding of `matDenote`. -/
theorem matDenote_def {n : ℕ} (M : Mat n) :
    matDenote M = fun i j => M[i.val][j.val] := rfl

/-- Evaluate a charged callback `f` across `Fin n` once, storing the resulting vector and charging
one structural unit per cell. -/
def tabulate {α : Type*} (n : ℕ) (f : Fin n → Work α) : Work (Vector α n) :=
  let cells := Vector.ofFn f
  ⟨cells.map Work.value, n + (cells.toList.map Work.cost).sum⟩

/-- Definitional unfolding of `tabulate`. -/
theorem tabulate_def {α : Type*} (n : ℕ) (f : Fin n → Work α) :
    tabulate n f =
      let cells := Vector.ofFn f
      ⟨cells.map Work.value, n + (cells.toList.map Work.cost).sum⟩ := rfl

/-- Entrywise value produced by `tabulate n f`. -/
@[simp] theorem tabulate_value {α : Type*} (n : ℕ) (f : Fin n → Work α) (i : Fin n) :
    (tabulate n f).value[i.val] = (f i).value := by
  simp [tabulate]

/-- Exact cost of `tabulate n f`. -/
theorem tabulate_cost {α : Type*} (n : ℕ) (f : Fin n → Work α) :
    (tabulate n f).cost = n + ∑ i, (f i).cost := by
  simp [tabulate, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]

/-- Upper bound on `(tabulate n f).cost` under a uniform cell cost bound `K`. -/
theorem tabulate_cost_le {α : Type*} (n : ℕ) (f : Fin n → Work α) (K : ℕ)
    (h : ∀ i, (f i).cost ≤ K) : (tabulate n f).cost ≤ n * (K + 1) := by
  rw [tabulate_cost]
  have hs : (∑ i, (f i).cost) ≤ n * K := by
    calc
      (∑ i, (f i).cost) ≤ ∑ _i : Fin n, K := Finset.sum_le_sum (fun i _ => h i)
      _ = n * K := by simp
  nlinarith

/-- Read entry `i` of a stored vector `v`, charging index and value bit sizes. -/
def getVecW {n : ℕ} (v : Vec n) (i : Fin n) : Work ℕ :=
  let a := v[i.val]
  ⟨a, 1 + Nat.size n + Nat.size a⟩

/-- Definitional unfolding of `getVecW`. -/
theorem getVecW_def {n : ℕ} (v : Vec n) (i : Fin n) :
    getVecW v i =
      let a := v[i.val]
      ⟨a, 1 + Nat.size n + Nat.size a⟩ := rfl

/-- Read entry `(i, j)` of a stored matrix `M`, charging index and value bit sizes. -/
def getMatW {n : ℕ} (M : Mat n) (i j : Fin n) : Work ℕ :=
  let a := M[i.val][j.val]
  ⟨a, 2 + 2 * Nat.size n + Nat.size a⟩

/-- Definitional unfolding of `getMatW`. -/
theorem getMatW_def {n : ℕ} (M : Mat n) (i j : Fin n) :
    getMatW M i j =
      let a := M[i.val][j.val]
      ⟨a, 2 + 2 * Nat.size n + Nat.size a⟩ := rfl

/-- Value read by `getVecW v i`. -/
@[simp] theorem getVecW_value {n : ℕ} (v : Vec n) (i : Fin n) :
    (getVecW v i).value = vecDenote v i := rfl

/-- Value read by `getMatW M i j`. -/
@[simp] theorem getMatW_value {n : ℕ} (M : Mat n) (i j : Fin n) :
    (getMatW M i j).value = matDenote M i j := rfl

/-- Upper bound on the cost of `getVecW v i` when `vecDenote v i ≤ V`. -/
theorem getVecW_cost_le {n : ℕ} (v : Vec n) (i : Fin n) (V : ℕ)
    (h : vecDenote v i ≤ V) :
    (getVecW v i).cost ≤ 1 + Nat.size n + Nat.size V :=
  Nat.add_le_add_left (Nat.size_le_size h) _

/-- Upper bound on the cost of `getMatW M i j` when `matDenote M i j ≤ V`. -/
theorem getMatW_cost_le {n : ℕ} (M : Mat n) (i j : Fin n) (V : ℕ)
    (h : matDenote M i j ≤ V) :
    (getMatW M i j).cost ≤ 2 + 2 * Nat.size n + Nat.size V :=
  Nat.add_le_add_left (Nat.size_le_size h) _

/-- Instrumented fold summing a list of natural numbers via `natAdd`. -/
def sumW : List ℕ → Work ℕ
  | [] => ⟨0, 1⟩
  | a :: as =>
    let rest := sumW as
    let answer := natAdd a rest.value
    ⟨answer.value, 1 + rest.cost + answer.cost⟩

/-- Definitional unfolding of `sumW`. -/
theorem sumW_def (as : List ℕ) :
    sumW as = match as with
      | [] => ⟨0, 1⟩
      | a :: as =>
        let rest := sumW as
        let answer := natAdd a rest.value
        ⟨answer.value, 1 + rest.cost + answer.cost⟩ := by
  cases as <;> rfl

/-- Value returned by `sumW as`. -/
@[simp] theorem sumW_value (as : List ℕ) : (sumW as).value = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [sumW, natAdd_value, ih, List.sum_cons]

/-- Upper bound on `(sumW as).cost` when entries are bounded by `V` and length by `N`. -/
theorem sumW_cost_le (as : List ℕ) (V N : ℕ)
    (h : ∀ a ∈ as, a ≤ V) (hlen : as.length ≤ N) :
    (sumW as).cost ≤ 1 + as.length * (2 + 2 * Nat.size (N * V)) := by
  induction as with
  | nil => simp [sumW]
  | cons a as ih =>
    have ha : a ≤ V := h a (by simp)
    have ht : ∀ b ∈ as, b ≤ V := fun b hb => h b (by simp [hb])
    have hs := ih ht (by simp only [List.length_cons] at hlen; omega)
    have hpos : 1 ≤ N := by simp only [List.length_cons] at hlen; omega
    have ha' : a ≤ N * V := ha.trans (by nlinarith)
    have ht' : as.sum ≤ N * V := by
      have hh : as.sum ≤ as.length * V := by
        simpa using List.sum_le_length_nsmul as V ht
      have hlen' : as.length ≤ N := by simp only [List.length_cons] at hlen; omega
      exact hh.trans (Nat.mul_le_mul_right V hlen')
    have hc := natAdd_cost_le a as.sum (N * V) ha' ht'
    simp only [sumW, sumW_value, List.length_cons]
    nlinarith

/-- Instrumented dot product of two charged callbacks `f, g : Fin n → Work ℕ`. -/
def dotWith (n : ℕ) (f g : Fin n → Work ℕ) : Work ℕ :=
  let terms := tabulate n (fun i => bind (f i) (fun a => bind (g i) (fun b => natMul a b)))
  let answer := sumW terms.value.toList
  ⟨answer.value, terms.cost + answer.cost⟩

/-- Definitional unfolding of `dotWith`. -/
theorem dotWith_def (n : ℕ) (f g : Fin n → Work ℕ) :
    dotWith n f g =
      let terms := tabulate n (fun i => bind (f i) (fun a => bind (g i) (fun b => natMul a b)))
      let answer := sumW terms.value.toList
      ⟨answer.value, terms.cost + answer.cost⟩ := rfl

/-- Value computed by `dotWith n f g`. -/
@[simp] theorem dotWith_value (n : ℕ) (f g : Fin n → Work ℕ) :
    (dotWith n f g).value = ∑ i, (f i).value * (g i).value := by
  simp [dotWith, tabulate, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]

/-- Explicit cost budget for `dotWith`. -/
def dotBudget (n V F G : ℕ) : ℕ :=
  n * (F + G + (1 + Nat.size V) ^ 2 + 1) + 1 + n * (2 + 2 * Nat.size (n * V ^ 2))

/-- Definitional unfolding of `dotBudget`. -/
theorem dotBudget_def (n V F G : ℕ) :
    dotBudget n V F G =
      n * (F + G + (1 + Nat.size V) ^ 2 + 1) + 1 + n * (2 + 2 * Nat.size (n * V ^ 2)) := rfl

/-- Upper bound on `(dotWith n f g).cost` under uniform value bound `V` and cost bounds `F, G`. -/
theorem dotWith_cost_le (n V F G : ℕ) (f g : Fin n → Work ℕ)
    (hf : ∀ i, (f i).value ≤ V) (hg : ∀ i, (g i).value ≤ V)
    (hfc : ∀ i, (f i).cost ≤ F) (hgc : ∀ i, (g i).cost ≤ G) :
    (dotWith n f g).cost ≤ dotBudget n V F G := by
  let terms := tabulate n (fun i => bind (f i) (fun a => bind (g i) (fun b => natMul a b)))
  have ht : terms.cost ≤ n * (F + G + (1 + Nat.size V) ^ 2 + 1) := by
    apply tabulate_cost_le
    intro i
    have hm := natMul_cost_le _ _ V (hf i) (hg i)
    simp only [bind_cost]
    have hfi := hfc i
    have hgi := hgc i
    omega
  have hv : ∀ a ∈ terms.value.toList, a ≤ V ^ 2 := by
    intro a ha
    have hlist : terms.value.toList = List.ofFn (fun i => (f i).value * (g i).value) := by
      simp [terms, tabulate, Vector.toList_ofFn, List.map_ofFn, Function.comp_def]
    rw [hlist, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    simpa [pow_two] using Nat.mul_le_mul (hf i) (hg i)
  have hs := sumW_cost_le terms.value.toList (V ^ 2) n hv (by simp)
  simp only [Vector.length_toList] at hs
  change terms.cost + (sumW terms.value.toList).cost ≤ _
  rw [dotBudget_def]
  omega

/-- Instrumented inner product of two stored vectors. -/
def scalarW {n : ℕ} (u v : Vec n) : Work ℕ := dotWith n (getVecW u) (getVecW v)

/-- Definitional unfolding of `scalarW`. -/
theorem scalarW_def {n : ℕ} (u v : Vec n) :
    scalarW u v = dotWith n (getVecW u) (getVecW v) := rfl

/-- Instrumented row-vector-by-matrix product. -/
def vecMulW {n : ℕ} (u : Vec n) (M : Mat n) : Work (Vec n) :=
  tabulate n (fun j => dotWith n (getVecW u) (fun i => getMatW M i j))

/-- Definitional unfolding of `vecMulW`. -/
theorem vecMulW_def {n : ℕ} (u : Vec n) (M : Mat n) :
    vecMulW u M = tabulate n (fun j => dotWith n (getVecW u) (fun i => getMatW M i j)) := rfl

/-- Instrumented matrix-by-column-vector product. -/
def mulVecW {n : ℕ} (M : Mat n) (v : Vec n) : Work (Vec n) :=
  tabulate n (fun i => dotWith n (getMatW M i) (getVecW v))

/-- Definitional unfolding of `mulVecW`. -/
theorem mulVecW_def {n : ℕ} (M : Mat n) (v : Vec n) :
    mulVecW M v = tabulate n (fun i => dotWith n (getMatW M i) (getVecW v)) := rfl

/-- Instrumented matrix multiplication of two stored `n × n` matrices. -/
def matMulW {n : ℕ} (M P : Mat n) : Work (Mat n) :=
  tabulate n (fun i => tabulate n (fun j =>
    dotWith n (getMatW M i) (fun k => getMatW P k j)))

/-- Definitional unfolding of `matMulW`. -/
theorem matMulW_def {n : ℕ} (M P : Mat n) :
    matMulW M P = tabulate n (fun i => tabulate n (fun j =>
      dotWith n (getMatW M i) (fun k => getMatW P k j))) := rfl

/-- Value computed by `scalarW u v`. -/
@[simp] theorem scalarW_value {n : ℕ} (u v : Vec n) :
    (scalarW u v).value = dotProduct (vecDenote u) (vecDenote v) := by
  simp [scalarW, dotProduct]

/-- Value denoted by `vecMulW u M`. -/
@[simp] theorem vecMulW_value {n : ℕ} (u : Vec n) (M : Mat n) :
    vecDenote (vecMulW u M).value = Matrix.vecMul (vecDenote u) (matDenote M) := by
  funext j
  simp [vecMulW, vecDenote, Matrix.vecMul, dotProduct]

/-- Value denoted by `mulVecW M v`. -/
@[simp] theorem mulVecW_value {n : ℕ} (M : Mat n) (v : Vec n) :
    vecDenote (mulVecW M v).value = Matrix.mulVec (matDenote M) (vecDenote v) := by
  funext i
  simp [mulVecW, vecDenote, Matrix.mulVec, dotProduct]

/-- Value denoted by `matMulW M P`. -/
@[simp] theorem matMulW_value {n : ℕ} (M P : Mat n) :
    matDenote (matMulW M P).value = matDenote M * matDenote P := by
  funext i j
  simp [matMulW, matDenote, Matrix.mul_apply, getMatW]

/-- Cost budget for reading an entry of an `n`-vector with values at most `V`. -/
def vectorReadBudget (n V : ℕ) : ℕ := 1 + Nat.size n + Nat.size V

/-- Definitional unfolding of `vectorReadBudget`. -/
theorem vectorReadBudget_def (n V : ℕ) :
    vectorReadBudget n V = 1 + Nat.size n + Nat.size V := rfl

/-- Cost budget for reading an entry of an `n × n` matrix with values at most `V`. -/
def matrixReadBudget (n V : ℕ) : ℕ := 2 + 2 * Nat.size n + Nat.size V

/-- Definitional unfolding of `matrixReadBudget`. -/
theorem matrixReadBudget_def (n V : ℕ) :
    matrixReadBudget n V = 2 + 2 * Nat.size n + Nat.size V := rfl

/-- Cost budget for `scalarW`. -/
def scalarBudget (n V : ℕ) : ℕ :=
  dotBudget n V (vectorReadBudget n V) (vectorReadBudget n V)

/-- Definitional unfolding of `scalarBudget`. -/
theorem scalarBudget_def (n V : ℕ) :
    scalarBudget n V = dotBudget n V (vectorReadBudget n V) (vectorReadBudget n V) := rfl

/-- Cost budget for `vecMulW` and `mulVecW`. -/
def vectorMulBudget (n V : ℕ) : ℕ :=
  n * (dotBudget n V (vectorReadBudget n V) (matrixReadBudget n V) + 1)

/-- Definitional unfolding of `vectorMulBudget`. -/
theorem vectorMulBudget_def (n V : ℕ) :
    vectorMulBudget n V =
      n * (dotBudget n V (vectorReadBudget n V) (matrixReadBudget n V) + 1) := rfl

/-- Cost budget for `matMulW`. -/
def matrixMulBudget (n V : ℕ) : ℕ :=
  n * (n * (dotBudget n V (matrixReadBudget n V) (matrixReadBudget n V) + 1) + 1)

/-- Definitional unfolding of `matrixMulBudget`. -/
theorem matrixMulBudget_def (n V : ℕ) :
    matrixMulBudget n V =
      n * (n * (dotBudget n V (matrixReadBudget n V) (matrixReadBudget n V) + 1) + 1) := rfl

/-- Cost bound for `scalarW u v` when entries are bounded by `V`. -/
theorem scalarW_cost_le {n : ℕ} (u v : Vec n) (V : ℕ)
    (hu : ∀ i, vecDenote u i ≤ V) (hv : ∀ i, vecDenote v i ≤ V) :
    (scalarW u v).cost ≤ scalarBudget n V := by
  apply dotWith_cost_le n V
  · exact hu
  · exact hv
  · intro i; exact getVecW_cost_le u i V (hu i)
  · intro i; exact getVecW_cost_le v i V (hv i)

/-- Cost bound for `vecMulW u M` when entries are bounded by `V`. -/
theorem vecMulW_cost_le {n : ℕ} (u : Vec n) (M : Mat n) (V : ℕ)
    (hu : ∀ i, vecDenote u i ≤ V) (hM : ∀ i j, matDenote M i j ≤ V) :
    (vecMulW u M).cost ≤ vectorMulBudget n V := by
  apply tabulate_cost_le
  intro j
  apply dotWith_cost_le n V
  · exact hu
  · intro i; exact hM i j
  · intro i; exact getVecW_cost_le u i V (hu i)
  · intro i; exact getMatW_cost_le M i j V (hM i j)

/-- Cost bound for `mulVecW M v` when entries are bounded by `V`. -/
theorem mulVecW_cost_le {n : ℕ} (M : Mat n) (v : Vec n) (V : ℕ)
    (hM : ∀ i j, matDenote M i j ≤ V) (hv : ∀ i, vecDenote v i ≤ V) :
    (mulVecW M v).cost ≤ vectorMulBudget n V := by
  apply tabulate_cost_le
  intro i
  have hh := dotWith_cost_le n V (matrixReadBudget n V) (vectorReadBudget n V)
    (getMatW M i) (getVecW v) (hM i) hv
    (fun j => getMatW_cost_le M i j V (hM i j))
    (fun j => getVecW_cost_le v j V (hv j))
  simpa [dotBudget, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hh

/-- Cost bound for `matMulW M P` when entries are bounded by `V`. -/
theorem matMulW_cost_le {n : ℕ} (M P : Mat n) (V : ℕ)
    (hM : ∀ i j, matDenote M i j ≤ V) (hP : ∀ i j, matDenote P i j ≤ V) :
    (matMulW M P).cost ≤ matrixMulBudget n V := by
  apply tabulate_cost_le
  intro i
  apply tabulate_cost_le
  intro j
  apply dotWith_cost_le n V
  · intro l; exact hM i l
  · intro l; exact hP l j
  · intro l; exact getMatW_cost_le M i l V (hM i l)
  · intro l; exact getMatW_cost_le P l j V (hP l j)

/-- Entrywise output bound `n * V ^ 2` for `matMulW M P`. -/
theorem matMulW_entry_bound {n : ℕ} (M P : Mat n) (V : ℕ)
    (hM : ∀ i j, matDenote M i j ≤ V) (hP : ∀ i j, matDenote P i j ≤ V)
    (i j : Fin n) : matDenote (matMulW M P).value i j ≤ n * V ^ 2 := by
  rw [matMulW_value, Matrix.mul_apply]
  calc
    (∑ l, matDenote M i l * matDenote P l j) ≤ ∑ _l : Fin n, V ^ 2 := by
      apply Finset.sum_le_sum
      intro l _
      simpa [pow_two] using Nat.mul_le_mul (hM i l) (hP l j)
    _ = n * V ^ 2 := by simp

/-- Output bound `n * V ^ 2` for `dotWith n f g`. -/
theorem dotWith_value_bound (n V : ℕ) (f g : Fin n → Work ℕ)
    (hf : ∀ i, (f i).value ≤ V) (hg : ∀ i, (g i).value ≤ V) :
    (dotWith n f g).value ≤ n * V ^ 2 := by
  rw [dotWith_value]
  calc
    (∑ i, (f i).value * (g i).value) ≤ ∑ _i : Fin n, V ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa [pow_two] using Nat.mul_le_mul (hf i) (hg i)
    _ = n * V ^ 2 := by simp

/-- Entrywise output bound `n * V ^ 2` for `vecMulW u M`. -/
theorem vecMulW_entry_bound {n : ℕ} (u : Vec n) (M : Mat n) (V : ℕ)
    (hu : ∀ i, vecDenote u i ≤ V) (hM : ∀ i j, matDenote M i j ≤ V)
    (j : Fin n) : vecDenote (vecMulW u M).value j ≤ n * V ^ 2 := by
  simp only [vecMulW, vecDenote, tabulate_value]
  exact dotWith_value_bound n V _ _ hu (fun i => hM i j)

/-- Entrywise output bound `n * V ^ 2` for `mulVecW M v`. -/
theorem mulVecW_entry_bound {n : ℕ} (M : Mat n) (v : Vec n) (V : ℕ)
    (hM : ∀ i j, matDenote M i j ≤ V) (hv : ∀ i, vecDenote v i ≤ V)
    (i : Fin n) : vecDenote (mulVecW M v).value i ≤ n * V ^ 2 := by
  simp only [mulVecW, vecDenote, tabulate_value]
  exact dotWith_value_bound n V _ _ (hM i) hv

/-- A polynomial in dimension, operand bit length, and callback costs. -/
def dotPolynomial (n b F G : ℕ) : ℕ :=
  n * (F + G + (1 + b) ^ 2 + 1) + 1 + n * (4 + 2 * n + 4 * b)

/-- Definitional unfolding of `dotPolynomial`. -/
theorem dotPolynomial_def (n b F G : ℕ) :
    dotPolynomial n b F G =
      n * (F + G + (1 + b) ^ 2 + 1) + 1 + n * (4 + 2 * n + 4 * b) := rfl

/-- Polynomial cost bound for `scalarW`. -/
def scalarPolynomial (n b : ℕ) : ℕ :=
  dotPolynomial n b (1 + n + b) (1 + n + b)

/-- Definitional unfolding of `scalarPolynomial`. -/
theorem scalarPolynomial_def (n b : ℕ) :
    scalarPolynomial n b = dotPolynomial n b (1 + n + b) (1 + n + b) := rfl

/-- Polynomial cost bound for `vecMulW` and `mulVecW`. -/
def vectorMulPolynomial (n b : ℕ) : ℕ :=
  n * (dotPolynomial n b (1 + n + b) (2 + 2 * n + b) + 1)

/-- Definitional unfolding of `vectorMulPolynomial`. -/
theorem vectorMulPolynomial_def (n b : ℕ) :
    vectorMulPolynomial n b = n * (dotPolynomial n b (1 + n + b) (2 + 2 * n + b) + 1) := rfl

/-- Polynomial cost bound for `matMulW`. -/
def matrixMulPolynomial (n b : ℕ) : ℕ :=
  n * (n * (dotPolynomial n b (2 + 2 * n + b) (2 + 2 * n + b) + 1) + 1)

/-- Definitional unfolding of `matrixMulPolynomial`. -/
theorem matrixMulPolynomial_def (n b : ℕ) :
    matrixMulPolynomial n b =
      n * (n * (dotPolynomial n b (2 + 2 * n + b) (2 + 2 * n + b) + 1) + 1) := rfl

/-- Upper bound `dotBudget n V F G ≤ dotPolynomial n b F G` when `Nat.size V ≤ b`. -/
theorem dotBudget_polynomial (n V b F G : ℕ) (hb : Nat.size V ≤ b) :
    dotBudget n V F G ≤ dotPolynomial n b F G := by
  have hn := size_le_self n
  have hp := size_mul_pow_le n V 2
  have hs : Nat.size (n * V ^ 2) ≤ n + 2 * b + 1 := by omega
  rw [dotBudget_def, dotPolynomial_def]
  have hpow : (1 + Nat.size V) ^ 2 ≤ (1 + b) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_left hb 1) 2
  have hleft := Nat.mul_le_mul_left n (Nat.add_le_add_right
    (Nat.add_le_add_left hpow (F + G)) 1)
  have hright := Nat.mul_le_mul_left n (show 2 + 2 * Nat.size (n * V ^ 2) ≤ 4 + 2 * n + 4 * b by
    omega)
  omega

/-- Upper bound `scalarBudget n V ≤ scalarPolynomial n b` when `Nat.size V ≤ b`. -/
theorem scalarBudget_polynomial (n V b : ℕ) (hb : Nat.size V ≤ b) :
    scalarBudget n V ≤ scalarPolynomial n b := by
  have hh := dotBudget_polynomial n V b (vectorReadBudget n V) (vectorReadBudget n V) hb
  have hr : vectorReadBudget n V ≤ 1 + n + b := by
    rw [vectorReadBudget_def]
    have := size_le_self n
    omega
  calc
    scalarBudget n V ≤ dotPolynomial n b (vectorReadBudget n V) (vectorReadBudget n V) := hh
    _ ≤ scalarPolynomial n b := by
      rw [dotPolynomial_def, scalarPolynomial_def, dotPolynomial_def]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1) _

/-- Upper bound `vectorMulBudget n V ≤ vectorMulPolynomial n b` when `Nat.size V ≤ b`. -/
theorem vectorMulBudget_polynomial (n V b : ℕ) (hb : Nat.size V ≤ b) :
    vectorMulBudget n V ≤ vectorMulPolynomial n b := by
  have hh := dotBudget_polynomial n V b (vectorReadBudget n V) (matrixReadBudget n V) hb
  have hv : vectorReadBudget n V ≤ 1 + n + b := by
    rw [vectorReadBudget_def]; have := size_le_self n; omega
  have hm : matrixReadBudget n V ≤ 2 + 2 * n + b := by
    rw [matrixReadBudget_def]; have := size_le_self n; omega
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply hh.trans
  rw [dotPolynomial_def, dotPolynomial_def]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1) _

/-- Upper bound `matrixMulBudget n V ≤ matrixMulPolynomial n b` when `Nat.size V ≤ b`. -/
theorem matrixMulBudget_polynomial (n V b : ℕ) (hb : Nat.size V ≤ b) :
    matrixMulBudget n V ≤ matrixMulPolynomial n b := by
  have hh := dotBudget_polynomial n V b (matrixReadBudget n V) (matrixReadBudget n V) hb
  have hm : matrixReadBudget n V ≤ 2 + 2 * n + b := by
    rw [matrixReadBudget_def]; have := size_le_self n; omega
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply hh.trans
  rw [dotPolynomial_def, dotPolynomial_def]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1) _

end CostModel

end Papers.arxiv_2609_30817
