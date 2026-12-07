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
public import Papers.arxiv_2609_30817.QuadraticBound
import Mathlib.Tactic.Linarith

/-!
# Cost-Accounted Padded Output Construction (`arXiv:2609.30817v2`)

Cost-accounted list replication, list concatenation, internal rotation-block assembly, and padded
output word construction over `Work`, together with functional refinement against
`CodeAutomaton.paddedWord` and quadratic register-work bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostOutput.replicateW`,
  `Papers.arxiv_2609_30817.CostOutput.replicateW_def`,
  `Papers.arxiv_2609_30817.CostOutput.replicateW_value`,
  `Papers.arxiv_2609_30817.CostOutput.replicateW_cost`
* `Papers.arxiv_2609_30817.CostOutput.appendW`,
  `Papers.arxiv_2609_30817.CostOutput.appendW_def`,
  `Papers.arxiv_2609_30817.CostOutput.appendW_value`,
  `Papers.arxiv_2609_30817.CostOutput.appendW_cost`
* `Papers.arxiv_2609_30817.CostOutput.blocksW`,
  `Papers.arxiv_2609_30817.CostOutput.blocksW_def`,
  `Papers.arxiv_2609_30817.CostOutput.blocksW_value`,
  `Papers.arxiv_2609_30817.CostOutput.blocksW_cost`,
  `Papers.arxiv_2609_30817.CostOutput.blocksW_length`
* `Papers.arxiv_2609_30817.CostOutput.paddedW`,
  `Papers.arxiv_2609_30817.CostOutput.paddedW_def`,
  `Papers.arxiv_2609_30817.CostOutput.paddedW_value`,
  `Papers.arxiv_2609_30817.CostOutput.paddedW_cost`,
  `Papers.arxiv_2609_30817.CostOutput.paddedW_polynomial`

## Source correspondence

* `code-bounds-proof.tex` (`\eqref{eq:output-word}` and the
  quadratic output emission work bound in Section 3, `thm:algorithm`, and ).
* `anc/proof/Proof/CostOutput.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostOutput

open CostModel

/-- Replicate symbol `a` `n` times, charging one structural unit per constructed list cell. -/
def replicateW {α : Type*} (a : α) : ℕ → Work (List α)
  | 0 => ⟨[], 1⟩
  | n + 1 =>
    let tail := replicateW a n
    ⟨a :: tail.value, tail.cost + 1⟩

/-- Definitional unfolding of `replicateW`. -/
theorem replicateW_def {α : Type*} (a : α) (n : ℕ) :
    replicateW a n =
      match n with
      | 0 => ⟨[], 1⟩
      | n + 1 =>
        let tail := replicateW a n
        ⟨a :: tail.value, tail.cost + 1⟩ := by
  cases n <;> rfl

/-- Value returned by `replicateW a n`. -/
@[simp] theorem replicateW_value {α : Type*} (a : α) (n : ℕ) :
    (replicateW a n).value = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [replicateW, ih, List.replicate_succ]

/-- Exact work charged by `replicateW a n`. -/
@[simp] theorem replicateW_cost {α : Type*} (a : α) (n : ℕ) :
    (replicateW a n).cost = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [replicateW, ih]

/-- Concatenate two lists, charging one structural unit per copied cell of the prefix. -/
def appendW {α : Type*} : List α → List α → Work (List α)
  | [], ys => ⟨ys, 1⟩
  | x :: xs, ys =>
    let tail := appendW xs ys
    ⟨x :: tail.value, tail.cost + 1⟩

/-- Definitional unfolding of `appendW`. -/
theorem appendW_def {α : Type*} (xs ys : List α) :
    appendW xs ys =
      match xs with
      | [] => ⟨ys, 1⟩
      | x :: xs =>
        let tail := appendW xs ys
        ⟨x :: tail.value, tail.cost + 1⟩ := by
  cases xs <;> rfl

/-- Value returned by `appendW xs ys`. -/
@[simp] theorem appendW_value {α : Type*} (xs ys : List α) :
    (appendW xs ys).value = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendW, ih]

/-- Exact work charged by `appendW xs ys`. -/
@[simp] theorem appendW_cost {α : Type*} (xs ys : List α) :
    (appendW xs ys).cost = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendW, ih]

/-- Construct the internal padded rotation blocks `a ^ (p + i) ++ v`, charging each addition,
replication, and concatenation cell. -/
def blocksW {α : Type*} (a : α) (p : ℕ) (v : List α) : List ℕ → Work (List α)
  | [] => ⟨[], 1⟩
  | i :: is =>
    let count := natAdd p i
    let padding := replicateW a count.value
    let block := appendW padding.value v
    let tail := blocksW a p v is
    let result := appendW block.value tail.value
    ⟨result.value, count.cost + padding.cost + block.cost + tail.cost + result.cost⟩

/-- Definitional unfolding of `blocksW`. -/
theorem blocksW_def {α : Type*} (a : α) (p : ℕ) (v : List α) (is : List ℕ) :
    blocksW a p v is =
      match is with
      | [] => ⟨[], 1⟩
      | i :: is =>
        let count := natAdd p i
        let padding := replicateW a count.value
        let block := appendW padding.value v
        let tail := blocksW a p v is
        let result := appendW block.value tail.value
        ⟨result.value, count.cost + padding.cost + block.cost + tail.cost + result.cost⟩ := by
  cases is <;> rfl

/-- Value returned by `blocksW a p v is`. -/
@[simp] theorem blocksW_value {α : Type*} (a : α) (p : ℕ) (v : List α) (is : List ℕ) :
    (blocksW a p v is).value = (is.map (fun i ↦ List.replicate (p + i) a ++ v)).flatten := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [blocksW, ih]

/-- Register-work bound for `blocksW a p v is` when every rotation offset is at most `r`. -/
theorem blocksW_cost {α : Type*} (a : α) (p r : ℕ) (v : List α) (is : List ℕ)
    (hi : ∀ i ∈ is, i ≤ r) :
    (blocksW a p v is).cost ≤ is.length * (4 * (p + r) + v.length + 4) + 1 := by
  induction is with
  | nil => simp [blocksW]
  | cons i is ih =>
    have hhead := hi i (by simp)
    have htail := ih (fun j hj ↦ hi j (by simp [hj]))
    have hps : Nat.size p ≤ p := size_le_self p
    have his : Nat.size i ≤ i := size_le_self i
    simp only [blocksW, natAdd_cost, natAdd_value, replicateW_cost, appendW_cost,
      replicateW_value, appendW_value, List.length_append, List.length_replicate,
      List.length_cons]
    nlinarith

/-- Length bound for the list constructed by `blocksW a p v is`. -/
theorem blocksW_length {α : Type*} (a : α) (p r : ℕ) (v : List α) (is : List ℕ)
    (hi : ∀ i ∈ is, i ≤ r) :
    (blocksW a p v is).value.length ≤ is.length * (p + r + v.length) := by
  induction is with
  | nil => simp [blocksW]
  | cons i is ih =>
    have hhead := hi i (by simp)
    have htail := ih (fun j hj ↦ hi j (by simp [hj]))
    simp only [blocksW, natAdd_value, appendW_value, replicateW_value, List.length_append,
      List.length_replicate, List.length_cons]
    nlinarith

/-- Construct the full padded output word from base padding `p`, deficient word `v`, and rotation
offsets `is`, charging every list-construction and addition step. -/
def paddedW {α : Type*} (a : α) (p : ℕ) (v : List α) (is : List ℕ) : Work (List α) :=
  let left := replicateW a p
  let front := appendW left.value v
  let middle := blocksW a p v is
  let joined := appendW front.value middle.value
  let right := replicateW a p
  let result := appendW joined.value right.value
  ⟨result.value, left.cost + front.cost + middle.cost + joined.cost + right.cost + result.cost⟩

/-- Definitional unfolding of `paddedW`. -/
theorem paddedW_def {α : Type*} (a : α) (p : ℕ) (v : List α) (is : List ℕ) :
    paddedW a p v is =
      let left := replicateW a p
      let front := appendW left.value v
      let middle := blocksW a p v is
      let joined := appendW front.value middle.value
      let right := replicateW a p
      let result := appendW joined.value right.value
      ⟨result.value,
        left.cost + front.cost + middle.cost + joined.cost + right.cost + result.cost⟩ := rfl

/-- The word emitted by `paddedW a p v (is.map Fin.val)` equals `CodeAutomaton.paddedWord`. -/
theorem paddedW_value {α : Type*} {r : ℕ} (a : α) (p : ℕ) (v : List α) (is : List (Fin r)) :
    (paddedW a p v (is.map Fin.val)).value = CodeAutomaton.paddedWord a p v is := by
  simp [paddedW_def, CodeAutomaton.paddedWord_def, List.map_map, Function.comp_def]

/-- Register-work bound for `paddedW a p v is` when every rotation offset is at most `r`. -/
theorem paddedW_cost {α : Type*} (a : α) (p r : ℕ) (v : List α) (is : List ℕ)
    (hi : ∀ i ∈ is, i ≤ r) :
    (paddedW a p v is).cost ≤
      5 * p + 2 * v.length + is.length * (5 * (p + r) + 2 * v.length + 4) + 6 := by
  have hc := blocksW_cost a p r v is hi
  have hl := blocksW_length a p r v is hi
  simp only [paddedW_def, replicateW_cost, appendW_cost, replicateW_value, appendW_value,
    List.length_append, List.length_replicate]
  nlinarith

/-- Quadratic polynomial register-work bound `30 * (k + 1) ^ 2` for `paddedW`. -/
theorem paddedW_polynomial {α : Type*} (a : α) (k p r : ℕ) (v : List α) (is : List ℕ)
    (hp : p ≤ k) (hr : r ≤ k) (hv : v.length ≤ 2 * k)
    (hlen : is.length ≤ k) (hi : ∀ i ∈ is, i ≤ r) :
    (paddedW a p v is).cost ≤ 30 * (k + 1) ^ 2 := by
  have hc := paddedW_cost a p r v is hi
  calc
    (paddedW a p v is).cost ≤
        5 * p + 2 * v.length + is.length * (5 * (p + r) + 2 * v.length + 4) + 6 := hc
    _ ≤ 5 * k + 2 * (2 * k) + k * (5 * (k + k) + 2 * (2 * k) + 4) + 6 := by gcongr
    _ ≤ 30 * (k + 1) ^ 2 := by nlinarith

end CostOutput

end Papers.arxiv_2609_30817
