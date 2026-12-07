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

public import Mathlib.Data.Nat.Size
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Arithmetic Register Cost Model (`arXiv:2609.30817v2`)

An explicit binary-arithmetic register model recording both a computation's return value and its
charged work in `Work`. Metadata used to track work is instrumentation rather than part of the
object program; every arithmetic primitive charges its actual operand bit sizes (`Nat.size`).

## Main declarations

* `Papers.arxiv_2609_30817.CostModel.Work`, `Papers.arxiv_2609_30817.CostModel.Work_def`
* `Papers.arxiv_2609_30817.CostModel.pure`, `Papers.arxiv_2609_30817.CostModel.pure_def`,
  `Papers.arxiv_2609_30817.CostModel.pure_value`,
  `Papers.arxiv_2609_30817.CostModel.pure_cost`
* `Papers.arxiv_2609_30817.CostModel.tick`, `Papers.arxiv_2609_30817.CostModel.tick_def`,
  `Papers.arxiv_2609_30817.CostModel.tick_value`,
  `Papers.arxiv_2609_30817.CostModel.tick_cost`
* `Papers.arxiv_2609_30817.CostModel.bind`, `Papers.arxiv_2609_30817.CostModel.bind_def`,
  `Papers.arxiv_2609_30817.CostModel.bind_value`,
  `Papers.arxiv_2609_30817.CostModel.bind_cost`
* `Papers.arxiv_2609_30817.CostModel.natAdd`, `Papers.arxiv_2609_30817.CostModel.natAdd_def`,
  `Papers.arxiv_2609_30817.CostModel.natAdd_value`,
  `Papers.arxiv_2609_30817.CostModel.natAdd_cost`,
  `Papers.arxiv_2609_30817.CostModel.natAdd_cost_le`
* `Papers.arxiv_2609_30817.CostModel.natMul`, `Papers.arxiv_2609_30817.CostModel.natMul_def`,
  `Papers.arxiv_2609_30817.CostModel.natMul_value`,
  `Papers.arxiv_2609_30817.CostModel.natMul_cost`,
  `Papers.arxiv_2609_30817.CostModel.natMul_cost_le`
* `Papers.arxiv_2609_30817.CostModel.natLt`, `Papers.arxiv_2609_30817.CostModel.natLt_def`,
  `Papers.arxiv_2609_30817.CostModel.natLt_value`,
  `Papers.arxiv_2609_30817.CostModel.natLt_cost`
* `Papers.arxiv_2609_30817.CostModel.mapW`, `Papers.arxiv_2609_30817.CostModel.mapW_def`,
  `Papers.arxiv_2609_30817.CostModel.mapW_value`,
  `Papers.arxiv_2609_30817.CostModel.mapW_cost`,
  `Papers.arxiv_2609_30817.CostModel.mapW_cost_le`
* `Papers.arxiv_2609_30817.CostModel.size_le_self`,
  `Papers.arxiv_2609_30817.CostModel.size_mul_pow_le`

## Source correspondence

* `anc/proof/Proof/CostModel.lean` (cost primitives for the
  binary-arithmetic register model referenced in the formal verification appendix).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostModel

/-- Instrumented computation pairing a result `value` with its accumulated binary-arithmetic
register `cost`. -/
@[ext]
structure Work (α : Type*) where
  /-- Return value produced by the computation. -/
  value : α
  /-- Accumulated register work charged to the computation. -/
  cost : ℕ
  deriving Repr

/-- Definitional eta identity for `Work`. -/
theorem Work_def {α : Type*} (w : Work α) : w = ⟨w.value, w.cost⟩ := rfl

/-- Zero-cost pure computation returning `a`. -/
def pure {α : Type*} (a : α) : Work α := ⟨a, 0⟩

/-- Definitional unfolding of `pure`. -/
theorem pure_def {α : Type*} (a : α) : pure a = ⟨a, 0⟩ := rfl

/-- Charge `n` structural units of work without producing data. -/
def tick (n : ℕ) : Work Unit := ⟨(), n⟩

/-- Definitional unfolding of `tick`. -/
theorem tick_def (n : ℕ) : tick n = ⟨(), n⟩ := rfl

/-- Sequential composition accumulating costs of `a` and `f a.value`. -/
def bind {α β : Type*} (a : Work α) (f : α → Work β) : Work β :=
  let b := f a.value
  ⟨b.value, a.cost + b.cost⟩

/-- Definitional unfolding of `bind`. -/
theorem bind_def {α β : Type*} (a : Work α) (f : α → Work β) :
    bind a f =
      let b := f a.value
      ⟨b.value, a.cost + b.cost⟩ := rfl

/-- Value of `pure a`. -/
@[simp] theorem pure_value {α : Type*} (a : α) : (pure a).value = a := rfl

/-- Cost of `pure a`. -/
@[simp] theorem pure_cost {α : Type*} (a : α) : (pure a).cost = 0 := rfl

/-- Value of `tick n`. -/
@[simp] theorem tick_value (n : ℕ) : (tick n).value = () := rfl

/-- Cost of `tick n`. -/
@[simp] theorem tick_cost (n : ℕ) : (tick n).cost = n := rfl

/-- Value of `bind a f`. -/
@[simp] theorem bind_value {α β : Type*} (a : Work α) (f : α → Work β) :
    (bind a f).value = (f a.value).value := rfl

/-- Cost of `bind a f`. -/
@[simp] theorem bind_cost {α β : Type*} (a : Work α) (f : α → Work β) :
    (bind a f).cost = a.cost + (f a.value).cost := rfl

/-- Natural-number addition charging `1 + Nat.size a + Nat.size b`. -/
def natAdd (a b : ℕ) : Work ℕ := ⟨a + b, 1 + Nat.size a + Nat.size b⟩

/-- Definitional unfolding of `natAdd`. -/
theorem natAdd_def (a b : ℕ) :
    natAdd a b = ⟨a + b, 1 + Nat.size a + Nat.size b⟩ := rfl

/-- Natural-number multiplication charging `(1 + Nat.size a) * (1 + Nat.size b)`. -/
def natMul (a b : ℕ) : Work ℕ := ⟨a * b, (1 + Nat.size a) * (1 + Nat.size b)⟩

/-- Definitional unfolding of `natMul`. -/
theorem natMul_def (a b : ℕ) :
    natMul a b = ⟨a * b, (1 + Nat.size a) * (1 + Nat.size b)⟩ := rfl

/-- Natural-number strict comparison charging `1 + Nat.size a + Nat.size b`. -/
def natLt (a b : ℕ) : Work Bool := ⟨decide (a < b), 1 + Nat.size a + Nat.size b⟩

/-- Definitional unfolding of `natLt`. -/
theorem natLt_def (a b : ℕ) :
    natLt a b = ⟨decide (a < b), 1 + Nat.size a + Nat.size b⟩ := rfl

/-- Value of `natAdd a b`. -/
@[simp] theorem natAdd_value (a b : ℕ) : (natAdd a b).value = a + b := rfl

/-- Cost of `natAdd a b`. -/
@[simp] theorem natAdd_cost (a b : ℕ) :
    (natAdd a b).cost = 1 + Nat.size a + Nat.size b := rfl

/-- Value of `natMul a b`. -/
@[simp] theorem natMul_value (a b : ℕ) : (natMul a b).value = a * b := rfl

/-- Cost of `natMul a b`. -/
@[simp] theorem natMul_cost (a b : ℕ) :
    (natMul a b).cost = (1 + Nat.size a) * (1 + Nat.size b) := rfl

/-- Value of `natLt a b`. -/
@[simp] theorem natLt_value (a b : ℕ) : (natLt a b).value = decide (a < b) := rfl

/-- Cost of `natLt a b`. -/
@[simp] theorem natLt_cost (a b : ℕ) :
    (natLt a b).cost = 1 + Nat.size a + Nat.size b := rfl

/-- Upper bound on the cost of `natAdd a b` when both operands are at most `V`. -/
theorem natAdd_cost_le (a b V : ℕ) (ha : a ≤ V) (hb : b ≤ V) :
    (natAdd a b).cost ≤ 1 + 2 * Nat.size V := by
  have hsa := Nat.size_le_size ha
  have hsb := Nat.size_le_size hb
  rw [natAdd_cost]
  omega

/-- Upper bound on the cost of `natMul a b` when both operands are at most `V`. -/
theorem natMul_cost_le (a b V : ℕ) (ha : a ≤ V) (hb : b ≤ V) :
    (natMul a b).cost ≤ (1 + Nat.size V) ^ 2 := by
  rw [natMul_cost]
  calc
    (1 + Nat.size a) * (1 + Nat.size b) ≤ (1 + Nat.size V) * (1 + Nat.size V) :=
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.size_le_size ha) 1)
        (Nat.add_le_add_left (Nat.size_le_size hb) 1)
    _ = (1 + Nat.size V) ^ 2 := by ring

/-- Map an instrumented function `f` over a list, charging one structural unit per node. -/
def mapW {α β : Type*} (f : α → Work β) : List α → Work (List β)
  | [] => ⟨[], 1⟩
  | a :: as =>
    let b := f a
    let bs := mapW f as
    ⟨b.value :: bs.value, 1 + b.cost + bs.cost⟩

/-- Definitional unfolding of `mapW`. -/
theorem mapW_def {α β : Type*} (f : α → Work β) (as : List α) :
    mapW f as = match as with
      | [] => ⟨[], 1⟩
      | a :: as =>
        let b := f a
        let bs := mapW f as
        ⟨b.value :: bs.value, 1 + b.cost + bs.cost⟩ := by
  cases as <;> rfl

/-- Value produced by `mapW f as`. -/
@[simp] theorem mapW_value {α β : Type*} (f : α → Work β) (as : List α) :
    (mapW f as).value = as.map (fun a => (f a).value) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [mapW, ih]

/-- Exact cost of `mapW f as`. -/
theorem mapW_cost {α β : Type*} (f : α → Work β) (as : List α) :
    (mapW f as).cost = as.length + 1 + (as.map (fun a => (f a).cost)).sum := by
  induction as with
  | nil => simp [mapW]
  | cons a as ih =>
    simp only [mapW, List.length_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- Upper bound on the cost of `mapW f as` under a uniform per-element cost bound `K`. -/
theorem mapW_cost_le {α β : Type*} (f : α → Work β) (as : List α) (K : ℕ)
    (h : ∀ a ∈ as, (f a).cost ≤ K) :
    (mapW f as).cost ≤ as.length * (K + 1) + 1 := by
  induction as with
  | nil => simp [mapW]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [mapW, List.length_cons]
    nlinarith

/-- Bit-size bound `Nat.size n ≤ n`. -/
theorem size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- Bit-size bound for products `n * V ^ t`. -/
theorem size_mul_pow_le (n V t : ℕ) :
    Nat.size (n * V ^ t) ≤ Nat.size n + t * Nat.size V + 1 := by
  have hn : n ≤ 2 ^ Nat.size n := (Nat.lt_size_self n).le
  have hv : V ≤ 2 ^ Nat.size V := (Nat.lt_size_self V).le
  have hh : n * V ^ t ≤ 2 ^ (Nat.size n + t * Nat.size V) := by
    calc
      n * V ^ t ≤ 2 ^ Nat.size n * (2 ^ Nat.size V) ^ t :=
        Nat.mul_le_mul hn (Nat.pow_le_pow_left hv t)
      _ = 2 ^ (Nat.size n + t * Nat.size V) := by
        rw [← pow_mul, ← pow_add, Nat.mul_comm]
  exact (Nat.size_le_size hh).trans (by rw [Nat.size_pow])

end CostModel

end Papers.arxiv_2609_30817
