module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.Syntax
import Mathlib.Data.Set.Finite.Lattice

/-!
# First-Order Syntax for $QLET_F^+$

This module formalizes the first-order terms (`QTerm`), formulas (`QFormula`), complexity
(`QFormula.complexity`), free and bound variables, constant occurrences, void-free quantifier
well-formedness (`NoVoidQuantifiers`), sentences (`IsSent`, `QSent`), and capture-avoiding
constant substitution (`substConst`) for $QLET_F^+$, over Mathlib's `FirstOrder.Language`.

## Main declarations

- `QTerm`, `QTerm.toTerm`, `QTerm.termEquiv`: terms from variables `ℕ` and constants
  `L.Constants`, embedded into `FirstOrder.Language.Term L ℕ`.
- `QFormula`, `QFormula.posRel`, `QFormula.negRel`, `QFormula.incon`, `QFormula.matImp`:
  first-order formulas of $QLET_F^+$ and derived connectives $A^T, A^F, \bullet A, A \to B$.
- `QFormula.NoVoidQuantifiers`, `QFormula.IsSent`, `QSent`: void-free well-formedness and sentences.
- `QFormula.substConst`: capture-avoiding substitution `A(c/x)` with complexity, variable, and
  commutation laws.

## Source correspondence

`QLETF+.tex`:
- **Section 4.1** (lines 1424–1490): `QTerm`, `QFormula`,
  `QFormula.NoVoidQuantifiers`, `QFormula.IsSent`, `QSent`, `QFormula.substConst`.
- **Section 5** (Definition 5.1, lines 3174–3205): `QFormula.complexity`.

-/

universe u v u' v' u'' v''

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. First-Order Terms (`QTerm`) -/

/-- First-order terms over `L : FirstOrder.Language`, consisting of individual variables (`ℕ`) and
individual constants (`L.Constants = L.Functions 0`). -/
inductive QTerm (L : Language.{u, v}) : Type u
  | var (x : ℕ) : QTerm L
  | const (c : L.Constants) : QTerm L

namespace QTerm
section
variable {L : Language.{u, v}} {L' : Language.{u', v'}}

instance instDecidableEq [DecidableEq L.Constants] : DecidableEq (QTerm L)
  | .var x, .var y =>
    if h : x = y then isTrue (congrArg var h) else isFalse (fun e ↦ h (var.inj e))
  | .var _, .const _ => isFalse (by rintro ⟨⟩)
  | .const _, .var _ => isFalse (by rintro ⟨⟩)
  | .const c, .const d =>
    if h : c = d then isTrue (congrArg const h) else isFalse (fun e ↦ h (const.inj e))

/-- Canonical embedding of `QTerm L` into Mathlib's `FirstOrder.Language.Term L ℕ`. -/
@[expose] def toTerm : QTerm L → L.Term ℕ
  | .var x => .var x
  | .const c => .func (l := 0) c finZeroElim

@[simp] theorem toTerm_var (x : ℕ) : (var x : QTerm L).toTerm = .var x := rfl
@[simp] theorem toTerm_const (c : L.Constants) :
    (const c : QTerm L).toTerm = .func (l := 0) c finZeroElim := rfl

/-- When `L` has only 0-ary function symbols, Mathlib terms `L.Term ℕ` restrict to `QTerm L`. -/
@[expose] def ofTerm [hfun : ∀ n, IsEmpty (L.Functions (n + 1))] : L.Term ℕ → QTerm L
  | .var x => .var x
  | @Language.Term.func _ _ 0 c _ => .const c
  | @Language.Term.func _ _ (n + 1) f _ => (hfun n).elim f

/-- Equivalence between `L.Term ℕ` and `QTerm L` when `L` has no function symbols of arity `≥ 1`. -/
@[expose] def termEquiv [hfun : ∀ n, IsEmpty (L.Functions (n + 1))] : L.Term ℕ ≃ QTerm L where
  toFun := ofTerm
  invFun := toTerm
  left_inv t := by
    cases t with
    | var x => rfl
    | @func n f ts =>
      cases n with
      | zero =>
        simp only [ofTerm, toTerm, Language.Term.func.injEq, heq_eq_eq, true_and]
        exact funext finZeroElim
      | succ n => exact (hfun n).elim f
  right_inv t := by cases t <;> rfl

/-- Variables occurring in a `QTerm`. -/
@[expose] def vars : QTerm L → Finset ℕ
  | .var x => {x}
  | .const _ => ∅

@[simp] theorem vars_var (x : ℕ) : (var x : QTerm L).vars = {x} := rfl
@[simp] theorem vars_const (c : L.Constants) : (const c : QTerm L).vars = ∅ := rfl

/-- Set of individual constants occurring in a `QTerm`. -/
@[expose] def consts : QTerm L → Set L.Constants
  | .var _ => ∅
  | .const c => {c}

@[simp] theorem consts_var (x : ℕ) : (var x : QTerm L).consts = ∅ := rfl
@[simp] theorem consts_const (c : L.Constants) : (const c : QTerm L).consts = {c} := rfl

/-- Every term contains only finitely many constants. -/
theorem consts_finite (t : QTerm L) : t.consts.Finite := by cases t <;> simp

/-- Substitute constant `c` for variable `x` in a `QTerm`. -/
@[expose] def substConst (x : ℕ) (c : L.Constants) : QTerm L → QTerm L
  | .var y => if y = x then .const c else .var y
  | .const d => .const d

@[simp] theorem substConst_var_self (x : ℕ) (c : L.Constants) :
    (var x : QTerm L).substConst x c = .const c := by simp [substConst]
@[simp] theorem substConst_var_of_ne {x y : ℕ} (c : L.Constants) (hne : y ≠ x) :
    (var y : QTerm L).substConst x c = .var y := by simp [substConst, hne]
@[simp] theorem substConst_const (x : ℕ) (c d : L.Constants) :
    (const d : QTerm L).substConst x c = .const d := rfl

/-- Map constants of a `QTerm` along `f : L.Constants → L'.Constants`. -/
@[expose] def mapConst (f : L.Constants → L'.Constants) : QTerm L → QTerm L'
  | .var x => .var x
  | .const c => .const (f c)

@[simp] theorem mapConst_var (f : L.Constants → L'.Constants) (x : ℕ) :
    (var x : QTerm L).mapConst f = .var x := rfl
@[simp] theorem mapConst_const (f : L.Constants → L'.Constants) (c : L.Constants) :
    (const c : QTerm L).mapConst f = .const (f c) := rfl
@[simp] theorem mapConst_id (t : QTerm L) : t.mapConst id = t := by cases t <;> rfl

theorem mapConst_comp {L'' : Language.{u'', v''}}
    (g : L'.Constants → L''.Constants) (f : L.Constants → L'.Constants) (t : QTerm L) :
    (t.mapConst f).mapConst g = t.mapConst (g ∘ f) := by cases t <;> rfl

theorem mapConst_injective {f : L.Constants → L'.Constants} (hf : Function.Injective f) :
    Function.Injective (mapConst f)
  | .var _, .var _, h => congrArg var (var.inj h)
  | .const _, .const _, h => congrArg const (hf (const.inj h))

/-- Rename occurrences of variable `x` to `y` in a `QTerm`. -/
@[expose] def renameVar (x y : ℕ) : QTerm L → QTerm L
  | .var z => if z = x then .var y else .var z
  | .const c => .const c

@[simp] theorem renameVar_var_self (x y : ℕ) :
    (var x : QTerm L).renameVar x y = .var y := by simp [renameVar]
@[simp] theorem renameVar_var_of_ne {x y z : ℕ} (hne : z ≠ x) :
    (var z : QTerm L).renameVar x y = .var z := by simp [renameVar, hne]
@[simp] theorem renameVar_const (x y : ℕ) (c : L.Constants) :
    (const c : QTerm L).renameVar x y = .const c := rfl

@[simp] theorem vars_substConst (x : ℕ) (c : L.Constants) (t : QTerm L) :
    (t.substConst x c).vars = t.vars.erase x := by
  cases t with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [substConst_var_of_ne c hy, vars_var]
      ext z; simp only [Finset.mem_singleton, Finset.mem_erase, ne_eq]
      exact ⟨fun e ↦ ⟨e ▸ hy, e⟩, And.right⟩
  | const _ => simp

@[simp] theorem vars_mapConst (f : L.Constants → L'.Constants) (t : QTerm L) :
    (t.mapConst f).vars = t.vars := by cases t <;> rfl

theorem vars_renameVar (x y : ℕ) (t : QTerm L) :
    (t.renameVar x y).vars = if x ∈ t.vars then insert y (t.vars.erase x) else t.vars := by
  cases t with
  | var z =>
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Ne.symm hzx]
  | const _ => simp

theorem consts_substConst_subset (x : ℕ) (c : L.Constants) (t : QTerm L) :
    (t.substConst x c).consts ⊆ insert c t.consts := by
  cases t with
  | var y => by_cases hy : y = x <;> simp [substConst, hy]
  | const _ => simp

@[simp] theorem consts_mapConst (f : L.Constants → L'.Constants) (t : QTerm L) :
    (t.mapConst f).consts = f '' t.consts := by cases t <;> simp

theorem substConst_mapConst (f : L.Constants → L'.Constants) (x : ℕ) (c : L.Constants)
    (t : QTerm L) : (t.substConst x c).mapConst f = (t.mapConst f).substConst x (f c) := by
  cases t with
  | var y => by_cases hy : y = x <;> simp [substConst, hy]
  | const _ => rfl

theorem substConst_eq_self_of_notMem_vars {x : ℕ} {c : L.Constants} {t : QTerm L}
    (hx : x ∉ t.vars) : t.substConst x c = t := by
  cases t with
  | var y => exact substConst_var_of_ne c fun h ↦ hx (by simp [h])
  | const _ => rfl

theorem mapConst_eq_of_eqOn {f g : L.Constants → L'.Constants} {t : QTerm L}
    (h : Set.EqOn f g t.consts) : t.mapConst f = t.mapConst g := by
  cases t with
  | var _ => rfl
  | const c => exact congrArg const (h (Set.mem_singleton c))

end
end QTerm

/-! ### 2. First-Order Formulas (`QFormula`), Complexity, and Sentences -/

/-- First-order formulas over `L : FirstOrder.Language` in connectives `¬, ∧, ∨, ∘` and
quantifiers `∀, ∃` indexed by `ℕ`. -/
inductive QFormula (L : Language.{u, v}) : Type (max u v)
  | pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) : QFormula L
  | neg (A : QFormula L) : QFormula L
  | and (A B : QFormula L) : QFormula L
  | or (A B : QFormula L) : QFormula L
  | con (A : QFormula L) : QFormula L
  | all (x : ℕ) (A : QFormula L) : QFormula L
  | ex (x : ℕ) (A : QFormula L) : QFormula L

namespace QFormula
section Syntax
variable {L : Language.{u, v}}

/-- Reliable positive information formula $A^T := \circ A \land A$. -/
@[expose] def posRel (A : QFormula L) : QFormula L := .and (.con A) A
/-- Reliable negative information formula $A^F := \circ A \land \neg A$. -/
@[expose] def negRel (A : QFormula L) : QFormula L := .and (.con A) (.neg A)
/-- Non-classicality operator $\bullet A := \neg \circ A$. -/
@[expose] def incon (A : QFormula L) : QFormula L := .neg (.con A)
/-- Material implication $A \to B := \neg A \lor B$. -/
@[expose] def matImp (A B : QFormula L) : QFormula L := .or (.neg A) B

theorem posRel_def (A : QFormula L) : A.posRel = A.con.and A := rfl
theorem negRel_def (A : QFormula L) : A.negRel = A.con.and A.neg := rfl
theorem incon_def (A : QFormula L) : A.incon = A.con.neg := rfl
theorem matImp_def (A B : QFormula L) : A.matImp B = A.neg.or B := rfl

/-- Syntactic complexity measure assigning `1` to atoms, `+1` to `¬, ∧, ∨, ∀, ∃`, and `+2` to
`∘`. -/
@[expose] def complexity : QFormula L → ℕ
  | .pred _ _ => 1
  | .neg A => A.complexity + 1
  | .and A B => A.complexity + B.complexity + 1
  | .or A B => A.complexity + B.complexity + 1
  | .con A => A.complexity + 2
  | .all _ A => A.complexity + 1
  | .ex _ A => A.complexity + 1

@[simp] theorem complexity_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).complexity = 1 := rfl
@[simp] theorem complexity_neg (A : QFormula L) : A.neg.complexity = A.complexity + 1 := rfl
@[simp] theorem complexity_and (A B : QFormula L) :
    (A.and B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp] theorem complexity_or (A B : QFormula L) :
    (A.or B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp] theorem complexity_con (A : QFormula L) : A.con.complexity = A.complexity + 2 := rfl
@[simp] theorem complexity_all (x : ℕ) (A : QFormula L) :
    (A.all x).complexity = A.complexity + 1 := rfl
@[simp] theorem complexity_ex (x : ℕ) (A : QFormula L) :
    (A.ex x).complexity = A.complexity + 1 := rfl
@[simp] theorem complexity_posRel (A : QFormula L) :
    A.posRel.complexity = 2 * A.complexity + 3 := by rw [posRel_def]; simp; omega
@[simp] theorem complexity_negRel (A : QFormula L) :
    A.negRel.complexity = 2 * A.complexity + 4 := by rw [negRel_def]; simp; omega
@[simp] theorem complexity_incon (A : QFormula L) : A.incon.complexity = A.complexity + 3 := rfl

/-- Every formula has strictly positive complexity (`0 < A.complexity`). -/
theorem complexity_pos (A : QFormula L) : 0 < A.complexity := by cases A <;> simp

/-- Finset of free individual variables of a `QFormula`. -/
@[expose] def freeVars : QFormula L → Finset ℕ
  | .pred _ ts => Finset.univ.biUnion fun i ↦ (ts i).vars
  | .neg A => A.freeVars
  | .and A B => A.freeVars ∪ B.freeVars
  | .or A B => A.freeVars ∪ B.freeVars
  | .con A => A.freeVars
  | .all x A => A.freeVars.erase x
  | .ex x A => A.freeVars.erase x

@[simp] theorem freeVars_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).freeVars = Finset.univ.biUnion fun i ↦ (ts i).vars := rfl
@[simp] theorem freeVars_neg (A : QFormula L) : A.neg.freeVars = A.freeVars := rfl
@[simp] theorem freeVars_and (A B : QFormula L) :
    (A.and B).freeVars = A.freeVars ∪ B.freeVars := rfl
@[simp] theorem freeVars_or (A B : QFormula L) :
    (A.or B).freeVars = A.freeVars ∪ B.freeVars := rfl
@[simp] theorem freeVars_con (A : QFormula L) : A.con.freeVars = A.freeVars := rfl
@[simp] theorem freeVars_all (x : ℕ) (A : QFormula L) :
    (A.all x).freeVars = A.freeVars.erase x := rfl
@[simp] theorem freeVars_ex (x : ℕ) (A : QFormula L) :
    (A.ex x).freeVars = A.freeVars.erase x := rfl
@[simp] theorem freeVars_posRel (A : QFormula L) : A.posRel.freeVars = A.freeVars := by
  simp [posRel_def]
@[simp] theorem freeVars_negRel (A : QFormula L) : A.negRel.freeVars = A.freeVars := by
  simp [negRel_def]
@[simp] theorem freeVars_incon (A : QFormula L) : A.incon.freeVars = A.freeVars := rfl

/-- Finset of all individual variables (free or bound) occurring in a `QFormula`. -/
@[expose] def allVars : QFormula L → Finset ℕ
  | .pred _ ts => Finset.univ.biUnion fun i ↦ (ts i).vars
  | .neg A => A.allVars
  | .and A B => A.allVars ∪ B.allVars
  | .or A B => A.allVars ∪ B.allVars
  | .con A => A.allVars
  | .all x A => insert x A.allVars
  | .ex x A => insert x A.allVars

@[simp] theorem allVars_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).allVars = Finset.univ.biUnion fun i ↦ (ts i).vars := rfl
@[simp] theorem allVars_neg (A : QFormula L) : A.neg.allVars = A.allVars := rfl
@[simp] theorem allVars_and (A B : QFormula L) :
    (A.and B).allVars = A.allVars ∪ B.allVars := rfl
@[simp] theorem allVars_or (A B : QFormula L) :
    (A.or B).allVars = A.allVars ∪ B.allVars := rfl
@[simp] theorem allVars_con (A : QFormula L) : A.con.allVars = A.allVars := rfl
@[simp] theorem allVars_all (x : ℕ) (A : QFormula L) :
    (A.all x).allVars = insert x A.allVars := rfl
@[simp] theorem allVars_ex (x : ℕ) (A : QFormula L) :
    (A.ex x).allVars = insert x A.allVars := rfl

/-- Every free variable of a formula belongs to `allVars`. -/
theorem freeVars_subset_allVars (A : QFormula L) : A.freeVars ⊆ A.allVars := by
  induction A with
  | pred _ _ => exact Finset.Subset.rfl
  | neg _ ih | con _ ih => exact ih
  | and _ _ ihA ihB | or _ _ ihA ihB => exact Finset.union_subset_union ihA ihB
  | all _ _ ih | ex _ _ ih =>
    exact (Finset.erase_subset _ _).trans (ih.trans (Finset.subset_insert _ _))

/-- Set of individual constants occurring in a `QFormula`. -/
@[expose] def consts : QFormula L → Set L.Constants
  | .pred _ ts => ⋃ i, (ts i).consts
  | .neg A => A.consts
  | .and A B => A.consts ∪ B.consts
  | .or A B => A.consts ∪ B.consts
  | .con A => A.consts
  | .all _ A => A.consts
  | .ex _ A => A.consts

@[simp] theorem consts_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).consts = ⋃ i, (ts i).consts := rfl
@[simp] theorem consts_neg (A : QFormula L) : A.neg.consts = A.consts := rfl
@[simp] theorem consts_and (A B : QFormula L) : (A.and B).consts = A.consts ∪ B.consts := rfl
@[simp] theorem consts_or (A B : QFormula L) : (A.or B).consts = A.consts ∪ B.consts := rfl
@[simp] theorem consts_con (A : QFormula L) : A.con.consts = A.consts := rfl
@[simp] theorem consts_all (x : ℕ) (A : QFormula L) : (A.all x).consts = A.consts := rfl
@[simp] theorem consts_ex (x : ℕ) (A : QFormula L) : (A.ex x).consts = A.consts := rfl
@[simp] theorem consts_posRel (A : QFormula L) : A.posRel.consts = A.consts := by
  simp [posRel_def]
@[simp] theorem consts_negRel (A : QFormula L) : A.negRel.consts = A.consts := by
  simp [negRel_def]
@[simp] theorem consts_incon (A : QFormula L) : A.incon.consts = A.consts := rfl

/-- Every formula contains only finitely many individual constants. -/
theorem consts_finite (A : QFormula L) : A.consts.Finite := by
  induction A with
  | pred _ ts => exact Set.finite_iUnion fun i ↦ (ts i).consts_finite
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => exact ih
  | and _ _ ihA ihB | or _ _ ihA ihB => exact ihA.union ihB

/-- Predicate characterizing formulas with no quantifiers. -/
@[expose] def IsQuantifierFree : QFormula L → Prop
  | .pred _ _ => True
  | .neg A => A.IsQuantifierFree
  | .and A B => A.IsQuantifierFree ∧ B.IsQuantifierFree
  | .or A B => A.IsQuantifierFree ∧ B.IsQuantifierFree
  | .con A => A.IsQuantifierFree
  | .all _ _ => False
  | .ex _ _ => False

@[simp] theorem isQuantifierFree_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).IsQuantifierFree := trivial
@[simp] theorem isQuantifierFree_neg (A : QFormula L) :
    A.neg.IsQuantifierFree ↔ A.IsQuantifierFree := Iff.rfl
@[simp] theorem isQuantifierFree_and (A B : QFormula L) :
    (A.and B).IsQuantifierFree ↔ A.IsQuantifierFree ∧ B.IsQuantifierFree := Iff.rfl
@[simp] theorem isQuantifierFree_or (A B : QFormula L) :
    (A.or B).IsQuantifierFree ↔ A.IsQuantifierFree ∧ B.IsQuantifierFree := Iff.rfl
@[simp] theorem isQuantifierFree_con (A : QFormula L) :
    A.con.IsQuantifierFree ↔ A.IsQuantifierFree := Iff.rfl
@[simp] theorem not_isQuantifierFree_all (x : ℕ) (A : QFormula L) :
    ¬(A.all x).IsQuantifierFree := not_false
@[simp] theorem not_isQuantifierFree_ex (x : ℕ) (A : QFormula L) :
    ¬(A.ex x).IsQuantifierFree := not_false

/-- Well-formedness condition forbidding void quantifiers: in every `∀x A` and `∃x A` subformula,
`x` occurs free in `A`. -/
@[expose] def NoVoidQuantifiers : QFormula L → Prop
  | .pred _ _ => True
  | .neg A => A.NoVoidQuantifiers
  | .and A B => A.NoVoidQuantifiers ∧ B.NoVoidQuantifiers
  | .or A B => A.NoVoidQuantifiers ∧ B.NoVoidQuantifiers
  | .con A => A.NoVoidQuantifiers
  | .all x A => x ∈ A.freeVars ∧ A.NoVoidQuantifiers
  | .ex x A => x ∈ A.freeVars ∧ A.NoVoidQuantifiers

@[simp] theorem noVoidQuantifiers_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).NoVoidQuantifiers := trivial
@[simp] theorem noVoidQuantifiers_neg (A : QFormula L) :
    A.neg.NoVoidQuantifiers ↔ A.NoVoidQuantifiers := Iff.rfl
@[simp] theorem noVoidQuantifiers_and (A B : QFormula L) :
    (A.and B).NoVoidQuantifiers ↔ A.NoVoidQuantifiers ∧ B.NoVoidQuantifiers := Iff.rfl
@[simp] theorem noVoidQuantifiers_or (A B : QFormula L) :
    (A.or B).NoVoidQuantifiers ↔ A.NoVoidQuantifiers ∧ B.NoVoidQuantifiers := Iff.rfl
@[simp] theorem noVoidQuantifiers_con (A : QFormula L) :
    A.con.NoVoidQuantifiers ↔ A.NoVoidQuantifiers := Iff.rfl
@[simp] theorem noVoidQuantifiers_all (x : ℕ) (A : QFormula L) :
    (A.all x).NoVoidQuantifiers ↔ x ∈ A.freeVars ∧ A.NoVoidQuantifiers := Iff.rfl
@[simp] theorem noVoidQuantifiers_ex (x : ℕ) (A : QFormula L) :
    (A.ex x).NoVoidQuantifiers ↔ x ∈ A.freeVars ∧ A.NoVoidQuantifiers := Iff.rfl
@[simp] theorem noVoidQuantifiers_posRel (A : QFormula L) :
    A.posRel.NoVoidQuantifiers ↔ A.NoVoidQuantifiers := by simp [posRel_def]
@[simp] theorem noVoidQuantifiers_negRel (A : QFormula L) :
    A.negRel.NoVoidQuantifiers ↔ A.NoVoidQuantifiers := by simp [negRel_def]
@[simp] theorem noVoidQuantifiers_incon (A : QFormula L) :
    A.incon.NoVoidQuantifiers ↔ A.NoVoidQuantifiers := Iff.rfl

/-- A formula is a sentence of $QLET_F^+$ when it has no free variables and no void quantifiers. -/
@[expose] def IsSent (A : QFormula L) : Prop := A.freeVars = ∅ ∧ A.NoVoidQuantifiers

theorem isSent_def (A : QFormula L) :
    A.IsSent = (A.freeVars = ∅ ∧ A.NoVoidQuantifiers) := rfl
theorem isSent_iff (A : QFormula L) :
    A.IsSent ↔ A.freeVars = ∅ ∧ A.NoVoidQuantifiers := Iff.rfl

@[simp] theorem isSent_neg (A : QFormula L) : A.neg.IsSent ↔ A.IsSent := Iff.rfl
@[simp] theorem isSent_con (A : QFormula L) : A.con.IsSent ↔ A.IsSent := Iff.rfl
@[simp] theorem isSent_posRel (A : QFormula L) : A.posRel.IsSent ↔ A.IsSent := by
  simp [posRel_def, isSent_iff, and_comm]
@[simp] theorem isSent_negRel (A : QFormula L) : A.negRel.IsSent ↔ A.IsSent := by
  simp [negRel_def, isSent_iff, and_comm]
@[simp] theorem isSent_incon (A : QFormula L) : A.incon.IsSent ↔ A.IsSent := Iff.rfl
@[simp] theorem isSent_and (A B : QFormula L) : (A.and B).IsSent ↔ A.IsSent ∧ B.IsSent := by
  simp [isSent_iff, Finset.union_eq_empty]; tauto
@[simp] theorem isSent_or (A B : QFormula L) : (A.or B).IsSent ↔ A.IsSent ∧ B.IsSent := by
  simp [isSent_iff, Finset.union_eq_empty]; tauto

/-- Type of well-formed sentences of $QLET_F^+$ over `L`. -/
abbrev QSent (L : Language.{u, v}) : Type (max u v) := { A : QFormula L // A.IsSent }

/-! ### 3. Capture-Avoiding Constant Substitution (`substConst`) -/

/-- Capture-avoiding substitution `A(c/x)` replacing every free occurrence of `x` in `A` by `c`. -/
@[expose] def substConst (x : ℕ) (c : L.Constants) : QFormula L → QFormula L
  | .pred P ts => .pred P fun i ↦ (ts i).substConst x c
  | .neg A => .neg (A.substConst x c)
  | .and A B => .and (A.substConst x c) (B.substConst x c)
  | .or A B => .or (A.substConst x c) (B.substConst x c)
  | .con A => .con (A.substConst x c)
  | .all y A => if y = x then .all y A else .all y (A.substConst x c)
  | .ex y A => if y = x then .ex y A else .ex y (A.substConst x c)

@[simp] theorem substConst_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L)
    (x : ℕ) (c : L.Constants) :
    (pred P ts).substConst x c = pred P (fun i ↦ (ts i).substConst x c) := rfl
@[simp] theorem substConst_neg (A : QFormula L) (x : ℕ) (c : L.Constants) :
    A.neg.substConst x c = (A.substConst x c).neg := rfl
@[simp] theorem substConst_and (A B : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.and B).substConst x c = (A.substConst x c).and (B.substConst x c) := rfl
@[simp] theorem substConst_or (A B : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.or B).substConst x c = (A.substConst x c).or (B.substConst x c) := rfl
@[simp] theorem substConst_con (A : QFormula L) (x : ℕ) (c : L.Constants) :
    A.con.substConst x c = (A.substConst x c).con := rfl
@[simp] theorem substConst_posRel (A : QFormula L) (x : ℕ) (c : L.Constants) :
    A.posRel.substConst x c = (A.substConst x c).posRel := rfl
@[simp] theorem substConst_negRel (A : QFormula L) (x : ℕ) (c : L.Constants) :
    A.negRel.substConst x c = (A.substConst x c).negRel := rfl
@[simp] theorem substConst_incon (A : QFormula L) (x : ℕ) (c : L.Constants) :
    A.incon.substConst x c = (A.substConst x c).incon := rfl
@[simp] theorem substConst_all_self (x : ℕ) (A : QFormula L) (c : L.Constants) :
    (A.all x).substConst x c = A.all x := by simp [substConst]
@[simp] theorem substConst_all_of_ne {x y : ℕ} (hne : y ≠ x) (A : QFormula L) (c : L.Constants) :
    (A.all y).substConst x c = (A.substConst x c).all y := by simp [substConst, hne]
@[simp] theorem substConst_ex_self (x : ℕ) (A : QFormula L) (c : L.Constants) :
    (A.ex x).substConst x c = A.ex x := by simp [substConst]
@[simp] theorem substConst_ex_of_ne {x y : ℕ} (hne : y ≠ x) (A : QFormula L) (c : L.Constants) :
    (A.ex y).substConst x c = (A.substConst x c).ex y := by simp [substConst, hne]

@[simp] theorem complexity_substConst (A : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.substConst x c).complexity = A.complexity := by
  induction A with
  | pred _ _ => rfl
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]
  | all y _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | ex y _ ih => by_cases hy : y = x <;> simp [hy, ih]

@[simp] theorem freeVars_substConst (A : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.substConst x c).freeVars = A.freeVars.erase x := by
  induction A with
  | pred _ ts =>
    simp only [substConst_pred, freeVars_pred]
    ext z; simp [QTerm.vars_substConst]
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [substConst, freeVars, ihA, ihB]
    ext z; simp; tauto
  | all y B ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [substConst_all_of_ne hy, freeVars_all, ih]; ext z; simp; tauto
  | ex y B ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [substConst_ex_of_ne hy, freeVars_ex, ih]; ext z; simp; tauto

theorem NoVoidQuantifiers.substConst {A : QFormula L} (h : A.NoVoidQuantifiers)
    (x : ℕ) (c : L.Constants) : (A.substConst x c).NoVoidQuantifiers := by
  induction A with
  | pred _ _ => trivial
  | neg _ ih | con _ ih => exact ih h
  | and _ _ ihA ihB | or _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | all y B ih =>
    by_cases hy : y = x
    · subst hy; simpa using h
    · simp only [substConst_all_of_ne hy, noVoidQuantifiers_all, freeVars_substConst,
        Finset.mem_erase, ne_eq]
      exact ⟨⟨hy, h.1⟩, ih h.2⟩
  | ex y B ih =>
    by_cases hy : y = x
    · subst hy; simpa using h
    · simp only [substConst_ex_of_ne hy, noVoidQuantifiers_ex, freeVars_substConst,
        Finset.mem_erase, ne_eq]
      exact ⟨⟨hy, h.1⟩, ih h.2⟩

theorem IsSent.substConst_of_all {x : ℕ} {A : QFormula L} (hs : (A.all x).IsSent)
    (c : L.Constants) : (A.substConst x c).IsSent := by
  refine ⟨?_, hs.2.2.substConst x c⟩
  rw [freeVars_substConst]
  exact hs.1

theorem IsSent.substConst_of_ex {x : ℕ} {A : QFormula L} (hs : (A.ex x).IsSent)
    (c : L.Constants) : (A.substConst x c).IsSent := by
  refine ⟨?_, hs.2.2.substConst x c⟩
  rw [freeVars_substConst]
  exact hs.1

theorem consts_substConst_subset (A : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.substConst x c).consts ⊆ insert c A.consts := by
  induction A with
  | pred _ ts =>
    simp only [substConst_pred, consts_pred, Set.iUnion_subset_iff]
    intro i
    exact (QTerm.consts_substConst_subset x c (ts i)).trans
      (Set.insert_subset_insert (Set.subset_iUnion (fun i ↦ (ts i).consts) i))
  | neg _ ih | con _ ih => exact ih
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [substConst_and, substConst_or, consts_and, consts_or]
    exact Set.union_subset (ihA.trans (Set.insert_subset_insert Set.subset_union_left))
      (ihB.trans (Set.insert_subset_insert Set.subset_union_right))
  | all y _ ih =>
    by_cases hy : y = x
    · subst hy; simp [Set.subset_insert]
    · simpa [hy] using ih
  | ex y _ ih =>
    by_cases hy : y = x
    · subst hy; simp [Set.subset_insert]
    · simpa [hy] using ih

theorem substConst_eq_self_of_notMem_freeVars {A : QFormula L} {x : ℕ} {c : L.Constants}
    (hx : x ∉ A.freeVars) : A.substConst x c = A := by
  induction A with
  | pred P ts =>
    simp only [substConst_pred, pred.injEq, heq_eq_eq, true_and]
    funext i
    exact QTerm.substConst_eq_self_of_notMem_vars fun hm ↦
      hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)
  | neg _ ih => simp [ih hx]
  | con _ ih => simp [ih hx]
  | and _ _ ihA ihB =>
    simp only [freeVars_and, Finset.mem_union, not_or] at hx
    simp [ihA hx.1, ihB hx.2]
  | or _ _ ihA ihB =>
    simp only [freeVars_or, Finset.mem_union, not_or] at hx
    simp [ihA hx.1, ihB hx.2]
  | all y B ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [freeVars_all, Finset.mem_erase, not_and] at hx
      simp [hy, ih (hx (Ne.symm hy))]
  | ex y B ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [freeVars_ex, Finset.mem_erase, not_and] at hx
      simp [hy, ih (hx (Ne.symm hy))]

theorem substConst_eq_self_of_isSent {A : QFormula L} (hs : A.IsSent) (x : ℕ) (c : L.Constants) :
    A.substConst x c = A :=
  substConst_eq_self_of_notMem_freeVars (by simp [hs.1])

theorem substConst_comm {A : QFormula L} {x y : ℕ} (hne : x ≠ y) (c d : L.Constants) :
    (A.substConst x c).substConst y d = (A.substConst y d).substConst x c := by
  induction A with
  | pred P ts =>
    simp only [substConst_pred, pred.injEq, heq_eq_eq, true_and]
    funext i
    cases ts i with
    | var z =>
      by_cases hzx : z = x <;> by_cases hzy : z = y
      · exact absurd (hzx.symm.trans hzy) hne
      · subst hzx; simp [hne]
      · subst hzy; simp [Ne.symm hne]
      · simp [hzx, hzy]
    | const _ => rfl
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]
  | all z B ih =>
    by_cases hzx : z = x <;> by_cases hzy : z = y
    · exact absurd (hzx.symm.trans hzy) hne
    · subst hzx; simp [hzy]
    · subst hzy; simp [hzx]
    · simp [hzx, hzy, ih]
  | ex z B ih =>
    by_cases hzx : z = x <;> by_cases hzy : z = y
    · exact absurd (hzx.symm.trans hzy) hne
    · subst hzx; simp [hzy]
    · subst hzy; simp [hzx]
    · simp [hzx, hzy, ih]

end Syntax
end QFormula
end
end Papers.arxiv_2604_18526
