module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyi Cui, Shrey Tiwari, Rohan Padhye,
   "DateSAT: A Framework for Solving Date and Period Constraints", arXiv:2605.25180v1,
   https://arxiv.org/abs/2605.25180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25180.DatePeriod

/-!
# DateSAT and DateSAT# Constraint Languages, Semantics, and Bounding

This module formalizes:

* The full `DateSAT` input language grammar from Section 3.2 and Appendix A
  (`app-fig:dsl-grammar`, `main.tex:529-543`, `main.tex:854-917`): `CmpOp`, `DateField`,
  `PeriodExpr`, `DateExpr`, `IntExpr`, and `Constraint`, together with its direct semantic
  interpretation `evalConstraintOpt` and satisfiability `DateSAT.Satisfiable`.
* Bounded instances `DateSAT^[lb, ub]` from Section 3.3 (`sec:bounding`, `main.tex:550-555`),
  including `dateSubexprs`, `boundConstraint`, `defaultLB` (`|1900, 3, 1|`), and `defaultUB`
  (`|2100, 2, 28|`).
* The restricted core language `DateSAT#` from Section 4.6 (`main.tex:651-665`): `SharpCmpOp`,
  `SharpDateExpr`, `SharpIntExpr`, and `SharpConstraint`.
* Definition 5 (`SharpConstraint.WellFormed`, `main.tex:654-656`) and Definition 6
  (`SharpConstraint.Closed`, `main.tex:659-661`), using environments `Env α := α → Option Val`.
-/

public section

namespace Papers.arxiv_2605_25180

/-! ## Shared Primitives: Comparison Operators, Date Fields, Period Expressions, Environments -/

/-- Relational comparison operators `CMP_OP` of the `DateSAT` grammar (`main.tex:883`). -/
inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving DecidableEq, Repr

/-- Evaluate a comparison operator on a linear order. -/
@[expose] def CmpOp.eval {α : Type*} [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (op : CmpOp) (a b : α) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)

/-- Restricted relational operators of `DateSAT#`: `<` and `=` (`main.tex:651`). -/
inductive SharpCmpOp where
  | lt
  | eq
  deriving DecidableEq, Repr

/-- Evaluate a `DateSAT#` comparison operator on a linear order. -/
@[expose] def SharpCmpOp.eval {α : Type*} [LinearOrder α] [DecidableEq α] [DecidableLT α]
    (op : SharpCmpOp) (a b : α) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .eq => decide (a = b)

/-- Date component selectors `DATE_FIELD` (`main.tex:906`). -/
inductive DateField where
  | year
  | month
  | day
  deriving DecidableEq, Repr

/-- Extract a component from a `RawDate`. -/
@[expose] def DateField.ofRaw (f : DateField) (r : RawDate) : ℤ :=
  match f with
  | .year => r.year
  | .month => r.month
  | .day => r.day

/-- Extract a component from a valid `Date`. -/
@[expose] def DateField.ofDate (f : DateField) (d : Date) : ℤ :=
  f.ofRaw d.toRaw

/-- Period expressions `period_expr` from `app-fig:dsl-grammar` (`main.tex:889-893`).
All period literals have concrete integer arguments, so every `PeriodExpr` evaluates to a
concrete `Period`. -/
inductive PeriodExpr where
  | lit (years months days : ℤ)
  | add (p₁ p₂ : PeriodExpr)
  | sub (p₁ p₂ : PeriodExpr)
  | mulLeft (k : ℤ) (p : PeriodExpr)
  | mulRight (p : PeriodExpr) (k : ℤ)
  deriving DecidableEq, Repr

/-- Evaluate a `PeriodExpr` to a concrete `Period` (Definition 3, `main.tex:378`). -/
@[expose] def evalPeriodExpr : PeriodExpr → Period
  | .lit y m d => ⟨y, m, d⟩
  | .add p₁ p₂ => evalPeriodExpr p₁ + evalPeriodExpr p₂
  | .sub p₁ p₂ => evalPeriodExpr p₁ - evalPeriodExpr p₂
  | .mulLeft k p => k • evalPeriodExpr p
  | .mulRight p k => k • evalPeriodExpr p

/-- Concrete values stored in a `DateSAT` environment (Definition 6, `main.tex:659-661`). -/
inductive Val where
  | int (n : ℤ)
  | bool (b : Bool)
  | date (r : RawDate)
  deriving DecidableEq, Repr

/-- Environment mapping identifiers to optional concrete values (`int`, `bool`, or `date`)
(Definition 6, `main.tex:659-661`). -/
abbrev Env (α : Type*) := α → Option Val

/-! ## Full `DateSAT` Input Language (`app-fig:dsl-grammar`) -/

universe u

mutual

/-- Date expressions `date_expr` of the full `DateSAT` grammar (`main.tex:888, 895-896`). -/
inductive DateExpr (α : Type u) where
  | var (x : α)
  | mkDate (y m d : IntExpr α)
  | addPeriod (d : DateExpr α) (p : PeriodExpr)
  | subPeriod (d : DateExpr α) (p : PeriodExpr)

/-- Linear integer expressions `int_expr` of the full `DateSAT` grammar (`main.tex:898-904`). -/
inductive IntExpr (α : Type u) where
  | lit (n : ℤ)
  | var (x : α)
  | add (e₁ e₂ : IntExpr α)
  | sub (e₁ e₂ : IntExpr α)
  | neg (e : IntExpr α)
  | mulLeft (k : ℤ) (e : IntExpr α)
  | mulRight (e : IntExpr α) (k : ℤ)
  | field (d : DateExpr α) (f : DateField)

end

/-- Boolean constraints `constraint` / `bool_expr` of the full `DateSAT` grammar
(`main.tex:873-886`). -/
inductive Constraint (α : Type*) where
  | tt
  | ff
  | var (x : α)
  | not (c : Constraint α)
  | and (c₁ c₂ : Constraint α)
  | or (c₁ c₂ : Constraint α)
  | imp (c₁ c₂ : Constraint α)
  | beq (c₁ c₂ : Constraint α)
  | bne (c₁ c₂ : Constraint α)
  | cmpInt (op : CmpOp) (e₁ e₂ : IntExpr α)
  | cmpDate (op : CmpOp) (d₁ d₂ : DateExpr α)

mutual

/-- Partial evaluation of a full `DateSAT` `DateExpr`: returns `none` if any referenced variable
is unbound/ill-typed or any `Date(e₁, e₂, e₃)` constructor evaluates to an invalid calendar
triple (`main.tex:651`). -/
@[expose] def evalDateExprOpt {α : Type*} (E : Env α) : DateExpr α → Option Date
  | .var x =>
      match E x with
      | some (.date r) => if h : ValidDate r then some ⟨r, h⟩ else none
      | _ => none
  | .mkDate y m d => do
      let yv ← evalIntExprOpt E y
      let mv ← evalIntExprOpt E m
      let dv ← evalIntExprOpt E d
      if h : ValidDate ⟨yv, mv, dv⟩ then some ⟨⟨yv, mv, dv⟩, h⟩ else none
  | .addPeriod d p => (evalDateExprOpt E d).map fun dv ↦ addPeriod dv (evalPeriodExpr p)
  | .subPeriod d p => (evalDateExprOpt E d).map fun dv ↦ addPeriod dv (-(evalPeriodExpr p))

/-- Partial evaluation of a full `DateSAT` `IntExpr`. -/
@[expose] def evalIntExprOpt {α : Type*} (E : Env α) : IntExpr α → Option ℤ
  | .lit n => some n
  | .var x =>
      match E x with
      | some (.int n) => some n
      | _ => none
  | .add e₁ e₂ => do
      let v₁ ← evalIntExprOpt E e₁
      let v₂ ← evalIntExprOpt E e₂
      some (v₁ + v₂)
  | .sub e₁ e₂ => do
      let v₁ ← evalIntExprOpt E e₁
      let v₂ ← evalIntExprOpt E e₂
      some (v₁ - v₂)
  | .neg e => (evalIntExprOpt E e).map (-·)
  | .mulLeft k e => (evalIntExprOpt E e).map (k * ·)
  | .mulRight e k => (evalIntExprOpt E e).map (· * k)
  | .field d f => (evalDateExprOpt E d).map f.ofDate

end

/-- Partial evaluation of a full `DateSAT` `Constraint` under environment `E`. -/
@[expose] def evalConstraintOpt {α : Type*} (E : Env α) : Constraint α → Option Bool
  | .tt => some true
  | .ff => some false
  | .var x =>
      match E x with
      | some (.bool b) => some b
      | _ => none
  | .not c => (evalConstraintOpt E c).map (!·)
  | .and c₁ c₂ => do
      let b₁ ← evalConstraintOpt E c₁
      let b₂ ← evalConstraintOpt E c₂
      some (b₁ && b₂)
  | .or c₁ c₂ => do
      let b₁ ← evalConstraintOpt E c₁
      let b₂ ← evalConstraintOpt E c₂
      some (b₁ || b₂)
  | .imp c₁ c₂ => do
      let b₁ ← evalConstraintOpt E c₁
      let b₂ ← evalConstraintOpt E c₂
      some (!b₁ || b₂)
  | .beq c₁ c₂ => do
      let b₁ ← evalConstraintOpt E c₁
      let b₂ ← evalConstraintOpt E c₂
      some (b₁ == b₂)
  | .bne c₁ c₂ => do
      let b₁ ← evalConstraintOpt E c₁
      let b₂ ← evalConstraintOpt E c₂
      some (b₁ != b₂)
  | .cmpInt op e₁ e₂ => do
      let v₁ ← evalIntExprOpt E e₁
      let v₂ ← evalIntExprOpt E e₂
      some (op.eval v₁ v₂)
  | .cmpDate op d₁ d₂ => do
      let v₁ ← evalDateExprOpt E d₁
      let v₂ ← evalDateExprOpt E d₂
      some (op.eval v₁ v₂)

/-- Satisfiability of a full `DateSAT` constraint (`main.tex:541-546`). -/
@[expose] def DateSAT.Satisfiable {α : Type*} (C : Constraint α) : Prop :=
  ∃ E : Env α, evalConstraintOpt E C = some true

mutual

/-- All `INT_VAR` identifiers in a full `DateSAT` `DateExpr`. -/
@[expose] def DateExpr.intVars {α : Type*} : DateExpr α → List α
  | .var _ => []
  | .mkDate y m d => y.intVars ++ m.intVars ++ d.intVars
  | .addPeriod d _ => d.intVars
  | .subPeriod d _ => d.intVars

/-- All `INT_VAR` identifiers in a full `DateSAT` `IntExpr`. -/
@[expose] def IntExpr.intVars {α : Type*} : IntExpr α → List α
  | .lit _ => []
  | .var x => [x]
  | .add e₁ e₂ => e₁.intVars ++ e₂.intVars
  | .sub e₁ e₂ => e₁.intVars ++ e₂.intVars
  | .neg e => e.intVars
  | .mulLeft _ e => e.intVars
  | .mulRight e _ => e.intVars
  | .field d _ => d.intVars

end

mutual

/-- All `DATE_VAR` identifiers in a full `DateSAT` `DateExpr`. -/
@[expose] def DateExpr.dateVars {α : Type*} : DateExpr α → List α
  | .var x => [x]
  | .mkDate y m d => y.dateVars ++ m.dateVars ++ d.dateVars
  | .addPeriod d _ => d.dateVars
  | .subPeriod d _ => d.dateVars

/-- All `DATE_VAR` identifiers in a full `DateSAT` `IntExpr`. -/
@[expose] def IntExpr.dateVars {α : Type*} : IntExpr α → List α
  | .lit _ => []
  | .var _ => []
  | .add e₁ e₂ => e₁.dateVars ++ e₂.dateVars
  | .sub e₁ e₂ => e₁.dateVars ++ e₂.dateVars
  | .neg e => e.dateVars
  | .mulLeft _ e => e.dateVars
  | .mulRight e _ => e.dateVars
  | .field d _ => d.dateVars

end

/-- All `INT_VAR` identifiers in a full `DateSAT` `Constraint`. -/
@[expose] def Constraint.intVars {α : Type*} : Constraint α → List α
  | .tt => []
  | .ff => []
  | .var _ => []
  | .not c => c.intVars
  | .and c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .or c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .imp c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .beq c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .bne c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .cmpInt _ e₁ e₂ => e₁.intVars ++ e₂.intVars
  | .cmpDate _ d₁ d₂ => d₁.intVars ++ d₂.intVars

/-- All `BOOL_VAR` identifiers in a full `DateSAT` `Constraint`. -/
@[expose] def Constraint.boolVars {α : Type*} : Constraint α → List α
  | .tt => []
  | .ff => []
  | .var x => [x]
  | .not c => c.boolVars
  | .and c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .or c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .imp c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .beq c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .bne c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .cmpInt _ _ _ => []
  | .cmpDate _ _ _ => []

/-- All `DATE_VAR` identifiers in a full `DateSAT` `Constraint`. -/
@[expose] def Constraint.dateVars {α : Type*} : Constraint α → List α
  | .tt => []
  | .ff => []
  | .var _ => []
  | .not c => c.dateVars
  | .and c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .or c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .imp c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .beq c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .bne c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .cmpInt _ e₁ e₂ => e₁.dateVars ++ e₂.dateVars
  | .cmpDate _ d₁ d₂ => d₁.dateVars ++ d₂.dateVars

/-- A full `DateSAT` constraint is sort-consistent if no identifier is used with two different
sorts (`INT_VAR`, `BOOL_VAR`, `DATE_VAR`). -/
@[expose] def Constraint.SortConsistent {α : Type*} (C : Constraint α) : Prop :=
  (∀ x ∈ C.intVars, x ∉ C.boolVars ∧ x ∉ C.dateVars) ∧
  (∀ y ∈ C.boolVars, y ∉ C.dateVars)

instance instDecidableConstraintSortConsistent {α : Type*} [DecidableEq α] (C : Constraint α) :
    Decidable C.SortConsistent :=
  inferInstanceAs (Decidable
    ((∀ x ∈ C.intVars, x ∉ C.boolVars ∧ x ∉ C.dateVars) ∧
      (∀ y ∈ C.boolVars, y ∉ C.dateVars)))

/-! ## Bounded Instances (`sec:bounding`, `main.tex:550-555`) -/

/-- Default lower bound `lb = |1900, 3, 1|` (`main.tex:554`). -/
@[expose] def defaultLB : Date := ⟨⟨1900, 3, 1⟩, by decide⟩

/-- Default upper bound `ub = |2100, 2, 28|` (`main.tex:554`). -/
@[expose] def defaultUB : Date := ⟨⟨2100, 2, 28⟩, by decide⟩

mutual

/-- All subexpressions of `Date` sort occurring in a `DateExpr`. -/
@[expose] def dateSubexprsDate {α : Type*} : DateExpr α → List (DateExpr α)
  | e@(.var _) => [e]
  | e@(.mkDate y m d) => e :: (dateSubexprsInt y ++ dateSubexprsInt m ++ dateSubexprsInt d)
  | e@(.addPeriod d _) => e :: dateSubexprsDate d
  | e@(.subPeriod d _) => e :: dateSubexprsDate d

/-- All subexpressions of `Date` sort occurring in an `IntExpr`. -/
@[expose] def dateSubexprsInt {α : Type*} : IntExpr α → List (DateExpr α)
  | .lit _ => []
  | .var _ => []
  | .add e₁ e₂ => dateSubexprsInt e₁ ++ dateSubexprsInt e₂
  | .sub e₁ e₂ => dateSubexprsInt e₁ ++ dateSubexprsInt e₂
  | .neg e => dateSubexprsInt e
  | .mulLeft _ e => dateSubexprsInt e
  | .mulRight e _ => dateSubexprsInt e
  | .field d _ => dateSubexprsDate d

end

/-- All subexpressions `ℰ` of `Date` sort occurring in a `Constraint` (`main.tex:553`). -/
@[expose] def dateSubexprs {α : Type*} : Constraint α → List (DateExpr α)
  | .tt => []
  | .ff => []
  | .var _ => []
  | .not c => dateSubexprs c
  | .and c₁ c₂ => dateSubexprs c₁ ++ dateSubexprs c₂
  | .or c₁ c₂ => dateSubexprs c₁ ++ dateSubexprs c₂
  | .imp c₁ c₂ => dateSubexprs c₁ ++ dateSubexprs c₂
  | .beq c₁ c₂ => dateSubexprs c₁ ++ dateSubexprs c₂
  | .bne c₁ c₂ => dateSubexprs c₁ ++ dateSubexprs c₂
  | .cmpInt _ e₁ e₂ => dateSubexprsInt e₁ ++ dateSubexprsInt e₂
  | .cmpDate _ d₁ d₂ => dateSubexprsDate d₁ ++ dateSubexprsDate d₂

/-- Construct the bounded instance `DateSAT^[lb, ub]` by conjoining `lb ≤ e ∧ e ≤ ub` for every
`Date`-sorted subexpression `e ∈ ℰ` (`sec:bounding`, `main.tex:553`). -/
@[expose] def boundConstraint {α : Type*} (lb ub : Date) (C : Constraint α) : Constraint α :=
  let lbE : DateExpr α := .mkDate (.lit lb.year) (.lit lb.month) (.lit lb.day)
  let ubE : DateExpr α := .mkDate (.lit ub.year) (.lit ub.month) (.lit ub.day)
  (dateSubexprs C).foldl (fun acc e ↦ .and acc (.and (.cmpDate .le lbE e) (.cmpDate .le e ubE))) C

/-! ## Restricted Core Language `DateSAT#` (Section 4.6, `main.tex:651-665`) -/

/-- Date expressions of `DateSAT#`: only constant date literals `Date(y, m, d)` (`main.tex:651`). -/
inductive SharpDateExpr (α : Type*) where
  | var (x : α)
  | lit (y m d : ℤ)
  | addPeriod (d : SharpDateExpr α) (p : PeriodExpr)
  | subPeriod (d : SharpDateExpr α) (p : PeriodExpr)
  deriving DecidableEq, Repr

/-- Linear integer expressions of `DateSAT#`. -/
inductive SharpIntExpr (α : Type*) where
  | lit (n : ℤ)
  | var (x : α)
  | add (e₁ e₂ : SharpIntExpr α)
  | sub (e₁ e₂ : SharpIntExpr α)
  | neg (e : SharpIntExpr α)
  | mulLeft (k : ℤ) (e : SharpIntExpr α)
  | mulRight (e : SharpIntExpr α) (k : ℤ)
  | field (d : SharpDateExpr α) (f : DateField)
  deriving DecidableEq, Repr

/-- Boolean constraints of `DateSAT#` with relational operators `<` and `=` (`main.tex:651`). -/
inductive SharpConstraint (α : Type*) where
  | tt
  | ff
  | var (x : α)
  | not (c : SharpConstraint α)
  | and (c₁ c₂ : SharpConstraint α)
  | or (c₁ c₂ : SharpConstraint α)
  | imp (c₁ c₂ : SharpConstraint α)
  | beq (c₁ c₂ : SharpConstraint α)
  | bne (c₁ c₂ : SharpConstraint α)
  | cmpInt (op : SharpCmpOp) (e₁ e₂ : SharpIntExpr α)
  | cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α)
  deriving DecidableEq, Repr

/-! ### Variable Collections, Well-Formedness (Definition 5), and Closure (Definition 6) -/

/-- Well-formedness of a `SharpDateExpr`: every literal `Date(y, m, d)` is valid. -/
@[expose] def SharpDateExpr.WellFormed {α : Type*} : SharpDateExpr α → Prop
  | .var _ => True
  | .lit y m d => ValidDate ⟨y, m, d⟩
  | .addPeriod d _ => d.WellFormed
  | .subPeriod d _ => d.WellFormed

/-- Well-formedness of a `SharpIntExpr`. -/
@[expose] def SharpIntExpr.WellFormed {α : Type*} : SharpIntExpr α → Prop
  | .lit _ => True
  | .var _ => True
  | .add e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed
  | .sub e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed
  | .neg e => e.WellFormed
  | .mulLeft _ e => e.WellFormed
  | .mulRight e _ => e.WellFormed
  | .field d _ => d.WellFormed

/-- **Definition 5 (Well-formedness of `DateSAT#` constraints)** (`main.tex:654-656`):
Every literal expression `Date(y, m, d)` occurring in `C` satisfies `ValidDate ⟨y, m, d⟩`. -/
@[expose] def SharpConstraint.WellFormed {α : Type*} : SharpConstraint α → Prop
  | .tt => True
  | .ff => True
  | .var _ => True
  | .not c => c.WellFormed
  | .and c₁ c₂ => c₁.WellFormed ∧ c₂.WellFormed
  | .or c₁ c₂ => c₁.WellFormed ∧ c₂.WellFormed
  | .imp c₁ c₂ => c₁.WellFormed ∧ c₂.WellFormed
  | .beq c₁ c₂ => c₁.WellFormed ∧ c₂.WellFormed
  | .bne c₁ c₂ => c₁.WellFormed ∧ c₂.WellFormed
  | .cmpInt _ e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed
  | .cmpDate _ d₁ d₂ => d₁.WellFormed ∧ d₂.WellFormed

/-- All `DATE_VAR` identifiers in a `SharpDateExpr`. -/
@[expose] def SharpDateExpr.dateVars {α : Type*} : SharpDateExpr α → List α
  | .var x => [x]
  | .lit _ _ _ => []
  | .addPeriod d _ => d.dateVars
  | .subPeriod d _ => d.dateVars

/-- All `INT_VAR` identifiers in a `SharpIntExpr`. -/
@[expose] def SharpIntExpr.intVars {α : Type*} : SharpIntExpr α → List α
  | .lit _ => []
  | .var x => [x]
  | .add e₁ e₂ => e₁.intVars ++ e₂.intVars
  | .sub e₁ e₂ => e₁.intVars ++ e₂.intVars
  | .neg e => e.intVars
  | .mulLeft _ e => e.intVars
  | .mulRight e _ => e.intVars
  | .field _ _ => []

/-- All `DATE_VAR` identifiers in a `SharpIntExpr`. -/
@[expose] def SharpIntExpr.dateVars {α : Type*} : SharpIntExpr α → List α
  | .lit _ => []
  | .var _ => []
  | .add e₁ e₂ => e₁.dateVars ++ e₂.dateVars
  | .sub e₁ e₂ => e₁.dateVars ++ e₂.dateVars
  | .neg e => e.dateVars
  | .mulLeft _ e => e.dateVars
  | .mulRight e _ => e.dateVars
  | .field d _ => d.dateVars

/-- All `INT_VAR` identifiers in a `SharpConstraint`. -/
@[expose] def SharpConstraint.intVars {α : Type*} : SharpConstraint α → List α
  | .tt => []
  | .ff => []
  | .var _ => []
  | .not c => c.intVars
  | .and c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .or c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .imp c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .beq c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .bne c₁ c₂ => c₁.intVars ++ c₂.intVars
  | .cmpInt _ e₁ e₂ => e₁.intVars ++ e₂.intVars
  | .cmpDate _ _ _ => []

/-- All `BOOL_VAR` identifiers in a `SharpConstraint`. -/
@[expose] def SharpConstraint.boolVars {α : Type*} : SharpConstraint α → List α
  | .tt => []
  | .ff => []
  | .var x => [x]
  | .not c => c.boolVars
  | .and c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .or c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .imp c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .beq c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .bne c₁ c₂ => c₁.boolVars ++ c₂.boolVars
  | .cmpInt _ _ _ => []
  | .cmpDate _ _ _ => []

/-- All `DATE_VAR` identifiers in a `SharpConstraint`. -/
@[expose] def SharpConstraint.dateVars {α : Type*} : SharpConstraint α → List α
  | .tt => []
  | .ff => []
  | .var _ => []
  | .not c => c.dateVars
  | .and c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .or c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .imp c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .beq c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .bne c₁ c₂ => c₁.dateVars ++ c₂.dateVars
  | .cmpInt _ e₁ e₂ => e₁.dateVars ++ e₂.dateVars
  | .cmpDate _ d₁ d₂ => d₁.dateVars ++ d₂.dateVars

/-- **Definition 6 (Closed `DateSAT#` constraints)** (`main.tex:659-661`):
A well-formed `DateSAT#` constraint `C` is closed with respect to environment `E` if
(i) every `INT_VAR` maps to an integer value, (ii) every `BOOL_VAR` maps to a boolean value,
and (iii) every `DATE_VAR` maps to a valid date. -/
@[expose] def SharpConstraint.Closed {α : Type*} (E : Env α) (C : SharpConstraint α) : Prop :=
  C.WellFormed ∧
  (∀ x ∈ C.intVars, ∃ n : ℤ, E x = some (.int n)) ∧
  (∀ y ∈ C.boolVars, ∃ b : Bool, E y = some (.bool b)) ∧
  (∀ z ∈ C.dateVars, ∃ r : RawDate, E z = some (.date r) ∧ ValidDate r)

/-- A `DateSAT#` constraint is sort-consistent if no identifier is used with two different sorts. -/
@[expose] def SharpConstraint.SortConsistent {α : Type*} (C : SharpConstraint α) : Prop :=
  (∀ x ∈ C.intVars, x ∉ C.boolVars ∧ x ∉ C.dateVars) ∧
  (∀ y ∈ C.boolVars, y ∉ C.dateVars)

instance instDecidableSortConsistent {α : Type*} [DecidableEq α] (C : SharpConstraint α) :
    Decidable C.SortConsistent :=
  inferInstanceAs (Decidable
    ((∀ x ∈ C.intVars, x ∉ C.boolVars ∧ x ∉ C.dateVars) ∧
      (∀ y ∈ C.boolVars, y ∉ C.dateVars)))

theorem SharpConstraint.Closed.sortConsistent {α : Type*} {E : Env α} {C : SharpConstraint α}
    (h : C.Closed E) : C.SortConsistent := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun y hy hz ↦ ?_⟩
  · intro hb
    obtain ⟨n, hn⟩ := h.2.1 x hx
    obtain ⟨b, hb'⟩ := h.2.2.1 x hb
    rw [hn] at hb'
    cases hb'
  · intro hd
    obtain ⟨n, hn⟩ := h.2.1 x hx
    obtain ⟨r, hr, _⟩ := h.2.2.2 x hd
    rw [hn] at hr
    cases hr
  · obtain ⟨b, hb⟩ := h.2.2.1 y hy
    obtain ⟨r, hr, _⟩ := h.2.2.2 y hz
    rw [hb] at hr
    cases hr

/-! ### Direct Semantic Evaluation of `DateSAT#` (Figure 3 / Theorem 1 Semantics) -/

/-- Lookup an integer variable in `E`, defaulting to `0` when absent. -/
@[expose] def Env.getInt {α : Type*} (E : Env α) (x : α) : ℤ :=
  match E x with
  | some (.int n) => n
  | _ => 0

/-- Lookup a boolean variable in `E`, defaulting to `false` when absent. -/
@[expose] def Env.getBool {α : Type*} (E : Env α) (x : α) : Bool :=
  match E x with
  | some (.bool b) => b
  | _ => false

/-- Lookup the raw date triple assigned to `x` in `E`, falling back to the invalid sentinel
`⟨0, 0, 0⟩` when `x` is absent or bound to a non-date value. -/
@[expose] def Env.getRawDate {α : Type*} (E : Env α) (x : α) : RawDate :=
  match E x with
  | some (.date r) => r
  | _ => ⟨0, 0, 0⟩

/-- Lookup a valid date variable in `E`, defaulting to `epochDate` when absent or invalid. -/
@[expose] def Env.getDate {α : Type*} (E : Env α) (x : α) : Date :=
  match E x with
  | some (.date r) => if h : ValidDate r then ⟨r, h⟩ else epochDate
  | _ => epochDate

/-- Direct semantic evaluation of a `SharpDateExpr` using the normalized `addPeriod` of
Definition 4 / Theorem 1. -/
@[expose] def evalSharpDate {α : Type*} (E : Env α) : SharpDateExpr α → Date
  | .var x => E.getDate x
  | .lit y m d => if h : ValidDate ⟨y, m, d⟩ then ⟨⟨y, m, d⟩, h⟩ else epochDate
  | .addPeriod d p => addPeriod (evalSharpDate E d) (evalPeriodExpr p)
  | .subPeriod d p => addPeriod (evalSharpDate E d) (-(evalPeriodExpr p))

/-- Direct semantic evaluation of a `SharpIntExpr`. -/
@[expose] def evalSharpInt {α : Type*} (E : Env α) : SharpIntExpr α → ℤ
  | .lit n => n
  | .var x => E.getInt x
  | .add e₁ e₂ => evalSharpInt E e₁ + evalSharpInt E e₂
  | .sub e₁ e₂ => evalSharpInt E e₁ - evalSharpInt E e₂
  | .neg e => -evalSharpInt E e
  | .mulLeft k e => k * evalSharpInt E e
  | .mulRight e k => evalSharpInt E e * k
  | .field d f => f.ofDate (evalSharpDate E d)

/-- Direct semantic evaluation of a `SharpConstraint` on the Figure 3 semantics. -/
@[expose] def evalSharpConstraint {α : Type*} (E : Env α) : SharpConstraint α → Bool
  | .tt => true
  | .ff => false
  | .var x => E.getBool x
  | .not c => !(evalSharpConstraint E c)
  | .and c₁ c₂ => evalSharpConstraint E c₁ && evalSharpConstraint E c₂
  | .or c₁ c₂ => evalSharpConstraint E c₁ || evalSharpConstraint E c₂
  | .imp c₁ c₂ => !(evalSharpConstraint E c₁) || evalSharpConstraint E c₂
  | .beq c₁ c₂ => evalSharpConstraint E c₁ == evalSharpConstraint E c₂
  | .bne c₁ c₂ => evalSharpConstraint E c₁ != evalSharpConstraint E c₂
  | .cmpInt op e₁ e₂ => op.eval (evalSharpInt E e₁) (evalSharpInt E e₂)
  | .cmpDate op d₁ d₂ => op.eval (evalSharpDate E d₁) (evalSharpDate E d₂)

/-- Satisfiability of a `DateSAT#` constraint under the Figure 3 semantics:
there exists a closing environment `E` (Definition 6) making `evalSharpConstraint E C = true`. -/
@[expose] def SharpConstraint.Satisfiable {α : Type*} (C : SharpConstraint α) : Prop :=
  ∃ E : Env α, C.Closed E ∧ evalSharpConstraint E C = true

theorem SharpConstraint.satisfiable_iff {α : Type*} (C : SharpConstraint α) :
    C.Satisfiable ↔ ∃ E : Env α, C.Closed E ∧ evalSharpConstraint E C = true :=
  Iff.rfl

/-! ## Semantic API Lemmas -/

section SemanticAPI

variable {α : Type*}

@[simp] theorem CmpOp.eval_lt [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (a b : α) : CmpOp.lt.eval a b = decide (a < b) := rfl

@[simp] theorem CmpOp.eval_le [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (a b : α) : CmpOp.le.eval a b = decide (a ≤ b) := rfl

@[simp] theorem CmpOp.eval_gt [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (a b : α) : CmpOp.gt.eval a b = decide (a > b) := rfl

@[simp] theorem CmpOp.eval_ge [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (a b : α) : CmpOp.ge.eval a b = decide (a ≥ b) := rfl

@[simp] theorem CmpOp.eval_eq [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (a b : α) : CmpOp.eq.eval a b = decide (a = b) := rfl

@[simp] theorem CmpOp.eval_ne [LinearOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (a b : α) : CmpOp.ne.eval a b = decide (a ≠ b) := rfl

@[simp] theorem SharpCmpOp.eval_lt [LinearOrder α] [DecidableEq α] [DecidableLT α] (a b : α) :
    SharpCmpOp.lt.eval a b = decide (a < b) := rfl

@[simp] theorem SharpCmpOp.eval_eq [LinearOrder α] [DecidableEq α] [DecidableLT α] (a b : α) :
    SharpCmpOp.eq.eval a b = decide (a = b) := rfl

@[simp] theorem DateField.ofRaw_year (r : RawDate) : DateField.year.ofRaw r = r.year := rfl
@[simp] theorem DateField.ofRaw_month (r : RawDate) : DateField.month.ofRaw r = r.month := rfl
@[simp] theorem DateField.ofRaw_day (r : RawDate) : DateField.day.ofRaw r = r.day := rfl

@[simp] theorem DateField.ofDate_year (d : Date) : DateField.year.ofDate d = d.year := rfl
@[simp] theorem DateField.ofDate_month (d : Date) : DateField.month.ofDate d = d.month := rfl
@[simp] theorem DateField.ofDate_day (d : Date) : DateField.day.ofDate d = d.day := rfl

theorem DateField.ofDate_eq_ofRaw (f : DateField) (d : Date) : f.ofDate d = f.ofRaw d.toRaw := rfl

@[simp] theorem evalPeriodExpr_lit (y m d : ℤ) : evalPeriodExpr (.lit y m d) = ⟨y, m, d⟩ := rfl
@[simp] theorem evalPeriodExpr_add (p₁ p₂ : PeriodExpr) :
    evalPeriodExpr (.add p₁ p₂) = evalPeriodExpr p₁ + evalPeriodExpr p₂ := rfl
@[simp] theorem evalPeriodExpr_sub (p₁ p₂ : PeriodExpr) :
    evalPeriodExpr (.sub p₁ p₂) = evalPeriodExpr p₁ - evalPeriodExpr p₂ := rfl
@[simp] theorem evalPeriodExpr_mulLeft (k : ℤ) (p : PeriodExpr) :
    evalPeriodExpr (.mulLeft k p) = k • evalPeriodExpr p := rfl
@[simp] theorem evalPeriodExpr_mulRight (p : PeriodExpr) (k : ℤ) :
    evalPeriodExpr (.mulRight p k) = k • evalPeriodExpr p := rfl

@[simp] theorem evalDateExprOpt_var (E : Env α) (x : α) :
    evalDateExprOpt E (.var x) =
      match E x with
      | some (.date r) => if h : ValidDate r then some ⟨r, h⟩ else none
      | _ => none := rfl

@[simp] theorem evalDateExprOpt_mkDate (E : Env α) (y m d : IntExpr α) :
    evalDateExprOpt E (.mkDate y m d) =
      (do
        let yv ← evalIntExprOpt E y
        let mv ← evalIntExprOpt E m
        let dv ← evalIntExprOpt E d
        if h : ValidDate ⟨yv, mv, dv⟩ then some ⟨⟨yv, mv, dv⟩, h⟩ else none) := rfl

@[simp] theorem evalDateExprOpt_addPeriod (E : Env α) (d : DateExpr α) (p : PeriodExpr) :
    evalDateExprOpt E (.addPeriod d p) =
      (evalDateExprOpt E d).map (fun dv ↦ addPeriod dv (evalPeriodExpr p)) := rfl

@[simp] theorem evalDateExprOpt_subPeriod (E : Env α) (d : DateExpr α) (p : PeriodExpr) :
    evalDateExprOpt E (.subPeriod d p) =
      (evalDateExprOpt E d).map (fun dv ↦ addPeriod dv (-(evalPeriodExpr p))) := rfl

@[simp] theorem evalIntExprOpt_lit (E : Env α) (n : ℤ) :
    evalIntExprOpt E (.lit n) = some n := rfl

@[simp] theorem evalIntExprOpt_var (E : Env α) (x : α) :
    evalIntExprOpt E (.var x) =
      match E x with
      | some (.int n) => some n
      | _ => none := rfl

@[simp] theorem evalIntExprOpt_add (E : Env α) (e₁ e₂ : IntExpr α) :
    evalIntExprOpt E (.add e₁ e₂) =
      (do let v₁ ← evalIntExprOpt E e₁; let v₂ ← evalIntExprOpt E e₂; some (v₁ + v₂)) := rfl

@[simp] theorem evalIntExprOpt_sub (E : Env α) (e₁ e₂ : IntExpr α) :
    evalIntExprOpt E (.sub e₁ e₂) =
      (do let v₁ ← evalIntExprOpt E e₁; let v₂ ← evalIntExprOpt E e₂; some (v₁ - v₂)) := rfl

@[simp] theorem evalIntExprOpt_neg (E : Env α) (e : IntExpr α) :
    evalIntExprOpt E (.neg e) = (evalIntExprOpt E e).map (-·) := rfl

@[simp] theorem evalIntExprOpt_mulLeft (E : Env α) (k : ℤ) (e : IntExpr α) :
    evalIntExprOpt E (.mulLeft k e) = (evalIntExprOpt E e).map (k * ·) := rfl

@[simp] theorem evalIntExprOpt_mulRight (E : Env α) (e : IntExpr α) (k : ℤ) :
    evalIntExprOpt E (.mulRight e k) = (evalIntExprOpt E e).map (· * k) := rfl

@[simp] theorem evalIntExprOpt_field (E : Env α) (d : DateExpr α) (f : DateField) :
    evalIntExprOpt E (.field d f) = (evalDateExprOpt E d).map f.ofDate := rfl

@[simp] theorem evalConstraintOpt_tt (E : Env α) : evalConstraintOpt E .tt = some true := rfl
@[simp] theorem evalConstraintOpt_ff (E : Env α) : evalConstraintOpt E .ff = some false := rfl

@[simp] theorem evalConstraintOpt_var (E : Env α) (x : α) :
    evalConstraintOpt E (.var x) =
      match E x with
      | some (.bool b) => some b
      | _ => none := rfl

@[simp] theorem evalConstraintOpt_not (E : Env α) (c : Constraint α) :
    evalConstraintOpt E (.not c) = (evalConstraintOpt E c).map (!·) := rfl

@[simp] theorem evalConstraintOpt_and (E : Env α) (c₁ c₂ : Constraint α) :
    evalConstraintOpt E (.and c₁ c₂) =
      (do let b₁ ← evalConstraintOpt E c₁; let b₂ ← evalConstraintOpt E c₂; some (b₁ && b₂)) := rfl

@[simp] theorem evalConstraintOpt_or (E : Env α) (c₁ c₂ : Constraint α) :
    evalConstraintOpt E (.or c₁ c₂) =
      (do let b₁ ← evalConstraintOpt E c₁; let b₂ ← evalConstraintOpt E c₂; some (b₁ || b₂)) := rfl

@[simp] theorem evalConstraintOpt_imp (E : Env α) (c₁ c₂ : Constraint α) :
    evalConstraintOpt E (.imp c₁ c₂) =
      (do let b₁ ← evalConstraintOpt E c₁; let b₂ ← evalConstraintOpt E c₂
          some (!b₁ || b₂)) := rfl

@[simp] theorem evalConstraintOpt_beq (E : Env α) (c₁ c₂ : Constraint α) :
    evalConstraintOpt E (.beq c₁ c₂) =
      (do let b₁ ← evalConstraintOpt E c₁; let b₂ ← evalConstraintOpt E c₂
          some (b₁ == b₂)) := rfl

@[simp] theorem evalConstraintOpt_bne (E : Env α) (c₁ c₂ : Constraint α) :
    evalConstraintOpt E (.bne c₁ c₂) =
      (do let b₁ ← evalConstraintOpt E c₁; let b₂ ← evalConstraintOpt E c₂
          some (b₁ != b₂)) := rfl

@[simp] theorem evalConstraintOpt_cmpInt (E : Env α) (op : CmpOp) (e₁ e₂ : IntExpr α) :
    evalConstraintOpt E (.cmpInt op e₁ e₂) =
      (do let v₁ ← evalIntExprOpt E e₁; let v₂ ← evalIntExprOpt E e₂; some (op.eval v₁ v₂)) := rfl

@[simp] theorem evalConstraintOpt_cmpDate (E : Env α) (op : CmpOp) (d₁ d₂ : DateExpr α) :
    evalConstraintOpt E (.cmpDate op d₁ d₂) =
      (do let v₁ ← evalDateExprOpt E d₁; let v₂ ← evalDateExprOpt E d₂
          some (op.eval v₁ v₂)) := rfl

theorem DateSAT.satisfiable_iff (C : Constraint α) :
    DateSAT.Satisfiable C ↔ ∃ E : Env α, evalConstraintOpt E C = some true := Iff.rfl

@[simp] theorem DateExpr.intVars_var (x : α) : (DateExpr.var x).intVars = [] := rfl
@[simp] theorem DateExpr.intVars_mkDate (y m d : IntExpr α) :
    (DateExpr.mkDate y m d).intVars = y.intVars ++ m.intVars ++ d.intVars := rfl
@[simp] theorem DateExpr.intVars_addPeriod (d : DateExpr α) (p : PeriodExpr) :
    (d.addPeriod p).intVars = d.intVars := rfl
@[simp] theorem DateExpr.intVars_subPeriod (d : DateExpr α) (p : PeriodExpr) :
    (d.subPeriod p).intVars = d.intVars := rfl

@[simp] theorem DateExpr.dateVars_var (x : α) : (DateExpr.var x).dateVars = [x] := rfl
@[simp] theorem DateExpr.dateVars_mkDate (y m d : IntExpr α) :
    (DateExpr.mkDate y m d).dateVars = y.dateVars ++ m.dateVars ++ d.dateVars := rfl
@[simp] theorem DateExpr.dateVars_addPeriod (d : DateExpr α) (p : PeriodExpr) :
    (d.addPeriod p).dateVars = d.dateVars := rfl
@[simp] theorem DateExpr.dateVars_subPeriod (d : DateExpr α) (p : PeriodExpr) :
    (d.subPeriod p).dateVars = d.dateVars := rfl

@[simp] theorem IntExpr.intVars_lit (n : ℤ) : (IntExpr.lit n : IntExpr α).intVars = [] := rfl
@[simp] theorem IntExpr.intVars_var (x : α) : (IntExpr.var x).intVars = [x] := rfl
@[simp] theorem IntExpr.intVars_add (e₁ e₂ : IntExpr α) :
    (e₁.add e₂).intVars = e₁.intVars ++ e₂.intVars := rfl
@[simp] theorem IntExpr.intVars_sub (e₁ e₂ : IntExpr α) :
    (e₁.sub e₂).intVars = e₁.intVars ++ e₂.intVars := rfl
@[simp] theorem IntExpr.intVars_neg (e : IntExpr α) : e.neg.intVars = e.intVars := rfl
@[simp] theorem IntExpr.intVars_mulLeft (k : ℤ) (e : IntExpr α) :
    (IntExpr.mulLeft k e).intVars = e.intVars := rfl
@[simp] theorem IntExpr.intVars_mulRight (e : IntExpr α) (k : ℤ) :
    (e.mulRight k).intVars = e.intVars := rfl
@[simp] theorem IntExpr.intVars_field (d : DateExpr α) (f : DateField) :
    (IntExpr.field d f).intVars = d.intVars := rfl

@[simp] theorem IntExpr.dateVars_lit (n : ℤ) : (IntExpr.lit n : IntExpr α).dateVars = [] := rfl
@[simp] theorem IntExpr.dateVars_var (x : α) : (IntExpr.var x).dateVars = [] := rfl
@[simp] theorem IntExpr.dateVars_add (e₁ e₂ : IntExpr α) :
    (e₁.add e₂).dateVars = e₁.dateVars ++ e₂.dateVars := rfl
@[simp] theorem IntExpr.dateVars_sub (e₁ e₂ : IntExpr α) :
    (e₁.sub e₂).dateVars = e₁.dateVars ++ e₂.dateVars := rfl
@[simp] theorem IntExpr.dateVars_neg (e : IntExpr α) : e.neg.dateVars = e.dateVars := rfl
@[simp] theorem IntExpr.dateVars_mulLeft (k : ℤ) (e : IntExpr α) :
    (IntExpr.mulLeft k e).dateVars = e.dateVars := rfl
@[simp] theorem IntExpr.dateVars_mulRight (e : IntExpr α) (k : ℤ) :
    (e.mulRight k).dateVars = e.dateVars := rfl
@[simp] theorem IntExpr.dateVars_field (d : DateExpr α) (f : DateField) :
    (IntExpr.field d f).dateVars = d.dateVars := rfl

@[simp] theorem Constraint.intVars_tt : (Constraint.tt : Constraint α).intVars = [] := rfl
@[simp] theorem Constraint.intVars_ff : (Constraint.ff : Constraint α).intVars = [] := rfl
@[simp] theorem Constraint.intVars_var (x : α) : (Constraint.var x).intVars = [] := rfl
@[simp] theorem Constraint.intVars_not (c : Constraint α) : c.not.intVars = c.intVars := rfl
@[simp] theorem Constraint.intVars_and (c₁ c₂ : Constraint α) :
    (c₁.and c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem Constraint.intVars_or (c₁ c₂ : Constraint α) :
    (c₁.or c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem Constraint.intVars_imp (c₁ c₂ : Constraint α) :
    (c₁.imp c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem Constraint.intVars_beq (c₁ c₂ : Constraint α) :
    (c₁.beq c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem Constraint.intVars_bne (c₁ c₂ : Constraint α) :
    (c₁.bne c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem Constraint.intVars_cmpInt (op : CmpOp) (e₁ e₂ : IntExpr α) :
    (Constraint.cmpInt op e₁ e₂).intVars = e₁.intVars ++ e₂.intVars := rfl
@[simp] theorem Constraint.intVars_cmpDate (op : CmpOp) (d₁ d₂ : DateExpr α) :
    (Constraint.cmpDate op d₁ d₂).intVars = d₁.intVars ++ d₂.intVars := rfl

@[simp] theorem Constraint.boolVars_tt : (Constraint.tt : Constraint α).boolVars = [] := rfl
@[simp] theorem Constraint.boolVars_ff : (Constraint.ff : Constraint α).boolVars = [] := rfl
@[simp] theorem Constraint.boolVars_var (x : α) : (Constraint.var x).boolVars = [x] := rfl
@[simp] theorem Constraint.boolVars_not (c : Constraint α) : c.not.boolVars = c.boolVars := rfl
@[simp] theorem Constraint.boolVars_and (c₁ c₂ : Constraint α) :
    (c₁.and c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem Constraint.boolVars_or (c₁ c₂ : Constraint α) :
    (c₁.or c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem Constraint.boolVars_imp (c₁ c₂ : Constraint α) :
    (c₁.imp c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem Constraint.boolVars_beq (c₁ c₂ : Constraint α) :
    (c₁.beq c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem Constraint.boolVars_bne (c₁ c₂ : Constraint α) :
    (c₁.bne c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem Constraint.boolVars_cmpInt (op : CmpOp) (e₁ e₂ : IntExpr α) :
    (Constraint.cmpInt op e₁ e₂).boolVars = [] := rfl
@[simp] theorem Constraint.boolVars_cmpDate (op : CmpOp) (d₁ d₂ : DateExpr α) :
    (Constraint.cmpDate op d₁ d₂).boolVars = [] := rfl

@[simp] theorem Constraint.dateVars_tt : (Constraint.tt : Constraint α).dateVars = [] := rfl
@[simp] theorem Constraint.dateVars_ff : (Constraint.ff : Constraint α).dateVars = [] := rfl
@[simp] theorem Constraint.dateVars_var (x : α) : (Constraint.var x).dateVars = [] := rfl
@[simp] theorem Constraint.dateVars_not (c : Constraint α) : c.not.dateVars = c.dateVars := rfl
@[simp] theorem Constraint.dateVars_and (c₁ c₂ : Constraint α) :
    (c₁.and c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem Constraint.dateVars_or (c₁ c₂ : Constraint α) :
    (c₁.or c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem Constraint.dateVars_imp (c₁ c₂ : Constraint α) :
    (c₁.imp c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem Constraint.dateVars_beq (c₁ c₂ : Constraint α) :
    (c₁.beq c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem Constraint.dateVars_bne (c₁ c₂ : Constraint α) :
    (c₁.bne c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem Constraint.dateVars_cmpInt (op : CmpOp) (e₁ e₂ : IntExpr α) :
    (Constraint.cmpInt op e₁ e₂).dateVars = e₁.dateVars ++ e₂.dateVars := rfl
@[simp] theorem Constraint.dateVars_cmpDate (op : CmpOp) (d₁ d₂ : DateExpr α) :
    (Constraint.cmpDate op d₁ d₂).dateVars = d₁.dateVars ++ d₂.dateVars := rfl

@[simp] theorem SharpDateExpr.dateVars_var (x : α) :
    (SharpDateExpr.var x).dateVars = [x] := rfl
@[simp] theorem SharpDateExpr.dateVars_lit (y m d : ℤ) :
    (SharpDateExpr.lit y m d : SharpDateExpr α).dateVars = [] := rfl
@[simp] theorem SharpDateExpr.dateVars_addPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    (d.addPeriod p).dateVars = d.dateVars := rfl
@[simp] theorem SharpDateExpr.dateVars_subPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    (d.subPeriod p).dateVars = d.dateVars := rfl

@[simp] theorem SharpIntExpr.intVars_lit (n : ℤ) :
    (SharpIntExpr.lit n : SharpIntExpr α).intVars = [] := rfl
@[simp] theorem SharpIntExpr.intVars_var (x : α) :
    (SharpIntExpr.var x).intVars = [x] := rfl
@[simp] theorem SharpIntExpr.intVars_add (e₁ e₂ : SharpIntExpr α) :
    (e₁.add e₂).intVars = e₁.intVars ++ e₂.intVars := rfl
@[simp] theorem SharpIntExpr.intVars_sub (e₁ e₂ : SharpIntExpr α) :
    (e₁.sub e₂).intVars = e₁.intVars ++ e₂.intVars := rfl
@[simp] theorem SharpIntExpr.intVars_neg (e : SharpIntExpr α) :
    e.neg.intVars = e.intVars := rfl
@[simp] theorem SharpIntExpr.intVars_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    (SharpIntExpr.mulLeft k e).intVars = e.intVars := rfl
@[simp] theorem SharpIntExpr.intVars_mulRight (e : SharpIntExpr α) (k : ℤ) :
    (e.mulRight k).intVars = e.intVars := rfl
@[simp] theorem SharpIntExpr.intVars_field (d : SharpDateExpr α) (f : DateField) :
    (SharpIntExpr.field d f).intVars = [] := rfl

@[simp] theorem SharpIntExpr.dateVars_lit (n : ℤ) :
    (SharpIntExpr.lit n : SharpIntExpr α).dateVars = [] := rfl
@[simp] theorem SharpIntExpr.dateVars_var (x : α) :
    (SharpIntExpr.var x).dateVars = [] := rfl
@[simp] theorem SharpIntExpr.dateVars_add (e₁ e₂ : SharpIntExpr α) :
    (e₁.add e₂).dateVars = e₁.dateVars ++ e₂.dateVars := rfl
@[simp] theorem SharpIntExpr.dateVars_sub (e₁ e₂ : SharpIntExpr α) :
    (e₁.sub e₂).dateVars = e₁.dateVars ++ e₂.dateVars := rfl
@[simp] theorem SharpIntExpr.dateVars_neg (e : SharpIntExpr α) :
    e.neg.dateVars = e.dateVars := rfl
@[simp] theorem SharpIntExpr.dateVars_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    (SharpIntExpr.mulLeft k e).dateVars = e.dateVars := rfl
@[simp] theorem SharpIntExpr.dateVars_mulRight (e : SharpIntExpr α) (k : ℤ) :
    (e.mulRight k).dateVars = e.dateVars := rfl
@[simp] theorem SharpIntExpr.dateVars_field (d : SharpDateExpr α) (f : DateField) :
    (SharpIntExpr.field d f).dateVars = d.dateVars := rfl

@[simp] theorem SharpConstraint.intVars_tt :
    (SharpConstraint.tt : SharpConstraint α).intVars = [] := rfl
@[simp] theorem SharpConstraint.intVars_ff :
    (SharpConstraint.ff : SharpConstraint α).intVars = [] := rfl
@[simp] theorem SharpConstraint.intVars_var (x : α) : (SharpConstraint.var x).intVars = [] := rfl
@[simp] theorem SharpConstraint.intVars_not (c : SharpConstraint α) : c.not.intVars = c.intVars :=
  rfl
@[simp] theorem SharpConstraint.intVars_and (c₁ c₂ : SharpConstraint α) :
    (c₁.and c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem SharpConstraint.intVars_or (c₁ c₂ : SharpConstraint α) :
    (c₁.or c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem SharpConstraint.intVars_imp (c₁ c₂ : SharpConstraint α) :
    (c₁.imp c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem SharpConstraint.intVars_beq (c₁ c₂ : SharpConstraint α) :
    (c₁.beq c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem SharpConstraint.intVars_bne (c₁ c₂ : SharpConstraint α) :
    (c₁.bne c₂).intVars = c₁.intVars ++ c₂.intVars := rfl
@[simp] theorem SharpConstraint.intVars_cmpInt (op : SharpCmpOp) (e₁ e₂ : SharpIntExpr α) :
    (SharpConstraint.cmpInt op e₁ e₂).intVars = e₁.intVars ++ e₂.intVars := rfl
@[simp] theorem SharpConstraint.intVars_cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α) :
    (SharpConstraint.cmpDate op d₁ d₂).intVars = [] := rfl

@[simp] theorem SharpConstraint.boolVars_tt :
    (SharpConstraint.tt : SharpConstraint α).boolVars = [] := rfl
@[simp] theorem SharpConstraint.boolVars_ff :
    (SharpConstraint.ff : SharpConstraint α).boolVars = [] := rfl
@[simp] theorem SharpConstraint.boolVars_var (x : α) : (SharpConstraint.var x).boolVars = [x] := rfl
@[simp] theorem SharpConstraint.boolVars_not (c : SharpConstraint α) :
    c.not.boolVars = c.boolVars := rfl
@[simp] theorem SharpConstraint.boolVars_and (c₁ c₂ : SharpConstraint α) :
    (c₁.and c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem SharpConstraint.boolVars_or (c₁ c₂ : SharpConstraint α) :
    (c₁.or c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem SharpConstraint.boolVars_imp (c₁ c₂ : SharpConstraint α) :
    (c₁.imp c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem SharpConstraint.boolVars_beq (c₁ c₂ : SharpConstraint α) :
    (c₁.beq c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem SharpConstraint.boolVars_bne (c₁ c₂ : SharpConstraint α) :
    (c₁.bne c₂).boolVars = c₁.boolVars ++ c₂.boolVars := rfl
@[simp] theorem SharpConstraint.boolVars_cmpInt (op : SharpCmpOp) (e₁ e₂ : SharpIntExpr α) :
    (SharpConstraint.cmpInt op e₁ e₂).boolVars = [] := rfl
@[simp] theorem SharpConstraint.boolVars_cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α) :
    (SharpConstraint.cmpDate op d₁ d₂).boolVars = [] := rfl

@[simp] theorem SharpConstraint.dateVars_tt :
    (SharpConstraint.tt : SharpConstraint α).dateVars = [] := rfl
@[simp] theorem SharpConstraint.dateVars_ff :
    (SharpConstraint.ff : SharpConstraint α).dateVars = [] := rfl
@[simp] theorem SharpConstraint.dateVars_var (x : α) : (SharpConstraint.var x).dateVars = [] := rfl
@[simp] theorem SharpConstraint.dateVars_not (c : SharpConstraint α) :
    c.not.dateVars = c.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_and (c₁ c₂ : SharpConstraint α) :
    (c₁.and c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_or (c₁ c₂ : SharpConstraint α) :
    (c₁.or c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_imp (c₁ c₂ : SharpConstraint α) :
    (c₁.imp c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_beq (c₁ c₂ : SharpConstraint α) :
    (c₁.beq c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_bne (c₁ c₂ : SharpConstraint α) :
    (c₁.bne c₂).dateVars = c₁.dateVars ++ c₂.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_cmpInt (op : SharpCmpOp) (e₁ e₂ : SharpIntExpr α) :
    (SharpConstraint.cmpInt op e₁ e₂).dateVars = e₁.dateVars ++ e₂.dateVars := rfl
@[simp] theorem SharpConstraint.dateVars_cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α) :
    (SharpConstraint.cmpDate op d₁ d₂).dateVars = d₁.dateVars ++ d₂.dateVars := rfl

theorem SharpDateExpr.wellFormed_lit_iff (y m d : ℤ) :
    (SharpDateExpr.lit y m d : SharpDateExpr α).WellFormed ↔ ValidDate ⟨y, m, d⟩ := Iff.rfl

theorem SharpConstraint.wellFormed_and_iff (c₁ c₂ : SharpConstraint α) :
    (c₁.and c₂).WellFormed ↔ c₁.WellFormed ∧ c₂.WellFormed := Iff.rfl

theorem SharpConstraint.closed_iff (E : Env α) (C : SharpConstraint α) :
    C.Closed E ↔
      C.WellFormed ∧
      (∀ x ∈ C.intVars, ∃ n : ℤ, E x = some (.int n)) ∧
      (∀ y ∈ C.boolVars, ∃ b : Bool, E y = some (.bool b)) ∧
      (∀ z ∈ C.dateVars, ∃ r : RawDate, E z = some (.date r) ∧ ValidDate r) := Iff.rfl

theorem Env.getInt_of_eq {E : Env α} {x : α} {n : ℤ} (h : E x = some (.int n)) :
    E.getInt x = n := by
  unfold Env.getInt; rw [h]

theorem Env.getBool_of_eq {E : Env α} {x : α} {b : Bool} (h : E x = some (.bool b)) :
    E.getBool x = b := by
  unfold Env.getBool; rw [h]

theorem Env.getRawDate_of_eq {E : Env α} {x : α} {r : RawDate} (h : E x = some (.date r)) :
    E.getRawDate x = r := by
  unfold Env.getRawDate; rw [h]

theorem Env.getDate_of_eq {E : Env α} {x : α} {r : RawDate} (h : E x = some (.date r))
    (hv : ValidDate r) :
    E.getDate x = ⟨r, hv⟩ := by
  unfold Env.getDate; rw [h]; dsimp only; rw [dite_eq_left hv]

theorem Env.getInt_congr {E₁ E₂ : Env α} {x : α} (h : E₁ x = E₂ x) :
    E₁.getInt x = E₂.getInt x := by
  unfold Env.getInt; rw [h]

theorem Env.getBool_congr {E₁ E₂ : Env α} {x : α} (h : E₁ x = E₂ x) :
    E₁.getBool x = E₂.getBool x := by
  unfold Env.getBool; rw [h]

theorem Env.getDate_congr {E₁ E₂ : Env α} {x : α} (h : E₁ x = E₂ x) :
    E₁.getDate x = E₂.getDate x := by
  unfold Env.getDate; rw [h]

@[simp] theorem evalSharpDate_var (E : Env α) (x : α) :
    evalSharpDate E (.var x) = E.getDate x := rfl
@[simp] theorem evalSharpDate_lit (E : Env α) (y m d : ℤ) :
    evalSharpDate E (.lit y m d) =
      if h : ValidDate ⟨y, m, d⟩ then ⟨⟨y, m, d⟩, h⟩ else epochDate := rfl
@[simp] theorem evalSharpDate_addPeriod (E : Env α) (d : SharpDateExpr α) (p : PeriodExpr) :
    evalSharpDate E (.addPeriod d p) = addPeriod (evalSharpDate E d) (evalPeriodExpr p) := rfl
@[simp] theorem evalSharpDate_subPeriod (E : Env α) (d : SharpDateExpr α) (p : PeriodExpr) :
    evalSharpDate E (.subPeriod d p) = addPeriod (evalSharpDate E d) (-(evalPeriodExpr p)) := rfl

@[simp] theorem evalSharpInt_lit (E : Env α) (n : ℤ) : evalSharpInt E (.lit n) = n := rfl
@[simp] theorem evalSharpInt_var (E : Env α) (x : α) : evalSharpInt E (.var x) = E.getInt x := rfl
@[simp] theorem evalSharpInt_add (E : Env α) (e₁ e₂ : SharpIntExpr α) :
    evalSharpInt E (.add e₁ e₂) = evalSharpInt E e₁ + evalSharpInt E e₂ := rfl
@[simp] theorem evalSharpInt_sub (E : Env α) (e₁ e₂ : SharpIntExpr α) :
    evalSharpInt E (.sub e₁ e₂) = evalSharpInt E e₁ - evalSharpInt E e₂ := rfl
@[simp] theorem evalSharpInt_neg (E : Env α) (e : SharpIntExpr α) :
    evalSharpInt E (.neg e) = -evalSharpInt E e := rfl
@[simp] theorem evalSharpInt_mulLeft (E : Env α) (k : ℤ) (e : SharpIntExpr α) :
    evalSharpInt E (.mulLeft k e) = k * evalSharpInt E e := rfl
@[simp] theorem evalSharpInt_mulRight (E : Env α) (e : SharpIntExpr α) (k : ℤ) :
    evalSharpInt E (.mulRight e k) = evalSharpInt E e * k := rfl
@[simp] theorem evalSharpInt_field (E : Env α) (d : SharpDateExpr α) (f : DateField) :
    evalSharpInt E (.field d f) = f.ofDate (evalSharpDate E d) := rfl

@[simp] theorem evalSharpConstraint_tt (E : Env α) : evalSharpConstraint E .tt = true := rfl
@[simp] theorem evalSharpConstraint_ff (E : Env α) : evalSharpConstraint E .ff = false := rfl
@[simp] theorem evalSharpConstraint_var (E : Env α) (x : α) :
    evalSharpConstraint E (.var x) = E.getBool x := rfl
@[simp] theorem evalSharpConstraint_not (E : Env α) (c : SharpConstraint α) :
    evalSharpConstraint E (.not c) = !(evalSharpConstraint E c) := rfl
@[simp] theorem evalSharpConstraint_and (E : Env α) (c₁ c₂ : SharpConstraint α) :
    evalSharpConstraint E (.and c₁ c₂) =
      (evalSharpConstraint E c₁ && evalSharpConstraint E c₂) := rfl
@[simp] theorem evalSharpConstraint_or (E : Env α) (c₁ c₂ : SharpConstraint α) :
    evalSharpConstraint E (.or c₁ c₂) =
      (evalSharpConstraint E c₁ || evalSharpConstraint E c₂) := rfl
@[simp] theorem evalSharpConstraint_imp (E : Env α) (c₁ c₂ : SharpConstraint α) :
    evalSharpConstraint E (.imp c₁ c₂) =
      (!(evalSharpConstraint E c₁) || evalSharpConstraint E c₂) := rfl
@[simp] theorem evalSharpConstraint_beq (E : Env α) (c₁ c₂ : SharpConstraint α) :
    evalSharpConstraint E (.beq c₁ c₂) =
      (evalSharpConstraint E c₁ == evalSharpConstraint E c₂) := rfl
@[simp] theorem evalSharpConstraint_bne (E : Env α) (c₁ c₂ : SharpConstraint α) :
    evalSharpConstraint E (.bne c₁ c₂) =
      (evalSharpConstraint E c₁ != evalSharpConstraint E c₂) := rfl
@[simp] theorem evalSharpConstraint_cmpInt (E : Env α) (op : SharpCmpOp)
    (e₁ e₂ : SharpIntExpr α) :
    evalSharpConstraint E (.cmpInt op e₁ e₂) =
      op.eval (evalSharpInt E e₁) (evalSharpInt E e₂) := rfl
@[simp] theorem evalSharpConstraint_cmpDate (E : Env α) (op : SharpCmpOp)
    (d₁ d₂ : SharpDateExpr α) :
    evalSharpConstraint E (.cmpDate op d₁ d₂) =
      op.eval (evalSharpDate E d₁) (evalSharpDate E d₂) := rfl

end SemanticAPI

end Papers.arxiv_2605_25180
