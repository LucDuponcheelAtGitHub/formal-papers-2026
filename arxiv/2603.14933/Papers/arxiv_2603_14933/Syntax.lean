module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Finset.Union

/-!
# Types, Higher-Order Terms, and Quantifier-Free Propositions

This module formalizes the type theory and term syntax of Section 2 of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`):

- Simple types `Ty` generated from individual type `ι`, null type `□`, products, and arrows.
- Intrinsically well-typed `L⁺`-terms (`Term L Γ U`) using typed de Bruijn indices (`Var Γ U`)
  for `λ`-bound variables and `ℕ`-indexed names (`fvar`) for free first-order individual variables,
  mutually recursive with quantifier-free propositions (`QfProp L Γ`).
- Canonical embeddings of Mathlib's `FirstOrder.Language.Term` into `Term L Γ .iota`.
- Context renaming, weakening, simultaneous de Bruijn substitution (`subst`, `subst0`), free
  individual variables (`freeIndVars`), and Proposition 1 (`type_inhabited`,
  `main.tex:440-446`).
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

/-- Simple types generated from the individual type `ι`, null type `□`, products, and function
spaces (`main.tex:356`). -/
inductive Ty : Type where
  /-- Individual type `ι`. -/
  | iota : Ty
  /-- Null type `□`. -/
  | box : Ty
  /-- Product type `U × V`. -/
  | prod : Ty → Ty → Ty
  /-- Function type `U → V`. -/
  | arrow : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Typed de Bruijn index into a typing context `Γ : List Ty`. -/
inductive Var : List Ty → Ty → Type where
  /-- Most recently bound variable. -/
  | vz : ∀ {Γ U}, Var (U :: Γ) U
  /-- Shift into an outer typing context. -/
  | vs : ∀ {Γ U V}, Var Γ U → Var (V :: Γ) U
  deriving DecidableEq

/-- Elimination principle for a typed de Bruijn index in the empty typing context. -/
@[expose]
def Var.elim0 {α : Sort*} {U : Ty} (x : Var [] U) : α :=
  nomatch x

mutual
  /-- Intrinsically well-typed `L⁺`-terms in typing context `Γ` of type `U` (`main.tex:361-405`).
  Bound `λ`-variables use typed de Bruijn indices `Var Γ U`, while free individual variables of
  type `ι` are indexed by `ℕ` (`fvar`). -/
  inductive Term (L : FirstOrder.Language.{u, v}) : List Ty → Ty → Type (max u v) where
    /-- Bound `λ`-variable of type `U`. -/
    | bvar : ∀ {Γ U}, Var Γ U → Term L Γ U
    /-- Free individual variable of type `ι`. -/
    | fvar : ∀ {Γ}, ℕ → Term L Γ .iota
    /-- Application of an `n`-ary function symbol of `L` to `n` terms of type `ι`. -/
    | func : ∀ {Γ n}, L.Functions n → (Fin n → Term L Γ .iota) → Term L Γ .iota
    /-- Canonical constant `ε : □`. -/
    | eps : ∀ {Γ}, Term L Γ .box
    /-- Product pair `(s, t) : U × V`. -/
    | pair : ∀ {Γ U V}, Term L Γ U → Term L Γ V → Term L Γ (.prod U V)
    /-- First projection `π₁(s) : U`. -/
    | fst : ∀ {Γ U V}, Term L Γ (.prod U V) → Term L Γ U
    /-- Second projection `π₂(s) : V`. -/
    | snd : ∀ {Γ U V}, Term L Γ (.prod U V) → Term L Γ V
    /-- Lambda abstraction `λ x. t : U → V`. -/
    | lam : ∀ {Γ U V}, Term L (U :: Γ) V → Term L Γ (.arrow U V)
    /-- Function application `s t : V`. -/
    | app : ∀ {Γ U V}, Term L Γ (.arrow U V) → Term L Γ U → Term L Γ V
    /-- Case distinction `[u if A else v] : U`. -/
    | ite : ∀ {Γ U}, QfProp L Γ → Term L Γ U → Term L Γ U → Term L Γ U

  /-- Quantifier-free propositions `Prop` over `L⁺`-terms in context `Γ` (`main.tex:410-436`). -/
  inductive QfProp (L : FirstOrder.Language.{u, v}) : List Ty → Type (max u v) where
    /-- Atomic relational formula `R(t₁, ..., tₙ)`. -/
    | rel : ∀ {Γ n}, L.Relations n → (Fin n → Term L Γ .iota) → QfProp L Γ
    /-- Term equality `u₁ ≡ u₂` at a common type `U`. -/
    | eq : ∀ {Γ U}, Term L Γ U → Term L Γ U → QfProp L Γ
    /-- Disjunction `A ∨ B`. -/
    | or : ∀ {Γ}, QfProp L Γ → QfProp L Γ → QfProp L Γ
    /-- Negation `¬ A`. -/
    | not : ∀ {Γ}, QfProp L Γ → QfProp L Γ
end

variable {L : FirstOrder.Language.{u, v}}

/-! ### Embedding of First-Order Terms -/

/-- Embed a first-order `L`-term with individual variables in `ℕ` as an `L⁺`-term of type `ι`. -/
@[expose]
def Term.ofFOTerm {Γ : List Ty} : L.Term ℕ → Term L Γ .iota
  | .var α => .fvar α
  | .func f ts => .func f (fun i ↦ Term.ofFOTerm (ts i))

/-- Embed a closed first-order `L`-term (`L.Term Empty`) as an `L⁺`-term of type `ι`. -/
@[expose]
def Term.ofClosedFOTerm {Γ : List Ty} : L.Term Empty → Term L Γ .iota
  | .var e => Empty.elim e
  | .func f ts => .func f (fun i ↦ Term.ofClosedFOTerm (ts i))

/-- Constant symbol `c : L.Constants` viewed as a term of type `ι`. -/
@[expose]
def Term.const {Γ : List Ty} (c : L.Constants) : Term L Γ .iota :=
  .func c Fin.elim0

/-- Embedding a constant via `ofClosedFOTerm` yields `Term.const`. -/
theorem Term.ofClosedFOTerm_const {Γ : List Ty} (c : L.Constants) :
    Term.ofClosedFOTerm (Γ := Γ) c.term = Term.const c := by
  simp only [FirstOrder.Language.Constants.term, Term.ofClosedFOTerm, Term.const]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Predicate characterizing `L⁺`-terms that are pure first-order `L`-terms (with variables in `ℕ`).
-/
@[expose]
def Term.IsFOTerm {Γ : List Ty} (t : Term L Γ .iota) : Prop :=
  ∃ s : L.Term ℕ, t = Term.ofFOTerm s

/-- Predicate characterizing closed `L⁺`-terms that are pure closed first-order `L`-terms. -/
@[expose]
def Term.IsClosedFOTerm {Γ : List Ty} (t : Term L Γ .iota) : Prop :=
  ∃ s : L.Term Empty, t = Term.ofClosedFOTerm s

/-! ### Free Individual Variables and Closedness -/

mutual
  /-- Finset of free individual variables (`fvar`) occurring in a term. -/
  @[expose]
  def Term.freeIndVars {Γ : List Ty} {U : Ty} : Term L Γ U → Finset ℕ
    | .bvar _ => ∅
    | .fvar α => {α}
    | .func _ ts => Finset.univ.biUnion (fun i ↦ (ts i).freeIndVars)
    | .eps => ∅
    | .pair s t => s.freeIndVars ∪ t.freeIndVars
    | .fst s => s.freeIndVars
    | .snd s => s.freeIndVars
    | .lam t => t.freeIndVars
    | .app s t => s.freeIndVars ∪ t.freeIndVars
    | .ite A u v => A.freeIndVars ∪ u.freeIndVars ∪ v.freeIndVars

  /-- Finset of free individual variables (`fvar`) occurring in a quantifier-free proposition. -/
  @[expose]
  def QfProp.freeIndVars {Γ : List Ty} : QfProp L Γ → Finset ℕ
    | .rel _ ts => Finset.univ.biUnion (fun i ↦ (ts i).freeIndVars)
    | .eq u v => u.freeIndVars ∪ v.freeIndVars
    | .or A B => A.freeIndVars ∪ B.freeIndVars
    | .not A => A.freeIndVars
end

/-- A term in the empty `λ`-context is closed if it has no free individual variables. -/
@[expose]
def Term.IsClosed {U : Ty} (t : Term L [] U) : Prop :=
  t.freeIndVars = ∅

/-- A quantifier-free proposition in the empty `λ`-context is closed if it has no free individual
variables. -/
@[expose]
def QfProp.IsClosed (A : QfProp L []) : Prop :=
  A.freeIndVars = ∅

/-- Every embedded closed first-order term has no free individual variables. -/
@[simp]
theorem Term.freeIndVars_ofClosedFOTerm {Γ : List Ty} (s : L.Term Empty) :
    (Term.ofClosedFOTerm (Γ := Γ) s).freeIndVars = ∅ := by
  induction s with
  | var e => exact Empty.elim e
  | func f ts ih =>
    ext x
    simp [Term.ofClosedFOTerm, Term.freeIndVars, ih]

/-- Every embedded closed first-order term is closed. -/
theorem Term.isClosed_ofClosedFOTerm (s : L.Term Empty) :
    (Term.ofClosedFOTerm (Γ := []) s).IsClosed :=
  Term.freeIndVars_ofClosedFOTerm s

/-- Every embedded first-order constant has no free individual variables. -/
@[simp]
theorem Term.freeIndVars_const {Γ : List Ty} (c : L.Constants) :
    (Term.const (Γ := Γ) c).freeIndVars = ∅ := by
  simp [Term.const, Term.freeIndVars]

/-- Every embedded first-order constant is closed. -/
theorem Term.isClosed_const (c : L.Constants) :
    (Term.const (Γ := []) c).IsClosed :=
  Term.freeIndVars_const c

/-- Every `ofFOTerm` has the same free individual variables as the underlying `FirstOrder.Language`
term. -/
@[simp]
theorem Term.freeIndVars_ofFOTerm {Γ : List Ty} (s : L.Term ℕ) :
    (Term.ofFOTerm (Γ := Γ) s).freeIndVars = s.varFinset := by
  induction s with
  | var α => rfl
  | func f ts ih =>
    simp [Term.ofFOTerm, Term.freeIndVars, ih]

/-! ### Proposition 1: Inhabitation of Every Type -/

/-- Canonical closed inhabitant of every type `U` built from a constant `c : L.Constants`
(`main.tex:445`). -/
@[expose]
def Term.inhabitant (c : L.Constants) {Γ : List Ty} : (U : Ty) → Term L Γ U
  | .iota => .const c
  | .box => .eps
  | .prod U V => .pair (Term.inhabitant c U) (Term.inhabitant c V)
  | .arrow _ V => .lam (Term.inhabitant c V)

/-- Canonical type inhabitants have no free individual variables. -/
@[simp]
theorem Term.freeIndVars_inhabitant (c : L.Constants) {Γ : List Ty} (U : Ty) :
    (Term.inhabitant c (Γ := Γ) U).freeIndVars = ∅ := by
  induction U generalizing Γ with
  | iota => simp [Term.inhabitant]
  | box => rfl
  | prod U V ihU ihV => simp [Term.inhabitant, Term.freeIndVars, ihU, ihV]
  | arrow U V _ ihV => simp [Term.inhabitant, Term.freeIndVars, ihV]

/-- Canonical type inhabitants are closed. -/
theorem Term.isClosed_inhabitant (c : L.Constants) (U : Ty) :
    (Term.inhabitant c (Γ := []) U).IsClosed :=
  Term.freeIndVars_inhabitant c U

/-- **Proposition 1** (`p:inhabited`, `main.tex:440-446`): Every type `U` is inhabited by
a closed term, given that `L` contains at least one individual constant. -/
theorem type_inhabited (hL : Nonempty L.Constants) (U : Ty) :
    ∃ t : Term L [] U, t.IsClosed := by
  obtain ⟨c⟩ := hL
  exact ⟨Term.inhabitant c U, Term.isClosed_inhabitant c U⟩

/-! ### Context Renaming and Weakening -/

/-- Lift a context renaming across one additional `λ`-binder. -/
@[expose]
def liftRen {Γ Δ : List Ty} {W : Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) :
    ∀ {U}, Var (W :: Γ) U → Var (W :: Δ) U
  | _, .vz => .vz
  | _, .vs x => .vs (ρ x)

mutual
  /-- Rename `λ`-bound variables of a term along `ρ`. -/
  @[expose]
  def Term.ren {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) :
      ∀ {U}, Term L Γ U → Term L Δ U
    | _, .bvar x => .bvar (ρ x)
    | _, .fvar α => .fvar α
    | _, .func f ts => .func f (fun i ↦ (ts i).ren ρ)
    | _, .eps => .eps
    | _, .pair s t => .pair (s.ren ρ) (t.ren ρ)
    | _, .fst s => .fst (s.ren ρ)
    | _, .snd s => .snd (s.ren ρ)
    | _, .lam t => .lam (t.ren (liftRen ρ))
    | _, .app s t => .app (s.ren ρ) (t.ren ρ)
    | _, .ite A u v => .ite (A.ren ρ) (u.ren ρ) (v.ren ρ)

  /-- Rename `λ`-bound variables of a quantifier-free proposition along `ρ`. -/
  @[expose]
  def QfProp.ren {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) :
      QfProp L Γ → QfProp L Δ
    | .rel r ts => .rel r (fun i ↦ (ts i).ren ρ)
    | .eq u v => .eq (u.ren ρ) (v.ren ρ)
    | .or A B => .or (A.ren ρ) (B.ren ρ)
    | .not A => .not (A.ren ρ)
end

/-- Weaken a term by prepending one unused `λ`-binder to its typing context. -/
@[expose]
def Term.weaken {Γ : List Ty} {W U : Ty} (t : Term L Γ U) : Term L (W :: Γ) U :=
  t.ren (fun x ↦ .vs x)

/-- Weaken a quantifier-free proposition by prepending one unused `λ`-binder. -/
@[expose]
def QfProp.weaken {Γ : List Ty} {W : Ty} (A : QfProp L Γ) : QfProp L (W :: Γ) :=
  A.ren (fun x ↦ .vs x)

/-- Lift a closed-context term (`Γ = []`) into any typing context `Δ`. -/
@[expose]
def Term.liftClosed {Δ : List Ty} {U : Ty} (t : Term L [] U) : Term L Δ U :=
  t.ren (fun x ↦ x.elim0)

/-- Lift a closed-context proposition (`Γ = []`) into any typing context `Δ`. -/
@[expose]
def QfProp.liftClosed {Δ : List Ty} (A : QfProp L []) : QfProp L Δ :=
  A.ren (fun x ↦ x.elim0)

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id {Γ : List Ty} {W U : Ty} (x : Var (W :: Γ) U) :
    liftRen (Γ := Γ) (Δ := Γ) (W := W) (fun y ↦ y) x = x := by
  cases x <;> rfl

/-- Lifting commutes with composition of renamings. -/
theorem liftRen_comp {Γ₁ Γ₂ Γ₃ : List Ty} {W : Ty}
    (ρ₁ : ∀ {U}, Var Γ₁ U → Var Γ₂ U) (ρ₂ : ∀ {U}, Var Γ₂ U → Var Γ₃ U)
    {U : Ty} (x : Var (W :: Γ₁) U) :
    liftRen (fun y ↦ ρ₂ (ρ₁ y)) x = liftRen ρ₂ (liftRen ρ₁ x) := by
  cases x <;> rfl

mutual
  /-- Pointwise equal renamings act identically on terms. -/
  theorem Term.ren_congr {Γ Δ : List Ty} {ρ₁ ρ₂ : ∀ {U}, Var Γ U → Var Δ U}
      (h : ∀ {U} (x : Var Γ U), ρ₁ x = ρ₂ x) {U : Ty} (t : Term L Γ U) :
      t.ren ρ₁ = t.ren ρ₂ := by
    match t with
    | .bvar x => simp [Term.ren, h]
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.ren]
      congr 1
      funext i
      exact Term.ren_congr h (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.ren, Term.ren_congr h s, Term.ren_congr h t]
    | .fst s => simp [Term.ren, Term.ren_congr h s]
    | .snd s => simp [Term.ren, Term.ren_congr h s]
    | .lam t =>
      simp only [Term.ren]
      congr 1
      exact Term.ren_congr (fun x ↦ by cases x with | vz => rfl | vs y => simp [liftRen, h]) t
    | .app s t => simp [Term.ren, Term.ren_congr h s, Term.ren_congr h t]
    | .ite A u v =>
      simp [Term.ren, QfProp.ren_congr h A, Term.ren_congr h u, Term.ren_congr h v]

  /-- Pointwise equal renamings act identically on propositions. -/
  theorem QfProp.ren_congr {Γ Δ : List Ty} {ρ₁ ρ₂ : ∀ {U}, Var Γ U → Var Δ U}
      (h : ∀ {U} (x : Var Γ U), ρ₁ x = ρ₂ x) (A : QfProp L Γ) :
      A.ren ρ₁ = A.ren ρ₂ := by
    match A with
    | .rel r ts =>
      simp only [QfProp.ren]
      congr 1
      funext i
      exact Term.ren_congr h (ts i)
    | .eq u v => simp [QfProp.ren, Term.ren_congr h u, Term.ren_congr h v]
    | .or A B => simp [QfProp.ren, QfProp.ren_congr h A, QfProp.ren_congr h B]
    | .not A => simp [QfProp.ren, QfProp.ren_congr h A]
end

mutual
  /-- The identity renaming acts trivially on terms. -/
  @[simp]
  theorem Term.ren_id {Γ : List Ty} {U : Ty} (t : Term L Γ U) :
      t.ren (fun x ↦ x) = t := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.ren]
      congr 1
      funext i
      exact Term.ren_id (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.ren, Term.ren_id s, Term.ren_id t]
    | .fst s => simp [Term.ren, Term.ren_id s]
    | .snd s => simp [Term.ren, Term.ren_id s]
    | .lam t =>
      simp only [Term.ren]
      congr 1
      rw [Term.ren_congr (fun x ↦ liftRen_id x), Term.ren_id]
    | .app s t => simp [Term.ren, Term.ren_id s, Term.ren_id t]
    | .ite A u v => simp [Term.ren, QfProp.ren_id A, Term.ren_id u, Term.ren_id v]

  /-- The identity renaming acts trivially on propositions. -/
  @[simp]
  theorem QfProp.ren_id {Γ : List Ty} (A : QfProp L Γ) :
      A.ren (fun x ↦ x) = A := by
    match A with
    | .rel r ts =>
      simp only [QfProp.ren]
      congr 1
      funext i
      exact Term.ren_id (ts i)
    | .eq u v => simp [QfProp.ren, Term.ren_id u, Term.ren_id v]
    | .or A B => simp [QfProp.ren, QfProp.ren_id A, QfProp.ren_id B]
    | .not A => simp [QfProp.ren, QfProp.ren_id A]
end

mutual
  /-- Composition of renamings on terms. -/
  theorem Term.ren_ren {Γ₁ Γ₂ Γ₃ : List Ty}
      (ρ₁ : ∀ {U}, Var Γ₁ U → Var Γ₂ U) (ρ₂ : ∀ {U}, Var Γ₂ U → Var Γ₃ U)
      {U : Ty} (t : Term L Γ₁ U) :
      (t.ren ρ₁).ren ρ₂ = t.ren (fun x ↦ ρ₂ (ρ₁ x)) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.ren]
      congr 1
      funext i
      exact Term.ren_ren ρ₁ ρ₂ (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.ren, Term.ren_ren ρ₁ ρ₂ s, Term.ren_ren ρ₁ ρ₂ t]
    | .fst s => simp [Term.ren, Term.ren_ren ρ₁ ρ₂ s]
    | .snd s => simp [Term.ren, Term.ren_ren ρ₁ ρ₂ s]
    | .lam t =>
      simp only [Term.ren]
      congr 1
      rw [Term.ren_ren (liftRen ρ₁) (liftRen ρ₂) t]
      exact Term.ren_congr (fun x ↦ (liftRen_comp ρ₁ ρ₂ x).symm) t
    | .app s t => simp [Term.ren, Term.ren_ren ρ₁ ρ₂ s, Term.ren_ren ρ₁ ρ₂ t]
    | .ite A u v =>
      simp [Term.ren, QfProp.ren_ren ρ₁ ρ₂ A, Term.ren_ren ρ₁ ρ₂ u, Term.ren_ren ρ₁ ρ₂ v]

  /-- Composition of renamings on propositions. -/
  theorem QfProp.ren_ren {Γ₁ Γ₂ Γ₃ : List Ty}
      (ρ₁ : ∀ {U}, Var Γ₁ U → Var Γ₂ U) (ρ₂ : ∀ {U}, Var Γ₂ U → Var Γ₃ U)
      (A : QfProp L Γ₁) :
      (A.ren ρ₁).ren ρ₂ = A.ren (fun x ↦ ρ₂ (ρ₁ x)) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.ren]
      congr 1
      funext i
      exact Term.ren_ren ρ₁ ρ₂ (ts i)
    | .eq u v => simp [QfProp.ren, Term.ren_ren ρ₁ ρ₂ u, Term.ren_ren ρ₁ ρ₂ v]
    | .or A B => simp [QfProp.ren, QfProp.ren_ren ρ₁ ρ₂ A, QfProp.ren_ren ρ₁ ρ₂ B]
    | .not A => simp [QfProp.ren, QfProp.ren_ren ρ₁ ρ₂ A]
end

mutual
  /-- Renaming `λ`-variables preserves free individual variables of a term. -/
  @[simp]
  theorem Term.freeIndVars_ren {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
      {U : Ty} (t : Term L Γ U) :
      (t.ren ρ).freeIndVars = t.freeIndVars := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func _ ts =>
      simp only [Term.ren, Term.freeIndVars]
      congr 1
      funext i
      exact Term.freeIndVars_ren ρ (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.ren, Term.freeIndVars, Term.freeIndVars_ren ρ s,
        Term.freeIndVars_ren ρ t]
    | .fst s => simp [Term.ren, Term.freeIndVars, Term.freeIndVars_ren ρ s]
    | .snd s => simp [Term.ren, Term.freeIndVars, Term.freeIndVars_ren ρ s]
    | .lam t => simp [Term.ren, Term.freeIndVars, Term.freeIndVars_ren (liftRen ρ) t]
    | .app s t => simp [Term.ren, Term.freeIndVars, Term.freeIndVars_ren ρ s,
        Term.freeIndVars_ren ρ t]
    | .ite A u v => simp [Term.ren, Term.freeIndVars, QfProp.freeIndVars_ren ρ A,
        Term.freeIndVars_ren ρ u, Term.freeIndVars_ren ρ v]

  /-- Renaming `λ`-variables preserves free individual variables of a proposition. -/
  @[simp]
  theorem QfProp.freeIndVars_ren {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
      (A : QfProp L Γ) :
      (A.ren ρ).freeIndVars = A.freeIndVars := by
    match A with
    | .rel _ ts =>
      simp only [QfProp.ren, QfProp.freeIndVars]
      congr 1
      funext i
      exact Term.freeIndVars_ren ρ (ts i)
    | .eq u v => simp [QfProp.ren, QfProp.freeIndVars, Term.freeIndVars_ren ρ u,
        Term.freeIndVars_ren ρ v]
    | .or A B => simp [QfProp.ren, QfProp.freeIndVars, QfProp.freeIndVars_ren ρ A,
        QfProp.freeIndVars_ren ρ B]
    | .not A => simp [QfProp.ren, QfProp.freeIndVars, QfProp.freeIndVars_ren ρ A]
end

/-- Renaming an embedded first-order term leaves it unchanged. -/
@[simp]
theorem Term.ren_ofFOTerm {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) (s : L.Term ℕ) :
    (Term.ofFOTerm (Γ := Γ) s).ren ρ = Term.ofFOTerm (Γ := Δ) s := by
  induction s with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.ofFOTerm, Term.ren]
    congr 1
    funext i
    exact ih i

/-- Renaming an embedded closed first-order term leaves it unchanged. -/
@[simp]
theorem Term.ren_ofClosedFOTerm {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) (s : L.Term Empty) :
    (Term.ofClosedFOTerm (Γ := Γ) s).ren ρ = Term.ofClosedFOTerm (Γ := Δ) s := by
  induction s with
  | var e => exact Empty.elim e
  | func f ts ih =>
    simp only [Term.ofClosedFOTerm, Term.ren]
    congr 1
    funext i
    exact ih i

/-- Renaming a canonical type inhabitant leaves it unchanged. -/
@[simp]
theorem Term.ren_inhabitant {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
    (c : L.Constants) (U : Ty) :
    (Term.inhabitant c (Γ := Γ) U).ren ρ = Term.inhabitant c (Γ := Δ) U := by
  induction U generalizing Γ Δ with
  | iota =>
    simp only [Term.inhabitant, Term.const, Term.ren]
    congr 1
    funext i
    exact Fin.elim0 i
  | box => rfl
  | prod U V ihU ihV => simp [Term.inhabitant, Term.ren, ihU, ihV]
  | arrow U V _ ihV => simp [Term.inhabitant, Term.ren, ihV]

/-- Renaming a lifted closed-context term yields the lifted term in the target context. -/
@[simp]
theorem Term.ren_liftClosed {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
    {U : Ty} (t : Term L [] U) :
    (t.liftClosed (Δ := Γ)).ren ρ = t.liftClosed (Δ := Δ) := by
  simp only [Term.liftClosed, Term.ren_ren]
  exact Term.ren_congr (fun x ↦ x.elim0) t

/-- Lifting a closed-context term into the empty context is the identity. -/
@[simp]
theorem Term.liftClosed_nil {U : Ty} (t : Term L [] U) :
    t.liftClosed (Δ := []) = t := by
  rw [Term.liftClosed, Term.ren_congr (ρ₂ := fun x ↦ x) (fun x ↦ x.elim0), Term.ren_id]

/-- Weakening a lifted closed-context term yields the lifted term in the extended context. -/
@[simp]
theorem Term.weaken_liftClosed {Γ : List Ty} {W U : Ty} (t : Term L [] U) :
    (t.liftClosed (Δ := Γ)).weaken (W := W) = t.liftClosed (Δ := W :: Γ) :=
  Term.ren_liftClosed _ t

/-- Renaming a lifted closed-context proposition yields the lifted proposition. -/
@[simp]
theorem QfProp.ren_liftClosed {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
    (A : QfProp L []) :
    (A.liftClosed (Δ := Γ)).ren ρ = A.liftClosed (Δ := Δ) := by
  simp only [QfProp.liftClosed, QfProp.ren_ren]
  exact QfProp.ren_congr (fun x ↦ x.elim0) A

/-- Lifting a closed-context proposition into the empty context is the identity. -/
@[simp]
theorem QfProp.liftClosed_nil (A : QfProp L []) :
    A.liftClosed (Δ := []) = A := by
  rw [QfProp.liftClosed, QfProp.ren_congr (ρ₂ := fun x ↦ x) (fun x ↦ x.elim0), QfProp.ren_id]

/-! ### Simultaneous de Bruijn Substitution -/

/-- Lift a de Bruijn substitution across one additional `λ`-binder. -/
@[expose]
def liftSubst {Γ Δ : List Ty} {W : Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) :
    ∀ {U}, Var (W :: Γ) U → Term L (W :: Δ) U
  | _, .vz => .bvar .vz
  | _, .vs x => (σ x).weaken

mutual
  /-- Simultaneously substitute all `λ`-bound variables of a term along `σ`. -/
  @[expose]
  def Term.subst {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) :
      ∀ {U}, Term L Γ U → Term L Δ U
    | _, .bvar x => σ x
    | _, .fvar α => .fvar α
    | _, .func f ts => .func f (fun i ↦ (ts i).subst σ)
    | _, .eps => .eps
    | _, .pair s t => .pair (s.subst σ) (t.subst σ)
    | _, .fst s => .fst (s.subst σ)
    | _, .snd s => .snd (s.subst σ)
    | _, .lam t => .lam (t.subst (liftSubst σ))
    | _, .app s t => .app (s.subst σ) (t.subst σ)
    | _, .ite A u v => .ite (A.subst σ) (u.subst σ) (v.subst σ)

  /-- Simultaneously substitute all `λ`-bound variables of a proposition along `σ`. -/
  @[expose]
  def QfProp.subst {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) :
      QfProp L Γ → QfProp L Δ
    | .rel r ts => .rel r (fun i ↦ (ts i).subst σ)
    | .eq u v => .eq (u.subst σ) (v.subst σ)
    | .or A B => .or (A.subst σ) (B.subst σ)
    | .not A => .not (A.subst σ)
end

/-- Single-variable de Bruijn substitution mapping the innermost `λ`-variable `.vz` to `v`. -/
@[expose]
def subst0Env {Γ : List Ty} {W : Ty} (v : Term L Γ W) : ∀ {U}, Var (W :: Γ) U → Term L Γ U
  | _, .vz => v
  | _, .vs x => .bvar x

/-- Substitute `v : Term L Γ W` for the innermost `λ`-variable in `t : Term L (W :: Γ) U`. -/
@[expose]
def Term.subst0 {Γ : List Ty} {W U : Ty} (t : Term L (W :: Γ) U) (v : Term L Γ W) : Term L Γ U :=
  t.subst (subst0Env v)

/-- Substitute `v : Term L Γ W` for the innermost `λ`-variable in `A : QfProp L (W :: Γ)`. -/
@[expose]
def QfProp.subst0 {Γ : List Ty} {W : Ty} (A : QfProp L (W :: Γ)) (v : Term L Γ W) : QfProp L Γ :=
  A.subst (subst0Env v)

mutual
  /-- Pointwise equal substitutions act identically on terms. -/
  theorem Term.subst_congr {Γ Δ : List Ty} {σ₁ σ₂ : ∀ {U}, Var Γ U → Term L Δ U}
      (h : ∀ {U} (x : Var Γ U), σ₁ x = σ₂ x) {U : Ty} (t : Term L Γ U) :
      t.subst σ₁ = t.subst σ₂ := by
    match t with
    | .bvar x => exact h x
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.subst]
      congr 1
      funext i
      exact Term.subst_congr h (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.subst, Term.subst_congr h s, Term.subst_congr h t]
    | .fst s => simp [Term.subst, Term.subst_congr h s]
    | .snd s => simp [Term.subst, Term.subst_congr h s]
    | .lam t =>
      simp only [Term.subst]
      congr 1
      exact Term.subst_congr (fun x ↦ by cases x with | vz => rfl | vs y => simp [liftSubst, h]) t
    | .app s t => simp [Term.subst, Term.subst_congr h s, Term.subst_congr h t]
    | .ite A u v =>
      simp [Term.subst, QfProp.subst_congr h A, Term.subst_congr h u, Term.subst_congr h v]

  /-- Pointwise equal substitutions act identically on propositions. -/
  theorem QfProp.subst_congr {Γ Δ : List Ty} {σ₁ σ₂ : ∀ {U}, Var Γ U → Term L Δ U}
      (h : ∀ {U} (x : Var Γ U), σ₁ x = σ₂ x) (A : QfProp L Γ) :
      A.subst σ₁ = A.subst σ₂ := by
    match A with
    | .rel r ts =>
      simp only [QfProp.subst]
      congr 1
      funext i
      exact Term.subst_congr h (ts i)
    | .eq u v => simp [QfProp.subst, Term.subst_congr h u, Term.subst_congr h v]
    | .or A B => simp [QfProp.subst, QfProp.subst_congr h A, QfProp.subst_congr h B]
    | .not A => simp [QfProp.subst, QfProp.subst_congr h A]
end

/-- Lifting the identity substitution yields the identity substitution. -/
theorem liftSubst_bvar {Γ : List Ty} {W U : Ty} (x : Var (W :: Γ) U) :
    liftSubst (L := L) (Γ := Γ) (Δ := Γ) (W := W) (fun y ↦ .bvar y) x = .bvar x := by
  cases x <;> rfl

mutual
  /-- The identity substitution acts trivially on terms. -/
  @[simp]
  theorem Term.subst_bvar {Γ : List Ty} {U : Ty} (t : Term L Γ U) :
      t.subst (fun x ↦ .bvar x) = t := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.subst]
      congr 1
      funext i
      exact Term.subst_bvar (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.subst, Term.subst_bvar s, Term.subst_bvar t]
    | .fst s => simp [Term.subst, Term.subst_bvar s]
    | .snd s => simp [Term.subst, Term.subst_bvar s]
    | .lam t =>
      simp only [Term.subst]
      congr 1
      rw [Term.subst_congr (fun x ↦ liftSubst_bvar x), Term.subst_bvar]
    | .app s t => simp [Term.subst, Term.subst_bvar s, Term.subst_bvar t]
    | .ite A u v => simp [Term.subst, QfProp.subst_bvar A, Term.subst_bvar u, Term.subst_bvar v]

  /-- The identity substitution acts trivially on propositions. -/
  @[simp]
  theorem QfProp.subst_bvar {Γ : List Ty} (A : QfProp L Γ) :
      A.subst (fun x ↦ .bvar x) = A := by
    match A with
    | .rel r ts =>
      simp only [QfProp.subst]
      congr 1
      funext i
      exact Term.subst_bvar (ts i)
    | .eq u v => simp [QfProp.subst, Term.subst_bvar u, Term.subst_bvar v]
    | .or A B => simp [QfProp.subst, QfProp.subst_bvar A, QfProp.subst_bvar B]
    | .not A => simp [QfProp.subst, QfProp.subst_bvar A]
end

mutual
  /-- Substitution after renaming on terms. -/
  theorem Term.subst_ren {Γ₁ Γ₂ Γ₃ : List Ty}
      (ρ : ∀ {U}, Var Γ₁ U → Var Γ₂ U) (σ : ∀ {U}, Var Γ₂ U → Term L Γ₃ U)
      {U : Ty} (t : Term L Γ₁ U) :
      (t.ren ρ).subst σ = t.subst (fun x ↦ σ (ρ x)) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.ren, Term.subst]
      congr 1
      funext i
      exact Term.subst_ren ρ σ (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.ren, Term.subst, Term.subst_ren ρ σ s, Term.subst_ren ρ σ t]
    | .fst s => simp [Term.ren, Term.subst, Term.subst_ren ρ σ s]
    | .snd s => simp [Term.ren, Term.subst, Term.subst_ren ρ σ s]
    | .lam t =>
      simp only [Term.ren, Term.subst]
      congr 1
      rw [Term.subst_ren (liftRen ρ) (liftSubst σ) t]
      exact Term.subst_congr (fun x ↦ by cases x <;> rfl) t
    | .app s t => simp [Term.ren, Term.subst, Term.subst_ren ρ σ s, Term.subst_ren ρ σ t]
    | .ite A u v =>
      simp [Term.ren, Term.subst, QfProp.subst_ren ρ σ A, Term.subst_ren ρ σ u,
        Term.subst_ren ρ σ v]

  /-- Substitution after renaming on propositions. -/
  theorem QfProp.subst_ren {Γ₁ Γ₂ Γ₃ : List Ty}
      (ρ : ∀ {U}, Var Γ₁ U → Var Γ₂ U) (σ : ∀ {U}, Var Γ₂ U → Term L Γ₃ U)
      (A : QfProp L Γ₁) :
      (A.ren ρ).subst σ = A.subst (fun x ↦ σ (ρ x)) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.ren, QfProp.subst]
      congr 1
      funext i
      exact Term.subst_ren ρ σ (ts i)
    | .eq u v => simp [QfProp.ren, QfProp.subst, Term.subst_ren ρ σ u, Term.subst_ren ρ σ v]
    | .or A B => simp [QfProp.ren, QfProp.subst, QfProp.subst_ren ρ σ A, QfProp.subst_ren ρ σ B]
    | .not A => simp [QfProp.ren, QfProp.subst, QfProp.subst_ren ρ σ A]
end

mutual
  /-- Renaming after substitution on terms. -/
  theorem Term.ren_subst {Γ₁ Γ₂ Γ₃ : List Ty}
      (σ : ∀ {U}, Var Γ₁ U → Term L Γ₂ U) (ρ : ∀ {U}, Var Γ₂ U → Var Γ₃ U)
      {U : Ty} (t : Term L Γ₁ U) :
      (t.subst σ).ren ρ = t.subst (fun x ↦ (σ x).ren ρ) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.ren, Term.subst]
      congr 1
      funext i
      exact Term.ren_subst σ ρ (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.ren, Term.subst, Term.ren_subst σ ρ s, Term.ren_subst σ ρ t]
    | .fst s => simp [Term.ren, Term.subst, Term.ren_subst σ ρ s]
    | .snd s => simp [Term.ren, Term.subst, Term.ren_subst σ ρ s]
    | .lam t =>
      simp only [Term.ren, Term.subst]
      congr 1
      rw [Term.ren_subst (liftSubst σ) (liftRen ρ) t]
      refine Term.subst_congr (fun x ↦ ?_) t
      cases x with
      | vz => rfl
      | vs y =>
        simp only [liftSubst, Term.weaken, Term.ren_ren]
        rfl
    | .app s t => simp [Term.ren, Term.subst, Term.ren_subst σ ρ s, Term.ren_subst σ ρ t]
    | .ite A u v =>
      simp [Term.ren, Term.subst, QfProp.ren_subst σ ρ A, Term.ren_subst σ ρ u,
        Term.ren_subst σ ρ v]

  /-- Renaming after substitution on propositions. -/
  theorem QfProp.ren_subst {Γ₁ Γ₂ Γ₃ : List Ty}
      (σ : ∀ {U}, Var Γ₁ U → Term L Γ₂ U) (ρ : ∀ {U}, Var Γ₂ U → Var Γ₃ U)
      (A : QfProp L Γ₁) :
      (A.subst σ).ren ρ = A.subst (fun x ↦ (σ x).ren ρ) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.ren, QfProp.subst]
      congr 1
      funext i
      exact Term.ren_subst σ ρ (ts i)
    | .eq u v => simp [QfProp.ren, QfProp.subst, Term.ren_subst σ ρ u, Term.ren_subst σ ρ v]
    | .or A B => simp [QfProp.ren, QfProp.subst, QfProp.ren_subst σ ρ A, QfProp.ren_subst σ ρ B]
    | .not A => simp [QfProp.ren, QfProp.subst, QfProp.ren_subst σ ρ A]
end

mutual
  /-- Composition of simultaneous substitutions on terms. -/
  theorem Term.subst_subst {Γ₁ Γ₂ Γ₃ : List Ty}
      (σ₁ : ∀ {U}, Var Γ₁ U → Term L Γ₂ U) (σ₂ : ∀ {U}, Var Γ₂ U → Term L Γ₃ U)
      {U : Ty} (t : Term L Γ₁ U) :
      (t.subst σ₁).subst σ₂ = t.subst (fun x ↦ (σ₁ x).subst σ₂) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.subst]
      congr 1
      funext i
      exact Term.subst_subst σ₁ σ₂ (ts i)
    | .eps => rfl
    | .pair s t => simp [Term.subst, Term.subst_subst σ₁ σ₂ s, Term.subst_subst σ₁ σ₂ t]
    | .fst s => simp [Term.subst, Term.subst_subst σ₁ σ₂ s]
    | .snd s => simp [Term.subst, Term.subst_subst σ₁ σ₂ s]
    | .lam t =>
      simp only [Term.subst]
      congr 1
      rw [Term.subst_subst (liftSubst σ₁) (liftSubst σ₂) t]
      refine Term.subst_congr (fun x ↦ ?_) t
      cases x with
      | vz => rfl
      | vs y =>
        simp only [liftSubst, Term.weaken, Term.subst_ren, Term.ren_subst]
    | .app s t => simp [Term.subst, Term.subst_subst σ₁ σ₂ s, Term.subst_subst σ₁ σ₂ t]
    | .ite A u v =>
      simp [Term.subst, QfProp.subst_subst σ₁ σ₂ A, Term.subst_subst σ₁ σ₂ u,
        Term.subst_subst σ₁ σ₂ v]

  /-- Composition of simultaneous substitutions on propositions. -/
  theorem QfProp.subst_subst {Γ₁ Γ₂ Γ₃ : List Ty}
      (σ₁ : ∀ {U}, Var Γ₁ U → Term L Γ₂ U) (σ₂ : ∀ {U}, Var Γ₂ U → Term L Γ₃ U)
      (A : QfProp L Γ₁) :
      (A.subst σ₁).subst σ₂ = A.subst (fun x ↦ (σ₁ x).subst σ₂) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.subst]
      congr 1
      funext i
      exact Term.subst_subst σ₁ σ₂ (ts i)
    | .eq u v => simp [QfProp.subst, Term.subst_subst σ₁ σ₂ u, Term.subst_subst σ₁ σ₂ v]
    | .or A B => simp [QfProp.subst, QfProp.subst_subst σ₁ σ₂ A, QfProp.subst_subst σ₁ σ₂ B]
    | .not A => simp [QfProp.subst, QfProp.subst_subst σ₁ σ₂ A]
end

/-- Substituting for an unused freshly weakened variable is the identity on terms. -/
@[simp]
theorem Term.subst0_weaken {Γ : List Ty} {W U : Ty} (t : Term L Γ U) (v : Term L Γ W) :
    t.weaken.subst0 v = t := by
  simp only [Term.subst0, Term.weaken, Term.subst_ren]
  exact Term.subst_bvar t

/-- Substituting for an unused freshly weakened variable is the identity on propositions. -/
@[simp]
theorem QfProp.subst0_weaken {Γ : List Ty} {W : Ty} (A : QfProp L Γ) (v : Term L Γ W) :
    A.weaken.subst0 v = A := by
  simp only [QfProp.subst0, QfProp.weaken, QfProp.subst_ren]
  exact QfProp.subst_bvar A

/-- Simultaneous substitution distributes over single-variable `subst0`. -/
theorem Term.subst_subst0 {Γ Δ : List Ty} {W U : Ty}
    (σ : ∀ {T}, Var Γ T → Term L Δ T) (t : Term L (W :: Γ) U) (v : Term L Γ W) :
    (t.subst0 v).subst σ = (t.subst (liftSubst σ)).subst0 (v.subst σ) := by
  simp only [Term.subst0, Term.subst_subst]
  refine Term.subst_congr (fun x ↦ ?_) t
  cases x with
  | vz => rfl
  | vs y => simp [subst0Env, liftSubst, Term.weaken, Term.subst_ren, Term.subst]

/-- Renaming distributes over single-variable `subst0`. -/
theorem Term.ren_subst0 {Γ Δ : List Ty} {W U : Ty}
    (ρ : ∀ {T}, Var Γ T → Var Δ T) (t : Term L (W :: Γ) U) (v : Term L Γ W) :
    (t.subst0 v).ren ρ = (t.ren (liftRen ρ)).subst0 (v.ren ρ) := by
  simp only [Term.subst0, Term.ren_subst, Term.subst_ren]
  refine Term.subst_congr (fun x ↦ ?_) t
  cases x <;> rfl

/-- Renaming a term as a substitution via `.bvar ∘ ρ`. -/
theorem Term.ren_eq_subst {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
    {U : Ty} (t : Term L Γ U) :
    t.ren ρ = t.subst (fun x ↦ .bvar (ρ x)) := by
  rw [← Term.subst_bvar (t.ren ρ), Term.subst_ren]

/-- Renaming a proposition as a substitution via `.bvar ∘ ρ`. -/
theorem QfProp.ren_eq_subst {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
    (A : QfProp L Γ) :
    A.ren ρ = A.subst (fun x ↦ .bvar (ρ x)) := by
  rw [← QfProp.subst_bvar (A.ren ρ), QfProp.subst_ren]

/-- Substituting into a lifted closed-context term yields the lifted term in the target context. -/
@[simp]
theorem Term.subst_liftClosed {Γ Δ : List Ty} (σ : ∀ {T}, Var Γ T → Term L Δ T)
    {U : Ty} (t : Term L [] U) :
    (t.liftClosed (Δ := Γ)).subst σ = t.liftClosed (Δ := Δ) := by
  simp only [Term.liftClosed, Term.subst_ren]
  rw [Term.ren_eq_subst]
  exact Term.subst_congr (fun x ↦ x.elim0) t

/-- Substituting into a lifted closed-context proposition yields the lifted proposition. -/
@[simp]
theorem QfProp.subst_liftClosed {Γ Δ : List Ty} (σ : ∀ {T}, Var Γ T → Term L Δ T)
    (A : QfProp L []) :
    (A.liftClosed (Δ := Γ)).subst σ = A.liftClosed (Δ := Δ) := by
  simp only [QfProp.liftClosed, QfProp.subst_ren]
  rw [QfProp.ren_eq_subst]
  exact QfProp.subst_congr (fun x ↦ x.elim0) A

/-- Substituting into a canonical type inhabitant leaves it unchanged. -/
@[simp]
theorem Term.subst_inhabitant {Γ Δ : List Ty} (σ : ∀ {T}, Var Γ T → Term L Δ T)
    (c : L.Constants) (U : Ty) :
    (Term.inhabitant c (Γ := Γ) U).subst σ = Term.inhabitant c (Γ := Δ) U := by
  induction U generalizing Γ Δ with
  | iota =>
    simp only [Term.inhabitant, Term.const, Term.subst]
    congr 1
    funext i
    exact Fin.elim0 i
  | box => rfl
  | prod U V ihU ihV => simp [Term.inhabitant, Term.subst, ihU, ihV]
  | arrow U V _ ihV => simp [Term.inhabitant, Term.subst, ihV]

/-- Substituting into an embedded first-order term leaves it unchanged. -/
@[simp]
theorem Term.subst_ofFOTerm {Γ Δ : List Ty} (σ : ∀ {T}, Var Γ T → Term L Δ T)
    (s : L.Term ℕ) :
    (Term.ofFOTerm (Γ := Γ) s).subst σ = Term.ofFOTerm (Γ := Δ) s := by
  induction s with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.ofFOTerm, Term.subst]
    congr 1
    funext i
    exact ih i

/-- Substituting into an embedded closed first-order term leaves it unchanged. -/
@[simp]
theorem Term.subst_ofClosedFOTerm {Γ Δ : List Ty} (σ : ∀ {T}, Var Γ T → Term L Δ T)
    (s : L.Term Empty) :
    (Term.ofClosedFOTerm (Γ := Γ) s).subst σ = Term.ofClosedFOTerm (Γ := Δ) s := by
  induction s with
  | var e => exact Empty.elim e
  | func f ts ih =>
    simp only [Term.ofClosedFOTerm, Term.subst]
    congr 1
    funext i
    exact ih i

mutual
  /-- Free individual variables of a substituted term are contained in the union of the term's
  free individual variables and a bound `S` on the substitution environment. -/
  theorem Term.freeIndVars_subst_subset {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) {S : Finset ℕ}
      (hσ : ∀ {U} (x : Var Γ U), (σ x).freeIndVars ⊆ S) {U : Ty} (s : Term L Γ U) :
      (s.subst σ).freeIndVars ⊆ s.freeIndVars ∪ S := by
    match s with
    | .bvar x =>
      intro α hα
      exact Finset.mem_union_right _ (hσ x hα)
    | .fvar α =>
      intro x hx
      exact Finset.mem_union_left _ hx
    | .func _ ts =>
      intro x hx
      simp only [Term.subst, Term.freeIndVars, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ (ts i) hi) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1⟩)
      · exact Finset.mem_union_right _ h2
    | .eps => simp [Term.subst, Term.freeIndVars]
    | .pair s₁ s₂ =>
      intro x hx
      simp only [Term.subst, Term.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ s₁ h1) with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ s₂ h2) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
    | .fst s => exact Term.freeIndVars_subst_subset σ hσ s
    | .snd s => exact Term.freeIndVars_subst_subset σ hσ s
    | .lam s =>
      refine Term.freeIndVars_subst_subset (liftSubst σ) ?_ s
      intro W x
      cases x with
      | vz => simp [liftSubst, Term.freeIndVars]
      | vs y => simpa [liftSubst, Term.weaken] using hσ y
    | .app s₁ s₂ =>
      intro x hx
      simp only [Term.subst, Term.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ s₁ h1) with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ s₂ h2) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
    | .ite A u v =>
      intro x hx
      simp only [Term.subst, Term.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with (hA | hu) | hv
      · rcases Finset.mem_union.mp (QfProp.freeIndVars_subst_subset σ hσ A hA) with ha | hb
        · exact Or.inl (Or.inl (Or.inl ha))
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ u hu) with ha | hb
        · exact Or.inl (Or.inl (Or.inr ha))
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ v hv) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb

  /-- Free individual variables of a substituted proposition are contained in the union of the
  proposition's free individual variables and a bound `S` on the substitution environment. -/
  theorem QfProp.freeIndVars_subst_subset {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) {S : Finset ℕ}
      (hσ : ∀ {U} (x : Var Γ U), (σ x).freeIndVars ⊆ S) (A : QfProp L Γ) :
      (A.subst σ).freeIndVars ⊆ A.freeIndVars ∪ S := by
    match A with
    | .rel _ ts =>
      intro x hx
      simp only [QfProp.subst, QfProp.freeIndVars, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ (ts i) hi) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1⟩)
      · exact Finset.mem_union_right _ h2
    | .eq u v =>
      intro x hx
      simp only [QfProp.subst, QfProp.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ u h1) with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ v h2) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
    | .or A B =>
      intro x hx
      simp only [QfProp.subst, QfProp.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (QfProp.freeIndVars_subst_subset σ hσ A h1) with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (QfProp.freeIndVars_subst_subset σ hσ B h2) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
    | .not A => exact QfProp.freeIndVars_subst_subset σ hσ A
end

/-- Free individual variables of `s.subst0 v` are contained in `s.freeIndVars ∪ v.freeIndVars`. -/
theorem Term.freeIndVars_subst0_subset {Γ : List Ty} {W U : Ty}
    (s : Term L (W :: Γ) U) (v : Term L Γ W) :
    (s.subst0 v).freeIndVars ⊆ s.freeIndVars ∪ v.freeIndVars := by
  refine Term.freeIndVars_subst_subset (subst0Env v) ?_ s
  intro T x
  cases x with
  | vz => exact Finset.Subset.refl _
  | vs _ => simp [subst0Env, Term.freeIndVars]

/-! ### Semantic API Lemmas -/

/-- Characterization of closed terms by empty free individual variable set. -/
theorem Term.isClosed_iff {U : Ty} {t : Term L [] U} :
    t.IsClosed ↔ t.freeIndVars = ∅ := Iff.rfl

/-- Characterization of closed quantifier-free propositions by empty free individual variables. -/
theorem QfProp.isClosed_iff {A : QfProp L []} :
    A.IsClosed ↔ A.freeIndVars = ∅ := Iff.rfl

/-- A first-order constant term is a nullary function application. -/
theorem Term.const_eq_func {Γ : List Ty} (c : L.Constants) :
    Term.const (Γ := Γ) c = .func c Fin.elim0 := rfl

/-- Embedding of a first-order variable into the term language. -/
@[simp]
theorem Term.ofFOTerm_var {Γ : List Ty} (α : ℕ) :
    Term.ofFOTerm (L := L) (Γ := Γ) (.var α) = .fvar α := rfl

/-- Embedding of a first-order function application into the term language. -/
@[simp]
theorem Term.ofFOTerm_func {Γ : List Ty} {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term ℕ) :
    Term.ofFOTerm (L := L) (Γ := Γ) (.func f ts) = .func f (fun i ↦ Term.ofFOTerm (ts i)) := rfl

/-- Embedding of a closed first-order function application into the term language. -/
@[simp]
theorem Term.ofClosedFOTerm_func {Γ : List Ty} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term Empty) :
    Term.ofClosedFOTerm (L := L) (Γ := Γ) (.func f ts) =
      .func f (fun i ↦ Term.ofClosedFOTerm (ts i)) := rfl

/-- Canonical inhabitant of the individual type `ι`. -/
@[simp]
theorem Term.inhabitant_iota {Γ : List Ty} (c : L.Constants) :
    Term.inhabitant c (Γ := Γ) .iota = .const c := rfl

/-- Canonical inhabitant of the unit type `□`. -/
@[simp]
theorem Term.inhabitant_box {Γ : List Ty} (c : L.Constants) :
    Term.inhabitant c (Γ := Γ) .box = .eps := rfl

/-- Canonical inhabitant of a product type. -/
@[simp]
theorem Term.inhabitant_prod {Γ : List Ty} (c : L.Constants) (U V : Ty) :
    Term.inhabitant c (Γ := Γ) (.prod U V) =
      .pair (Term.inhabitant c U) (Term.inhabitant c V) := rfl

/-- Canonical inhabitant of a function type. -/
@[simp]
theorem Term.inhabitant_arrow {Γ : List Ty} (c : L.Constants) (U V : Ty) :
    Term.inhabitant c (Γ := Γ) (.arrow U V) = .lam (Term.inhabitant c V) := rfl

/-- Renaming a constant term leaves it unchanged. -/
@[simp]
theorem Term.ren_const {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) (c : L.Constants) :
    (Term.const (Γ := Γ) c).ren ρ = Term.const (Γ := Δ) c := by
  simp only [Term.const, Term.ren]
  congr 1; funext i; exact Fin.elim0 i

/-- Substituting into a constant term leaves it unchanged. -/
@[simp]
theorem Term.subst_const {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) (c : L.Constants) :
    (Term.const (Γ := Γ) c).subst σ = Term.const (Γ := Δ) c := by
  simp only [Term.const, Term.subst]
  congr 1; funext i; exact Fin.elim0 i

/-- Weakening preserves free individual variables of a term. -/
@[simp]
theorem Term.freeIndVars_weaken {Γ : List Ty} {W U : Ty} (t : Term L Γ U) :
    (t.weaken (W := W)).freeIndVars = t.freeIndVars :=
  Term.freeIndVars_ren _ t

/-- Weakening preserves free individual variables of a proposition. -/
@[simp]
theorem QfProp.freeIndVars_weaken {Γ : List Ty} {W : Ty} (A : QfProp L Γ) :
    (A.weaken (W := W)).freeIndVars = A.freeIndVars :=
  QfProp.freeIndVars_ren _ A

/-- Lifting a closed-context term preserves free individual variables. -/
@[simp]
theorem Term.freeIndVars_liftClosed {Δ : List Ty} {U : Ty} (t : Term L [] U) :
    (t.liftClosed (Δ := Δ)).freeIndVars = t.freeIndVars :=
  Term.freeIndVars_ren _ t

/-- Lifting a closed-context proposition preserves free individual variables. -/
@[simp]
theorem QfProp.freeIndVars_liftClosed {Δ : List Ty} (A : QfProp L []) :
    (A.liftClosed (Δ := Δ)).freeIndVars = A.freeIndVars :=
  QfProp.freeIndVars_ren _ A

/-- Weakening a bound variable shifts its de Bruijn index by one. -/
@[simp]
theorem Term.weaken_bvar {Γ : List Ty} {W U : Ty} (x : Var Γ U) :
    (Term.bvar x : Term L Γ U).weaken (W := W) = .bvar (.vs x) := rfl

/-- Weakening a free individual variable leaves it unchanged. -/
@[simp]
theorem Term.weaken_fvar {Γ : List Ty} {W : Ty} (α : ℕ) :
    (Term.fvar α : Term L Γ .iota).weaken (W := W) = .fvar α := rfl

/-- Weakening distributes over function symbol application. -/
@[simp]
theorem Term.weaken_func {Γ : List Ty} {W : Ty} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → Term L Γ .iota) :
    (Term.func f ts).weaken (W := W) = .func f (fun i ↦ (ts i).weaken) := rfl

/-- Weakening the unit term leaves it unchanged. -/
@[simp]
theorem Term.weaken_eps {Γ : List Ty} {W : Ty} :
    (Term.eps : Term L Γ .box).weaken (W := W) = .eps := rfl

/-- Weakening distributes over pairing. -/
@[simp]
theorem Term.weaken_pair {Γ : List Ty} {W U V : Ty} (s : Term L Γ U) (t : Term L Γ V) :
    (Term.pair s t).weaken (W := W) = .pair s.weaken t.weaken := rfl

/-- Weakening distributes over first projection. -/
@[simp]
theorem Term.weaken_fst {Γ : List Ty} {W U V : Ty} (s : Term L Γ (.prod U V)) :
    (Term.fst s).weaken (W := W) = .fst s.weaken := rfl

/-- Weakening distributes over second projection. -/
@[simp]
theorem Term.weaken_snd {Γ : List Ty} {W U V : Ty} (s : Term L Γ (.prod U V)) :
    (Term.snd s).weaken (W := W) = .snd s.weaken := rfl

/-- Weakening distributes over application. -/
@[simp]
theorem Term.weaken_app {Γ : List Ty} {W U V : Ty}
    (s : Term L Γ (.arrow U V)) (t : Term L Γ U) :
    (Term.app s t).weaken (W := W) = .app s.weaken t.weaken := rfl

/-- Weakening distributes over conditionals. -/
@[simp]
theorem Term.weaken_ite {Γ : List Ty} {W U : Ty}
    (A : QfProp L Γ) (u v : Term L Γ U) :
    (Term.ite A u v).weaken (W := W) = .ite A.weaken u.weaken v.weaken := rfl

/-- Weakening an embedded first-order term leaves it unchanged. -/
@[simp]
theorem Term.weaken_ofFOTerm {Γ : List Ty} {W : Ty} (s : L.Term ℕ) :
    (Term.ofFOTerm (Γ := Γ) s).weaken (W := W) = Term.ofFOTerm (Γ := W :: Γ) s :=
  Term.ren_ofFOTerm _ s

/-- Weakening an embedded closed first-order term leaves it unchanged. -/
@[simp]
theorem Term.weaken_ofClosedFOTerm {Γ : List Ty} {W : Ty} (s : L.Term Empty) :
    (Term.ofClosedFOTerm (Γ := Γ) s).weaken (W := W) = Term.ofClosedFOTerm (Γ := W :: Γ) s :=
  Term.ren_ofClosedFOTerm _ s

/-- Weakening a canonical type inhabitant leaves it unchanged. -/
@[simp]
theorem Term.weaken_inhabitant {Γ : List Ty} {W : Ty} (c : L.Constants) (U : Ty) :
    (Term.inhabitant c (Γ := Γ) U).weaken (W := W) = Term.inhabitant c (Γ := W :: Γ) U :=
  Term.ren_inhabitant _ c U

/-- Weakening a constant term leaves it unchanged. -/
@[simp]
theorem Term.weaken_const {Γ : List Ty} {W : Ty} (c : L.Constants) :
    (Term.const (Γ := Γ) c).weaken (W := W) = Term.const (Γ := W :: Γ) c :=
  Term.ren_const _ c

/-- Composition of weakening with renaming on terms. -/
theorem Term.weaken_ren {Γ Δ : List Ty} {W U : Ty}
    (ρ : ∀ {T}, Var Γ T → Var Δ T) (t : Term L Γ U) :
    (t.ren ρ).weaken (W := W) = t.ren (fun x ↦ .vs (ρ x)) :=
  Term.ren_ren ρ _ t

/-- Renaming a weakened term along a lifted renaming commutes with weakening. -/
theorem Term.ren_liftRen_weaken {Γ Δ : List Ty} {W U : Ty}
    (ρ : ∀ {T}, Var Γ T → Var Δ T) (t : Term L Γ U) :
    (t.weaken (W := W)).ren (liftRen ρ) = (t.ren ρ).weaken (W := W) := by
  simp only [Term.weaken, Term.ren_ren]; rfl

/-- Renaming a weakened term shifts the renaming by `.vs`. -/
theorem Term.ren_weaken {Γ Δ : List Ty} {W U : Ty}
    (ρ : ∀ {T}, Var (W :: Γ) T → Var Δ T) (t : Term L Γ U) :
    (t.weaken (W := W)).ren ρ = t.ren (fun x ↦ ρ (.vs x)) :=
  Term.ren_ren _ ρ t

/-- Substituting into a weakened term restricts the substitution along `.vs`. -/
theorem Term.subst_weaken {Γ Δ : List Ty} {W U : Ty}
    (σ : ∀ {T}, Var (W :: Γ) T → Term L Δ T) (t : Term L Γ U) :
    (t.weaken (W := W)).subst σ = t.subst (fun x ↦ σ (.vs x)) :=
  Term.subst_ren _ σ t

/-- Weakening commutes with simultaneous substitution via `liftSubst`. -/
theorem Term.subst_liftSubst_weaken {Γ Δ : List Ty} {W U : Ty}
    (σ : ∀ {T}, Var Γ T → Term L Δ T) (t : Term L Γ U) :
    (t.weaken (W := W)).subst (liftSubst σ) = (t.subst σ).weaken (W := W) := by
  simp only [Term.weaken, Term.subst_ren, Term.ren_subst]
  rfl

/-- Weakening a substituted term weakens each substituted value. -/
theorem Term.weaken_subst {Γ Δ : List Ty} {W U : Ty}
    (σ : ∀ {T}, Var Γ T → Term L Δ T) (t : Term L Γ U) :
    (t.subst σ).weaken (W := W) = t.subst (fun x ↦ (σ x).weaken) :=
  Term.ren_subst σ _ t

/-- Substituting into a term in the empty context agrees with `liftClosed`. -/
theorem Term.subst_nil {Γ : List Ty} {U : Ty} (t : Term L [] U)
    (σ : ∀ {W}, Var [] W → Term L Γ W) : t.subst σ = t.liftClosed := by
  rw [← Term.subst_bvar t.liftClosed, Term.liftClosed, Term.subst_ren]
  exact Term.subst_congr (fun x ↦ x.elim0) t

/-- Substituting into a proposition in the empty context agrees with `liftClosed`. -/
theorem QfProp.subst_nil {Γ : List Ty} (A : QfProp L [])
    (σ : ∀ {W}, Var [] W → Term L Γ W) : A.subst σ = A.liftClosed := by
  rw [← QfProp.subst_bvar A.liftClosed, QfProp.liftClosed, QfProp.subst_ren]
  exact QfProp.subst_congr (fun x ↦ x.elim0) A

/-- Lifted substitution maps the innermost bound variable to itself. -/
@[simp]
theorem liftSubst_vz {Γ Δ : List Ty} {W : Ty}
    (σ : ∀ {U}, Var Γ U → Term L Δ U) :
    liftSubst (W := W) σ .vz = .bvar .vz := rfl

/-- Lifted substitution weakens the substituted value on outer variables. -/
@[simp]
theorem liftSubst_vs {Γ Δ : List Ty} {W U : Ty}
    (σ : ∀ {T}, Var Γ T → Term L Δ T) (x : Var Γ U) :
    liftSubst (W := W) σ (.vs x) = (σ x).weaken := rfl

/-- Single-variable substitution environment maps `.vz` to the substituted term. -/
@[simp]
theorem subst0Env_vz {Γ : List Ty} {W : Ty} (v : Term L Γ W) :
    subst0Env v .vz = v := rfl

/-- Single-variable substitution environment shifts outer variables down by one. -/
@[simp]
theorem subst0Env_vs {Γ : List Ty} {W U : Ty} (v : Term L Γ W) (x : Var Γ U) :
    subst0Env v (.vs x) = .bvar x := rfl

/-- Simultaneous substitution by `subst0Env v` equals single-variable `subst0 v` on terms. -/
theorem Term.subst_subst0Env {Γ : List Ty} {W U : Ty}
    (t : Term L (W :: Γ) U) (v : Term L Γ W) :
    t.subst (subst0Env v) = t.subst0 v := rfl

/-- Simultaneous substitution by `subst0Env v` equals single-variable `subst0 v` on propositions. -/
theorem QfProp.subst_subst0Env {Γ : List Ty} {W : Ty}
    (A : QfProp L (W :: Γ)) (v : Term L Γ W) :
    A.subst (subst0Env v) = A.subst0 v := rfl

/-- Substituting `v` for `.vz` in `.bvar .vz` returns `v`. -/
@[simp]
theorem Term.subst0_bvar_vz {Γ : List Ty} {W : Ty} (v : Term L Γ W) :
    (Term.bvar .vz : Term L (W :: Γ) W).subst0 v = v := rfl

/-- Substituting `v` for `.vz` in `.bvar (.vs x)` shifts it to `.bvar x`. -/
@[simp]
theorem Term.subst0_bvar_vs {Γ : List Ty} {W U : Ty} (x : Var Γ U) (v : Term L Γ W) :
    (Term.bvar (.vs x) : Term L (W :: Γ) U).subst0 v = .bvar x := rfl

/-- Single-variable substitution leaves free individual variables unchanged. -/
@[simp]
theorem Term.subst0_fvar {Γ : List Ty} {W : Ty} (α : ℕ) (v : Term L Γ W) :
    (Term.fvar α : Term L (W :: Γ) .iota).subst0 v = .fvar α := rfl

/-- Single-variable substitution distributes over function application. -/
@[simp]
theorem Term.subst0_func {Γ : List Ty} {W : Ty} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → Term L (W :: Γ) .iota) (v : Term L Γ W) :
    (Term.func f ts).subst0 v = .func f (fun i ↦ (ts i).subst0 v) := rfl

/-- Single-variable substitution leaves the unit term unchanged. -/
@[simp]
theorem Term.subst0_eps {Γ : List Ty} {W : Ty} (v : Term L Γ W) :
    (Term.eps : Term L (W :: Γ) .box).subst0 v = .eps := rfl

/-- Single-variable substitution distributes over pairing. -/
@[simp]
theorem Term.subst0_pair {Γ : List Ty} {W U V : Ty}
    (s : Term L (W :: Γ) U) (t : Term L (W :: Γ) V) (v : Term L Γ W) :
    (Term.pair s t).subst0 v = .pair (s.subst0 v) (t.subst0 v) := rfl

/-- Single-variable substitution distributes over first projection. -/
@[simp]
theorem Term.subst0_fst {Γ : List Ty} {W U V : Ty}
    (s : Term L (W :: Γ) (.prod U V)) (v : Term L Γ W) :
    (Term.fst s).subst0 v = .fst (s.subst0 v) := rfl

/-- Single-variable substitution distributes over second projection. -/
@[simp]
theorem Term.subst0_snd {Γ : List Ty} {W U V : Ty}
    (s : Term L (W :: Γ) (.prod U V)) (v : Term L Γ W) :
    (Term.snd s).subst0 v = .snd (s.subst0 v) := rfl

/-- Single-variable substitution distributes over application. -/
@[simp]
theorem Term.subst0_app {Γ : List Ty} {W U V : Ty}
    (s : Term L (W :: Γ) (.arrow U V)) (t : Term L (W :: Γ) U) (v : Term L Γ W) :
    (Term.app s t).subst0 v = .app (s.subst0 v) (t.subst0 v) := rfl

/-- Single-variable substitution distributes over conditionals. -/
@[simp]
theorem Term.subst0_ite {Γ : List Ty} {W U : Ty}
    (A : QfProp L (W :: Γ)) (u u' : Term L (W :: Γ) U) (v : Term L Γ W) :
    (Term.ite A u u').subst0 v = .ite (A.subst0 v) (u.subst0 v) (u'.subst0 v) := rfl

/-- Single-variable substitution leaves lifted closed-context terms unchanged. -/
@[simp]
theorem Term.subst0_liftClosed {Γ : List Ty} {W U : Ty}
    (t : Term L [] U) (v : Term L Γ W) :
    (t.liftClosed (Δ := W :: Γ)).subst0 v = t.liftClosed (Δ := Γ) :=
  Term.subst_liftClosed _ t

/-- Single-variable substitution leaves canonical type inhabitants unchanged. -/
@[simp]
theorem Term.subst0_inhabitant {Γ : List Ty} {W : Ty}
    (c : L.Constants) (U : Ty) (v : Term L Γ W) :
    (Term.inhabitant c (Γ := W :: Γ) U).subst0 v = Term.inhabitant c (Γ := Γ) U :=
  Term.subst_inhabitant _ c U

/-- Single-variable substitution leaves embedded first-order terms unchanged. -/
@[simp]
theorem Term.subst0_ofFOTerm {Γ : List Ty} {W : Ty}
    (s : L.Term ℕ) (v : Term L Γ W) :
    (Term.ofFOTerm (Γ := W :: Γ) s).subst0 v = Term.ofFOTerm (Γ := Γ) s :=
  Term.subst_ofFOTerm _ s

/-- Single-variable substitution leaves embedded closed first-order terms unchanged. -/
@[simp]
theorem Term.subst0_ofClosedFOTerm {Γ : List Ty} {W : Ty}
    (s : L.Term Empty) (v : Term L Γ W) :
    (Term.ofClosedFOTerm (Γ := W :: Γ) s).subst0 v = Term.ofClosedFOTerm (Γ := Γ) s :=
  Term.subst_ofClosedFOTerm _ s

/-- Single-variable substitution leaves constant terms unchanged. -/
@[simp]
theorem Term.subst0_const {Γ : List Ty} {W : Ty} (c : L.Constants) (v : Term L Γ W) :
    (Term.const (Γ := W :: Γ) c).subst0 v = Term.const (Γ := Γ) c :=
  Term.subst_const _ c

/-- Single-variable substitution distributes over relation atoms. -/
@[simp]
theorem QfProp.subst0_rel {Γ : List Ty} {W : Ty} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L (W :: Γ) .iota) (v : Term L Γ W) :
    (QfProp.rel r ts).subst0 v = .rel r (fun i ↦ (ts i).subst0 v) := rfl

/-- Single-variable substitution distributes over equality atoms. -/
@[simp]
theorem QfProp.subst0_eq {Γ : List Ty} {W U : Ty}
    (u u' : Term L (W :: Γ) U) (v : Term L Γ W) :
    (QfProp.eq u u').subst0 v = .eq (u.subst0 v) (u'.subst0 v) := rfl

/-- Single-variable substitution distributes over disjunction. -/
@[simp]
theorem QfProp.subst0_or {Γ : List Ty} {W : Ty}
    (A B : QfProp L (W :: Γ)) (v : Term L Γ W) :
    (QfProp.or A B).subst0 v = .or (A.subst0 v) (B.subst0 v) := rfl

/-- Single-variable substitution distributes over negation. -/
@[simp]
theorem QfProp.subst0_not {Γ : List Ty} {W : Ty}
    (A : QfProp L (W :: Γ)) (v : Term L Γ W) :
    (QfProp.not A).subst0 v = .not (A.subst0 v) := rfl

/-- Single-variable substitution leaves lifted closed-context propositions unchanged. -/
@[simp]
theorem QfProp.subst0_liftClosed {Γ : List Ty} {W : Ty}
    (A : QfProp L []) (v : Term L Γ W) :
    (A.liftClosed (Δ := W :: Γ)).subst0 v = A.liftClosed (Δ := Γ) :=
  QfProp.subst_liftClosed _ A

end Papers.arxiv_2603_14933
