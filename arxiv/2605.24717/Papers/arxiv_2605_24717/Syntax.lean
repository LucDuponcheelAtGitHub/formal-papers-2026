module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Giuseppe Greco,
   Alessandra Palmigiano, Mario Piazza, Andrea Sabatini, "Refutation calculi for lattice-based
   logics: from display to tableaux", arXiv:2605.24717, https://arxiv.org/abs/2605.24717.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

/-!
# Syntax, Residuated Signatures, and Display Calculi for Basic Normal LE-Logics

This module formalizes the syntactic foundations and deductive systems for basic normal lattice
expansion logics ($\mathbf{L}_{\mathrm{LE}}$), their fully residuated counterparts
($\mathbf{L}_{\mathrm{LE}}^*$), and their proper display calculi ($\mathrm{D.LE}$ and its cut-free
fragment $\underline{\mathrm{D.LE}}$) from `arXiv:2605.24717`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_24717.Polarity` and `Papers.arxiv_2605_24717.Side`: coordinate polarities
  $\{1, \partial\}$ with $\{1, -1\}$-isomorphic multiplication, and sequent sides with polarity
  action.
- `Papers.arxiv_2605_24717.LESignature`, `Papers.arxiv_2605_24717.ExpandedF`,
  `Papers.arxiv_2605_24717.ExpandedG`, and `Papers.arxiv_2605_24717.LESignature.expanded`:
  lattice-expansion signatures $(\mathcal{F}, \mathcal{G})$ and their fully residuated expansions
  $(\mathcal{F}^*, \mathcal{G}^*)$.
- `Papers.arxiv_2605_24717.Formula`, `Papers.arxiv_2605_24717.Formula.subst`, and
  `Papers.arxiv_2605_24717.Formula.toExpanded`: $\mathcal{L}_{\mathrm{LE}}$-formulas, polarized
  lattice connectives, uniform and single-variable substitutions, and embedding into
  $\mathcal{L}_{\mathrm{LE}}^*$.
- `Papers.arxiv_2605_24717.BasicLEDeriv` and `Papers.arxiv_2605_24717.ResiduatedLEDeriv`:
  Hilbert-sequent consequence relations for $\mathbf{L}_{\mathrm{LE}}$ and
  $\mathbf{L}_{\mathrm{LE}}^*$.
- `Papers.arxiv_2605_24717.Struct`, `Papers.arxiv_2605_24717.Sequent`,
  `Papers.arxiv_2605_24717.DisplayStep`, and `Papers.arxiv_2605_24717.DisplayEquiv`:
  precedent and succedent display structures, polarized sequents, bidirectional display postulates,
  and display equivalence.
- `Papers.arxiv_2605_24717.Struct.NoResiduals`, `Papers.arxiv_2605_24717.Sequent.complexity`,
  `Papers.arxiv_2605_24717.DLECutFreeDeriv`, and `Papers.arxiv_2605_24717.DLEDeriv`:
  residual-free predicates, sequent complexity, and the cut-free and full proper display calculi,
  with general formula identity, display invariance, rule invertibility, and soundness of
  $\mathbf{L}_{\mathrm{LE}}$-derivations in $\mathrm{D.LE}$.

## Source correspondence

- Section 2, Preliminaries (`Basic normal LE-logics` and Definition 1 `def:LE:logic:general`):
  `Polarity`, `LESignature`, `Formula`, `BasicLEDeriv`, `BasicLEDeriv.id_all`,
  `BasicLEDeriv.substOne`.
- Section 2, Preliminaries (`The fully residuated language` and Definition 2
  `def:tense lattice logic`): `ExpandedF`, `ExpandedG`, `LESignature.expanded`,
  `binaryExampleSig`, `ResiduatedLEDeriv`.
- Section 2, Preliminaries (`Display calculi for basic normal LE-logics`):
  `Side`, `Struct`, `Sequent`, `DisplayStep`, `DisplayEquiv`, `Struct.NoResiduals`,
  `DLECutFreeDeriv`, `DLEDeriv`, `DLECutFreeDeriv.id_formula`, `BasicLEDeriv.toDLEDeriv`.
- Section 4, Soundness and completeness (`complexity` definition and rule invertibility in the
  proof of Theorem 1 `thm:soundness`): `Formula.complexity`, `Struct.complexity`,
  `Sequent.complexity`, `DisplayStep.complexity_eq`, `DLEDeriv.opFL_inv`, `DLEDeriv.opGR_inv`,
  `DLEDeriv.topL_inv`, `DLEDeriv.botR_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24717

/-! ### Coordinate polarities and sequent sides -/

/-- Order-type polarity: `pos` ($1$, monotone) or `dual` ($\partial$, antitone). -/
inductive Polarity : Type
  | pos | dual
  deriving DecidableEq, Repr, Inhabited

/-- Opposite polarity: swaps `pos` ($1$) and `dual` ($\partial$). -/
@[expose] def Polarity.opp : Polarity → Polarity
  | .pos => .dual
  | .dual => .pos

/-- Multiplication on $\{1, \partial\}$ isomorphic to multiplication on $\{1, -1\}$. -/
@[expose] def Polarity.mul : Polarity → Polarity → Polarity
  | .pos, e => e
  | .dual, e => e.opp

@[simp] theorem Polarity.opp_pos : Polarity.pos.opp = .dual := rfl
@[simp] theorem Polarity.opp_dual : Polarity.dual.opp = .pos := rfl
@[simp] theorem Polarity.opp_opp (e : Polarity) : e.opp.opp = e := by cases e <;> rfl
@[simp] theorem Polarity.pos_mul (e : Polarity) : Polarity.pos.mul e = e := rfl
@[simp] theorem Polarity.dual_mul (e : Polarity) : Polarity.dual.mul e = e.opp := rfl
@[simp] theorem Polarity.mul_pos (e : Polarity) : e.mul .pos = e := by cases e <;> rfl
@[simp] theorem Polarity.mul_dual (e : Polarity) : e.mul .dual = e.opp := by cases e <;> rfl
@[simp] theorem Polarity.mul_self (e : Polarity) : e.mul e = .pos := by cases e <;> rfl
@[simp] theorem Polarity.mul_assoc (e₁ e₂ e₃ : Polarity) :
    (e₁.mul e₂).mul e₃ = e₁.mul (e₂.mul e₃) := by cases e₁ <;> cases e₂ <;> cases e₃ <;> rfl
theorem Polarity.mul_comm (e₁ e₂ : Polarity) : e₁.mul e₂ = e₂.mul e₁ := by
  cases e₁ <;> cases e₂ <;> rfl
@[simp] theorem Polarity.opp_mul (e₁ e₂ : Polarity) : (e₁.opp).mul e₂ = (e₁.mul e₂).opp := by
  cases e₁ <;> cases e₂ <;> rfl
@[simp] theorem Polarity.mul_opp (e₁ e₂ : Polarity) : e₁.mul (e₂.opp) = (e₁.mul e₂).opp := by
  cases e₁ <;> cases e₂ <;> rfl

/-- Sequent side: precedent (`prec`, left of $\vdash$) or succedent (`succ`, right of $\vdash$). -/
inductive Side : Type
  | prec | succ
  deriving DecidableEq, Repr, Inhabited

/-- Swaps precedent and succedent sides. -/
@[expose] def Side.flip : Side → Side
  | .prec => .succ
  | .succ => .prec

/-- Action of a polarity on a sequent side: `pos` acts as identity and `dual` flips the side. -/
@[expose] def Side.act : Polarity → Side → Side
  | .pos, s => s
  | .dual, s => s.flip

@[simp] theorem Side.flip_prec : Side.prec.flip = .succ := rfl
@[simp] theorem Side.flip_succ : Side.succ.flip = .prec := rfl
@[simp] theorem Side.flip_flip (s : Side) : s.flip.flip = s := by cases s <;> rfl
@[simp] theorem Side.act_pos (s : Side) : Side.act .pos s = s := rfl
@[simp] theorem Side.act_dual (s : Side) : Side.act .dual s = s.flip := rfl
@[simp] theorem Side.act_mul (p q : Polarity) (s : Side) :
    Side.act (p.mul q) s = Side.act p (Side.act q s) := by cases p <;> cases q <;> cases s <;> rfl
@[simp] theorem Side.flip_act (p : Polarity) (s : Side) :
    (Side.act p s).flip = Side.act p s.flip := by cases p <;> cases s <;> rfl
@[simp] theorem Side.act_self_act (p : Polarity) (s : Side) :
    Side.act p (Side.act p s) = s := by cases p <;> cases s <;> rfl
theorem Side.act_opp (p : Polarity) (s : Side) : Side.act p.opp s = Side.act p s.flip := by
  cases p <;> cases s <;> rfl

/-! ### Basic and fully residuated LE-signatures -/

/-- A lattice-expansion (LE) signature specifying arities and coordinate order-types for
join-like ($\mathcal{F}$) and meet-like ($\mathcal{G}$) operational connectives. -/
structure LESignature (F G : Type*) where
  /-- Arity $n_f$ of each connective $f \in \mathcal{F}$. -/
  arityF : F → ℕ
  /-- Arity $n_g$ of each connective $g \in \mathcal{G}$. -/
  arityG : G → ℕ
  /-- Coordinate order-type $\varepsilon_f \in \{1, \partial\}^{n_f}$ for $f \in \mathcal{F}$. -/
  epsF : (f : F) → Fin (arityF f) → Polarity
  /-- Coordinate order-type $\varepsilon_g \in \{1, \partial\}^{n_g}$ for $g \in \mathcal{G}$. -/
  epsG : (g : G) → Fin (arityG g) → Polarity

/-- Expanded $\mathcal{F}^*$-connectives of $\mathcal{L}_{\mathrm{LE}}^*$: primitive $f$,
Galois-adjoints $f^\sharp_j$ ($\varepsilon_f(j) = \partial$), and left residuals $g^\flat_h$
($\varepsilon_g(h) = 1$). -/
inductive ExpandedF {F G : Type*} (L : LESignature F G) : Type _
  | prim (f : F) : ExpandedF L
  | sharp (f : F) (j : Fin (L.arityF f)) (h : L.epsF f j = .dual) : ExpandedF L
  | flat (g : G) (h : Fin (L.arityG g)) (hp : L.epsG g h = .pos) : ExpandedF L

/-- Expanded $\mathcal{G}^*$-connectives of $\mathcal{L}_{\mathrm{LE}}^*$: primitive $g$,
right residuals $f^\sharp_i$ ($\varepsilon_f(i) = 1$), and Galois-adjoints $g^\flat_k$
($\varepsilon_g(k) = \partial$). -/
inductive ExpandedG {F G : Type*} (L : LESignature F G) : Type _
  | prim (g : G) : ExpandedG L
  | sharp (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .pos) : ExpandedG L
  | flat (g : G) (k : Fin (L.arityG g)) (hk : L.epsG g k = .dual) : ExpandedG L

/-- The fully residuated signature $(\mathcal{F}^*, \mathcal{G}^*)$ associated with `L`, where
$\varepsilon_{f^\sharp_i}(i) = \varepsilon_f(i)$ and
$\varepsilon_{f^\sharp_i}(k) = \varepsilon_f(k) \cdot \varepsilon_f^\partial(i)$ for $k \neq i$
(and dually for $g^\flat_i$). -/
@[expose] def LESignature.expanded {F G : Type*} (L : LESignature F G) :
    LESignature (ExpandedF L) (ExpandedG L) where
  arityF
    | .prim f | .sharp f _ _ => L.arityF f
    | .flat g _ _ => L.arityG g
  arityG
    | .prim g | .flat g _ _ => L.arityG g
    | .sharp f _ _ => L.arityF f
  epsF
    | .prim f, k => L.epsF f k
    | .sharp f j _, k =>
      if k.val = j.val then L.epsF f j else (L.epsF f k).mul (L.epsF f j).opp
    | .flat g h _, k =>
      if k.val = h.val then L.epsG g h else (L.epsG g k).mul (L.epsG g h).opp
  epsG
    | .prim g, k => L.epsG g k
    | .sharp f i _, k =>
      if k.val = i.val then L.epsF f i else (L.epsF f k).mul (L.epsF f i).opp
    | .flat g k₀ _, k =>
      if k.val = k₀.val then L.epsG g k₀ else (L.epsG g k).mul (L.epsG g k₀).opp

section ExpandedSimp
variable {F G : Type*} (L : LESignature F G)

@[simp] theorem LESignature.expanded_arityF_prim (f : F) :
    L.expanded.arityF (.prim f) = L.arityF f := rfl
@[simp] theorem LESignature.expanded_arityF_sharp (f : F) (j : Fin (L.arityF f))
    (h : L.epsF f j = .dual) : L.expanded.arityF (.sharp f j h) = L.arityF f := rfl
@[simp] theorem LESignature.expanded_arityF_flat (g : G) (h : Fin (L.arityG g))
    (hp : L.epsG g h = .pos) : L.expanded.arityF (.flat g h hp) = L.arityG g := rfl
@[simp] theorem LESignature.expanded_arityG_prim (g : G) :
    L.expanded.arityG (.prim g) = L.arityG g := rfl
@[simp] theorem LESignature.expanded_arityG_sharp (f : F) (i : Fin (L.arityF f))
    (h : L.epsF f i = .pos) : L.expanded.arityG (.sharp f i h) = L.arityF f := rfl
@[simp] theorem LESignature.expanded_arityG_flat (g : G) (k : Fin (L.arityG g))
    (hk : L.epsG g k = .dual) : L.expanded.arityG (.flat g k hk) = L.arityG g := rfl
@[simp] theorem LESignature.expanded_epsF_prim (f : F) (k : Fin (L.arityF f)) :
    L.expanded.epsF (.prim f) k = L.epsF f k := rfl
@[simp] theorem LESignature.expanded_epsG_prim (g : G) (k : Fin (L.arityG g)) :
    L.expanded.epsG (.prim g) k = L.epsG g k := rfl
@[simp] theorem LESignature.expanded_epsF_sharp_self (f : F) (j : Fin (L.arityF f))
    (h : L.epsF f j = .dual) : L.expanded.epsF (.sharp f j h) j = .dual := by
  simp [LESignature.expanded, h]
@[simp] theorem LESignature.expanded_epsF_sharp_ne (f : F) (j k : Fin (L.arityF f))
    (h : L.epsF f j = .dual) (hne : k ≠ j) :
    L.expanded.epsF (.sharp f j h) k = L.epsF f k := by
  simp [LESignature.expanded, Fin.val_ne_of_ne hne, h]
@[simp] theorem LESignature.expanded_epsF_flat_self (g : G) (h : Fin (L.arityG g))
    (hp : L.epsG g h = .pos) : L.expanded.epsF (.flat g h hp) h = .pos := by
  simp [LESignature.expanded, hp]
@[simp] theorem LESignature.expanded_epsF_flat_ne (g : G) (h k : Fin (L.arityG g))
    (hp : L.epsG g h = .pos) (hne : k ≠ h) :
    L.expanded.epsF (.flat g h hp) k = (L.epsG g k).opp := by
  simp [LESignature.expanded, Fin.val_ne_of_ne hne, hp]
@[simp] theorem LESignature.expanded_epsG_sharp_self (f : F) (i : Fin (L.arityF f))
    (h : L.epsF f i = .pos) : L.expanded.epsG (.sharp f i h) i = .pos := by
  simp [LESignature.expanded, h]
@[simp] theorem LESignature.expanded_epsG_sharp_ne (f : F) (i k : Fin (L.arityF f))
    (h : L.epsF f i = .pos) (hne : k ≠ i) :
    L.expanded.epsG (.sharp f i h) k = (L.epsF f k).opp := by
  simp [LESignature.expanded, Fin.val_ne_of_ne hne, h]
@[simp] theorem LESignature.expanded_epsG_flat_self (g : G) (k₀ : Fin (L.arityG g))
    (hk : L.epsG g k₀ = .dual) : L.expanded.epsG (.flat g k₀ hk) k₀ = .dual := by
  simp [LESignature.expanded, hk]
@[simp] theorem LESignature.expanded_epsG_flat_ne (g : G) (k₀ k : Fin (L.arityG g))
    (hk : L.epsG g k₀ = .dual) (hne : k ≠ k₀) :
    L.expanded.epsG (.flat g k₀ hk) k = L.epsG g k := by
  simp [LESignature.expanded, Fin.val_ne_of_ne hne, hk]
end ExpandedSimp

/-- Benchmark binary LE-signature with binary $f$ of order-type $(1, \partial)$ and binary $g$ of
order-type $(\partial, 1)$. -/
@[expose] def binaryExampleSig : LESignature Unit Unit where
  arityF _ := 2
  arityG _ := 2
  epsF _ k := if k.val = 0 then .pos else .dual
  epsG _ k := if k.val = 0 then .dual else .pos

@[simp] theorem binaryExampleSig_epsF (u : Unit) (k : Fin 2) :
    binaryExampleSig.epsF u k = if k.val = 0 then .pos else .dual := rfl
@[simp] theorem binaryExampleSig_epsG (u : Unit) (k : Fin 2) :
    binaryExampleSig.epsG u k = if k.val = 0 then .dual else .pos := rfl

theorem binaryExampleSig_sharpF0_orderType :
    (binaryExampleSig.expanded.epsG (.sharp () ⟨0, by decide⟩ rfl) ⟨0, by decide⟩,
     binaryExampleSig.expanded.epsG (.sharp () ⟨0, by decide⟩ rfl) ⟨1, by decide⟩) =
      (.pos, .pos) := rfl

theorem binaryExampleSig_sharpF1_orderType :
    (binaryExampleSig.expanded.epsF (.sharp () ⟨1, by decide⟩ rfl) ⟨0, by decide⟩,
     binaryExampleSig.expanded.epsF (.sharp () ⟨1, by decide⟩ rfl) ⟨1, by decide⟩) =
      (.pos, .dual) := rfl

theorem binaryExampleSig_flatG0_orderType :
    (binaryExampleSig.expanded.epsG (.flat () ⟨0, by decide⟩ rfl) ⟨0, by decide⟩,
     binaryExampleSig.expanded.epsG (.flat () ⟨0, by decide⟩ rfl) ⟨1, by decide⟩) =
      (.dual, .pos) := rfl

theorem binaryExampleSig_flatG1_orderType :
    (binaryExampleSig.expanded.epsF (.flat () ⟨1, by decide⟩ rfl) ⟨0, by decide⟩,
     binaryExampleSig.expanded.epsF (.flat () ⟨1, by decide⟩ rfl) ⟨1, by decide⟩) =
      (.pos, .pos) := rfl

/-! ### Formulas, polarized connectives, and substitutions -/

/-- Formulas of the lattice-expansion language $\mathcal{L}_{\mathrm{LE}}(\mathcal{F}, \mathcal{G})$
over atomic propositions `AtProp`. -/
inductive Formula {F G : Type*} (L : LESignature F G) (AtProp : Type*) : Type _
  | var (p : AtProp)
  | bot
  | top
  | inf (φ ψ : Formula L AtProp)
  | sup (φ ψ : Formula L AtProp)
  | opF (f : F) (args : Fin (L.arityF f) → Formula L AtProp)
  | opG (g : G) (args : Fin (L.arityG g) → Formula L AtProp)

/-- Polarized bottom constant $\bot^e$: $\bot^1 = \bot$ and $\bot^\partial = \top$. -/
@[expose] def Formula.botPol {F G : Type*} {L : LESignature F G} {AtProp : Type*} :
    Polarity → Formula L AtProp
  | .pos => .bot
  | .dual => .top

/-- Polarized top constant $\top^e$: $\top^1 = \top$ and $\top^\partial = \bot$. -/
@[expose] def Formula.topPol {F G : Type*} {L : LESignature F G} {AtProp : Type*} :
    Polarity → Formula L AtProp
  | .pos => .top
  | .dual => .bot

/-- Polarized binary join $\vee^e$: $\vee^1 = \vee$ and $\vee^\partial = \wedge$. -/
@[expose] def Formula.supPol {F G : Type*} {L : LESignature F G} {AtProp : Type*} :
    Polarity → Formula L AtProp → Formula L AtProp → Formula L AtProp
  | .pos, φ, ψ => .sup φ ψ
  | .dual, φ, ψ => .inf φ ψ

/-- Polarized binary meet $\wedge^e$: $\wedge^1 = \wedge$ and $\wedge^\partial = \vee$. -/
@[expose] def Formula.infPol {F G : Type*} {L : LESignature F G} {AtProp : Type*} :
    Polarity → Formula L AtProp → Formula L AtProp → Formula L AtProp
  | .pos, φ, ψ => .inf φ ψ
  | .dual, φ, ψ => .sup φ ψ

/-- Uniform propositional substitution on $\mathcal{L}_{\mathrm{LE}}$-formulas. -/
@[expose] def Formula.subst {F G AtProp : Type*} {L : LESignature F G}
    (σ : AtProp → Formula L AtProp) : Formula L AtProp → Formula L AtProp
  | .var p => σ p
  | .bot => .bot
  | .top => .top
  | .inf φ ψ => .inf (Formula.subst σ φ) (Formula.subst σ ψ)
  | .sup φ ψ => .sup (Formula.subst σ φ) (Formula.subst σ ψ)
  | .opF f args => .opF f (fun k ↦ Formula.subst σ (args k))
  | .opG g args => .opG g (fun k ↦ Formula.subst σ (args k))

/-- Single-variable substitution $\varphi(\chi / p)$, replacing `p` by `χ` inside `φ`. -/
@[expose] def Formula.substOne {F G AtProp : Type*} {L : LESignature F G} [DecidableEq AtProp]
    (p : AtProp) (χ φ : Formula L AtProp) : Formula L AtProp :=
  Formula.subst (fun q ↦ if q = p then χ else .var q) φ

/-- Canonical embedding of $\mathcal{L}_{\mathrm{LE}}$-formulas into
$\mathcal{L}_{\mathrm{LE}}^*$. -/
@[expose] def Formula.toExpanded {F G AtProp : Type*} {L : LESignature F G} :
    Formula L AtProp → Formula L.expanded AtProp
  | .var p => .var p
  | .bot => .bot
  | .top => .top
  | .inf φ ψ => .inf φ.toExpanded ψ.toExpanded
  | .sup φ ψ => .sup φ.toExpanded ψ.toExpanded
  | .opF f args => .opF (.prim f) (fun k ↦ (args k).toExpanded)
  | .opG g args => .opG (.prim g) (fun k ↦ (args k).toExpanded)

section FormulaAPI
variable {F G AtProp : Type*} {L : LESignature F G}

@[simp] theorem Formula.botPol_pos : (Formula.botPol .pos : Formula L AtProp) = .bot := rfl
@[simp] theorem Formula.botPol_dual : (Formula.botPol .dual : Formula L AtProp) = .top := rfl
@[simp] theorem Formula.topPol_pos : (Formula.topPol .pos : Formula L AtProp) = .top := rfl
@[simp] theorem Formula.topPol_dual : (Formula.topPol .dual : Formula L AtProp) = .bot := rfl
@[simp] theorem Formula.supPol_pos (φ ψ : Formula L AtProp) :
    Formula.supPol .pos φ ψ = .sup φ ψ := rfl
@[simp] theorem Formula.supPol_dual (φ ψ : Formula L AtProp) :
    Formula.supPol .dual φ ψ = .inf φ ψ := rfl
@[simp] theorem Formula.infPol_pos (φ ψ : Formula L AtProp) :
    Formula.infPol .pos φ ψ = .inf φ ψ := rfl
@[simp] theorem Formula.infPol_dual (φ ψ : Formula L AtProp) :
    Formula.infPol .dual φ ψ = .sup φ ψ := rfl
@[simp] theorem Formula.subst_var (σ : AtProp → Formula L AtProp) (p : AtProp) :
    Formula.subst σ (.var p) = σ p := rfl
@[simp] theorem Formula.subst_bot (σ : AtProp → Formula L AtProp) :
    Formula.subst σ (.bot : Formula L AtProp) = .bot := rfl
@[simp] theorem Formula.subst_top (σ : AtProp → Formula L AtProp) :
    Formula.subst σ (.top : Formula L AtProp) = .top := rfl
@[simp] theorem Formula.subst_inf (σ : AtProp → Formula L AtProp) (φ ψ : Formula L AtProp) :
    Formula.subst σ (.inf φ ψ) = .inf (Formula.subst σ φ) (Formula.subst σ ψ) := rfl
@[simp] theorem Formula.subst_sup (σ : AtProp → Formula L AtProp) (φ ψ : Formula L AtProp) :
    Formula.subst σ (.sup φ ψ) = .sup (Formula.subst σ φ) (Formula.subst σ ψ) := rfl
@[simp] theorem Formula.subst_opF (σ : AtProp → Formula L AtProp) (f : F)
    (args : Fin (L.arityF f) → Formula L AtProp) :
    Formula.subst σ (.opF f args) = .opF f (fun k ↦ Formula.subst σ (args k)) := rfl
@[simp] theorem Formula.subst_opG (σ : AtProp → Formula L AtProp) (g : G)
    (args : Fin (L.arityG g) → Formula L AtProp) :
    Formula.subst σ (.opG g args) = .opG g (fun k ↦ Formula.subst σ (args k)) := rfl
@[simp] theorem Formula.subst_botPol (σ : AtProp → Formula L AtProp) (e : Polarity) :
    Formula.subst σ (Formula.botPol e) = Formula.botPol e := by cases e <;> rfl
@[simp] theorem Formula.subst_topPol (σ : AtProp → Formula L AtProp) (e : Polarity) :
    Formula.subst σ (Formula.topPol e) = Formula.topPol e := by cases e <;> rfl
@[simp] theorem Formula.subst_supPol (σ : AtProp → Formula L AtProp) (e : Polarity)
    (φ ψ : Formula L AtProp) : Formula.subst σ (Formula.supPol e φ ψ) =
      Formula.supPol e (Formula.subst σ φ) (Formula.subst σ ψ) := by cases e <;> rfl
@[simp] theorem Formula.subst_infPol (σ : AtProp → Formula L AtProp) (e : Polarity)
    (φ ψ : Formula L AtProp) : Formula.subst σ (Formula.infPol e φ ψ) =
      Formula.infPol e (Formula.subst σ φ) (Formula.subst σ ψ) := by cases e <;> rfl

@[simp] theorem Formula.subst_id (φ : Formula L AtProp) : Formula.subst Formula.var φ = φ := by
  induction φ with
  | var _ | bot | top => rfl
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | opF _ _ ih | opG _ _ ih => simp [ih]

theorem Formula.subst_comp (σ τ : AtProp → Formula L AtProp) (φ : Formula L AtProp) :
    Formula.subst τ (Formula.subst σ φ) = Formula.subst (fun p ↦ Formula.subst τ (σ p)) φ := by
  induction φ with
  | var _ | bot | top => rfl
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | opF _ _ ih | opG _ _ ih => simp [ih]

@[simp] theorem Formula.substOne_var_self [DecidableEq AtProp] (p : AtProp)
    (χ : Formula L AtProp) : Formula.substOne p χ (.var p) = χ := by simp [Formula.substOne]
@[simp] theorem Formula.substOne_var_ne [DecidableEq AtProp] (p q : AtProp)
    (χ : Formula L AtProp) (h : q ≠ p) : Formula.substOne p χ (.var q) = .var q := by
  simp [Formula.substOne, h]

@[simp] theorem Formula.toExpanded_var (p : AtProp) :
    (Formula.var p : Formula L AtProp).toExpanded = .var p := rfl
@[simp] theorem Formula.toExpanded_bot : (Formula.bot : Formula L AtProp).toExpanded = .bot := rfl
@[simp] theorem Formula.toExpanded_top : (Formula.top : Formula L AtProp).toExpanded = .top := rfl
@[simp] theorem Formula.toExpanded_inf (φ ψ : Formula L AtProp) :
    (Formula.inf φ ψ).toExpanded = .inf φ.toExpanded ψ.toExpanded := rfl
@[simp] theorem Formula.toExpanded_sup (φ ψ : Formula L AtProp) :
    (Formula.sup φ ψ).toExpanded = .sup φ.toExpanded ψ.toExpanded := rfl
@[simp] theorem Formula.toExpanded_opF (f : F) (args : Fin (L.arityF f) → Formula L AtProp) :
    (Formula.opF f args).toExpanded = .opF (.prim f) (fun k ↦ (args k).toExpanded) := rfl
@[simp] theorem Formula.toExpanded_opG (g : G) (args : Fin (L.arityG g) → Formula L AtProp) :
    (Formula.opG g args).toExpanded = .opG (.prim g) (fun k ↦ (args k).toExpanded) := rfl
@[simp] theorem Formula.toExpanded_botPol (e : Polarity) :
    (Formula.botPol e : Formula L AtProp).toExpanded = Formula.botPol e := by cases e <;> rfl
@[simp] theorem Formula.toExpanded_topPol (e : Polarity) :
    (Formula.topPol e : Formula L AtProp).toExpanded = Formula.topPol e := by cases e <;> rfl
@[simp] theorem Formula.toExpanded_supPol (e : Polarity) (φ ψ : Formula L AtProp) :
    (Formula.supPol e φ ψ).toExpanded = Formula.supPol e φ.toExpanded ψ.toExpanded := by
  cases e <;> rfl
@[simp] theorem Formula.toExpanded_infPol (e : Polarity) (φ ψ : Formula L AtProp) :
    (Formula.infPol e φ ψ).toExpanded = Formula.infPol e φ.toExpanded ψ.toExpanded := by
  cases e <;> rfl

theorem Formula.toExpanded_subst (σ : AtProp → Formula L AtProp) (φ : Formula L AtProp) :
    (Formula.subst σ φ).toExpanded = Formula.subst (fun p ↦ (σ p).toExpanded) φ.toExpanded := by
  induction φ with
  | var _ | bot | top => rfl
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | opF _ _ ih => simp only [subst_opF, toExpanded_opF]; congr 1; funext k; exact ih k
  | opG _ _ ih => simp only [subst_opG, toExpanded_opG]; congr 1; funext k; exact ih k
end FormulaAPI

/-- Updating the `i`-th coordinate of an `n`-tuple `v` to `x` ($\overline{\varphi}[\psi]_i$). -/
@[expose] def updateArg {α : Sort*} {n : ℕ} (v : Fin n → α) (i : Fin n) (x : α) (k : Fin n) : α :=
  if k = i then x else v k

@[simp] theorem updateArg_self {α : Sort*} {n : ℕ} (v : Fin n → α) (i : Fin n) (x : α) :
    updateArg v i x i = x := by simp [updateArg]
@[simp] theorem updateArg_ne {α : Sort*} {n : ℕ} (v : Fin n → α) (i k : Fin n) (x : α)
    (h : k ≠ i) : updateArg v i x k = v k := by simp [updateArg, h]
@[simp] theorem updateArg_eq_self {α : Sort*} {n : ℕ} (v : Fin n → α) (i : Fin n) :
    updateArg v i (v i) = v := by
  funext k; unfold updateArg; split_ifs with h <;> [subst h; skip] <;> rfl
@[simp] theorem updateArg_idem {α : Sort*} {n : ℕ} (v : Fin n → α) (i : Fin n) (x y : α) :
    updateArg (updateArg v i x) i y = updateArg v i y := by
  funext k; unfold updateArg; split_ifs <;> rfl

/-! ### Basic normal LE-logic $\mathbf{L}_{\mathrm{LE}}$ and fully residuated
$\mathbf{L}_{\mathrm{LE}}^*$ -/

/-- Polarized binary relation $R^e$: `R φ ψ` for `pos` ($1$) and `R ψ φ` for `dual` ($\partial$). -/
@[expose] def turnstilePol {X : Type*} (R : X → X → Prop) (e : Polarity) (φ ψ : X) : Prop :=
  R (if e = .pos then φ else ψ) (if e = .pos then ψ else φ)

@[simp] theorem turnstilePol_pos {X : Type*} (R : X → X → Prop) (φ ψ : X) :
    turnstilePol R .pos φ ψ = R φ ψ := rfl
@[simp] theorem turnstilePol_dual {X : Type*} (R : X → X → Prop) (φ ψ : X) :
    turnstilePol R .dual φ ψ = R ψ φ := rfl
@[simp] theorem turnstilePol_opp {X : Type*} (R : X → X → Prop) (e : Polarity) (φ ψ : X) :
    turnstilePol R e.opp φ ψ = turnstilePol R e ψ φ := by cases e <;> rfl

/-- Hilbert-sequent derivability $\varphi \vdash \psi$ in the basic normal
$\mathcal{L}_{\mathrm{LE}}$-logic $\mathbf{L}_{\mathrm{LE}}$. -/
inductive BasicLEDeriv {F G AtProp : Type*} (L : LESignature F G) :
    Formula L AtProp → Formula L AtProp → Prop where
  | botL (φ : Formula L AtProp) : BasicLEDeriv L .bot φ
  | refl (φ : Formula L AtProp) : BasicLEDeriv L φ φ
  | topR (φ : Formula L AtProp) : BasicLEDeriv L φ .top
  | supR1 (φ ψ : Formula L AtProp) : BasicLEDeriv L φ (.sup φ ψ)
  | supR2 (φ ψ : Formula L AtProp) : BasicLEDeriv L ψ (.sup φ ψ)
  | infL1 (φ ψ : Formula L AtProp) : BasicLEDeriv L (.inf φ ψ) φ
  | infL2 (φ ψ : Formula L AtProp) : BasicLEDeriv L (.inf φ ψ) ψ
  | opFDistr (f : F) (i : Fin (L.arityF f))
      (args : Fin (L.arityF f) → Formula L AtProp) (ψ χ : Formula L AtProp) :
      BasicLEDeriv L (.opF f (updateArg args i (Formula.supPol (L.epsF f i) ψ χ)))
        (.sup (.opF f (updateArg args i ψ)) (.opF f (updateArg args i χ)))
  | opFBot (f : F) (i : Fin (L.arityF f)) (args : Fin (L.arityF f) → Formula L AtProp) :
      BasicLEDeriv L (.opF f (updateArg args i (Formula.botPol (L.epsF f i)))) .bot
  | opGDistr (g : G) (i : Fin (L.arityG g))
      (args : Fin (L.arityG g) → Formula L AtProp) (ψ χ : Formula L AtProp) :
      BasicLEDeriv L (.inf (.opG g (updateArg args i ψ)) (.opG g (updateArg args i χ)))
        (.opG g (updateArg args i (Formula.infPol (L.epsG g i) ψ χ)))
  | opGTop (g : G) (i : Fin (L.arityG g)) (args : Fin (L.arityG g) → Formula L AtProp) :
      BasicLEDeriv L .top (.opG g (updateArg args i (Formula.topPol (L.epsG g i))))
  | trans {φ χ ψ : Formula L AtProp} :
      BasicLEDeriv L φ χ → BasicLEDeriv L χ ψ → BasicLEDeriv L φ ψ
  | subst (σ : AtProp → Formula L AtProp) {φ ψ : Formula L AtProp} :
      BasicLEDeriv L φ ψ → BasicLEDeriv L (Formula.subst σ φ) (Formula.subst σ ψ)
  | infR {χ φ ψ : Formula L AtProp} :
      BasicLEDeriv L χ φ → BasicLEDeriv L χ ψ → BasicLEDeriv L χ (.inf φ ψ)
  | supL {φ ψ χ : Formula L AtProp} :
      BasicLEDeriv L φ χ → BasicLEDeriv L ψ χ → BasicLEDeriv L (.sup φ ψ) χ
  | monoF (f : F) (i : Fin (L.arityF f))
      (args : Fin (L.arityF f) → Formula L AtProp) {φ ψ : Formula L AtProp} :
      turnstilePol (BasicLEDeriv L) (L.epsF f i) φ ψ →
      BasicLEDeriv L (.opF f (updateArg args i φ)) (.opF f (updateArg args i ψ))
  | monoG (g : G) (i : Fin (L.arityG g))
      (args : Fin (L.arityG g) → Formula L AtProp) {φ ψ : Formula L AtProp} :
      turnstilePol (BasicLEDeriv L) (L.epsG g i) φ ψ →
      BasicLEDeriv L (.opG g (updateArg args i φ)) (.opG g (updateArg args i ψ))

/-- Identity $\varphi \vdash \varphi$ holds for all formulas in $\mathbf{L}_{\mathrm{LE}}$. -/
theorem BasicLEDeriv.id_all {F G AtProp : Type*} {L : LESignature F G}
    (φ : Formula L AtProp) : BasicLEDeriv L φ φ := .refl φ

/-- Single-variable substitution rule in $\mathbf{L}_{\mathrm{LE}}$. -/
theorem BasicLEDeriv.substOne {F G AtProp : Type*} {L : LESignature F G} [DecidableEq AtProp]
    (p : AtProp) (χ : Formula L AtProp) {φ ψ : Formula L AtProp} (h : BasicLEDeriv L φ ψ) :
    BasicLEDeriv L (Formula.substOne p χ φ) (Formula.substOne p χ ψ) :=
  .subst (fun q ↦ if q = p then χ else .var q) h

/-- Hilbert-sequent derivability $\varphi \vdash \psi$ in the basic fully residuated logic
$\mathbf{L}_{\mathrm{LE}}^*$ on `L.expanded`, closed under coordinatewise residuation and
Galois-adjunction rules. -/
inductive ResiduatedLEDeriv {F G AtProp : Type*} (L : LESignature F G) :
    Formula L.expanded AtProp → Formula L.expanded AtProp → Prop where
  | botL (φ : Formula L.expanded AtProp) : ResiduatedLEDeriv L .bot φ
  | refl (φ : Formula L.expanded AtProp) : ResiduatedLEDeriv L φ φ
  | topR (φ : Formula L.expanded AtProp) : ResiduatedLEDeriv L φ .top
  | supR1 (φ ψ : Formula L.expanded AtProp) : ResiduatedLEDeriv L φ (.sup φ ψ)
  | supR2 (φ ψ : Formula L.expanded AtProp) : ResiduatedLEDeriv L ψ (.sup φ ψ)
  | infL1 (φ ψ : Formula L.expanded AtProp) : ResiduatedLEDeriv L (.inf φ ψ) φ
  | infL2 (φ ψ : Formula L.expanded AtProp) : ResiduatedLEDeriv L (.inf φ ψ) ψ
  | opFDistr (f : ExpandedF L) (i : Fin (L.expanded.arityF f))
      (args : Fin (L.expanded.arityF f) → Formula L.expanded AtProp)
      (ψ χ : Formula L.expanded AtProp) :
      ResiduatedLEDeriv L (.opF f (updateArg args i (Formula.supPol (L.expanded.epsF f i) ψ χ)))
        (.sup (.opF f (updateArg args i ψ)) (.opF f (updateArg args i χ)))
  | opFBot (f : ExpandedF L) (i : Fin (L.expanded.arityF f))
      (args : Fin (L.expanded.arityF f) → Formula L.expanded AtProp) :
      ResiduatedLEDeriv L (.opF f (updateArg args i (Formula.botPol (L.expanded.epsF f i)))) .bot
  | opGDistr (g : ExpandedG L) (i : Fin (L.expanded.arityG g))
      (args : Fin (L.expanded.arityG g) → Formula L.expanded AtProp)
      (ψ χ : Formula L.expanded AtProp) :
      ResiduatedLEDeriv L (.inf (.opG g (updateArg args i ψ)) (.opG g (updateArg args i χ)))
        (.opG g (updateArg args i (Formula.infPol (L.expanded.epsG g i) ψ χ)))
  | opGTop (g : ExpandedG L) (i : Fin (L.expanded.arityG g))
      (args : Fin (L.expanded.arityG g) → Formula L.expanded AtProp) :
      ResiduatedLEDeriv L .top (.opG g (updateArg args i (Formula.topPol (L.expanded.epsG g i))))
  | trans {φ χ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L φ χ → ResiduatedLEDeriv L χ ψ → ResiduatedLEDeriv L φ ψ
  | subst (σ : AtProp → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L φ ψ → ResiduatedLEDeriv L (Formula.subst σ φ) (Formula.subst σ ψ)
  | infR {χ φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L χ φ → ResiduatedLEDeriv L χ ψ → ResiduatedLEDeriv L χ (.inf φ ψ)
  | supL {φ ψ χ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L φ χ → ResiduatedLEDeriv L ψ χ → ResiduatedLEDeriv L (.sup φ ψ) χ
  | monoF (f : ExpandedF L) (i : Fin (L.expanded.arityF f))
      (args : Fin (L.expanded.arityF f) → Formula L.expanded AtProp)
      {φ ψ : Formula L.expanded AtProp} :
      turnstilePol (ResiduatedLEDeriv L) (L.expanded.epsF f i) φ ψ →
      ResiduatedLEDeriv L (.opF f (updateArg args i φ)) (.opF f (updateArg args i ψ))
  | monoG (g : ExpandedG L) (i : Fin (L.expanded.arityG g))
      (args : Fin (L.expanded.arityG g) → Formula L.expanded AtProp)
      {φ ψ : Formula L.expanded AtProp} :
      turnstilePol (ResiduatedLEDeriv L) (L.expanded.epsG g i) φ ψ →
      ResiduatedLEDeriv L (.opG g (updateArg args i φ)) (.opG g (updateArg args i ψ))
  | resFPosMp (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .pos)
      (args : Fin (L.arityF f) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L (.opF (.prim f) (updateArg args i φ)) ψ →
      ResiduatedLEDeriv L φ (.opG (.sharp f i h) (updateArg args i ψ))
  | resFPosMpr (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .pos)
      (args : Fin (L.arityF f) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L φ (.opG (.sharp f i h) (updateArg args i ψ)) →
      ResiduatedLEDeriv L (.opF (.prim f) (updateArg args i φ)) ψ
  | resFDualMp (f : F) (j : Fin (L.arityF f)) (h : L.epsF f j = .dual)
      (args : Fin (L.arityF f) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L (.opF (.prim f) (updateArg args j φ)) ψ →
      ResiduatedLEDeriv L (.opF (.sharp f j h) (updateArg args j ψ)) φ
  | resFDualMpr (f : F) (j : Fin (L.arityF f)) (h : L.epsF f j = .dual)
      (args : Fin (L.arityF f) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L (.opF (.sharp f j h) (updateArg args j ψ)) φ →
      ResiduatedLEDeriv L (.opF (.prim f) (updateArg args j φ)) ψ
  | resGPosMp (g : G) (h : Fin (L.arityG g)) (hp : L.epsG g h = .pos)
      (args : Fin (L.arityG g) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L φ (.opG (.prim g) (updateArg args h ψ)) →
      ResiduatedLEDeriv L (.opF (.flat g h hp) (updateArg args h φ)) ψ
  | resGPosMpr (g : G) (h : Fin (L.arityG g)) (hp : L.epsG g h = .pos)
      (args : Fin (L.arityG g) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L (.opF (.flat g h hp) (updateArg args h φ)) ψ →
      ResiduatedLEDeriv L φ (.opG (.prim g) (updateArg args h ψ))
  | resGDualMp (g : G) (k : Fin (L.arityG g)) (hk : L.epsG g k = .dual)
      (args : Fin (L.arityG g) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L φ (.opG (.prim g) (updateArg args k ψ)) →
      ResiduatedLEDeriv L ψ (.opG (.flat g k hk) (updateArg args k φ))
  | resGDualMpr (g : G) (k : Fin (L.arityG g)) (hk : L.epsG g k = .dual)
      (args : Fin (L.arityG g) → Formula L.expanded AtProp) {φ ψ : Formula L.expanded AtProp} :
      ResiduatedLEDeriv L ψ (.opG (.flat g k hk) (updateArg args k φ)) →
      ResiduatedLEDeriv L φ (.opG (.prim g) (updateArg args k ψ))

/-- Every derivation in `BasicLEDeriv L.expanded` lifts to `ResiduatedLEDeriv L`. -/
theorem ResiduatedLEDeriv.ofBasic {F G AtProp : Type*} {L : LESignature F G}
    {φ ψ : Formula L.expanded AtProp} (h : BasicLEDeriv L.expanded φ ψ) :
    ResiduatedLEDeriv L φ ψ := by
  induction h with
  | botL φ => exact .botL φ
  | refl φ => exact .refl φ
  | topR φ => exact .topR φ
  | supR1 φ ψ => exact .supR1 φ ψ
  | supR2 φ ψ => exact .supR2 φ ψ
  | infL1 φ ψ => exact .infL1 φ ψ
  | infL2 φ ψ => exact .infL2 φ ψ
  | opFDistr f i args ψ χ => exact .opFDistr f i args ψ χ
  | opFBot f i args => exact .opFBot f i args
  | opGDistr g i args ψ χ => exact .opGDistr g i args ψ χ
  | opGTop g i args => exact .opGTop g i args
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | subst σ _ ih => exact .subst σ ih
  | infR _ _ ih₁ ih₂ => exact .infR ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact .supL ih₁ ih₂
  | monoF f i args _ ih => exact .monoF f i args ih
  | monoG g i args _ ih => exact .monoG g i args ih

/-- Every $\mathbf{L}_{\mathrm{LE}}$-derivation embeds into $\mathbf{L}_{\mathrm{LE}}^*$ via
`Formula.toExpanded`. -/
theorem BasicLEDeriv.toResiduated {F G AtProp : Type*} {L : LESignature F G}
    {φ ψ : Formula L AtProp} (h : BasicLEDeriv L φ ψ) :
    ResiduatedLEDeriv L φ.toExpanded ψ.toExpanded := by
  have mapUpd : ∀ {n : ℕ} (args : Fin n → Formula L AtProp) (i : Fin n) (χ : Formula L AtProp),
      (fun k ↦ (updateArg args i χ k).toExpanded) =
        updateArg (fun k ↦ (args k).toExpanded) i χ.toExpanded := by
    intro n args i χ; funext k; unfold updateArg; split_ifs <;> rfl
  induction h with
  | botL φ => exact .botL φ.toExpanded
  | refl φ => exact .refl φ.toExpanded
  | topR φ => exact .topR φ.toExpanded
  | supR1 φ ψ => exact .supR1 φ.toExpanded ψ.toExpanded
  | supR2 φ ψ => exact .supR2 φ.toExpanded ψ.toExpanded
  | infL1 φ ψ => exact .infL1 φ.toExpanded ψ.toExpanded
  | infL2 φ ψ => exact .infL2 φ.toExpanded ψ.toExpanded
  | opFDistr f i args ψ χ =>
    simpa [mapUpd] using ResiduatedLEDeriv.opFDistr (.prim f) i
      (fun k ↦ (args k).toExpanded) ψ.toExpanded χ.toExpanded
  | opFBot f i args =>
    simpa [mapUpd] using ResiduatedLEDeriv.opFBot (.prim f) i (fun k ↦ (args k).toExpanded)
  | opGDistr g i args ψ χ =>
    simpa [mapUpd] using ResiduatedLEDeriv.opGDistr (.prim g) i
      (fun k ↦ (args k).toExpanded) ψ.toExpanded χ.toExpanded
  | opGTop g i args =>
    simpa [mapUpd] using ResiduatedLEDeriv.opGTop (.prim g) i (fun k ↦ (args k).toExpanded)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | subst σ _ ih =>
    rw [Formula.toExpanded_subst, Formula.toExpanded_subst]
    exact .subst (fun p ↦ (σ p).toExpanded) ih
  | infR _ _ ih₁ ih₂ => exact .infR ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact .supL ih₁ ih₂
  | monoF f i args _ ih =>
    simpa [mapUpd] using ResiduatedLEDeriv.monoF (.prim f) i (fun k ↦ (args k).toExpanded)
      (by cases hpol : L.epsF f i <;> simp_all)
  | monoG g i args _ ih =>
    simpa [mapUpd] using ResiduatedLEDeriv.monoG (.prim g) i (fun k ↦ (args k).toExpanded)
      (by cases hpol : L.epsG g i <;> simp_all)

/-! ### Display structures, sequents, and display equivalence -/

/-- Display structures $\mathsf{Str}_{\mathcal{F}}$ (`s = .prec`) and $\mathsf{Str}_{\mathcal{G}}$
(`s = .succ`) over $\mathcal{L}_{\mathrm{LE}}$-formulas, built from formulas, structural units
$\hat{\top}$ (`unit .prec`) and $\check{\bot}$ (`unit .succ`), primitive structural connectives
$\hat{f}$ and $\check{g}$, and residual structural connectives `sharpF` and `flatG`. -/
inductive Struct {F G : Type*} (L : LESignature F G) (AtProp : Type*) : Side → Type _ where
  | fml (s : Side) (φ : Formula L AtProp) : Struct L AtProp s
  | unit (s : Side) : Struct L AtProp s
  | hatF (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
      Struct L AtProp .prec
  | checkG (g : G)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      Struct L AtProp .succ
  | sharpF (f : F) (i : Fin (L.arityF f))
      (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (active : Struct L AtProp .succ) : Struct L AtProp (Side.act (L.epsF f i) .succ)
  | flatG (g : G) (j : Fin (L.arityG g))
      (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (active : Struct L AtProp .prec) : Struct L AtProp (Side.act (L.epsG g j) .prec)

/-- Precedent display structures $\mathsf{Str}_{\mathcal{F}}$. -/
abbrev PrecStruct {F G : Type*} (L : LESignature F G) (AtProp : Type*) := Struct L AtProp .prec

/-- Succedent display structures $\mathsf{Str}_{\mathcal{G}}$. -/
abbrev SuccStruct {F G : Type*} (L : LESignature F G) (AtProp : Type*) := Struct L AtProp .succ

/-- Polarized structural top unit $\hat{\top}^e$ ($\hat{\top}^1 = \hat{\top}$,
$\hat{\top}^\partial = \check{\bot}$). -/
@[expose] def unitHatTopPol {F G AtProp : Type*} {L : LESignature F G} (e : Polarity) :
    Struct L AtProp (Side.act e .prec) := .unit (Side.act e .prec)

/-- Polarized structural bottom unit $\check{\bot}^e$ ($\check{\bot}^1 = \check{\bot}$,
$\check{\bot}^\partial = \hat{\top}$). -/
@[expose] def unitCheckBotPol {F G AtProp : Type*} {L : LESignature F G} (e : Polarity) :
    Struct L AtProp (Side.act e .succ) := .unit (Side.act e .succ)

/-- A display sequent $\Pi \vdash \Sigma$ pairing a precedent and a succedent structure. -/
@[ext]
structure Sequent {F G : Type*} (L : LESignature F G) (AtProp : Type*) where
  /-- Left-hand (precedent) structure $\Pi \in \mathsf{Str}_{\mathcal{F}}$. -/
  lhs : PrecStruct L AtProp
  /-- Right-hand (succedent) structure $\Sigma \in \mathsf{Str}_{\mathcal{G}}$. -/
  rhs : SuccStruct L AtProp

/-- Polarized sequent constructor $\Upsilon \vdash^e \Xi$: $\Upsilon \vdash \Xi$ for `pos` and
$\Xi \vdash \Upsilon$ for `dual`. -/
@[expose] def Sequent.ofPol {F G AtProp : Type*} {L : LESignature F G} :
    (e : Polarity) → Struct L AtProp (Side.act e .prec) →
      Struct L AtProp (Side.act e .succ) → Sequent L AtProp
  | .pos, u, v => ⟨u, v⟩
  | .dual, u, v => ⟨v, u⟩

/-- Plugs an active structure `X` into the `i`-th slot of passive arguments for $\hat{f}$. -/
@[expose] def plugF {F G AtProp : Type*} {L : LESignature F G} {f : F} (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec))
    (k : Fin (L.arityF f)) : Struct L AtProp (Side.act (L.epsF f k) .prec) :=
  if h : k = i then h ▸ X else passive k h

/-- Plugs an active structure `Y` into the `j`-th slot of passive arguments for $\check{g}$. -/
@[expose] def plugG {F G AtProp : Type*} {L : LESignature F G} {g : G} (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ))
    (k : Fin (L.arityG g)) : Struct L AtProp (Side.act (L.epsG g k) .succ) :=
  if h : k = j then h ▸ Y else passive k h

section StructAPI
variable {F G AtProp : Type*} {L : LESignature F G}

@[simp] theorem unitHatTopPol_pos :
    (unitHatTopPol .pos : Struct L AtProp .prec) = .unit .prec := rfl
@[simp] theorem unitHatTopPol_dual :
    (unitHatTopPol .dual : Struct L AtProp .succ) = .unit .succ := rfl
@[simp] theorem unitCheckBotPol_pos :
    (unitCheckBotPol .pos : Struct L AtProp .succ) = .unit .succ := rfl
@[simp] theorem unitCheckBotPol_dual :
    (unitCheckBotPol .dual : Struct L AtProp .prec) = .unit .prec := rfl
@[simp] theorem Sequent.ofPol_pos (u : PrecStruct L AtProp) (v : SuccStruct L AtProp) :
    Sequent.ofPol .pos u v = ⟨u, v⟩ := rfl
@[simp] theorem Sequent.ofPol_dual (u : SuccStruct L AtProp) (v : PrecStruct L AtProp) :
    Sequent.ofPol .dual u v = ⟨v, u⟩ := rfl

@[simp] theorem plugF_self {f : F} (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) : plugF i passive X i = X := by simp [plugF]
@[simp] theorem plugF_ne {f : F} (i k : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) (h : k ≠ i) :
    plugF i passive X k = passive k h := by simp [plugF, h]
theorem plugF_restrict {f : F} (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) :
    (fun k (_ : k ≠ i) ↦ plugF i passive X k) = passive := by
  funext k h; exact plugF_ne i k passive X h
@[simp] theorem plugF_eta {f : F} (i : Fin (L.arityF f))
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    plugF i (fun k _ ↦ args k) (args i) = args := by
  funext k; unfold plugF; split_ifs with h <;> [subst h; skip] <;> rfl
@[simp] theorem Struct.sharpF_plugF (f : F) (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) (Y : SuccStruct L AtProp) :
    Struct.sharpF f i (fun k _ ↦ plugF i passive X k) Y = .sharpF f i passive Y := by
  rw [plugF_restrict]

@[simp] theorem plugG_self {g : G} (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) : plugG j passive Y j = Y := by simp [plugG]
@[simp] theorem plugG_ne {g : G} (j k : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) (h : k ≠ j) :
    plugG j passive Y k = passive k h := by simp [plugG, h]
theorem plugG_restrict {g : G} (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) :
    (fun k (_ : k ≠ j) ↦ plugG j passive Y k) = passive := by
  funext k h; exact plugG_ne j k passive Y h
@[simp] theorem plugG_eta {g : G} (j : Fin (L.arityG g))
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    plugG j (fun k _ ↦ args k) (args j) = args := by
  funext k; unfold plugG; split_ifs with h <;> [subst h; skip] <;> rfl
@[simp] theorem Struct.flatG_plugG (g : G) (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) (X : PrecStruct L AtProp) :
    Struct.flatG g j (fun k _ ↦ plugG j passive Y k) X = .flatG g j passive X := by
  rw [plugG_restrict]
end StructAPI

/-- Single-step bidirectional display postulate relation covering all four adjunction and
Galois-connection pairs ($\hat{g}^\flat_h \dashv \check{g}$, $\hat{f} \dashv \check{f}^\sharp_i$,
$(\hat{f}, \hat{f}^\sharp_j)$, and $(\check{g}, \check{g}^\flat_k)$) via `Sequent.ofPol`. -/
inductive DisplayStep {F G AtProp : Type*} {L : LESignature F G} :
    Sequent L AtProp → Sequent L AtProp → Prop where
  | hatFToSharpF (f : F) (i : Fin (L.arityF f))
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (Y : SuccStruct L AtProp) :
      DisplayStep ⟨.hatF f args, Y⟩
        (Sequent.ofPol (L.epsF f i) (args i) (.sharpF f i (fun k _ ↦ args k) Y))
  | sharpFToHatF (f : F) (i : Fin (L.arityF f))
      (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) (Y : SuccStruct L AtProp) :
      DisplayStep (Sequent.ofPol (L.epsF f i) X (.sharpF f i passive Y))
        ⟨.hatF f (plugF i passive X), Y⟩
  | checkGToFlatG (g : G) (j : Fin (L.arityG g)) (X : PrecStruct L AtProp)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      DisplayStep ⟨X, .checkG g args⟩
        (Sequent.ofPol (L.epsG g j) (.flatG g j (fun k _ ↦ args k) X) (args j))
  | flatGToCheckG (g : G) (j : Fin (L.arityG g)) (X : PrecStruct L AtProp)
      (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
      (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) :
      DisplayStep (Sequent.ofPol (L.epsG g j) (.flatG g j passive X) Y)
        ⟨X, .checkG g (plugG j passive Y)⟩

/-- Every single-step display postulate is symmetric. -/
theorem DisplayStep.symm {F G AtProp : Type*} {L : LESignature F G}
    {S₁ S₂ : Sequent L AtProp} (h : DisplayStep S₁ S₂) : DisplayStep S₂ S₁ := by
  cases h with
  | hatFToSharpF f i args Y =>
    simpa using DisplayStep.sharpFToHatF f i (fun k _ ↦ args k) (args i) Y
  | sharpFToHatF f i passive X Y =>
    simpa using DisplayStep.hatFToSharpF f i (plugF i passive X) Y
  | checkGToFlatG g j X args =>
    simpa using DisplayStep.flatGToCheckG g j X (fun k _ ↦ args k) (args j)
  | flatGToCheckG g j X passive Y =>
    simpa using DisplayStep.checkGToFlatG g j X (plugG j passive Y)

/-- Display equivalence $S_1 \equiv S_2$ generated by finitely many display postulates. -/
@[expose] def DisplayEquiv {F G AtProp : Type*} {L : LESignature F G} :
    Sequent L AtProp → Sequent L AtProp → Prop :=
  Relation.EqvGen (@DisplayStep F G AtProp L)

theorem DisplayEquiv.ofStep {F G AtProp : Type*} {L : LESignature F G}
    {S₁ S₂ : Sequent L AtProp} (h : DisplayStep S₁ S₂) : DisplayEquiv S₁ S₂ :=
  Relation.EqvGen.rel S₁ S₂ h
@[refl] theorem DisplayEquiv.refl {F G AtProp : Type*} {L : LESignature F G}
    (S : Sequent L AtProp) : DisplayEquiv S S := Relation.EqvGen.refl S
@[symm] theorem DisplayEquiv.symm {F G AtProp : Type*} {L : LESignature F G}
    {S₁ S₂ : Sequent L AtProp} (h : DisplayEquiv S₁ S₂) : DisplayEquiv S₂ S₁ :=
  Relation.EqvGen.symm S₁ S₂ h
@[trans] theorem DisplayEquiv.trans {F G AtProp : Type*} {L : LESignature F G}
    {S₁ S₂ S₃ : Sequent L AtProp} (h₁ : DisplayEquiv S₁ S₂) (h₂ : DisplayEquiv S₂ S₃) :
    DisplayEquiv S₁ S₃ := Relation.EqvGen.trans S₁ S₂ S₃ h₁ h₂

/-- `Setoid` on `Sequent L AtProp` induced by display equivalence. -/
def Sequent.displaySetoid {F G AtProp : Type*} (L : LESignature F G) :
    Setoid (Sequent L AtProp) where
  r := DisplayEquiv
  iseqv := ⟨DisplayEquiv.refl, DisplayEquiv.symm, DisplayEquiv.trans⟩

/-! ### Residual-free structures and sequent complexity -/

/-- Predicate asserting that a structure contains no residual connectives (`sharpF` or `flatG`). -/
@[expose] def Struct.NoResiduals {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side}, Struct L AtProp s → Prop
  | _, .fml _ _ | _, .unit _ => True
  | _, .hatF _ args | _, .checkG _ args => ∀ k, (args k).NoResiduals
  | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => False

/-- Predicate asserting that neither side of a sequent contains residual connectives. -/
@[expose] def Sequent.NoResiduals {F G AtProp : Type*} {L : LESignature F G}
    (S : Sequent L AtProp) : Prop := S.lhs.NoResiduals ∧ S.rhs.NoResiduals

/-- Complexity of a formula: twice the number of logical connectives plus twice the number of
propositional atoms. -/
@[expose] def Formula.complexity {F G AtProp : Type*} {L : LESignature F G} :
    Formula L AtProp → ℕ
  | .var _ | .bot | .top => 2
  | .inf φ ψ | .sup φ ψ => 2 + φ.complexity + ψ.complexity
  | .opF _ args | .opG _ args => 2 + ∑ k, (args k).complexity

/-- Complexity of a display structure: logical connectives counted twice, structural connectives in
$S_{\mathcal{F}} \cup S_{\mathcal{G}}$ counted once, structural units $\hat{\top}, \check{\bot}$
counted as `0`, and propositional atoms counted twice. -/
@[expose] def Struct.complexity {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side}, Struct L AtProp s → ℕ
  | _, .fml _ φ => φ.complexity
  | _, .unit _ => 0
  | _, .hatF _ args | _, .checkG _ args => 1 + ∑ k, (args k).complexity
  | _, .sharpF _ i passive active =>
    1 + active.complexity + ∑ k, if h : k = i then 0 else (passive k h).complexity
  | _, .flatG _ j passive active =>
    1 + active.complexity + ∑ k, if h : k = j then 0 else (passive k h).complexity

/-- Complexity of a sequent: sum of the complexities of its precedent and succedent structures. -/
@[expose] def Sequent.complexity {F G AtProp : Type*} {L : LESignature F G}
    (S : Sequent L AtProp) : ℕ := S.lhs.complexity + S.rhs.complexity

section ComplexityAndResidualsAPI
variable {F G AtProp : Type*} {L : LESignature F G}

@[simp] theorem Struct.noResiduals_fml (s : Side) (φ : Formula L AtProp) :
    (Struct.fml s φ).NoResiduals := trivial
@[simp] theorem Struct.noResiduals_unit (s : Side) :
    (Struct.unit s : Struct L AtProp s).NoResiduals := trivial
@[simp] theorem Struct.noResiduals_unitHatTopPol (e : Polarity) :
    (unitHatTopPol e : Struct L AtProp (Side.act e .prec)).NoResiduals := trivial
@[simp] theorem Struct.noResiduals_unitCheckBotPol (e : Polarity) :
    (unitCheckBotPol e : Struct L AtProp (Side.act e .succ)).NoResiduals := trivial
@[simp] theorem Struct.noResiduals_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    (Struct.hatF f args).NoResiduals ↔ ∀ k, (args k).NoResiduals := Iff.rfl
@[simp] theorem Struct.noResiduals_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    (Struct.checkG g args).NoResiduals ↔ ∀ k, (args k).NoResiduals := Iff.rfl
@[simp] theorem Struct.noResiduals_sharpF (f : F) (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (active : SuccStruct L AtProp) : ¬ (Struct.sharpF f i passive active).NoResiduals := id
@[simp] theorem Struct.noResiduals_flatG (g : G) (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (active : PrecStruct L AtProp) : ¬ (Struct.flatG g j passive active).NoResiduals := id
@[simp] theorem Sequent.noResiduals_mk (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    (Sequent.mk X Y).NoResiduals ↔ X.NoResiduals ∧ Y.NoResiduals := Iff.rfl
@[simp] theorem Sequent.noResiduals_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    (Sequent.ofPol e u v).NoResiduals ↔ u.NoResiduals ∧ v.NoResiduals := by
  cases e <;> simp [Sequent.ofPol, Sequent.NoResiduals, and_comm]

/-- Decidability of `Struct.NoResiduals`. -/
@[expose] def Struct.decidableNoResiduals :
    ∀ {s : Side} (X : Struct L AtProp s), Decidable X.NoResiduals
  | _, .fml _ _ | _, .unit _ => isTrue trivial
  | _, .hatF _ args | _, .checkG _ args =>
    let _ := fun k ↦ Struct.decidableNoResiduals (args k)
    Fintype.decidableForallFintype
  | _, .sharpF _ _ _ _ | _, .flatG _ _ _ _ => isFalse id

instance instDecidableStructNoResiduals {s : Side} (X : Struct L AtProp s) :
    Decidable X.NoResiduals := Struct.decidableNoResiduals X
instance instDecidableSequentNoResiduals (S : Sequent L AtProp) : Decidable S.NoResiduals :=
  instDecidableAnd

@[simp] theorem Formula.complexity_var (p : AtProp) :
    (Formula.var p : Formula L AtProp).complexity = 2 := rfl
@[simp] theorem Formula.complexity_bot : (Formula.bot : Formula L AtProp).complexity = 2 := rfl
@[simp] theorem Formula.complexity_top : (Formula.top : Formula L AtProp).complexity = 2 := rfl
@[simp] theorem Formula.complexity_inf (φ ψ : Formula L AtProp) :
    (Formula.inf φ ψ).complexity = 2 + φ.complexity + ψ.complexity := rfl
@[simp] theorem Formula.complexity_sup (φ ψ : Formula L AtProp) :
    (Formula.sup φ ψ).complexity = 2 + φ.complexity + ψ.complexity := rfl
@[simp] theorem Formula.complexity_opF (f : F) (args : Fin (L.arityF f) → Formula L AtProp) :
    (Formula.opF f args).complexity = 2 + ∑ k, (args k).complexity := rfl
@[simp] theorem Formula.complexity_opG (g : G) (args : Fin (L.arityG g) → Formula L AtProp) :
    (Formula.opG g args).complexity = 2 + ∑ k, (args k).complexity := rfl

theorem Formula.two_le_complexity (φ : Formula L AtProp) : 2 ≤ φ.complexity := by
  cases φ <;> simp <;> omega

@[simp] theorem Struct.complexity_fml (s : Side) (φ : Formula L AtProp) :
    (Struct.fml s φ).complexity = φ.complexity := rfl
@[simp] theorem Struct.complexity_unit (s : Side) :
    (Struct.unit s : Struct L AtProp s).complexity = 0 := rfl
@[simp] theorem Struct.complexity_unitHatTopPol (e : Polarity) :
    (unitHatTopPol e : Struct L AtProp (Side.act e .prec)).complexity = 0 := rfl
@[simp] theorem Struct.complexity_unitCheckBotPol (e : Polarity) :
    (unitCheckBotPol e : Struct L AtProp (Side.act e .succ)).complexity = 0 := rfl
@[simp] theorem Struct.complexity_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    (Struct.hatF f args).complexity = 1 + ∑ k, (args k).complexity := rfl
@[simp] theorem Struct.complexity_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    (Struct.checkG g args).complexity = 1 + ∑ k, (args k).complexity := rfl
@[simp] theorem Struct.complexity_sharpF (f : F) (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (active : SuccStruct L AtProp) : (Struct.sharpF f i passive active).complexity =
      1 + active.complexity + ∑ k, if h : k = i then 0 else (passive k h).complexity := rfl
@[simp] theorem Struct.complexity_flatG (g : G) (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (active : PrecStruct L AtProp) : (Struct.flatG g j passive active).complexity =
      1 + active.complexity + ∑ k, if h : k = j then 0 else (passive k h).complexity := rfl
@[simp] theorem Sequent.complexity_mk (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    (Sequent.mk X Y).complexity = X.complexity + Y.complexity := rfl
@[simp] theorem Sequent.complexity_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    (Sequent.ofPol e u v).complexity = u.complexity + v.complexity := by
  cases e <;> simp [Sequent.ofPol, Sequent.complexity, add_comm]

theorem Struct.complexity_eq_zero_iff {s : Side} (X : Struct L AtProp s) :
    X.complexity = 0 ↔ X = .unit s := by
  cases X with
  | fml s φ => have := φ.two_le_complexity; simp only [complexity_fml]; exact ⟨by omega, nofun⟩
  | unit s => simp
  | hatF _ _ | checkG _ _ | sharpF _ _ _ _ | flatG _ _ _ _ =>
    simp only [complexity_hatF, complexity_checkG, complexity_sharpF, complexity_flatG]
    exact ⟨by omega, nofun⟩

theorem Struct.complexity_pos_iff_ne_unit {s : Side} (X : Struct L AtProp s) :
    0 < X.complexity ↔ X ≠ .unit s := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, Struct.complexity_eq_zero_iff]

theorem complexity_hatF_lt_opF (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) :
    (Struct.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k))).complexity <
      (Struct.fml .prec (.opF f φs)).complexity := by simp
theorem complexity_checkG_lt_opG (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) :
    (Struct.checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k))).complexity <
      (Struct.fml .succ (.opG g φs)).complexity := by simp
theorem complexity_unit_lt_top :
    (Struct.unit .prec : PrecStruct L AtProp).complexity <
      (Struct.fml .prec .top : PrecStruct L AtProp).complexity := by simp
theorem complexity_unit_lt_bot :
    (Struct.unit .succ : SuccStruct L AtProp).complexity <
      (Struct.fml .succ .bot : SuccStruct L AtProp).complexity := by simp
end ComplexityAndResidualsAPI

private theorem fin_sum_eq_add_ite_ne {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    (∑ k, w k) = w i + ∑ k, if k = i then 0 else w k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1; symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]

/-- Single-step display postulates preserve sequent complexity. -/
theorem DisplayStep.complexity_eq {F G AtProp : Type*} {L : LESignature F G}
    {S₁ S₂ : Sequent L AtProp} (h : DisplayStep S₁ S₂) : S₁.complexity = S₂.complexity := by
  cases h with
  | hatFToSharpF f i args Y =>
    simp only [Sequent.complexity_mk, Struct.complexity_hatF, Sequent.complexity_ofPol,
      Struct.complexity_sharpF, dite_eq_ite]
    rw [fin_sum_eq_add_ite_ne (fun k ↦ (args k).complexity) i]; omega
  | sharpFToHatF f i passive X Y =>
    simp only [Sequent.complexity_ofPol, Struct.complexity_sharpF, Sequent.complexity_mk,
      Struct.complexity_hatF]
    rw [fin_sum_eq_add_ite_ne (fun k ↦ (plugF i passive X k).complexity) i, plugF_self]
    have hsum : (∑ k, if k = i then 0 else (plugF i passive X k).complexity) =
        ∑ k, if h : k = i then 0 else (passive k h).complexity :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> [rfl; rw [plugF_ne i k passive X hk]]
    rw [hsum]; omega
  | checkGToFlatG g j X args =>
    simp only [Sequent.complexity_mk, Struct.complexity_checkG, Sequent.complexity_ofPol,
      Struct.complexity_flatG, dite_eq_ite]
    rw [fin_sum_eq_add_ite_ne (fun k ↦ (args k).complexity) j]; omega
  | flatGToCheckG g j X passive Y =>
    simp only [Sequent.complexity_ofPol, Struct.complexity_flatG, Sequent.complexity_mk,
      Struct.complexity_checkG]
    rw [fin_sum_eq_add_ite_ne (fun k ↦ (plugG j passive Y k).complexity) j, plugG_self]
    have hsum : (∑ k, if k = j then 0 else (plugG j passive Y k).complexity) =
        ∑ k, if h : k = j then 0 else (passive k h).complexity :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> [rfl; rw [plugG_ne j k passive Y hk]]
    rw [hsum]; omega

/-- Display-equivalent sequents have identical complexity. -/
theorem DisplayEquiv.complexity_eq {F G AtProp : Type*} {L : LESignature F G}
    {S₁ S₂ : Sequent L AtProp} (h : DisplayEquiv S₁ S₂) : S₁.complexity = S₂.complexity := by
  induction h with
  | rel _ _ hs => exact hs.complexity_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Cut-free and full proper display calculi $\underline{\mathrm{D.LE}}$ and $\mathrm{D.LE}$ -/

/-- Cut-free proper display calculus $\underline{\mathrm{D.LE}}$ for $\mathbf{L}_{\mathrm{LE}}$. -/
inductive DLECutFreeDeriv {F G AtProp : Type*} (L : LESignature F G) :
    Sequent L AtProp → Prop where
  | idVar (p : AtProp) : DLECutFreeDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩
  | display {S₁ S₂ : Sequent L AtProp} :
      DisplayStep S₁ S₂ → DLECutFreeDeriv L S₁ → DLECutFreeDeriv L S₂
  | topW (X : PrecStruct L AtProp) {Y : SuccStruct L AtProp} :
      DLECutFreeDeriv L ⟨.unit .prec, Y⟩ → DLECutFreeDeriv L ⟨X, Y⟩
  | botW {X : PrecStruct L AtProp} (Y : SuccStruct L AtProp) :
      DLECutFreeDeriv L ⟨X, .unit .succ⟩ → DLECutFreeDeriv L ⟨X, Y⟩
  | topL {Y : SuccStruct L AtProp} :
      DLECutFreeDeriv L ⟨.unit .prec, Y⟩ → DLECutFreeDeriv L ⟨.fml .prec .top, Y⟩
  | topR : DLECutFreeDeriv L ⟨.unit .prec, .fml .succ .top⟩
  | botL : DLECutFreeDeriv L ⟨.fml .prec .bot, .unit .succ⟩
  | botR {X : PrecStruct L AtProp} :
      DLECutFreeDeriv L ⟨X, .unit .succ⟩ → DLECutFreeDeriv L ⟨X, .fml .succ .bot⟩
  | infL1 {φ : Formula L AtProp} (ψ : Formula L AtProp) {Y : SuccStruct L AtProp} :
      DLECutFreeDeriv L ⟨.fml .prec φ, Y⟩ → DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩
  | infL2 (φ : Formula L AtProp) {ψ : Formula L AtProp} {Y : SuccStruct L AtProp} :
      DLECutFreeDeriv L ⟨.fml .prec ψ, Y⟩ → DLECutFreeDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩
  | infR {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp} :
      DLECutFreeDeriv L ⟨X, .fml .succ φ⟩ → DLECutFreeDeriv L ⟨X, .fml .succ ψ⟩ →
      DLECutFreeDeriv L ⟨X, .fml .succ (.inf φ ψ)⟩
  | supL {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp} :
      DLECutFreeDeriv L ⟨.fml .prec φ, Y⟩ → DLECutFreeDeriv L ⟨.fml .prec ψ, Y⟩ →
      DLECutFreeDeriv L ⟨.fml .prec (.sup φ ψ), Y⟩
  | supR1 {X : PrecStruct L AtProp} {φ : Formula L AtProp} (ψ : Formula L AtProp) :
      DLECutFreeDeriv L ⟨X, .fml .succ φ⟩ → DLECutFreeDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩
  | supR2 {X : PrecStruct L AtProp} (φ : Formula L AtProp) {ψ : Formula L AtProp} :
      DLECutFreeDeriv L ⟨X, .fml .succ ψ⟩ → DLECutFreeDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩
  | opGL (g : G) (φs : Fin (L.arityG g) → Formula L AtProp)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      (∀ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsG g k) (.fml (Side.act (L.epsG g k) .prec) (φs k)) (args k))) →
      DLECutFreeDeriv L ⟨.fml .prec (.opG g φs), .checkG g args⟩
  | opFR (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (φs : Fin (L.arityF f) → Formula L AtProp) :
      (∀ k, DLECutFreeDeriv L
        (Sequent.ofPol (L.epsF f k) (args k) (.fml (Side.act (L.epsF f k) .succ) (φs k)))) →
      DLECutFreeDeriv L ⟨.hatF f args, .fml .succ (.opF f φs)⟩
  | opFL (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) {Y : SuccStruct L AtProp} :
      DLECutFreeDeriv L ⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)), Y⟩ →
      DLECutFreeDeriv L ⟨.fml .prec (.opF f φs), Y⟩
  | opGR {X : PrecStruct L AtProp} (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) :
      DLECutFreeDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k))⟩ →
      DLECutFreeDeriv L ⟨X, .fml .succ (.opG g φs)⟩

/-- Full proper display calculus $\mathrm{D.LE}$ for $\mathbf{L}_{\mathrm{LE}}$, extending
$\underline{\mathrm{D.LE}}$ with `cut` on formulas. -/
inductive DLEDeriv {F G AtProp : Type*} (L : LESignature F G) :
    Sequent L AtProp → Prop where
  | idVar (p : AtProp) : DLEDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩
  | cut {X : PrecStruct L AtProp} {φ : Formula L AtProp} {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨X, .fml .succ φ⟩ → DLEDeriv L ⟨.fml .prec φ, Y⟩ → DLEDeriv L ⟨X, Y⟩
  | display {S₁ S₂ : Sequent L AtProp} :
      DisplayStep S₁ S₂ → DLEDeriv L S₁ → DLEDeriv L S₂
  | topW (X : PrecStruct L AtProp) {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨.unit .prec, Y⟩ → DLEDeriv L ⟨X, Y⟩
  | botW {X : PrecStruct L AtProp} (Y : SuccStruct L AtProp) :
      DLEDeriv L ⟨X, .unit .succ⟩ → DLEDeriv L ⟨X, Y⟩
  | topL {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨.unit .prec, Y⟩ → DLEDeriv L ⟨.fml .prec .top, Y⟩
  | topR : DLEDeriv L ⟨.unit .prec, .fml .succ .top⟩
  | botL : DLEDeriv L ⟨.fml .prec .bot, .unit .succ⟩
  | botR {X : PrecStruct L AtProp} :
      DLEDeriv L ⟨X, .unit .succ⟩ → DLEDeriv L ⟨X, .fml .succ .bot⟩
  | infL1 {φ : Formula L AtProp} (ψ : Formula L AtProp) {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨.fml .prec φ, Y⟩ → DLEDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩
  | infL2 (φ : Formula L AtProp) {ψ : Formula L AtProp} {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨.fml .prec ψ, Y⟩ → DLEDeriv L ⟨.fml .prec (.inf φ ψ), Y⟩
  | infR {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp} :
      DLEDeriv L ⟨X, .fml .succ φ⟩ → DLEDeriv L ⟨X, .fml .succ ψ⟩ →
      DLEDeriv L ⟨X, .fml .succ (.inf φ ψ)⟩
  | supL {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨.fml .prec φ, Y⟩ → DLEDeriv L ⟨.fml .prec ψ, Y⟩ →
      DLEDeriv L ⟨.fml .prec (.sup φ ψ), Y⟩
  | supR1 {X : PrecStruct L AtProp} {φ : Formula L AtProp} (ψ : Formula L AtProp) :
      DLEDeriv L ⟨X, .fml .succ φ⟩ → DLEDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩
  | supR2 {X : PrecStruct L AtProp} (φ : Formula L AtProp) {ψ : Formula L AtProp} :
      DLEDeriv L ⟨X, .fml .succ ψ⟩ → DLEDeriv L ⟨X, .fml .succ (.sup φ ψ)⟩
  | opGL (g : G) (φs : Fin (L.arityG g) → Formula L AtProp)
      (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
      (∀ k, DLEDeriv L
        (Sequent.ofPol (L.epsG g k) (.fml (Side.act (L.epsG g k) .prec) (φs k)) (args k))) →
      DLEDeriv L ⟨.fml .prec (.opG g φs), .checkG g args⟩
  | opFR (f : F)
      (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
      (φs : Fin (L.arityF f) → Formula L AtProp) :
      (∀ k, DLEDeriv L
        (Sequent.ofPol (L.epsF f k) (args k) (.fml (Side.act (L.epsF f k) .succ) (φs k)))) →
      DLEDeriv L ⟨.hatF f args, .fml .succ (.opF f φs)⟩
  | opFL (f : F) (φs : Fin (L.arityF f) → Formula L AtProp) {Y : SuccStruct L AtProp} :
      DLEDeriv L ⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)), Y⟩ →
      DLEDeriv L ⟨.fml .prec (.opF f φs), Y⟩
  | opGR {X : PrecStruct L AtProp} (g : G) (φs : Fin (L.arityG g) → Formula L AtProp) :
      DLEDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k))⟩ →
      DLEDeriv L ⟨X, .fml .succ (.opG g φs)⟩

section DLEMeta
variable {F G AtProp : Type*} {L : LESignature F G}

/-- Every cut-free $\underline{\mathrm{D.LE}}$-derivation is a $\mathrm{D.LE}$-derivation. -/
theorem DLECutFreeDeriv.toDLEDeriv {S : Sequent L AtProp}
    (h : DLECutFreeDeriv L S) : DLEDeriv L S := by
  induction h with
  | idVar p => exact .idVar p
  | display hs _ ih => exact .display hs ih
  | topW X _ ih => exact .topW X ih
  | botW Y _ ih => exact .botW Y ih
  | topL _ ih => exact .topL ih
  | topR => exact .topR
  | botL => exact .botL
  | botR _ ih => exact .botR ih
  | infL1 ψ _ ih => exact .infL1 ψ ih
  | infL2 φ _ ih => exact .infL2 φ ih
  | infR _ _ ih₁ ih₂ => exact .infR ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact .supL ih₁ ih₂
  | supR1 ψ _ ih => exact .supR1 ψ ih
  | supR2 φ _ ih => exact .supR2 φ ih
  | opGL g φs args _ ih => exact .opGL g φs args ih
  | opFR f args φs _ ih => exact .opFR f args φs ih
  | opFL f φs _ ih => exact .opFL f φs ih
  | opGR g φs _ ih => exact .opGR g φs ih

/-- General formula identity $\varphi \vdash \varphi$ is cut-free derivable in
$\underline{\mathrm{D.LE}}$. -/
theorem DLECutFreeDeriv.id_formula (φ : Formula L AtProp) :
    DLECutFreeDeriv L ⟨.fml .prec φ, .fml .succ φ⟩ := by
  induction φ with
  | var p => exact .idVar p
  | bot => exact .botR .botL
  | top => exact .topL .topR
  | inf ψ₁ ψ₂ ih₁ ih₂ => exact .infR (.infL1 ψ₂ ih₁) (.infL2 ψ₁ ih₂)
  | sup ψ₁ ψ₂ ih₁ ih₂ => exact .supL (.supR1 ψ₂ ih₁) (.supR2 ψ₁ ih₂)
  | opF f φs ih =>
    exact .opFL f φs (.opFR f _ φs fun k ↦ by cases L.epsF f k <;> exact ih k)
  | opG g φs ih =>
    exact .opGR g φs (.opGL g φs _ fun k ↦ by cases L.epsG g k <;> exact ih k)

/-- General formula identity $\varphi \vdash \varphi$ is derivable in $\mathrm{D.LE}$. -/
theorem DLEDeriv.id_formula (φ : Formula L AtProp) :
    DLEDeriv L ⟨.fml .prec φ, .fml .succ φ⟩ := (DLECutFreeDeriv.id_formula φ).toDLEDeriv

/-- Cut-free derivability in $\underline{\mathrm{D.LE}}$ is invariant under display equivalence. -/
theorem DLECutFreeDeriv.displayEquiv_iff {S₁ S₂ : Sequent L AtProp} (h : DisplayEquiv S₁ S₂) :
    DLECutFreeDeriv L S₁ ↔ DLECutFreeDeriv L S₂ := by
  induction h with
  | rel _ _ hs => exact ⟨.display hs, .display hs.symm⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Transport of cut-free $\underline{\mathrm{D.LE}}$-derivations along display equivalence. -/
theorem DLECutFreeDeriv.displayEquiv {S₁ S₂ : Sequent L AtProp}
    (heq : DisplayEquiv S₁ S₂) (h : DLECutFreeDeriv L S₁) : DLECutFreeDeriv L S₂ :=
  (DLECutFreeDeriv.displayEquiv_iff heq).mp h

/-- Derivability in $\mathrm{D.LE}$ is invariant under display equivalence. -/
theorem DLEDeriv.displayEquiv_iff {S₁ S₂ : Sequent L AtProp} (h : DisplayEquiv S₁ S₂) :
    DLEDeriv L S₁ ↔ DLEDeriv L S₂ := by
  induction h with
  | rel _ _ hs => exact ⟨.display hs, .display hs.symm⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Transport of $\mathrm{D.LE}$-derivations along display equivalence. -/
theorem DLEDeriv.displayEquiv {S₁ S₂ : Sequent L AtProp}
    (heq : DisplayEquiv S₁ S₂) (h : DLEDeriv L S₁) : DLEDeriv L S₂ :=
  (DLEDeriv.displayEquiv_iff heq).mp h

/-- Invertibility of $f_L$ in $\mathrm{D.LE}$: $f(\overline{\varphi}) \vdash \Sigma$ implies
$\hat{f}(\overline{\varphi}) \vdash \Sigma$. -/
theorem DLEDeriv.opFL_inv {f : F} {φs : Fin (L.arityF f) → Formula L AtProp}
    {Y : SuccStruct L AtProp} (h : DLEDeriv L ⟨.fml .prec (.opF f φs), Y⟩) :
    DLEDeriv L ⟨.hatF f (fun k ↦ .fml (Side.act (L.epsF f k) .prec) (φs k)), Y⟩ :=
  .cut (.opFR f _ φs fun k ↦ by cases L.epsF f k <;> exact DLEDeriv.id_formula (φs k)) h

/-- Invertibility of $g_R$ in $\mathrm{D.LE}$: $\Pi \vdash g(\overline{\varphi})$ implies
$\Pi \vdash \check{g}(\overline{\varphi})$. -/
theorem DLEDeriv.opGR_inv {X : PrecStruct L AtProp} {g : G}
    {φs : Fin (L.arityG g) → Formula L AtProp} (h : DLEDeriv L ⟨X, .fml .succ (.opG g φs)⟩) :
    DLEDeriv L ⟨X, .checkG g (fun k ↦ .fml (Side.act (L.epsG g k) .succ) (φs k))⟩ :=
  .cut h (.opGL g φs _ fun k ↦ by cases L.epsG g k <;> exact DLEDeriv.id_formula (φs k))

/-- Invertibility of $\top_L$ in $\mathrm{D.LE}$: $\top \vdash \Sigma$ implies
$\hat{\top} \vdash \Sigma$. -/
theorem DLEDeriv.topL_inv {Y : SuccStruct L AtProp}
    (h : DLEDeriv L ⟨.fml .prec .top, Y⟩) : DLEDeriv L ⟨.unit .prec, Y⟩ := .cut .topR h

/-- Invertibility of $\bot_R$ in $\mathrm{D.LE}$: $\Pi \vdash \bot$ implies
$\Pi \vdash \check{\bot}$. -/
theorem DLEDeriv.botR_inv {X : PrecStruct L AtProp}
    (h : DLEDeriv L ⟨X, .fml .succ .bot⟩) : DLEDeriv L ⟨X, .unit .succ⟩ := .cut h .botL

/-- Left projection invertibility of $\wedge_R$ in $\mathrm{D.LE}$. -/
theorem DLEDeriv.infR_inv1 {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp}
    (h : DLEDeriv L ⟨X, .fml .succ (.inf φ ψ)⟩) : DLEDeriv L ⟨X, .fml .succ φ⟩ :=
  .cut h (.infL1 ψ (DLEDeriv.id_formula φ))

/-- Right projection invertibility of $\wedge_R$ in $\mathrm{D.LE}$. -/
theorem DLEDeriv.infR_inv2 {X : PrecStruct L AtProp} {φ ψ : Formula L AtProp}
    (h : DLEDeriv L ⟨X, .fml .succ (.inf φ ψ)⟩) : DLEDeriv L ⟨X, .fml .succ ψ⟩ :=
  .cut h (.infL2 φ (DLEDeriv.id_formula ψ))

/-- Left injection invertibility of $\vee_L$ in $\mathrm{D.LE}$. -/
theorem DLEDeriv.supL_inv1 {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp}
    (h : DLEDeriv L ⟨.fml .prec (.sup φ ψ), Y⟩) : DLEDeriv L ⟨.fml .prec φ, Y⟩ :=
  .cut (.supR1 ψ (DLEDeriv.id_formula φ)) h

/-- Right injection invertibility of $\vee_L$ in $\mathrm{D.LE}$. -/
theorem DLEDeriv.supL_inv2 {φ ψ : Formula L AtProp} {Y : SuccStruct L AtProp}
    (h : DLEDeriv L ⟨.fml .prec (.sup φ ψ), Y⟩) : DLEDeriv L ⟨.fml .prec ψ, Y⟩ :=
  .cut (.supR2 φ (DLEDeriv.id_formula ψ)) h
end DLEMeta

/-! ### Uniform substitution on structures and embedding of $\mathbf{L}_{\mathrm{LE}}$ into
$\mathrm{D.LE}$ -/

/-- Uniform propositional substitution lifted to display structures. -/
def Struct.subst {F G AtProp : Type*} {L : LESignature F G}
    (σ : AtProp → Formula L AtProp) : ∀ {s : Side}, Struct L AtProp s → Struct L AtProp s
  | _, .fml s φ => .fml s (Formula.subst σ φ)
  | _, .unit s => .unit s
  | _, .hatF f args => .hatF f (fun k ↦ Struct.subst σ (args k))
  | _, .checkG g args => .checkG g (fun k ↦ Struct.subst σ (args k))
  | _, .sharpF f i pas act =>
    .sharpF f i (fun k hk ↦ Struct.subst σ (pas k hk)) (Struct.subst σ act)
  | _, .flatG g j pas act =>
    .flatG g j (fun k hk ↦ Struct.subst σ (pas k hk)) (Struct.subst σ act)

/-- Uniform propositional substitution lifted to sequents. -/
def Sequent.subst {F G AtProp : Type*} {L : LESignature F G}
    (σ : AtProp → Formula L AtProp) (S : Sequent L AtProp) : Sequent L AtProp :=
  ⟨Struct.subst σ S.lhs, Struct.subst σ S.rhs⟩

section EmbeddingToDLE
variable {F G AtProp : Type*} {L : LESignature F G}

private theorem Sequent.subst_ofPol (σ : AtProp → Formula L AtProp) (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (v : Struct L AtProp (Side.act e .succ)) :
    Sequent.subst σ (Sequent.ofPol e u v) =
      Sequent.ofPol e (Struct.subst σ u) (Struct.subst σ v) := by cases e <;> rfl

private theorem plugF_subst (σ : AtProp → Formula L AtProp) {f : F} (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (X : Struct L AtProp (Side.act (L.epsF f i) .prec)) :
    (fun k ↦ Struct.subst σ (plugF i passive X k)) =
      plugF i (fun k hk ↦ Struct.subst σ (passive k hk)) (Struct.subst σ X) := by
  funext k; unfold plugF; split_ifs with h <;> [subst h; skip] <;> rfl

private theorem plugG_subst (σ : AtProp → Formula L AtProp) {g : G} (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (Y : Struct L AtProp (Side.act (L.epsG g j) .succ)) :
    (fun k ↦ Struct.subst σ (plugG j passive Y k)) =
      plugG j (fun k hk ↦ Struct.subst σ (passive k hk)) (Struct.subst σ Y) := by
  funext k; unfold plugG; split_ifs with h <;> [subst h; skip] <;> rfl

/-- Single-step display postulates are preserved under uniform substitution. -/
theorem DisplayStep.subst (σ : AtProp → Formula L AtProp) {S₁ S₂ : Sequent L AtProp}
    (h : DisplayStep S₁ S₂) : DisplayStep (Sequent.subst σ S₁) (Sequent.subst σ S₂) := by
  cases h with
  | hatFToSharpF f i args Y =>
    rw [Sequent.subst_ofPol]; exact .hatFToSharpF f i _ (Struct.subst σ Y)
  | sharpFToHatF f i passive X Y =>
    rw [Sequent.subst_ofPol]
    simpa [Sequent.subst, Struct.subst, plugF_subst] using
      DisplayStep.sharpFToHatF f i (fun k hk ↦ Struct.subst σ (passive k hk))
        (Struct.subst σ X) (Struct.subst σ Y)
  | checkGToFlatG g j X args =>
    rw [Sequent.subst_ofPol]; exact .checkGToFlatG g j (Struct.subst σ X) _
  | flatGToCheckG g j X passive Y =>
    rw [Sequent.subst_ofPol]
    simpa [Sequent.subst, Struct.subst, plugG_subst] using
      DisplayStep.flatGToCheckG g j (Struct.subst σ X)
        (fun k hk ↦ Struct.subst σ (passive k hk)) (Struct.subst σ Y)

/-- Cut-free $\underline{\mathrm{D.LE}}$-derivations are closed under uniform substitution. -/
theorem DLECutFreeDeriv.subst (σ : AtProp → Formula L AtProp) {S : Sequent L AtProp}
    (h : DLECutFreeDeriv L S) : DLECutFreeDeriv L (Sequent.subst σ S) := by
  induction h with
  | idVar p => exact DLECutFreeDeriv.id_formula (σ p)
  | display hs _ ih => exact .display (hs.subst σ) ih
  | topW X _ ih => exact .topW (Struct.subst σ X) ih
  | botW Y _ ih => exact .botW (Struct.subst σ Y) ih
  | topL _ ih => exact .topL ih
  | topR => exact .topR
  | botL => exact .botL
  | botR _ ih => exact .botR ih
  | infL1 ψ _ ih => exact .infL1 (Formula.subst σ ψ) ih
  | infL2 φ _ ih => exact .infL2 (Formula.subst σ φ) ih
  | infR _ _ ih₁ ih₂ => exact .infR ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact .supL ih₁ ih₂
  | supR1 ψ _ ih => exact .supR1 (Formula.subst σ ψ) ih
  | supR2 φ _ ih => exact .supR2 (Formula.subst σ φ) ih
  | opGL g φs args _ ih =>
    exact .opGL g _ _ fun k ↦ by simpa [Sequent.subst_ofPol, Struct.subst] using ih k
  | opFR f args φs _ ih =>
    exact .opFR f _ _ fun k ↦ by simpa [Sequent.subst_ofPol, Struct.subst] using ih k
  | opFL f φs _ ih => exact .opFL f (fun k ↦ Formula.subst σ (φs k)) ih
  | opGR g φs _ ih => exact .opGR g (fun k ↦ Formula.subst σ (φs k)) ih

/-- Full $\mathrm{D.LE}$-derivations are closed under uniform substitution. -/
theorem DLEDeriv.subst (σ : AtProp → Formula L AtProp) {S : Sequent L AtProp}
    (h : DLEDeriv L S) : DLEDeriv L (Sequent.subst σ S) := by
  induction h with
  | idVar p => exact DLEDeriv.id_formula (σ p)
  | cut _ _ ih₁ ih₂ => exact .cut ih₁ ih₂
  | display hs _ ih => exact .display (hs.subst σ) ih
  | topW X _ ih => exact .topW (Struct.subst σ X) ih
  | botW Y _ ih => exact .botW (Struct.subst σ Y) ih
  | topL _ ih => exact .topL ih
  | topR => exact .topR
  | botL => exact .botL
  | botR _ ih => exact .botR ih
  | infL1 ψ _ ih => exact .infL1 (Formula.subst σ ψ) ih
  | infL2 φ _ ih => exact .infL2 (Formula.subst σ φ) ih
  | infR _ _ ih₁ ih₂ => exact .infR ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact .supL ih₁ ih₂
  | supR1 ψ _ ih => exact .supR1 (Formula.subst σ ψ) ih
  | supR2 φ _ ih => exact .supR2 (Formula.subst σ φ) ih
  | opGL g φs args _ ih =>
    exact .opGL g _ _ fun k ↦ by simpa [Sequent.subst_ofPol, Struct.subst] using ih k
  | opFR f args φs _ ih =>
    exact .opFR f _ _ fun k ↦ by simpa [Sequent.subst_ofPol, Struct.subst] using ih k
  | opFL f φs _ ih => exact .opFL f (fun k ↦ Formula.subst σ (φs k)) ih
  | opGR g φs _ ih => exact .opGR g (fun k ↦ Formula.subst σ (φs k)) ih

private theorem plugF_fml_updateArg {f : F} (i : Fin (L.arityF f))
    (args : Fin (L.arityF f) → Formula L AtProp) (θ : Formula L AtProp) :
    plugF i (fun k _ ↦ .fml (Side.act (L.epsF f k) .prec) (args k))
      (.fml (Side.act (L.epsF f i) .prec) θ) =
      fun k ↦ .fml (Side.act (L.epsF f k) .prec) (updateArg args i θ k) := by
  funext k; unfold plugF updateArg; split_ifs with h <;> [subst h; skip] <;> rfl

private theorem plugG_fml_updateArg {g : G} (j : Fin (L.arityG g))
    (args : Fin (L.arityG g) → Formula L AtProp) (θ : Formula L AtProp) :
    plugG j (fun k _ ↦ .fml (Side.act (L.epsG g k) .succ) (args k))
      (.fml (Side.act (L.epsG g j) .succ) θ) =
      fun k ↦ .fml (Side.act (L.epsG g k) .succ) (updateArg args j θ k) := by
  funext k; unfold plugG updateArg; split_ifs with h <;> [subst h; skip] <;> rfl

private theorem dle_ofPol_supPol {e : Polarity} {ψ χ : Formula L AtProp}
    {v : Struct L AtProp (Side.act e .succ)}
    (h₁ : DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) ψ) v))
    (h₂ : DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) χ) v)) :
    DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) (Formula.supPol e ψ χ)) v) := by
  cases e <;> [exact .supL h₁ h₂; exact .infR h₁ h₂]

private theorem dle_ofPol_botPol {e : Polarity} (v : Struct L AtProp (Side.act e .succ)) :
    DLEDeriv L (Sequent.ofPol e (.fml (Side.act e .prec) (Formula.botPol e)) v) := by
  cases e <;> [exact .botW v .botL; exact .topW v .topR]

private theorem dle_ofPol_infPol {e : Polarity} {ψ χ : Formula L AtProp}
    {u : Struct L AtProp (Side.act e .prec)}
    (h₁ : DLEDeriv L (Sequent.ofPol e u (.fml (Side.act e .succ) ψ)))
    (h₂ : DLEDeriv L (Sequent.ofPol e u (.fml (Side.act e .succ) χ))) :
    DLEDeriv L (Sequent.ofPol e u (.fml (Side.act e .succ) (Formula.infPol e ψ χ))) := by
  cases e <;> [exact .infR h₁ h₂; exact .supL h₁ h₂]

private theorem dle_ofPol_topPol {e : Polarity} (u : Struct L AtProp (Side.act e .prec)) :
    DLEDeriv L (Sequent.ofPol e u (.fml (Side.act e .succ) (Formula.topPol e))) := by
  cases e <;> [exact .topW u .topR; exact .botW u .botL]

/-- Every sequent $\varphi \vdash \psi$ derivable in $\mathbf{L}_{\mathrm{LE}}$ is derivable in
$\mathrm{D.LE}$. -/
theorem BasicLEDeriv.toDLEDeriv {φ ψ : Formula L AtProp} (h : BasicLEDeriv L φ ψ) :
    DLEDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩ := by
  induction h with
  | botL φ => exact .botW (.fml .succ φ) .botL
  | refl φ => exact DLEDeriv.id_formula φ
  | topR φ => exact .topW (.fml .prec φ) .topR
  | supR1 φ ψ => exact .supR1 ψ (DLEDeriv.id_formula φ)
  | supR2 φ ψ => exact .supR2 φ (DLEDeriv.id_formula ψ)
  | infL1 φ ψ => exact .infL1 ψ (DLEDeriv.id_formula φ)
  | infL2 φ ψ => exact .infL2 φ (DLEDeriv.id_formula ψ)
  | opFDistr f i args ψ χ =>
    apply DLEDeriv.opFL f (updateArg args i (Formula.supPol (L.epsF f i) ψ χ))
    let rhsFml := Formula.sup (.opF f (updateArg args i ψ)) (.opF f (updateArg args i χ))
    let pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec) :=
      fun k _ ↦ .fml (Side.act (L.epsF f k) .prec) (args k)
    have hbr : ∀ θ, DLEDeriv L ⟨.fml .prec (.opF f (updateArg args i θ)), .fml .succ rhsFml⟩ →
        DLEDeriv L (Sequent.ofPol (L.epsF f i) (.fml (Side.act (L.epsF f i) .prec) θ)
          (.sharpF f i pas (.fml .succ rhsFml))) := fun θ hinj ↦ by
      have hp : (fun k (_ : k ≠ i) ↦
          Struct.fml (Side.act (L.epsF f k) .prec) (updateArg args i θ k)) = pas := by
        funext k hk; simp [pas, hk]
      simpa [hp] using DLEDeriv.display
        (DisplayStep.hatFToSharpF f i _ (.fml .succ rhsFml)) (DLEDeriv.opFL_inv hinj)
    simpa [pas, plugF_fml_updateArg] using DLEDeriv.display
      (DisplayStep.sharpFToHatF f i pas _ (.fml .succ rhsFml))
      (dle_ofPol_supPol (hbr ψ (.supR1 _ (.id_formula _))) (hbr χ (.supR2 _ (.id_formula _))))
  | opFBot f i args =>
    apply DLEDeriv.opFL f (updateArg args i (Formula.botPol (L.epsF f i)))
    apply DLEDeriv.botR
    let pas : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec) :=
      fun k _ ↦ .fml (Side.act (L.epsF f k) .prec) (args k)
    simpa [pas, plugF_fml_updateArg] using DLEDeriv.display
      (DisplayStep.sharpFToHatF f i pas _ (.unit .succ))
      (dle_ofPol_botPol (.sharpF f i pas (.unit .succ)))
  | opGDistr g j args ψ χ =>
    apply DLEDeriv.opGR g (updateArg args j (Formula.infPol (L.epsG g j) ψ χ))
    let lhsFml := Formula.inf (.opG g (updateArg args j ψ)) (.opG g (updateArg args j χ))
    let pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ) :=
      fun k _ ↦ .fml (Side.act (L.epsG g k) .succ) (args k)
    have hbr : ∀ θ, DLEDeriv L ⟨.fml .prec lhsFml, .fml .succ (.opG g (updateArg args j θ))⟩ →
        DLEDeriv L (Sequent.ofPol (L.epsG g j) (.flatG g j pas (.fml .prec lhsFml))
          (.fml (Side.act (L.epsG g j) .succ) θ)) := fun θ hproj ↦ by
      have hp : (fun k (_ : k ≠ j) ↦
          Struct.fml (Side.act (L.epsG g k) .succ) (updateArg args j θ k)) = pas := by
        funext k hk; simp [pas, hk]
      simpa [hp] using DLEDeriv.display
        (DisplayStep.checkGToFlatG g j (.fml .prec lhsFml) _) (DLEDeriv.opGR_inv hproj)
    simpa [pas, plugG_fml_updateArg] using DLEDeriv.display
      (DisplayStep.flatGToCheckG g j (.fml .prec lhsFml) pas _)
      (dle_ofPol_infPol (hbr ψ (.infL1 _ (.id_formula _))) (hbr χ (.infL2 _ (.id_formula _))))
  | opGTop g j args =>
    apply DLEDeriv.opGR g (updateArg args j (Formula.topPol (L.epsG g j)))
    apply DLEDeriv.topL
    let pas : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ) :=
      fun k _ ↦ .fml (Side.act (L.epsG g k) .succ) (args k)
    simpa [pas, plugG_fml_updateArg] using DLEDeriv.display (.flatGToCheckG g j (.unit .prec) pas _)
      (dle_ofPol_topPol (.flatG g j pas (.unit .prec)))
  | trans _ _ ih₁ ih₂ => exact .cut ih₁ ih₂
  | subst σ _ ih => exact ih.subst σ
  | infR _ _ ih₁ ih₂ => exact .infR ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact .supL ih₁ ih₂
  | monoF f i args _ ih =>
    refine .opFL f _ (.opFR f _ _ fun k ↦ ?_)
    by_cases hk : k = i
    · subst hk; cases hpol : L.epsF f k <;> simp_all
    · simp only [updateArg_ne _ _ _ _ hk]; cases L.epsF f k <;> exact DLEDeriv.id_formula (args k)
  | monoG g j args _ ih =>
    refine .opGR g _ (.opGL g _ _ fun k ↦ ?_)
    by_cases hk : k = j
    · subst hk; cases hpol : L.epsG g k <;> simp_all
    · simp only [updateArg_ne _ _ _ _ hk]; cases L.epsG g k <;> exact DLEDeriv.id_formula (args k)
end EmbeddingToDLE

end Papers.arxiv_2605_24717
