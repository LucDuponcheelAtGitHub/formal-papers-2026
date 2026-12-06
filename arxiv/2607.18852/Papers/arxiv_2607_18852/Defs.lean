module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.Fregean
public import PaperLib.Algebra.Universal.PrincipalCongruence
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.Order.Heyting.HilbertAlgebra
public import PaperLib.Order.Heyting.PosetComb
public import PaperLib.Order.Heyting.Subdirect
public import PaperLib.Order.UpperLower.Antichain

/-!
# Shared Definitions for Free Hilbert Algebras and Brouwerian Semilattices (`arXiv:2607.18852v1`)

Core paper-level definitions and shared API for the formalization of Kowalski and
Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), built on canonical `Mathlib` and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.18852».varHi`, `Papers.«arxiv-2607.18852».varBr`,
  `Papers.«arxiv-2607.18852».varHo`, `Papers.«arxiv-2607.18852».varBo`,
  `Papers.«arxiv-2607.18852».SubvarietyClass`: varieties of Hilbert algebras, Brouwerian
  semilattices, their zero-expanded counterparts, and their subvariety lattices.
- `Papers.«arxiv-2607.18852».brouwerianToHilbert`,
  `Papers.«arxiv-2607.18852».brouwerianZeroToHilbertZero`: implication reducts $\mathbf{B}^\to$.
- `Papers.«arxiv-2607.18852».CmPoset`, `Papers.«arxiv-2607.18852».cmCover`,
  `Papers.«arxiv-2607.18852».IsOpremum`, `Papers.«arxiv-2607.18852».irrElements`,
  `Papers.«arxiv-2607.18852».AcAlg`, `Papers.«arxiv-2607.18852».cmMapSSet`,
  `Papers.«arxiv-2607.18852».foldrImpTerm`: poset of completely meet-irreducible congruences,
  unique covers, oprema, irreducible elements, antichain algebras $\mathbf{Ac}(P)$ /
  $\mathbf{Acm}(P)$, the representation subset map $S$, and iterated implication.

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`): Sections 2–7 (`sec:Hi`, `sec:zero`, `def:ant-order`,
`def:antichain-alg`, `eq:S`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language

namespace Papers.arxiv_2607_18852

/-! ### Varieties of Hilbert Algebras and Brouwerian Semilattices -/

section Varieties

/-- Finite equational axiom set `(H1)–(H4)` defining Hilbert algebras over `hilbertLanguage`. -/
def hilbertFinEquations : Set hilbertLanguage.FinEquation :=
  { ⟨1, hilbertImpTerm (Term.var 0) (Term.var 0), hilbertOneTerm⟩,
    ⟨1, hilbertImpTerm hilbertOneTerm (Term.var 0), Term.var 0⟩,
    ⟨3, hilbertImpTerm (Term.var 0) (hilbertImpTerm (Term.var 1) (Term.var 2)),
      hilbertImpTerm (hilbertImpTerm (Term.var 0) (Term.var 1))
        (hilbertImpTerm (Term.var 0) (Term.var 2))⟩,
    ⟨2, hilbertImpTerm (hilbertImpTerm (Term.var 0) (Term.var 1))
        (hilbertImpTerm (hilbertImpTerm (Term.var 1) (Term.var 0)) (Term.var 0)),
      hilbertImpTerm (hilbertImpTerm (Term.var 1) (Term.var 0))
        (hilbertImpTerm (hilbertImpTerm (Term.var 0) (Term.var 1)) (Term.var 1))⟩ }

/-- The variety `Hi` of Hilbert algebras over `hilbertLanguage`. -/
def varHi : Set (Bundled.{w} hilbertLanguage.Structure) :=
  modelsFinEquations.{0, 0, w} hilbertFinEquations

theorem varHi_def :
    varHi.{w} = modelsFinEquations.{0, 0, w} hilbertFinEquations := by rfl
theorem isEquationalVariety_varHi : IsEquationalVariety varHi.{w} :=
  isEquationalVariety_modelsFinEquations hilbertFinEquations

private lemma realize_hilbertImp {A : Type w} [hilbertLanguage.Structure A] {n : ℕ}
    (t₁ t₂ : hilbertLanguage.Term (Fin n)) (v : Fin n → A) :
    (hilbertImpTerm t₁ t₂).realize v =
      Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![t₁.realize v, t₂.realize v] := by
  rw [hilbertImpTerm_def]; exact Term.realize_functions_apply₂
private lemma realize_hilbertOne {A : Type w} [hilbertLanguage.Structure A] {n : ℕ}
    (v : Fin n → A) :
    (hilbertOneTerm : hilbertLanguage.Term (Fin n)).realize v =
      Structure.funMap (L := hilbertLanguage) HilbertOp.one default := by
  rw [hilbertOneTerm_def]
  exact Term.realize_constants.trans
    (congrArg (Structure.funMap (L := hilbertLanguage) HilbertOp.one) (Subsingleton.elim _ _))

/-- `A ∈ varHi` iff `A` satisfies `IsHilbertStructure A`. -/
theorem mem_varHi_iff {A : Bundled.{w} hilbertLanguage.Structure} :
    A ∈ varHi.{w} ↔ IsHilbertStructure A := by
  rw [varHi_def, mem_modelsFinEquations_iff]
  simp only [hilbertFinEquations, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, satisfiesEquation_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x; simpa [realize_hilbertImp, realize_hilbertOne] using h1 ![x]
  · intro x; simpa [realize_hilbertImp, realize_hilbertOne] using h2 ![x]
  · intro x y z; simpa [realize_hilbertImp] using h3 ![x, y, z]
  · intro x y; simpa [realize_hilbertImp] using h4 ![x, y]
  · intro v; simpa [realize_hilbertImp, realize_hilbertOne] using h.imp_self (v 0)
  · intro v; simpa [realize_hilbertImp, realize_hilbertOne] using h.one_imp (v 0)
  · intro v; simpa [realize_hilbertImp] using h.imp_distrib (v 0) (v 1) (v 2)
  · intro v; simpa [realize_hilbertImp] using h.imp_comm_antisymm (v 0) (v 1)

/-- Finite equational axiom set defining Brouwerian semilattices over `brouwerianLanguage`. -/
def brouwerianFinEquations : Set brouwerianLanguage.FinEquation :=
  { ⟨3, brouwerianInfTerm (brouwerianInfTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      brouwerianInfTerm (Term.var 0) (brouwerianInfTerm (Term.var 1) (Term.var 2))⟩,
    ⟨2, brouwerianInfTerm (Term.var 0) (Term.var 1),
      brouwerianInfTerm (Term.var 1) (Term.var 0)⟩,
    ⟨1, brouwerianInfTerm (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨1, brouwerianImpTerm (Term.var 0) (Term.var 0), brouwerianOneTerm⟩,
    ⟨2, brouwerianInfTerm (Term.var 0) (brouwerianImpTerm (Term.var 0) (Term.var 1)),
      brouwerianInfTerm (Term.var 0) (Term.var 1)⟩,
    ⟨3, brouwerianImpTerm (brouwerianInfTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      brouwerianImpTerm (Term.var 0) (brouwerianImpTerm (Term.var 1) (Term.var 2))⟩ }

/-- The variety `Br` of Brouwerian semilattices over `brouwerianLanguage`. -/
def varBr : Set (Bundled.{w} brouwerianLanguage.Structure) :=
  modelsFinEquations.{0, 0, w} brouwerianFinEquations
theorem varBr_def :
    varBr.{w} = modelsFinEquations.{0, 0, w} brouwerianFinEquations := by rfl
theorem isEquationalVariety_varBr : IsEquationalVariety varBr.{w} :=
  isEquationalVariety_modelsFinEquations brouwerianFinEquations

private lemma realize_brouwerianInf {B : Type w} [brouwerianLanguage.Structure B] {α : Type*}
    (t₁ t₂ : brouwerianLanguage.Term α) (v : α → B) :
    (brouwerianInfTerm t₁ t₂).realize v =
      Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf
        ![t₁.realize v, t₂.realize v] := by
  rw [brouwerianInfTerm_def]; exact Term.realize_functions_apply₂
private lemma realize_brouwerianImp {B : Type w} [brouwerianLanguage.Structure B] {α : Type*}
    (t₁ t₂ : brouwerianLanguage.Term α) (v : α → B) :
    (brouwerianImpTerm t₁ t₂).realize v =
      Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp
        ![t₁.realize v, t₂.realize v] := by
  rw [brouwerianImpTerm_def]; exact Term.realize_functions_apply₂
private lemma realize_brouwerianOne {B : Type w} [brouwerianLanguage.Structure B] {α : Type*}
    (v : α → B) :
    (brouwerianOneTerm : brouwerianLanguage.Term α).realize v =
      Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one default := by
  rw [brouwerianOneTerm_def]
  exact Term.realize_constants.trans
    (congrArg (Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one)
      (Subsingleton.elim _ _))

/-- `B ∈ varBr` iff `B` satisfies `IsBrouwerianStructure B`. -/
theorem mem_varBr_iff {B : Bundled.{w} brouwerianLanguage.Structure} :
    B ∈ varBr.{w} ↔ IsBrouwerianStructure B := by
  rw [varBr_def, mem_modelsFinEquations_iff]
  simp only [brouwerianFinEquations, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, satisfiesEquation_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y z; simpa [realize_brouwerianInf] using h1 ![x, y, z]
  · intro x y; simpa [realize_brouwerianInf] using h2 ![x, y]
  · intro x; simpa [realize_brouwerianInf] using h3 ![x]
  · intro x; simpa [realize_brouwerianImp, realize_brouwerianOne] using h4 ![x]
  · intro x y; simpa [realize_brouwerianInf, realize_brouwerianImp] using h5 ![x, y]
  · intro x y z; simpa [realize_brouwerianInf, realize_brouwerianImp] using h6 ![x, y, z]
  · intro v; simpa [realize_brouwerianInf] using h.inf_assoc (v 0) (v 1) (v 2)
  · intro v; simpa [realize_brouwerianInf] using h.inf_comm (v 0) (v 1)
  · intro v; simpa [realize_brouwerianInf] using h.inf_idem (v 0)
  · intro v; simpa [realize_brouwerianImp, realize_brouwerianOne] using h.imp_self (v 0)
  · intro v; simpa [realize_brouwerianInf, realize_brouwerianImp] using h.inf_imp_eq_inf (v 0) (v 1)
  · intro v; simpa [realize_brouwerianInf, realize_brouwerianImp] using h.inf_imp (v 0) (v 1) (v 2)

/-- `Prop` mixin characterizing `hilbertZeroLanguage.Structure A` models of `Ho`. -/
class IsHilbertZeroStructure (A : Type*) [hilbertZeroLanguage.Structure A] : Prop where
  /-- Reflexivity (`H1`). -/
  imp_self : ∀ x : A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, x] =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default
  /-- Left identity of `1` (`H2`). -/
  one_imp : ∀ x : A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default, x] = x
  /-- Self-distributivity (`H3`). -/
  imp_distrib : ∀ x y z : A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![x, Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![y, z] ] =
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y],
        Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, z] ]
  /-- Symmetric-implication antisymmetry (`H4`). -/
  imp_comm_antisymm : ∀ x y : A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y],
        Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
          ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![y, x], x] ] =
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![y, x],
        Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
          ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y], y] ]
  /-- Least element identity: `0 ⇨ x = 1`. -/
  zero_imp : ∀ x : A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default, x] =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default

/-- Reconstruct an `Order.HilbertAlgebra A` from `[IsHilbertZeroStructure A]`. -/
@[expose, instance_reducible]
def hilbertZeroAlgebraOfStructure (A : Type*) [hilbertZeroLanguage.Structure A]
    [IsHilbertZeroStructure A] : Order.HilbertAlgebra A where
  top := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default
  himp x y := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y]
  himp_self := IsHilbertZeroStructure.imp_self
  top_himp := IsHilbertZeroStructure.one_imp
  himp_distrib := IsHilbertZeroStructure.imp_distrib
  himp_comm_antisymm := IsHilbertZeroStructure.imp_comm_antisymm

/-- Extract `Bot A` from a `hilbertZeroLanguage.Structure A`. -/
@[expose, instance_reducible]
def hilbertZeroBotOfStructure (A : Type*) [hilbertZeroLanguage.Structure A] : Bot A where
  bot := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default

/-- Finite equational axiom set defining `Ho` over `hilbertZeroLanguage`. -/
def hilbertZeroFinEquations : Set hilbertZeroLanguage.FinEquation :=
  { ⟨1, hilbertZeroImpTerm (Term.var 0) (Term.var 0), hilbertZeroOneTerm⟩,
    ⟨1, hilbertZeroImpTerm hilbertZeroOneTerm (Term.var 0), Term.var 0⟩,
    ⟨3, hilbertZeroImpTerm (Term.var 0) (hilbertZeroImpTerm (Term.var 1) (Term.var 2)),
      hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1))
        (hilbertZeroImpTerm (Term.var 0) (Term.var 2))⟩,
    ⟨2, hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1))
        (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 1) (Term.var 0)) (Term.var 0)),
      hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 1) (Term.var 0))
        (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1)) (Term.var 1))⟩,
    ⟨1, hilbertZeroImpTerm hilbertZeroTerm (Term.var 0), hilbertZeroOneTerm⟩ }

/-- The variety `Ho` of Hilbert algebras with zero over `hilbertZeroLanguage`. -/
def varHo : Set (Bundled.{w} hilbertZeroLanguage.Structure) :=
  modelsFinEquations.{0, 0, w} hilbertZeroFinEquations
theorem varHo_def :
    varHo.{w} = modelsFinEquations.{0, 0, w} hilbertZeroFinEquations := by rfl
theorem isEquationalVariety_varHo : IsEquationalVariety varHo.{w} :=
  isEquationalVariety_modelsFinEquations hilbertZeroFinEquations

private lemma realize_hilbertZeroImp {A : Type w} [hilbertZeroLanguage.Structure A] {n : ℕ}
    (t₁ t₂ : hilbertZeroLanguage.Term (Fin n)) (v : Fin n → A) :
    (hilbertZeroImpTerm t₁ t₂).realize v =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
        ![t₁.realize v, t₂.realize v] := by
  rw [hilbertZeroImpTerm_def]; exact Term.realize_functions_apply₂
private lemma realize_hilbertZeroOne {A : Type w} [hilbertZeroLanguage.Structure A] {n : ℕ}
    (v : Fin n → A) :
    (hilbertZeroOneTerm : hilbertZeroLanguage.Term (Fin n)).realize v =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default := by
  rw [hilbertZeroOneTerm_def]
  exact Term.realize_constants.trans
    (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
      (Subsingleton.elim _ _))
private lemma realize_hilbertZero {A : Type w} [hilbertZeroLanguage.Structure A] {n : ℕ}
    (v : Fin n → A) :
    (hilbertZeroTerm : hilbertZeroLanguage.Term (Fin n)).realize v =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default := by
  rw [hilbertZeroTerm_def]
  exact Term.realize_constants.trans
    (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero)
      (Subsingleton.elim _ _))

/-- `A ∈ varHo` iff `A` satisfies `IsHilbertZeroStructure A`. -/
theorem mem_varHo_iff {A : Bundled.{w} hilbertZeroLanguage.Structure} :
    A ∈ varHo.{w} ↔ IsHilbertZeroStructure A := by
  rw [varHo_def, mem_modelsFinEquations_iff]
  simp only [hilbertZeroFinEquations, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, satisfiesEquation_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x; simpa [realize_hilbertZeroImp, realize_hilbertZeroOne] using h1 ![x]
  · intro x; simpa [realize_hilbertZeroImp, realize_hilbertZeroOne] using h2 ![x]
  · intro x y z; simpa [realize_hilbertZeroImp] using h3 ![x, y, z]
  · intro x y; simpa [realize_hilbertZeroImp] using h4 ![x, y]
  · intro x
    simpa [realize_hilbertZeroImp, realize_hilbertZero, realize_hilbertZeroOne] using h5 ![x]
  · intro v; simpa [realize_hilbertZeroImp, realize_hilbertZeroOne] using h.imp_self (v 0)
  · intro v; simpa [realize_hilbertZeroImp, realize_hilbertZeroOne] using h.one_imp (v 0)
  · intro v; simpa [realize_hilbertZeroImp] using h.imp_distrib (v 0) (v 1) (v 2)
  · intro v; simpa [realize_hilbertZeroImp] using h.imp_comm_antisymm (v 0) (v 1)
  · intro v
    simpa [realize_hilbertZeroImp, realize_hilbertZero, realize_hilbertZeroOne] using
      h.zero_imp (v 0)

/-- `Prop` mixin characterizing `brouwerianZeroLanguage.Structure B` models of `Bo`. -/
class IsBrouwerianZeroStructure (B : Type*) [brouwerianZeroLanguage.Structure B] : Prop where
  /-- Associativity of `inf`. -/
  inf_assoc : ∀ x y z : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf
      ![Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, y], z] =
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf
      ![x, Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![y, z] ]
  /-- Commutativity of `inf`. -/
  inf_comm : ∀ x y : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, y] =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![y, x]
  /-- Idempotence of `inf`. -/
  inf_idem : ∀ x : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, x] = x
  /-- Reflexivity of implication (`B1`). -/
  imp_self : ∀ x : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp ![x, x] =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one default
  /-- Modus ponens absorption (`B3`). -/
  inf_imp_eq_inf : ∀ x y : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf
      ![x, Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp ![x, y] ] =
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, y]
  /-- Currying identity (`B4`). -/
  inf_imp : ∀ x y z : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp
      ![Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, y], z] =
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp
      ![x, Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp ![y, z] ]
  /-- Least element identity: `0 ⇨ x = 1`. -/
  zero_imp : ∀ x : B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp
      ![Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero default, x] =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one default

/-- Reconstruct an `Order.BrouwerianSemilattice B` from `[IsBrouwerianZeroStructure B]`. -/
@[expose, instance_reducible]
def brouwerianZeroSemilatticeOfStructure (B : Type*) [brouwerianZeroLanguage.Structure B]
    [IsBrouwerianZeroStructure B] : Order.BrouwerianSemilattice B :=
  let si : SemilatticeInf B :=
    { inf := fun x y ↦
        Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, y]
      le := fun x y ↦
        Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf ![x, y] = x
      le_refl := IsBrouwerianZeroStructure.inf_idem
      le_trans := fun x y z hxy hyz ↦ by
        rw [← hxy, IsBrouwerianZeroStructure.inf_assoc, hyz, hxy]
      le_antisymm := fun x y hxy hyx ↦
        hxy.symm.trans ((IsBrouwerianZeroStructure.inf_comm x y).trans hyx)
      inf_le_left := fun x y ↦ by
        rw [IsBrouwerianZeroStructure.inf_comm _ x, ← IsBrouwerianZeroStructure.inf_assoc,
          IsBrouwerianZeroStructure.inf_idem]
      inf_le_right := fun x y ↦ by
        rw [IsBrouwerianZeroStructure.inf_assoc, IsBrouwerianZeroStructure.inf_idem]
      le_inf := fun w x y hwx hwy ↦ by rw [← IsBrouwerianZeroStructure.inf_assoc, hwx, hwy] }
  let ot : @OrderTop B si.toLE :=
    @OrderTop.mk B si.toLE
      ⟨Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one default⟩
      fun x ↦ by
        change Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf
          ![x, Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one default] = x
        rw [← IsBrouwerianZeroStructure.imp_self x,
          IsBrouwerianZeroStructure.inf_imp_eq_inf x x, IsBrouwerianZeroStructure.inf_idem]
  let hi : HImp B :=
    ⟨fun x y ↦ Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp ![x, y]⟩
  @Order.BrouwerianSemilattice.ofEquational B si ot hi IsBrouwerianZeroStructure.imp_self
    IsBrouwerianZeroStructure.inf_imp_eq_inf IsBrouwerianZeroStructure.inf_imp

/-- Extract `Bot B` from a `brouwerianZeroLanguage.Structure B`. -/
@[expose, instance_reducible]
def brouwerianZeroBotOfStructure (B : Type*) [brouwerianZeroLanguage.Structure B] : Bot B where
  bot := Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero default

/-- Finite equational axiom set defining `Bo` over `brouwerianZeroLanguage`. -/
def brouwerianZeroFinEquations : Set brouwerianZeroLanguage.FinEquation :=
  { ⟨3, brouwerianZeroInfTerm (brouwerianZeroInfTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      brouwerianZeroInfTerm (Term.var 0) (brouwerianZeroInfTerm (Term.var 1) (Term.var 2))⟩,
    ⟨2, brouwerianZeroInfTerm (Term.var 0) (Term.var 1),
      brouwerianZeroInfTerm (Term.var 1) (Term.var 0)⟩,
    ⟨1, brouwerianZeroInfTerm (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨1, brouwerianZeroImpTerm (Term.var 0) (Term.var 0), brouwerianZeroOneTerm⟩,
    ⟨2, brouwerianZeroInfTerm (Term.var 0) (brouwerianZeroImpTerm (Term.var 0) (Term.var 1)),
      brouwerianZeroInfTerm (Term.var 0) (Term.var 1)⟩,
    ⟨3, brouwerianZeroImpTerm (brouwerianZeroInfTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      brouwerianZeroImpTerm (Term.var 0) (brouwerianZeroImpTerm (Term.var 1) (Term.var 2))⟩,
    ⟨1, brouwerianZeroImpTerm brouwerianZeroTerm (Term.var 0), brouwerianZeroOneTerm⟩ }

/-- The variety `Bo` of bounded Brouwerian semilattices over `brouwerianZeroLanguage`. -/
def varBo : Set (Bundled.{w} brouwerianZeroLanguage.Structure) :=
  modelsFinEquations.{0, 0, w} brouwerianZeroFinEquations
theorem varBo_def :
    varBo.{w} = modelsFinEquations.{0, 0, w} brouwerianZeroFinEquations := by rfl
theorem isEquationalVariety_varBo : IsEquationalVariety varBo.{w} :=
  isEquationalVariety_modelsFinEquations brouwerianZeroFinEquations

private lemma realize_brouwerianZeroInf {B : Type w}
    [brouwerianZeroLanguage.Structure B] {α : Type*}
    (t₁ t₂ : brouwerianZeroLanguage.Term α) (v : α → B) :
    (brouwerianZeroInfTerm t₁ t₂).realize v =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf
        ![t₁.realize v, t₂.realize v] := by
  rw [brouwerianZeroInfTerm_def]; exact Term.realize_functions_apply₂
private lemma realize_brouwerianZeroImp {B : Type w}
    [brouwerianZeroLanguage.Structure B] {α : Type*}
    (t₁ t₂ : brouwerianZeroLanguage.Term α) (v : α → B) :
    (brouwerianZeroImpTerm t₁ t₂).realize v =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp
        ![t₁.realize v, t₂.realize v] := by
  rw [brouwerianZeroImpTerm_def]; exact Term.realize_functions_apply₂
private lemma realize_brouwerianZeroOne {B : Type w} [brouwerianZeroLanguage.Structure B]
    {α : Type*} (v : α → B) :
    (brouwerianZeroOneTerm : brouwerianZeroLanguage.Term α).realize v =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one default := by
  rw [brouwerianZeroOneTerm_def]
  exact Term.realize_constants.trans
    (congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one)
      (Subsingleton.elim _ _))
private lemma realize_brouwerianZero {B : Type w} [brouwerianZeroLanguage.Structure B] {α : Type*}
    (v : α → B) :
    (brouwerianZeroTerm : brouwerianZeroLanguage.Term α).realize v =
      Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero default := by
  rw [brouwerianZeroTerm_def]
  exact Term.realize_constants.trans
    (congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero)
      (Subsingleton.elim _ _))

/-- `B ∈ varBo` iff `B` satisfies `IsBrouwerianZeroStructure B`. -/
theorem mem_varBo_iff {B : Bundled.{w} brouwerianZeroLanguage.Structure} :
    B ∈ varBo.{w} ↔ IsBrouwerianZeroStructure B := by
  rw [varBo_def, mem_modelsFinEquations_iff]
  simp only [brouwerianZeroFinEquations, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, satisfiesEquation_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y z; simpa [realize_brouwerianZeroInf] using h1 ![x, y, z]
  · intro x y; simpa [realize_brouwerianZeroInf] using h2 ![x, y]
  · intro x; simpa [realize_brouwerianZeroInf] using h3 ![x]
  · intro x; simpa [realize_brouwerianZeroImp, realize_brouwerianZeroOne] using h4 ![x]
  · intro x y; simpa [realize_brouwerianZeroInf, realize_brouwerianZeroImp] using h5 ![x, y]
  · intro x y z; simpa [realize_brouwerianZeroInf, realize_brouwerianZeroImp] using h6 ![x, y, z]
  · intro x
    simpa [realize_brouwerianZeroImp, realize_brouwerianZero, realize_brouwerianZeroOne] using
      h7 ![x]
  · intro v; simpa [realize_brouwerianZeroInf] using h.inf_assoc (v 0) (v 1) (v 2)
  · intro v; simpa [realize_brouwerianZeroInf] using h.inf_comm (v 0) (v 1)
  · intro v; simpa [realize_brouwerianZeroInf] using h.inf_idem (v 0)
  · intro v; simpa [realize_brouwerianZeroImp, realize_brouwerianZeroOne] using h.imp_self (v 0)
  · intro v
    simpa [realize_brouwerianZeroInf, realize_brouwerianZeroImp] using h.inf_imp_eq_inf (v 0) (v 1)
  · intro v
    simpa [realize_brouwerianZeroInf, realize_brouwerianZeroImp] using h.inf_imp (v 0) (v 1) (v 2)
  · intro v
    simpa [realize_brouwerianZeroImp, realize_brouwerianZero, realize_brouwerianZeroOne] using
      h.zero_imp (v 0)

/-- The subvariety lattice `Λ(V)` of equational subvarieties contained in a variety `V`. -/
@[ext] structure SubvarietyClass {L : Language.{u, v}}
    (V : Set (Bundled.{max u w} L.Structure)) where
  /-- Underlying class of structures. -/ carrier : Set (Bundled.{max u w} L.Structure)
  /-- Proof that `carrier` is an equational variety. -/ isVariety : IsEquationalVariety carrier
  /-- Inclusion of the subvariety into `V`. -/ subset : carrier ⊆ V

namespace SubvarietyClass
variable {L : Language.{u, v}} {V : Set (Bundled.{max u w} L.Structure)}

instance instSetLike : SetLike (SubvarietyClass V) (Bundled.{max u w} L.Structure) where
  coe W := W.carrier
  coe_injective W₁ W₂ h := by cases W₁; cases W₂; congr
instance instPartialOrder : PartialOrder (SubvarietyClass V) where
  le W₁ W₂ := W₁.carrier ⊆ W₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := SubvarietyClass.ext (Set.Subset.antisymm h1 h2)

@[simp] theorem mem_iff {W : SubvarietyClass V} {M : Bundled.{max u w} L.Structure} :
    M ∈ W ↔ M ∈ W.carrier := Iff.rfl
@[simp] theorem le_iff_subset {W₁ W₂ : SubvarietyClass V} :
    W₁ ≤ W₂ ↔ W₁.carrier ⊆ W₂.carrier := Iff.rfl

/-- Intersection of two equational varieties is an equational variety. -/
theorem isEquationalVariety_inter {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁ : IsEquationalVariety K₁) (h₂ : IsEquationalVariety K₂) :
    IsEquationalVariety (K₁ ∩ K₂) := by
  rcases h₁ with ⟨E₁, rfl⟩; rcases h₂ with ⟨E₂, rfl⟩
  refine ⟨E₁ ∪ E₂, Set.ext fun M ↦ ?_⟩
  rw [Set.mem_inter_iff, mem_modelsFinEquations_iff, mem_modelsFinEquations_iff,
    mem_modelsFinEquations_iff]
  simp only [Set.mem_union]
  exact ⟨fun ⟨ha, hb⟩ e he ↦ he.elim (ha e) (hb e),
    fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩

/-- Lattice operations on `SubvarietyClass V` when `V` is an equational variety. -/
@[expose, instance_reducible]
def lattice [L.IsAlgebraic] (hV : IsEquationalVariety V) : Lattice (SubvarietyClass V) where
  toPartialOrder := instPartialOrder
  inf W₁ W₂ :=
    ⟨W₁.carrier ∩ W₂.carrier, isEquationalVariety_inter W₁.isVariety W₂.isVariety,
      Set.inter_subset_left.trans W₁.subset⟩
  sup W₁ W₂ :=
    ⟨classHSP (W₁.carrier ∪ W₂.carrier), isEquationalVariety_classHSP _,
      let ⟨hH, hS, hP⟩ := isEquationalVariety_iff_closed.mp hV
      classHSP_subset (Set.union_subset W₁.subset W₂.subset) hH hS hP⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  le_sup_left _ _ := Set.subset_union_left.trans (subset_classHSP _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_classHSP _)
  sup_le _ _ W₃ h₁ h₂ :=
    let ⟨hH, hS, hP⟩ := isEquationalVariety_iff_closed.mp W₃.isVariety
    classHSP_subset (Set.union_subset h₁ h₂) hH hS hP

@[simp] theorem carrier_inf [L.IsAlgebraic] (hV : IsEquationalVariety V)
    (W₁ W₂ : SubvarietyClass V) :
    ((lattice hV).inf W₁ W₂).carrier = W₁.carrier ∩ W₂.carrier := by rfl

@[simp] theorem carrier_sup [L.IsAlgebraic] (hV : IsEquationalVariety V)
    (W₁ W₂ : SubvarietyClass V) :
    ((lattice hV).sup W₁ W₂).carrier = classHSP (W₁.carrier ∪ W₂.carrier) := by rfl

end SubvarietyClass

end Varieties

/-! ### Implication Reducts -/

section Reducts

/-- The `{→, 1}`-reduct structure on a `brouwerianLanguage.Structure B`. -/
@[expose, instance_reducible]
def brouwerianHilbertReductStr (B : Type*) [brouwerianLanguage.Structure B] :
    hilbertLanguage.Structure B where
  funMap {n} f x := match n, f with
    | 0, .one => Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one x
    | 2, .imp => Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp x
  RelMap {_} r := Empty.elim r

/-- The `{→, 1}`-reduct `B^→` of a bundled `brouwerianLanguage` structure. -/
@[expose] def brouwerianToHilbert (B : Bundled.{w} brouwerianLanguage.Structure) :
    Bundled.{w} hilbertLanguage.Structure :=
  ⟨B, @brouwerianHilbertReductStr B B.str⟩

theorem brouwerianToHilbert_def (B : Bundled.{w} brouwerianLanguage.Structure) :
    brouwerianToHilbert B = ⟨B, @brouwerianHilbertReductStr B B.str⟩ := by rfl

@[simp] theorem brouwerianToHilbert_coe (B : Bundled.{w} brouwerianLanguage.Structure) :
    (brouwerianToHilbert B : Type w) = (B : Type w) := by rfl

/-- The `{→, 1}`-reduct of a Brouwerian semilattice is a Hilbert algebra. -/
theorem mem_varHi_brouwerianToHilbert {B : Bundled.{w} brouwerianLanguage.Structure}
    (hB : B ∈ varBr.{w}) : brouwerianToHilbert B ∈ varHi.{w} := by
  have hb : IsBrouwerianStructure B := mem_varBr_iff.mp hB
  let bs : Order.BrouwerianSemilattice B := @brouwerianSemilatticeOfStructure B B.str hb
  let ha : Order.HilbertAlgebra B := @Order.BrouwerianSemilattice.toHilbertAlgebra B bs
  refine (@mem_varHi_iff (brouwerianToHilbert B)).mpr ?_
  exact ⟨fun x ↦ @Order.HilbertAlgebra.himp_self B ha x,
    fun x ↦ @Order.HilbertAlgebra.top_himp B ha x,
    fun x y z ↦ @Order.HilbertAlgebra.himp_distrib B ha x y z,
    fun x y ↦ @Order.HilbertAlgebra.himp_comm_antisymm B ha x y⟩

/-- Syntactic inclusion `Term_{→, 1} → Term_{∧, →, 1}`. -/
def reductHilbertTerm {α : Type*} : hilbertLanguage.Term α → brouwerianLanguage.Term α
  | .var a => .var a
  | .func f ts => match f with
    | .one => brouwerianOneTerm
    | .imp => brouwerianImpTerm (reductHilbertTerm (ts 0)) (reductHilbertTerm (ts 1))

theorem realize_reductHilbertTerm {α : Type*} {B : Type w} [brouwerianLanguage.Structure B]
    (t : hilbertLanguage.Term α) (v : α → B) :
    let _ : hilbertLanguage.Structure B := brouwerianHilbertReductStr B
    t.realize v = (reductHilbertTerm t).realize v := by
  induction t with
  | var _ => rfl
  | @func n f ts ih =>
    match n, f with
    | 0, .one =>
      change Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one _ = _
      rw [reductHilbertTerm, realize_brouwerianOne]
      exact congrArg (Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one)
        (Subsingleton.elim _ _)
    | 2, .imp =>
      change Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp _ = _
      rw [reductHilbertTerm, realize_brouwerianImp]
      refine congrArg (Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp)
        (funext fun i ↦ ?_)
      fin_cases i <;> exact ih _

/-- The `{→, 0, 1}`-reduct structure on a `brouwerianZeroLanguage.Structure B`. -/
@[expose, instance_reducible]
def brouwerianZeroHilbertReductStr (B : Type*) [brouwerianZeroLanguage.Structure B] :
    hilbertZeroLanguage.Structure B where
  funMap {n} f x := match n, f with
    | 0, .one => Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one x
    | 0, .zero => Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero x
    | 2, .imp => Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp x
  RelMap {_} r := Empty.elim r

/-- The `{→, 0, 1}`-reduct `B^→` of a bundled `brouwerianZeroLanguage` structure. -/
@[expose] def brouwerianZeroToHilbertZero (B : Bundled.{w} brouwerianZeroLanguage.Structure) :
    Bundled.{w} hilbertZeroLanguage.Structure :=
  ⟨B, @brouwerianZeroHilbertReductStr B B.str⟩

theorem brouwerianZeroToHilbertZero_def (B : Bundled.{w} brouwerianZeroLanguage.Structure) :
    brouwerianZeroToHilbertZero B = ⟨B, @brouwerianZeroHilbertReductStr B B.str⟩ := by rfl

@[simp] theorem brouwerianZeroToHilbertZero_coe
    (B : Bundled.{w} brouwerianZeroLanguage.Structure) :
    (brouwerianZeroToHilbertZero B : Type w) = (B : Type w) := by rfl

/-- The `{→, 0, 1}`-reduct of a bounded Brouwerian semilattice lies in `Ho`. -/
theorem mem_varHo_brouwerianZeroToHilbertZero
    {B : Bundled.{w} brouwerianZeroLanguage.Structure} (hB : B ∈ varBo.{w}) :
    brouwerianZeroToHilbertZero B ∈ varHo.{w} := by
  have hb : IsBrouwerianZeroStructure B := mem_varBo_iff.mp hB
  let bs : Order.BrouwerianSemilattice B := @brouwerianZeroSemilatticeOfStructure B B.str hb
  let ha : Order.HilbertAlgebra B := @Order.BrouwerianSemilattice.toHilbertAlgebra B bs
  refine (@mem_varHo_iff (brouwerianZeroToHilbertZero B)).mpr ?_
  exact ⟨fun x ↦ @Order.HilbertAlgebra.himp_self B ha x,
    fun x ↦ @Order.HilbertAlgebra.top_himp B ha x,
    fun x y z ↦ @Order.HilbertAlgebra.himp_distrib B ha x y z,
    fun x y ↦ @Order.HilbertAlgebra.himp_comm_antisymm B ha x y,
    fun x ↦ by
      change @Structure.funMap _ B B.str 2 BrouwerianZeroOp.imp
        ![@Structure.funMap _ B B.str 0 BrouwerianZeroOp.zero default, x] =
        @Structure.funMap _ B B.str 0 BrouwerianZeroOp.one default
      exact hb.zero_imp x⟩

/-- Syntactic inclusion `Term_{→, 0, 1} → Term_{∧, →, 0, 1}`. -/
def reductHilbertZeroTerm {α : Type*} :
    hilbertZeroLanguage.Term α → brouwerianZeroLanguage.Term α
  | .var a => .var a
  | .func f ts => match f with
    | .one => brouwerianZeroOneTerm
    | .zero => brouwerianZeroTerm
    | .imp => brouwerianZeroImpTerm (reductHilbertZeroTerm (ts 0)) (reductHilbertZeroTerm (ts 1))

theorem realize_reductHilbertZeroTerm {α : Type*} {B : Type w}
    [brouwerianZeroLanguage.Structure B] (t : hilbertZeroLanguage.Term α) (v : α → B) :
    let _ : hilbertZeroLanguage.Structure B := brouwerianZeroHilbertReductStr B
    t.realize v = (reductHilbertZeroTerm t).realize v := by
  induction t with
  | var _ => rfl
  | @func n f ts ih =>
    match n, f with
    | 0, .one =>
      change Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one _ = _
      rw [reductHilbertZeroTerm, realize_brouwerianZeroOne]
      exact congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one)
        (Subsingleton.elim _ _)
    | 0, .zero =>
      change Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero _ = _
      rw [reductHilbertZeroTerm, realize_brouwerianZero]
      exact congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero)
        (Subsingleton.elim _ _)
    | 2, .imp =>
      change Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp _ = _
      rw [reductHilbertZeroTerm, realize_brouwerianZeroImp]
      refine congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp)
        (funext fun i ↦ ?_)
      fin_cases i <;> exact ih _

end Reducts

/-! ### Completely Meet-Irreducible Poset, Oprema, and Antichain Algebras -/

section Antichains

/-- Poset `Cm(M)` of completely meet-irreducible congruences of `M` ordered by inclusion. -/
abbrev CmPoset (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  {μ : L.Congruence M // IsCompletelyMeetIrred μ}

/-- Unique cover `μ^+` of a completely meet-irreducible congruence `μ`. -/
def cmCover {L : Language.{u, v}} {M : Type w} [L.Structure M] (μ : L.Congruence M) :
    L.Congruence M := sInf {c : L.Congruence M | μ < c}

theorem cmCover_def {L : Language.{u, v}} {M : Type w} [L.Structure M] (μ : L.Congruence M) :
    cmCover μ = sInf {c : L.Congruence M | μ < c} := by rfl

/-- `op` is the *opremum* (unique coatom in the congruence order) of a pointed structure `M`. -/
def IsOpremum {L : Language.{u, v}} (one : L.Term Empty) (M : Type w) [L.Structure M]
    (op : M) : Prop :=
  @IsGreatest M (congPreorder L one M).toLE {x : M | x ≠ oneVal one M} op

theorem isOpremum_iff {L : Language.{u, v}} (one : L.Term Empty) (M : Type w) [L.Structure M]
    (op : M) :
    IsOpremum one M op ↔
      op ≠ oneVal one M ∧ ∀ x : M, x ≠ oneVal one M → congLe L one x op := by
  rfl

/-- Set `I(A)` of irreducible elements `{a ∈ A | θ(1, a) is sup-irreducible}` of a Hilbert
algebra `A`. -/
def irrElements (A : Type w) [Order.HilbertAlgebra A] : Set A :=
  let _ : hilbertLanguage.Structure A := hilbertStructure A
  {a : A | SupIrred (Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm A) a)}

theorem mem_irrElements_iff {A : Type w} [Order.HilbertAlgebra A] {a : A} :
    a ∈ irrElements A ↔
      let _ : hilbertLanguage.Structure A := hilbertStructure A
      SupIrred (Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm A) a) := by
  rfl

/-- Antichain algebra `Ac(P)` / `Acm(P)` on a poset `P`, ordered by `C ≼ B ↔ B ⊆ ↓C`. -/
@[ext] structure AcAlg (P : Type*) [PartialOrder P] where
  /-- Underlying `Order.Antichain P`. -/
  toAntichain : Order.Antichain P

namespace AcAlg
section
variable {P : Type*} [PartialOrder P]

instance instSetLike : SetLike (AcAlg P) P where
  coe A := (A.toAntichain : Set P)
  coe_injective _ _ h := AcAlg.ext (SetLike.coe_injective h)

@[simp] theorem mem_coe_antichain {A : AcAlg P} {p : P} : p ∈ A.toAntichain ↔ p ∈ A := Iff.rfl

instance instPartialOrder : PartialOrder (AcAlg P) where
  le C B := B.toAntichain ≤ C.toAntichain
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h2.trans h1
  le_antisymm _ _ h1 h2 := AcAlg.ext (le_antisymm h2 h1)

theorem le_iff_antichain {C B : AcAlg P} : C ≤ B ↔ B.toAntichain ≤ C.toAntichain := Iff.rfl
theorem le_iff_forall {C B : AcAlg P} : C ≤ B ↔ ∀ b ∈ B, ∃ c ∈ C, b ≤ c :=
  Order.Antichain.le_iff

instance instTop : Top (AcAlg P) := ⟨⟨⊥⟩⟩
@[simp] theorem toAntichain_top : (⊤ : AcAlg P).toAntichain = ⊥ := by rfl
@[simp] theorem coe_top : ((⊤ : AcAlg P) : Set P) = ∅ := Order.Antichain.coe_bot
instance instMin : Min (AcAlg P) := ⟨fun B C ↦ ⟨B.toAntichain ⊔ C.toAntichain⟩⟩
@[simp] theorem toAntichain_inf (B C : AcAlg P) :
    (B ⊓ C).toAntichain = B.toAntichain ⊔ C.toAntichain := by rfl
@[simp] theorem mem_inf_iff {B C : AcAlg P} {x : P} :
    x ∈ B ⊓ C ↔ Maximal (· ∈ (B : Set P) ∪ C) x := Iff.rfl

noncomputable instance instHImp : HImp (AcAlg P) where
  himp C B := by
    classical
    exact ⟨⟨{b ∈ (B : Set P) | ∀ c ∈ C, ¬ b ≤ c},
      B.toAntichain.isAntichain.subset fun _ h ↦ h.1⟩⟩

@[simp] theorem mem_himp_iff {C B : AcAlg P} {b : P} :
    b ∈ C ⇨ B ↔ b ∈ B ∧ ∀ c ∈ C, ¬ b ≤ c := by classical rfl

theorem le_himp_iff (A C B : AcAlg P) : A ≤ C ⇨ B ↔ A ⊓ C ≤ B := by
  simp only [le_iff_forall, mem_inf_iff, mem_himp_iff]
  refine ⟨fun h b hb ↦ ?_, fun h b ⟨hb, hnot⟩ ↦ ?_⟩
  · by_cases hC : ∃ c ∈ C, b ≤ c
    · obtain ⟨c, hc, hbc⟩ := hC
      obtain ⟨m, hbm, hm⟩ := Order.Antichain.exists_le_maximal_union (A := A.toAntichain)
        (B := C.toAntichain) (Or.inr hc)
      exact ⟨m, hm, hbc.trans hbm⟩
    · obtain ⟨a, ha, hba⟩ := h b ⟨hb, fun c hc hbc ↦ hC ⟨c, hc, hbc⟩⟩
      obtain ⟨m, ham, hm⟩ := Order.Antichain.exists_le_maximal_union (A := A.toAntichain)
        (B := C.toAntichain) (Or.inl ha)
      exact ⟨m, hm, hba.trans ham⟩
  · obtain ⟨m, hm, hbm⟩ := h b hb
    rcases hm.prop with ha | hc
    · exact ⟨m, ha, hbm⟩
    · exact absurd hbm (hnot m hc)

noncomputable instance instBrouwerianSemilattice : Order.BrouwerianSemilattice (AcAlg P) where
  toPartialOrder := instPartialOrder
  inf := (· ⊓ ·)
  inf_le_left := fun (a b : AcAlg P) ↦
    (le_sup_left : a.toAntichain ≤ a.toAntichain ⊔ b.toAntichain)
  inf_le_right := fun (a b : AcAlg P) ↦
    (le_sup_right : b.toAntichain ≤ a.toAntichain ⊔ b.toAntichain)
  le_inf := fun (a b c : AcAlg P)
      (h1 : b.toAntichain ≤ a.toAntichain) (h2 : c.toAntichain ≤ a.toAntichain) ↦
    (sup_le h1 h2 : b.toAntichain ⊔ c.toAntichain ≤ a.toAntichain)
  toOrderTop :=
    { toTop := instTop
      le_top := fun x ↦ (bot_le : (⊥ : Order.Antichain P) ≤ x.toAntichain) }
  toHImp := instHImp
  le_himp_iff := le_himp_iff

end
end AcAlg

/-- Representation subset `S(a) = {μ ∈ Cm(A) | μ ⊔ θ(1, a) = μ^+}` for `a : A`. -/
def cmMapSSet (L : Language.{u, v}) (one : L.Term Empty) {M : Type w} [L.Structure M]
    (a : M) : Set (CmPoset L M) :=
  {μ : CmPoset L M | μ.1 ⊔ Congruence.principal (L := L) (oneVal one M) a = cmCover μ.1}

@[simp] theorem mem_cmMapSSet_iff (L : Language.{u, v}) (one : L.Term Empty) {M : Type w}
    [L.Structure M] {a : M} {μ : CmPoset L M} :
    μ ∈ cmMapSSet L one a ↔
      μ.1 ⊔ Congruence.principal (L := L) (oneVal one M) a = cmCover μ.1 := by rfl

/-- Iterated implication `{t_1, ..., t_r} → s` in any pointed implicational language. -/
def foldrImpTerm {L : Language.{u, v}} {α : Type*}
    (imp : L.Term α → L.Term α → L.Term α) (ts : List (L.Term α)) (s : L.Term α) :
    L.Term α :=
  ts.foldr imp s

@[simp] theorem foldrImpTerm_nil {L : Language.{u, v}} {α : Type*}
    (imp : L.Term α → L.Term α → L.Term α) (s : L.Term α) :
    foldrImpTerm imp [] s = s := by rfl

@[simp] theorem foldrImpTerm_cons {L : Language.{u, v}} {α : Type*}
    (imp : L.Term α → L.Term α → L.Term α) (t : L.Term α) (ts : List (L.Term α))
    (s : L.Term α) :
    foldrImpTerm imp (t :: ts) s = imp t (foldrImpTerm imp ts s) := by rfl

end Antichains
end Papers.arxiv_2607_18852
