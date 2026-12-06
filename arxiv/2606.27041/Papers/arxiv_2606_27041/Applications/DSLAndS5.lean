module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Oltean, Bogdan Macovei, Ioana
   Leuştean, "Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean", arXiv:2606.27041,
   https://arxiv.org/abs/2606.27041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27041.Semantics
public import Cslib.Logics.Modal.Unimodal.Basic
import Mathlib.Tactic.Tauto

/-!
# Signature DSL Example and the Basic Modal Fragment (S5)

This module formalizes Section 4.1 (the `Example` three-sorted signature with built-in natural
numbers, constant nominals, and subsort embedding) and Section 4.4 (the shallow embedding of basic
modal logic and S5 into $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall)$ via `Fragment`, `isBase`,
`Proof.inFragment`, `S5Schema`, `S5Proof`, and `posNecActual`) of
*Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean* (`arXiv:2606.27041`).

In addition, we connect the basic modal fragment directly to upstream
`Cslib.Logics.Modal.Unimodal.Basic`, showing that satisfaction agrees 1-to-1 with
`Cslib.Logic.Modal.Satisfies` and that every reflexive, right-Euclidean `Cslib` unimodal frame
belongs to $Fr(\mathrm{S5})$.

## Main definitions

- `ExampleSort`, `ExampleOp`, `exampleSymbols`: the three-sorted `Example` signature of
  Section 4.1.
- `ModalSort`, `ModalOp`, `modalBaseSymbols`: the mono-sorted monadic signature `ModalBase` of
  Section 4.4.
- `Fragment`, `isBase`, `Proof.inFragment`: decidable syntactic fragments and fragment-preserving
  proofs.
- `Modal`, `S5Schema`, `s5Axioms`, `S5Proof`: basic modal formulas, S5 axiom schemas `AxT` and
  `Ax5`, and fragment-restricted S5 derivations.
- `Modal.toCslib`, `modalFrameOfRel`, `modalModelOfCslib`: faithful bridge to
  `Cslib.Logic.Modal.Unimodal`.

## Main results

- `posNecActual`: the S5 derivation of $\Diamond \Box \varphi \to \varphi$ strictly within the
  basic modal fragment (Section 4.4).
- `sat_modal_iff_cslib`: semantic equivalence between `Sat` on `modalModelOfCslib` and
  `Cslib.Logic.Modal.Satisfies`.
- `modalFrameOfRel_mem_s5FrClass`: every reflexive, right-Euclidean `Cslib` unimodal frame
  validates `s5Axioms`.
- `s5Proof_valid_cslib`: soundness of `S5Proof` on all reflexive, right-Euclidean `Cslib`
  unimodal models.
-/

public section

namespace Papers.arxiv_2606_27041

universe u v

/-! ### Section 4.1: The `Example` Three-Sorted Signature -/

/-- Sorts of the `Example` signature from Section 4.1 (`One`, `Two`, `Three`). -/
inductive ExampleSort : Type
  /-- First sort `One` (with built-in `Nat` constant nominals and binary `op₁`). -/
  | one : ExampleSort
  /-- Second sort `Two` (with constant nominals `nom₁`, `nom₂` and unary `op₂`). -/
  | two : ExampleSort
  /-- Third sort `Three` (having `One` as a subsort via `one2Three`). -/
  | three : ExampleSort
deriving DecidableEq

/-- Modal operators of the `Example` signature from Section 4.1 (`op₁`, `op₂`, and the subsort
embedding `one2Three`). -/
inductive ExampleOp : List ExampleSort → ExampleSort → Type
  /-- Binary operator `"op₁"(One, One) : One`. -/
  | op₁ : ExampleOp [.one, .one] .one
  /-- Unary operator `"op₂"(Two) : Two`. -/
  | op₂ : ExampleOp [.two] .two
  /-- Subsort embedding operator `one2Three(One) : Three`. -/
  | one2Three : ExampleOp [.one] .three

/-- Constant nominals of the `Example` signature: built-in `Nat` on `One`, `{nom₁, nom₂}` on
`Two`, and empty on `Three`. -/
@[expose] def ExampleCtNom : ExampleSort → Type
  | .one => ℕ
  | .two => Fin 2
  | .three => PEmpty

/-- Signature corresponding to `hybrid_def Example` in Section 4.1. -/
abbrev exampleSig : Signature.{0} where
  S := ExampleSort
  Op := ExampleOp
  ctNom := ExampleCtNom

/-- Symbol table corresponding to `Example : Symbols` in Section 4.1. -/
abbrev exampleSymbols : Symbols.{0} where
  sig := exampleSig
  prop := fun _ ↦ String
  nom := fun _ ↦ String
  svar := fun _ ↦ String

/-- Constant nominal `nom₁` of sort `Two` in `Example`. -/
@[expose] def exampleNom₁ : Nominal exampleSymbols .two :=
  .ctNom (0 : Fin 2)

/-- Constant nominal `nom₂` of sort `Two` in `Example`. -/
@[expose] def exampleNom₂ : Nominal exampleSymbols .two :=
  .ctNom (1 : Fin 2)

/-- Sample well-sorted formula of sort `Three` illustrating `builtin Nat`, `op₁`, and subsorting
`one2Three` in `exampleSymbols`. -/
@[expose] def exampleSubsortFormula (n m : ℕ) : Form exampleSymbols .three :=
  .appl ExampleOp.one2Three (.appl ExampleOp.op₁ (.cons (.nom (.ctNom n)) (.nom (.ctNom m))))

/-- Concrete frame interpreting `Example` with `W One = W Three = ℕ`, `W Two = Fin 2`, `op₁` as
addition, `op₂` as negation mod 2, and `one2Three` as identity. -/
abbrev exampleFrame : Frame.{0, 0} exampleSig where
  W
    | .one => ℕ
    | .two => Fin 2
    | .three => ℕ
  wNonempty
    | .one => ⟨0⟩
    | .two => ⟨0⟩
    | .three => ⟨0⟩
  R := fun {_ _} op ↦
    match op with
    | .op₁ => { p | p.1 = p.2.1 + p.2.2 }
    | .op₂ => { p | p.1 = p.2 + 1 }
    | .one2Three => { p | p.1 = p.2 }
  ctVal := fun {s} c ↦
    match s, c with
    | .one, n => n
    | .two, i => i

/-- In `exampleFrame`, `one2Three(op₁(n, m))` is satisfied at world `k : ℕ` if and only if
`k = n + m`. -/
theorem exampleSubsortFormula_sat_iff (M : Model.{0, 0} exampleSymbols)
    (hfr : M.fr = exampleFrame) (g : Assignment exampleSymbols M.fr) (n m : ℕ)
    (k : M.fr.W .three) :
    Sat M g (exampleSubsortFormula n m) k ↔ k = (hfr ▸ (n + m : exampleFrame.W .three)) := by
  rcases M with ⟨fr, vp, vn⟩
  dsimp only at hfr
  subst hfr
  simp only [exampleSubsortFormula, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff]
  constructor
  · rintro ⟨w₁, ⟨⟨a, b⟩, ⟨ha, hb⟩, hadd⟩, hEq⟩
    change a = n at ha
    change b = m at hb
    change w₁ = a + b at hadd
    change k = w₁ at hEq
    exact hEq.trans (hadd.trans (by rw [ha, hb]))
  · intro hk
    exact ⟨n + m, ⟨(n, m), ⟨rfl, rfl⟩, rfl⟩, hk⟩

/-! ### Section 4.4: Syntactic Fragments and Basic Modal Logic (`ModalBase` / `S5`) -/

/-- Single sort `WFF` of the basic modal signature `ModalBase` (Section 4.4). -/
inductive ModalSort : Type u
  /-- The unique sort of modal well-formed formulas. -/
  | wff : ModalSort
deriving DecidableEq

/-- Single unary possibility modality `◇` (`poss`) of `ModalBase` (Section 4.4). -/
inductive ModalOp : List ModalSort.{u} → ModalSort.{u} → Type u
  /-- The diamond modality `◇`. -/
  | poss : ModalOp [.wff] .wff

/-- The mono-sorted monadic signature `ModalBase` with one modality `◇` and non-empty countable
constant nominals `ULift String`. -/
abbrev modalBaseSig : Signature.{u} where
  S := ModalSort.{u}
  Op := ModalOp.{u}
  ctNom := fun _ ↦ ULift.{u} String

/-- The symbol table `ModalBase` parameterized by an arbitrary type `Atom` of propositional
variables, keeping `ModalBase` as a genuine mono-sorted hybrid signature with constant nominals,
non-constant nominals, and state variables (`ULift String`). -/
abbrev modalBaseSymbols (Atom : Type u) : Symbols.{u} where
  sig := modalBaseSig.{u}
  prop := fun _ ↦ Atom
  nom := fun _ ↦ ULift.{u} String
  svar := fun _ ↦ ULift.{u} String

/-- A decidable syntactic fragment is a Boolean predicate on formula lists (Section 4.4). -/
abbrev Fragment (symbs : Symbols.{u}) : Type u :=
  (ss : List symbs.sig.S) → FormL symbs ss → Bool

/-- The basic modal fragment `IsBase`, admitting only propositional variables, modal
applications, disjunction, and negation, and rejecting all hybrid constructors (Section 4.4). -/
@[expose] def isBase {Atom : Type u} : Fragment (modalBaseSymbols Atom)
  | _, .prop _ => true
  | _, .appl _ φ => isBase _ φ
  | _, .or φ ψ => isBase _ φ && isBase _ ψ
  | _, .neg φ => isBase _ φ
  | _, _ => false

/-- Whether every formula and subproof occurring in a `Proof` term belongs to fragment `P`
(`Proof.inFragment`, Section 4.4). -/
@[expose] def Proof.inFragment {symbs : Symbols.{u}} {Λ : AxiomSet symbs}
    (P : Fragment symbs) : ∀ {s : symbs.sig.S} {φ : Form symbs s}, Proof Λ s φ → Bool
  | s, φ, p =>
      P [s] φ &&
      match p with
      | .mp p₁ p₂ => p₁.inFragment P && p₂.inFragment P
      | .ug _ _ _ p => p.inFragment P
      | .broadcastS p => p.inFragment P
      | .genAt _ p => p.inFragment P
      | .nameAt _ _ p => p.inFragment P
      | .paste _ _ _ _ _ _ _ _ p => p.inFragment P
      | .gen _ p => p.inFragment P
      | _ => true

/-- Non-vacuity of `isBase`: non-constant nominals are rejected by `isBase`. -/
theorem isBase_nom_false (Atom : Type u) (j : ULift.{u} String) :
    isBase [.wff] (.nom (.nom j) : Form (modalBaseSymbols Atom) .wff) = false :=
  rfl

/-- Non-vacuity of `isBase`: constant nominals are rejected by `isBase`. -/
theorem isBase_ctNom_false (Atom : Type u) (c : ULift.{u} String) :
    isBase [.wff] (.nom (.ctNom c) : Form (modalBaseSymbols Atom) .wff) = false :=
  rfl

/-- Non-vacuity of `isBase`: state variables are rejected by `isBase`. -/
theorem isBase_svar_false (Atom : Type u) (x : ULift.{u} String) :
    isBase [.wff] (.svar x : Form (modalBaseSymbols Atom) .wff) = false :=
  rfl

/-- A formula in the basic modal fragment (`Modal`, Section 4.4). -/
@[ext] structure Modal (Atom : Type u) : Type u where
  /-- The underlying `Form` in `modalBaseSymbols Atom`. -/
  toForm : Form (modalBaseSymbols Atom) .wff
  /-- Witness that `toForm` lies in the `isBase` fragment. -/
  isBase_toForm : isBase [.wff] toForm = true

namespace Modal

variable {Atom : Type u}

/-- Propositional atom in `Modal`. -/
@[expose] def prop (p : Atom) : Modal Atom :=
  ⟨.prop p, rfl⟩

/-- Negation in `Modal`. -/
@[expose] def neg (φ : Modal Atom) : Modal Atom :=
  ⟨.neg φ.toForm, φ.isBase_toForm⟩

/-- Disjunction in `Modal`. -/
@[expose] def or (φ ψ : Modal Atom) : Modal Atom :=
  ⟨.or φ.toForm ψ.toForm, by simp [isBase, φ.isBase_toForm, ψ.isBase_toForm]⟩

/-- Material implication in `Modal`. -/
@[expose] def imp (φ ψ : Modal Atom) : Modal Atom :=
  ⟨φ.toForm.imp ψ.toForm, by
    change isBase [.wff] (.or (.neg φ.toForm) ψ.toForm) = true
    simp [isBase, φ.isBase_toForm, ψ.isBase_toForm]⟩

/-- Possibility modality `◇ φ` in `Modal`. -/
@[expose] def diamond (φ : Modal Atom) : Modal Atom :=
  ⟨.appl ModalOp.poss φ.toForm, φ.isBase_toForm⟩

/-- Necessity modality `□ φ := ¬ ◇ (¬ φ)` in `Modal`, matching `FormL.box ModalOp.poss`. -/
@[expose] def box (φ : Modal Atom) : Modal Atom :=
  ⟨FormL.box ModalOp.poss φ.toForm, by
    change isBase [.wff] (.neg (.appl ModalOp.poss (FormL.negAll φ.toForm))) = true
    simp [FormL.negAll_singleton, isBase, φ.isBase_toForm]⟩

/-- `□ φ` coincides with `¬ ◇ (¬ φ)` inside `Modal`. -/
theorem box_eq_neg_diamond_neg (φ : Modal Atom) :
    φ.box = φ.neg.diamond.neg := by
  ext
  change FormL.neg (.appl ModalOp.poss (FormL.negAll φ.toForm)) =
    FormL.neg (.appl ModalOp.poss (.neg φ.toForm))
  rw [FormL.negAll_singleton]

/-- Structural recursion helper translating basic modal `Form` terms into upstream
`Cslib.Logic.Modal.Unimodal.Proposition`. -/
@[expose] def toCslibAux :
    (ψ : Form (modalBaseSymbols Atom) .wff) → isBase [.wff] ψ = true →
      Cslib.Logic.Modal.Unimodal.Proposition Atom
  | .prop p, _ => .atom p
  | .neg ψ, h => .not (toCslibAux ψ h)
  | .or ψ₁ ψ₂, h =>
      .or (toCslibAux ψ₁ (Bool.and_elim_left h)) (toCslibAux ψ₂ (Bool.and_elim_right h))
  | .appl .poss ψ, h => Cslib.Logic.HasDiamond.diamond (toCslibAux ψ h)

/-- Translating a `Modal Atom` formula into an upstream `Cslib.Logic.Modal.Unimodal.Proposition`. -/
@[expose] def toCslib (φ : Modal Atom) : Cslib.Logic.Modal.Unimodal.Proposition Atom :=
  toCslibAux φ.toForm φ.isBase_toForm

/-- `toCslib` on propositional atoms. -/
@[simp] theorem toCslib_prop (p : Atom) :
    (prop p).toCslib = .atom p := by
  simp [toCslib, prop, toCslibAux]

/-- `toCslib` on negation. -/
@[simp] theorem toCslib_neg (φ : Modal Atom) :
    φ.neg.toCslib = .not φ.toCslib := by
  simp [toCslib, neg, toCslibAux]

/-- `toCslib` on disjunction. -/
@[simp] theorem toCslib_or (φ ψ : Modal Atom) :
    (φ.or ψ).toCslib = .or φ.toCslib ψ.toCslib := by
  simp [toCslib, or, toCslibAux]

/-- `toCslib` on implication. -/
@[simp] theorem toCslib_imp (φ ψ : Modal Atom) :
    (φ.imp ψ).toCslib = (φ.toCslib.imp ψ.toCslib) := by
  have h : φ.imp ψ = φ.neg.or ψ := by
    ext
    rfl
  rw [h, toCslib_or, toCslib_neg]
  simp [Cslib.Logic.Modal.Proposition.imp, Cslib.Logic.Modal.Proposition.or_def,
    Cslib.Logic.Modal.Proposition.not_def]

/-- `toCslib` on `◇`. -/
@[simp] theorem toCslib_diamond (φ : Modal Atom) :
    φ.diamond.toCslib = Cslib.Logic.HasDiamond.diamond φ.toCslib := by
  simp [toCslib, diamond, toCslibAux]

/-- `toCslib` on `□`. -/
@[simp] theorem toCslib_box (φ : Modal Atom) :
    φ.box.toCslib = .not (Cslib.Logic.HasDiamond.diamond (.not φ.toCslib)) := by
  rw [box_eq_neg_diamond_neg, toCslib_neg, toCslib_diamond, toCslib_neg]

end Modal

/-- The S5 axiom schemas `AxT` ($\Box \varphi \to \varphi$) and `Ax5`
($\Diamond \varphi \to \Box \Diamond \varphi$) in the basic modal fragment (Section 4.4). -/
inductive S5Schema {Atom : Type u} : Modal Atom → Type u
  /-- Axiom T: $\Box \varphi \to \varphi$. -/
  | axT (φ : Modal Atom) : S5Schema (φ.box.imp φ)
  /-- Axiom 5: $\Diamond \varphi \to \Box \Diamond \varphi$. -/
  | ax5 (φ : Modal Atom) : S5Schema (φ.diamond.imp φ.diamond.box)

/-- The S5 axiomatic extension as an `AxiomSet` over `modalBaseSymbols Atom` (Section 4.4). -/
@[expose] def s5Axioms (Atom : Type u) : AxiomSet (modalBaseSymbols Atom) :=
  fun _ ↦ { form | ∃ φ : Modal Atom, Nonempty (S5Schema φ) ∧ φ.toForm = form }

/-- A proof strictly in the basic modal fragment of S5 (`S5Pf`, Section 4.4). -/
structure S5Proof {Atom : Type u} (φ : Modal Atom) : Type u where
  /-- The underlying derivation in $\mathcal{H}_{\mathrm{ModalBase}}(@, \forall) + \mathrm{S5}$. -/
  proof : Proof (s5Axioms Atom) .wff φ.toForm
  /-- Witness that every formula and subproof stays within the basic modal fragment `isBase`. -/
  inFrag : proof.inFragment isBase = true

namespace S5Proof

variable {Atom : Type u}

/-- Axiom T as an `S5Proof`. -/
def axT (φ : Modal Atom) : S5Proof (φ.box.imp φ) where
  proof := .ax ⟨φ.box.imp φ, ⟨S5Schema.axT φ⟩, rfl⟩
  inFrag := by simp [Proof.inFragment, (φ.box.imp φ).isBase_toForm]

/-- Axiom 5 as an `S5Proof`. -/
def ax5 (φ : Modal Atom) : S5Proof (φ.diamond.imp φ.diamond.box) where
  proof := .ax ⟨φ.diamond.imp φ.diamond.box, ⟨S5Schema.ax5 φ⟩, rfl⟩
  inFrag := by simp [Proof.inFragment, (φ.diamond.imp φ.diamond.box).isBase_toForm]

/-- Modus Ponens inside the basic modal fragment. -/
def mp {φ ψ : Modal Atom} (h₁ : S5Proof (φ.imp ψ)) (h₂ : S5Proof φ) : S5Proof ψ where
  proof := .mp h₁.proof h₂.proof
  inFrag := by
    simp only [Proof.inFragment, ψ.isBase_toForm, h₂.inFrag, Bool.true_and, Bool.and_true]
    exact h₁.inFrag

/-- Propositional tautology inside the basic modal fragment. -/
def prop {φ : Modal Atom} (h : FormL.IsPropTautology φ.toForm) : S5Proof φ where
  proof := .prop h
  inFrag := by simp [Proof.inFragment, φ.isBase_toForm]

/-- Contraposition schema inside the basic modal fragment. -/
def contraP {φ ψ : Modal Atom} : S5Proof ((φ.imp ψ).imp (ψ.neg.imp φ.neg)) :=
  prop (by
    intro v
    simp only [Modal.imp, Modal.neg, FormL.propEval_imp, FormL.propEval_neg]
    tauto)

/-- Double negation introduction inside the basic modal fragment. -/
def dni {φ : Modal Atom} : S5Proof (φ.imp φ.neg.neg) :=
  prop (by
    intro v
    simp only [Modal.imp, Modal.neg, FormL.propEval_imp, FormL.propEval_neg]
    tauto)

/-- Implication transitivity schema inside the basic modal fragment. -/
def impTransSchema {φ ψ χ : Modal Atom} :
    S5Proof ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
  prop (by
    intro v
    simp only [Modal.imp, FormL.propEval_imp]
    tauto)

/-- Sample S5 derivation from Section 4.4 (`posNecActual`): $\Diamond \Box \varphi \to \varphi$,
proved strictly inside the basic modal fragment `isBase`. -/
def posNecActual (φ : Modal Atom) : S5Proof (φ.box.diamond.imp φ) := by
  have l1 : S5Proof (φ.neg.diamond.imp φ.neg.diamond.box) := ax5 φ.neg
  have l2 : S5Proof (φ.neg.diamond.box.neg.imp φ.neg.diamond.neg) := mp contraP l1
  have hBoxEq : φ.neg.diamond.neg = φ.box := (Modal.box_eq_neg_diamond_neg φ).symm
  have hDniEq : φ.box.diamond.neg.neg = φ.neg.diamond.box.neg := by
    rw [Modal.box_eq_neg_diamond_neg φ.neg.diamond, hBoxEq]
  have l3 : S5Proof (φ.box.diamond.imp φ.neg.diamond.box.neg) := hDniEq ▸ dni
  have l4 : S5Proof
      ((φ.neg.diamond.box.neg.imp φ.neg.diamond.neg).imp
        (φ.box.diamond.imp φ.neg.diamond.neg)) :=
    mp impTransSchema l3
  have l5' : S5Proof (φ.box.diamond.imp φ.neg.diamond.neg) := mp l4 l2
  have l5 : S5Proof (φ.box.diamond.imp φ.box) := by rwa [hBoxEq] at l5'
  have l6 : S5Proof ((φ.box.imp φ).imp (φ.box.diamond.imp φ)) := mp impTransSchema l5
  exact mp l6 (axT φ)

end S5Proof

/-- Non-vacuity of `Proof.inFragment isBase` on `modalBaseSymbols`: a proof whose conclusion lies
in `isBase` can fail `Proof.inFragment isBase` if an intermediate subproof uses hybrid axioms. -/
theorem inFragment_nonvacuous {Atom : Type u} (p : Atom) :
    let φ : Modal Atom := Modal.imp (Modal.prop p) (Modal.prop p)
    let j : Nominal (modalBaseSymbols Atom) .wff := .nom (ULift.up "j")
    let q : Proof (s5Axioms Atom) .wff φ.toForm :=
      .mp
        (.prop (by
          intro v
          simp only [φ, Modal.imp, Modal.prop, FormL.propEval_imp]
          tauto))
        (.ref j)
    isBase [.wff] φ.toForm = true ∧ q.inFragment isBase = false := by
  refine ⟨rfl, ?_⟩
  simp [Proof.inFragment, isBase]

/-! ### Upstream `Cslib.Logics.Modal.Unimodal` Bridge & S5 Soundness -/

/-- Wraps a binary relation `r` on a nonempty world type `W` as a `modalBaseSig` Kripke frame. -/
noncomputable abbrev modalFrameOfRel (W : Type v) [Nonempty W] (r : W → W → Prop) :
    Frame.{u, v} modalBaseSig.{u} where
  W := fun _ ↦ W
  wNonempty := fun _ ↦ ‹Nonempty W›
  R := fun {_ _} op ↦
    match op with
    | .poss => { p | r p.1 p.2 }
  ctVal := fun _ ↦ Classical.choice ‹Nonempty W›

/-- Translates an upstream `Cslib.Logic.Modal.Unimodal.Model` into a `modalBaseSymbols` model. -/
noncomputable abbrev modalModelOfCslib {W : Type v} [Nonempty W] {Atom : Type u}
    (m : Cslib.Logic.Modal.Unimodal.Model W Atom) : Model.{u, v} (modalBaseSymbols Atom) where
  fr := modalFrameOfRel W m.toFrame.rel
  valProp := fun p ↦ { w | m.v w p }
  valNom := fun _ ↦ Classical.choice ‹Nonempty W›

/-- Default assignment for `modalBaseSymbols` frames. -/
noncomputable def modalDefaultAssign {Atom : Type u} {fr : Frame.{u, v} modalBaseSig.{u}} :
    Assignment (modalBaseSymbols Atom) fr :=
  fun s _ ↦ Classical.choice (fr.wNonempty s)

section CslibBridge

/-- Semantic equivalence between our `Sat` relation on `modalModelOfCslib m` and upstream
`Cslib.Logic.Modal.Satisfies`. -/
theorem sat_modal_iff_cslib {W : Type v} [Nonempty W] {Atom : Type u}
    (m : Cslib.Logic.Modal.Unimodal.Model W Atom)
    (g : Assignment (modalBaseSymbols Atom) (modalModelOfCslib m).fr)
    (φ : Modal Atom) (w : W) :
    Sat (modalModelOfCslib m) g φ.toForm w ↔
      Cslib.Logic.Modal.Satisfies m w φ.toCslib := by
  rcases φ with ⟨ψ, hψ⟩
  dsimp only [Modal.toCslib]
  exact sat_aux ψ hψ w
where
  sat_aux : ∀ (ψ : Form (modalBaseSymbols Atom) .wff) (hψ : isBase [.wff] ψ = true) (w : W),
      Sat (modalModelOfCslib m) g ψ w ↔
        Cslib.Logic.Modal.Satisfies m w (Modal.toCslibAux ψ hψ)
    | .prop p, _, w => by
      simp [Modal.toCslibAux, Cslib.Logic.Modal.Satisfies, modalModelOfCslib]
    | .neg ψ, hψ, w => by
      simp only [Modal.toCslibAux, Sat.neg_iff, Cslib.Logic.Modal.Satisfies]
      exact not_congr (sat_aux ψ hψ w)
    | .or ψ₁ ψ₂, hψ, w => by
      simp only [Modal.toCslibAux, Sat.or_iff, Cslib.Logic.Modal.Satisfies]
      exact or_congr
        (sat_aux ψ₁ (Bool.and_elim_left hψ) w)
        (sat_aux ψ₂ (Bool.and_elim_right hψ) w)
    | .appl .poss ψ, hψ, w => by
      have hψ' : isBase [.wff] ψ = true := hψ
      rw [Sat.appl_iff]
      simp only [Modal.toCslibAux]
      rw [Cslib.Logic.Modal.derivation_def, Cslib.Logic.Modal.Satisfies.diamond_iff_exists]
      constructor
      · rintro ⟨w', hw', hr⟩
        exact ⟨w', hr, (Cslib.Logic.Modal.derivation_def (m := m)).mp ((sat_aux ψ hψ' w').mp hw')⟩
      · rintro ⟨w', hr, hw'⟩
        exact ⟨w', (sat_aux ψ hψ' w').mpr ((Cslib.Logic.Modal.derivation_def (m := m)).mpr hw'), hr⟩

private theorem sat_isBase_of_same_fr_valProp {Atom : Type u}
    {fr : Frame.{u, v} modalBaseSig.{u}}
    {vp : ∀ {s : ModalSort.{u}}, (modalBaseSymbols Atom).prop s → Set (fr.W s)}
    {vn₁ vn₂ : ∀ {s : ModalSort.{u}}, (modalBaseSymbols Atom).nom s → fr.W s}
    (g₁ g₂ : Assignment (modalBaseSymbols Atom) fr)
    (ψ : Form (modalBaseSymbols Atom) .wff) (hψ : isBase [.wff] ψ = true) (w : fr.W .wff) :
    Sat ⟨fr, vp, vn₁⟩ g₁ ψ w ↔ Sat ⟨fr, vp, vn₂⟩ g₂ ψ w := by
  match ψ with
  | .prop _ => rfl
  | .neg ψ' =>
    simp only [Sat.neg_iff]
    exact not_congr (sat_isBase_of_same_fr_valProp g₁ g₂ ψ' hψ w)
  | .or ψ₁ ψ₂ =>
    simp only [isBase, Bool.and_eq_true] at hψ
    simp only [Sat.or_iff]
    exact or_congr
      (sat_isBase_of_same_fr_valProp g₁ g₂ ψ₁ hψ.1 w)
      (sat_isBase_of_same_fr_valProp g₁ g₂ ψ₂ hψ.2 w)
  | .appl .poss ψ' =>
    simp only [Sat.appl_iff]
    refine exists_congr fun w' ↦ and_congr ?_ Iff.rfl
    exact sat_isBase_of_same_fr_valProp g₁ g₂ ψ' hψ w'

/-- Every reflexive, right-Euclidean Kripke relation yields a frame in $Fr(\mathrm{S5})$, proved
via upstream `Cslib.Logic.Modal.Satisfies.unimodal_t`, `t_box_diamond`, and `unimodal_five`. -/
theorem modalFrameOfRel_mem_s5FrClass {W : Type v} [Nonempty W] {Atom : Type u}
    (r : W → W → Prop) [Std.Refl r] [Relation.RightEuclidean r]
    (M : Model.{u, v} (modalBaseSymbols Atom)) (hfr : M.fr = modalFrameOfRel W r) :
    M ∈ FrClass.{u, v} (s5Axioms Atom) := by
  intro s ψ hψ M' hfr' g w
  rcases hψ with ⟨φ, ⟨hSchema⟩, hEq⟩
  subst hEq
  have hfrEq : M'.fr = modalFrameOfRel W r := hfr'.trans hfr
  rcases M' with ⟨fr', vp', vn'⟩
  dsimp only at hfrEq
  subst hfrEq
  let csFrame : Cslib.Frame W (Cslib.Logic.Modal.τUnimodal Atom) := Cslib.Frame.ofRelation r
  let csModel : Cslib.Logic.Modal.Unimodal.Model W Atom :=
    ⟨csFrame, fun w' p ↦ w' ∈ @vp' ModalSort.wff p⟩
  have hVp :
      (vp' : ∀ {s : ModalSort.{u}},
          (modalBaseSymbols Atom).prop s → Set ((modalFrameOfRel W r).W s)) =
        fun {_} p ↦ { w' | csModel.v w' p } := by
    funext s' p
    cases s'
    rfl
  have hSatEq :
      Sat
          ({ fr := modalFrameOfRel W r, valProp := vp',
              valNom := (modalModelOfCslib csModel).valNom } :
              Model.{u, v} (modalBaseSymbols Atom))
          modalDefaultAssign φ.toForm w ↔
        Sat (modalModelOfCslib csModel) modalDefaultAssign φ.toForm w :=
    (congrArg (fun vp0 : ∀ {s : ModalSort.{u}},
        (modalBaseSymbols Atom).prop s → Set ((modalFrameOfRel W r).W s) ↦
      Sat ({ fr := modalFrameOfRel W r, valProp := vp0,
              valNom := (modalModelOfCslib csModel).valNom } :
            Model.{u, v} (modalBaseSymbols Atom))
        modalDefaultAssign φ.toForm w) hVp).to_iff
  rw [sat_isBase_of_same_fr_valProp g modalDefaultAssign φ.toForm φ.isBase_toForm w,
    hSatEq, sat_modal_iff_cslib, Cslib.Logic.Modal.derivation_def]
  cases hSchema with
  | axT θ =>
    have hT := Cslib.Logic.Modal.Satisfies.unimodal_t csFrame θ.toCslib
    have hAt := Cslib.Logic.Modal.Satisfies.of_axiom csModel _ hT w
    have hBoxDiam := Cslib.Logic.Modal.Satisfies.t_box_diamond
      (m := csModel) (w := w) (φ := θ.toCslib)
    have hBoxT := hBoxDiam.mpr hAt
    rw [Modal.toCslib_imp, Cslib.Logic.Modal.Proposition.imp_def,
      Cslib.Logic.Modal.Satisfies.imp_iff_imp, Modal.toCslib_box,
      Cslib.Logic.Modal.Proposition.not_def, Cslib.Logic.Modal.Satisfies.not_iff_not]
    intro hNotDiam
    have hBox : Cslib.Logic.Modal.Satisfies csModel w (Cslib.Logic.HasBox.box θ.toCslib) := by
      rw [Cslib.Logic.Modal.derivation_def, Cslib.Logic.Modal.Satisfies.box_iff_forall]
      intro w' hr'
      by_contra hNotθ
      have hNegθ : Cslib.Logic.Modal.Satisfies csModel w' (.not θ.toCslib) := hNotθ
      exact hNotDiam (Cslib.Logic.Modal.Satisfies.diamond_of hr'
        ((Cslib.Logic.Modal.derivation_def (m := csModel)).mp hNegθ))
    exact (Cslib.Logic.Modal.Satisfies.imp_iff_imp.mp hBoxT)
      ((Cslib.Logic.Modal.derivation_def (m := csModel)).mp hBox)
  | ax5 θ =>
    have h5 := Cslib.Logic.Modal.Satisfies.unimodal_five csFrame θ.toCslib
    have hAt := Cslib.Logic.Modal.Satisfies.of_axiom csModel _ h5 w
    rw [Modal.toCslib_imp, Cslib.Logic.Modal.Proposition.imp_def,
      Cslib.Logic.Modal.Satisfies.imp_iff_imp, Modal.toCslib_diamond, Modal.toCslib_box,
      Cslib.Logic.Modal.Proposition.not_def, Cslib.Logic.Modal.Satisfies.not_iff_not]
    intro hDiam hNotBox
    have hBoxDiam := (Cslib.Logic.Modal.Satisfies.imp_iff_imp.mp hAt) hDiam
    rw [Cslib.Logic.Modal.Satisfies.box_iff_forall] at hBoxDiam
    rw [Cslib.Logic.Modal.Satisfies.diamond_iff_exists] at hNotBox
    obtain ⟨w', hr', hNotDiam'⟩ := hNotBox
    rw [Cslib.Logic.Modal.Proposition.not_def,
      Cslib.Logic.Modal.Satisfies.not_iff_not, Modal.toCslib_diamond] at hNotDiam'
    exact hNotDiam' (hBoxDiam w' hr')

/-- Soundness of `S5Proof` over all reflexive, right-Euclidean `Cslib` unimodal models, derived
from Theorem 1 (`soundness`) and `modalFrameOfRel_mem_s5FrClass`. -/
theorem s5Proof_valid_cslib {W : Type v} [Nonempty W] {Atom : Type u}
    (m : Cslib.Logic.Modal.Unimodal.Model W Atom)
    [Std.Refl m.toFrame.rel] [Relation.RightEuclidean m.toFrame.rel]
    {φ : Modal Atom} (p : S5Proof φ) (w : W) :
    Cslib.Logic.Modal.Satisfies m w φ.toCslib := by
  have hMem : modalModelOfCslib m ∈ FrClass.{u, v} (s5Axioms Atom) :=
    modalFrameOfRel_mem_s5FrClass m.toFrame.rel (modalModelOfCslib m) rfl
  have hSat := soundness p.proof (modalModelOfCslib m) hMem modalDefaultAssign w
  exact (sat_modal_iff_cslib m modalDefaultAssign φ w).mp hSat

/-- Semantic validity of `posNecActual` ($\Diamond \Box \varphi \to \varphi$) on every reflexive,
right-Euclidean `Cslib` unimodal model. -/
theorem posNecActual_valid_cslib {W : Type v} [Nonempty W] {Atom : Type u}
    (m : Cslib.Logic.Modal.Unimodal.Model W Atom)
    [Std.Refl m.toFrame.rel] [Relation.RightEuclidean m.toFrame.rel]
    (φ : Modal Atom) (w : W) :
    Cslib.Logic.Modal.Satisfies m w (φ.box.diamond.imp φ).toCslib :=
  s5Proof_valid_cslib m (S5Proof.posNecActual φ) w

end CslibBridge

end Papers.arxiv_2606_27041

end
