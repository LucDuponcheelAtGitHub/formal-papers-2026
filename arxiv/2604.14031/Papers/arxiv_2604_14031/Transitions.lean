module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthew Collinson,
"Topologically valued transition structures", arXiv:2604.14031v1,
https://arxiv.org/abs/2604.14031v1. Original paper copyright (c) 2026 Matthew Collinson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.NhdsKer
public import Mathlib.Topology.Sets.Opens

/-!
# Transition Structures, Discrete Modal Operators, and Topological Lens Closure

This module formalizes the relational and point-set topological preliminaries from Section 1 of
Matthew Collinson, *Topologically valued transition structures* (`arXiv:2604.14031v1`):
- Discrete transition structures (`TransitionStructure`), relation-preserving transition morphisms
  (`TransitionHom`), functional simulations (`TransitionHom.IsSimulation`) with bridges to Kripke
  bounded morphisms (`SetRel.IsBoundedMorphism`), the category of transition structures and
  transition morphisms, and the category of transition structures and simulations
  (`SimTransitionStructure`, `SimHom`).
- One-step successor sets (`TransitionStructure.succ`) and the induced companion pair of discrete
  power-set modal operators (`TransitionStructure.boxOp`, `TransitionStructure.diaOp`), their
  dual-complement identities, recovery of the underlying relation from singleton diamond images,
  preimage comparison laws along transition morphisms and simulations, and the characterization of
  relational power-set operator pairs by complete intersection and union preservation.
- Topological specialization order (`TopologicalSpace.SpecLe`), its characterizations via open sets
  and `Specializes`, separation characterizations for $T_0$ and $T_1$ spaces, specialization
  saturation (`TopologicalSpace.specSaturation`) and its equality with `nhdsKer`, topological lens
  closure (`TopologicalSpace.lensClosure`), idempotence, and order-convexity of lenses
  (`TopologicalSpace.IsLens`).

## Main declarations

- `TransitionStructure`, `TransitionHom`, `TransitionStructure.instCategory`: bundled transition
  structures, relation-preserving morphisms, and their category instance.
- `TransitionHom.IsSimulation`, `TransitionHom.isSimulation_iff_isBoundedMorphism`,
  `SimTransitionStructure`, `SimHom`, `SimTransitionStructure.instCategory`: functional simulations,
  bounded-morphism equivalences, and the bundled category of transition structures and simulations.
- `TransitionStructure.succ`, `TransitionStructure.boxOp`, `TransitionStructure.diaOp`: one-step
  reachability and discrete necessity and possibility operators on the power set.
- `TransitionStructure.diaOp_eq_compl_boxOp_compl`,
  `TransitionStructure.boxOp_eq_compl_diaOp_compl`,
  `TransitionStructure.mem_diaOp_singleton_iff`,
  `TransitionHom.preimage_boxOp_subset`, `TransitionHom.diaOp_preimage_subset`,
  `TransitionHom.isSimulation_iff_preimage_diaOp`,
  `TransitionHom.isSimulation_iff_preimage_boxOp`: dual-complement laws, relation recovery, and
  functorial preimage comparisons.
- `TransitionStructure.exists_rel_boxOp_diaOp_iff`, `TransitionStructure.exists_rel_boxOp_iff`,
  `TransitionStructure.exists_rel_diaOp_iff`: complete-infimum and complete-supremum
  characterization of power-set operators arising from a transition relation.
- `TopologicalSpace.SpecLe`, `TopologicalSpace.t0Space_iff_specLe_antisymm`,
  `TopologicalSpace.t1Space_iff_specLe_eq`, `TopologicalSpace.specSaturation`,
  `TopologicalSpace.specSaturation_eq_nhdsKer`, `TopologicalSpace.lensClosure`,
  `TopologicalSpace.lensClosure_idempotent`, `TopologicalSpace.IsLens`,
  `TopologicalSpace.IsLens.mem_of_specLe_of_specLe`: specialization preorder, saturation, lens
  closure, and lenses on a topological space.

## Source correspondence

- `Topsy-paper.tex` (`\label{sec1}`, `\label{item-210-a}`,
  Item 1.1 and prose remarks, lines 156–198): `TransitionStructure`, `TransitionHom`,
  `TransitionStructure.instCategory`, `TransitionHom.IsSimulation`,
  `TransitionHom.isSimulation_iff_isBoundedMorphism`, `SimTransitionStructure`, `SimHom`,
  `SimTransitionStructure.instCategory`.
- `Topsy-paper.tex` (`\label{sec1}`, Item 1.2 and prose remarks,
  lines 201–226): `TransitionStructure.succ`, `TransitionStructure.boxOp`,
  `TransitionStructure.diaOp`, `TransitionStructure.diaOp_eq_compl_boxOp_compl`,
  `TransitionStructure.boxOp_eq_compl_diaOp_compl`, `TransitionStructure.mem_diaOp_singleton_iff`,
  `TransitionStructure.mk_diaOp_inj_iff`, `TransitionStructure.mk_boxOp_inj_iff`,
  `TransitionStructure.boxOp_inter_diaOp_subset`, `TransitionHom.preimage_boxOp_subset`,
  `TransitionHom.diaOp_preimage_subset`, `TransitionHom.isSimulation_iff_preimage_diaOp`,
  `TransitionHom.isSimulation_iff_preimage_boxOp`.
- `Topsy-paper.tex` (`\label{sec1}`, Item 1.3, Lemma,
  lines 229–239): `TransitionStructure.exists_rel_boxOp_diaOp_iff`,
  `TransitionStructure.exists_rel_boxOp_iff`, `TransitionStructure.exists_rel_diaOp_iff`.
- `Topsy-paper.tex` (`\label{sec1}`, Item 1.4 and prose remarks,
  lines 279–303): `TopologicalSpace.SpecLe`, `TopologicalSpace.specLe_iff_specializes`,
  `TopologicalSpace.specLe_iff_forall_isOpen`, `TopologicalSpace.specLe_iff_forall_opens`,
  `TopologicalSpace.t0Space_iff_specLe_antisymm`, `TopologicalSpace.t1Space_iff_specLe_eq`,
  `TopologicalSpace.specSaturation`, `TopologicalSpace.specSaturation_eq_nhdsKer`,
  `IsOpen.mem_of_specLe`, `IsOpen.specSaturation_eq`, `TopologicalSpace.lensClosure`,
  `TopologicalSpace.lensClosure_idempotent`, `TopologicalSpace.IsLens`,
  `TopologicalSpace.IsLens.mem_of_specLe_of_specLe`, `Continuous.specLe`,
  `Continuous.image_specSaturation_subset`, `Continuous.image_lensClosure_subset`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2604_14031

section TransitionStructuresAndMorphisms

universe u

/-- A transition structure consists of a carrier type of nodes equipped with a homogeneous binary
transition relation `SetRel carrier carrier`. -/
structure TransitionStructure : Type (u + 1) where
  /-- The underlying carrier type of nodes. -/
  carrier : Type u
  /-- The binary transition relation on nodes. -/
  rel : SetRel carrier carrier

namespace TransitionStructure

/-- Coercion of a transition structure to its underlying node type. -/
instance instCoeSort : CoeSort TransitionStructure.{u} (Type u) :=
  ⟨TransitionStructure.carrier⟩

/-- Default one-node empty-relation transition structure. -/
instance instInhabited : Inhabited TransitionStructure.{u} :=
  ⟨⟨PUnit, ∅⟩⟩

end TransitionStructure

/-- A transition morphism between transition structures `S` and `T` is a node map preserving
one-step transitions. -/
structure TransitionHom (S T : TransitionStructure.{u}) : Type u where
  /-- The underlying node map. -/
  toFun : S → T
  /-- Preservation of transitions along `toFun`. -/
  map_rel' : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (toFun P, toFun Q) ∈ T.rel

namespace TransitionHom

variable {S T U V : TransitionStructure.{u}}

/-- `FunLike` coercion of transition morphisms to functions between node carriers. -/
instance instFunLike (S T : TransitionStructure.{u}) : FunLike (TransitionHom S T) S T where
  coe Φ := Φ.toFun
  coe_injective Φ Ψ h := by
    cases Φ
    cases Ψ
    congr

/-- Extensionality for transition morphisms: two morphisms agree iff they agree on every node. -/
@[ext]
theorem ext {Φ Ψ : TransitionHom S T} (h : ∀ P : S, Φ P = Ψ P) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Coercing `TransitionHom.mk f hf` yields `f`. -/
@[simp]
theorem coe_mk (f : S → T) (hf : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (f P, f Q) ∈ T.rel) :
    ⇑(TransitionHom.mk f hf) = f :=
  rfl

/-- Every transition morphism preserves the transition relation. -/
theorem map_rel (Φ : TransitionHom S T) {P Q : S} (h : (P, Q) ∈ S.rel) : (Φ P, Φ Q) ∈ T.rel :=
  Φ.map_rel' h

/-- The identity transition morphism on a transition structure `S`. -/
def id (S : TransitionStructure.{u}) : TransitionHom S S where
  toFun P := P
  map_rel' _ _ h := h

/-- Evaluation of `TransitionHom.id`. -/
@[simp, grind =]
theorem id_apply (S : TransitionStructure.{u}) (P : S) : TransitionHom.id S P = P :=
  rfl

/-- Functional composition `Ψ.comp Φ` of transition morphisms `Φ : S → T` and `Ψ : T → U`. -/
def comp (Ψ : TransitionHom T U) (Φ : TransitionHom S T) : TransitionHom S U where
  toFun P := Ψ (Φ P)
  map_rel' _ _ h := Ψ.map_rel (Φ.map_rel h)

/-- Evaluation of `TransitionHom.comp`. -/
@[simp, grind =]
theorem comp_apply (Ψ : TransitionHom T U) (Φ : TransitionHom S T) (P : S) :
    Ψ.comp Φ P = Ψ (Φ P) :=
  rfl

/-- Left identity law for `TransitionHom.comp`. -/
@[simp]
theorem id_comp (Φ : TransitionHom S T) : (TransitionHom.id T).comp Φ = Φ :=
  rfl

/-- Right identity law for `TransitionHom.comp`. -/
@[simp]
theorem comp_id (Φ : TransitionHom S T) : Φ.comp (TransitionHom.id S) = Φ :=
  rfl

/-- Associativity of `TransitionHom.comp`. -/
@[simp]
theorem comp_assoc (Θ : TransitionHom U V) (Ψ : TransitionHom T U) (Φ : TransitionHom S T) :
    (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) :=
  rfl

end TransitionHom

namespace TransitionStructure

/-- The category of transition structures and transition morphisms. -/
instance instCategory : Category TransitionStructure.{u} where
  Hom := TransitionHom
  id := TransitionHom.id
  comp Φ Ψ := Ψ.comp Φ

/-- `FunLike` coercion on categorical morphisms `S ⟶ T` between transition structures. -/
instance instFunLikeHom (S T : TransitionStructure.{u}) : FunLike (S ⟶ T) S T :=
  TransitionHom.instFunLike S T

/-- Evaluation of the categorical identity morphism `𝟙 S` on a node `P : S`. -/
@[simp]
theorem id_apply (S : TransitionStructure.{u}) (P : S) : (𝟙 S : S ⟶ S) P = P :=
  rfl

/-- Evaluation of the categorical composite `Φ ≫ Ψ` on a node `P : S`. -/
@[simp]
theorem comp_apply {S T U : TransitionStructure.{u}} (Φ : S ⟶ T) (Ψ : T ⟶ U) (P : S) :
    (Φ ≫ Ψ : S ⟶ U) P = Ψ (Φ P) :=
  rfl

/-- Unfolding of the categorical identity `𝟙 S` to `TransitionHom.id S`. -/
lemma id_eq (S : TransitionStructure.{u}) : (𝟙 S : S ⟶ S) = TransitionHom.id S :=
  rfl

/-- Unfolding of categorical composition `Φ ≫ Ψ` to `Ψ.comp Φ`. -/
lemma comp_eq {S T U : TransitionStructure.{u}} (Φ : S ⟶ T) (Ψ : T ⟶ U) :
    (Φ ≫ Ψ : S ⟶ U) = Ψ.comp Φ :=
  rfl

end TransitionStructure

namespace TransitionHom

variable {S T U : TransitionStructure.{u}}

/-- A transition morphism `Φ : TransitionHom S T` is a *simulation* if every target transition
`(Φ P, R) ∈ T.rel` lifts to a source transition `(P, Q) ∈ S.rel` with `Φ Q = R`. -/
def IsSimulation (Φ : TransitionHom S T) : Prop :=
  ∀ (P : S) (R : T), (Φ P, R) ∈ T.rel → ∃ Q : S, (P, Q) ∈ S.rel ∧ Φ Q = R

/-- Definitional expansion of `TransitionHom.IsSimulation`. -/
lemma isSimulation_def (Φ : TransitionHom S T) :
    Φ.IsSimulation = ∀ (P : S) (R : T), (Φ P, R) ∈ T.rel → ∃ Q : S, (P, Q) ∈ S.rel ∧ Φ Q = R :=
  rfl

/-- Unfolding characterization of `TransitionHom.IsSimulation`. -/
@[simp, grind =]
theorem isSimulation_iff {Φ : TransitionHom S T} :
    Φ.IsSimulation ↔ ∀ (P : S) (R : T), (Φ P, R) ∈ T.rel → ∃ Q : S, (P, Q) ∈ S.rel ∧ Φ Q = R :=
  Iff.rfl

/-- A transition morphism `Φ` is a simulation if and only if its underlying node map is a bounded
morphism (`SetRel.IsBoundedMorphism`) for empty atomic valuations. -/
theorem isSimulation_iff_isBoundedMorphism {Φ : TransitionHom S T} :
    Φ.IsSimulation ↔ SetRel.IsBoundedMorphism S.rel Empty.elim T.rel Empty.elim Φ := by
  rw [isSimulation_iff, SetRel.isBoundedMorphism_iff]
  exact ⟨fun h ↦ ⟨fun k ↦ k.elim, fun _ _ hPQ ↦ Φ.map_rel hPQ, h⟩, fun h ↦ h.2.2⟩

/-- Every simulation induces a Kripke bounded morphism (`SetRel.IsBoundedMorphism`) with respect to
any target valuation `V` and its preimage valuation along `Φ`. -/
theorem IsSimulation.isBoundedMorphism_preimage {K : Type*} {Φ : TransitionHom S T}
    (hΦ : Φ.IsSimulation) (V : K → Set T) :
    SetRel.IsBoundedMorphism S.rel (fun k ↦ Φ ⁻¹' V k) T.rel V Φ :=
  SetRel.isBoundedMorphism_iff.mpr ⟨fun _ _ ↦ Iff.rfl, fun _ _ hPQ ↦ Φ.map_rel hPQ, hΦ⟩

/-- A transition morphism `Φ` is a simulation if and only if it is a bounded morphism for every
pullback valuation over an arbitrary variable type `K`. -/
theorem isSimulation_iff_forall_isBoundedMorphism (K : Type*) {Φ : TransitionHom S T} :
    Φ.IsSimulation ↔
      ∀ V : K → Set T, SetRel.IsBoundedMorphism S.rel (fun k ↦ Φ ⁻¹' V k) T.rel V Φ :=
  ⟨fun hΦ V ↦ hΦ.isBoundedMorphism_preimage V,
    fun h ↦ (SetRel.isBoundedMorphism_iff.mp (h fun _ ↦ ∅)).2.2⟩

/-- The identity transition morphism on any transition structure is a simulation. -/
theorem isSimulation_id (S : TransitionStructure.{u}) : (TransitionHom.id S).IsSimulation :=
  fun _ R h ↦ ⟨R, h, rfl⟩

/-- Simulations are closed under composition of transition morphisms. -/
theorem IsSimulation.comp {Ψ : TransitionHom T U} {Φ : TransitionHom S T}
    (hΨ : Ψ.IsSimulation) (hΦ : Φ.IsSimulation) : (Ψ.comp Φ).IsSimulation := by
  intro P W hPW
  obtain ⟨R, hPR, rfl⟩ := hΨ (Φ P) W hPW
  obtain ⟨Q, hPQ, rfl⟩ := hΦ P R hPR
  exact ⟨Q, hPQ, rfl⟩

end TransitionHom

/-- Bundled object wrapper equipping transition structures with simulations as morphisms. -/
structure SimTransitionStructure : Type (u + 1) where
  /-- The underlying discrete transition structure. -/
  toTransitionStructure : TransitionStructure.{u}

namespace SimTransitionStructure

/-- Coercion of `SimTransitionStructure` to its underlying node carrier. -/
instance instCoeSort : CoeSort SimTransitionStructure.{u} (Type u) :=
  ⟨fun S ↦ S.toTransitionStructure⟩

/-- Default inhabited instance on `SimTransitionStructure`. -/
instance instInhabited : Inhabited SimTransitionStructure.{u} :=
  ⟨⟨default⟩⟩

end SimTransitionStructure

/-- Bundled simulation morphism between two `SimTransitionStructure` objects. -/
structure SimHom (S T : SimTransitionStructure.{u}) : Type u where
  /-- The underlying transition morphism. -/
  toTransitionHom : TransitionHom S.toTransitionStructure T.toTransitionStructure
  /-- Proof that `toTransitionHom` satisfies the back-lifting simulation property. -/
  isSimulation : toTransitionHom.IsSimulation

namespace SimHom

variable {S T U V : SimTransitionStructure.{u}}

/-- `FunLike` coercion of bundled simulations to maps between node carriers. -/
instance instFunLike (S T : SimTransitionStructure.{u}) : FunLike (SimHom S T) S T where
  coe Φ := Φ.toTransitionHom
  coe_injective Φ Ψ h := by
    cases Φ with | mk f hf =>
    cases Ψ with | mk g hg =>
    have hfg : f = g := DFunLike.coe_injective h
    subst hfg
    rfl

/-- Extensionality for bundled simulation morphisms. -/
@[ext]
theorem ext {Φ Ψ : SimHom S T} (h : ∀ P : S, Φ P = Ψ P) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Coercing `Φ.toTransitionHom` agrees with coercing `Φ : SimHom S T`. -/
@[simp]
theorem coe_toTransitionHom (Φ : SimHom S T) : (Φ.toTransitionHom : S → T) = Φ :=
  rfl

/-- Coercing `SimHom.mk Φ hΦ` yields `⇑Φ`. -/
@[simp]
theorem coe_mk (Φ : TransitionHom S.toTransitionStructure T.toTransitionStructure)
    (hΦ : Φ.IsSimulation) : ⇑(SimHom.mk Φ hΦ) = ⇑Φ :=
  rfl

/-- Every bundled simulation preserves one-step transitions. -/
theorem map_rel (Φ : SimHom S T) {P Q : S} (h : (P, Q) ∈ S.toTransitionStructure.rel) :
    (Φ P, Φ Q) ∈ T.toTransitionStructure.rel :=
  Φ.toTransitionHom.map_rel h

/-- Identity simulation on `S : SimTransitionStructure`. -/
def id (S : SimTransitionStructure.{u}) : SimHom S S where
  toTransitionHom := TransitionHom.id S.toTransitionStructure
  isSimulation := TransitionHom.isSimulation_id S.toTransitionStructure

/-- Evaluation of `SimHom.id`. -/
@[simp, grind =]
theorem id_apply (S : SimTransitionStructure.{u}) (P : S) : SimHom.id S P = P :=
  rfl

/-- Underlying transition morphism of `SimHom.id`. -/
@[simp]
theorem id_toTransitionHom (S : SimTransitionStructure.{u}) :
    (SimHom.id S).toTransitionHom = TransitionHom.id S.toTransitionStructure :=
  rfl

/-- Functional composition of bundled simulations. -/
def comp (Ψ : SimHom T U) (Φ : SimHom S T) : SimHom S U where
  toTransitionHom := Ψ.toTransitionHom.comp Φ.toTransitionHom
  isSimulation := Ψ.isSimulation.comp Φ.isSimulation

/-- Evaluation of `SimHom.comp`. -/
@[simp, grind =]
theorem comp_apply (Ψ : SimHom T U) (Φ : SimHom S T) (P : S) : Ψ.comp Φ P = Ψ (Φ P) :=
  rfl

/-- Underlying transition morphism of `SimHom.comp`. -/
@[simp]
theorem comp_toTransitionHom (Ψ : SimHom T U) (Φ : SimHom S T) :
    (Ψ.comp Φ).toTransitionHom = Ψ.toTransitionHom.comp Φ.toTransitionHom :=
  rfl

/-- Left identity law for `SimHom.comp`. -/
@[simp]
theorem id_comp (Φ : SimHom S T) : (SimHom.id T).comp Φ = Φ :=
  rfl

/-- Right identity law for `SimHom.comp`. -/
@[simp]
theorem comp_id (Φ : SimHom S T) : Φ.comp (SimHom.id S) = Φ :=
  rfl

/-- Associativity of `SimHom.comp`. -/
@[simp]
theorem comp_assoc (Θ : SimHom U V) (Ψ : SimHom T U) (Φ : SimHom S T) :
    (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) :=
  rfl

end SimHom

namespace SimTransitionStructure

/-- The category of transition structures and functional simulations. -/
instance instCategory : Category SimTransitionStructure.{u} where
  Hom := SimHom
  id := SimHom.id
  comp Φ Ψ := Ψ.comp Φ

/-- `FunLike` coercion on categorical simulation morphisms `S ⟶ T`. -/
instance instFunLikeHom (S T : SimTransitionStructure.{u}) : FunLike (S ⟶ T) S T :=
  SimHom.instFunLike S T

/-- Evaluation of the categorical identity simulation `𝟙 S`. -/
@[simp]
theorem id_apply (S : SimTransitionStructure.{u}) (P : S) : (𝟙 S : S ⟶ S) P = P :=
  rfl

/-- Evaluation of the categorical composite simulation `Φ ≫ Ψ`. -/
@[simp]
theorem comp_apply {S T U : SimTransitionStructure.{u}} (Φ : S ⟶ T) (Ψ : T ⟶ U) (P : S) :
    (Φ ≫ Ψ : S ⟶ U) P = Ψ (Φ P) :=
  rfl

/-- Underlying transition morphism of the categorical identity simulation `𝟙 S`. -/
@[simp]
theorem id_toTransitionHom (S : SimTransitionStructure.{u}) :
    (𝟙 S : S ⟶ S).toTransitionHom = 𝟙 S.toTransitionStructure :=
  rfl

/-- Underlying transition morphism of a categorical composite simulation `Φ ≫ Ψ`. -/
@[simp]
theorem comp_toTransitionHom {S T U : SimTransitionStructure.{u}} (Φ : S ⟶ T) (Ψ : T ⟶ U) :
    (Φ ≫ Ψ : S ⟶ U).toTransitionHom = Ψ.toTransitionHom.comp Φ.toTransitionHom :=
  rfl

end SimTransitionStructure

end TransitionStructuresAndMorphisms

section ReachabilityAndDiscreteModalOperators

universe u

namespace TransitionStructure

variable {S : TransitionStructure.{u}}

/-- The set $P^{\to} = \{Q \in S \mid P \longrightarrow Q\}$ of nodes reachable from $P$ in one
transition step, defined via `SetRel.succ`. -/
def succ (S : TransitionStructure.{u}) (P : S) : Set S :=
  SetRel.succ S.rel P

/-- Definitional expansion of `TransitionStructure.succ`. -/
lemma succ_def (S : TransitionStructure.{u}) (P : S) : S.succ P = SetRel.succ S.rel P :=
  rfl

/-- A node $Q$ belongs to `S.succ P` if and only if `(P, Q) ∈ S.rel`. -/
@[simp, grind =]
theorem mem_succ_iff {P Q : S} : Q ∈ S.succ P ↔ (P, Q) ∈ S.rel :=
  SetRel.mem_succ_iff

/-- The discrete necessity ($\Box$) operator
$[\mathbb{S}](E) = \{P \in S \mid P^{\to} \subseteq E\}$ on the power set of `S`. -/
def boxOp (S : TransitionStructure.{u}) (E : Set S) : Set S :=
  {P : S | S.succ P ⊆ E}

/-- Definitional expansion of `TransitionStructure.boxOp`. -/
lemma boxOp_def (S : TransitionStructure.{u}) (E : Set S) :
    S.boxOp E = {P : S | S.succ P ⊆ E} :=
  rfl

/-- A node $P$ belongs to `S.boxOp E` if and only if `S.succ P ⊆ E`. -/
@[simp, grind =]
theorem mem_boxOp_iff {E : Set S} {P : S} : P ∈ S.boxOp E ↔ S.succ P ⊆ E :=
  Iff.rfl

/-- Pointwise relational characterization of membership in `S.boxOp E`. -/
theorem mem_boxOp_iff_forall {E : Set S} {P : S} :
    P ∈ S.boxOp E ↔ ∀ Q : S, (P, Q) ∈ S.rel → Q ∈ E :=
  Iff.rfl

/-- The discrete $\Box$-operator preserves the top element `Set.univ`. -/
@[simp]
theorem boxOp_univ (S : TransitionStructure.{u}) : S.boxOp Set.univ = Set.univ := by
  ext P
  simp

/-- The discrete $\Box$-operator distributes over binary intersections. -/
@[simp]
theorem boxOp_inter (S : TransitionStructure.{u}) (E₁ E₂ : Set S) :
    S.boxOp (E₁ ∩ E₂) = S.boxOp E₁ ∩ S.boxOp E₂ := by
  ext P
  simp

/-- The discrete $\Box$-operator preserves arbitrary set-family intersections:
$[\mathbb{S}](\bigcap \mathcal{E}) = \bigcap \{[\mathbb{S}](E) \mid E \in \mathcal{E}\}$. -/
theorem boxOp_sInter (S : TransitionStructure.{u}) (ℰ : Set (Set S)) :
    S.boxOp (⋂₀ ℰ) = ⋂₀ (S.boxOp '' ℰ) := by
  ext P
  simp only [mem_boxOp_iff, Set.subset_def, Set.mem_sInter, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h E hE Q hQ ↦ h Q hQ E hE, fun h Q hQ E hE ↦ h E hE Q hQ⟩

/-- Monotonicity of `TransitionStructure.boxOp` with respect to set inclusion. -/
theorem boxOp_mono {S : TransitionStructure.{u}} : Monotone S.boxOp :=
  fun _ _ h _ hP ↦ hP.trans h

/-- The discrete possibility ($\Diamond$) operator
$\langle\mathbb{S}\rangle(E) = \{P \in S \mid (P^{\to} \cap E) \neq \emptyset\}$ on the power set
of `S`. -/
def diaOp (S : TransitionStructure.{u}) (E : Set S) : Set S :=
  {P : S | (S.succ P ∩ E).Nonempty}

/-- Definitional expansion of `TransitionStructure.diaOp`. -/
lemma diaOp_def (S : TransitionStructure.{u}) (E : Set S) :
    S.diaOp E = {P : S | (S.succ P ∩ E).Nonempty} :=
  rfl

/-- Membership in `S.diaOp E` unfolded directly as nonemptiness of `S.succ P ∩ E`. -/
theorem mem_diaOp_iff_nonempty {E : Set S} {P : S} :
    P ∈ S.diaOp E ↔ (S.succ P ∩ E).Nonempty :=
  Iff.rfl

/-- A node $P$ belongs to `S.diaOp E` iff $P$ has a transition to some node $Q \in E$. -/
@[simp, grind =]
theorem mem_diaOp_iff {E : Set S} {P : S} :
    P ∈ S.diaOp E ↔ ∃ Q ∈ E, (P, Q) ∈ S.rel := by
  simp only [diaOp_def, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, mem_succ_iff]
  exact ⟨fun ⟨Q, hPQ, hQE⟩ ↦ ⟨Q, hQE, hPQ⟩, fun ⟨Q, hQE, hPQ⟩ ↦ ⟨Q, hPQ, hQE⟩⟩

/-- The discrete $\Diamond$-operator sends the empty set to the empty set. -/
@[simp]
theorem diaOp_empty (S : TransitionStructure.{u}) : S.diaOp ∅ = ∅ := by
  ext P
  simp

/-- The discrete $\Diamond$-operator distributes over binary unions. -/
@[simp]
theorem diaOp_union (S : TransitionStructure.{u}) (E₁ E₂ : Set S) :
    S.diaOp (E₁ ∪ E₂) = S.diaOp E₁ ∪ S.diaOp E₂ := by
  ext P
  simp only [mem_diaOp_iff, Set.mem_union]
  exact ⟨fun ⟨Q, hQ, hPQ⟩ ↦ hQ.elim (fun h₁ ↦ Or.inl ⟨Q, h₁, hPQ⟩) (fun h₂ ↦ Or.inr ⟨Q, h₂, hPQ⟩),
    fun h ↦ h.elim (fun ⟨Q, h₁, hPQ⟩ ↦ ⟨Q, Or.inl h₁, hPQ⟩)
      (fun ⟨Q, h₂, hPQ⟩ ↦ ⟨Q, Or.inr h₂, hPQ⟩)⟩

/-- The discrete $\Diamond$-operator preserves arbitrary set-family unions:
$\langle\mathbb{S}\rangle(\bigcup \mathcal{E}) =
\bigcup \{\langle\mathbb{S}\rangle(E) \mid E \in \mathcal{E}\}$. -/
theorem diaOp_sUnion (S : TransitionStructure.{u}) (ℰ : Set (Set S)) :
    S.diaOp (⋃₀ ℰ) = ⋃₀ (S.diaOp '' ℰ) := by
  ext P
  simp only [mem_diaOp_iff, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨Q, ⟨E, hE, hQE⟩, hPQ⟩ ↦ ⟨E, hE, Q, hQE, hPQ⟩,
    fun ⟨E, hE, Q, hQE, hPQ⟩ ↦ ⟨Q, ⟨E, hE, hQE⟩, hPQ⟩⟩

/-- Monotonicity of `TransitionStructure.diaOp` with respect to set inclusion. -/
theorem diaOp_mono {S : TransitionStructure.{u}} : Monotone S.diaOp :=
  fun _ _ h _ hP ↦
    let ⟨Q, hQE, hPQ⟩ := mem_diaOp_iff.mp hP
    mem_diaOp_iff.mpr ⟨Q, h hQE, hPQ⟩

/-- Mixed companion law for the discrete power-set operators:
$[\mathbb{S}](E_1) \cap \langle\mathbb{S}\rangle(E_2) \subseteq
\langle\mathbb{S}\rangle(E_1 \cap E_2)$. -/
theorem boxOp_inter_diaOp_subset (S : TransitionStructure.{u}) (E₁ E₂ : Set S) :
    S.boxOp E₁ ∩ S.diaOp E₂ ⊆ S.diaOp (E₁ ∩ E₂) := by
  rintro P ⟨h₁, h₂⟩
  obtain ⟨Q, hQE₂, hPQ⟩ := mem_diaOp_iff.mp h₂
  exact mem_diaOp_iff.mpr ⟨Q, ⟨mem_boxOp_iff.mp h₁ (mem_succ_iff.mpr hPQ), hQE₂⟩, hPQ⟩

/-- Dual-complement identity expressing $\langle\mathbb{S}\rangle$ in terms of $[\mathbb{S}]$:
$\langle\mathbb{S}\rangle(E) = ([\mathbb{S}](E^c))^c$. -/
theorem diaOp_eq_compl_boxOp_compl (S : TransitionStructure.{u}) (E : Set S) :
    S.diaOp E = (S.boxOp Eᶜ)ᶜ := by
  ext P
  simp only [mem_diaOp_iff, Set.mem_compl_iff, mem_boxOp_iff, Set.subset_def, mem_succ_iff]
  push Not
  exact ⟨fun ⟨Q, hQE, hPQ⟩ ↦ ⟨Q, hPQ, hQE⟩, fun ⟨Q, hPQ, hQE⟩ ↦ ⟨Q, hQE, hPQ⟩⟩

/-- Dual-complement identity expressing $[\mathbb{S}]$ in terms of $\langle\mathbb{S}\rangle$:
$[\mathbb{S}](E) = (\langle\mathbb{S}\rangle(E^c))^c$. -/
theorem boxOp_eq_compl_diaOp_compl (S : TransitionStructure.{u}) (E : Set S) :
    S.boxOp E = (S.diaOp Eᶜ)ᶜ := by
  rw [diaOp_eq_compl_boxOp_compl, compl_compl, compl_compl]

/-- Recovery of the transition relation from singleton diamond images:
$P \in \langle\mathbb{S}\rangle(\{Q\}) \iff (P, Q) \in S.\mathrm{rel}$. -/
@[simp high]
theorem mem_diaOp_singleton_iff {P Q : S} : P ∈ S.diaOp {Q} ↔ (P, Q) ∈ S.rel := by
  simp

/-- The discrete $\Diamond$-operator uniquely determines the transition relation on a carrier `X`.
-/
theorem mk_diaOp_inj_iff {X : Type u} {R₁ R₂ : SetRel X X} :
    (TransitionStructure.mk X R₁).diaOp = (TransitionStructure.mk X R₂).diaOp ↔ R₁ = R₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext ⟨P, Q⟩
  have hPQ := Set.ext_iff.mp (congr_fun h {Q}) P
  rwa [mem_diaOp_singleton_iff, mem_diaOp_singleton_iff] at hPQ

/-- The discrete $\Box$-operator uniquely determines the transition relation on a carrier `X`. -/
theorem mk_boxOp_inj_iff {X : Type u} {R₁ R₂ : SetRel X X} :
    (TransitionStructure.mk X R₁).boxOp = (TransitionStructure.mk X R₂).boxOp ↔ R₁ = R₂ := by
  refine ⟨fun h ↦ mk_diaOp_inj_iff.mp ?_, fun h ↦ h ▸ rfl⟩
  ext E P
  rw [diaOp_eq_compl_boxOp_compl, diaOp_eq_compl_boxOp_compl, h]

/-- Characterization of individual power-set $\Diamond$-operators arising from a transition relation
by complete union preservation. -/
theorem exists_rel_diaOp_iff {X : Type u} {D : Set X → Set X} :
    (∃ R : SetRel X X, D = (TransitionStructure.mk X R).diaOp) ↔
      ∀ ℰ : Set (Set X), D (⋃₀ ℰ) = ⋃₀ (D '' ℰ) := by
  refine ⟨by rintro ⟨R, rfl⟩; exact (TransitionStructure.mk X R).diaOp_sUnion, fun hD ↦ ?_⟩
  refine ⟨{p : X × X | p.1 ∈ D {p.2}}, ?_⟩
  funext E
  have hE : E = ⋃₀ ((fun q : X ↦ ({q} : Set X)) '' E) := by
    ext x
    simp
  conv_lhs => rw [hE]
  rw [hD]
  ext p
  rw [mem_diaOp_iff]
  simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq]

/-- Characterization of individual power-set $\Box$-operators arising from a transition relation by
complete intersection preservation. -/
theorem exists_rel_boxOp_iff {X : Type u} {B : Set X → Set X} :
    (∃ R : SetRel X X, B = (TransitionStructure.mk X R).boxOp) ↔
      ∀ ℰ : Set (Set X), B (⋂₀ ℰ) = ⋂₀ (B '' ℰ) := by
  refine ⟨by rintro ⟨R, rfl⟩; exact (TransitionStructure.mk X R).boxOp_sInter, fun hB ↦ ?_⟩
  let D : Set X → Set X := fun E ↦ (B Eᶜ)ᶜ
  have hD : ∀ ℰ : Set (Set X), D (⋃₀ ℰ) = ⋃₀ (D '' ℰ) := by
    intro ℰ
    have hc : (⋃₀ ℰ)ᶜ = ⋂₀ (compl '' ℰ) := Set.compl_sUnion ℰ
    ext p
    simp only [D, hc, hB (compl '' ℰ), Set.mem_compl_iff, Set.mem_sInter, Set.mem_sUnion,
      Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun h ↦ ?_, fun ⟨E, hE, hpB⟩ hAll ↦ hpB (hAll (B Eᶜ) ⟨E, hE, rfl⟩)⟩
    by_contra! h'
    exact h fun t ⟨E, hE, ht⟩ ↦ ht ▸ h' E hE
  obtain ⟨R, hR⟩ := exists_rel_diaOp_iff.mpr hD
  refine ⟨R, ?_⟩
  funext E
  calc
    B E = ((B (Eᶜ)ᶜ)ᶜ)ᶜ := by simp [compl_compl]
    _ = (D Eᶜ)ᶜ := rfl
    _ = ((TransitionStructure.mk X R).diaOp Eᶜ)ᶜ := by rw [hR]
    _ = (TransitionStructure.mk X R).boxOp E :=
      ((TransitionStructure.mk X R).boxOp_eq_compl_diaOp_compl E).symm

/-- A dual-complement pair $(B, D)$ of operators on $\mathcal{P}(X)$ satisfying $D(E) = (B(E^c))^c$
arises from a transition relation on $X$ if and only if $B$ preserves arbitrary set-family
intersections and $D$ preserves arbitrary set-family unions. -/
theorem exists_rel_boxOp_diaOp_iff {X : Type u} {B D : Set X → Set X}
    (hdual : ∀ E : Set X, D E = (B Eᶜ)ᶜ) :
    (∃ R : SetRel X X,
        B = (TransitionStructure.mk X R).boxOp ∧ D = (TransitionStructure.mk X R).diaOp) ↔
      (∀ ℰ : Set (Set X), B (⋂₀ ℰ) = ⋂₀ (B '' ℰ)) ∧
        (∀ ℰ : Set (Set X), D (⋃₀ ℰ) = ⋃₀ (D '' ℰ)) := by
  refine ⟨?_, fun ⟨hB, _⟩ ↦ ?_⟩
  · rintro ⟨R, rfl, rfl⟩
    exact ⟨(TransitionStructure.mk X R).boxOp_sInter, (TransitionStructure.mk X R).diaOp_sUnion⟩
  · obtain ⟨R, rfl⟩ := exists_rel_boxOp_iff.mpr hB
    refine ⟨R, rfl, funext fun E ↦ ?_⟩
    rw [hdual E, (TransitionStructure.mk X R).diaOp_eq_compl_boxOp_compl E]

end TransitionStructure

namespace TransitionHom

variable {S T : TransitionStructure.{u}}

/-- Any transition morphism maps one-step successors of $P$ into one-step successors of $\Phi(P)$.
-/
theorem image_succ_subset (Φ : TransitionHom S T) (P : S) :
    Φ '' S.succ P ⊆ T.succ (Φ P) := by
  rintro _ ⟨Q, hPQ, rfl⟩
  exact TransitionStructure.mem_succ_iff.mpr (Φ.map_rel (TransitionStructure.mem_succ_iff.mp hPQ))

/-- A transition morphism $\Phi$ is a simulation iff $\Phi(P^{\to}) = (\Phi(P))^{\to}$ for every
node $P \in S$. -/
theorem isSimulation_iff_image_succ_eq {Φ : TransitionHom S T} :
    Φ.IsSimulation ↔ ∀ P : S, Φ '' S.succ P = T.succ (Φ P) := by
  refine ⟨fun hΦ P ↦ Set.Subset.antisymm (Φ.image_succ_subset P) fun R hR ↦ ?_,
    fun h P R hR ↦ ?_⟩
  · obtain ⟨Q, hPQ, rfl⟩ := hΦ P R (TransitionStructure.mem_succ_iff.mp hR)
    exact ⟨Q, TransitionStructure.mem_succ_iff.mpr hPQ, rfl⟩
  · have hmem : R ∈ Φ '' S.succ P := by
      rw [h P]
      exact TransitionStructure.mem_succ_iff.mpr hR
    obtain ⟨Q, hPQ, hQR⟩ := hmem
    exact ⟨Q, TransitionStructure.mem_succ_iff.mp hPQ, hQR⟩

/-- Lax preimage comparison for $\Box$ along any transition morphism:
$\Phi^{-1}([\mathbb{T}](F)) \subseteq [\mathbb{S}](\Phi^{-1}(F))$. -/
theorem preimage_boxOp_subset (Φ : TransitionHom S T) (F : Set T) :
    Φ ⁻¹' T.boxOp F ⊆ S.boxOp (Φ ⁻¹' F) := by
  intro P hP Q hPQ
  exact TransitionStructure.mem_boxOp_iff.mp hP
    (TransitionStructure.mem_succ_iff.mpr (Φ.map_rel (TransitionStructure.mem_succ_iff.mp hPQ)))

/-- Lax preimage comparison for $\Diamond$ along any transition morphism:
$\langle\mathbb{S}\rangle(\Phi^{-1}(F)) \subseteq \Phi^{-1}(\langle\mathbb{T}\rangle(F))$. -/
theorem diaOp_preimage_subset (Φ : TransitionHom S T) (F : Set T) :
    S.diaOp (Φ ⁻¹' F) ⊆ Φ ⁻¹' T.diaOp F := by
  intro P hP
  obtain ⟨Q, hQF, hPQ⟩ := TransitionStructure.mem_diaOp_iff.mp hP
  exact TransitionStructure.mem_diaOp_iff.mpr ⟨Φ Q, hQF, Φ.map_rel hPQ⟩

/-- A transition morphism $\Phi$ is a simulation if and only if preimage along $\Phi$ commutes
strictly with $\Diamond$ on all subsets $F \subseteq T$. -/
theorem isSimulation_iff_preimage_diaOp {Φ : TransitionHom S T} :
    Φ.IsSimulation ↔ ∀ F : Set T, Φ ⁻¹' T.diaOp F = S.diaOp (Φ ⁻¹' F) := by
  refine ⟨fun hΦ F ↦ Set.Subset.antisymm (fun P hP ↦ ?_) (Φ.diaOp_preimage_subset F),
    fun h P R hPR ↦ ?_⟩
  · obtain ⟨R, hRF, hPR⟩ := TransitionStructure.mem_diaOp_iff.mp hP
    obtain ⟨Q, hPQ, rfl⟩ := hΦ P R hPR
    exact TransitionStructure.mem_diaOp_iff.mpr ⟨Q, hRF, hPQ⟩
  · have hmem : P ∈ S.diaOp (Φ ⁻¹' {R}) := by
      rw [← h {R}]
      exact TransitionStructure.mem_diaOp_iff.mpr ⟨R, Set.mem_singleton R, hPR⟩
    obtain ⟨Q, hQR, hPQ⟩ := TransitionStructure.mem_diaOp_iff.mp hmem
    exact ⟨Q, hPQ, hQR⟩

/-- A transition morphism $\Phi$ is a simulation if and only if preimage along $\Phi$ commutes
strictly with $\Box$ on all subsets $F \subseteq T$. -/
theorem isSimulation_iff_preimage_boxOp {Φ : TransitionHom S T} :
    Φ.IsSimulation ↔ ∀ F : Set T, Φ ⁻¹' T.boxOp F = S.boxOp (Φ ⁻¹' F) := by
  rw [isSimulation_iff_preimage_diaOp]
  refine ⟨fun h F ↦ ?_, fun h F ↦ ?_⟩
  · ext P
    simp only [Set.mem_preimage, TransitionStructure.boxOp_eq_compl_diaOp_compl, Set.mem_compl_iff]
    exact not_congr (Set.ext_iff.mp (h Fᶜ) P)
  · ext P
    simp only [Set.mem_preimage, TransitionStructure.diaOp_eq_compl_boxOp_compl, Set.mem_compl_iff]
    exact not_congr (Set.ext_iff.mp (h Fᶜ) P)

end TransitionHom

end ReachabilityAndDiscreteModalOperators

section SpecializationAndLensClosure

namespace TopologicalSpace

section SingleSpace

variable {S : Type*} [TopologicalSpace S]

/-- The specialization order $p \sqsubseteq q$ on a topological space $S$, defined by
$p \in \overline{\{q\}}$. -/
def SpecLe (p q : S) : Prop :=
  p ∈ closure ({q} : Set S)

/-- Definitional expansion of `TopologicalSpace.SpecLe`. -/
lemma specLe_def (p q : S) : SpecLe p q = (p ∈ closure ({q} : Set S)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.SpecLe` via singleton closure. -/
@[simp, grind =]
theorem specLe_iff_mem_closure_singleton {p q : S} :
    SpecLe p q ↔ p ∈ closure ({q} : Set S) :=
  Iff.rfl

/-- Bridge between `TopologicalSpace.SpecLe` and Mathlib's `Specializes` relation:
$p \sqsubseteq q \iff q \rightsquigarrow p$. -/
theorem specLe_iff_specializes {p q : S} : SpecLe p q ↔ q ⤳ p :=
  specializes_iff_mem_closure.symm

/-- Open-set characterization of `TopologicalSpace.SpecLe`: $p \sqsubseteq q$ iff every open set
containing $p$ also contains $q$. -/
theorem specLe_iff_forall_isOpen {p q : S} :
    SpecLe p q ↔ ∀ U : Set S, IsOpen U → p ∈ U → q ∈ U :=
  specLe_iff_specializes.trans specializes_iff_forall_open

/-- Characterization of `TopologicalSpace.SpecLe` quantified over bundled open sets `Opens S`. -/
theorem specLe_iff_forall_opens {p q : S} :
    SpecLe p q ↔ ∀ U : Opens S, p ∈ U → q ∈ U :=
  specLe_iff_forall_isOpen.trans
    ⟨fun h U hp ↦ h U U.isOpen hp, fun h U hU hp ↦ h ⟨U, hU⟩ hp⟩

/-- Reflexivity of the specialization order `TopologicalSpace.SpecLe`. -/
@[simp high, refl]
theorem specLe_refl (p : S) : SpecLe p p :=
  subset_closure (Set.mem_singleton p)

/-- Transitivity of the specialization order `TopologicalSpace.SpecLe`. -/
theorem SpecLe.trans {p q r : S} (hpq : SpecLe p q) (hqr : SpecLe q r) : SpecLe p r :=
  specLe_iff_specializes.mpr ((specLe_iff_specializes.mp hqr).trans (specLe_iff_specializes.mp hpq))

/-- A topological space $S$ is $T_0$ if and only if `TopologicalSpace.SpecLe` is antisymmetric. -/
theorem t0Space_iff_specLe_antisymm :
    T0Space S ↔ ∀ ⦃p q : S⦄, SpecLe p q → SpecLe q p → p = q := by
  rw [t0Space_iff_inseparable]
  refine ⟨fun h p q hpq hqp ↦ h p q ?_, fun h p q hpq ↦ h ?_ ?_⟩
  · exact inseparable_iff_specializes_and.mpr
      ⟨specLe_iff_specializes.mp hqp, specLe_iff_specializes.mp hpq⟩
  · exact specLe_iff_specializes.mpr (inseparable_iff_specializes_and.mp hpq).2
  · exact specLe_iff_specializes.mpr (inseparable_iff_specializes_and.mp hpq).1

/-- Antisymmetry of `TopologicalSpace.SpecLe` in a $T_0$ space. -/
theorem SpecLe.antisymm [T0Space S] {p q : S} (hpq : SpecLe p q) (hqp : SpecLe q p) : p = q :=
  t0Space_iff_specLe_antisymm.mp ‹_› hpq hqp

/-- A topological space $S$ is $T_1$ if and only if `TopologicalSpace.SpecLe` coincides with
equality. -/
theorem t1Space_iff_specLe_eq : T1Space S ↔ (SpecLe : S → S → Prop) = Eq := by
  rw [t1Space_iff_specializes_imp_eq]
  refine ⟨fun h ↦ funext₂ fun p q ↦ propext ?_, fun h x y hxy ↦ ?_⟩
  · exact ⟨fun hpq ↦ (h (specLe_iff_specializes.mp hpq)).symm, fun hpq ↦ hpq ▸ specLe_refl p⟩
  · have hyx : SpecLe y x := specLe_iff_specializes.mpr hxy
    rw [h] at hyx
    exact hyx.symm

/-- Pointwise equivalence version of `TopologicalSpace.t1Space_iff_specLe_eq`. -/
theorem t1Space_iff_specLe_iff_eq : T1Space S ↔ ∀ p q : S, SpecLe p q ↔ p = q := by
  rw [t1Space_iff_specLe_eq]
  exact ⟨fun h p q ↦ by rw [h], fun h ↦ funext₂ fun p q ↦ propext (h p q)⟩

/-- In a $T_1$ space, $p \sqsubseteq q$ implies $p = q$. -/
theorem SpecLe.eq [T1Space S] {p q : S} (hpq : SpecLe p q) : p = q :=
  (t1Space_iff_specLe_iff_eq.mp ‹_› p q).mp hpq

/-- In a $T_1$ space, $p \sqsubseteq q$ holds if and only if $p = q$. -/
theorem specLe_iff_eq [T1Space S] {p q : S} : SpecLe p q ↔ p = q :=
  t1Space_iff_specLe_iff_eq.mp ‹_› p q

/-- The specialization saturation
$E^{\uparrow} = \{q \in S \mid \exists p \in E,\, p \sqsubseteq q\}$ of a subset $E \subseteq S$,
i.e. the upper set generated by $E$ in the specialization order. -/
def specSaturation (E : Set S) : Set S :=
  {q : S | ∃ p ∈ E, SpecLe p q}

/-- Definitional expansion of `TopologicalSpace.specSaturation`. -/
lemma specSaturation_def (E : Set S) : specSaturation E = {q : S | ∃ p ∈ E, SpecLe p q} :=
  rfl

/-- Membership in `TopologicalSpace.specSaturation`. -/
@[simp, grind =]
theorem mem_specSaturation_iff {E : Set S} {q : S} :
    q ∈ specSaturation E ↔ ∃ p ∈ E, SpecLe p q :=
  Iff.rfl

/-- Bridge identifying `TopologicalSpace.specSaturation` with Mathlib's neighborhood kernel
`nhdsKer`. -/
theorem specSaturation_eq_nhdsKer (E : Set S) : specSaturation E = nhdsKer E := by
  ext q
  simp only [mem_specSaturation_iff, specLe_iff_specializes, mem_nhdsKer_iff_specializes]

/-- Every set is contained in its specialization saturation ($E \subseteq E^{\uparrow}$). -/
theorem subset_specSaturation (E : Set S) : E ⊆ specSaturation E :=
  fun p hp ↦ ⟨p, hp, specLe_refl p⟩

/-- Monotonicity of `TopologicalSpace.specSaturation`. -/
theorem specSaturation_mono : Monotone (specSaturation : Set S → Set S) :=
  fun _ _ h _ ⟨p, hp, hpq⟩ ↦ ⟨p, h hp, hpq⟩

/-- Specialization saturation of the empty set is empty. -/
@[simp]
theorem specSaturation_empty : specSaturation (∅ : Set S) = ∅ := by
  rw [specSaturation_eq_nhdsKer, nhdsKer_empty]

/-- Specialization saturation of `Set.univ` is `Set.univ`. -/
@[simp]
theorem specSaturation_univ : specSaturation (Set.univ : Set S) = Set.univ := by
  rw [specSaturation_eq_nhdsKer, nhdsKer_univ]

/-- Specialization saturation is idempotent: $(E^{\uparrow})^{\uparrow} = E^{\uparrow}$. -/
@[simp]
theorem specSaturation_idempotent (E : Set S) :
    specSaturation (specSaturation E) = specSaturation E := by
  simp only [specSaturation_eq_nhdsKer, nhdsKer_nhdsKer]

/-- The lens closure $E^{\ell} = E^{\uparrow} \cap \overline{E}$ of a subset $E \subseteq S$. -/
def lensClosure (E : Set S) : Set S :=
  specSaturation E ∩ closure E

/-- Definitional expansion of `TopologicalSpace.lensClosure`. -/
lemma lensClosure_def (E : Set S) : lensClosure E = specSaturation E ∩ closure E :=
  rfl

/-- Membership in `TopologicalSpace.lensClosure`. -/
@[simp, grind =]
theorem mem_lensClosure_iff {E : Set S} {q : S} :
    q ∈ lensClosure E ↔ q ∈ specSaturation E ∧ q ∈ closure E :=
  Iff.rfl

/-- Explicit characterization of $q \in E^{\ell}$ via a specialization witness in $E$ together with
open-neighborhood intersection with $E$. -/
theorem mem_lensClosure_iff_specLe_and_forall_isOpen {E : Set S} {q : S} :
    q ∈ lensClosure E ↔
      (∃ p ∈ E, SpecLe p q) ∧ ∀ V : Set S, IsOpen V → q ∈ V → (E ∩ V).Nonempty := by
  rw [mem_lensClosure_iff, mem_specSaturation_iff, mem_closure_iff]
  refine and_congr_right' (forall_congr' fun V ↦ ?_)
  exact imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by rw [Set.inter_comm]

/-- Extensive property of lens closure ($E \subseteq E^{\ell}$). -/
theorem subset_lensClosure (E : Set S) : E ⊆ lensClosure E :=
  Set.subset_inter (subset_specSaturation E) subset_closure

/-- Monotonicity of `TopologicalSpace.lensClosure`. -/
theorem lensClosure_mono : Monotone (lensClosure : Set S → Set S) :=
  fun _ _ h ↦ Set.inter_subset_inter (specSaturation_mono h) (closure_mono h)

/-- Lens closure of the empty set is empty. -/
@[simp]
theorem lensClosure_empty : lensClosure (∅ : Set S) = ∅ := by
  simp [lensClosure_def]

/-- Lens closure of `Set.univ` is `Set.univ`. -/
@[simp]
theorem lensClosure_univ : lensClosure (Set.univ : Set S) = Set.univ := by
  simp [lensClosure_def]

/-- Idempotence of lens closure: $(E^{\ell})^{\ell} = E^{\ell}$. -/
@[simp]
theorem lensClosure_idempotent (E : Set S) : lensClosure (lensClosure E) = lensClosure E := by
  refine Set.Subset.antisymm ?_ (subset_lensClosure (lensClosure E))
  have hsat : specSaturation (lensClosure E) ⊆ specSaturation E :=
    (specSaturation_mono Set.inter_subset_left).trans (specSaturation_idempotent E).subset
  have hcl : closure (lensClosure E) ⊆ closure E :=
    (closure_mono Set.inter_subset_right).trans closure_closure.subset
  exact Set.inter_subset_inter hsat hcl

/-- A subset $E \subseteq S$ is a *lens* if it is fixed under lens closure ($E^{\ell} = E$). -/
def IsLens (E : Set S) : Prop :=
  lensClosure E = E

/-- Definitional expansion of `TopologicalSpace.IsLens`. -/
lemma isLens_def (E : Set S) : IsLens E = (lensClosure E = E) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsLens`. -/
@[simp, grind =]
theorem isLens_iff {E : Set S} : IsLens E ↔ lensClosure E = E :=
  Iff.rfl

/-- The lens closure $E^{\ell}$ of any set $E$ is a lens. -/
theorem isLens_lensClosure (E : Set S) : IsLens (lensClosure E) :=
  lensClosure_idempotent E

/-- Every lens is order-convex with respect to `TopologicalSpace.SpecLe`: if $p, r \in E$ and
$p \sqsubseteq q \sqsubseteq r$, then $q \in E$. -/
theorem IsLens.mem_of_specLe_of_specLe {E : Set S} (hE : IsLens E) {p q r : S}
    (hp : p ∈ E) (hr : r ∈ E) (hpq : SpecLe p q) (hqr : SpecLe q r) : q ∈ E := by
  rw [← isLens_iff.mp hE, mem_lensClosure_iff]
  refine ⟨⟨p, hp, hpq⟩, ?_⟩
  exact closure_mono (Set.singleton_subset_iff.mpr hr)
    (specLe_iff_mem_closure_singleton.mp hqr)

end SingleSpace

section ContinuousMaps

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- Dot-notation alias for `Continuous.specLe` on `TopologicalSpace.SpecLe`. -/
theorem SpecLe.map {p q : S} (hpq : SpecLe p q) {f : S → T} (hf : Continuous f) :
    SpecLe (f p) (f q) :=
  specLe_iff_specializes.mpr ((specLe_iff_specializes.mp hpq).map hf)

end ContinuousMaps

end TopologicalSpace

section OpenLemmas

variable {S : Type*} [TopologicalSpace S]

/-- Every open set is upward-closed under `TopologicalSpace.SpecLe`. -/
theorem IsOpen.mem_of_specLe {U : Set S} (hU : IsOpen U) {p q : S} (hp : p ∈ U)
    (hpq : TopologicalSpace.SpecLe p q) : q ∈ U :=
  TopologicalSpace.specLe_iff_forall_isOpen.mp hpq U hU hp

/-- Every open set equals its specialization saturation ($U^{\uparrow} = U$). -/
theorem IsOpen.specSaturation_eq {U : Set S} (hU : IsOpen U) :
    TopologicalSpace.specSaturation U = U := by
  rw [TopologicalSpace.specSaturation_eq_nhdsKer, hU.nhdsKer_eq]

end OpenLemmas

section ContinuousLemmas

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- Every continuous map preserves the specialization order `TopologicalSpace.SpecLe`. -/
theorem Continuous.specLe {f : S → T} (hf : Continuous f) {p q : S}
    (hpq : TopologicalSpace.SpecLe p q) : TopologicalSpace.SpecLe (f p) (f q) :=
  hpq.map hf

/-- Continuous maps carry specialization saturations into specialization saturations of images:
$f(E^{\uparrow}) \subseteq (f(E))^{\uparrow}$. -/
theorem Continuous.image_specSaturation_subset {f : S → T} (hf : Continuous f) (E : Set S) :
    f '' TopologicalSpace.specSaturation E ⊆ TopologicalSpace.specSaturation (f '' E) := by
  rintro _ ⟨q, ⟨p, hpE, hpq⟩, rfl⟩
  exact ⟨f p, ⟨p, hpE, rfl⟩, hpq.map hf⟩

/-- Continuous maps carry lens closures into lens closures of images:
$f(E^{\ell}) \subseteq (f(E))^{\ell}$. -/
theorem Continuous.image_lensClosure_subset {f : S → T} (hf : Continuous f) (E : Set S) :
    f '' TopologicalSpace.lensClosure E ⊆ TopologicalSpace.lensClosure (f '' E) := by
  rintro _ ⟨q, ⟨hqsat, hqcl⟩, rfl⟩
  exact ⟨Continuous.image_specSaturation_subset hf E ⟨q, hqsat, rfl⟩,
    image_closure_subset_closure_image hf ⟨q, hqcl, rfl⟩⟩

end ContinuousLemmas

end SpecializationAndLensClosure

end Papers.arxiv_2604_14031
