module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, "From Phase
   Semantics to Base-extension Semantics (and back)", arXiv:2606.13855 (v2),
   https://arxiv.org/abs/2606.13855v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13855.BaseToPhase
public import Papers.arxiv_2606_13855.PhaseToBase
public import Papers.arxiv_2606_13855.PhaseToBaseExamples

/-!
# Phase–Base Correspondence and Round-Trip Equivalences

This module formalizes Section 3.3 (*...and Back*) of Ekaterina Piotrovskaya,
*From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`), proved under
standard Lean axioms:

- **Phase model morphisms** (`PhaseModelMorphism`) preserving atom valuation, inclusion order, and
  tensor unit, together with validity preservation (`PhaseModelMorphism.preserves_validity`,
  `PhaseModelMorphism.preserves_one_mem`).
- **Phase–base–phase round-trip maps** `f_P : P → (P_\mathbb{B})_\mathbb{P}`
  (`PhaseModel.roundTripTo`, `PhaseModel.roundTripToMorphism`) and
  `g_P : (P_\mathbb{B})_\mathbb{P} → P` (`PhaseModel.roundTripFromSet`,
  `PhaseModel.roundTripFrom`, `PhaseModel.roundTripFromMorphism`), proving that
  `⋃_{L ∈ α} ⟦L⟧` already equals `⟦A^\flat⟧ = A^v` and hence needs no biorthogonal closure
  (`PhaseModel.roundTripFromSet_eq_evalBaseFormula`, `PhaseModel.isFact_roundTripFromSet`).
- **Phase model equivalence** (`PhaseModel.roundTripFrom_roundTripTo`,
  `PhaseModel.roundTripTo_roundTripFrom`, `PhaseModel.roundTrip_comp_eq_id`,
  `PhaseModel.roundTripEquiv`), showing `g_P ∘ f_P = id` and `f_P ∘ g_P = id`, as well as
  preservation of formula validity (`PhaseModel.isValid_toBase_toPhaseModel_iff`).
- **Valuation-image formulas and induced formula maps**: `Formula.AllAtoms`,
  `Base.mem_range_interpFormula_iff` characterizing `(Form_At)^\sigma`, and `Formula.mapOnAtoms`
  with its range, valuation-interpretation, and composition laws.
- **Base morphisms** (`BaseMorphism`) preserving valuation up to intersupport and empty-context
  support, together with the base–phase–base maps `f_B : B → (B_\mathbb{P})_\mathbb{B}`
  (`Base.roundTripToAtom`, `Base.roundTripToFormula`, `Base.roundTripToMorphism`) and
  `g_B : (B_\mathbb{P})_\mathbb{B} → B` (`Base.roundTripFromAtom`, `Base.roundTripFromFormula`,
  `Base.roundTripFromMorphism`).
- **Structural comparison lemmas** `(g_B(\psi))^* = \llbracket \psi \rrbracket`
  (`Base.starInterp_roundTripFromFormula`) and `\llbracket f_B(\phi) \rrbracket = \phi^*`
  (`Base.evalBaseFormula_roundTripToFormula`), yielding **base equivalence up to intersupport**
  (`Base.roundTripFrom_roundTripTo_intersupported`,
  `Base.roundTripTo_roundTripFrom_intersupported`, `Base.roundTrip_intersupported`).
- **Concrete intended-domain instantiations** on `natZeroOnePhaseModel`, `powersetBoolModel2`,
  `cslExampleBase`, and `baseToPhaseExampleBase`.

## Main declarations

- `Papers.arxiv_2606_13855.PhaseModelMorphism`,
  `Papers.arxiv_2606_13855.PhaseModelMorphism.preserves_validity`
- `Papers.arxiv_2606_13855.PhaseModel.roundTripTo`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripFromSet`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripFromSet_eq_evalBaseFormula`,
  `Papers.arxiv_2606_13855.PhaseModel.isFact_roundTripFromSet`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripFrom`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripToMorphism`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripFromMorphism`
- `Papers.arxiv_2606_13855.PhaseModel.roundTripFrom_roundTripTo`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripTo_roundTripFrom`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTrip_comp_eq_id`,
  `Papers.arxiv_2606_13855.PhaseModel.roundTripEquiv`
- `Papers.arxiv_2606_13855.Formula.AllAtoms`,
  `Papers.arxiv_2606_13855.Base.mem_range_interpFormula_iff`,
  `Papers.arxiv_2606_13855.Formula.mapOnAtoms`,
  `Papers.arxiv_2606_13855.Formula.mapOnAtoms_allAtoms`,
  `Papers.arxiv_2606_13855.Formula.mapOnAtoms_interpFormula`,
  `Papers.arxiv_2606_13855.Formula.mapOnAtoms_comp`
- `Papers.arxiv_2606_13855.BaseMorphism`,
  `Papers.arxiv_2606_13855.BaseMorphism.mapFormula`
- `Papers.arxiv_2606_13855.Base.roundTripToAtom`,
  `Papers.arxiv_2606_13855.Base.roundTripFromAtom`,
  `Papers.arxiv_2606_13855.Base.roundTripToFormula`,
  `Papers.arxiv_2606_13855.Base.roundTripFromFormula`,
  `Papers.arxiv_2606_13855.Base.starInterp_roundTripFromFormula`,
  `Papers.arxiv_2606_13855.Base.evalBaseFormula_roundTripToFormula`,
  `Papers.arxiv_2606_13855.Base.roundTripToMorphism`,
  `Papers.arxiv_2606_13855.Base.roundTripFromMorphism`
- `Papers.arxiv_2606_13855.Base.roundTripFrom_roundTripTo_intersupported`,
  `Papers.arxiv_2606_13855.Base.roundTripTo_roundTripFrom_intersupported`,
  `Papers.arxiv_2606_13855.Base.roundTrip_intersupported`

## Source correspondence

- `arxiv_main.tex`:
  - Definition 3.15 (Phase model morphism, lines 797–800): `PhaseModelMorphism`,
    `PhaseModelMorphism.preserves_validity`, `PhaseModelMorphism.preserves_one_mem`
  - Definition 3.17 (lines 806–810): `PhaseModel.roundTripTo`,
    `PhaseModel.roundTripTo_eq_starInterp`, `PhaseModel.roundTripFromSet`,
    `PhaseModel.roundTripFrom`
  - Remark 3.18 (lines 812–814): `PhaseModel.roundTripFromSet_eq_evalBaseFormula`,
    `PhaseModel.isFact_roundTripFromSet`, `PhaseModel.biorth_roundTripFromSet`
  - Verification that `f_P` and `g_P` are phase model morphisms (lines 816–820):
    `PhaseModel.roundTripToMorphism`, `PhaseModel.roundTripFromMorphism`
  - Theorem 3.19 (Phase model equivalence, lines 824–832): `PhaseModel.roundTripFrom_roundTripTo`,
    `PhaseModel.roundTripTo_roundTripFrom`, `PhaseModel.roundTrip_comp_eq_id`,
    `PhaseModel.roundTripEquiv`
  - Definition 3.20 (Base morphism, lines 836–838): `Formula.AllAtoms`,
    `Base.mem_range_interpFormula_iff`, `Formula.mapOnAtoms`, `BaseMorphism`,
    `BaseMorphism.mapFormula`
  - Definition 3.21 (lines 840–842): `Base.roundTripToAtom`,
    `Base.roundTripFromAtom`, `Base.roundTripToFormula`, `Base.roundTripFromFormula`
  - Lemma 3.22 (lines 846–865):
    `Base.starInterp_roundTripFromFormula`
  - Lemma 3.23 (lines 869–888):
    `Base.evalBaseFormula_roundTripToFormula`
  - Verification that `f_B` and `g_B` are base morphisms (lines 890–892):
    `Base.roundTripToMorphism`, `Base.roundTripFromMorphism`
  - Theorem 3.24 (Base equivalence up to intersupport, lines 896–904):
    `Base.roundTripFrom_roundTripTo_intersupported`,
    `Base.roundTripTo_roundTripFrom_intersupported`, `Base.roundTrip_intersupported`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13855

universe u v w

/-! ### Part 1: Phase Model Morphisms and Phase–Base–Phase Equivalence -/

/-- A *phase model morphism* `p : P → Q` is a map `D_M → Fact_N` preserving atom valuation,
inclusion order on definable facts, and the tensor unit `1`. -/
@[ext]
structure PhaseModelMorphism {At : Type u} {M : Type v} {N : Type w}
    [CommMonoid M] [CommMonoid N] (P : PhaseModel At M) (Q : PhaseModel At N) where
  /-- Underlying function `p : D_M → Fact_N`. -/
  toFun : P.DefinableFact → Q.toPhaseSpace.Fact
  /-- Preservation of the valuation: `p(v_M(a)) = v_N(a)` for all `a : At`. -/
  map_val : ∀ a : At, toFun (PhaseModel.DefinableFact.ofAtom P a) = Q.val a
  /-- Preservation of inclusion order: `X ⊆ Y → p(X) ⊆ p(Y)`. -/
  mono : ∀ {X Y : P.DefinableFact}, (X : Set M) ⊆ Y → (toFun X : Set N) ⊆ toFun Y
  /-- Preservation of the tensor unit: `p(1_M) = 1_N`. -/
  map_one : toFun (PhaseModel.DefinableFact.one P) = PhaseSpace.Fact.one Q.toPhaseSpace

namespace PhaseModelMorphism

variable {At : Type u} {M : Type v} {N : Type w} [CommMonoid M] [CommMonoid N]
variable {P : PhaseModel At M} {Q : PhaseModel At N}

/-- Phase model morphisms preserve validity in inclusion form:
`1_M ⊆ β` implies `1_N ⊆ p(β)`. -/
theorem preserves_validity (p : PhaseModelMorphism P Q) {β : P.DefinableFact}
    (hβ : (PhaseSpace.Fact.one P.toPhaseSpace : Set M) ⊆ (β : Set M)) :
    (PhaseSpace.Fact.one Q.toPhaseSpace : Set N) ⊆ (p.toFun β : Set N) := by
  rw [← p.map_one]
  exact p.mono hβ

/-- Phase model morphisms preserve monoid-identity membership:
`1_M ∈ β` implies `1_N ∈ p(β)`. -/
theorem preserves_one_mem (p : PhaseModelMorphism P Q) {β : P.DefinableFact}
    (hβ : (1 : M) ∈ β) : (1 : N) ∈ p.toFun β :=
  (Q.one_mem_fact_iff_one_le (p.toFun β)).mpr
    (p.preserves_validity ((P.one_mem_fact_iff_one_le β.1).mp hβ))

end PhaseModelMorphism

namespace PhaseModel

variable {At : Type u} {M : Type v} [CommMonoid M] (P : PhaseModel At M)

/-- Interpreting a formula `A : Formula At` in `(P_\mathbb{B})_\mathbb{P}` yields the support fact
of the atomic definable fact `A^v`. -/
theorem toBase_toPhaseModel_interp_eq_supportFact_ofFormula (A : Formula At) :
    P.toBase.toPhaseModel.interp A =
      P.toBase.supportFact (.atom (DefinableFact.ofFormula P A)) := by
  rw [P.toBase.toPhaseModel_interp_eq_supportFact A]
  exact (P.toBase.supportFact_eq_iff_intersupported _ _).mpr
    (by
      simpa only [P.evalBaseFormula_interpFormula A] using
        P.intersupported_toBase_evalBaseFormula (P.toBase.interpFormula A))

/-- Every atomic support fact `{Γ | Γ ⊩_{P_\mathbb{B}}^∅ m}` for `m ∈ D_M` is definable in
`(P_\mathbb{B})_\mathbb{P}`. -/
theorem supportFact_atom_mem_definableFacts (m : P.DefinableFact) :
    P.toBase.supportFact (.atom m) ∈ P.toBase.toPhaseModel.definableFacts := by
  rcases m.2 with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rw [P.toBase_toPhaseModel_interp_eq_supportFact_ofFormula A]
  have hm : DefinableFact.ofFormula P A = m := Subtype.ext hA
  rw [hm]

/-- The forward round-trip map `f_P : D_P → D_{(P_\mathbb{B})_\mathbb{P}}` sending a definable
fact `m ∈ D_P` to the support fact `{Γ | Γ ⊩_{P_\mathbb{B}}^∅ m}`. -/
@[expose]
def roundTripTo (m : P.DefinableFact) : P.toBase.toPhaseModel.DefinableFact :=
  ⟨P.toBase.supportFact (.atom m), P.supportFact_atom_mem_definableFacts m⟩

/-- Underlying fact of `P.roundTripTo m`. -/
@[simp, grind =]
theorem roundTripTo_val (m : P.DefinableFact) :
    (P.roundTripTo m).1 = P.toBase.supportFact (.atom m) :=
  rfl

/-- Coercion of `P.roundTripTo m` to a subset of `BasePhaseCarrier P.DefinableFact`. -/
@[simp, grind =]
theorem coe_roundTripTo (m : P.DefinableFact) :
    (P.roundTripTo m : Set (BasePhaseCarrier P.DefinableFact)) =
      P.toBase.supportSet (.atom m) :=
  rfl

/-- `f_P(m)` agrees with the star interpretation `m^*` in `P_\mathbb{B}`. -/
theorem roundTripTo_eq_starInterp (m : P.DefinableFact) :
    (P.roundTripTo m).1 = P.toBase.starInterp (.atom m) :=
  rfl

/-- `f_P` sends the interpretation of a formula `A` in `P` to its interpretation in
`(P_\mathbb{B})_\mathbb{P}`. -/
theorem roundTripTo_ofFormula (A : Formula At) :
    P.roundTripTo (DefinableFact.ofFormula P A) =
      DefinableFact.ofFormula P.toBase.toPhaseModel A :=
  Subtype.ext (P.toBase_toPhaseModel_interp_eq_supportFact_ofFormula A).symm

/-- Underlying subset `⋃_{L ∈ α} ⟦L⟧` of `M` associated to a definable fact `α` of
`(P_\mathbb{B})_\mathbb{P}` by the backward round-trip map `g_P`. -/
@[expose]
def roundTripFromSet (α : P.toBase.toPhaseModel.DefinableFact) : Set M :=
  ⋃ (L : Multiset P.DefinableFact)
    (_ : Multiplicative.ofAdd (L.map Formula.atom) ∈
      (α.1 : Set (BasePhaseCarrier P.DefinableFact))),
    (P.evalMultiset L : Set M)

/-- Definitional unfolding of `PhaseModel.roundTripFromSet`. -/
theorem roundTripFromSet_def (α : P.toBase.toPhaseModel.DefinableFact) :
    P.roundTripFromSet α =
      ⋃ (L : Multiset P.DefinableFact)
        (_ : Multiplicative.ofAdd (L.map Formula.atom) ∈
          (α.1 : Set (BasePhaseCarrier P.DefinableFact))),
        (P.evalMultiset L : Set M) :=
  rfl

/-- Membership characterization for `PhaseModel.roundTripFromSet`. -/
@[simp, grind =]
theorem mem_roundTripFromSet_iff (α : P.toBase.toPhaseModel.DefinableFact) (x : M) :
    x ∈ P.roundTripFromSet α ↔
      ∃ L : Multiset P.DefinableFact,
        Multiplicative.ofAdd (L.map Formula.atom) ∈
          (α.1 : Set (BasePhaseCarrier P.DefinableFact)) ∧
        x ∈ (P.evalMultiset L : Set M) := by
  simp only [roundTripFromSet, Set.mem_iUnion, exists_prop]

/-- If `α` equals the atomic support fact `{Γ | Γ ⊩_{P_\mathbb{B}}^∅ m}`, then
`⋃_{L ∈ α} ⟦L⟧ = m`. -/
theorem roundTripFromSet_eq_of_eq_supportFact_atom
    (α : P.toBase.toPhaseModel.DefinableFact) {m : P.DefinableFact}
    (hm : α.1 = P.toBase.supportFact (.atom m)) :
    P.roundTripFromSet α = (m : Set M) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_roundTripFromSet_iff] at hx
    rcases hx with ⟨L, hL, hxL⟩
    rw [hm] at hL
    have hL' : P.toBase.ContextSupports (L.map Formula.atom) 0 (.atom m) := by
      simpa only [toAdd_ofAdd] using
        (P.toBase.mem_supportFact_iff (.atom m) (Multiplicative.ofAdd (L.map Formula.atom))).mp hL
    have hsup : P.toBase.Supports L (.atom m) :=
      (P.toBase.supports_iff_contextSupports_atoms_empty L (.atom m)).mpr hL'
    have hder : P.toBase.Derives L m := (P.supports_toBase_atom_iff L m).mp hsup
    exact P.le_of_derives_toBase hder hxL
  · intro x hx
    rw [mem_roundTripFromSet_iff]
    refine ⟨{m}, ?_, ?_⟩
    · rw [hm]
      change Multiplicative.ofAdd (({m} : Multiset P.DefinableFact).map Formula.atom) ∈
        P.toBase.supportFact (.atom m)
      rw [Base.mem_supportFact_iff, toAdd_ofAdd, Multiset.map_singleton]
      exact P.toBase.contextSupports_self (.atom m)
    · simpa only [evalMultiset_singleton] using hx

/-- If `α = A^v` in `(P_\mathbb{B})_\mathbb{P}`, then `⋃_{L ∈ α} ⟦L⟧ = ⟦A^\flat⟧`. -/
theorem roundTripFromSet_eq_evalBaseFormula (α : P.toBase.toPhaseModel.DefinableFact)
    {A : Formula At} (hA : α.1 = P.toBase.toPhaseModel.interp A) :
    P.roundTripFromSet α = (P.evalBaseFormula (P.toBase.interpFormula A) : Set M) := by
  have hm :
      α.1 = P.toBase.supportFact (.atom (P.evalBaseFormula (P.toBase.interpFormula A))) := by
    rw [hA, P.toBase_toPhaseModel_interp_eq_supportFact_ofFormula A,
      P.evalBaseFormula_interpFormula A]
  exact P.roundTripFromSet_eq_of_eq_supportFact_atom α hm

/-- If `α = A^v` in `(P_\mathbb{B})_\mathbb{P}`, then `⋃_{L ∈ α} ⟦L⟧ = A^v` in `P`. -/
theorem roundTripFromSet_eq_interp (α : P.toBase.toPhaseModel.DefinableFact)
    {A : Formula At} (hA : α.1 = P.toBase.toPhaseModel.interp A) :
    P.roundTripFromSet α = (P.interp A : Set M) := by
  rw [P.roundTripFromSet_eq_evalBaseFormula α hA, P.evalBaseFormula_interpFormula A]
  rfl

/-- For every definable fact `α` of `(P_\mathbb{B})_\mathbb{P}`, the union `⋃_{L ∈ α} ⟦L⟧` is
already a fact of `P` without taking biorthogonal closure. -/
theorem isFact_roundTripFromSet (α : P.toBase.toPhaseModel.DefinableFact) :
    P.toPhaseSpace.IsFact (P.roundTripFromSet α) := by
  rcases α.2 with ⟨A, hA⟩
  rw [P.roundTripFromSet_eq_interp α hA.symm]
  exact (P.interp A).isFact

/-- Biorthogonal closure leaves `P.roundTripFromSet α` unchanged. -/
theorem biorth_roundTripFromSet (α : P.toBase.toPhaseModel.DefinableFact) :
    P.toPhaseSpace.biorth (P.roundTripFromSet α) = P.roundTripFromSet α :=
  P.isFact_roundTripFromSet α

/-- The backward round-trip map `g_P : D_{(P_\mathbb{B})_\mathbb{P}} → D_P` sending a definable
fact `α` to `⋃_{L ∈ α} ⟦L⟧`. -/
@[expose]
def roundTripFrom (α : P.toBase.toPhaseModel.DefinableFact) : P.DefinableFact :=
  ⟨⟨P.roundTripFromSet α, P.isFact_roundTripFromSet α⟩, by
    rcases α.2 with ⟨A, hA⟩
    refine ⟨A, SetLike.ext' ?_⟩
    exact (P.roundTripFromSet_eq_interp α hA.symm).symm⟩

/-- Underlying carrier of `P.roundTripFrom α` in `M`. -/
@[simp, grind =]
theorem coe_roundTripFrom (α : P.toBase.toPhaseModel.DefinableFact) :
    (P.roundTripFrom α : Set M) = P.roundTripFromSet α :=
  rfl

/-- `g_P` sends the interpretation of a formula `A` in `(P_\mathbb{B})_\mathbb{P}` back to its
interpretation in `P`. -/
theorem roundTripFrom_ofFormula (A : Formula At) :
    P.roundTripFrom (DefinableFact.ofFormula P.toBase.toPhaseModel A) =
      DefinableFact.ofFormula P A := by
  apply SetLike.ext'
  exact P.roundTripFromSet_eq_interp (DefinableFact.ofFormula P.toBase.toPhaseModel A) rfl

/-- The forward round-trip map `f_P` packaged as a
`PhaseModelMorphism P P.toBase.toPhaseModel`. -/
@[expose]
def roundTripToMorphism : PhaseModelMorphism P P.toBase.toPhaseModel where
  toFun m := (P.roundTripTo m).1
  map_val _ := rfl
  mono {X Y} hXY := by
    change (P.toBase.supportFact (.atom X) : Set (BasePhaseCarrier P.DefinableFact)) ⊆
      P.toBase.supportFact (.atom Y)
    rw [Base.supportFact_le_iff]
    have hder : P.toBase.Derives {X} Y := by
      rw [P.derives_toBase_iff_le, evalMultiset_singleton]
      exact hXY
    have hsup : P.toBase.Supports {X} (.atom Y) := (P.supports_toBase_atom_iff {X} Y).mpr hder
    simpa only [Multiset.map_singleton] using
      (P.toBase.supports_iff_contextSupports_atoms_empty {X} (.atom Y)).mp hsup
  map_one := by
    change P.toBase.supportFact (.atom (DefinableFact.one P)) =
      PhaseSpace.Fact.one P.toBase.toPhaseSpace
    have h1 : P.toBase.Intersupported .one (.atom (DefinableFact.one P)) :=
      P.intersupported_toBase_evalBaseFormula .one
    rw [← P.toBase.starInterp_one, P.toBase.starInterp_eq_supportFact .one]
    exact (P.toBase.supportFact_eq_iff_intersupported (.atom (DefinableFact.one P)) .one).mpr
      h1.symm

/-- Definitional action of `P.roundTripToMorphism`. -/
@[simp, grind =]
theorem roundTripToMorphism_toFun (m : P.DefinableFact) :
    P.roundTripToMorphism.toFun m = (P.roundTripTo m).1 :=
  rfl

/-- The backward round-trip map `g_P` packaged as a
`PhaseModelMorphism P.toBase.toPhaseModel P`. -/
@[expose]
def roundTripFromMorphism : PhaseModelMorphism P.toBase.toPhaseModel P where
  toFun α := (P.roundTripFrom α).1
  map_val a := by
    apply SetLike.ext'
    exact P.roundTripFromSet_eq_of_eq_supportFact_atom
      (DefinableFact.ofAtom P.toBase.toPhaseModel a) rfl
  mono {α β} hαβ x hx := by
    change x ∈ P.roundTripFromSet α at hx
    change x ∈ P.roundTripFromSet β
    rw [mem_roundTripFromSet_iff] at hx ⊢
    rcases hx with ⟨L, hL, hxL⟩
    exact ⟨L, hαβ hL, hxL⟩
  map_one := by
    apply SetLike.ext'
    have h1 : (DefinableFact.one P.toBase.toPhaseModel).1 =
        P.toBase.supportFact (.atom (DefinableFact.one P)) :=
      P.roundTripToMorphism.map_one.symm
    exact P.roundTripFromSet_eq_of_eq_supportFact_atom
      (DefinableFact.one P.toBase.toPhaseModel) h1

/-- Definitional action of `P.roundTripFromMorphism`. -/
@[simp, grind =]
theorem roundTripFromMorphism_toFun (α : P.toBase.toPhaseModel.DefinableFact) :
    P.roundTripFromMorphism.toFun α = (P.roundTripFrom α).1 :=
  rfl

/-- Left inverse law: `g_P(f_P(m)) = m` for every definable fact `m` of `P`. -/
theorem roundTripFrom_roundTripTo (m : P.DefinableFact) :
    P.roundTripFrom (P.roundTripTo m) = m := by
  apply SetLike.ext'
  exact P.roundTripFromSet_eq_of_eq_supportFact_atom (P.roundTripTo m) rfl

/-- Right inverse law: `f_P(g_P(α)) = α` for every definable fact `α` of
`(P_\mathbb{B})_\mathbb{P}`. -/
theorem roundTripTo_roundTripFrom (α : P.toBase.toPhaseModel.DefinableFact) :
    P.roundTripTo (P.roundTripFrom α) = α := by
  rcases α.2 with ⟨A, hA⟩
  have hα : α.1 = P.toBase.supportFact (.atom (DefinableFact.ofFormula P A)) := by
    rw [← hA, P.toBase_toPhaseModel_interp_eq_supportFact_ofFormula A]
  have hfrom : P.roundTripFrom α = DefinableFact.ofFormula P A := by
    apply SetLike.ext'
    exact P.roundTripFromSet_eq_of_eq_supportFact_atom α hα
  apply Subtype.ext
  rw [roundTripTo_val, hfrom, ← hα]

/-- Phase model equivalence: `g_P ∘ f_P = id` and `f_P ∘ g_P = id`. -/
theorem roundTrip_comp_eq_id :
    P.roundTripFrom ∘ P.roundTripTo = id ∧ P.roundTripTo ∘ P.roundTripFrom = id :=
  ⟨funext P.roundTripFrom_roundTripTo, funext P.roundTripTo_roundTripFrom⟩

/-- Explicit bijection between definable facts of `P` and of `(P_\mathbb{B})_\mathbb{P}`. -/
@[expose]
def roundTripEquiv : P.DefinableFact ≃ P.toBase.toPhaseModel.DefinableFact where
  toFun := P.roundTripTo
  invFun := P.roundTripFrom
  left_inv := P.roundTripFrom_roundTripTo
  right_inv := P.roundTripTo_roundTripFrom

/-- Formula validity is invariant under the phase–base–phase round trip:
`A` is valid in `(P_\mathbb{B})_\mathbb{P}` if and only if `A` is valid in `P`. -/
theorem isValid_toBase_toPhaseModel_iff (A : Formula At) :
    P.toBase.toPhaseModel.IsValid A ↔ P.IsValid A := by
  rw [P.toBase.toPhaseModel.isValid_iff_one_le, P.isValid_iff_one_le]
  constructor
  · intro h
    have h1 := P.roundTripFromMorphism.preserves_validity
      (β := DefinableFact.ofFormula P.toBase.toPhaseModel A) h
    rw [roundTripFromMorphism_toFun, roundTripFrom_ofFormula] at h1
    exact h1
  · intro h
    have h1 := P.roundTripToMorphism.preserves_validity
      (β := DefinableFact.ofFormula P A) h
    rw [roundTripToMorphism_toFun, roundTripTo_ofFormula] at h1
    exact h1

end PhaseModel

/-! ### Part 2: Base Morphisms and Base–Phase–Base Equivalence -/

namespace Formula

variable {Atom : Type v}

/-- Predicate stating that every atomic subformula of `φ` belongs to the subset `S ⊆ Atom`. -/
@[expose]
def AllAtoms (S : Set Atom) : Formula Atom → Prop
  | .atom p => p ∈ S
  | .perp φ => AllAtoms S φ
  | .tensor φ ψ => AllAtoms S φ ∧ AllAtoms S ψ
  | .one => True
  | .parr φ ψ => AllAtoms S φ ∧ AllAtoms S ψ
  | .bot => True
  | .oplus φ ψ => AllAtoms S φ ∧ AllAtoms S ψ
  | .zero => True
  | .withOp φ ψ => AllAtoms S φ ∧ AllAtoms S ψ
  | .top => True
  | .bang φ => AllAtoms S φ
  | .quest φ => AllAtoms S φ

@[simp, grind =]
theorem allAtoms_atom (S : Set Atom) (p : Atom) :
    (Formula.atom p).AllAtoms S ↔ p ∈ S := Iff.rfl

@[simp, grind =]
theorem allAtoms_perp (S : Set Atom) (φ : Formula Atom) :
    φ.perp.AllAtoms S ↔ φ.AllAtoms S := Iff.rfl

@[simp, grind =]
theorem allAtoms_tensor (S : Set Atom) (φ ψ : Formula Atom) :
    (φ.tensor ψ).AllAtoms S ↔ φ.AllAtoms S ∧ ψ.AllAtoms S := Iff.rfl

@[simp]
theorem allAtoms_one (S : Set Atom) : (Formula.one : Formula Atom).AllAtoms S := trivial

@[simp, grind =]
theorem allAtoms_parr (S : Set Atom) (φ ψ : Formula Atom) :
    (φ.parr ψ).AllAtoms S ↔ φ.AllAtoms S ∧ ψ.AllAtoms S := Iff.rfl

@[simp]
theorem allAtoms_bot (S : Set Atom) : (Formula.bot : Formula Atom).AllAtoms S := trivial

@[simp, grind =]
theorem allAtoms_oplus (S : Set Atom) (φ ψ : Formula Atom) :
    (φ.oplus ψ).AllAtoms S ↔ φ.AllAtoms S ∧ ψ.AllAtoms S := Iff.rfl

@[simp]
theorem allAtoms_zero (S : Set Atom) : (Formula.zero : Formula Atom).AllAtoms S := trivial

@[simp, grind =]
theorem allAtoms_withOp (S : Set Atom) (φ ψ : Formula Atom) :
    (φ.withOp ψ).AllAtoms S ↔ φ.AllAtoms S ∧ ψ.AllAtoms S := Iff.rfl

@[simp]
theorem allAtoms_top (S : Set Atom) : (Formula.top : Formula Atom).AllAtoms S := trivial

@[simp, grind =]
theorem allAtoms_bang (S : Set Atom) (φ : Formula Atom) :
    φ.bang.AllAtoms S ↔ φ.AllAtoms S := Iff.rfl

@[simp, grind =]
theorem allAtoms_quest (S : Set Atom) (φ : Formula Atom) :
    φ.quest.AllAtoms S ↔ φ.AllAtoms S := Iff.rfl

section MapOnAtoms

variable {Atom₁ : Type v} {Atom₂ : Type w} {S : Set Atom₁}

/-- Recursively apply a map `f : S → Atom₂` defined on atoms in `S` to any formula whose atoms all
lie in `S`. -/
@[expose]
def mapOnAtoms (f : S → Atom₂) : (φ : Formula Atom₁) → φ.AllAtoms S → Formula Atom₂
  | .atom p, h => .atom (f ⟨p, h⟩)
  | .perp φ, h => .perp (φ.mapOnAtoms f h)
  | .tensor φ ψ, h => .tensor (φ.mapOnAtoms f h.1) (ψ.mapOnAtoms f h.2)
  | .one, _ => .one
  | .parr φ ψ, h => .parr (φ.mapOnAtoms f h.1) (ψ.mapOnAtoms f h.2)
  | .bot, _ => .bot
  | .oplus φ ψ, h => .oplus (φ.mapOnAtoms f h.1) (ψ.mapOnAtoms f h.2)
  | .zero, _ => .zero
  | .withOp φ ψ, h => .withOp (φ.mapOnAtoms f h.1) (ψ.mapOnAtoms f h.2)
  | .top, _ => .top
  | .bang φ, h => .bang (φ.mapOnAtoms f h)
  | .quest φ, h => .quest (φ.mapOnAtoms f h)

@[simp, grind =]
theorem mapOnAtoms_atom (f : S → Atom₂) (p : Atom₁) (h : p ∈ S) :
    (Formula.atom p).mapOnAtoms f h = .atom (f ⟨p, h⟩) := rfl

@[simp, grind =]
theorem mapOnAtoms_perp (f : S → Atom₂) (φ : Formula Atom₁) (h : φ.AllAtoms S) :
    φ.perp.mapOnAtoms f h = (φ.mapOnAtoms f h).perp := rfl

@[simp, grind =]
theorem mapOnAtoms_tensor (f : S → Atom₂) (φ ψ : Formula Atom₁)
    (h : φ.AllAtoms S ∧ ψ.AllAtoms S) :
    (φ.tensor ψ).mapOnAtoms f h = (φ.mapOnAtoms f h.1).tensor (ψ.mapOnAtoms f h.2) := rfl

@[simp, grind =]
theorem mapOnAtoms_one (f : S → Atom₂) (h : (Formula.one : Formula Atom₁).AllAtoms S) :
    (Formula.one : Formula Atom₁).mapOnAtoms f h = .one := rfl

@[simp, grind =]
theorem mapOnAtoms_parr (f : S → Atom₂) (φ ψ : Formula Atom₁)
    (h : φ.AllAtoms S ∧ ψ.AllAtoms S) :
    (φ.parr ψ).mapOnAtoms f h = (φ.mapOnAtoms f h.1).parr (ψ.mapOnAtoms f h.2) := rfl

@[simp, grind =]
theorem mapOnAtoms_bot (f : S → Atom₂) (h : (Formula.bot : Formula Atom₁).AllAtoms S) :
    (Formula.bot : Formula Atom₁).mapOnAtoms f h = .bot := rfl

@[simp, grind =]
theorem mapOnAtoms_oplus (f : S → Atom₂) (φ ψ : Formula Atom₁)
    (h : φ.AllAtoms S ∧ ψ.AllAtoms S) :
    (φ.oplus ψ).mapOnAtoms f h = (φ.mapOnAtoms f h.1).oplus (ψ.mapOnAtoms f h.2) := rfl

@[simp, grind =]
theorem mapOnAtoms_zero (f : S → Atom₂) (h : (Formula.zero : Formula Atom₁).AllAtoms S) :
    (Formula.zero : Formula Atom₁).mapOnAtoms f h = .zero := rfl

@[simp, grind =]
theorem mapOnAtoms_withOp (f : S → Atom₂) (φ ψ : Formula Atom₁)
    (h : φ.AllAtoms S ∧ ψ.AllAtoms S) :
    (φ.withOp ψ).mapOnAtoms f h = (φ.mapOnAtoms f h.1).withOp (ψ.mapOnAtoms f h.2) := rfl

@[simp, grind =]
theorem mapOnAtoms_top (f : S → Atom₂) (h : (Formula.top : Formula Atom₁).AllAtoms S) :
    (Formula.top : Formula Atom₁).mapOnAtoms f h = .top := rfl

@[simp, grind =]
theorem mapOnAtoms_bang (f : S → Atom₂) (φ : Formula Atom₁) (h : φ.AllAtoms S) :
    φ.bang.mapOnAtoms f h = (φ.mapOnAtoms f h).bang := rfl

@[simp, grind =]
theorem mapOnAtoms_quest (f : S → Atom₂) (φ : Formula Atom₁) (h : φ.AllAtoms S) :
    φ.quest.mapOnAtoms f h = (φ.mapOnAtoms f h).quest := rfl

end MapOnAtoms

/-- If `f : S → Atom₂` lands in `T`, then `φ.mapOnAtoms f hφ` has all atoms in `T`. -/
theorem mapOnAtoms_allAtoms {Atom₁ : Type v} {Atom₂ : Type w} {S : Set Atom₁} {T : Set Atom₂}
    (f : S → Atom₂) (hf : ∀ x : S, f x ∈ T) :
    ∀ (φ : Formula Atom₁) (hφ : φ.AllAtoms S), (φ.mapOnAtoms f hφ).AllAtoms T
  | .atom p, h => hf ⟨p, h⟩
  | .perp φ, h => mapOnAtoms_allAtoms f hf φ h
  | .tensor φ ψ, h => ⟨mapOnAtoms_allAtoms f hf φ h.1, mapOnAtoms_allAtoms f hf ψ h.2⟩
  | .one, _ => trivial
  | .parr φ ψ, h => ⟨mapOnAtoms_allAtoms f hf φ h.1, mapOnAtoms_allAtoms f hf ψ h.2⟩
  | .bot, _ => trivial
  | .oplus φ ψ, h => ⟨mapOnAtoms_allAtoms f hf φ h.1, mapOnAtoms_allAtoms f hf ψ h.2⟩
  | .zero, _ => trivial
  | .withOp φ ψ, h => ⟨mapOnAtoms_allAtoms f hf φ h.1, mapOnAtoms_allAtoms f hf ψ h.2⟩
  | .top, _ => trivial
  | .bang φ, h => mapOnAtoms_allAtoms f hf φ h
  | .quest φ, h => mapOnAtoms_allAtoms f hf φ h

/-- Applying `mapOnAtoms` to an interpreted base formula `B.interpFormula A` agrees with renaming
`A` along `a ↦ f ⟨B.val a, a, rfl⟩`. -/
theorem mapOnAtoms_interpFormula {At : Type u} {Atom₁ : Type v} {Atom₂ : Type w}
    (B : Base At Atom₁) (f : Set.range B.val → Atom₂) (A : Formula At)
    (hA : (B.interpFormula A).AllAtoms (Set.range B.val)) :
    (B.interpFormula A).mapOnAtoms f hA = A.map (fun a ↦ f ⟨B.val a, a, rfl⟩) := by
  induction A with
  | atom a => rfl
  | perp α ih => exact congrArg Formula.perp (ih hA)
  | tensor α β ihα ihβ => exact congrArg₂ Formula.tensor (ihα hA.1) (ihβ hA.2)
  | one => rfl
  | parr α β ihα ihβ => exact congrArg₂ Formula.parr (ihα hA.1) (ihβ hA.2)
  | bot => rfl
  | oplus α β ihα ihβ => exact congrArg₂ Formula.oplus (ihα hA.1) (ihβ hA.2)
  | zero => rfl
  | withOp α β ihα ihβ => exact congrArg₂ Formula.withOp (ihα hA.1) (ihβ hA.2)
  | top => rfl
  | bang α ih => exact congrArg Formula.bang (ih hA)
  | quest α ih => exact congrArg Formula.quest (ih hA)

/-- Composition law for `Formula.mapOnAtoms`. -/
theorem mapOnAtoms_comp {Atom₁ : Type u} {Atom₂ : Type v} {Atom₃ : Type w}
    {S : Set Atom₁} {T : Set Atom₂}
    (f : S → Atom₂) (hf : ∀ x : S, f x ∈ T) (g : T → Atom₃)
    (φ : Formula Atom₁) (hφ : φ.AllAtoms S) :
    (φ.mapOnAtoms f hφ).mapOnAtoms g (mapOnAtoms_allAtoms f hf φ hφ) =
      φ.mapOnAtoms (fun x ↦ g ⟨f x, hf x⟩) hφ := by
  induction φ with
  | atom p => rfl
  | perp α ih => exact congrArg Formula.perp (ih hφ)
  | tensor α β ihα ihβ => exact congrArg₂ Formula.tensor (ihα hφ.1) (ihβ hφ.2)
  | one => rfl
  | parr α β ihα ihβ => exact congrArg₂ Formula.parr (ihα hφ.1) (ihβ hφ.2)
  | bot => rfl
  | oplus α β ihα ihβ => exact congrArg₂ Formula.oplus (ihα hφ.1) (ihβ hφ.2)
  | zero => rfl
  | withOp α β ihα ihβ => exact congrArg₂ Formula.withOp (ihα hφ.1) (ihβ hφ.2)
  | top => rfl
  | bang α ih => exact congrArg Formula.bang (ih hφ)
  | quest α ih => exact congrArg Formula.quest (ih hφ)

end Formula

namespace Base

variable {At : Type u} {Atom : Type v} (B : Base At Atom)

/-- Characterization of the valuation-image formula set `(Form_At)^\sigma`: a formula `φ` over `B`
lies in `Set.range B.interpFormula` if and only if all its atoms lie in `Set.range B.val`. -/
theorem mem_range_interpFormula_iff (φ : Formula Atom) :
    φ ∈ Set.range B.interpFormula ↔ φ.AllAtoms (Set.range B.val) := by
  constructor
  · rintro ⟨A, rfl⟩
    induction A with
    | atom a => exact ⟨a, rfl⟩
    | perp α ih => exact ih
    | tensor α β ihα ihβ => exact ⟨ihα, ihβ⟩
    | one => trivial
    | parr α β ihα ihβ => exact ⟨ihα, ihβ⟩
    | bot => trivial
    | oplus α β ihα ihβ => exact ⟨ihα, ihβ⟩
    | zero => trivial
    | withOp α β ihα ihβ => exact ⟨ihα, ihβ⟩
    | top => trivial
    | bang α ih => exact ih
    | quest α ih => exact ih
  · intro hφ
    induction φ with
    | atom p =>
      rcases hφ with ⟨a, rfl⟩
      exact ⟨.atom a, rfl⟩
    | perp α ih =>
      rcases ih hφ with ⟨A, rfl⟩
      exact ⟨A.perp, rfl⟩
    | tensor α β ihα ihβ =>
      rcases ihα hφ.1 with ⟨A, rfl⟩
      rcases ihβ hφ.2 with ⟨C, rfl⟩
      exact ⟨A.tensor C, rfl⟩
    | one => exact ⟨.one, rfl⟩
    | parr α β ihα ihβ =>
      rcases ihα hφ.1 with ⟨A, rfl⟩
      rcases ihβ hφ.2 with ⟨C, rfl⟩
      exact ⟨A.parr C, rfl⟩
    | bot => exact ⟨.bot, rfl⟩
    | oplus α β ihα ihβ =>
      rcases ihα hφ.1 with ⟨A, rfl⟩
      rcases ihβ hφ.2 with ⟨C, rfl⟩
      exact ⟨A.oplus C, rfl⟩
    | zero => exact ⟨.zero, rfl⟩
    | withOp α β ihα ihβ =>
      rcases ihα hφ.1 with ⟨A, rfl⟩
      rcases ihβ hφ.2 with ⟨C, rfl⟩
      exact ⟨A.withOp C, rfl⟩
    | top => exact ⟨.top, rfl⟩
    | bang α ih =>
      rcases ih hφ with ⟨A, rfl⟩
      exact ⟨A.bang, rfl⟩
    | quest α ih =>
      rcases ih hφ with ⟨A, rfl⟩
      exact ⟨A.quest, rfl⟩

end Base

/-- A *base morphism* `b : B → C` is a map `σ(At) → At_C` whose induced action on
`(Form_At)^\sigma` preserves atom valuation up to intersupport and empty-context support. -/
@[ext]
structure BaseMorphism {At : Type u} {AtomB : Type v} {AtomC : Type w}
    (B : Base At AtomB) (C : Base At AtomC) where
  /-- Underlying map `b : σ(At) → At_C` on atoms in the valuation image of `B`. -/
  toFun : Set.range B.val → AtomC
  /-- Preservation of the valuation up to intersupport: `b(σ(a)) ⊣⊢_C τ(a)`. -/
  map_val : ∀ a : At, C.Intersupported (.atom (toFun ⟨B.val a, a, rfl⟩)) (.atom (C.val a))
  /-- Preservation of empty-context support: `⊩_B^∅ φ → ⊩_C^∅ b(φ)`. -/
  map_supports : ∀ (φ : Formula AtomB) (hφ : φ.AllAtoms (Set.range B.val)),
    B.Supports 0 φ → C.Supports 0 (φ.mapOnAtoms toFun hφ)

namespace BaseMorphism

variable {At : Type u} {AtomB : Type v} {AtomC : Type w}
variable {B : Base At AtomB} {C : Base At AtomC}

/-- The inductively induced action of a base morphism `b : B → C` on formulas in
`(Form_At)^\sigma`. -/
@[expose]
def mapFormula (b : BaseMorphism B C) (φ : Formula AtomB)
    (hφ : φ.AllAtoms (Set.range B.val)) : Formula AtomC :=
  φ.mapOnAtoms b.toFun hφ

/-- Definitional unfolding of `BaseMorphism.mapFormula`. -/
theorem mapFormula_def (b : BaseMorphism B C) (φ : Formula AtomB)
    (hφ : φ.AllAtoms (Set.range B.val)) :
    b.mapFormula φ hφ = φ.mapOnAtoms b.toFun hφ :=
  rfl

end BaseMorphism

namespace Base

variable {At : Type u} {Atom : Type v} (B : Base At Atom)

/-- Forward atom map `f_B : σ(At) → D_{B_\mathbb{P}}` sending `p ∈ σ(At)` to its star
interpretation `p^* = {Γ | Γ ⊩_B^∅ p}`. -/
@[expose]
def roundTripToAtom (p : Set.range B.val) : B.toPhaseModel.DefinableFact :=
  ⟨B.starInterp (.atom p.1), by
    rcases p.2 with ⟨a, ha⟩
    refine ⟨.atom a, ?_⟩
    rw [← ha]
    rfl⟩

/-- Underlying fact of `B.roundTripToAtom p` is `p^*`. -/
@[simp, grind =]
theorem roundTripToAtom_val (p : Set.range B.val) :
    (B.roundTripToAtom p).1 = B.starInterp (.atom p.1) :=
  rfl

/-- `f_B` sends `B.val a` strictly to `B.toPhaseModel.toBase.val a`. -/
@[simp, grind =]
theorem roundTripToAtom_of_val (a : At) :
    B.roundTripToAtom ⟨B.val a, a, rfl⟩ = B.toPhaseModel.toBase.val a :=
  rfl

/-- Every image `f_B(p)` lies in the valuation image of `(B_\mathbb{P})_\mathbb{B}`. -/
theorem roundTripToAtom_mem_range (p : Set.range B.val) :
    B.roundTripToAtom p ∈ Set.range B.toPhaseModel.toBase.val := by
  rcases p.2 with ⟨a, ha⟩
  refine ⟨a, Subtype.ext ?_⟩
  change B.supportFact (.atom (B.val a)) = B.starInterp (.atom p.1)
  rw [ha]
  rfl

/-- Every atom `q` in the valuation image of `(B_\mathbb{P})_\mathbb{B}` admits an atom
`p ∈ σ(At)` with `p^* = ⟦q⟧`. -/
theorem exists_atom_starInterp_eq (q : Set.range B.toPhaseModel.toBase.val) :
    ∃ p : Atom, p ∈ Set.range B.val ∧ B.starInterp (.atom p) = q.1.1 := by
  rcases q.2 with ⟨a, ha⟩
  refine ⟨B.val a, ⟨a, rfl⟩, ?_⟩
  rw [← ha]
  rfl

/-- Backward atom map `g_B : (σ_\mathbb{P})_\mathbb{B}(At) → At_B` choosing for each
`q ∈ (σ_\mathbb{P})_\mathbb{B}(At)` an atom `p ∈ σ(At)` satisfying `p^* = ⟦q⟧`. -/
@[expose]
noncomputable def roundTripFromAtom (q : Set.range B.toPhaseModel.toBase.val) : Atom :=
  Classical.choose (B.exists_atom_starInterp_eq q)

/-- Every value `g_B(q)` lies in `σ(At)`. -/
theorem roundTripFromAtom_mem_range (q : Set.range B.toPhaseModel.toBase.val) :
    B.roundTripFromAtom q ∈ Set.range B.val :=
  (Classical.choose_spec (B.exists_atom_starInterp_eq q)).1

/-- Defining property of `g_B` on atoms: `(g_B(q))^* = ⟦q⟧`. -/
theorem starInterp_roundTripFromAtom (q : Set.range B.toPhaseModel.toBase.val) :
    B.starInterp (.atom (B.roundTripFromAtom q)) = q.1.1 :=
  (Classical.choose_spec (B.exists_atom_starInterp_eq q)).2

/-- Induced formula map `f_B : (Form_At)^\sigma → Form_{(B_\mathbb{P})_\mathbb{B}}`. -/
@[expose]
def roundTripToFormula (φ : Formula Atom) (hφ : φ.AllAtoms (Set.range B.val)) :
    Formula B.toPhaseModel.DefinableFact :=
  φ.mapOnAtoms B.roundTripToAtom hφ

/-- Definitional unfolding of `Base.roundTripToFormula`. -/
theorem roundTripToFormula_def (φ : Formula Atom) (hφ : φ.AllAtoms (Set.range B.val)) :
    B.roundTripToFormula φ hφ = φ.mapOnAtoms B.roundTripToAtom hφ :=
  rfl

/-- Induced formula map `g_B : (Form_At)^{(σ_\mathbb{P})_\mathbb{B}} → Form_B`. -/
@[expose]
noncomputable def roundTripFromFormula (ψ : Formula B.toPhaseModel.DefinableFact)
    (hψ : ψ.AllAtoms (Set.range B.toPhaseModel.toBase.val)) : Formula Atom :=
  ψ.mapOnAtoms B.roundTripFromAtom hψ

/-- Definitional unfolding of `Base.roundTripFromFormula`. -/
theorem roundTripFromFormula_def (ψ : Formula B.toPhaseModel.DefinableFact)
    (hψ : ψ.AllAtoms (Set.range B.toPhaseModel.toBase.val)) :
    B.roundTripFromFormula ψ hψ = ψ.mapOnAtoms B.roundTripFromAtom hψ :=
  rfl

/-- `f_B` sends formulas in `(Form_At)^\sigma` into `(Form_At)^{(σ_\mathbb{P})_\mathbb{B}}`. -/
theorem roundTripToFormula_allAtoms (φ : Formula Atom) (hφ : φ.AllAtoms (Set.range B.val)) :
    (B.roundTripToFormula φ hφ).AllAtoms (Set.range B.toPhaseModel.toBase.val) :=
  Formula.mapOnAtoms_allAtoms B.roundTripToAtom B.roundTripToAtom_mem_range φ hφ

/-- `g_B` sends formulas in `(Form_At)^{(σ_\mathbb{P})_\mathbb{B}}` into `(Form_At)^\sigma`. -/
theorem roundTripFromFormula_allAtoms (ψ : Formula B.toPhaseModel.DefinableFact)
    (hψ : ψ.AllAtoms (Set.range B.toPhaseModel.toBase.val)) :
    (B.roundTripFromFormula ψ hψ).AllAtoms (Set.range B.val) :=
  Formula.mapOnAtoms_allAtoms B.roundTripFromAtom B.roundTripFromAtom_mem_range ψ hψ

/-- Structural compatibility of `g_B`: for every formula
`ψ ∈ (Form_At)^{(σ_\mathbb{P})_\mathbb{B}}`, `(g_B(ψ))^* = ⟦ψ⟧`. -/
theorem starInterp_roundTripFromFormula (ψ : Formula B.toPhaseModel.DefinableFact)
    (hψ : ψ.AllAtoms (Set.range B.toPhaseModel.toBase.val)) :
    B.starInterp (B.roundTripFromFormula ψ hψ) = (B.toPhaseModel.evalBaseFormula ψ).1 := by
  induction ψ with
  | atom q => exact B.starInterp_roundTripFromAtom ⟨q, hψ⟩
  | perp α ih => exact congrArg PhaseSpace.Fact.perp (ih hψ)
  | tensor α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.tensor (ihα hψ.1) (ihβ hψ.2)
  | one => rfl
  | parr α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.parr (ihα hψ.1) (ihβ hψ.2)
  | bot => rfl
  | oplus α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.oplus (ihα hψ.1) (ihβ hψ.2)
  | zero => rfl
  | withOp α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.withOp (ihα hψ.1) (ihβ hψ.2)
  | top => rfl
  | bang α ih => exact congrArg PhaseSpace.Fact.bang (ih hψ)
  | quest α ih => exact congrArg PhaseSpace.Fact.quest (ih hψ)

/-- Structural compatibility of `f_B`: for every formula `φ ∈ (Form_At)^\sigma`,
`⟦f_B(φ)⟧ = φ^*`. -/
theorem evalBaseFormula_roundTripToFormula (φ : Formula Atom)
    (hφ : φ.AllAtoms (Set.range B.val)) :
    (B.toPhaseModel.evalBaseFormula (B.roundTripToFormula φ hφ)).1 = B.starInterp φ := by
  induction φ with
  | atom p => rfl
  | perp α ih => exact congrArg PhaseSpace.Fact.perp (ih hφ)
  | tensor α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.tensor (ihα hφ.1) (ihβ hφ.2)
  | one => rfl
  | parr α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.parr (ihα hφ.1) (ihβ hφ.2)
  | bot => rfl
  | oplus α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.oplus (ihα hφ.1) (ihβ hφ.2)
  | zero => rfl
  | withOp α β ihα ihβ => exact congrArg₂ PhaseSpace.Fact.withOp (ihα hφ.1) (ihβ hφ.2)
  | top => rfl
  | bang α ih => exact congrArg PhaseSpace.Fact.bang (ih hφ)
  | quest α ih => exact congrArg PhaseSpace.Fact.quest (ih hφ)

/-- The forward round-trip map `f_B` packaged as a `BaseMorphism B B.toPhaseModel.toBase`. -/
@[expose]
def roundTripToMorphism : BaseMorphism B B.toPhaseModel.toBase where
  toFun := B.roundTripToAtom
  map_val a :=
    Base.Intersupported.refl B.toPhaseModel.toBase (.atom (B.toPhaseModel.toBase.val a))
  map_supports φ hφ hsup := by
    have hmem : (1 : BasePhaseCarrier Atom) ∈ B.supportFact φ := by
      rw [mem_supportFact_iff, toAdd_one, contextSupports_zero_iff]
      exact hsup
    have heq :
        (B.toPhaseModel.evalBaseFormula (B.roundTripToFormula φ hφ)).1 = B.supportFact φ := by
      rw [B.evalBaseFormula_roundTripToFormula φ hφ, B.starInterp_eq_supportFact φ]
    have hmem' :
        (1 : BasePhaseCarrier Atom) ∈
          (B.toPhaseModel.evalBaseFormula (B.roundTripToFormula φ hφ)).1 := by
      rwa [heq]
    have hle :
        (B.toPhaseModel.evalMultiset 0 : Set (BasePhaseCarrier Atom)) ⊆
          (B.toPhaseModel.evalBaseFormula (B.roundTripToFormula φ hφ) :
            Set (BasePhaseCarrier Atom)) :=
      (B.toPhaseModel.one_mem_fact_iff_one_le _).mp hmem'
    have hder :
        B.toPhaseModel.toBase.Derives 0
          (B.toPhaseModel.evalBaseFormula (B.roundTripToFormula φ hφ)) :=
      B.toPhaseModel.derives_toBase_of_le hle
    have hsupAtom :
        B.toPhaseModel.toBase.Supports 0
          (.atom (B.toPhaseModel.evalBaseFormula (B.roundTripToFormula φ hφ))) :=
      (B.toPhaseModel.supports_toBase_atom_iff 0 _).mpr hder
    exact (B.toPhaseModel.supports_iff_supports_evalBaseFormula (B.roundTripToFormula φ hφ)
      B.toPhaseModel.toBase.isExtension_refl 0).mpr hsupAtom

/-- Definitional action of `B.roundTripToMorphism` on formulas. -/
theorem roundTripToMorphism_mapFormula (φ : Formula Atom) (hφ : φ.AllAtoms (Set.range B.val)) :
    B.roundTripToMorphism.mapFormula φ hφ = B.roundTripToFormula φ hφ :=
  rfl

/-- The backward round-trip map `g_B` packaged as a `BaseMorphism B.toPhaseModel.toBase B`. -/
@[expose]
noncomputable def roundTripFromMorphism : BaseMorphism B.toPhaseModel.toBase B where
  toFun := B.roundTripFromAtom
  map_val a := by
    rw [← B.supportFact_eq_iff_intersupported]
    change B.starInterp (.atom (B.roundTripFromAtom ⟨B.toPhaseModel.toBase.val a, a, rfl⟩)) =
      B.supportFact (.atom (B.val a))
    rw [B.starInterp_roundTripFromAtom ⟨B.toPhaseModel.toBase.val a, a, rfl⟩]
    rfl
  map_supports ψ hψ hsup := by
    have hsupAtom :
        B.toPhaseModel.toBase.Supports 0 (.atom (B.toPhaseModel.evalBaseFormula ψ)) :=
      (B.toPhaseModel.supports_iff_supports_evalBaseFormula ψ
        B.toPhaseModel.toBase.isExtension_refl 0).mp hsup
    have hder : B.toPhaseModel.toBase.Derives 0 (B.toPhaseModel.evalBaseFormula ψ) :=
      (B.toPhaseModel.supports_toBase_atom_iff 0 _).mp hsupAtom
    have hle :
        (PhaseSpace.Fact.one B.toPhaseModel.toPhaseSpace : Set (BasePhaseCarrier Atom)) ⊆
          ((B.toPhaseModel.evalBaseFormula ψ).1 : Set (BasePhaseCarrier Atom)) :=
      B.toPhaseModel.le_of_derives_toBase hder
    have hmem : (1 : BasePhaseCarrier Atom) ∈ (B.toPhaseModel.evalBaseFormula ψ).1 :=
      (B.toPhaseModel.one_mem_fact_iff_one_le _).mpr hle
    rw [← B.starInterp_roundTripFromFormula ψ hψ, B.starInterp_eq_supportFact] at hmem
    have hmem' : (1 : BasePhaseCarrier Atom) ∈ B.supportFact (B.roundTripFromFormula ψ hψ) := hmem
    rw [mem_supportFact_iff, toAdd_one, contextSupports_zero_iff] at hmem'
    exact hmem'

/-- Definitional action of `B.roundTripFromMorphism` on formulas. -/
theorem roundTripFromMorphism_mapFormula (ψ : Formula B.toPhaseModel.DefinableFact)
    (hψ : ψ.AllAtoms (Set.range B.toPhaseModel.toBase.val)) :
    B.roundTripFromMorphism.mapFormula ψ hψ = B.roundTripFromFormula ψ hψ :=
  rfl

/-- Left round-trip equivalence up to intersupport:
`g_B(f_B(φ)) ⊣⊢_B φ` for every `φ ∈ (Form_At)^\sigma`. -/
theorem roundTripFrom_roundTripTo_intersupported (φ : Formula Atom)
    (hφ : φ.AllAtoms (Set.range B.val)) :
    B.Intersupported
      (B.roundTripFromFormula (B.roundTripToFormula φ hφ) (B.roundTripToFormula_allAtoms φ hφ))
      φ := by
  rw [← B.supportFact_eq_iff_intersupported, ← B.starInterp_eq_supportFact,
    ← B.starInterp_eq_supportFact, B.starInterp_roundTripFromFormula,
    B.evalBaseFormula_roundTripToFormula]

/-- Right round-trip equivalence up to intersupport:
`f_B(g_B(ψ)) ⊣⊢_{(B_\mathbb{P})_\mathbb{B}} ψ` for every
`ψ ∈ (Form_At)^{(σ_\mathbb{P})_\mathbb{B}}`. -/
theorem roundTripTo_roundTripFrom_intersupported (ψ : Formula B.toPhaseModel.DefinableFact)
    (hψ : ψ.AllAtoms (Set.range B.toPhaseModel.toBase.val)) :
    B.toPhaseModel.toBase.Intersupported
      (B.roundTripToFormula (B.roundTripFromFormula ψ hψ) (B.roundTripFromFormula_allAtoms ψ hψ))
      ψ := by
  have heval :
      B.toPhaseModel.evalBaseFormula
          (B.roundTripToFormula (B.roundTripFromFormula ψ hψ)
            (B.roundTripFromFormula_allAtoms ψ hψ)) =
        B.toPhaseModel.evalBaseFormula ψ := by
    apply Subtype.ext
    rw [B.evalBaseFormula_roundTripToFormula, B.starInterp_roundTripFromFormula]
  have h1 :=
    B.toPhaseModel.intersupported_toBase_evalBaseFormula
      (B.roundTripToFormula (B.roundTripFromFormula ψ hψ) (B.roundTripFromFormula_allAtoms ψ hψ))
  have h2 := B.toPhaseModel.intersupported_toBase_evalBaseFormula ψ
  rw [heval] at h1
  exact h1.trans h2.symm

/-- Base equivalence up to intersupport: for every `φ ∈ Set.range B.interpFormula` and every
`ψ ∈ Set.range B.toPhaseModel.toBase.interpFormula`, `g_B(f_B(φ)) ⊣⊢_B φ` and
`f_B(g_B(ψ)) ⊣⊢_{(B_\mathbb{P})_\mathbb{B}} ψ`. -/
theorem roundTrip_intersupported :
    (∀ (φ : Formula Atom) (hφ : φ ∈ Set.range B.interpFormula),
      B.Intersupported
        (B.roundTripFromFormula
          (B.roundTripToFormula φ ((B.mem_range_interpFormula_iff φ).mp hφ))
          (B.roundTripToFormula_allAtoms φ ((B.mem_range_interpFormula_iff φ).mp hφ)))
        φ) ∧
    (∀ (ψ : Formula B.toPhaseModel.DefinableFact)
        (hψ : ψ ∈ Set.range B.toPhaseModel.toBase.interpFormula),
      B.toPhaseModel.toBase.Intersupported
        (B.roundTripToFormula
          (B.roundTripFromFormula ψ
            ((B.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ))
          (B.roundTripFromFormula_allAtoms ψ
            ((B.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ)))
        ψ) :=
  ⟨fun φ hφ ↦
      B.roundTripFrom_roundTripTo_intersupported φ ((B.mem_range_interpFormula_iff φ).mp hφ),
   fun ψ hψ ↦
      B.roundTripTo_roundTripFrom_intersupported ψ
        ((B.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ)⟩

/-- Empty-context support in `(B_\mathbb{P})_\mathbb{B}` of `f_B(φ)` coincides with empty-context
support of `φ` in `B`. -/
theorem supports_roundTripToFormula_iff (φ : Formula Atom) (hφ : φ.AllAtoms (Set.range B.val)) :
    B.toPhaseModel.toBase.Supports 0 (B.roundTripToFormula φ hφ) ↔ B.Supports 0 φ := by
  constructor
  · intro h
    have hback :=
      B.roundTripFromMorphism.map_supports (B.roundTripToFormula φ hφ)
        (B.roundTripToFormula_allAtoms φ hφ) h
    have hinter := B.roundTripFrom_roundTripTo_intersupported φ hφ
    exact ((B.intersupported_iff _ _).mp hinter B B.isExtension_refl 0).mp hback
  · exact B.roundTripToMorphism.map_supports φ hφ

end Base

/-! ### Part 3: Concrete Intended-Domain Non-Vacuity Instantiations -/

/-- Phase–base–phase round-trip identity instantiated on the additive natural-number phase model
`natZeroOnePhaseModel` over `At := Unit`. -/
theorem natZeroOne_roundTrip_comp_eq_id :
    let P := natZeroOnePhaseModel (fun (_ : Unit) ↦ PhaseSpace.Fact.one natZeroOnePhaseSpace)
    P.roundTripFrom ∘ P.roundTripTo = id ∧ P.roundTripTo ∘ P.roundTripFrom = id :=
  (natZeroOnePhaseModel
    (fun (_ : Unit) ↦ PhaseSpace.Fact.one natZeroOnePhaseSpace)).roundTrip_comp_eq_id

/-- Phase–base–phase round-trip identity instantiated on the powerset-intersection phase model
`powersetBoolModel2 Unit`. -/
theorem powersetBoolModel2_roundTrip_comp_eq_id :
    (powersetBoolModel2 Unit).roundTripFrom ∘ (powersetBoolModel2 Unit).roundTripTo = id ∧
      (powersetBoolModel2 Unit).roundTripTo ∘ (powersetBoolModel2 Unit).roundTripFrom = id :=
  (powersetBoolModel2 Unit).roundTrip_comp_eq_id

/-- Concrete definable-fact witness on `powersetBoolModel2 Unit`:
`g_P(f_P({∅, {a}})) = {∅, {a}}`. -/
theorem powersetBoolModel2_roundTrip_factA :
    (powersetBoolModel2 Unit).roundTripFrom
        ((powersetBoolModel2 Unit).roundTripTo (powersetBoolModel2FactA (At := Unit))) =
      powersetBoolModel2FactA (At := Unit) :=
  (powersetBoolModel2 Unit).roundTripFrom_roundTripTo (powersetBoolModel2FactA (At := Unit))

/-- Base–phase–base round-trip equivalence up to intersupport instantiated on `cslExampleBase`. -/
theorem cslExampleBase_roundTrip_intersupported :
    (∀ (φ : Formula CslAtom) (hφ : φ ∈ Set.range cslExampleBase.interpFormula),
      cslExampleBase.Intersupported
        (cslExampleBase.roundTripFromFormula
          (cslExampleBase.roundTripToFormula φ
            ((cslExampleBase.mem_range_interpFormula_iff φ).mp hφ))
          (cslExampleBase.roundTripToFormula_allAtoms φ
            ((cslExampleBase.mem_range_interpFormula_iff φ).mp hφ)))
        φ) ∧
    (∀ (ψ : Formula cslExampleBase.toPhaseModel.DefinableFact)
        (hψ : ψ ∈ Set.range cslExampleBase.toPhaseModel.toBase.interpFormula),
      cslExampleBase.toPhaseModel.toBase.Intersupported
        (cslExampleBase.roundTripToFormula
          (cslExampleBase.roundTripFromFormula ψ
            ((cslExampleBase.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ))
          (cslExampleBase.roundTripFromFormula_allAtoms ψ
            ((cslExampleBase.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ)))
        ψ) :=
  cslExampleBase.roundTrip_intersupported

/-- Concrete support preservation witness on `cslExampleBase`: since `⊢ s` in `cslExampleBase`,
`f_B(s)` is supported in `(cslExampleBase_\mathbb{P})_\mathbb{B}`. -/
theorem cslExampleBase_roundTripTo_supports_s :
    cslExampleBase.toPhaseModel.toBase.Supports 0
      (cslExampleBase.roundTripToFormula (.atom CslAtom.s) ⟨CslAtom.s, rfl⟩) :=
  cslExampleBase.roundTripToMorphism.map_supports (.atom CslAtom.s) ⟨CslAtom.s, rfl⟩
    derives_cslExample_s.supports

/-- Base–phase–base round-trip equivalence up to intersupport instantiated on
`baseToPhaseExampleBase`. -/
theorem baseToPhaseExampleBase_roundTrip_intersupported :
    (∀ (φ : Formula BaseToPhaseAtom)
        (hφ : φ ∈ Set.range baseToPhaseExampleBase.interpFormula),
      baseToPhaseExampleBase.Intersupported
        (baseToPhaseExampleBase.roundTripFromFormula
          (baseToPhaseExampleBase.roundTripToFormula φ
            ((baseToPhaseExampleBase.mem_range_interpFormula_iff φ).mp hφ))
          (baseToPhaseExampleBase.roundTripToFormula_allAtoms φ
            ((baseToPhaseExampleBase.mem_range_interpFormula_iff φ).mp hφ)))
        φ) ∧
    (∀ (ψ : Formula baseToPhaseExampleBase.toPhaseModel.DefinableFact)
        (hψ : ψ ∈ Set.range baseToPhaseExampleBase.toPhaseModel.toBase.interpFormula),
      baseToPhaseExampleBase.toPhaseModel.toBase.Intersupported
        (baseToPhaseExampleBase.roundTripToFormula
          (baseToPhaseExampleBase.roundTripFromFormula ψ
            ((baseToPhaseExampleBase.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ))
          (baseToPhaseExampleBase.roundTripFromFormula_allAtoms ψ
            ((baseToPhaseExampleBase.toPhaseModel.toBase.mem_range_interpFormula_iff ψ).mp hψ)))
        ψ) :=
  baseToPhaseExampleBase.roundTrip_intersupported

/-- Concrete support preservation witness on `baseToPhaseExampleBase`: since `⊢ p` in
`baseToPhaseExampleBase`, `f_B(p)` is supported in
`(baseToPhaseExampleBase_\mathbb{P})_\mathbb{B}`. -/
theorem baseToPhaseExampleBase_roundTripTo_supports_p :
    baseToPhaseExampleBase.toPhaseModel.toBase.Supports 0
      (baseToPhaseExampleBase.roundTripToFormula (.atom BaseToPhaseAtom.p)
        ⟨BaseToPhaseAtom.p, rfl⟩) :=
  baseToPhaseExampleBase.roundTripToMorphism.map_supports (.atom BaseToPhaseAtom.p)
    ⟨BaseToPhaseAtom.p, rfl⟩ derives_baseToPhaseExample_zero_p.supports

end Papers.arxiv_2606_13855
