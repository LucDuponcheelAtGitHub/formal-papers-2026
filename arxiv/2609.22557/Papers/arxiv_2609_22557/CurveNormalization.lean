module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.RationalPoint.Count
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import PaperLib.AlgebraicGeometry.Normalization.Absolute
import PaperLib.AlgebraicGeometry.Normalization.Relative
import PaperLib.AlgebraicGeometry.RationalPoint.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.Topology.KrullDimension.Basic

/-!
# Curve Normalization, Local Subrings, Singularity Degree, and Rational Points

This module formalizes the foundational Section 2.1 machinery of Hilario, Salomão, and Martins
(arXiv:2609.22557v3): the finite regular normalization of an integral proper curve, local subrings
and their integral closures, branches lying over a codimension-one point, singularity degree,
geometric and arithmetic genus, and rational-point counting.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

universe u


section Normalization

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The normalization of an integral proper curve over a field is finite over the curve. -/
theorem isFinite_curveNormalization [X.IsCurveOver k] :
    IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization := by
  rw [TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_iff]
  intro U hU _
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp
    (Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE (X ↘ Spec (.of k)) hU)
  exact (TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType (R := k) Γ(X, U)).isJapanese.isN1

/-- The normalization of an integral scheme `X` in its function field. -/
def curveNormalization (X : Scheme.{u}) [IsIntegral X] : Scheme.{u} :=
  (X.fromSpecStalk (genericPoint X)).normalization

theorem curveNormalization_def (X : Scheme.{u}) [IsIntegral X] :
    curveNormalization X = (X.fromSpecStalk (genericPoint X)).normalization := by rfl

/-- The canonical morphism from the normalization of an integral scheme `X` to `X`. -/
def curveNormalizationHom (X : Scheme.{u}) [IsIntegral X] : curveNormalization X ⟶ X :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

/-- Canonical isomorphism identifying `curveNormalization X` with
`(X.fromSpecStalk (genericPoint X)).normalization`. -/
def curveNormalizationIso (X : Scheme.{u}) [IsIntegral X] :
    curveNormalization X ≅ (X.fromSpecStalk (genericPoint X)).normalization := Iso.refl _

@[simp]
theorem curveNormalizationIso_hom_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    (curveNormalizationIso X).hom ≫ (X.fromSpecStalk (genericPoint X)).fromNormalization =
      curveNormalizationHom X := Category.id_comp _

instance instCurveNormalizationOver [IsIntegral X] :
    (curveNormalization X).Over (Spec (.of k)) where
  hom := curveNormalizationHom X ≫ (X ↘ Spec (.of k))

theorem curveNormalization_over_def [IsIntegral X] :
    (curveNormalization X ↘ Spec (.of k)) = curveNormalizationHom X ≫ (X ↘ Spec (.of k)) := by
  rfl

instance instCurveNormalizationHomIsOver [IsIntegral X] :
    (curveNormalizationHom X).IsOver (Spec (.of k)) where comp_over := rfl

instance instIsIntegralCurveNormalization [IsIntegral X] : IsIntegral (curveNormalization X) :=
  Scheme.isIntegral_normalization X

instance instIsNormalSchemeCurveNormalization [IsIntegral X] :
    IsNormalScheme (curveNormalization X) := Scheme.isNormalScheme_normalization X

instance instIsDominantCurveNormalizationHom [IsIntegral X] :
    IsDominant (curveNormalizationHom X) := Scheme.isDominant_fromNormalization X

instance instSurjectiveCurveNormalizationHom [IsIntegral X] :
    Surjective (curveNormalizationHom X) := Scheme.surjective_fromNormalization X

theorem isFinite_curveNormalizationHom [X.IsCurveOver k] : IsFinite (curveNormalizationHom X) :=
  isFinite_curveNormalization (k := k) (X := X)

theorem isRegular_curveNormalization [X.IsCurveOver k] : IsRegular (curveNormalization X) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    isFinite_curveNormalization (k := k) (X := X)
  exact TauCeti.AlgebraicGeometry.isRegular_normalization_fromSpecStalk_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le

theorem isDiscreteValuationRing_curveNormalization_stalk [X.IsCurveOver k]
    (y : CodimensionOnePoint (curveNormalization X)) :
    IsDiscreteValuationRing ((curveNormalization X).presheaf.stalk (y : curveNormalization X)) := by
  have : IsRegularLocalRing ((curveNormalization X).presheaf.stalk (y : curveNormalization X)) :=
    (isRegular_curveNormalization (k := k) (X := X)).isRegularLocalRing_stalk (y : _)
  exact CodimensionOnePoint.isDiscreteValuationRing_stalk y

/-- The induced map on function fields of `curveNormalizationHom X` is bijective. -/
theorem bijective_curveNormalizationHom_functionFieldMap [IsIntegral X] :
    Function.Bijective (curveNormalizationHom X).functionFieldMap := by
  let f : Spec X.functionField ⟶ curveNormalization X :=
    (X.fromSpecStalk (genericPoint X)).toNormalization
  have hf_dom : IsDominant f := Scheme.isDominant_toNormalization X
  have heq : (curveNormalizationHom X).functionFieldMap ≫ f.functionFieldMap =
      (X.fromSpecStalk (genericPoint X)).functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp]
    exact ((X.fromSpecStalk (genericPoint X)).eq_functionFieldMap_iff _).mpr
      ((f ≫ curveNormalizationHom X).SpecMap_functionFieldMap_fromSpecStalk.trans
        (congrArg (_ ≫ ·) (X.fromSpecStalk (genericPoint X)).toNormalization_fromNormalization))
  have : IsIso (X.fromSpecStalk (genericPoint X)).functionFieldMap := by
    let S := Spec X.functionField; let η := genericPoint S
    have htop : IsAffineOpen (⊤ : S.Opens) := AlgebraicGeometry.isAffineOpen_top S
    have : IsIso htop.fromSpec := (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, ⟨fun x ↦ by rw [← Set.mem_range, htop.range_fromSpec]; trivial⟩⟩
    have : IsIso (S.presheaf.germ ⊤ η trivial) := by
      have hfieldΓ : IsField Γ(S, ⊤) :=
        (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField _)
      let _ : Algebra Γ(S, ⊤) (S.presheaf.stalk η) := S.presheaf.algebra_section_stalk ⟨η, trivial⟩
      have _ : IsLocalization.AtPrime (S.presheaf.stalk η)
          (htop.primeIdealOf ⟨η, trivial⟩).asIdeal := htop.isLocalization_stalk ⟨η, trivial⟩
      have hne0 : ∀ x : Γ(S, ⊤), x ≠ 0 → algebraMap Γ(S, ⊤) (S.presheaf.stalk η) x ≠ 0 :=
        fun x hx0 h0 ↦ by
          obtain ⟨xi, hxi⟩ := hfieldΓ.mul_inv_cancel hx0
          have h1 : algebraMap Γ(S, ⊤) (S.presheaf.stalk η) (x * xi) = 0 := by
            rw [map_mul, h0, zero_mul]
          rw [hxi, map_one] at h1; exact one_ne_zero h1
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun _ _ hx ↦ by_contra fun hne ↦ hne0 _ (sub_ne_zero.mpr hne)
          (by rw [map_sub, sub_eq_zero]; exact hx), fun y ↦ ?_⟩
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (htop.primeIdealOf ⟨η,
        trivial⟩).asIdeal.primeCompl y
      have hs0 : s.1 ≠ 0 := fun h0 ↦ s.2 (h0 ▸ Ideal.zero_mem _)
      obtain ⟨sinv, hsinv⟩ := hfieldΓ.mul_inv_cancel hs0
      refine ⟨a * sinv, mul_right_cancel₀ (hne0 s.1 hs0) ?_⟩
      change algebraMap _ _ (a * sinv) * algebraMap _ _ s.1 = y * algebraMap _ _ s.1
      rw [← map_mul, mul_assoc, mul_comm sinv, hsinv, mul_one]; exact hs.symm
    have hsp : IsIso (Scheme.Spec.map (X.fromSpecStalk (genericPoint X)).functionFieldMap.op) := by
      change IsIso (Spec.map (X.fromSpecStalk (genericPoint X)).functionFieldMap)
      rw [show Spec.map (X.fromSpecStalk (genericPoint X)).functionFieldMap =
          S.fromSpecStalk η from (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
            (X.fromSpecStalk (genericPoint X)).SpecMap_functionFieldMap_fromSpecStalk,
        ← htop.fromSpecStalk_eq_fromSpecStalk (x := η) trivial]
      exact IsIso.comp_isIso
    have : IsIso (X.fromSpecStalk (genericPoint X)).functionFieldMap.op :=
      isIso_of_reflects_iso _ Scheme.Spec
    exact isIso_of_op _
  refine ⟨(curveNormalizationHom X).functionFieldMap.hom.injective, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (heq ▸ (ConcreteCategory.bijective_of_isIso _).2 :
    Function.Surjective ((curveNormalizationHom X).functionFieldMap ≫ f.functionFieldMap))
      (f.functionFieldMap y)
  exact ⟨x, f.functionFieldMap.hom.injective hx⟩

variable (k X) in
/-- Canonical `k`-algebra isomorphism between `(curveNormalization X).functionField` and
`X.functionField`. -/
def curveNormalizationFunctionFieldEquiv [IsIntegral X] :
    (curveNormalization X).functionField ≃ₐ[k] X.functionField :=
  (AlgEquiv.ofBijective ((curveNormalizationHom X).functionFieldAlgHom k) (by
    rw [show ⇑((curveNormalizationHom X).functionFieldAlgHom k) =
        ⇑(curveNormalizationHom X).functionFieldMap from
      funext (Scheme.Hom.functionFieldAlgHom_apply k (curveNormalizationHom X))]
    exact bijective_curveNormalizationHom_functionFieldMap (X := X))).symm

@[simp]
theorem curveNormalizationFunctionFieldEquiv_symm_apply [IsIntegral X] (z : X.functionField) :
    (curveNormalizationFunctionFieldEquiv k X).symm z =
      (curveNormalizationHom X).functionFieldMap z :=
  Scheme.Hom.functionFieldAlgHom_apply k (curveNormalizationHom X) z

@[simp]
theorem curveNormalizationFunctionFieldEquiv_functionFieldMap [IsIntegral X] (z : X.functionField) :
    curveNormalizationFunctionFieldEquiv k X ((curveNormalizationHom X).functionFieldMap z) =
      z := by
  rw [← curveNormalizationFunctionFieldEquiv_symm_apply (k := k)]
  exact (curveNormalizationFunctionFieldEquiv k X).apply_symm_apply z

/-- The normalization of an integral proper curve over `k` is again a curve over `k`. -/
instance instIsCurveOverCurveNormalization [X.IsCurveOver k] :
    (curveNormalization X).IsCurveOver k := by
  have : IsFinite (curveNormalizationHom X) := isFinite_curveNormalizationHom (k := k) (X := X)
  have hprop : IsProper (curveNormalization X ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem _ (curveNormalizationHom X) (X ↘ Spec (.of k)) inferInstance
      inferInstance
  refine Scheme.isCurveOver_iff.mpr ⟨inferInstance, hprop, ?_⟩
  rw [← TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff k]
  let e := (curveNormalizationFunctionFieldEquiv k X).symm
  let _ : Algebra X.functionField (curveNormalization X).functionField := e.toRingHom.toAlgebra
  have : IsScalarTower k X.functionField (curveNormalization X).functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  have : FiniteDimensional X.functionField (curveNormalization X).functionField :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) e.surjective
  exact (Scheme.IsCurveOver.isFunctionField (k := k) (X := X)).finite_extension

variable (k X) in
/-- Canonical bijection between codimension-one points of `curveNormalization X` and places of
`X.functionField / k`. -/
def normalizationEquivPlace [X.IsCurveOver k] :
    CodimensionOnePoint (curveNormalization X) ≃ Place k X.functionField := by
  have : (curveNormalization X).IsSeparated :=
    Scheme.IsSeparated.of_isSeparated (curveNormalization X ↘ Spec (.of k))
  have := isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X)
  exact (CodimensionOnePoint.equivPlace (k := k)
      (Scheme.IsCurveOver.valuativeCriterion_existence k (curveNormalization X))
      (Scheme.IsCurveOver.coheight_le_one (k := k))).trans
    (Place.mapEquiv (curveNormalizationFunctionFieldEquiv k X))

@[simp]
theorem normalizationEquivPlace_apply [X.IsCurveOver k]
    (p : CodimensionOnePoint (curveNormalization X)) :
    have : IsDiscreteValuationRing
        ((curveNormalization X).presheaf.stalk (p : curveNormalization X)) :=
      isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X) p
    normalizationEquivPlace k X p =
      ((curveNormalization X).toPlace (k := k) (p : curveNormalization X)).map
        (curveNormalizationFunctionFieldEquiv k X) := by
  intro _
  have : (curveNormalization X).IsSeparated :=
    Scheme.IsSeparated.of_isSeparated (curveNormalization X ↘ Spec (.of k))
  have := isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X)
  dsimp only [normalizationEquivPlace]
  rw [Equiv.trans_apply, CodimensionOnePoint.equivPlace_apply, Place.mapEquiv_apply]

/-- The degree of the place associated to `p` equals the residue degree of `p` on the
normalization. -/
theorem degree_normalizationEquivPlace [X.IsCurveOver k]
    (p : CodimensionOnePoint (curveNormalization X)) :
    (normalizationEquivPlace k X p).degree =
      (curveNormalization X ↘ Spec (.of k)).residueDegree (p : curveNormalization X) := by
  have := isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X) p
  rw [normalizationEquivPlace_apply, Place.degree_map, Scheme.toPlace_degree_eq_residueDegree]

end Normalization

section LocalSubringsAndBranches

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable (k X) in
/-- The local ring `𝒪_{X,Q}` of an integral scheme `X` at a codimension-one point `Q`, viewed as
a `k`-subalgebra of `X.functionField`. -/
def localSubring [IsIntegral X] (Q : CodimensionOnePoint X) : Subalgebra k X.functionField :=
  (IsScalarTower.toAlgHom k (X.presheaf.stalk (Q : X)) X.functionField).range

theorem localSubring_def [IsIntegral X] (Q : CodimensionOnePoint X) :
    localSubring k X Q =
      (IsScalarTower.toAlgHom k (X.presheaf.stalk (Q : X)) X.functionField).range := by rfl

@[simp]
theorem mem_localSubring_iff [IsIntegral X] (Q : CodimensionOnePoint X) (z : X.functionField) :
    z ∈ localSubring k X Q ↔
      ∃ a : X.presheaf.stalk (Q : X), algebraMap (X.presheaf.stalk (Q : X)) X.functionField a = z :=
        by
  rw [localSubring_def]; rfl

variable (k X) in
/-- Canonical `k`-algebra isomorphism between the stalk `𝒪_{X,Q}` and `localSubring k X Q`. -/
def stalkEquivLocalSubring [IsIntegral X] (Q : CodimensionOnePoint X) :
    X.presheaf.stalk (Q : X) ≃ₐ[k] localSubring k X Q :=
  AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (X.presheaf.stalk (Q : X)) X.functionField)
    (IsFractionRing.injective (X.presheaf.stalk (Q : X)) X.functionField)

@[simp]
theorem coe_stalkEquivLocalSubring [IsIntegral X] (Q : CodimensionOnePoint X)
    (a : X.presheaf.stalk (Q : X)) :
    (stalkEquivLocalSubring k X Q a : X.functionField) =
      algebraMap (X.presheaf.stalk (Q : X)) X.functionField a := by rfl

variable (k X) in
/-- The integral closure `𝒪̃_Q` of `localSubring k X Q` inside `X.functionField`. -/
def integralClosureLocal [IsIntegral X] (Q : CodimensionOnePoint X) :
    Subalgebra k X.functionField :=
  (integralClosure (localSubring k X Q) X.functionField).restrictScalars k

theorem integralClosureLocal_def [IsIntegral X] (Q : CodimensionOnePoint X) :
    integralClosureLocal k X Q =
      (integralClosure (localSubring k X Q) X.functionField).restrictScalars k := by rfl

@[simp]
theorem mem_integralClosureLocal_iff [IsIntegral X] (Q : CodimensionOnePoint X)
    (z : X.functionField) :
    z ∈ integralClosureLocal k X Q ↔ IsIntegral (localSubring k X Q) z := by
  rw [integralClosureLocal_def]; rfl

theorem localSubring_le_integralClosureLocal [IsIntegral X] (Q : CodimensionOnePoint X) :
    localSubring k X Q ≤ integralClosureLocal k X Q := fun z hz ↦
  (mem_integralClosureLocal_iff Q z).mpr (isIntegral_algebraMap (x := (⟨z,
    hz⟩ : localSubring k X Q)))

variable (k X) in
/-- The set of places of `X.functionField / k` corresponding to points of `curveNormalization X`
lying over `Q`. -/
def branches [X.IsCurveOver k] (Q : CodimensionOnePoint X) : Set (Place k X.functionField) :=
  (normalizationEquivPlace k X) ''
    {p : CodimensionOnePoint (curveNormalization X) |
      curveNormalizationHom X (p : curveNormalization X) = (Q : X)}

theorem branches_def [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    branches k X Q = (normalizationEquivPlace k X) ''
      {p : CodimensionOnePoint (curveNormalization X) |
        curveNormalizationHom X (p : curveNormalization X) = (Q : X)} := by rfl

theorem mem_branches_iff_exists_codimOne [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) :
    P ∈ branches k X Q ↔
      ∃ p : CodimensionOnePoint (curveNormalization X),
        curveNormalizationHom X (p : curveNormalization X) = (Q : X) ∧
          normalizationEquivPlace k X p = P := by rw [branches_def]; rfl

theorem mem_branches_iff_curveNormalizationHom_symm [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (P : Place k X.functionField) :
    P ∈ branches k X Q ↔
      curveNormalizationHom X ((normalizationEquivPlace k X).symm P : curveNormalization X) =
        (Q : X) := by
  rw [mem_branches_iff_exists_codimOne]
  exact ⟨fun ⟨p, hp, h⟩ ↦ h ▸ (Equiv.symm_apply_apply _ p).symm ▸ hp,
    fun h ↦ ⟨_, h, (normalizationEquivPlace k X).apply_symm_apply P⟩⟩

theorem coheight_curveNormalizationHom_eq_one [X.IsCurveOver k]
    (x : curveNormalization X) (hx : Order.coheight x = 1) :
    Order.coheight (curveNormalizationHom X x) = 1 := by
  rw [Scheme.coheight_eq_one_iff_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le]
  rw [Scheme.coheight_eq_one_iff_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := curveNormalization X) k).le] at hx
  exact fun hgen ↦ hx ((X.fromNormalization_eq_genericPoint_iff).mp hgen)

/-- A codimension-one point on a curve has finitely many branches. -/
theorem branches_finite [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    (branches k X Q).Finite := by
  rw [branches_def]
  have : IsFinite (curveNormalizationHom X) := isFinite_curveNormalizationHom (k := k) (X := X)
  exact ((Scheme.Hom.codimensionOneMap_finite_preimage_singleton (curveNormalizationHom X)
    (coheight_curveNormalizationHom_eq_one (k := k) (X := X)) Q).subset fun p hp ↦
    Subtype.ext ((Scheme.Hom.codimensionOneMap_apply _ _ _).trans hp)).image _

/-- Every codimension-one point on a curve has at least one branch. -/
theorem branches_nonempty [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    (branches k X Q).Nonempty := by
  rw [branches_def]
  have : IsFinite (curveNormalizationHom X) := isFinite_curveNormalizationHom (k := k) (X := X)
  obtain ⟨p, hp⟩ := Scheme.Hom.codimensionOneMap_surjective (curveNormalizationHom X)
    (coheight_curveNormalizationHom_eq_one (k := k) (X := X)) Q
  exact ⟨normalizationEquivPlace k X p, p,
    (Scheme.Hom.codimensionOneMap_apply _ _ _).symm.trans (congrArg Subtype.val hp), rfl⟩

/-- A place `P` of `X.functionField / k` is a branch at `Q` if and only if `P` dominates
`localSubring k X Q`. -/
theorem mem_branches_iff [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) :
    P ∈ branches k X Q ↔
      (localSubring k X Q : Set X.functionField) ⊆ (P.integers : Set X.functionField) ∧
        ∀ (z : X.functionField) (hz : z ∈ localSubring k X Q),
          P.valuation z < 1 ↔ ¬ IsUnit (⟨z, hz⟩ : localSubring k X Q) := by
  let eF := curveNormalizationFunctionFieldEquiv k X
  have hDVR := isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X)
  have hunit_equiv : ∀ {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂) (x : R₁),
      IsUnit (e x) ↔ IsUnit x := fun e x ↦
    ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩
  have hcongr_alg : ∀ {x y : X} (h : x = y) (a : X.presheaf.stalk y),
      algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.stalkCongr (.of_eq h.symm)).hom
        a) =
        algebraMap (X.presheaf.stalk y) X.functionField a := by rintro x _ rfl a; simp
  have hcongr_unit : ∀ {x y : X} (h : x = y) (a : X.presheaf.stalk y),
      IsUnit ((X.presheaf.stalkCongr (.of_eq h.symm)).hom a) ↔ IsUnit a := by rintro x _ rfl a; simp
  constructor
  · intro hP
    obtain ⟨p, hp, rfl⟩ := (mem_branches_iff_exists_codimOne Q P).mp hP
    have : IsDiscreteValuationRing ((curveNormalization X).presheaf.stalk (p : _)) := hDVR p
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := (mem_localSubring_iff Q z).mp hz
      rw [SetLike.mem_coe, normalizationEquivPlace_apply, Place.mem_integers_map_iff,
        curveNormalizationFunctionFieldEquiv_symm_apply, ← hcongr_alg hp a]
      exact Scheme.Hom.functionFieldMap_algebraMap_mem_toPlace_integers (k := k)
        (curveNormalizationHom X) (p : _) _
    · obtain ⟨a, ha_eq⟩ := (mem_localSubring_iff Q z).mp hz
      let a' := (X.presheaf.stalkCongr (.of_eq hp.symm)).hom a
      have hstalk : (curveNormalizationHom X).functionFieldMap z =
          algebraMap ((curveNormalization X).presheaf.stalk (p : _)) _
            ((curveNormalizationHom X).stalkMap (p : _) a') :=
        ha_eq ▸ (hcongr_alg hp a) ▸
          Scheme.Hom.functionFieldMap_algebraMap_stalk (curveNormalizationHom X) (p : _) a'
      rw [normalizationEquivPlace_apply, Place.valuation_map,
        curveNormalizationFunctionFieldEquiv_symm_apply, hstalk,
        ← (curveNormalization X).coe_stalkToPlaceIntegersAlgEquiv (k := k) (p : _),
        ← Place.mem_maximalIdeal_iff_valuation_lt_one, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff]
      refine not_congr ?_
      have h1 : IsUnit (((curveNormalization X).stalkToPlaceIntegersAlgEquiv (k := k) (p : _))
          ((curveNormalizationHom X).stalkMap (p : _) a')) ↔
          IsUnit ((curveNormalizationHom X).stalkMap (p : _) a') :=
        hunit_equiv ((curveNormalization X).stalkToPlaceIntegersAlgEquiv (k :=
          k) (p : _)).toRingEquiv _
      rw [h1, show IsUnit ((curveNormalizationHom X).stalkMap (p : _) a') ↔ IsUnit a' from
          ⟨isUnit_of_map_unit ((curveNormalizationHom X).stalkMap (p : _)).hom _,
            RingHom.isUnit_map ((curveNormalizationHom X).stalkMap (p : _)).hom⟩,
        hcongr_unit hp a, show (⟨z, hz⟩ : localSubring k X Q) = stalkEquivLocalSubring k X Q a from
          Subtype.ext ha_eq.symm]
      exact (hunit_equiv (stalkEquivLocalSubring k X Q).toRingEquiv a).symm
  · rintro ⟨hle, hdom⟩
    rw [mem_branches_iff_curveNormalizationHom_symm]
    set p := (normalizationEquivPlace k X).symm P
    have : IsDiscreteValuationRing ((curveNormalization X).presheaf.stalk (p : _)) := hDVR p
    have hplace : (curveNormalization X).toPlace (k := k) (p : _) = P.map eF.symm := by
      rw [← (normalizationEquivPlace k X).apply_symm_apply P, normalizationEquivPlace_apply,
        Place.map_symm_map]
    let incl : localSubring k X Q →+* P.integers :=
      { toFun := fun x ↦ ⟨x.1, hle x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let eMap : P.integers ≃+* ((curveNormalization X).toPlace (k := k) (p : _)).integers :=
      (Place.integersEquivMap eF.symm P).trans
        (RingEquiv.subringCongr (congrArg (fun q : Place k _ ↦ q.integers.toSubring) hplace.symm))
    let φ : X.presheaf.stalk (Q : X) →+* (curveNormalization X).presheaf.stalk (p : _) :=
      (((curveNormalization X).stalkToPlaceIntegersAlgEquiv (k := k)
        (p : _)).symm.toRingEquiv.toRingHom.comp eMap.toRingHom).comp
        (incl.comp (stalkEquivLocalSubring k X Q).toRingEquiv.toRingHom)
    have hφ_ff : ∀ a : X.presheaf.stalk (Q : X),
        algebraMap ((curveNormalization X).presheaf.stalk (p : _))
          (curveNormalization X).functionField (φ a) =
        (curveNormalizationHom X).functionFieldMap
          (algebraMap (X.presheaf.stalk (Q : X)) X.functionField a) := fun a ↦ by
      change algebraMap _ _ (((curveNormalization X).stalkToPlaceIntegersAlgEquiv (k := k)
        (p : _)).symm (eMap (incl (stalkEquivLocalSubring k X Q a)))) = _
      rw [← (curveNormalization X).coe_stalkToPlaceIntegersAlgEquiv (k := k) (p : _),
        AlgEquiv.apply_symm_apply]
      exact (Place.coe_integersEquivMap eF.symm P _).trans
        (curveNormalizationFunctionFieldEquiv_symm_apply _)
    have hφ_local : IsLocalHom φ := ⟨fun a ha ↦ by
      have h1 : IsUnit (eMap (incl (stalkEquivLocalSubring k X Q a))) := by
        simpa [φ] using (hunit_equiv ((curveNormalization X).stalkToPlaceIntegersAlgEquiv (k := k)
          (p : _)).toRingEquiv (φ a)).mpr ha
      have h3 : P.valuation (algebraMap (X.presheaf.stalk (Q : X)) X.functionField a) = 1 :=
        P.isUnit_iff_valuation_eq_one.mp ((hunit_equiv eMap _).mp h1)
      have hz : algebraMap (X.presheaf.stalk (Q : X)) X.functionField a ∈ localSubring k X Q := ⟨a,
        rfl⟩
      have h5 := not_not.mp ((hdom _ hz).not.mp (by rw [h3]; exact lt_irrefl 1))
      exact (hunit_equiv (stalkEquivLocalSubring k X Q).toRingEquiv a).mp
        ((Subtype.ext rfl : (⟨_, hz⟩ : localSubring k X Q) = stalkEquivLocalSubring k X Q a) ▸ h5)⟩
    have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
    let ι : Spec (curveNormalization X).functionField ⟶
        Spec ((curveNormalization X).presheaf.stalk (p : _)) :=
      Spec.map (CommRingCat.ofHom (algebraMap ((curveNormalization X).presheaf.stalk (p : _))
        (curveNormalization X).functionField))
    have : IsDominant ι := ⟨RingHom.denseRange_comap_of_injective _ (IsFractionRing.injective _ _)⟩
    have hg_eq : (curveNormalization X).fromSpecStalk (p : _) ≫ curveNormalizationHom X =
        Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (Q : X) := by
      refine ext_of_isDominant ι ?_
      have hg1 : ι ≫ (curveNormalization X).fromSpecStalk (p : _) =
          (curveNormalization X).fromSpecStalk (genericPoint (curveNormalization X)) :=
        (curveNormalization X).SpecMap_stalkSpecializes_fromSpecStalk
          (genericPoint_specializes (p : curveNormalization X))
      have hg2 : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk (Q : X))
        X.functionField)) ≫
          X.fromSpecStalk (Q : X) = X.fromSpecStalk (genericPoint X) :=
        X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes (Q : X))
      have hcomm : CommRingCat.ofHom (algebraMap (X.presheaf.stalk (Q : X)) X.functionField) ≫
          (curveNormalizationHom X).functionFieldMap =
          CommRingCat.ofHom φ ≫ CommRingCat.ofHom (algebraMap
            ((curveNormalization X).presheaf.stalk (p : _)) (curveNormalization X).functionField) :=
        CommRingCat.hom_ext (RingHom.ext fun a ↦ (hφ_ff a).symm)
      rw [← Category.assoc, hg1,
        ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk (curveNormalizationHom X),
        ← hg2, ← Category.assoc, ← Spec.map_comp, hcomm, Spec.map_comp, Category.assoc]; rfl
    let x₀ : Spec ((curveNormalization X).presheaf.stalk (p : _)) :=
      IsLocalRing.closedPoint ((curveNormalization X).presheaf.stalk (p : _))
    calc curveNormalizationHom X (p : _) =
          ((curveNormalization X).fromSpecStalk (p : _) ≫ curveNormalizationHom X) x₀ := by
            rw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint]
      _ = (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (Q : X)) x₀ :=
            congrArg (fun f : Spec ((curveNormalization X).presheaf.stalk (p : _)) ⟶ X ↦ f x₀) hg_eq
      _ = (Q : X) := by
            rw [Scheme.Hom.comp_apply, @Spec_closedPoint _ _ _ _ (CommRingCat.ofHom φ) hφ_local,
              Scheme.fromSpecStalk_closedPoint]

private theorem isClosed_singleton_codimOne [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsClosed ({(Q : X)} : Set X) :=
  TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (Scheme.IsCurveOver.coheight_le_one (k := k)) Q.2

private theorem stalk_props [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsNoetherianRing (X.presheaf.stalk (Q : X)) ∧ ringKrullDim (X.presheaf.stalk (Q : X)) = 1 ∧
      TauCeti.Ring.IsN1 (X.presheaf.stalk (Q : X)) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  obtain ⟨_, ⟨U, hU, rfl⟩, hQU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (Q : X)) isOpen_univ
  have : Nonempty U := ⟨⟨(Q : X), hQU⟩⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (Q : X)) :=
    (X.presheaf.germ U (Q : X) hQU).hom.toAlgebra
  let _ : IsLocalization.AtPrime (X.presheaf.stalk (Q : X))
      (hU.primeIdealOf ⟨(Q : X), hQU⟩).asIdeal := hU.isLocalization_stalk ⟨(Q : X), hQU⟩
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp
    (Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE (X ↘ Spec (.of k)) hU)
  have : TauCeti.Ring.IsN1 Γ(X, U) :=
    (TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType (R := k) Γ(X, U)).isJapanese.isN1
  exact ⟨IsLocalization.isNoetherianRing (hU.primeIdealOf ⟨(Q : X), hQU⟩).asIdeal.primeCompl _
      (IsLocallyNoetherian.component_noetherian ⟨U, show U ∈ X.affineOpens from hU⟩),
    (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed (X ↘ Spec (.of k))
      (isClosed_singleton_codimOne (k := k) Q)).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k),
    TauCeti.Ring.isN1_of_isLocalization (hU.primeIdealOf ⟨(Q : X), hQU⟩).asIdeal.primeCompl _⟩

theorem isFractionRing_localSubring [IsIntegral X] (Q : CodimensionOnePoint X) :
    IsFractionRing (localSubring k X Q) X.functionField := by
  refine ⟨fun s ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),
    fun z ↦ ?_, fun {a b} h ↦ ⟨1, by simpa using Subtype.ext h⟩⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (X.presheaf.stalk (Q : X))) z
  refine ⟨⟨stalkEquivLocalSubring k X Q a, ⟨stalkEquivLocalSubring k X Q s.1,
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ nonZeroDivisors.ne_zero s.2
      ((stalkEquivLocalSubring k X Q).injective (by simp at h0)))⟩⟩, ?_⟩
  simpa [coe_stalkEquivLocalSubring] using hs

/-- The integral closure `integralClosureLocal k X Q` is a finite module over
`localSubring k X Q`. -/
theorem finite_integralClosureLocal [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    Module.Finite (localSubring k X Q) (integralClosure (localSubring k X Q) X.functionField) := by
  have ⟨_, _, hN1_stalk⟩ := stalk_props (k := k) Q
  let e := stalkEquivLocalSubring k X Q
  let : Algebra (X.presheaf.stalk (Q : X)) (localSubring k X Q) := e.toRingHom.toAlgebra
  have : IsScalarTower (X.presheaf.stalk (Q : X)) (localSubring k X Q) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (coe_stalkEquivLocalSubring Q a).symm
  have := hN1_stalk.finite_integralClosure X.functionField
  have heq_ic : (integralClosure (X.presheaf.stalk (Q : X)) X.functionField : Set X.functionField) =
      (integralClosure (localSubring k X Q) X.functionField : Set X.functionField) := by
    ext z; simp only [SetLike.mem_coe, mem_integralClosure_iff]
    refine ⟨fun hz ↦ hz.tower_top, fun ⟨p, hp, hpe⟩ ↦ ⟨p.map e.symm.toRingHom, hp.map _, ?_⟩⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (X.presheaf.stalk (Q : X)) X.functionField).comp e.symm.toRingHom =
        algebraMap (localSubring k X Q) X.functionField := RingHom.ext fun c ↦ by
      change algebraMap (X.presheaf.stalk (Q : X)) X.functionField (e.symm c) = (c : _)
      rw [← coe_stalkEquivLocalSubring (k := k) Q, AlgEquiv.apply_symm_apply]
    exact (congrArg (fun φ ↦ Polynomial.eval₂ φ z p) hcomp).trans hpe
  let f : integralClosure (X.presheaf.stalk (Q : X)) X.functionField →ₗ[X.presheaf.stalk (Q : X)]
      integralClosure (localSubring k X Q) X.functionField :=
    { toFun := fun z ↦ ⟨z.1, (Set.ext_iff.mp heq_ic z.1).mp z.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite (X.presheaf.stalk (Q : X))
      (integralClosure (localSubring k X Q) X.functionField) :=
    Module.Finite.of_surjective f fun ⟨z, hz⟩ ↦ ⟨⟨z, (Set.ext_iff.mp heq_ic z).mpr hz⟩, rfl⟩
  exact Module.Finite.of_restrictScalars_finite (X.presheaf.stalk (Q : X)) _ _

private theorem isFractionRing_integralClosureLocal [IsIntegral X] (Q : CodimensionOnePoint X) :
    IsFractionRing (integralClosureLocal k X Q) X.functionField := by
  have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
  refine ⟨fun s ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),
    fun w ↦ ?_, fun {a b} h ↦ ⟨1, by simpa using Subtype.ext h⟩⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (localSubring k X Q)) w
  exact ⟨⟨⟨a.1, localSubring_le_integralClosureLocal Q a.2⟩,
    ⟨⟨s.1.1, localSubring_le_integralClosureLocal Q s.1.2⟩,
      mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ nonZeroDivisors.ne_zero s.2
        (Subtype.ext (congrArg (Subtype.val : integralClosureLocal k X Q → X.functionField) h0)))⟩⟩,
    hs⟩

private theorem isNoetherianRing_of_finite_algebra {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [Module.Finite R S] : IsNoetherianRing S := by
  have hmod : IsNoetherian R S := isNoetherian_of_isNoetherianRing_of_finite R S
  refine isNoetherianRing_iff.mpr ⟨fun I ↦ ?_⟩
  obtain ⟨t, ht⟩ := hmod.noetherian (I.restrictScalars R)
  refine ⟨t, le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · have h1 : x ∈ Submodule.span R (t : Set S) := Submodule.subset_span hx
    rw [ht] at h1; exact h1
  · have hx' : x ∈ I.restrictScalars R := hx
    rw [← ht] at hx'
    exact Submodule.span_subset_span R S (t : Set S) hx'

private theorem isDedekindDomain_integralClosure_of_finite {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing (integralClosure R K) K]
    [IsNoetherianRing R] [Module.Finite R (integralClosure R K)]
    (hdimLE_R : Ring.DimensionLEOne R) :
    IsDedekindDomain (integralClosure R K) := by
  have hnoeth_S : IsNoetherianRing (integralClosure R K) :=
    isNoetherianRing_of_finite_algebra (R := R)
  have hint : Algebra.IsIntegral R (integralClosure R K) := ⟨fun s ↦ by
    obtain ⟨q, hq_monic, hqs⟩ := s.2
    exact ⟨q, hq_monic, Subtype.ext (by simpa [Polynomial.eval₂_eq_sum_range] using hqs)⟩⟩
  have hdimLE_S : Ring.DimensionLEOne (integralClosure R K) := ⟨fun {p} hp0 _ ↦ by
    have hcomap_ne : p.comap (algebraMap R _) ≠ ⊥ := by
      have hne : ∃ s ∈ p, s ≠ 0 := by
        by_contra h; push Not at h
        exact hp0 (le_antisymm (fun s hs ↦ Ideal.mem_bot.mpr (h s hs)) bot_le)
      obtain ⟨s, hsp, hs0⟩ := hne; obtain ⟨q, hq_monic, hqs⟩ := hint.isIntegral s
      exact Ideal.comap_ne_bot_of_root_mem hs0 hsp hq_monic.ne_zero hqs
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hint.isIntegral p
      (hdimLE_R.maximalOfPrime hcomap_ne (Ideal.IsPrime.comap _))⟩
  exact (isDedekindDomain_iff (A := integralClosure R K) K).mpr
    ⟨inferInstance, hnoeth_S, hdimLE_S, fun {x} hx ↦ ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩⟩

/-- The integral closure `integralClosureLocal k X Q` is a Dedekind domain. -/
theorem isDedekindDomain_integralClosureLocal [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsDedekindDomain (integralClosureLocal k X Q) := by
  have ⟨_, hdim_stalk, _⟩ := stalk_props (k := k) Q
  have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
  have : IsFractionRing (integralClosure (localSubring k X Q) X.functionField) X.functionField :=
    isFractionRing_integralClosureLocal Q
  have : Module.Finite (localSubring k X Q)
      (integralClosure (localSubring k X Q) X.functionField) := finite_integralClosureLocal Q
  have : IsNoetherianRing (localSubring k X Q) :=
    isNoetherianRing_of_ringEquiv _ (stalkEquivLocalSubring k X Q).toRingEquiv
  have hdim : ringKrullDim (localSubring k X Q) = 1 :=
    (ringKrullDim_eq_of_ringEquiv (stalkEquivLocalSubring k X Q).toRingEquiv).symm.trans hdim_stalk
  have hdimLE_R : Ring.DimensionLEOne (localSubring k X Q) := ⟨fun {p} hp0 hp ↦
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp (Ring.krullDimLE_iff.mpr hdim.le) p hp0 hp⟩
  exact isDedekindDomain_integralClosure_of_finite (R := localSubring k X Q) hdimLE_R

/-- The integral closure `𝒪̃_Q` of `𝒪_{X,Q}` equals the intersection of the valuation rings of all
branches lying over `Q`. -/
theorem integralClosureLocal_eq_iInf_branches [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    (integralClosureLocal k X Q : Set X.functionField) =
      ⋂ P ∈ branches k X Q, (P.integers : Set X.functionField) := by
  ext z; simp only [SetLike.mem_coe, Set.mem_iInter]
  refine ⟨fun hz P hP ↦ P.mem_integers_of_isIntegral (R := localSubring k X Q)
    (fun r ↦ ((mem_branches_iff Q P).mp hP).1 r.2) ((mem_integralClosureLocal_iff Q z).mp hz),
    fun hz ↦ ?_⟩
  have ⟨_, hdim_stalk, _⟩ := stalk_props (k := k) Q
  have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
  set S := integralClosureLocal k X Q
  have : IsScalarTower k S X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ rfl
  have : IsDedekindDomain S := isDedekindDomain_integralClosureLocal Q
  have : IsFractionRing S X.functionField := isFractionRing_integralClosureLocal Q
  let I : Ideal S :=
    { carrier := {s : S | (s : X.functionField) * z ∈ S}, zero_mem' := by simp,
      add_mem' := fun {a b} ha hb ↦ by
        change ((a : X.functionField) + b) * z ∈ S; rw [add_mul]; exact S.add_mem ha hb,
      smul_mem' := fun {c a} ha ↦ by
        change ((c : X.functionField) * a) * z ∈ S; rw [mul_assoc]; exact S.mul_mem c.2 ha }
  suffices htop : I = ⊤ by simpa [I] using (htop.symm ▸ Submodule.mem_top : (1 : S) ∈ I)
  by_contra hne
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hne
  let inclRS : localSubring k X Q →+* S :=
    (Subalgebra.inclusion (localSubring_le_integralClosureLocal Q)).toRingHom
  have hintRS : inclRS.IsIntegral := fun s ↦ by
    obtain ⟨p, hp, hpe⟩ := (mem_integralClosureLocal_iff Q s.1).mp s.2
    exact ⟨p, hp, Subtype.ext (by simpa [Polynomial.eval₂_eq_sum_range, inclRS] using hpe)⟩
  have : IsLocalRing (localSubring k X Q) := IsLocalRing.of_surjective'
    (stalkEquivLocalSubring k X Q).toRingHom (stalkEquivLocalSubring k X Q).surjective
  have hcomap_eq : m.comap inclRS = IsLocalRing.maximalIdeal (localSubring k X Q) :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal inclRS hintRS m)
  have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
    have hmax_bot : IsLocalRing.maximalIdeal (localSubring k X Q) = ⊥ := by
      rw [← hcomap_eq, hbot]; ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext (congrArg (fun s : S ↦ (s : X.functionField)) h),
        fun h ↦ by subst h; simp⟩
    have hfield_loc : IsField (localSubring k X Q) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦
      by
      by_contra hnu
      have hxmem : x ∈ IsLocalRing.maximalIdeal (localSubring k X Q) :=
        (IsLocalRing.mem_maximalIdeal x).mpr fun hu ↦ hnu ⟨(hu.unit⁻¹ : _), hu.unit.mul_inv⟩
      rw [hmax_bot, Ideal.mem_bot] at hxmem; exact hx hxmem⟩
    have h0 := ringKrullDim_eq_zero_of_isField ((stalkEquivLocalSubring k X Q).toMulEquiv.isField
      hfield_loc)
    rw [hdim_stalk] at h0; exact one_ne_zero h0
  let p : IsDedekindDomain.HeightOneSpectrum S := ⟨m, hm_max.isPrime, hm_ne_bot⟩
  have hP_branch : Place.ofPrime k X.functionField p ∈ branches k X Q := by
    rw [mem_branches_iff]
    refine ⟨fun w hw ↦ Place.algebraMap_mem_integers_ofPrime k X.functionField p
      ⟨w, localSubring_le_integralClosureLocal Q hw⟩, fun w hw ↦ ?_⟩
    change (Place.ofPrime k X.functionField p).valuation
        (algebraMap S X.functionField ⟨w, localSubring_le_integralClosureLocal Q hw⟩) < 1 ↔ _
    rw [Place.valuation_ofPrime_algebraMap_lt_one_iff]
    change inclRS ⟨w, hw⟩ ∈ m ↔ _
    rw [← Ideal.mem_comap, hcomap_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have : IsLocalization.AtPrime (Place.ofPrime k X.functionField p).integers p.asIdeal := by
    have hloc (O : ValuationSubring X.functionField) [Algebra S O]
        [IsScalarTower S O X.functionField]
        (hO : O = (p.valuation X.functionField).valuationSubring) :
        IsLocalization.AtPrime O p.asIdeal := by
      subst O
      exact IsDedekindDomain.HeightOneSpectrum.isLocalization_valuationSubring
        (K := X.functionField) p
    exact hloc _ (by rw [Place.integers_def, Place.valuation_ofPrime])
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (R := S) p.asIdeal.primeCompl
    (⟨z, hz _ hP_branch⟩ : (Place.ofPrime k X.functionField p).integers)
  have hbz := congrArg Subtype.val hab
  have hcoe : ∀ x : S, ((algebraMap S (Place.ofPrime k X.functionField p).integers x : _) :
      X.functionField) = (x : X.functionField) :=
    fun x ↦ (IsScalarTower.algebraMap_apply S (Place.ofPrime k X.functionField p).integers _ x).symm
  rw [MulMemClass.coe_mul, hcoe, hcoe, mul_comm] at hbz
  exact b.2 (hIm (show (b.1 : X.functionField) * z ∈ S by rw [hbz]; exact a.2))

/-- An element of `k(X)` lies in `𝒪̃_Q` if and only if it is integral at every branch over `Q`. -/
theorem mem_integralClosureLocal_iff_forall_branches [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (z : X.functionField) :
    z ∈ integralClosureLocal k X Q ↔ ∀ P ∈ branches k X Q, z ∈ P.integers := by
  simpa using congrArg (fun s : Set X.functionField ↦ z ∈ s)
    (integralClosureLocal_eq_iInf_branches (k := k) Q)

private theorem isoCurveNormalization_proofs {Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsRegular Y] (ν : Y ⟶ X) [IsFinite ν] [IsDominant ν]
    (hbij : Function.Bijective ν.functionFieldMap) :
    QuasiCompact (Y.fromSpecStalk (genericPoint Y) ≫ ν) ∧
      QuasiSeparated (Y.fromSpecStalk (genericPoint Y) ≫ ν) ∧
      IsIso ((Y.fromSpecStalk (genericPoint Y) ≫ ν).normalizationDesc
        (Y.fromSpecStalk (genericPoint Y)) ν rfl) ∧
      IsIso (Scheme.Hom.normalizationMapSq (Y.fromSpecStalk (genericPoint Y) ≫ ν)
        (X.fromSpecStalk (genericPoint X)) (Spec.map ν.functionFieldMap) (𝟙 X)
        (by rw [Category.comp_id, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk])) := by
  have : QuasiCompact (Y.fromSpecStalk (genericPoint Y) ≫ ν) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : QuasiSeparated (Y.fromSpecStalk (genericPoint Y) ≫ ν) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsIso ν.functionFieldMap := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (Spec.map ν.functionFieldMap) := inferInstance
  exact ⟨inferInstance, inferInstance,
    isIso_normalizationDesc_fromSpecStalk_genericPoint
      (fun x ↦ (inferInstance : IsNormalScheme Y).isIntegrallyClosed_stalk x) ν,
    Scheme.Hom.isIso_normalizationMapSq _ _ _ _ _⟩

/-- Any regular integral scheme with a finite dominant birational morphism `ν : Y ⟶ X` is
canonically isomorphic to `curveNormalization X` over `X`. -/
def isoCurveNormalizationOfRegularFiniteBirational {Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsRegular Y] (ν : Y ⟶ X) [IsFinite ν] [IsDominant ν]
    (hbij : Function.Bijective ν.functionFieldMap) : Y ≅ curveNormalization X := by
  have ⟨_, _, _, _⟩ := isoCurveNormalization_proofs ν hbij
  exact (asIso ((Y.fromSpecStalk (genericPoint Y) ≫ ν).normalizationDesc
      (Y.fromSpecStalk (genericPoint Y)) ν rfl)).symm ≪≫
    asIso (Scheme.Hom.normalizationMapSq (Y.fromSpecStalk (genericPoint Y) ≫ ν)
      (X.fromSpecStalk (genericPoint X)) (Spec.map ν.functionFieldMap) (𝟙 X) _) ≪≫
    (curveNormalizationIso X).symm

@[simp]
theorem isoCurveNormalizationOfRegularFiniteBirational_hom_comp {Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsRegular Y] (ν : Y ⟶ X) [IsFinite ν] [IsDominant ν]
    (hbij : Function.Bijective ν.functionFieldMap) :
    (isoCurveNormalizationOfRegularFiniteBirational ν hbij).hom ≫ curveNormalizationHom X = ν := by
  have ⟨_, _, _, _⟩ := isoCurveNormalization_proofs ν hbij
  dsimp only [isoCurveNormalizationOfRegularFiniteBirational, Iso.trans_hom, Iso.symm_hom,
    asIso_inv, asIso_hom]
  rw [Category.assoc, Category.assoc,
    show (curveNormalizationIso X).inv ≫ curveNormalizationHom X =
      (X.fromSpecStalk (genericPoint X)).fromNormalization from Category.id_comp _,
    Scheme.Hom.normalizationMapSq_fromNormalization, Category.comp_id,
    ← Scheme.Hom.normalizationDesc_comp (f := Y.fromSpecStalk (genericPoint Y) ≫ ν)
      (f₁ := Y.fromSpecStalk (genericPoint Y)) (f₂ := ν) rfl, IsIso.inv_hom_id_assoc]

end LocalSubringsAndBranches

section RegularModels

variable {k : Type u} [Field k]

/-- Bijectivity of `f.functionFieldMap` transfers to the `k`-algebra map
`f.functionFieldAlgHom k`. -/
theorem bijective_functionFieldAlgHom {A B : Scheme.{u}} [A.Over (Spec (.of k))]
    [Scheme.Over B (Spec (.of k))] [IsIntegral A] [IsIntegral B] (f : A ⟶ B)
    [f.IsOver (Spec (.of k))] [IsDominant f] (hbij : Function.Bijective f.functionFieldMap) :
    Function.Bijective (f.functionFieldAlgHom k) := by
  rwa [show ⇑(f.functionFieldAlgHom k) = ⇑f.functionFieldMap from
    funext (Scheme.Hom.functionFieldAlgHom_apply k f)]

/-- For any regular finite birational model `ν : Y ⟶ X` over `Spec k`, the branches of `X` at `Q`
correspond bijectively to the codimension-one points of `Y` lying over `Q`. -/
def branchesEquivFiberOfRegularFiniteBirational {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [X.IsCurveOver k] [IsIntegral Y] [IsRegular Y] (ν : Y ⟶ X)
    [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsDominant ν]
    (hbij : Function.Bijective ν.functionFieldMap) (Q : CodimensionOnePoint X) :
    {p : CodimensionOnePoint Y | ν (p : Y) = (Q : X)} ≃ branches k X Q := by
  let e : Y ≅ curveNormalization X := isoCurveNormalizationOfRegularFiniteBirational ν hbij
  have he_comp : e.hom ≫ curveNormalizationHom X = ν :=
    isoCurveNormalizationOfRegularFiniteBirational_hom_comp ν hbij
  have : e.hom.IsOver (Spec (.of k)) :=
    ⟨by rw [curveNormalization_over_def, ← Category.assoc, he_comp, CategoryTheory.comp_over]⟩
  let eF : Y.functionField ≃ₐ[k] X.functionField :=
    (AlgEquiv.ofBijective (ν.functionFieldAlgHom k) (bijective_functionFieldAlgHom ν hbij)).symm
  have hcoh_hom : ∀ x : Y, Order.coheight x = 1 → Order.coheight (e.hom x) = 1 :=
    fun x hx ↦ (coheight_eq_of_isOpenImmersion e.hom).trans hx
  have hcoh_inv : ∀ y : curveNormalization X, Order.coheight y = 1 → Order.coheight (e.inv y) = 1 :=
    fun y hy ↦ (coheight_eq_of_isOpenImmersion e.inv).trans hy
  have hplace_eq : ∀ (p : CodimensionOnePoint Y),
      have : IsRegularLocalRing (Y.presheaf.stalk (p : Y)) :=
        (inferInstance : IsRegular Y).isRegularLocalRing_stalk (p : Y)
      have : IsDiscreteValuationRing (Y.presheaf.stalk (p : Y)) :=
        CodimensionOnePoint.isDiscreteValuationRing_stalk p
      (Y.toPlace (k := k) (p : Y)).map eF =
        normalizationEquivPlace k X ⟨e.hom (p : Y), hcoh_hom (p : Y) p.2⟩ := by
    intro p _ _
    have := isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X)
      ⟨e.hom (p : Y), hcoh_hom (p : Y) p.2⟩
    rw [normalizationEquivPlace_apply]; apply Place.ext; ext z
    rw [Place.valuation_map, Place.valuation_map, curveNormalizationFunctionFieldEquiv_symm_apply]
    have hff_comp : eF.symm z =
        e.hom.functionFieldMap ((curveNormalizationHom X).functionFieldMap z) := by
      have h' : (e.hom ≫ curveNormalizationHom X).functionFieldMap = ν.functionFieldMap :=
        (ν.eq_functionFieldMap_iff _).mpr (by rw [Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
          he_comp])
      exact (Scheme.Hom.functionFieldAlgHom_apply k ν z).trans
        (congrArg (fun φ ↦ φ z) (h'.symm.trans (Scheme.Hom.functionFieldMap_comp _ _)))
    rw [hff_comp]
    have he_ff_bij : Function.Bijective e.hom.functionFieldMap := by
      have hff_id : (e.hom ≫ e.inv).functionFieldMap = 𝟙 Y.functionField :=
        (((e.hom ≫ e.inv).eq_functionFieldMap_iff (𝟙 Y.functionField)).mpr
          (by rw [Spec.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id])).symm
      exact ⟨e.hom.functionFieldMap.hom.injective, fun w ↦ ⟨e.inv.functionFieldMap w,
        congrArg (fun φ ↦ φ w) ((Scheme.Hom.functionFieldMap_comp _ _).symm.trans hff_id)⟩⟩
    let eH : (curveNormalization X).functionField ≃ₐ[k] Y.functionField :=
      AlgEquiv.ofBijective (e.hom.functionFieldAlgHom k)
        (bijective_functionFieldAlgHom (A := Y) (B := curveNormalization X) e.hom he_ff_bij)
    have heH_apply : ∀ w, eH w = e.hom.functionFieldMap w :=
      fun w ↦ Scheme.Hom.functionFieldAlgHom_apply k e.hom w
    have heq_place : ((curveNormalization X).toPlace (k := k) (e.hom (p : Y))).map eH =
        Y.toPlace (k := k) (p : Y) := by
      apply Place.integers_injective; ext v
      rw [Place.mem_integers_map_iff, Scheme.mem_toPlace_integers_iff_exists_stalk,
        Scheme.mem_toPlace_integers_iff_exists_stalk]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨e.hom.stalkMap (p : Y) a, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
      · rw [← Scheme.Hom.functionFieldMap_algebraMap_stalk, ha,
        ← heH_apply]; exact eH.apply_symm_apply v
      · have : IsIso (e.hom.stalkMap (p : Y)) := inferInstance
        refine ⟨inv (e.hom.stalkMap (p : Y)) b, eH.injective ?_⟩
        rw [heH_apply, heH_apply, Scheme.Hom.functionFieldMap_algebraMap_stalk,
          IsIso.inv_hom_id_apply (C := CommRingCat), hb, ← heH_apply]
        exact (eH.apply_symm_apply v).symm
    rw [← heH_apply, ← heq_place, Place.valuation_map, AlgEquiv.symm_apply_apply]
  exact
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨have : IsRegularLocalRing (Y.presheaf.stalk (p : Y)) :=
            (inferInstance : IsRegular Y).isRegularLocalRing_stalk (p : Y)
          have : IsDiscreteValuationRing (Y.presheaf.stalk (p : Y)) :=
            CodimensionOnePoint.isDiscreteValuationRing_stalk p
          (Y.toPlace (k := k) (p : Y)).map eF, by
          rw [hplace_eq p, mem_branches_iff_exists_codimOne]
          exact ⟨⟨e.hom (p : Y), hcoh_hom (p : Y) p.2⟩, by
            simpa [← he_comp, Scheme.Hom.comp_apply] using hp, rfl⟩⟩
      invFun := fun ⟨P, hP⟩ ↦
        let q := (normalizationEquivPlace k X).symm P
        ⟨⟨e.inv (q : _), hcoh_inv (q : _) q.2⟩, by
          change ν (e.inv (q : _)) = (Q : X)
          rw [← he_comp, ← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]
          exact (mem_branches_iff_curveNormalizationHom_symm Q P).mp hP⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (Subtype.ext (by
        change e.inv ((normalizationEquivPlace k X).symm _ : _) = (p : Y)
        rw [hplace_eq p, Equiv.symm_apply_apply]
        change (e.hom ≫ e.inv) (p : Y) = (p : Y); rw [Iso.hom_inv_id]; rfl))
      right_inv := fun ⟨P, _⟩ ↦ Subtype.ext (by
        set q := (normalizationEquivPlace k X).symm P; dsimp only
        rw [hplace_eq ⟨e.inv (q : _), hcoh_inv (q : _) q.2⟩,
          show (⟨e.hom (e.inv (q : _)), hcoh_hom (e.inv (q : _)) (hcoh_inv (q : _) q.2)⟩ :
            CodimensionOnePoint (curveNormalization X)) = q from Subtype.ext (by
              change (e.inv ≫ e.hom) (q : _) = (q : _); rw [Iso.inv_hom_id]; rfl)]
        exact (normalizationEquivPlace k X).apply_symm_apply P) }

theorem branchesEquivFiberOfRegularFiniteBirational_apply {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [X.IsCurveOver k] [IsIntegral Y]
    [IsRegular Y] (ν : Y ⟶ X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsDominant ν]
    (hbij : Function.Bijective ν.functionFieldMap) (Q : CodimensionOnePoint X)
    (p : {p : CodimensionOnePoint Y | ν (p : Y) = (Q : X)}) :
    have : IsRegularLocalRing (Y.presheaf.stalk (p.1 : Y)) :=
      (inferInstance : IsRegular Y).isRegularLocalRing_stalk (p.1 : Y)
    have : IsDiscreteValuationRing (Y.presheaf.stalk (p.1 : Y)) :=
      CodimensionOnePoint.isDiscreteValuationRing_stalk p.1
    (branchesEquivFiberOfRegularFiniteBirational (k := k) ν hbij Q p : Place k X.functionField) =
      (Y.toPlace (k := k) (p.1 : Y)).map
        (AlgEquiv.ofBijective (ν.functionFieldAlgHom k)
          (bijective_functionFieldAlgHom ν hbij)).symm := by intro _ _; rfl

/-- Transfer of `localSubring k X Q` across any dominant morphism `ν : Y ⟶ X` over `Spec k`. -/
theorem mem_map_localSubring_iff_of_regularFiniteBirational {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [IsIntegral X] [IsIntegral Y]
    (ν : Y ⟶ X) [ν.IsOver (Spec (.of k))] [IsDominant ν] (Q : CodimensionOnePoint X)
    (z : X.functionField) :
    ν.functionFieldMap z ∈ (localSubring k X Q).map (ν.functionFieldAlgHom k) ↔
      z ∈ localSubring k X Q := by
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨z, hz, Scheme.Hom.functionFieldAlgHom_apply k ν z⟩⟩
  change ν.functionFieldAlgHom k w = ν.functionFieldMap z at hwz
  rw [Scheme.Hom.functionFieldAlgHom_apply] at hwz
  exact (ν.functionFieldMap.hom.injective hwz) ▸ hw

end RegularModels

section SingularityDegreeAndRationalPoints

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable (k X) in
/-- A codimension-one point `Q` on `X` is unibranch if there is a unique branch lying over `Q`. -/
def IsUnibranch [X.IsCurveOver k] (Q : CodimensionOnePoint X) : Prop :=
  (branches k X Q).Subsingleton ∧ (branches k X Q).Nonempty

theorem isUnibranch_def [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsUnibranch k X Q = ((branches k X Q).Subsingleton ∧ (branches k X Q).Nonempty) := by rfl

@[simp]
theorem isUnibranch_iff_existsUnique [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsUnibranch k X Q ↔ ∃! P : Place k X.functionField, P ∈ branches k X Q := by
  rw [isUnibranch_def]
  exact ⟨fun ⟨hs, ⟨P, hP⟩⟩ ↦ ⟨P, hP, fun _ h' ↦ hs h' hP⟩,
    fun ⟨P, hP, hu⟩ ↦ ⟨fun _ h₁ _ h₂ ↦ (hu _ h₁).trans (hu _ h₂).symm, ⟨P, hP⟩⟩⟩

variable (k X) in
/-- The singularity degree `δ_Q = dim_k (𝒪̃_Q / 𝒪_{X,Q})` at a codimension-one point `Q`. -/
def singularityDegree [IsIntegral X] (Q : CodimensionOnePoint X) : ℕ :=
  Module.finrank k ((integralClosureLocal k X Q).toSubmodule ⧸
    (localSubring k X Q).toSubmodule.comap (integralClosureLocal k X Q).toSubmodule.subtype)

theorem singularityDegree_def [IsIntegral X] (Q : CodimensionOnePoint X) :
    singularityDegree k X Q = Module.finrank k ((integralClosureLocal k X Q).toSubmodule ⧸
      (localSubring k X Q).toSubmodule.comap (integralClosureLocal k X Q).toSubmodule.subtype) := by
  rfl

private theorem exists_conductor_of_finite {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Module.Finite R (integralClosure R K)] :
    ∃ d : R, algebraMap R K d ≠ 0 ∧
      ∀ z : integralClosure R K, ∃ a : R, algebraMap R K a = algebraMap R K d * (z : K) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R (integralClosure R K)).fg_top
  have hden : ∀ g : integralClosure R K,
      ∃ b : R, algebraMap R K b ≠ 0 ∧ ∃ a : R, algebraMap R K a = algebraMap R K b * (g : K) :=
        fun g ↦ by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (g : K)
    exact ⟨b.1, fun h0 ↦ nonZeroDivisors.ne_zero b.2
      (IsFractionRing.injective R K (h0.trans (map_zero _).symm)), a, by
        simpa [mul_comm] using hab.symm⟩
  choose b hb0 hbg using hden; let d : R := ∏ g ∈ s, b g
  refine ⟨d, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun g _ ↦ hb0 g,
    fun z ↦ Submodule.span_induction (R := R) (s := (s : Set _))
      (p := fun (w : integralClosure R K) _ ↦ ∃ a : R, algebraMap R K a =
        algebraMap R K d * (w : K))
      (fun g hg ↦ let ⟨a, ha⟩ := hbg g
        ⟨(∏ x ∈ s.erase g, b x) * a, by
          rw [map_mul, ha, ← mul_assoc, ← map_mul, mul_comm _ (b g), Finset.mul_prod_erase s b hg]⟩)
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨ax, hax⟩ ⟨ay, hay⟩ ↦ ⟨ax + ay, by
        change algebraMap R K (ax + ay) = algebraMap R K d * (_ + _); rw [map_add, mul_add, hax,
          hay]⟩)
      (fun r x _ ⟨ax, hax⟩ ↦ ⟨r * ax, by
        rw [map_mul, show ((r • x : integralClosure R K) : K) = algebraMap R K r * (x : K) from
          Algebra.smul_def r (x : K), mul_left_comm, ← hax]⟩)
      (by rw [hs]; trivial)⟩

/-- There exists a nonzero element `d ∈ 𝒪_{X,Q}` conducting `𝒪̃_Q` into `𝒪_{X,Q}`. -/
theorem exists_conductor_localSubring [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    ∃ d ∈ localSubring k X Q, d ≠ 0 ∧
      ∀ z ∈ integralClosureLocal k X Q, d * z ∈ localSubring k X Q := by
  have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
  have : Module.Finite (localSubring k X Q) (integralClosure (localSubring k X Q) X.functionField)
    :=
    finite_integralClosureLocal (k := k) Q
  obtain ⟨d, hd0, hd⟩ := exists_conductor_of_finite (R := localSubring k X Q) (K := X.functionField)
  exact ⟨d.1, d.2, hd0, fun z hz ↦ let ⟨a, ha⟩ := hd ⟨z,
    (mem_integralClosureLocal_iff Q z).mp hz⟩; ha ▸ a.2⟩

private def placeOrdGeSubmodule {F : Type u} [Field F] [Algebra k F] (P : Place k F) (n : ℕ) :
    Submodule k P.integers where
  carrier := {x : P.integers | (x : F) = 0 ∨ (n : ℤ) ≤ P.ord (x : F)}
  zero_mem' := Or.inl rfl
  add_mem' := fun {a b} ha hb ↦ by
    by_cases h0 : ((a + b : P.integers) : F) = 0; · exact Or.inl h0
    right; rcases ha with ha0 | ha <;> rcases hb with hb0 | hb
    · exact (h0 (by simp [ha0, hb0])).elim
    · simpa [ha0] using hb
    · simpa [hb0] using ha
    · exact (le_min ha hb).trans (P.min_ord_le_ord_add h0)
  smul_mem' := fun c {a} ha ↦ by
    by_cases h0 : ((c • a : P.integers) : F) = 0; · exact Or.inl h0
    right; have hca : ((c • a : P.integers) : F) = algebraMap k F c * (a : F) := by
      rw [Algebra.smul_def, MulMemClass.coe_mul, P.coe_algebraMap_constants]
    rcases ha with ha0 | ha; · exact (h0 (by rw [hca, ha0, mul_zero])).elim
    rw [hca, P.ord_mul (fun h ↦ h0 (by rw [hca, h, zero_mul])) (fun h ↦ h0 (by rw [hca, h,
      mul_zero])),
      P.ord_algebraMap, zero_add]; exact ha

private theorem finiteDimensional_placeIntegers_quot_ord_ge {F : Type u} [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) :
    ∀ n : ℕ, Module.Finite k (P.integers ⧸ placeOrdGeSubmodule (k := k) P n) := by
  intro n; induction n with
  | zero =>
    have : Subsingleton (P.integers ⧸ placeOrdGeSubmodule (k := k) P 0) :=
      Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦
        Or.inr (by simpa using P.mem_integers_iff_ord_nonneg.mp x.2))
    infer_instance
  | succ n ih =>
    have hle : placeOrdGeSubmodule (k := k) P (n + 1) ≤ placeOrdGeSubmodule (k := k) P n := by
      rintro x (h0 | hn); exacts [Or.inl h0, Or.inr (le_trans (by omega) hn)]
    have : Module.Finite k P.ResidueField := P.finiteDimensional_residueField hF
    obtain ⟨t, ht0, htn⟩ := P.exists_ne_zero_ord_eq (n : ℤ)
    have hdiv : ∀ x : placeOrdGeSubmodule (k := k) P n, (x.1 : F) / t ∈ P.integers := fun x ↦ by
      rcases x.2 with h0 | hn; · simp [h0]
      rw [P.mem_integers_iff_ord_nonneg]; by_cases hx0 : (x.1 : F) = 0; · simp [hx0]
      rw [P.ord_div hx0 ht0, htn]; omega
    let ψ : placeOrdGeSubmodule (k := k) P n →ₗ[k] P.ResidueField :=
      { toFun := fun x ↦ IsLocalRing.residue P.integers ⟨(x.1 : F) / t, hdiv x⟩
        map_add' := fun x y ↦ by
          rw [← map_add]; congr 1; exact Subtype.ext (add_div (x.1 : F) (y.1 : F) t)
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, Algebra.smul_def, P.algebraMap_residueField, ← map_mul]
          congr 1; exact Subtype.ext (mul_div_assoc (algebraMap k F c) (x.1 : F) t) }
    let qSub := (placeOrdGeSubmodule (k := k) P n).map (placeOrdGeSubmodule (k := k) P (n + 1)).mkQ
    let f : placeOrdGeSubmodule (k := k) P n →ₗ[k] qSub :=
      ((placeOrdGeSubmodule (k := k) P (n + 1)).mkQ.comp (placeOrdGeSubmodule (k :=
        k) P n).subtype).codRestrict
        qSub fun x ↦ Submodule.mem_map_of_mem x.2
    have hker : LinearMap.ker ψ ≤ LinearMap.ker f := fun x hx ↦ Subtype.ext (by
      change Submodule.Quotient.mk (p := placeOrdGeSubmodule (k := k) P (n + 1)) x.1 = 0
      rw [Submodule.Quotient.mk_eq_zero]; change (x.1 : F) = 0 ∨ ((n + 1 : ℕ) : ℤ) ≤ P.ord (x.1 : F)
      by_cases hx0 : (x.1 : F) = 0; · exact Or.inl hx0
      right; have hres : IsLocalRing.residue P.integers ⟨(x.1 : F) / t, hdiv x⟩ = 0 := hx
      rw [P.residue_eq_zero_iff_ord_pos (div_ne_zero hx0 ht0), P.ord_div hx0 ht0,
        htn] at hres; omega)
    have : Module.Finite k (LinearMap.range ψ) :=
      Module.Finite.of_injective (LinearMap.range ψ).subtype Subtype.val_injective
    have : Module.Finite k (placeOrdGeSubmodule (k := k) P n ⧸ LinearMap.ker ψ) :=
      Module.Finite.equiv ψ.quotKerEquivRange.symm
    have : Module.Finite k qSub := Module.Finite.of_surjective (Submodule.liftQ _ f hker)
      fun ⟨y, hy⟩ ↦ (Submodule.mem_map.mp hy).elim fun x ⟨hx, hxy⟩ ↦ ⟨Submodule.Quotient.mk ⟨x, hx⟩,
        Subtype.ext hxy⟩
    have : Module.Finite k ((P.integers ⧸ placeOrdGeSubmodule (k := k) P (n + 1)) ⧸ qSub) :=
      Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient _ _ hle).symm
    exact Module.Finite.of_submodule_quotient qSub

/-- The quotient `𝒪̃_Q / 𝒪_{X,Q}` is a finite-dimensional `k`-vector space. -/
theorem finiteDimensional_integralClosureLocal_quot [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    Module.Finite k ((integralClosureLocal k X Q).toSubmodule ⧸
      (localSubring k X Q).toSubmodule.comap (integralClosureLocal k X Q).toSubmodule.subtype) := by
  let B := (branches_finite (k := k) Q).toFinset
  obtain ⟨d, hdR, hd0, hcond⟩ := exists_conductor_localSubring (k := k) Q
  let target := ∀ P : B, P.1.integers ⧸ placeOrdGeSubmodule (k := k) P.1 (P.1.ord d).toNat
  have : ∀ P : B, Module.Finite k (P.1.integers ⧸ placeOrdGeSubmodule (k :=
    k) P.1 (P.1.ord d).toNat) :=
    fun P ↦ finiteDimensional_placeIntegers_quot_ord_ge (k :=
      k) (Scheme.IsCurveOver.isFunctionField (k := k)) P.1 _
  let Φ : (integralClosureLocal k X Q).toSubmodule →ₗ[k] target :=
    { toFun := fun z P ↦ Submodule.Quotient.mk ⟨z.1,
        (mem_integralClosureLocal_iff_forall_branches Q z.1).mp z.2 P.1
          ((branches_finite (k := k) Q).mem_toFinset.mp P.2)⟩,
      map_add' := fun _ _ ↦ by ext P; rfl, map_smul' := fun _ _ ↦ by ext P; rfl }
  have hker : LinearMap.ker Φ ≤
      (localSubring k X Q).toSubmodule.comap (integralClosureLocal k X Q).toSubmodule.subtype :=
        fun z hz ↦ by
    change z.1 ∈ localSubring k X Q; rw [← mul_div_cancel₀ z.1 hd0]
    refine hcond _ ((mem_integralClosureLocal_iff_forall_branches Q _).mpr fun P hP ↦ ?_)
    have hzP : Submodule.Quotient.mk (p := placeOrdGeSubmodule (k := k) P (P.ord d).toNat)
        ⟨z.1, (mem_integralClosureLocal_iff_forall_branches Q z.1).mp z.2 P hP⟩ = 0 :=
      congrFun hz ⟨P, (branches_finite (k := k) Q).mem_toFinset.mpr hP⟩
    rw [Submodule.Quotient.mk_eq_zero] at hzP
    rcases hzP with hz0 | hord
    · change z.1 = 0 at hz0; simp [hz0]
    · change ((P.ord d).toNat : ℤ) ≤ P.ord z.1 at hord
      rw [P.mem_integers_iff_ord_nonneg]; by_cases h0 : z.1 = 0; · simp [h0]
      have := P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 hdR)
      rw [P.ord_div h0 hd0]; omega
  have : Module.Finite k (LinearMap.range Φ) :=
    Module.Finite.of_injective (LinearMap.range Φ).subtype Subtype.val_injective
  have : Module.Finite k ((integralClosureLocal k X Q).toSubmodule ⧸ LinearMap.ker Φ) :=
    Module.Finite.equiv Φ.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)

/-- `δ_Q = 0` if and only if `𝒪_{X,Q} = 𝒪̃_Q`. -/
theorem singularityDegree_eq_zero_iff [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    singularityDegree k X Q = 0 ↔ localSubring k X Q = integralClosureLocal k X Q := by
  have := finiteDimensional_integralClosureLocal_quot (k := k) Q
  rw [singularityDegree_def, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
  exact ⟨fun htop ↦ le_antisymm (localSubring_le_integralClosureLocal Q) fun z hz ↦
      (htop.symm ▸ Submodule.mem_top : (⟨z, hz⟩ : (integralClosureLocal k X Q).toSubmodule) ∈ _),
    fun heq ↦ eq_top_iff.mpr fun x _ ↦ heq.symm ▸ x.2⟩

/-- A codimension-one point `Q` has `δ_Q = 0` if and only if `𝒪_{X,Q}` is a DVR (nonsingular). -/
theorem singularityDegree_eq_zero_iff_isDiscreteValuationRing [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) :
    singularityDegree k X Q = 0 ↔ IsDiscreteValuationRing (X.presheaf.stalk (Q : X)) := by
  have ⟨_, hdim_stalk, _⟩ := stalk_props (k := k) Q
  have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
  rw [singularityDegree_eq_zero_iff]
  refine ⟨fun heq ↦ ?_, fun _ ↦ ?_⟩
  · have : IsIntegrallyClosed (localSubring k X Q) := (isIntegrallyClosed_iff X.functionField).mpr
      fun {x} hx ↦ ⟨⟨x, heq.symm ▸ (mem_integralClosureLocal_iff Q x).mpr hx⟩, rfl⟩
    have : IsIntegrallyClosed (X.presheaf.stalk (Q : X)) :=
      IsIntegrallyClosed.of_equiv (stalkEquivLocalSubring k X Q).symm.toRingEquiv
    exact IsDiscreteValuationRing.of_ringKrullDim_eq_one hdim_stalk
  · have hic := IsIntegrallyClosed.of_equiv (stalkEquivLocalSubring k X Q).toRingEquiv
    exact le_antisymm (localSubring_le_integralClosureLocal Q) fun z hz ↦
      let ⟨w, hw⟩ :=
        (isIntegrallyClosed_iff X.functionField).mp hic ((mem_integralClosureLocal_iff Q z).mp hz)
      hw ▸ w.2

variable (k X) in
/-- The singular locus of `X`, consisting of codimension-one points with `δ_Q > 0`. -/
def singularLocus [IsIntegral X] : Set (CodimensionOnePoint X) := {Q | 0 < singularityDegree k X Q}

theorem singularLocus_def [IsIntegral X] :
    singularLocus k X = {Q : CodimensionOnePoint X | 0 < singularityDegree k X Q} := by rfl

@[simp]
theorem mem_singularLocus_iff [IsIntegral X] (Q : CodimensionOnePoint X) :
    Q ∈ singularLocus k X ↔ 0 < singularityDegree k X Q := by rw [singularLocus_def]; rfl

/-- The singular locus of an integral proper curve over a field is finite. -/
theorem finite_singularLocus [X.IsCurveOver k] : (singularLocus k X).Finite := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    isFinite_curveNormalization (k := k) (X := X)
  let e : ((X.fromSpecStalk (genericPoint X)).normalization).PartialIso X :=
    (TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint
      (Y := X)).birationalOver.partialIso
  have hsub : singularLocus k X ⊆ {Q : CodimensionOnePoint X | (Q : X) ∉ (e.target : Set X)} :=
    fun Q hQ hmem ↦ by
    let y : e.source.toScheme := e.iso.inv ⟨(Q : X), hmem⟩
    have : IsIso (e.iso.inv.stalkMap ⟨(Q : X), hmem⟩) :=
      ((isIso_iff_isIso_stalkMap e.iso.inv).mp inferInstance).2 ⟨(Q : X), hmem⟩
    have : IsIntegrallyClosed ((X.fromSpecStalk (genericPoint X)).normalization.presheaf.stalk y.1)
      :=
      (Scheme.isNormalScheme_normalization X).isIntegrallyClosed_stalk _
    have : IsIntegrallyClosed (X.presheaf.stalk (Q : X)) := IsIntegrallyClosed.of_equiv
      ((e.source.stalkIso y).symm ≪≫ asIso (e.iso.inv.stalkMap ⟨(Q : X), hmem⟩) ≪≫
        e.target.stalkIso ⟨(Q : X), hmem⟩).commRingCatIsoToRingEquiv
    have ⟨_, hdim_stalk, _⟩ := stalk_props (k := k) Q
    exact (Nat.ne_of_gt hQ) ((singularityDegree_eq_zero_iff_isDiscreteValuationRing (k := k) Q).mpr
      (IsDiscreteValuationRing.of_ringKrullDim_eq_one hdim_stalk))
  let Z : Set X := (e.target : Set X)ᶜ
  have hZ_closed : IsClosed Z := e.target.isOpen.isClosed_compl
  have hgen_not : genericPoint X ∉ Z := fun hmem ↦ by
    obtain ⟨x, hx⟩ := e.dense_target.nonempty
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp
      ((genericPoint_spec X).symm ▸ Set.mem_univ x : x ∈ closure _) e.target e.target.isOpen hx
    exact hmem (Set.mem_singleton_iff.mp hy ▸ hyU)
  have hZ_fin : Z.Finite := by
    have : NoetherianSpace Z := inferInstance
    have hsing : ∀ C ∈ irreducibleComponents Z, (Subtype.val '' C : Set X).Subsingleton :=
      fun C hC ↦ by
      obtain ⟨x, hx⟩ :=
        QuasiSober.sober (hC.1.image Subtype.val continuous_subtype_val.continuousOn)
        (hZ_closed.isClosedEmbedding_subtypeVal.isClosedMap C (isClosed_of_mem_irreducibleComponents
          C hC))
      have hxZ : x ∈ Z := by obtain ⟨⟨_, hy⟩, _, rfl⟩ :=
        (hx ▸ subset_closure (Set.mem_singleton x) : x ∈ _); exact hy
      have hcoh : Order.coheight x = 1 :=
        (Scheme.coheight_eq_one_iff_ne_genericPoint (Scheme.IsCurveOver.topologicalKrullDim_eq_one
          (X := X) k).le).mpr
          fun h ↦ hgen_not (h ▸ hxZ)
      rw [← hx, (isClosed_singleton_codimOne (k := k) ⟨x,
        hcoh⟩).closure_eq]; exact Set.subsingleton_singleton
    have hZ_img : Z = ⋃ C ∈ irreducibleComponents Z, (Subtype.val '' C : Set X) := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp
          (sUnion_irreducibleComponents (X := Z) ▸ Set.mem_univ (⟨x, hx⟩ : Z))
        exact Set.mem_biUnion hC ⟨⟨x, hx⟩, hxC, rfl⟩
      · obtain ⟨_, _, ⟨⟨_, hy⟩, _, rfl⟩⟩ := Set.mem_iUnion₂.mp hx
        exact hy
    rw [hZ_img]; exact NoetherianSpace.finite_irreducibleComponents.biUnion fun C hC ↦
      (hsing C hC).finite
  exact (hZ_fin.preimage (Subtype.val_injective.injOn)).subset hsub

@[simp]
theorem singularLocus_curveNormalization [X.IsCurveOver k] :
    singularLocus k (curveNormalization X) = ∅ := by
  ext p; simp only [mem_singularLocus_iff, Set.mem_empty_iff_false, iff_false, not_lt, Nat.le_zero]
  exact (singularityDegree_eq_zero_iff_isDiscreteValuationRing (k := k) p).mpr
    (isDiscreteValuationRing_curveNormalization_stalk (k := k) (X := X) p)

variable (k X) in
/-- The total singularity degree `∑_Q δ_Q` of an integral curve `X`. -/
def totalSingularityDegree [IsIntegral X] : ℕ := ∑ᶠ Q : CodimensionOnePoint X,
  singularityDegree k X Q

theorem totalSingularityDegree_def [IsIntegral X] :
    totalSingularityDegree k X = ∑ᶠ Q : CodimensionOnePoint X, singularityDegree k X Q := by rfl

theorem totalSingularityDegree_eq_sum [X.IsCurveOver k] :
    totalSingularityDegree k X =
      ∑ Q ∈ (finite_singularLocus (k := k) (X := X)).toFinset, singularityDegree k X Q := by
  rw [totalSingularityDegree_def]
  exact finsum_eq_sum_of_support_subset _ fun _ hQ ↦
    (finite_singularLocus (k := k) (X :=
      X)).mem_toFinset.mpr (Nat.pos_of_ne_zero (Function.mem_support.mp hQ))

@[simp]
theorem totalSingularityDegree_curveNormalization [X.IsCurveOver k] :
    totalSingularityDegree k (curveNormalization X) = 0 := by
  rw [totalSingularityDegree_eq_sum]
  exact Finset.sum_eq_zero fun p hp ↦ (singularLocus_curveNormalization (k := k) (X := X) ▸
    (finite_singularLocus (k := k) (X := curveNormalization X)).mem_toFinset.mp hp).elim

variable (k X) in
/-- The geometric genus `g(X) = g(k(X)/k)` of an integral curve `X`. -/
def geometricGenus [IsIntegral X] : ℕ := TauCeti.genus k X.functionField

theorem geometricGenus_def [IsIntegral X] :
    geometricGenus k X = TauCeti.genus k X.functionField := by rfl

@[simp]
theorem geometricGenus_curveNormalization [X.IsCurveOver k] :
    geometricGenus k (curveNormalization X) = geometricGenus k X := by
  rw [geometricGenus_def, geometricGenus_def]
  exact TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k)
    (curveNormalizationFunctionFieldEquiv k X).symm.toRingEquiv
    fun c ↦ (curveNormalizationFunctionFieldEquiv k X).symm.commutes c

variable (k X) in
/-- The arithmetic genus `p_a(X) = g(X) + ∑_Q δ_Q` of an integral curve `X`. -/
def arithmeticGenus [IsIntegral X] : ℕ := geometricGenus k X + totalSingularityDegree k X

theorem arithmeticGenus_def [IsIntegral X] :
    arithmeticGenus k X = geometricGenus k X + totalSingularityDegree k X := by rfl

@[simp]
theorem arithmeticGenus_curveNormalization [X.IsCurveOver k] :
    arithmeticGenus k (curveNormalization X) = geometricGenus k X := by
  rw [arithmeticGenus_def, geometricGenus_curveNormalization,
    totalSingularityDegree_curveNormalization, add_zero]

variable (k X) in
/-- The degree `deg(Q) = [κ(Q) : k]` of a codimension-one point `Q` on `X`. -/
def pointDegree (Q : CodimensionOnePoint X) : ℕ := (X ↘ Spec (.of k)).residueDegree (Q : X)

theorem pointDegree_def (Q : CodimensionOnePoint X) :
    pointDegree k X Q = (X ↘ Spec (.of k)).residueDegree (Q : X) := by rfl

variable (k X) in
/-- A codimension-one point `Q` on `X` is `k`-rational if `deg(Q) = 1`. -/
def IsRationalPoint (Q : CodimensionOnePoint X) : Prop := pointDegree k X Q = 1

theorem isRationalPoint_def (Q : CodimensionOnePoint X) :
    IsRationalPoint k X Q = (pointDegree k X Q = 1) := by rfl

@[simp]
theorem isRationalPoint_iff (Q : CodimensionOnePoint X) :
    IsRationalPoint k X Q ↔ pointDegree k X Q = 1 := by rw [isRationalPoint_def]

/-- The canonical `k`-algebra isomorphism `k ≃ₐ[k] L` for a degree-`1` field extension `L / k`. -/
def algEquivOfFinrankEqOne {L : Type u} [Field L] [Algebra k L]
    (h1 : Module.finrank k L = 1) : k ≃ₐ[k] L := by
  have : Module.Finite k L := Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective (Algebra.linearMap k L) :=
    RingHom.injective (Algebra.ofId k L).toRingHom
  exact AlgEquiv.ofBijective (Algebra.ofId k L)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_self,
      h1])).mp hinj⟩

variable (k X) in
/-- Bijection between `k`-sections of `X → Spec k` and `k`-rational points of `X`. -/
def sectionEquivRationalPoint [X.IsCurveOver k] :
    {s : Spec (.of k) ⟶ X // s ≫ (X ↘ Spec (.of k)) = 𝟙 _} ≃
      {Q : CodimensionOnePoint X | IsRationalPoint k X Q} := by
  have hspec_id : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := Spec.map_id _
  let e2 : (X ↘ Spec (.of k)).RationalPoint k ≃ Σ p : X, (X.residueField p →ₐ[k] k) :=
    Scheme.rationalPointEquivSigmaAlgHom
  exact (Equiv.subtypeEquivRight fun _ ↦ by rw [hspec_id]).trans (e2.trans
    { toFun := fun ⟨p, φ⟩ ↦
        let s := e2.symm ⟨p, φ⟩
        have hs_pt : s.hom (IsLocalRing.closedPoint k) = p := by
          simpa [e2, s] using (Scheme.rationalPointEquivSigmaAlgHom_apply_fst (L := k) s).symm
        ⟨⟨p, hs_pt ▸ Scheme.IsCurveOver.coheight_section_eq_one (k := k) (s :=
          s.hom) (s.2.trans hspec_id)⟩, by
          rw [Set.mem_ofPred_eq, isRationalPoint_iff, pointDegree_def,
            Scheme.residueDegree_over_eq_finrank]
          exact ((AlgEquiv.ofBijective φ ⟨RingHom.injective φ.toRingHom,
            fun c ↦ ⟨algebraMap k _ c,
              φ.commutes c⟩⟩).toLinearEquiv.finrank_eq).trans (Module.finrank_self k)⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨(Q : X), (algEquivOfFinrankEqOne (k := k) (by
        simpa [pointDegree_def, Scheme.residueDegree_over_eq_finrank] using hQ)).symm.toAlgHom⟩
      left_inv := fun ⟨p, φ⟩ ↦ Sigma.ext rfl (heq_of_eq (AlgHom.ext fun x ↦ by
        obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k (X.residueField p) c = x :=
          ⟨φ x, RingHom.injective φ.toRingHom (φ.commutes (φ x))⟩
        exact (AlgEquiv.commutes _ c).trans (φ.commutes c).symm))
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl) })

@[simp]
theorem sectionEquivRationalPoint_apply_coe [X.IsCurveOver k]
    (s : {s : Spec (.of k) ⟶ X // s ≫ (X ↘ Spec (.of k)) = 𝟙 _}) :
    ((sectionEquivRationalPoint k X s).1 : X) = s.1 (IsLocalRing.closedPoint k) :=
  Scheme.rationalPointEquivSigmaAlgHom_apply_fst (L := k) _

/-- The number of `k`-rational points of `X` equals the cardinality of the set of `k`-rational
codimension-one points of `X`. -/
theorem numberOfRationalPoints_eq_natCard_isRationalPoint [X.IsCurveOver k] :
    (X ↘ Spec (.of k)).numberOfRationalPoints k =
      Nat.card {Q : CodimensionOnePoint X | IsRationalPoint k X Q} := by
  have hspec_id : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := Spec.map_id _
  rw [← Scheme.Hom.natCard_rationalPoint]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by
    rw [hspec_id]).trans (sectionEquivRationalPoint k X))

/-- The number of `k`-rational points of `curveNormalization X` equals the number of degree-one
places of `X.functionField / k`. -/
theorem numberOfRationalPoints_curveNormalization_eq_natCard_rationalPlaces [X.IsCurveOver k] :
    (curveNormalization X ↘ Spec (.of k)).numberOfRationalPoints k =
      Nat.card {P : Place k X.functionField | P.degree = 1} := by
  rw [numberOfRationalPoints_eq_natCard_isRationalPoint]
  refine Nat.card_congr ((normalizationEquivPlace k X).subtypeEquiv fun p ↦ ?_)
  simp only [Set.mem_ofPred_eq, isRationalPoint_iff, pointDegree_def,
    ← degree_normalizationEquivPlace]

variable (k X) in
/-- The number `a_Q` of degree-one places (rational branches) lying over `Q`. -/
def rationalBranchCount [X.IsCurveOver k] (Q : CodimensionOnePoint X) : ℕ :=
  Nat.card {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1}

theorem rationalBranchCount_def [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    rationalBranchCount k X Q =
      Nat.card {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1} := by rfl

end SingularityDegreeAndRationalPoints


attribute [nolint defsWithUnderscore] curveNormalization curveNormalizationHom
  curveNormalizationIso instCurveNormalizationOver curveNormalizationFunctionFieldEquiv
  normalizationEquivPlace localSubring stalkEquivLocalSubring integralClosureLocal branches
  isoCurveNormalizationOfRegularFiniteBirational branchesEquivFiberOfRegularFiniteBirational
  IsUnibranch singularityDegree singularLocus totalSingularityDegree geometricGenus
  arithmeticGenus pointDegree IsRationalPoint algEquivOfFinrankEqOne sectionEquivRationalPoint
  rationalBranchCount
end Papers.arxiv_2609_22557
