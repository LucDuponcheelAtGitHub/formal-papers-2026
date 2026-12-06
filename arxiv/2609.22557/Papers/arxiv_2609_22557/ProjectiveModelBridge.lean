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

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Basic
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper

import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.TangentPositivity.ProjBaseChange
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.Topology.KrullDimension.Basic

/-!
# Projective Morphisms from Regular Curves and Local-Ring Criteria

Scheme-theoretic bridge connecting function-field tuples `s : Fin (n + 1) → F` on the regular
proper curve `TauCeti.AlgebraicGeometry.twoChartModel hF hx` to morphisms into
`projectiveSpace k n`, their scheme-theoretic image curves, pointwise chart formulas, birational
normalization identifications, affine stalk descriptions, and local-ring conductor criteria. All
results are proved under standard Lean axioms.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557
universe u

section ProjectiveMorphisms
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHom" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

private theorem projectiveSpaceChartIsoSpec_inv_comp_chartι (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) :
    (projectiveSpaceChartIsoSpec K n i).inv ≫ projectiveSpaceChartι K n i =
      Spec.map (CommRingCat.ofHom (projectiveSpaceAwayEquiv K n i).toRingHom) ≫
        (Proj.awayι (botHom K n).quotientGrading
          (Ideal.Quotient.mk (botHom K n).toIdeal (MvPolynomial.X i))
          ((botHom K n).mk_X_mem_quotientGrading i) Nat.one_pos : _ ⟶ projectiveSpace K n) := by
  let I := botHom K n; let x_i := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)
  have hx_i : x_i ∈ I.quotientGrading 1 := I.mk_X_mem_quotientGrading i
  let e := projectiveSpaceAwayEquiv K n i
  let iso : (projectiveSpaceBasicOpen K n i : Scheme.{u}) ≅ Spec (.of (MvPolynomial (Fin n) K)) :=
    Proj.basicOpenIsoSpec I.quotientGrading x_i hx_i Nat.one_pos ≪≫
      Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op
  have hhom : (projectiveSpaceChartIsoSpec K n i).hom = iso.hom := by
    apply AlgebraicGeometry.ext_to_Spec; congr 1
    change (projectiveSpaceChartIsoSpec K n i).hom.app ⊤ =
      ((Proj.basicOpenIsoSpec I.quotientGrading x_i hx_i Nat.one_pos).hom ≫
        Spec.map (CommRingCat.ofHom e.symm.toRingHom)).appTop
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e.symm.toRingHom)
    rw [← Iso.eq_comp_inv] at hnat
    rw [projectiveSpaceChartIsoSpec_hom_appTop K n i, Scheme.Hom.comp_appTop, hnat, Category.assoc,
      Category.assoc, Proj.basicOpenIsoSpec_hom]; dsimp only [Scheme.Hom.appTop]
    rw [Proj.basicOpenToSpec_app_top, Iso.inv_hom_id_assoc]; congr 1; rw [← Category.assoc]; congr 1
    exact CommRingCat.hom_ext (RingHom.ext (projectiveSpaceChartRingEquiv_apply K n i))
  have hinv : (projectiveSpaceChartIsoSpec K n i).inv = iso.inv := by
    rw [← cancel_mono (projectiveSpaceChartIsoSpec K n i).hom, Iso.inv_hom_id, hhom, Iso.inv_hom_id]
  rw [hinv, projectiveSpaceChartι_def]
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    (Proj.basicOpenIsoSpec I.quotientGrading x_i hx_i Nat.one_pos).inv) ≫
    (Proj.basicOpen I.quotientGrading x_i).ι = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]

variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
  {n : ℕ} (s : Fin (n + 1) → F)

/-- Evaluation `k`-algebra map `k[Y₀, …, Yₙ₋₁] → K(X̃)` sending `Yⱼ ↦ s (i₀.succAbove j) / s i₀`. -/
def chartEvalAlgHom (i₀ : Fin (n + 1)) :
    MvPolynomial (Fin n) k →ₐ[k] (twoChartModel hF hx).functionField :=
  MvPolynomial.aeval fun j : Fin n ↦
    (twoChartModel.functionFieldEquiv hxt).symm (s (i₀.succAbove j) / s i₀)
/-- Definitional unfolding of `chartEvalAlgHom`. -/
theorem chartEvalAlgHom_def (i₀ : Fin (n + 1)) :
    chartEvalAlgHom hF hx hxt s i₀ = MvPolynomial.aeval (fun j : Fin n ↦
      (twoChartModel.functionFieldEquiv hxt).symm (s (i₀.succAbove j) / s i₀)) := by rfl
/-- Evaluation of `chartEvalAlgHom` on the `j`-th affine coordinate variable. -/
@[simp] theorem chartEvalAlgHom_X (i₀ : Fin (n + 1)) (j : Fin n) :
    chartEvalAlgHom hF hx hxt s i₀ (MvPolynomial.X j) =
      (twoChartModel.functionFieldEquiv hxt).symm (s (i₀.succAbove j) / s i₀) :=
  MvPolynomial.aeval_X _ j

/-- Generic-point morphism `Spec K(X̃) ⟶ ℙⁿ_k` on the `i₀`-th standard affine chart. -/
def genericProjMap (i₀ : Fin (n + 1)) :
    Spec (twoChartModel hF hx).functionField ⟶ projectiveSpace k n :=
  Spec.map (CommRingCat.ofHom (chartEvalAlgHom hF hx hxt s i₀).toRingHom) ≫
    (projectiveSpaceChartIsoSpec k n i₀).inv ≫ projectiveSpaceChartι k n i₀
/-- Definitional unfolding of `genericProjMap`. -/
theorem genericProjMap_def (i₀ : Fin (n + 1)) :
    genericProjMap hF hx hxt s i₀ =
      Spec.map (CommRingCat.ofHom (chartEvalAlgHom hF hx hxt s i₀).toRingHom) ≫
        (projectiveSpaceChartIsoSpec k n i₀).inv ≫ projectiveSpaceChartι k n i₀ := by rfl
/-- `genericProjMap` commutes with the structure morphisms to `Spec k`. -/
theorem genericProjMap_over (i₀ : Fin (n + 1)) :
    genericProjMap hF hx hxt s i₀ ≫ (projectiveSpace k n ↘ Spec (.of k)) =
      (twoChartModel hF hx).fromSpecStalk (genericPoint (twoChartModel hF hx)) ≫
        (twoChartModel hF hx ↘ Spec (.of k)) := by
  rw [genericProjMap_def, Category.assoc, Category.assoc,
    comp_over (projectiveSpaceChartι k n i₀) (Spec (.of k)),
    comp_over (projectiveSpaceChartIsoSpec k n i₀).inv (Spec (.of k)),
    Scheme.fromSpecStalk_genericPoint_comp_over, specOverSpec_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map
    (CommRingCat.hom_ext (RingHom.ext (chartEvalAlgHom hF hx hxt s i₀).commutes))

private theorem genericProjMap_eq_awayLift (i₀ : Fin (n + 1)) (hs₀ : s i₀ ≠ 0) :
    let ev : (MvPolynomial (Fin (n + 1)) k ⧸ (botHom k n).toIdeal) →+*
        (twoChartModel hF hx).functionField :=
      (MvPolynomial.aeval fun r : Fin (n + 1) ↦
        (twoChartModel.functionFieldEquiv hxt).symm (s r)).toRingHom.comp
        (RingEquiv.quotientBot (MvPolynomial (Fin (n + 1)) k)).toRingHom
    have hu₀ : IsUnit (ev (Ideal.Quotient.mk (botHom k n).toIdeal (MvPolynomial.X i₀))) := by
      have : ev (Ideal.Quotient.mk (botHom k n).toIdeal (MvPolynomial.X i₀)) =
          (twoChartModel.functionFieldEquiv hxt).symm (s i₀) := by
        change MvPolynomial.aeval _ (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)) = _
        rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
      rw [this]; exact isUnit_iff_ne_zero.mpr (by simpa using hs₀)
    genericProjMap hF hx hxt s i₀ =
      Spec.map (CommRingCat.ofHom (Away.lift (botHom k n).quotientGrading ev hu₀)) ≫
        (Proj.awayι (botHom k n).quotientGrading
          (Ideal.Quotient.mk (botHom k n).toIdeal (MvPolynomial.X i₀))
          ((botHom k n).mk_X_mem_quotientGrading i₀) Nat.one_pos : _ ⟶ projectiveSpace k n) := by
  intro ev hu₀; let A := (botHom k n).quotientGrading
  let x₀ := Ideal.Quotient.mk (botHom k n).toIdeal (MvPolynomial.X i₀)
  have hx₀ : x₀ ∈ A 1 := (botHom k n).mk_X_mem_quotientGrading i₀
  have hev : ∀ p : MvPolynomial (Fin (n + 1)) k,
      ev (Ideal.Quotient.mk (botHom k n).toIdeal p) =
        MvPolynomial.aeval (fun r ↦ (twoChartModel.functionFieldEquiv hxt).symm (s r)) p := by
    intro p; change MvPolynomial.aeval _ (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ p)) = _
    rw [RingEquiv.quotientBot_mk]
  have hring : (chartEvalAlgHom hF hx hxt s i₀).toRingHom.comp
      (projectiveSpaceAwayEquiv k n i₀).toRingHom = Away.lift A ev hu₀ := by
    ext z; obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective A hx₀ z
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hhom := (MvPolynomial.mem_homogeneousSubmodule (m • 1) p).mp hp
    have hlift := Away.lift_mk (𝒜 := A) ev hu₀ hx₀ m (Ideal.Quotient.mk (botHom k n).toIdeal p) ha
    change chartEvalAlgHom hF hx hxt s i₀ (projectiveSpaceAwayEquiv k n i₀ _) = _
    rw [projectiveSpaceAwayEquiv_mk, chartEvalAlgHom_def, TauCeti.aeval_dehomogenize, hlift, hev]
    have hne : (twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt).symm (s i₀) ≠ 0 := by
      simpa using hs₀
    have hvec : Fin.insertNth (α := fun _ ↦ (twoChartModel hF hx).functionField) i₀ 1
        (fun j ↦ (twoChartModel.functionFieldEquiv hxt).symm (s (i₀.succAbove j) / s i₀)) =
        ((twoChartModel.functionFieldEquiv hxt).symm (s i₀))⁻¹ •
          fun r ↦ (twoChartModel.functionFieldEquiv hxt).symm (s r) := funext fun r ↦
      Fin.succAboveCases i₀ (by simp [inv_mul_cancel₀ hne]) (fun j ↦ by simp [inv_mul_eq_div]) r
    rw [hvec, MvPolynomial.aeval_def, ← MvPolynomial.eval_map,
      (hhom.map (algebraMap k _)).eval_smul, MvPolynomial.eval_map, ← MvPolynomial.aeval_def,
      mul_comm]; congr 1
    have huval : (hu₀.unit : (twoChartModel hF hx).functionField) =
        (twoChartModel.functionFieldEquiv hxt).symm (s i₀) := by
      rw [IsUnit.unit_spec, hev, MvPolynomial.aeval_X]
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, huval, inv_pow, smul_eq_mul, mul_one]
  refine (genericProjMap_def hF hx hxt s i₀).trans <|
    (congrArg (Spec.map (CommRingCat.ofHom (chartEvalAlgHom hF hx hxt s i₀).toRingHom) ≫ ·)
      (projectiveSpaceChartIsoSpec_inv_comp_chartι k n i₀)).trans ?_
  refine (Category.assoc _ _ (Proj.awayι _ _ _ Nat.one_pos : _ ⟶ projectiveSpace k n)).symm.trans ?_
  refine congrArg (· ≫ (Proj.awayι _ _ _ Nat.one_pos : _ ⟶ projectiveSpace k n)) ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]

/-- **Chart independence of `genericProjMap`**: any two nonzero coordinates give the same map. -/
theorem genericProjMap_eq_of_ne_zero {i₀ i₁ : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hs₁ : s i₁ ≠ 0) :
    genericProjMap hF hx hxt s i₀ = genericProjMap hF hx hxt s i₁ :=
  (genericProjMap_eq_awayLift hF hx hxt s i₀ hs₀).trans
    ((Proj.SpecMap_awayLift_awayι_eq _ _ Nat.one_pos _ Nat.one_pos _ _).trans
      (genericProjMap_eq_awayLift hF hx hxt s i₁ hs₁).symm)

/-- **Scaling invariance of `genericProjMap`**: multiplying `s` by `c ≠ 0` preserves it. -/
theorem genericProjMap_smul (i₀ : Fin (n + 1)) {c : F} (hc : c ≠ 0) :
    genericProjMap hF hx hxt (fun r ↦ c * s r) i₀ = genericProjMap hF hx hxt s i₀ := by
  rw [genericProjMap_def, genericProjMap_def]; congr 2; apply CommRingCat.hom_ext; ext j
  · simp [chartEvalAlgHom_def]
  · simp [chartEvalAlgHom_def, mul_div_mul_left _ _ hc]

/-- Unique `k`-morphism `twoChartModel hF hx ⟶ projectiveSpace k n` extending `genericProjMap`. -/
def projMorphismOfTuple (i₀ : Fin (n + 1)) : twoChartModel hF hx ⟶ projectiveSpace k n :=
  Scheme.homOfFunctionField twoChartModel.valuationRing_stalk
    (genericProjMap hF hx hxt s i₀) (genericProjMap_over hF hx hxt s i₀)
/-- Definitional unfolding of `projMorphismOfTuple`. -/
theorem projMorphismOfTuple_def (i₀ : Fin (n + 1)) :
    projMorphismOfTuple hF hx hxt s i₀ =
      Scheme.homOfFunctionField twoChartModel.valuationRing_stalk
        (genericProjMap hF hx hxt s i₀) (genericProjMap_over hF hx hxt s i₀) := by rfl
/-- `projMorphismOfTuple` restricts to `genericProjMap` at the generic point. -/
@[reassoc (attr := simp)] theorem fromSpecStalk_projMorphismOfTuple (i₀ : Fin (n + 1)) :
    (twoChartModel hF hx).fromSpecStalk (genericPoint (twoChartModel hF hx)) ≫
      projMorphismOfTuple hF hx hxt s i₀ = genericProjMap hF hx hxt s i₀ :=
  Scheme.fromSpecStalk_homOfFunctionField _ _ _
/-- `projMorphismOfTuple` is a morphism over `Spec k`. -/
instance projMorphismOfTuple_isOver (i₀ : Fin (n + 1)) :
    (projMorphismOfTuple hF hx hxt s i₀).IsOver (Spec (.of k)) :=
  Scheme.isOver_homOfFunctionField _ _ _

/-- Uniqueness of `projMorphismOfTuple` via its generic-point restriction. -/
theorem eq_projMorphismOfTuple_iff (i₀ : Fin (n + 1))
    (f : twoChartModel hF hx ⟶ projectiveSpace k n) [f.IsOver (Spec (.of k))] :
    f = projMorphismOfTuple hF hx hxt s i₀ ↔
      (twoChartModel hF hx).fromSpecStalk (genericPoint (twoChartModel hF hx)) ≫ f =
        genericProjMap hF hx hxt s i₀ :=
  Scheme.eq_homOfFunctionField_iff _ _ _ f
/-- **Chart independence of `projMorphismOfTuple`**. -/
theorem projMorphismOfTuple_eq_of_ne_zero {i₀ i₁ : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hs₁ : s i₁ ≠ 0) :
    projMorphismOfTuple hF hx hxt s i₀ = projMorphismOfTuple hF hx hxt s i₁ :=
  (eq_projMorphismOfTuple_iff hF hx hxt s i₁ _).mpr <| by
    rw [fromSpecStalk_projMorphismOfTuple, genericProjMap_eq_of_ne_zero hF hx hxt s hs₀ hs₁]
/-- **Scaling invariance of `projMorphismOfTuple`**. -/
theorem projMorphismOfTuple_smul (i₀ : Fin (n + 1)) {c : F} (hc : c ≠ 0) :
    projMorphismOfTuple hF hx hxt (fun r ↦ c * s r) i₀ = projMorphismOfTuple hF hx hxt s i₀ :=
  (eq_projMorphismOfTuple_iff hF hx hxt s i₀ _).mpr <| by
    rw [fromSpecStalk_projMorphismOfTuple, genericProjMap_smul hF hx hxt s i₀ hc]

end ProjectiveMorphisms

section ImageCurveAndCharts

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
  {n : ℕ} (s : Fin (n + 1) → F)

/-- `projMorphismOfTuple` is proper. -/
instance instIsProperProjMorphismOfTuple (i₀ : Fin (n + 1)) :
    IsProper (projMorphismOfTuple hF hx hxt s i₀) := by
  have : IsProper (projMorphismOfTuple hF hx hxt s i₀ ≫ (projectiveSpace k n ↘ Spec (.of k))) := by
    rw [comp_over (projMorphismOfTuple hF hx hxt s i₀) (Spec (.of k))]
    exact twoChartModel.isProper
  exact IsProper.of_comp (projMorphismOfTuple hF hx hxt s i₀) (projectiveSpace k n ↘ Spec (.of k))

/-- The scheme-theoretic image of `projMorphismOfTuple hF hx hxt s i₀` inside `ℙⁿ_k`. -/
def imageCurve (i₀ : Fin (n + 1)) : Scheme.{u} := (projMorphismOfTuple hF hx hxt s i₀).image
/-- Definitional unfolding of `imageCurve`. -/
theorem imageCurve_def (i₀ : Fin (n + 1)) :
    imageCurve hF hx hxt s i₀ = (projMorphismOfTuple hF hx hxt s i₀).image := by rfl
/-- The canonical morphism from `twoChartModel hF hx` onto `imageCurve hF hx hxt s i₀`. -/
def toImageCurve (i₀ : Fin (n + 1)) : twoChartModel hF hx ⟶ imageCurve hF hx hxt s i₀ :=
  (projMorphismOfTuple hF hx hxt s i₀).toImage
/-- The canonical closed immersion `imageCurve hF hx hxt s i₀ ⟶ projectiveSpace k n`. -/
def imageCurveι (i₀ : Fin (n + 1)) : imageCurve hF hx hxt s i₀ ⟶ projectiveSpace k n :=
  (projMorphismOfTuple hF hx hxt s i₀).imageι
/-- Factorization of `projMorphismOfTuple` through `imageCurve`. -/
@[reassoc (attr := simp)] theorem toImageCurve_comp_imageCurveι (i₀ : Fin (n + 1)) :
    toImageCurve hF hx hxt s i₀ ≫ imageCurveι hF hx hxt s i₀ =
      projMorphismOfTuple hF hx hxt s i₀ :=
  (projMorphismOfTuple hF hx hxt s i₀).toImage_imageι
/-- `imageCurveι` is a closed immersion. -/
instance instIsClosedImmersionImageCurveι (i₀ : Fin (n + 1)) :
    IsClosedImmersion (imageCurveι hF hx hxt s i₀) :=
  inferInstanceAs (IsClosedImmersion (projMorphismOfTuple hF hx hxt s i₀).imageι)
/-- `imageCurve` is a scheme over `Spec k` via `imageCurveι`. -/
instance instOverImageCurve (i₀ : Fin (n + 1)) :
    (imageCurve hF hx hxt s i₀).Over (Spec (.of k)) :=
  { hom := imageCurveι hF hx hxt s i₀ ≫ (projectiveSpace k n ↘ Spec (.of k)) }
/-- `imageCurveι` is a morphism over `Spec k`. -/
instance instIsOverImageCurveι (i₀ : Fin (n + 1)) :
    (imageCurveι hF hx hxt s i₀).IsOver (Spec (.of k)) := ⟨rfl⟩
/-- `toImageCurve` is a morphism over `Spec k`. -/
instance instIsOverToImageCurve (i₀ : Fin (n + 1)) :
    (toImageCurve hF hx hxt s i₀).IsOver (Spec (.of k)) := ⟨by
  change toImageCurve hF hx hxt s i₀ ≫ imageCurveι hF hx hxt s i₀ ≫
    (projectiveSpace k n ↘ Spec (.of k)) = _
  rw [toImageCurve_comp_imageCurveι_assoc,
    comp_over (projMorphismOfTuple hF hx hxt s i₀) (Spec (.of k))]⟩
/-- `toImageCurve` is scheme-theoretically dominant. -/
instance instIsSchemeTheoreticallyDominantToImageCurve (i₀ : Fin (n + 1)) :
    IsSchemeTheoreticallyDominant (toImageCurve hF hx hxt s i₀) :=
  Scheme.Hom.isSchemeTheoreticallyDominant_toImage (projMorphismOfTuple hF hx hxt s i₀)
/-- `toImageCurve` is surjective on underlying topological spaces. -/
theorem surjective_toImageCurve (i₀ : Fin (n + 1)) :
    Function.Surjective (toImageCurve hF hx hxt s i₀) :=
  (projMorphismOfTuple hF hx hxt s i₀).toImage_surjective_of_isClosed_range <| by
    rw [← Set.image_univ]; exact (projMorphismOfTuple hF hx hxt s i₀).isClosedMap _ isClosed_univ
/-- `imageCurve` is an integral scheme. -/
instance instIsIntegralImageCurve (i₀ : Fin (n + 1)) :
    IsIntegral (imageCurve hF hx hxt s i₀) := by
  have : IsReduced (imageCurve hF hx hxt s i₀) :=
    Scheme.Hom.isReduced_image (projMorphismOfTuple hF hx hxt s i₀)
  have hirr : IsIrreducible (Set.univ : Set (imageCurve hF hx hxt s i₀)) := by
    rw [← Set.range_eq_univ.mpr (surjective_toImageCurve hF hx hxt s i₀), ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (X := twoChartModel hF hx)).image _
      (toImageCurve hF hx hxt s i₀).continuous.continuousOn
  have : IrreducibleSpace (imageCurve hF hx hxt s i₀) :=
    { isPreirreducible_univ := hirr.isPreirreducible
      toNonempty := ⟨toImageCurve hF hx hxt s i₀ (genericPoint (twoChartModel hF hx))⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced _
/-- `imageCurve` is proper over `Spec k`. -/
instance instIsProperImageCurve (i₀ : Fin (n + 1)) :
    IsProper (imageCurve hF hx hxt s i₀ ↘ Spec (.of k)) :=
  inferInstanceAs (IsProper (imageCurveι hF hx hxt s i₀ ≫ (projectiveSpace k n ↘ Spec (.of k))))
/-- `toImageCurve` is dominant. -/
instance instIsDominantToImageCurve (i₀ : Fin (n + 1)) :
    IsDominant (toImageCurve hF hx hxt s i₀) :=
  ⟨(surjective_toImageCurve hF hx hxt s i₀).denseRange⟩
/-- `toImageCurve` is proper. -/
instance instIsProperToImageCurve (i₀ : Fin (n + 1)) :
    IsProper (toImageCurve hF hx hxt s i₀) := by
  have : IsProper (toImageCurve hF hx hxt s i₀ ≫ (imageCurve hF hx hxt s i₀ ↘ Spec (.of k))) := by
    rw [comp_over (toImageCurve hF hx hxt s i₀) (Spec (.of k))]
    exact twoChartModel.isProper
  exact IsProper.of_comp (toImageCurve hF hx hxt s i₀) (imageCurve hF hx hxt s i₀ ↘ Spec (.of k))

/-- Two points of `twoChartModel hF hx` have the same image in `imageCurve` iff they do in `ℙⁿ`. -/
theorem toImageCurve_eq_iff_projMorphismOfTuple_eq (i₀ : Fin (n + 1))
    {p₁ p₂ : twoChartModel hF hx} :
    toImageCurve hF hx hxt s i₀ p₁ = toImageCurve hF hx hxt s i₀ p₂ ↔
      projMorphismOfTuple hF hx hxt s i₀ p₁ = projMorphismOfTuple hF hx hxt s i₀ p₂ := by
  rw [← toImageCurve_comp_imageCurveι hF hx hxt s i₀, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (imageCurveι hF hx hxt s i₀).isClosedEmbedding.injective.eq_iff.symm
/-- For `b ≠ 0`, `a / b ∈ P.integers` iff `P.ord b ≤ P.ord a` whenever `a ≠ 0`. -/
theorem div_mem_integers_iff_ord_le (P : Place k F) {a b : F} (hb : b ≠ 0) :
    a / b ∈ P.integers ↔ (a ≠ 0 → P.ord b ≤ P.ord a) := by
  rw [P.mem_integers_iff_ord_nonneg]
  by_cases ha : a = 0; · subst ha; simp
  · rw [P.ord_div ha hb]; exact ⟨fun h _ ↦ by linarith, fun h ↦ by linarith [h ha]⟩
/-- The `k`-algebra map `k[Y₀, …, Yₙ₋₁] → 𝒪_P` sending `Yⱼ ↦ s (i.succAbove j) / s i`. -/
def placeChartEvalAlgHom (P : Place k F) (i : Fin (n + 1))
    (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) : MvPolynomial (Fin n) k →ₐ[k] P.integers :=
  MvPolynomial.aeval fun j : Fin n ↦ ⟨s (i.succAbove j) / s i, hreg (i.succAbove j)⟩
/-- Definitional unfolding of `placeChartEvalAlgHom`. -/
theorem placeChartEvalAlgHom_def (P : Place k F) (i : Fin (n + 1))
    (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) :
    placeChartEvalAlgHom s P i hreg =
      MvPolynomial.aeval (fun j : Fin n ↦ ⟨s (i.succAbove j) / s i, hreg (i.succAbove j)⟩) := by rfl
/-- Evaluation of `placeChartEvalAlgHom` on the `j`-th variable. -/
@[simp] theorem placeChartEvalAlgHom_X (P : Place k F) (i : Fin (n + 1))
    (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) (j : Fin n) :
    placeChartEvalAlgHom s P i hreg (MvPolynomial.X j) =
      ⟨s (i.succAbove j) / s i, hreg (i.succAbove j)⟩ :=
  MvPolynomial.aeval_X _ j

private def stalkEquivPlaceIntegers (P : Place k F) :
    (twoChartModel hF hx).presheaf.stalk ((twoChartModel.equivPlace hxt).symm P :
        twoChartModel hF hx) ≃ₐ[k] P.integers := by
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm P
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  let e := twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
  have hP : Place.map e ((twoChartModel hF hx).toPlace (k := k) (p : twoChartModel hF hx)) = P := by
    rw [← twoChartModel.equivPlace_apply hxt p]; exact Equiv.apply_symm_apply _ P
  refine ((twoChartModel hF hx).stalkToPlaceIntegersAlgEquiv (k := k) (p : _)).trans
    (AlgEquiv.ofRingEquiv (f := {
      toFun := fun a ↦ ⟨e a.1, hP ▸ (Place.mem_integers_map_iff e
        ((twoChartModel hF hx).toPlace (k := k) (p : _))).mpr
        (by rw [e.symm_apply_apply]; exact a.2)⟩
      invFun := fun b ↦ ⟨e.symm b.1, (Place.mem_integers_map_iff e
        ((twoChartModel hF hx).toPlace (k := k) (p : _))).mp (hP.symm ▸ b.2)⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }) fun c ↦ Subtype.ext (e.commutes c))

private theorem coe_stalkEquivPlaceIntegers (P : Place k F)
    (a : (twoChartModel hF hx).presheaf.stalk
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx)) :
    (stalkEquivPlaceIntegers hF hx hxt P a : F) =
      twoChartModel.functionFieldEquiv hxt
        (algebraMap ((twoChartModel hF hx).presheaf.stalk _)
          (twoChartModel hF hx).functionField a) := by
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm P
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  change twoChartModel.functionFieldEquiv hxt
      (((twoChartModel hF hx).stalkToPlaceIntegersAlgEquiv (k := k) (p : _) a :
          ((twoChartModel hF hx).toPlace (k := k) (p : _)).integers) : _) = _
  rw [Scheme.coe_stalkToPlaceIntegersAlgEquiv]

private theorem projMorphismOfTuple_eq_chart_closedPoint {i₀ i : Fin (n + 1)}
    (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0) (P : Place k F)
    (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) :
    projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) =
      (projectiveSpaceChartι k n i) ((projectiveSpaceChartIsoSpec k n i).inv
        (Spec.map (CommRingCat.ofHom
          ((stalkEquivPlaceIntegers hF hx hxt P).symm.toAlgHom.comp
            (placeChartEvalAlgHom s P i hreg)).toRingHom) (IsLocalRing.closedPoint _))) := by
  let X := twoChartModel hF hx; let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm P
  let R := X.presheaf.stalk (p : X)
  let α : MvPolynomial (Fin n) k →ₐ[k] R :=
    (stalkEquivPlaceIntegers hF hx hxt P).symm.toAlgHom.comp (placeChartEvalAlgHom s P i hreg)
  let _ : (Spec R).Over (Spec (.of k)) := { hom := X.fromSpecStalk (p : X) ≫ (X ↘ Spec (.of k)) }
  have : (X.fromSpecStalk (p : X) ≫ projMorphismOfTuple hF hx hxt s i₀).IsOver (Spec (.of k)) :=
    ⟨by rw [Category.assoc, comp_over (projMorphismOfTuple hF hx hxt s i₀) (Spec (.of k))]; rfl⟩
  have : (Spec.map (CommRingCat.ofHom α.toRingHom) ≫
      (projectiveSpaceChartIsoSpec k n i).inv ≫ projectiveSpaceChartι k n i).IsOver
      (Spec (.of k)) := ⟨by
    rw [Category.assoc, Category.assoc, comp_over (projectiveSpaceChartι k n i) (Spec (.of k)),
      comp_over (projectiveSpaceChartIsoSpec k n i).inv (Spec (.of k)), specOverSpec_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change _ = X.fromSpecStalk (p : X) ≫ (X ↘ Spec (.of k))
    rw [X.fromSpecStalk_comp_over (k := k) (p : X)]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext α.commutes))⟩
  have hηp : genericPoint X ⤳ (p : X) := (genericPoint_spec X).specializes (Set.mem_univ _)
  let ιη : Spec X.functionField ⟶ Spec R := Spec.map (X.presheaf.stalkSpecializes hηp)
  have : IsDominant ιη := ⟨by
    change DenseRange (PrimeSpectrum.comap (X.presheaf.stalkSpecializes hηp).hom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    change RingHom.ker (algebraMap R X.functionField) ≤ nilradical R
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R X.functionField)]
    exact bot_le⟩
  have hmor : X.fromSpecStalk (p : X) ≫ projMorphismOfTuple hF hx hxt s i₀ =
      Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        (projectiveSpaceChartIsoSpec k n i).inv ≫ projectiveSpaceChartι k n i := by
    refine ext_of_isDominant_of_isSeparated' (Spec (.of k)) ιη ?_
    rw [← Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk hηp,
      fromSpecStalk_projMorphismOfTuple, genericProjMap_eq_of_ne_zero hF hx hxt s hs₀ hsi,
      genericProjMap_def, ← Category.assoc ιη, ← Spec.map_comp]
    congr 2; apply CommRingCat.hom_ext; ext j
    · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chartEvalAlgHom_def, α, AlgHom.comp_apply,
        placeChartEvalAlgHom_def, MvPolynomial.aeval_C]
      change algebraMap k X.functionField j = algebraMap R X.functionField
        ((stalkEquivPlaceIntegers hF hx hxt P).symm (algebraMap k P.integers j))
      rw [AlgEquiv.commutes]; exact IsScalarTower.algebraMap_apply k R X.functionField j
    · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chartEvalAlgHom_X]
      apply (twoChartModel.functionFieldEquiv hxt).injective; rw [AlgEquiv.apply_symm_apply]
      change _ = twoChartModel.functionFieldEquiv hxt (algebraMap R X.functionField (α _))
      rw [← coe_stalkEquivPlaceIntegers hF hx hxt P]; simp [α]
  have h := congrArg (fun f : Spec R ⟶ _ ↦ f.base (IsLocalRing.closedPoint _)) hmor
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp] at h
  change (projMorphismOfTuple hF hx hxt s i₀)
    (X.fromSpecStalk (p : _) (IsLocalRing.closedPoint _)) = _ at h
  rwa [Scheme.fromSpecStalk_closedPoint] at h
/-- If every `s j / s i ∈ P.integers`, then `projMorphismOfTuple` maps `p_P` into chart `i`. -/
theorem projMorphismOfTuple_mem_basicOpen {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    (P : Place k F) (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) :
    projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) ∈
      projectiveSpaceBasicOpen k n i := by
  rw [← opensRange_projectiveSpaceChartι k n i]
  exact ⟨_, (projMorphismOfTuple_eq_chart_closedPoint hF hx hxt s hs₀ hsi P hreg).symm⟩
/-- Explicit prime ideal of `projMorphismOfTuple (p_P)` in `Spec k[Y₀, …, Yₙ₋₁]`. -/
theorem chartIsoSpec_projMorphismOfTuple_asIdeal {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0) (P : Place k F) (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) :
    ((projectiveSpaceChartIsoSpec k n i).hom
        ⟨projMorphismOfTuple hF hx hxt s i₀
            ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx),
          projMorphismOfTuple_mem_basicOpen hF hx hxt s hs₀ hsi P hreg⟩).asIdeal =
      RingHom.ker ((IsLocalRing.residue P.integers).comp
        (placeChartEvalAlgHom s P i hreg).toRingHom) := by
  let eP := stalkEquivPlaceIntegers hF hx hxt P
  let α : MvPolynomial (Fin n) k →ₐ[k] _ := eP.symm.toAlgHom.comp (placeChartEvalAlgHom s P i hreg)
  let pt : (projectiveSpaceBasicOpen k n i : Scheme.{u}) :=
    ⟨projMorphismOfTuple hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx),
      projMorphismOfTuple_mem_basicOpen hF hx hxt s hs₀ hsi P hreg⟩
  have hsub : pt = (projectiveSpaceChartIsoSpec k n i).inv
      (Spec.map (CommRingCat.ofHom α.toRingHom) (IsLocalRing.closedPoint _)) :=
    (projectiveSpaceChartι k n i).isOpenEmbedding.injective
      (projMorphismOfTuple_eq_chart_closedPoint hF hx hxt s hs₀ hsi P hreg)
  have hpt : (projectiveSpaceChartIsoSpec k n i).hom pt =
      Spec.map (CommRingCat.ofHom α.toRingHom) (IsLocalRing.closedPoint _) := by
    rw [hsub, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  change ((projectiveSpaceChartIsoSpec k n i).hom pt).asIdeal = _
  rw [hpt]; ext f; change α f ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← RingHom.mem_ker, IsLocalRing.ker_residue, IsLocalRing.mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  exact ⟨fun hu ↦ by simpa [α] using hu.map eP.toRingHom,
    fun hu ↦ by simpa [α] using hu.map eP.symm.toRingHom⟩
/-- **Fiber comparison on a chart**: two places regular in chart `i` have the same image in `ℙⁿ`
iff their residue evaluation homomorphisms have the same kernel. -/
theorem projMorphismOfTuple_eq_iff_ker_eq {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    (P P' : Place k F) (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers)
    (hreg' : ∀ j : Fin (n + 1), s j / s i ∈ P'.integers) :
    projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) =
      projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace hxt).symm P' : twoChartModel hF hx) ↔
      RingHom.ker ((IsLocalRing.residue P.integers).comp
        (placeChartEvalAlgHom s P i hreg).toRingHom) =
      RingHom.ker ((IsLocalRing.residue P'.integers).comp
        (placeChartEvalAlgHom s P' i hreg').toRingHom) := by
  rw [← chartIsoSpec_projMorphismOfTuple_asIdeal hF hx hxt s hs₀ hsi P hreg,
    ← chartIsoSpec_projMorphismOfTuple_asIdeal hF hx hxt s hs₀ hsi P' hreg']
  exact ⟨fun h ↦ by congr 2; exact Subtype.ext h, fun h ↦ congrArg Subtype.val
    ((projectiveSpaceChartIsoSpec k n i).hom.isOpenEmbedding.injective (PrimeSpectrum.ext h))⟩
/-- **Rational-point fiber comparison** on chart `i`. -/
theorem projMorphismOfTuple_eq_iff_residue_eq {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0) (P P' : Place k F) (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers)
    (hreg' : ∀ j : Fin (n + 1), s j / s i ∈ P'.integers) (r r' : Fin n → k)
    (hr : ∀ j : Fin n, IsLocalRing.residue P.integers
        ⟨s (i.succAbove j) / s i, hreg (i.succAbove j)⟩ = algebraMap k P.ResidueField (r j))
    (hr' : ∀ j : Fin n, IsLocalRing.residue P'.integers
        ⟨s (i.succAbove j) / s i, hreg' (i.succAbove j)⟩ = algebraMap k P'.ResidueField (r' j)) :
    projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) =
      projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace hxt).symm P' : twoChartModel hF hx) ↔
      ∀ j : Fin n, r j = r' j := by
  have hker : ∀ (Q : Place k F) (hQ : ∀ j, s j / s i ∈ Q.integers) (u : Fin n → k)
      (_ : ∀ j, IsLocalRing.residue Q.integers ⟨s (i.succAbove j) / s i, hQ (i.succAbove j)⟩ =
        algebraMap k Q.ResidueField (u j)),
      RingHom.ker ((IsLocalRing.residue Q.integers).comp
        (placeChartEvalAlgHom s Q i hQ).toRingHom) =
      RingHom.ker (MvPolynomial.aeval u : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom := by
    intro Q hQ u hu
    have hcomp : (IsLocalRing.residue Q.integers).comp (placeChartEvalAlgHom s Q i hQ).toRingHom =
        (algebraMap k Q.ResidueField).comp (MvPolynomial.aeval u).toRingHom := by
      ext j
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          placeChartEvalAlgHom_def, MvPolynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply k Q.integers Q.ResidueField j).symm
      · simpa [placeChartEvalAlgHom_X] using hu j
    rw [hcomp]; ext f; simp only [RingHom.mem_ker, RingHom.comp_apply]
    exact map_eq_zero_iff (algebraMap k Q.ResidueField) (algebraMap k Q.ResidueField).injective
  rw [projMorphismOfTuple_eq_iff_ker_eq hF hx hxt s hs₀ hsi P P' hreg hreg',
    hker P hreg r hr, hker P' hreg' r' hr']
  refine ⟨fun h j ↦ ?_, fun h ↦ by rw [funext h]⟩
  have hmem : MvPolynomial.X j - MvPolynomial.C (r j) ∈
      RingHom.ker (MvPolynomial.aeval r : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom := by
    simp [RingHom.mem_ker]
  rw [h, RingHom.mem_ker] at hmem; exact (sub_eq_zero.mp (by simpa using hmem)).symm

end ImageCurveAndCharts

section BirationalNormalizationAndStalks

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The affine coordinate `k`-subalgebra `k[s_{i.succAbove 0}/s_i, …, s_{i.succAbove (n-1)}/s_i]`
inside `F`. -/
def chartSubalgebra {n : ℕ} (s : Fin (n + 1) → F) (i : Fin (n + 1)) : Subalgebra k F :=
  Algebra.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i)
/-- Definitional unfolding of `chartSubalgebra`. -/
theorem chartSubalgebra_def {n : ℕ} (s : Fin (n + 1) → F) (i : Fin (n + 1)) :
    chartSubalgebra (k := k) s i =
      Algebra.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) := by rfl
/-- Each affine coordinate ratio belongs to `chartSubalgebra`. -/
theorem div_mem_chartSubalgebra {n : ℕ} (s : Fin (n + 1) → F) (i : Fin (n + 1)) (j : Fin n) :
    s (i.succAbove j) / s i ∈ chartSubalgebra (k := k) s i :=
  Algebra.subset_adjoin ⟨j, rfl⟩

variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
  {n : ℕ} (s : Fin (n + 1) → F)

/-- The `i`-th standard affine chart open `ιC⁻¹(D₊(Zᵢ))` on `imageCurve hF hx hxt s i₀`. -/
def chartOpenOnImageCurve (i₀ i : Fin (n + 1)) : (imageCurve hF hx hxt s i₀).Opens :=
  imageCurveι hF hx hxt s i₀ ⁻¹ᵁ projectiveSpaceBasicOpen k n i
/-- Definitional unfolding of `chartOpenOnImageCurve`. -/
theorem chartOpenOnImageCurve_def (i₀ i : Fin (n + 1)) :
    chartOpenOnImageCurve hF hx hxt s i₀ i =
      imageCurveι hF hx hxt s i₀ ⁻¹ᵁ projectiveSpaceBasicOpen k n i := by rfl
/-- Each standard chart open on `imageCurve` is affine. -/
theorem isAffineOpen_chartOpenOnImageCurve (i₀ i : Fin (n + 1)) :
    IsAffineOpen (chartOpenOnImageCurve hF hx hxt s i₀ i) :=
  (isAffineOpen_projectiveSpaceBasicOpen k n i).preimage (imageCurveι hF hx hxt s i₀)

/-- The canonical injective `k`-algebra embedding `K(C) → F`. -/
def imageCurveFunctionFieldHom (i₀ : Fin (n + 1)) :
    (imageCurve hF hx hxt s i₀).functionField →ₐ[k] F :=
  (twoChartModel.functionFieldEquiv hxt).toAlgHom.comp
    ((toImageCurve hF hx hxt s i₀).functionFieldAlgHom k)
/-- Definitional unfolding of `imageCurveFunctionFieldHom`. -/
theorem imageCurveFunctionFieldHom_def (i₀ : Fin (n + 1)) :
    imageCurveFunctionFieldHom hF hx hxt s i₀ =
      (twoChartModel.functionFieldEquiv hxt).toAlgHom.comp
        ((toImageCurve hF hx hxt s i₀).functionFieldAlgHom k) := by rfl
/-- Evaluation of `imageCurveFunctionFieldHom`. -/
@[simp] theorem imageCurveFunctionFieldHom_apply (i₀ : Fin (n + 1))
    (a : (imageCurve hF hx hxt s i₀).functionField) :
    imageCurveFunctionFieldHom hF hx hxt s i₀ a =
      twoChartModel.functionFieldEquiv hxt
        ((toImageCurve hF hx hxt s i₀).functionFieldAlgHom k a) := by rfl
/-- `imageCurveFunctionFieldHom` is injective. -/
theorem imageCurveFunctionFieldHom_injective (i₀ : Fin (n + 1)) :
    Function.Injective (imageCurveFunctionFieldHom hF hx hxt s i₀) :=
  (imageCurveFunctionFieldHom hF hx hxt s i₀).toRingHom.injective

private theorem genericPoint_mem_preimage_basicOpen {i₀ i : Fin (n + 1)}
    (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0) :
    genericPoint (twoChartModel hF hx) ∈
      projMorphismOfTuple hF hx hxt s i₀ ⁻¹ᵁ projectiveSpaceBasicOpen k n i := by
  change projMorphismOfTuple hF hx hxt s i₀ (genericPoint (twoChartModel hF hx)) ∈
    projectiveSpaceBasicOpen k n i
  have h := congrArg (fun f : Spec ((twoChartModel hF hx).presheaf.stalk
      (genericPoint (twoChartModel hF hx))) ⟶ _ ↦ f.base (IsLocalRing.closedPoint _))
    ((fromSpecStalk_projMorphismOfTuple hF hx hxt s i₀).trans
      (genericProjMap_eq_of_ne_zero hF hx hxt s hs₀ hsi))
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp] at h
  change (projMorphismOfTuple hF hx hxt s i₀)
    ((twoChartModel hF hx).fromSpecStalk _ (IsLocalRing.closedPoint _)) = _ at h
  rw [Scheme.fromSpecStalk_closedPoint] at h
  rw [← opensRange_projectiveSpaceChartι k n i]; exact ⟨_, h.symm⟩

/-- When `s i₀ ≠ 0` and `s i ≠ 0`, the `i`-th standard chart open on `imageCurve` is nonempty. -/
theorem nonempty_chartOpenOnImageCurve {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0) :
    Nonempty (chartOpenOnImageCurve hF hx hxt s i₀ i) := by
  refine ⟨⟨toImageCurve hF hx hxt s i₀ (genericPoint (twoChartModel hF hx)), ?_⟩⟩
  change imageCurveι hF hx hxt s i₀
    (toImageCurve hF hx hxt s i₀ (genericPoint (twoChartModel hF hx))) ∈
    projectiveSpaceBasicOpen k n i
  rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
  exact genericPoint_mem_preimage_basicOpen hF hx hxt s hs₀ hsi

private theorem germToFunctionField_projMorphismOfTuple_chartRingEquiv {i₀ i : Fin (n + 1)}
    (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    [Nonempty (projMorphismOfTuple hF hx hxt s i₀ ⁻¹ᵁ projectiveSpaceBasicOpen k n i)]
    (p : MvPolynomial (Fin n) k) :
    twoChartModel.functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField _
        ((projMorphismOfTuple hF hx hxt s i₀).app (projectiveSpaceBasicOpen k n i)
          (projectiveSpaceChartRingEquiv k n i p))) =
      MvPolynomial.aeval (fun j : Fin n ↦ s (i.succAbove j) / s i) p := by
  let X := twoChartModel hF hx; let U := projectiveSpaceBasicOpen k n i
  let Φ := projMorphismOfTuple hF hx hxt s i₀; let eU := projectiveSpaceChartIsoSpec k n i
  let ιU := projectiveSpaceChartι k n i; let rU := projectiveSpaceChartRingEquiv k n i
  let f : CommRingCat.of (MvPolynomial (Fin n) k) ⟶ X.functionField :=
    CommRingCat.ofHom (chartEvalAlgHom hF hx hxt s i).toRingHom
  let Ψ := Spec.map f ≫ eU.inv ≫ ιU
  have hη : genericPoint X ∈ Φ ⁻¹ᵁ U := genericPoint_mem_preimage_basicOpen hF hx hxt s hs₀ hsi
  have hspec : X.fromSpecStalk (genericPoint X) ≫ Φ = Ψ :=
    (fromSpecStalk_projMorphismOfTuple hF hx hxt s i₀).trans
      (genericProjMap_eq_of_ne_zero hF hx hxt s hs₀ hsi)
  have hpre1 : (X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ (Φ ⁻¹ᵁ U) = ⊤ :=
    TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη
  have h1 : (X.fromSpecStalk (genericPoint X) ≫ Φ).appLE U ⊤
      (by rw [Scheme.Hom.comp_preimage, hpre1]) =
      Ψ.appLE U ⊤ (by rw [← hspec, Scheme.Hom.comp_preimage, hpre1]) := by congr! 1
  have hLHS : (X.fromSpecStalk (genericPoint X) ≫ Φ).appLE U ⊤
      (by rw [Scheme.Hom.comp_preimage, hpre1]) =
      Φ.app U ≫ X.germToFunctionField (Φ ⁻¹ᵁ U) ≫ (Scheme.ΓSpecIso X.functionField).inv := by
    rw [Scheme.Hom.comp_appLE]; dsimp only [Scheme.Hom.appLE]; rw [Scheme.fromSpecStalk_app hη]
    simp only [Category.assoc]; refine congrArg (Φ.app U ≫ X.germToFunctionField (Φ ⁻¹ᵁ U) ≫ ·) ?_
    rw [← Category.comp_id (Scheme.ΓSpecIso X.functionField).inv, Category.assoc,
      ← Functor.map_comp]; congr 1
  have hι_top : ιU ⁻¹ᵁ U = ⊤ := by
    dsimp only [ιU, U]; rw [projectiveSpaceChartι_def, Scheme.Opens.ι_preimage_self]
  have hι_appLE : ιU.appLE U ⊤ (le_of_eq hι_top.symm) = U.topIso.inv := by
    dsimp only [ιU, U]
    simp only [projectiveSpaceChartι_def, Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    exact congrArg (projectiveSpace k n).presheaf.map
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  have hRHS : Ψ.appLE U ⊤ (by rw [← hspec, Scheme.Hom.comp_preimage, hpre1]) =
      U.topIso.inv ≫ eU.inv.appTop ≫ (Spec.map f).appTop := by
    dsimp only [Ψ]
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map f) (eU.inv ≫ ιU) U ⊤ ⊤
      (by rw [Scheme.Hom.comp_preimage, hι_top]; exact le_rfl) le_top,
      ← Scheme.Hom.appLE_comp_appLE eU.inv ιU U ⊤ ⊤ (le_of_eq hι_top.symm) le_top, hι_appLE,
      Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
      Category.assoc]; congr! 2
  have hcomp : ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).hom ≫
      CommRingCat.ofHom rU.toRingHom ≫ U.topIso.inv) ≫ eU.inv.appTop = 𝟙 _ := by
    dsimp only [eU, U, rU]; rw [← projectiveSpaceChartIsoSpec_hom_appTop k n i]
    change (projectiveSpaceChartIsoSpec k n i).hom.appTop ≫
      (projectiveSpaceChartIsoSpec k n i).inv.appTop = 𝟙 _
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  have hinv_app : U.topIso.inv ≫ eU.inv.appTop =
      CommRingCat.ofHom rU.symm.toRingHom ≫
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv := by
    have h3 : CommRingCat.ofHom rU.symm.toRingHom ≫ CommRingCat.ofHom rU.toRingHom =
        𝟙 Γ(projectiveSpace k n, U) := by
      rw [← CommRingCat.ofHom_comp]; exact CommRingCat.hom_ext (RingHom.ext rU.apply_symm_apply)
    rw [← Category.id_comp (U.topIso.inv ≫ eU.inv.appTop), ← h3, Category.assoc,
      ← Iso.inv_hom_id_assoc (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k)))
        (CommRingCat.ofHom rU.toRingHom ≫ _)]
    simp only [Category.assoc] at hcomp ⊢; rw [hcomp, Category.comp_id]
  have htot : Φ.app U ≫ X.germToFunctionField (Φ ⁻¹ᵁ U) =
      CommRingCat.ofHom rU.symm.toRingHom ≫ f := by
    have h1 := congrArg (· ≫ (Scheme.ΓSpecIso X.functionField).hom)
      ((hLHS.symm.trans h1).trans hRHS)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
    have hnat := Scheme.ΓSpecIso_naturality f; rw [← Iso.eq_comp_inv] at hnat
    rw [h1, ← Category.assoc U.topIso.inv, hinv_app, hnat]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have h1' := congrArg (fun φ ↦ φ (rU p)) (congrArg CommRingCat.Hom.hom htot)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, f] at h1'
  change twoChartModel.functionFieldEquiv hxt (X.germToFunctionField (Φ ⁻¹ᵁ U) (Φ.app U (rU p))) = _
  rw [h1']; clear h1'; change twoChartModel.functionFieldEquiv hxt
    (chartEvalAlgHom hF hx hxt s i (rU.symm (rU p))) = _
  rw [RingEquiv.symm_apply_apply]
  induction p using MvPolynomial.induction_on with
  | C c => simp only [chartEvalAlgHom_def, MvPolynomial.aeval_C, AlgEquiv.commutes]
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q j hq => simp [map_mul, hq, chartEvalAlgHom_X]

/-- The sections of `imageCurve` over the `i`-th standard affine chart map into `F` with image
equal to `chartSubalgebra s i`. -/
theorem mem_range_germToFunctionField_chartOpen_iff {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0) (f : F) :
    have : Nonempty (chartOpenOnImageCurve hF hx hxt s i₀ i) :=
      nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
    f ∈ chartSubalgebra (k := k) s i ↔
      ∃ a : Γ(imageCurve hF hx hxt s i₀, chartOpenOnImageCurve hF hx hxt s i₀ i),
        imageCurveFunctionFieldHom hF hx hxt s i₀
          ((imageCurve hF hx hxt s i₀).germToFunctionField _ a) = f := by
  let X := twoChartModel hF hx; let C := imageCurve hF hx hxt s i₀
  let ν := toImageCurve hF hx hxt s i₀; let ιC := imageCurveι hF hx hxt s i₀
  let U := projectiveSpaceBasicOpen k n i; let rU := projectiveSpaceChartRingEquiv k n i
  have : Nonempty (ιC ⁻¹ᵁ U) := nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
  have hηΦ : genericPoint X ∈ projMorphismOfTuple hF hx hxt s i₀ ⁻¹ᵁ U :=
    genericPoint_mem_preimage_basicOpen hF hx hxt s hs₀ hsi
  have : Nonempty (projMorphismOfTuple hF hx hxt s i₀ ⁻¹ᵁ U) := ⟨⟨genericPoint X, hηΦ⟩⟩
  have hpull : ∀ p : MvPolynomial (Fin n) k, imageCurveFunctionFieldHom hF hx hxt s i₀
        (C.germToFunctionField (ιC ⁻¹ᵁ U) (ιC.app U (rU p))) =
      MvPolynomial.aeval (fun j : Fin n ↦ s (i.succAbove j) / s i) p := fun p ↦ by
    rw [imageCurveFunctionFieldHom_apply, ν.functionFieldAlgHom_apply k]
    have hgt := congrArg (fun φ ↦ φ (ιC.app U (rU p)))
      (congrArg CommRingCat.Hom.hom (ν.germToFunctionField_functionFieldMap (ιC ⁻¹ᵁ U)))
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hgt
    rw [hgt, ← germToFunctionField_projMorphismOfTuple_chartRingEquiv hF hx hxt s hs₀ hsi p]
    refine congrArg (twoChartModel.functionFieldEquiv hxt) ?_
    have hpre_eq : projMorphismOfTuple hF hx hxt s i₀ ⁻¹ᵁ U = ν ⁻¹ᵁ (ιC ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage, toImageCurve_comp_imageCurveι]
    have happ := congrArg (fun φ ↦ φ (rU p)) (congrArg ConcreteCategory.hom
      (Scheme.Hom.congr_app (toImageCurve_comp_imageCurveι hF hx hxt s i₀) U))
    change X.germToFunctionField (ν ⁻¹ᵁ (ιC ⁻¹ᵁ U)) ((ν ≫ ιC).app U (rU p)) = _
    rw [happ]
    exact TopCat.Presheaf.germ_res_apply X.presheaf (eqToHom hpre_eq) (genericPoint X) hηΦ _
  dsimp only [chartOpenOnImageCurve]; rw [chartSubalgebra_def, Algebra.adjoin_range_eq_range_aeval]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨ιC.app U (rU p), hp ▸ hpull p⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := ιC.app_surjective U (isAffineOpen_projectiveSpaceBasicOpen k n i) a
  rw [← RingEquiv.apply_symm_apply rU g] at ha; exact ⟨rU.symm g, (hpull _).symm.trans ha⟩

/-- In the birational case, `imageCurveFunctionFieldHom` is a `k`-algebra isomorphism `K(C) ≃ F`. -/
def imageCurveFunctionFieldEquiv {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤) :
    (imageCurve hF hx hxt s i₀).functionField ≃ₐ[k] F :=
  AlgEquiv.ofBijective (imageCurveFunctionFieldHom hF hx hxt s i₀)
    ⟨imageCurveFunctionFieldHom_injective hF hx hxt s i₀, fun y ↦ by
      have htop : (imageCurveFunctionFieldHom hF hx hxt s i₀).fieldRange = ⊤ := by
        rw [eq_top_iff, ← hbir, IntermediateField.adjoin_le_iff]; rintro _ ⟨j, rfl⟩
        have := nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
        obtain ⟨a, ha⟩ := (mem_range_germToFunctionField_chartOpen_iff hF hx hxt s hs₀ hsi
          (s (i.succAbove j) / s i)).mp (div_mem_chartSubalgebra s i j)
        exact ⟨(imageCurve hF hx hxt s i₀).germToFunctionField _ a, ha⟩
      have hy : y ∈ (⊤ : IntermediateField k F) := trivial; rwa [← htop] at hy⟩
/-- Evaluation of `imageCurveFunctionFieldEquiv`. -/
@[simp] theorem imageCurveFunctionFieldEquiv_apply {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    (a : (imageCurve hF hx hxt s i₀).functionField) :
    imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir a =
      imageCurveFunctionFieldHom hF hx hxt s i₀ a := by rfl
/-- In the birational case, `imageCurve` is a curve over `k` (`IsCurveOver k`). -/
theorem isCurveOver_imageCurve {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤) :
    (imageCurve hF hx hxt s i₀).IsCurveOver k := by
  refine ⟨?_⟩
  rw [topologicalKrullDim_eq_toNat_trdeg_functionField k,
    (imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir).trdeg_eq, hF.trdeg_eq_one]; simp
/-- In the birational case, if `k` is integrally closed in `F`, then it is in `K(imageCurve)`. -/
theorem isIntegrallyClosedIn_imageCurve_functionField {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    (hk : IsIntegrallyClosedIn k F) :
    IsIntegrallyClosedIn k (imageCurve hF hx hxt s i₀).functionField :=
  (imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir).isIntegrallyClosedIn.mpr hk

private theorem isClosed_singleton_of_ne_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) {p : X} (hp : p ≠ genericPoint X) : IsClosed ({p} : Set X) :=
  TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (fun y ↦ by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim)
    ((TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim).mpr hp)

private theorem toImageCurve_ne_genericPoint_of_birational {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    (p : CodimensionOnePoint (twoChartModel hF hx)) :
    toImageCurve hF hx hxt s i₀ (p : twoChartModel hF hx) ≠
      genericPoint (imageCurve hF hx hxt s i₀) := by
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  let _ := instIsOverToImageCurve hF hx hxt s i₀; let P := twoChartModel.equivPlace hxt p
  obtain ⟨t, _, htord⟩ := P.exists_ne_zero_ord_eq (-1)
  have ht_notMem : t ∉ P.integers := by rw [P.mem_integers_iff_ord_nonneg, htord]; omega
  let eC := imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir
  refine (toImageCurve hF hx hxt s i₀).ne_genericPoint_of_functionFieldMap_notMem_toPlace_integers
    (k := k) (p : twoChartModel hF hx) (z := eC.symm t) fun hmem ↦ ?_
  apply ht_notMem; dsimp only [P]
  rw [twoChartModel.equivPlace_apply hxt p, Place.mem_integers_map_iff]
  have hval : (twoChartModel.functionFieldEquiv hxt).symm t =
      (toImageCurve hF hx hxt s i₀).functionFieldMap (eC.symm t) :=
    (twoChartModel.functionFieldEquiv hxt).injective (by
      rw [AlgEquiv.apply_symm_apply, ← (toImageCurve hF hx hxt s i₀).functionFieldAlgHom_apply k,
        ← imageCurveFunctionFieldHom_apply]; exact (eC.apply_symm_apply t).symm)
  rwa [hval]

private theorem finite_of_isClosed_of_genericPoint_notMem {X : Scheme.{u}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hZ : IsClosed Z) (hη : genericPoint X ∉ Z) : Z.Finite := by
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine Set.Finite.sUnion hSf fun T hT ↦ ?_
  obtain ⟨g, hg⟩ : ∃ g : X, IsGenericPoint g T :=
    ⟨_, (hSc T hT).closure_eq ▸ (hSi T hT).isGenericPoint_genericPoint_closure⟩
  have hcl := isClosed_singleton_of_ne_genericPoint hX
    (fun h ↦ hη (Set.subset_sUnion_of_mem hT (h ▸ hg.mem)))
  rw [show T = {g} by rw [← hg.def, hcl.closure_eq]]; exact Set.finite_singleton g

/-- In the birational case, `toImageCurve : twoChartModel hF hx ⟶ imageCurve` is finite. -/
theorem isFinite_toImageCurve {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤) :
    IsFinite (toImageCurve hF hx hxt s i₀) := by
  let X := twoChartModel hF hx; let C := imageCurve hF hx hxt s i₀
  let ν := toImageCurve hF hx hxt s i₀
  have : C.IsCurveOver k := isCurveOver_imageCurve hF hx hxt s hs₀ hsi hbir
  have : IsNoetherian X := twoChartModel.isNoetherian
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian (k := k) (X := C)
  have hXdim : topologicalKrullDim X ≤ 1 := (twoChartModel.topologicalKrullDim_eq_one hxt).le
  have hCdim : topologicalKrullDim C ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := C)).le
  have : LocallyQuasiFinite ν := LocallyQuasiFinite.of_finite_preimage_singleton ν fun q ↦ by
    by_cases hq : q = genericPoint C
    · subst hq; refine (Set.finite_singleton (genericPoint X)).subset fun p hp ↦ ?_
      by_contra hpne
      exact toImageCurve_ne_genericPoint_of_birational hF hx hxt s hs₀ hsi hbir ⟨p,
        (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hXdim).mpr hpne⟩ hp
    · refine finite_of_isClosed_of_genericPoint_notMem hXdim
        ((isClosed_singleton_of_ne_genericPoint hCdim hq).preimage ν.continuous) ?_
      change ¬ ν (genericPoint X) = q
      rw [Scheme.Hom.genericPoint_eq_of_isDominant ν]; exact Ne.symm hq
  exact IsFinite.of_isProper_of_locallyQuasiFinite ν

include hxt in
private theorem twoChartModel_isIntegrallyClosed_stalk (p : twoChartModel hF hx) :
    IsIntegrallyClosed ((twoChartModel hF hx).presheaf.stalk p) := by
  by_cases hp : p = genericPoint (twoChartModel hF hx); · subst hp; infer_instance
  · have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx)
      ⟨p, (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
        (twoChartModel.topologicalKrullDim_eq_one hxt).le).mpr hp⟩
    infer_instance

/-- In the birational case, `twoChartModel hF hx` is isomorphic over `imageCurve` to its
normalization. -/
def twoChartModelIsoNormalization {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤) :
    twoChartModel hF hx ≅
      ((imageCurve hF hx hxt s i₀).fromSpecStalk
        (genericPoint (imageCurve hF hx hxt s i₀))).normalization :=
  let X := twoChartModel hF hx; let C := imageCurve hF hx hxt s i₀
  let ν := toImageCurve hF hx hxt s i₀
  have : IsFinite ν := isFinite_toImageCurve hF hx hxt s hs₀ hsi hbir
  let fX := X.fromSpecStalk (genericPoint X) ≫ ν; let fC := C.fromSpecStalk (genericPoint C)
  have : IsIso (fX.normalizationDesc (X.fromSpecStalk (genericPoint X)) ν rfl) :=
    TauCeti.AlgebraicGeometry.isIso_normalizationDesc_fromSpecStalk_genericPoint
      (twoChartModel_isIntegrallyClosed_stalk hF hx hxt) ν
  let eK : C.functionField ≃ₐ[k] X.functionField :=
    (imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir).trans
      (twoChartModel.functionFieldEquiv hxt).symm
  let eIso : C.functionField ≅ X.functionField := eK.toRingEquiv.toCommRingCatIso
  have heIso : eIso.hom = ν.functionFieldMap := CommRingCat.hom_ext (RingHom.ext fun a ↦ by
    change (twoChartModel.functionFieldEquiv hxt).symm
      (imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir a) = ν.functionFieldMap a
    rw [imageCurveFunctionFieldEquiv_apply, imageCurveFunctionFieldHom_apply,
      ν.functionFieldAlgHom_apply k, AlgEquiv.symm_apply_apply])
  let φ : Spec X.functionField ⟶ Spec C.functionField := Spec.map ν.functionFieldMap
  let ψ : Spec C.functionField ⟶ Spec X.functionField := Spec.map eIso.inv
  have hφ : φ = Spec.map eIso.hom := congrArg Spec.map heIso.symm
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    rw [hφ]; change Spec.map eIso.hom ≫ Spec.map eIso.inv = 𝟙 _
    rw [← Spec.map_comp, eIso.inv_hom_id, Spec.map_id]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    rw [hφ]; change Spec.map eIso.inv ≫ Spec.map eIso.hom = 𝟙 _
    rw [← Spec.map_comp, eIso.hom_inv_id, Spec.map_id]
  have hφf : φ ≫ fC = fX := ν.SpecMap_functionFieldMap_fromSpecStalk
  (asIso (fX.normalizationDesc (X.fromSpecStalk (genericPoint X)) ν rfl)).symm ≪≫
    { hom := fX.normalizationMap fC φ hφf
      inv := fC.normalizationMap fX ψ (by rw [← hφf, ← Category.assoc, hψφ, Category.id_comp])
      hom_inv_id := by rw [Scheme.Hom.normalizationMap_comp, ← fX.normalizationMap_id]; congr 1
      inv_hom_id := by rw [Scheme.Hom.normalizationMap_comp, ← fC.normalizationMap_id]; congr 1 }
/-- `twoChartModelIsoNormalization` commutes with the morphisms to `imageCurve`. -/
theorem twoChartModelIsoNormalization_hom_fromNormalization {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤) :
    (twoChartModelIsoNormalization hF hx hxt s hs₀ hsi hbir).hom ≫
        ((imageCurve hF hx hxt s i₀).fromSpecStalk
          (genericPoint (imageCurve hF hx hxt s i₀))).fromNormalization =
      toImageCurve hF hx hxt s i₀ := by
  dsimp only [twoChartModelIsoNormalization, Iso.trans_hom, Iso.symm_hom, asIso_inv]
  rw [Category.assoc, Scheme.Hom.normalizationMap_fromNormalization, IsIso.inv_comp_eq,
    Scheme.Hom.normalizationDesc_comp]

/-- The local `k`-subalgebra of `F` corresponding to the stalk `𝒪_{C, q}` at `q`. -/
def stalkSubalgebra (i₀ : Fin (n + 1)) (q : imageCurve hF hx hxt s i₀) : Subalgebra k F :=
  ((imageCurveFunctionFieldHom hF hx hxt s i₀).comp
    (IsScalarTower.toAlgHom k ((imageCurve hF hx hxt s i₀).presheaf.stalk q)
      (imageCurve hF hx hxt s i₀).functionField)).range
/-- Definitional unfolding of `stalkSubalgebra`. -/
theorem stalkSubalgebra_def (i₀ : Fin (n + 1)) (q : imageCurve hF hx hxt s i₀) :
    stalkSubalgebra hF hx hxt s i₀ q =
      ((imageCurveFunctionFieldHom hF hx hxt s i₀).comp
        (IsScalarTower.toAlgHom k ((imageCurve hF hx hxt s i₀).presheaf.stalk q)
          (imageCurve hF hx hxt s i₀).functionField)).range := by rfl
/-- Membership characterization for `stalkSubalgebra`. -/
@[simp] theorem mem_stalkSubalgebra_iff (i₀ : Fin (n + 1)) (q : imageCurve hF hx hxt s i₀) (f : F) :
    f ∈ stalkSubalgebra hF hx hxt s i₀ q ↔
      ∃ a : (imageCurve hF hx hxt s i₀).presheaf.stalk q,
        imageCurveFunctionFieldHom hF hx hxt s i₀
          (algebraMap ((imageCurve hF hx hxt s i₀).presheaf.stalk q)
            (imageCurve hF hx hxt s i₀).functionField a) = f := by rfl

/-- Every element of `stalkSubalgebra ... q` is regular at every place `P` lying over `q`. -/
theorem stalkSubalgebra_le_integers (i₀ : Fin (n + 1)) {q : imageCurve hF hx hxt s i₀}
    {P : Place k F}
    (hpq : toImageCurve hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) = q)
    {f : F} (hf : f ∈ stalkSubalgebra hF hx hxt s i₀ q) : f ∈ P.integers := by
  obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff hF hx hxt s i₀ q f).mp hf; subst hpq
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm P
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  let b := (toImageCurve hF hx hxt s i₀).stalkMap (p : twoChartModel hF hx) a
  have hb : (stalkEquivPlaceIntegers hF hx hxt P b : F) =
      imageCurveFunctionFieldHom hF hx hxt s i₀
        (algebraMap ((imageCurve hF hx hxt s i₀).presheaf.stalk _)
          (imageCurve hF hx hxt s i₀).functionField a) := by
    rw [coe_stalkEquivPlaceIntegers, ← Scheme.Hom.functionFieldMap_algebraMap_stalk,
      imageCurveFunctionFieldHom_apply, (toImageCurve hF hx hxt s i₀).functionFieldAlgHom_apply k]
  exact hb ▸ (stalkEquivPlaceIntegers hF hx hxt P b).2
/-- If `P` lies over `q ∈ chartOpenOnImageCurve ... i`, then `chartSubalgebra s i ≤ P.integers`. -/
theorem chartSubalgebra_le_integers_of_mem_chartOpen {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0) {q : imageCurve hF hx hxt s i₀}
    (hq : q ∈ chartOpenOnImageCurve hF hx hxt s i₀ i) {P : Place k F}
    (hpq : toImageCurve hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) = q)
    {a : F} (ha : a ∈ chartSubalgebra (k := k) s i) : a ∈ P.integers := by
  have := nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
  obtain ⟨g, rfl⟩ := (mem_range_germToFunctionField_chartOpen_iff hF hx hxt s hs₀ hsi a).mp ha
  exact stalkSubalgebra_le_integers hF hx hxt s i₀ hpq
    ((mem_stalkSubalgebra_iff hF hx hxt s i₀ q _).mpr
      ⟨(imageCurve hF hx hxt s i₀).presheaf.germ _ q hq g,
        by rw [Scheme.algebraMap_germ_eq_germToFunctionField]⟩)
private theorem notMem_primeIdealOf_chartOpen_iff {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0) {q : imageCurve hF hx hxt s i₀}
    (hq : q ∈ chartOpenOnImageCurve hF hx hxt s i₀ i) {P : Place k F}
    (hpq : toImageCurve hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) = q)
    (g : Γ(imageCurve hF hx hxt s i₀, chartOpenOnImageCurve hF hx hxt s i₀ i)) :
    have : Nonempty (chartOpenOnImageCurve hF hx hxt s i₀ i) :=
      nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
    let hV := isAffineOpen_chartOpenOnImageCurve hF hx hxt s i₀ i
    let val := imageCurveFunctionFieldHom hF hx hxt s i₀
      ((imageCurve hF hx hxt s i₀).germToFunctionField _ g)
    g ∉ (hV.primeIdealOf ⟨q, hq⟩).asIdeal ↔ val ≠ 0 ∧ P.ord val = 0 := by
  intro _ hV val
  let C := imageCurve hF hx hxt s i₀; let V := chartOpenOnImageCurve hF hx hxt s i₀ i
  let ν := toImageCurve hF hx hxt s i₀
  let _ : Algebra Γ(C, V) (C.presheaf.stalk q) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨q, hq⟩
  have : IsLocalization (hV.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl (C.presheaf.stalk q) :=
    hV.isLocalization_stalk ⟨q, hq⟩
  have hunit_iff : g ∉ (hV.primeIdealOf ⟨q, hq⟩).asIdeal ↔ IsUnit (C.presheaf.germ V q hq g) :=
    ⟨fun hg ↦ IsLocalization.map_units (M := (hV.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl)
      (C.presheaf.stalk q) ⟨g, hg⟩, fun hu hg ↦ (IsLocalRing.mem_maximalIdeal _).mp
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff (C.presheaf.stalk q)
          (hV.primeIdealOf ⟨q, hq⟩).asIdeal g).mpr hg) hu⟩
  rw [hunit_iff]; subst hpq
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm P
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  let eP := stalkEquivPlaceIntegers hF hx hxt P
  have hlocHom : IsUnit (C.presheaf.germ V (ν (p : _)) hq g) ↔
      IsUnit (eP (ν.stalkMap (p : _) (C.presheaf.germ V (ν (p : _)) hq g))) := by
    rw [← isUnit_map_iff (ν.stalkMap (p : _)).hom]
    exact ⟨fun hu ↦ hu.map eP.toRingHom, fun hu ↦ by simpa using hu.map eP.symm.toRingHom⟩
  rw [hlocHom]
  have hcoe : (eP (ν.stalkMap (p : _) (C.presheaf.germ V (ν (p : _)) hq g)) : F) = val := by
    rw [coe_stalkEquivPlaceIntegers, ← Scheme.Hom.functionFieldMap_algebraMap_stalk]
    change (twoChartModel.functionFieldEquiv hxt) (ν.functionFieldMap
      (algebraMap (C.presheaf.stalk _) C.functionField (C.presheaf.germ V _ hq g))) = val
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, ← ν.functionFieldAlgHom_apply k]; rfl
  refine ⟨fun hu ↦ ?_, fun ⟨hne, hord⟩ ↦
    (P.isUnit_iff_ord_eq_zero (k := k) (by rwa [hcoe])).mpr (by rwa [hcoe])⟩
  have hne : val ≠ 0 := fun h0 ↦
    not_isUnit_zero (Subtype.ext (hcoe.trans h0 : _ = ((0 : P.integers) : F)) ▸ hu)
  have hord := (P.isUnit_iff_ord_eq_zero (k := k) (by rwa [hcoe])).mp hu
  exact ⟨hne, by rwa [hcoe] at hord⟩

/-- **Stalk localization identification**: for `q ∈ chartOpenOnImageCurve ... i` and `P` over `q`,
`stalkSubalgebra ... q` consists of fractions `a / b` (`a, b ∈ chartSubalgebra s i`,
`P.ord b = 0`). -/
theorem mem_stalkSubalgebra_iff_exists_div {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0) (hsi : s i ≠ 0)
    {q : imageCurve hF hx hxt s i₀} (hq : q ∈ chartOpenOnImageCurve hF hx hxt s i₀ i)
    {P : Place k F}
    (hpq : toImageCurve hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) = q) (f : F) :
    f ∈ stalkSubalgebra hF hx hxt s i₀ q ↔
      ∃ a ∈ chartSubalgebra (k := k) s i, ∃ b ∈ chartSubalgebra (k := k) s i,
        b ≠ 0 ∧ P.ord b = 0 ∧ f = a / b := by
  let C := imageCurve hF hx hxt s i₀; let V := chartOpenOnImageCurve hF hx hxt s i₀ i
  let hV := isAffineOpen_chartOpenOnImageCurve hF hx hxt s i₀ i
  have : Nonempty V := nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
  let φK : C.functionField →+* F := (imageCurveFunctionFieldHom hF hx hxt s i₀).toRingHom
  let φV : Γ(C, V) →+* F := φK.comp (C.germToFunctionField V).hom
  let _ : Algebra Γ(C, V) (C.presheaf.stalk q) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨q, hq⟩
  have : IsLocalization (hV.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl (C.presheaf.stalk q) :=
    hV.isLocalization_stalk ⟨q, hq⟩
  have hφV_stalk : ∀ g : Γ(C, V),
      φK (algebraMap (C.presheaf.stalk q) C.functionField (C.presheaf.germ V q hq g)) = φV g :=
    fun g ↦ by rw [Scheme.algebraMap_germ_eq_germToFunctionField]; rfl
  have hφV_mem : ∀ g : Γ(C, V), φV g ∈ chartSubalgebra (k := k) s i := fun g ↦
    (mem_range_germToFunctionField_chartOpen_iff hF hx hxt s hs₀ hsi _).mpr ⟨g, rfl⟩
  constructor
  · intro hf; obtain ⟨z, rfl⟩ := (mem_stalkSubalgebra_iff hF hx hxt s i₀ q f).mp hf
    obtain ⟨⟨a, b, hbP'⟩, hz⟩ := IsLocalization.surj (hV.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl z
    have hmul : φK (algebraMap (C.presheaf.stalk q) C.functionField z) * φV b = φV a := by
      change z * C.presheaf.germ V q hq b = C.presheaf.germ V q hq a at hz
      have hz' := congrArg (fun t ↦ φK (algebraMap (C.presheaf.stalk q) C.functionField t)) hz
      simp only [map_mul, hφV_stalk] at hz'; exact hz'
    have ⟨hb0, hbord⟩ := (notMem_primeIdealOf_chartOpen_iff hF hx hxt s hs₀ hsi hq hpq b).mp hbP'
    exact ⟨φV a, hφV_mem a, φV b, hφV_mem b, hb0, hbord, eq_div_of_mul_eq hb0 hmul⟩
  · rintro ⟨a, ha, b, hb, hb0, hbord, rfl⟩
    obtain ⟨ga, rfl⟩ := (mem_range_germToFunctionField_chartOpen_iff hF hx hxt s hs₀ hsi a).mp ha
    obtain ⟨gb, rfl⟩ := (mem_range_germToFunctionField_chartOpen_iff hF hx hxt s hs₀ hsi b).mp hb
    have hgb := (notMem_primeIdealOf_chartOpen_iff hF hx hxt s hs₀ hsi hq hpq gb).mpr ⟨hb0, hbord⟩
    obtain ⟨uinv, huinv⟩ := (IsLocalization.map_units
      (M := (hV.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl)
      (C.presheaf.stalk q) ⟨gb, hgb⟩).exists_right_inv
    change C.presheaf.germ V q hq gb * uinv = 1 at huinv
    have hinv : φK (algebraMap (C.presheaf.stalk q) C.functionField uinv) * φV gb = 1 := by
      rw [← hφV_stalk gb, ← map_mul, ← map_mul, mul_comm uinv, huinv, map_one, map_one]
    rw [mem_stalkSubalgebra_iff]; refine ⟨C.presheaf.germ V q hq ga * uinv, ?_⟩
    change φK (algebraMap (C.presheaf.stalk q) C.functionField (C.presheaf.germ V q hq ga * uinv)) =
      φV ga / φV gb
    rw [map_mul, map_mul, hφV_stalk ga]
    exact eq_div_of_mul_eq hb0 (by rw [mul_assoc, hinv, mul_one])

/-- **Unibranch conductor theorem**: for birational `Φ`, `q ∈ chartOpenOnImageCurve ... i`, and
unique branch `P` over `q`, `stalkSubalgebra ... q` contains `{z ∈ F | P.ord z ≥ c}`. -/
theorem exists_conductor_stalkSubalgebra_of_unibranch {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0)
    (hbir : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    {q : imageCurve hF hx hxt s i₀} (hq : q ∈ chartOpenOnImageCurve hF hx hxt s i₀ i)
    {P : Place k F}
    (hpq : toImageCurve hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx) = q)
    (huni : ∀ p' : CodimensionOnePoint (twoChartModel hF hx),
      toImageCurve hF hx hxt s i₀ (p' : twoChartModel hF hx) = q →
        p' = (twoChartModel.equivPlace hxt).symm P) :
    ∃ c : ℕ, ∀ z : F, z ≠ 0 → (c : ℤ) ≤ P.ord z → z ∈ stalkSubalgebra hF hx hxt s i₀ q := by
  classical
  let X := twoChartModel hF hx; let C := imageCurve hF hx hxt s i₀
  let ν := toImageCurve hF hx hxt s i₀; let V := chartOpenOnImageCurve hF hx hxt s i₀ i
  let hV := isAffineOpen_chartOpenOnImageCurve hF hx hxt s i₀ i
  let A := chartSubalgebra (k := k) s i
  have : Nonempty V := nonempty_chartOpenOnImageCurve hF hx hxt s hs₀ hsi
  have : Nonempty (ν ⁻¹ᵁ V) := ⟨⟨genericPoint X, by
    change ν (genericPoint X) ∈ V; rw [Scheme.Hom.genericPoint_eq_of_isDominant ν]
    exact ((genericPoint_spec C).mem_open_set_iff V.isOpen).mpr ⟨q, ⟨trivial, hq⟩⟩⟩⟩
  have : IsFinite ν := isFinite_toImageCurve hF hx hxt s hs₀ hsi hbir
  have : C.IsCurveOver k := isCurveOver_imageCurve hF hx hxt s hs₀ hsi hbir
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian (k := k) (X := C)
  let eX := twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
  let eC := imageCurveFunctionFieldEquiv hF hx hxt s hs₀ hsi hbir
  let φV : Γ(C, V) →+* F :=
    (imageCurveFunctionFieldHom hF hx hxt s i₀).toRingHom.comp (C.germToFunctionField V).hom
  let φW : Γ(X, ν ⁻¹ᵁ V) →+* F := eX.toRingHom.comp (X.germToFunctionField (ν ⁻¹ᵁ V)).hom
  have hφV_mem : ∀ a : Γ(C, V), φV a ∈ A := fun a ↦
    (mem_range_germToFunctionField_chartOpen_iff hF hx hxt s hs₀ hsi _).mpr ⟨a, rfl⟩
  have hφVW : ∀ a : Γ(C, V), φW (ν.app V a) = φV a := fun a ↦ by
    have hgt := congrArg (fun ψ ↦ ψ a)
      (congrArg CommRingCat.Hom.hom (ν.germToFunctionField_functionFieldMap V))
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hgt
    change eX (X.germToFunctionField (ν ⁻¹ᵁ V) (ν.app V a)) =
      imageCurveFunctionFieldHom hF hx hxt s i₀ (C.germToFunctionField V a)
    rw [imageCurveFunctionFieldHom_apply, ν.functionFieldAlgHom_apply k, hgt]
  let _ : Algebra Γ(C, V) Γ(X, ν ⁻¹ᵁ V) := (ν.app V).hom.toAlgebra
  obtain ⟨S, hS⟩ := (ν.finite_app V hV : Module.Finite Γ(C, V) Γ(X, ν ⁻¹ᵁ V)).fg_top
  have hfrac : ∀ g : Γ(X, ν ⁻¹ᵁ V), ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ φW g = u / v := fun g ↦ by
    have : IsFractionRing Γ(C, V) C.functionField :=
      functionField_isFractionRing_of_isAffineOpen C V hV
    obtain ⟨⟨u, v, hv⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors Γ(C, V)) (eC.symm (φW g))
    have hv0 : φV v ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hv
      (IsFractionRing.injective Γ(C, V) C.functionField (by
        rw [map_zero]
        exact eC.injective (by simpa [RingHom.algebraMap_toAlgebra, eC, φV] using h0)))
    exact ⟨φV u, hφV_mem u, φV v, hφV_mem v, hv0, eq_div_of_mul_eq hv0
      (by have h1 := congrArg eC huv; rwa [map_mul, eC.apply_symm_apply] at h1)⟩
  choose u hu v hv hv0 huv using hfrac
  let d : F := ∏ g ∈ S, v g
  have hd_mem : d ∈ A := prod_mem fun g _ ↦ hv g
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hv0 g
  have hd_mul : ∀ y : Γ(X, ν ⁻¹ᵁ V), d * φW y ∈ A := fun y ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by
        change d * φW (ν.app V r * _) ∈ _; rw [map_mul, hφVW r, mul_left_comm]
        exact mul_mem (hφV_mem r) h₁)
      (hS.symm ▸ Submodule.mem_top : y ∈ Submodule.span Γ(C, V) (S : Set Γ(X, ν ⁻¹ᵁ V)))
    intro g hg
    rw [show d * φW g = (∏ g' ∈ S.erase g, v g') * u g by
      dsimp only [d]; rw [huv g, ← Finset.prod_erase_mul S v hg, mul_assoc,
        mul_div_cancel₀ _ (hv0 g)]]
    exact mul_mem (prod_mem fun g' _ ↦ hv g') (hu g)
  have hdord : 0 ≤ P.ord d := P.mem_integers_iff_ord_nonneg.mp
    (chartSubalgebra_le_integers_of_mem_chartOpen hF hx hxt s hs₀ hsi hq hpq hd_mem)
  refine ⟨(P.ord d).toNat, fun z hz0 hzord ↦ ?_⟩
  let w : F := z / d; have hw0 : w ≠ 0 := div_ne_zero hz0 hd0
  have hwP : w ∈ P.integers := by rw [P.mem_integers_iff_ord_nonneg, P.ord_div hz0 hd0]; omega
  let polesV : Finset (Place k F) := ((Place.finite_setOf_ord_neg hF w).subset
    (t := {Q : Place k F | w ∉ Q.integers ∧ ((twoChartModel.equivPlace hxt).symm Q : X) ∈ ν ⁻¹ᵁ V})
    fun Q hQ ↦ not_le.mp fun h ↦ hQ.1 (Q.mem_integers_iff_ord_nonneg.mpr h)).toFinset
  have hclear : ∀ Q ∈ polesV, ∃ bQ ∈ A, bQ ≠ 0 ∧ P.ord bQ = 0 ∧ 0 < Q.ord bQ := fun Q hQ ↦ by
    have hQmem : w ∉ Q.integers ∧ ((twoChartModel.equivPlace hxt).symm Q : X) ∈ ν ⁻¹ᵁ V := by
      simpa [polesV] using hQ
    let pQ := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm Q
    have hνpQ_ne : ν (pQ : X) ≠ q := fun h ↦
      hQmem.1 (((twoChartModel.equivPlace hxt).symm.injective (huni pQ h)) ▸ hwP)
    have hνpQ_V : ν (pQ : X) ∈ V := hQmem.2
    let mQ := (hV.primeIdealOf ⟨ν (pQ : X), hνpQ_V⟩).asIdeal
    have hmax_pQ : mQ.IsMaximal := by
      rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal,
        show ({hV.primeIdealOf ⟨ν (pQ : X), hνpQ_V⟩} : Set (PrimeSpectrum Γ(C, V))) =
            hV.isoSpec.inv ⁻¹' (Subtype.val ⁻¹' {ν (pQ : X)}) by
          ext t; simp only [Set.mem_singleton_iff]
          exact ⟨fun h ↦ h ▸ hV.fromSpec_primeIdealOf _, fun h ↦ hV.isoSpec.inv.homeomorph.injective
            (Subtype.ext (h.trans (hV.fromSpec_primeIdealOf ⟨ν (pQ : X), hνpQ_V⟩).symm))⟩]
      exact ((isClosed_singleton_of_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := C)).le
        (toImageCurve_ne_genericPoint_of_birational hF hx hxt s hs₀ hsi hbir pQ)).preimage
        continuous_subtype_val).preimage hV.isoSpec.inv.continuous
    obtain ⟨gQ, hgQ_in, hgQ_out⟩ : ∃ gQ ∈ mQ, gQ ∉ (hV.primeIdealOf ⟨q, hq⟩).asIdeal := by
      simpa [IsConcreteLE.le_iff] using (show ¬ mQ ≤ (hV.primeIdealOf ⟨q, hq⟩).asIdeal from
        fun hle ↦ hνpQ_ne (congrArg Subtype.val (hV.isoSpec.hom.isOpenEmbedding.injective
          (PrimeSpectrum.ext (hmax_pQ.eq_of_le (hV.primeIdealOf ⟨q, hq⟩).isPrime.ne_top hle)))))
    have ⟨hgQ0, hgQP⟩ :=
      (notMem_primeIdealOf_chartOpen_iff hF hx hxt s hs₀ hsi hq hpq gQ).mp hgQ_out
    have hgQQ_ne0 : Q.ord (φV gQ) ≠ 0 := fun h0 ↦
      ((notMem_primeIdealOf_chartOpen_iff hF hx hxt s hs₀ hsi hνpQ_V rfl gQ).mpr ⟨hgQ0, h0⟩) hgQ_in
    exact ⟨φV gQ, hφV_mem gQ, hgQ0, hgQP, lt_of_le_of_ne (Q.mem_integers_iff_ord_nonneg.mp
      (chartSubalgebra_le_integers_of_mem_chartOpen hF hx hxt s hs₀ hsi hνpQ_V rfl (hφV_mem gQ)))
      (Ne.symm hgQQ_ne0)⟩
  choose bQ hbQ_mem hbQ0 hbQP hbQQ using fun Q : polesV ↦ hclear Q.1 Q.2
  let b : F := ∏ Q : polesV, bQ Q ^ (-Q.1.ord w).toNat
  have hb_mem : b ∈ A := prod_mem fun Q _ ↦ pow_mem (hbQ_mem Q) _
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ ↦ pow_ne_zero _ (hbQ0 Q)
  have hbP : P.ord b = 0 := by
    rw [P.ord_prod Finset.univ (fun Q _ ↦ pow_ne_zero _ (hbQ0 Q))]
    exact Finset.sum_eq_zero fun Q _ ↦ by rw [P.ord_pow, hbQP Q, mul_zero]
  have hbw_reg : ∀ y ∈ ν ⁻¹ᵁ V,
      eX.symm (b * w) ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range := fun y hy ↦ by
    by_cases hyη : y = genericPoint X
    · subst hyη; exact ⟨eX.symm (b * w), by
        change (X.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint X))) _ = _
        rw [TopCat.Presheaf.stalkSpecializes_refl]; rfl⟩
    · let y' : CodimensionOnePoint X := ⟨y,
        (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
          (twoChartModel.topologicalKrullDim_eq_one hxt).le).mpr hyη⟩
      let Q := twoChartModel.equivPlace hxt y'
      have hbwQ : b * w ∈ Q.integers := by
        have hA_Q : ∀ a ∈ A, a ∈ Q.integers := fun a ha ↦
          chartSubalgebra_le_integers_of_mem_chartOpen hF hx hxt s hs₀ hsi
            (show ν (y' : X) ∈ V from hy) (by simp [Q, y', ν]) ha
        by_cases hwQ : w ∈ Q.integers; · exact mul_mem (hA_Q b hb_mem) hwQ
        · have hQ_in : Q ∈ polesV := by
            simp only [polesV, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨hwQ, by simpa [Q, y'] using hy⟩
          rw [Q.mem_integers_iff_ord_nonneg, Q.ord_mul hb0 hw0]; dsimp only [b]
          rw [Q.ord_prod Finset.univ (fun R _ ↦ pow_ne_zero _ (hbQ0 R))]
          have hle := Finset.single_le_sum (f := fun R : polesV ↦ Q.ord (bQ R ^ (-R.1.ord w).toNat))
            (fun R _ ↦ Q.mem_integers_iff_ord_nonneg.mp (pow_mem (hA_Q _ (hbQ_mem R)) _))
            (Finset.mem_univ ⟨Q, hQ_in⟩)
          have hQneg : Q.ord w < 0 := by rw [Q.mem_integers_iff_ord_nonneg] at hwQ; omega
          have hpow : -Q.ord w ≤ Q.ord (bQ ⟨Q, hQ_in⟩ ^ (-Q.ord w).toNat) := by
            rw [Q.ord_pow]
            nlinarith [hbQQ ⟨Q, hQ_in⟩, Int.toNat_of_nonneg (show 0 ≤ -Q.ord w by omega)]
          linarith
      obtain ⟨a, ha⟩ := (twoChartModel.mem_integers_equivPlace_iff hxt y' (b * w)).mp hbwQ
      exact ⟨a, eX.injective (by rw [ha, AlgEquiv.apply_symm_apply])⟩
  obtain ⟨y, hy⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range hbw_reg
  have hbz_mem : b * z ∈ A := by
    have hφWy : φW y = b * w := by
      change eX (X.germToFunctionField (ν ⁻¹ᵁ V) y) = b * w; rw [hy, AlgEquiv.apply_symm_apply]
    rw [show b * z = d * φW y by rw [hφWy]; dsimp only [w]; field_simp [hd0]]; exact hd_mul y
  exact (mem_stalkSubalgebra_iff_exists_div hF hx hxt s hs₀ hsi hq hpq z).mpr
    ⟨b * z, hbz_mem, b, hb_mem, hb0, hbP, by field_simp [hb0]⟩

end BirationalNormalizationAndStalks

section LocalRingCriteria

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- The local subalgebra `k + 𝔪_P` of `P.integers`. -/
def nonSplitNodeSubalgebra (P : Place k F) : Subalgebra k F where
  carrier := {z : F | ∃ hz : z ∈ P.integers,
    IsLocalRing.residue P.integers ⟨z, hz⟩ ∈ Set.range (algebraMap k P.ResidueField)}
  mul_mem' := fun ⟨ha, ca, hca⟩ ⟨hb, cb, hcb⟩ ↦
    ⟨mul_mem ha hb, ca * cb, by rw [map_mul, hca, hcb, ← map_mul]; rfl⟩
  one_mem' := ⟨one_mem _, 1, by rw [map_one]; exact (map_one (IsLocalRing.residue P.integers)).symm⟩
  add_mem' := fun ⟨ha, ca, hca⟩ ⟨hb, cb, hcb⟩ ↦
    ⟨add_mem ha hb, ca + cb, by rw [map_add, hca, hcb, ← map_add]; rfl⟩
  zero_mem' :=
    ⟨zero_mem _, 0, by rw [map_zero]; exact (map_zero (IsLocalRing.residue P.integers)).symm⟩
  algebraMap_mem' c := ⟨P.algebraMap_mem_integers c, c, rfl⟩
/-- Definitional unfolding of `nonSplitNodeSubalgebra`. -/
theorem nonSplitNodeSubalgebra_def (P : Place k F) :
    (nonSplitNodeSubalgebra P : Set F) =
      {z : F | ∃ hz : z ∈ P.integers,
        IsLocalRing.residue P.integers ⟨z, hz⟩ ∈ Set.range (algebraMap k P.ResidueField)} := by rfl
/-- Membership characterization for `nonSplitNodeSubalgebra P`. -/
@[simp] theorem mem_nonSplitNodeSubalgebra_iff (P : Place k F) (z : F) :
    z ∈ nonSplitNodeSubalgebra P ↔
      ∃ hz : z ∈ P.integers,
        IsLocalRing.residue P.integers ⟨z, hz⟩ ∈ Set.range (algebraMap k P.ResidueField) := by rfl

/-- `z ∈ nonSplitNodeSubalgebra P` iff `z - c ∈ 𝔪_P` for some `c ∈ k`. -/
theorem mem_nonSplitNodeSubalgebra_iff_exists_const (P : Place k F) (z : F) :
    z ∈ nonSplitNodeSubalgebra P ↔
      ∃ c : k, z - algebraMap k F c = 0 ∨ 0 < P.ord (z - algebraMap k F c) := by
  constructor
  · rintro ⟨hz, c, hc⟩; refine ⟨c, ?_⟩
    by_cases h0 : z - algebraMap k F c = 0; · exact Or.inl h0
    · right
      have hsub : z - algebraMap k F c ∈ P.integers := sub_mem hz (P.algebraMap_mem_integers c)
      refine (P.residue_eq_zero_iff_ord_pos (f := ⟨z - algebraMap k F c, hsub⟩) h0).mp ?_
      rw [show (⟨z - algebraMap k F c, hsub⟩ : P.integers) =
          ⟨z, hz⟩ - algebraMap k P.integers c from Subtype.ext rfl, map_sub, sub_eq_zero, ← hc]; rfl
  · rintro ⟨c, h⟩
    have hsub : z - algebraMap k F c ∈ P.integers := h.elim (fun h0 ↦ h0 ▸ zero_mem _)
      (fun hpos ↦ P.mem_integers_iff_ord_nonneg.mpr hpos.le)
    have hz : z ∈ P.integers := (show (z - algebraMap k F c) + algebraMap k F c = z by ring) ▸
      add_mem hsub (P.algebraMap_mem_integers c)
    refine ⟨hz, c, ?_⟩
    have hres0 : IsLocalRing.residue P.integers ⟨z - algebraMap k F c, hsub⟩ = 0 := h.elim
      (fun h0 ↦ by rw [show (⟨z - algebraMap k F c, hsub⟩ : P.integers) = 0 from Subtype.ext h0,
        map_zero])
      (fun hpos ↦ (P.residue_eq_zero_iff_ord_pos (f := ⟨z - algebraMap k F c, hsub⟩)
        (fun h0 ↦ by change z - algebraMap k F c = 0 at h0; rw [h0, P.ord_zero] at hpos; omega)).mpr
        hpos)
    rw [show (⟨z - algebraMap k F c, hsub⟩ : P.integers) =
        ⟨z, hz⟩ - algebraMap k P.integers c from Subtype.ext rfl, map_sub, sub_eq_zero] at hres0
    exact hres0.symm

private theorem mem_of_ord_ge_of_step (P : Place k F) (R : Subalgebra k F) {c k₀ : ℕ}
    (hk₀ : k₀ ≤ c) (hcond : ∀ z : F, z ≠ 0 → (c : ℤ) ≤ P.ord z → z ∈ R)
    (hstep : ∀ m : ℕ, k₀ ≤ m → m < c → ∀ z : F, z ≠ 0 → P.ord z = m →
      ∃ r ∈ R, z - r = 0 ∨ ((m + 1 : ℕ) : ℤ) ≤ P.ord (z - r)) :
    ∀ z : F, (z ≠ 0 → (k₀ : ℤ) ≤ P.ord z) → z ∈ R := by
  have hind : ∀ d : ℕ, d ≤ c - k₀ →
      ∀ z : F, (z ≠ 0 → ((c - d : ℕ) : ℤ) ≤ P.ord z) → z ∈ R := by
    intro d; induction d with
    | zero => intro _ z hz; by_cases hz0 : z = 0; · exact hz0 ▸ zero_mem R
              · exact hcond z hz0 (by simpa using hz hz0)
    | succ d ih =>
      intro hd z hz; by_cases hz0 : z = 0; · exact hz0 ▸ zero_mem R
      · set m := c - (d + 1); have hcm : c - d = m + 1 := by omega
        by_cases hge : ((m + 1 : ℕ) : ℤ) ≤ P.ord z
        · exact ih (by omega) z fun _ ↦ by rwa [hcm]
        · obtain ⟨r, hrR, hrem⟩ := hstep m (by omega) (by omega) z hz0 (by have := hz hz0; omega)
          refine (show (z - r) + r = z by ring) ▸ add_mem ?_ hrR
          exact hrem.elim (fun h0 ↦ h0 ▸ zero_mem R)
            (fun _ ↦ ih (by omega) (z - r) fun _ ↦ by rwa [hcm])
  exact fun z hz ↦ hind (c - k₀) le_rfl z fun hz0 ↦ by
    rw [show c - (c - k₀) = k₀ by omega]; exact hz hz0

/-- **Smoothness criterion**: a `k`-subalgebra `R ≤ P.integers` containing a conductor power
`𝔪_P^c`, a uniformizer `π`, and surjecting onto `P.ResidueField` equals `P.integers`. -/
theorem eq_integers_of_uniformizer_and_residue_surj (P : Place k F) (R : Subalgebra k F)
    (hRP : ∀ r ∈ R, r ∈ P.integers)
    (hcond : ∃ c : ℕ, ∀ z : F, z ≠ 0 → (c : ℤ) ≤ P.ord z → z ∈ R)
    (hres : ∀ y : P.ResidueField, ∃ r, ∃ hr : r ∈ R,
      IsLocalRing.residue P.integers ⟨r, hRP r hr⟩ = y)
    (hu : ∃ π ∈ R, P.ord π = 1) : ∀ z : F, z ∈ R ↔ z ∈ P.integers := by
  obtain ⟨c, hc⟩ := hcond; obtain ⟨π, hπR, hπord⟩ := hu
  have hπ0 : π ≠ 0 := fun h ↦ by rw [h, P.ord_zero] at hπord; omega
  have hmem := mem_of_ord_ge_of_step P R (Nat.zero_le c) hc fun m _ _ z hz0 hord_z ↦ by
    let w := z / π ^ m
    have hwP : w ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr
      (by rw [P.ord_div hz0 (pow_ne_zero m hπ0), P.ord_pow, hπord, hord_z]; omega)
    obtain ⟨r, hrR, hr_res⟩ := hres (IsLocalRing.residue P.integers ⟨w, hwP⟩)
    have hsub_P : w - r ∈ P.integers := sub_mem hwP (hRP r hrR)
    have hsub_res : IsLocalRing.residue P.integers ⟨w - r, hsub_P⟩ = 0 := by
      rw [show (⟨w - r, hsub_P⟩ : P.integers) = ⟨w, hwP⟩ - ⟨r, hRP r hrR⟩ from Subtype.ext rfl,
        map_sub, hr_res, sub_self]
    refine ⟨r * π ^ m, mul_mem hrR (pow_mem hπR m), ?_⟩
    by_cases hrem0 : z - r * π ^ m = 0; · exact Or.inl hrem0
    · right
      have hfac : z - r * π ^ m = (w - r) * π ^ m := by
        dsimp only [w]; field_simp [pow_ne_zero m hπ0]
      have hwr0 : w - r ≠ 0 := fun h ↦ hrem0 (by rw [hfac, h, zero_mul])
      rw [hfac, P.ord_mul hwr0 (pow_ne_zero m hπ0), P.ord_pow, hπord]
      have hwr_pos := (P.residue_eq_zero_iff_ord_pos (f := ⟨w - r, hsub_P⟩) hwr0).mp hsub_res
      change 0 < P.ord (w - r) at hwr_pos; omega
  exact fun z ↦ ⟨hRP z, fun hz ↦ hmem z fun _ ↦ by simpa using P.mem_integers_iff_ord_nonneg.mp hz⟩
/-- **Non-split node criterion (step-span form)**: if `R ≤ nonSplitNodeSubalgebra P` contains a
conductor power `𝔪_P^c` and covers every positive order step `n ≥ 1`, then
`R = nonSplitNodeSubalgebra P`. -/
theorem eq_constants_add_maxIdeal_of_step_span (P : Place k F) (R : Subalgebra k F)
    (hR_le : R ≤ nonSplitNodeSubalgebra P)
    (hcond : ∃ c : ℕ, ∀ z : F, z ≠ 0 → (c : ℤ) ≤ P.ord z → z ∈ R)
    (hstep : ∀ n : ℕ, 1 ≤ n → ∀ z : F, z ≠ 0 → P.ord z = n →
      ∃ r ∈ R, z - r = 0 ∨ ((n + 1 : ℕ) : ℤ) ≤ P.ord (z - r)) :
    R = nonSplitNodeSubalgebra P := by
  obtain ⟨c, hc⟩ := hcond
  have hmax : ∀ z : F, (z ≠ 0 → (1 : ℤ) ≤ P.ord z) → z ∈ R := by
    by_cases hc0 : c = 0
    · subst hc0; intro z hz; by_cases hz0 : z = 0; · exact hz0 ▸ zero_mem R
      · exact hc z hz0 (by have := hz hz0; omega)
    · exact mem_of_ord_ge_of_step P R (k₀ := 1) (by omega) hc fun m hm _ ↦ hstep m hm
  refine le_antisymm hR_le fun z hz ↦ ?_
  obtain ⟨a, ha⟩ := (mem_nonSplitNodeSubalgebra_iff_exists_const P z).mp hz
  exact (show (z - algebraMap k F a) + algebraMap k F a = z by ring) ▸
    add_mem (hmax _ fun h0 ↦ ha.elim (fun h ↦ absurd h h0) fun _ ↦ by omega)
      (algebraMap_mem R a)
/-- **Non-split node criterion (two-uniformizer valuation-span form)** for `P.degree = 2`. -/
theorem eq_constants_add_maxIdeal_of_uniformizers_and_nonrational_ratio (P : Place k F)
    (R : Subalgebra k F) (hdeg : P.degree = 2) (hR_le : R ≤ nonSplitNodeSubalgebra P)
    (hcond : ∃ c : ℕ, ∀ z : F, z ≠ 0 → (c : ℤ) ≤ P.ord z → z ∈ R)
    {u t z' : F} (huR : u ∈ R) (huord : P.ord u = 1) (htR : t ∈ R) (htord : P.ord t = 1)
    (hz'R : z' ∈ R) (hz't : z' / t ∈ P.integers)
    (hnonrat : IsLocalRing.residue P.integers ⟨z' / t, hz't⟩ ∉
      Set.range (algebraMap k P.ResidueField)) : R = nonSplitNodeSubalgebra P := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, P.ord_zero] at huord; omega
  have ht0 : t ≠ 0 := fun h ↦ by rw [h, P.ord_zero] at htord; omega
  let α : P.ResidueField := IsLocalRing.residue P.integers ⟨z' / t, hz't⟩
  have hlin : LinearIndependent k ![((1 : P.ResidueField)), α] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hsum : algebraMap k P.ResidueField (g 0) + algebraMap k P.ResidueField (g 1) * α = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1; apply hnonrat; refine ⟨-(g 0 / g 1), ?_⟩
      have h1' : algebraMap k P.ResidueField (g 1) ≠ 0 :=
        fun h0 ↦ h1 ((algebraMap k P.ResidueField).injective (by simpa using h0))
      rw [map_neg, map_div₀]; field_simp [h1']; linear_combination -hsum
    have hg0 : g 0 = 0 := (algebraMap k P.ResidueField).injective (by simpa [hg1] using hsum)
    fin_cases i <;> assumption
  have hdecomp : ∀ y : P.ResidueField,
      ∃ a b : k, y = algebraMap k P.ResidueField a + algebraMap k P.ResidueField b * α := by
    have hfin : Module.finrank k P.ResidueField = 2 := by rw [← P.degree_eq_finrank, hdeg]
    have : FiniteDimensional k P.ResidueField := Module.finite_of_finrank_pos (by rw [hfin]; omega)
    have hspan : Submodule.span k (Set.range ![((1 : P.ResidueField)), α]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hlin, Fintype.card_fin, hfin])
    intro y; obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun k (x := y)).mp (hspan.symm ▸ Submodule.mem_top)
    exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; simp [Algebra.smul_def]⟩
  refine eq_constants_add_maxIdeal_of_step_span P R hR_le hcond fun n hn z hz0 hord_z ↦ ?_
  let qn : F := u ^ (n - 1) * t; let pn : F := u ^ (n - 1) * z'
  have hqn0 : qn ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) ht0
  have hqn_ord : P.ord qn = n := by
    rw [P.ord_mul (pow_ne_zero _ hu0) ht0, P.ord_pow, huord, htord]; omega
  let w : F := z / qn
  have hwP : w ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr
    (by rw [P.ord_div hz0 hqn0, hord_z, hqn_ord, sub_self])
  obtain ⟨a, b, hab⟩ := hdecomp (IsLocalRing.residue P.integers ⟨w, hwP⟩)
  let r : F := algebraMap k F a * qn + algebraMap k F b * pn
  refine ⟨r, add_mem (mul_mem (algebraMap_mem R a) (mul_mem (pow_mem huR _) htR))
    (mul_mem (algebraMap_mem R b) (mul_mem (pow_mem huR _) hz'R)), ?_⟩
  by_cases hrem0 : z - r = 0; · exact Or.inl hrem0
  · right
    have hrq : r / qn = algebraMap k F a + algebraMap k F b * (z' / t) := by
      dsimp only [r, qn, pn]; field_simp [pow_ne_zero (n - 1) hu0, ht0]
    have hsub_P : w - r / qn ∈ P.integers := by
      rw [hrq]; exact sub_mem hwP (add_mem (P.algebraMap_mem_integers a)
        (mul_mem (P.algebraMap_mem_integers b) hz't))
    have hsub_res : IsLocalRing.residue P.integers ⟨w - r / qn, hsub_P⟩ = 0 := by
      rw [show (⟨w - r / qn, hsub_P⟩ : P.integers) =
          ⟨w, hwP⟩ - (algebraMap k P.integers a + algebraMap k P.integers b * ⟨z' / t, hz't⟩) from
          Subtype.ext (by simp [hrq]), map_sub, map_add, map_mul, hab]
      change _ - (algebraMap k P.ResidueField a + algebraMap k P.ResidueField b * α) = 0; ring
    have hfac : z - r = (w - r / qn) * qn := by dsimp only [w]; field_simp [hqn0]
    have hwr0 : w - r / qn ≠ 0 := fun h ↦ hrem0 (by rw [hfac, h, zero_mul])
    rw [hfac, P.ord_mul hwr0 hqn0, hqn_ord]
    have hwr_pos := (P.residue_eq_zero_iff_ord_pos (f := ⟨w - r / qn, hsub_P⟩) hwr0).mp hsub_res
    change 0 < P.ord (w - r / qn) at hwr_pos; push_cast; omega

/-- **Non-split node criterion (single-uniformizer valuation-span form)** for `P.degree = 2`. -/
theorem eq_constants_add_maxIdeal_of_uniformizer_and_nonrational_ratio (P : Place k F)
    (R : Subalgebra k F) (hdeg : P.degree = 2) (hR_le : R ≤ nonSplitNodeSubalgebra P)
    (hcond : ∃ c : ℕ, ∀ z : F, z ≠ 0 → (c : ℤ) ≤ P.ord z → z ∈ R)
    {u v : F} (huR : u ∈ R) (huord : P.ord u = 1) (hvR : v ∈ R) (hvu : v / u ∈ P.integers)
    (hnonrat : IsLocalRing.residue P.integers ⟨v / u, hvu⟩ ∉
      Set.range (algebraMap k P.ResidueField)) : R = nonSplitNodeSubalgebra P :=
  eq_constants_add_maxIdeal_of_uniformizers_and_nonrational_ratio P R hdeg hR_le hcond
    huR huord huR huord hvR hvu hnonrat
/-- If every generator `g ∈ S` has `P.ord g ≥ m ≥ 1`, then every localized fraction `a / b`
(`P.ord b = 0`) is congruent to a constant in `k` modulo `{z | P.ord z ≥ m}`. -/
theorem exists_const_sub_ord_ge_of_generators_ord_ge (P : Place k F) {S : Set F} {m : ℕ}
    (hm : 1 ≤ m) (hS : ∀ g ∈ S, g ≠ 0 → (m : ℤ) ≤ P.ord g) {a b : F}
    (ha : a ∈ Algebra.adjoin k S) (hb : b ∈ Algebra.adjoin k S) (hb0 : b ≠ 0)
    (hbord : P.ord b = 0) :
    ∃ c : k, a / b - algebraMap k F c = 0 ∨ (m : ℤ) ≤ P.ord (a / b - algebraMap k F c) := by
  let cF := algebraMap k F
  have hadd : ∀ {y₁ y₂ : F}, (y₁ = 0 ∨ (m : ℤ) ≤ P.ord y₁) → (y₂ = 0 ∨ (m : ℤ) ≤ P.ord y₂) →
      y₁ + y₂ = 0 ∨ (m : ℤ) ≤ P.ord (y₁ + y₂) := fun {y₁ y₂} h₁ h₂ ↦ by
    by_cases h0 : y₁ + y₂ = 0; · exact Or.inl h0
    · right; rcases h₁ with rfl | h₁
      · rcases h₂ with rfl | h₂; · exact absurd (add_zero 0) h0
        · simpa using h₂
      · rcases h₂ with rfl | h₂; · simpa using h₁
        · exact (le_min h₁ h₂).trans (P.min_ord_le_ord_add h0)
  have hmul : ∀ {y₁ y₂ : F}, (y₁ = 0 ∨ (m : ℤ) ≤ P.ord y₁) → (y₂ = 0 ∨ 0 ≤ P.ord y₂) →
      y₁ * y₂ = 0 ∨ (m : ℤ) ≤ P.ord (y₁ * y₂) := fun {y₁ y₂} h₁ h₂ ↦ by
    by_cases h0 : y₁ * y₂ = 0; · exact Or.inl h0
    · right; rw [P.ord_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
      exact h₁.elim (fun h ↦ absurd h (left_ne_zero_of_mul h0)) fun h₁' ↦
        h₂.elim (fun h ↦ absurd h (right_ne_zero_of_mul h0)) fun _ ↦ by linarith
  let T : Subalgebra k F :=
    { carrier := {z : F | ∃ c : k, z - cF c = 0 ∨ (m : ℤ) ≤ P.ord (z - cF c)}
      mul_mem' := fun {x₁ x₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, by
        rw [show x₁ * x₂ - cF (c₁ * c₂) =
            (x₁ - cF c₁) * (x₂ - cF c₂) + (x₁ - cF c₁) * cF c₂ + (x₂ - cF c₂) * cF c₁ by
              simp [cF]; ring]
        exact hadd (hadd (hmul h₁ (h₂.imp_right fun h ↦ by omega))
          (hmul h₁ (Or.inr (by rw [P.ord_algebraMap c₂]))))
          (hmul h₂ (Or.inr (by rw [P.ord_algebraMap c₁])))⟩
      one_mem' := ⟨1, Or.inl (by simp [cF])⟩
      add_mem' := fun {x₁ x₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
        rw [show x₁ + x₂ - cF (c₁ + c₂) = (x₁ - cF c₁) + (x₂ - cF c₂) by simp [cF]; ring]
        exact hadd h₁ h₂⟩
      zero_mem' := ⟨0, Or.inl (by simp [cF])⟩
      algebraMap_mem' c := ⟨c, Or.inl (sub_self _)⟩ }
  have hle : Algebra.adjoin k S ≤ T := Algebra.adjoin_le fun g hg ↦ ⟨0, by
    by_cases hg0 : g = 0; · exact Or.inl (by simp [hg0, cF])
    · right; simpa [cF] using hS g hg hg0⟩
  obtain ⟨ca, hca⟩ := hle ha; obtain ⟨cb, hcb⟩ := hle hb
  have hcb0 : cb ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, sub_zero] at hcb; exact hcb.elim hb0 fun _ ↦ by omega
  have hcbF0 : cF cb ≠ 0 := fun h0 ↦ hcb0 (cF.injective (by simpa [cF] using h0))
  refine ⟨ca / cb, ?_⟩
  rw [show a / b - cF (ca / cb) =
      ((a - cF ca) * cF cb + (-(b - cF cb)) * cF ca) / (b * cF cb) by
      dsimp only [cF]; rw [map_div₀, div_sub_div _ _ hb0 hcbF0]; congr 1; ring]
  have hcb_neg : -(b - cF cb) = 0 ∨ (m : ℤ) ≤ P.ord (-(b - cF cb)) :=
    hcb.imp (fun h0 ↦ by rw [h0, neg_zero]) (fun hord ↦ by rwa [P.ord_neg])
  rcases hadd (hmul hca (Or.inr (by rw [P.ord_algebraMap cb])))
      (hmul hcb_neg (Or.inr (by rw [P.ord_algebraMap ca]))) with h0 | hord
  · exact Or.inl (by rw [h0, zero_div])
  · by_cases hq0 : ((a - cF ca) * cF cb + (-(b - cF cb)) * cF ca) / (b * cF cb) = 0
    · exact Or.inl hq0
    · right; have hnum0 : (a - cF ca) * cF cb + (-(b - cF cb)) * cF ca ≠ 0 :=
        fun h ↦ hq0 (by rw [h, zero_div])
      rwa [P.ord_div hnum0 (mul_ne_zero hb0 hcbF0), P.ord_mul hb0 hcbF0, hbord,
        P.ord_algebraMap cb, add_zero, sub_zero]

/-- **Value-semigroup lower bound**: if every generator `g ∈ S` has `P.ord g ≥ m ≥ 1`, then
every localized fraction `r = a / b` (`P.ord b = 0`) with `P.ord r > 0` has `P.ord r ≥ m`. -/
theorem notMem_valueSemigroup_of_generators_ord_ge (P : Place k F) {S : Set F} {m : ℕ}
    (hm : 1 ≤ m) (hS : ∀ g ∈ S, g ≠ 0 → (m : ℤ) ≤ P.ord g) {a b : F}
    (ha : a ∈ Algebra.adjoin k S) (hb : b ∈ Algebra.adjoin k S) (hb0 : b ≠ 0)
    (hbord : P.ord b = 0) (hpos : 0 < P.ord (a / b)) : (m : ℤ) ≤ P.ord (a / b) := by
  obtain ⟨c, hc⟩ := exists_const_sub_ord_ge_of_generators_ord_ge P hm hS ha hb hb0 hbord
  have hc0 : c = 0 := by
    by_contra hne
    have hab0 : a / b ≠ 0 := fun h ↦ by rw [h, P.ord_zero] at hpos; omega
    have hcF0 : algebraMap k F c ≠ 0 :=
      fun h0 ↦ hne ((algebraMap k F).injective (by simpa using h0))
    have hord_eq : P.ord (a / b - algebraMap k F c) = 0 := by
      rw [sub_eq_add_neg, P.ord_add_eq_min_of_ord_ne hab0 (neg_ne_zero.mpr hcF0)
          (by rw [P.ord_neg, P.ord_algebraMap c]; omega), P.ord_neg, P.ord_algebraMap c]; omega
    rcases hc with h0 | hord; · rw [sub_eq_zero.mp h0, P.ord_algebraMap c] at hpos; omega
    · omega
  rw [hc0, map_zero, sub_zero] at hc
  exact hc.elim (fun h0 ↦ absurd (h0 ▸ P.ord_zero : P.ord (a / b) = 0) (by omega)) id

end LocalRingCriteria

attribute [nolint defsWithUnderscore] chartEvalAlgHom genericProjMap projMorphismOfTuple
  imageCurve toImageCurve imageCurveι instOverImageCurve placeChartEvalAlgHom chartSubalgebra
  chartOpenOnImageCurve imageCurveFunctionFieldHom imageCurveFunctionFieldEquiv
  twoChartModelIsoNormalization stalkSubalgebra nonSplitNodeSubalgebra
end Papers.arxiv_2609_22557
