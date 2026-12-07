module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineProper
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import Papers.arxiv_2610_26092.ChartEquiv
public import Papers.arxiv_2610_26092.Density
public import Papers.arxiv_2610_26092.Examples
public import Papers.arxiv_2610_26092.SmallCases

import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

/-!
# Headline Theorem: Rationality, Dimension, Birationality, and Corollaries for $X_m$

This module completes the formalization of Ben Gripaios, *Millicharged particles and the
degree-3 Prouhet-Tarry-Escott problem* (`arXiv:2610.26092v2`), under standard Lean axioms:

1. **Chart open immersions (`m ≥ 4`)**: `chartParamOpenScheme K hm4` embeds as a dense open
   subscheme over `Spec (.of K)` simultaneously into `affineOrbitSchemeOver K hm1`,
   `𝔸(ULift.{u} (Fin (2 * m - 5)); Spec (.of K))`, `projectiveSpace K (2 * m - 5)`, and
   `(projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2))`.
2. **Birationality, rationality, dimension, and dominant projection**:
   * `isDominant_projPartialHom`: `projPartialHom K hm2` is dominant (`millicharge.tex`, line 315).
   * `birationalOver_affineOrbitSchemeOver_affineSpace`,
     `birationalOver_affineOrbitSchemeOver_projectiveSpace`, and
     `birationalOver_affineOrbitSchemeOver_prod` ($\mathbb{P}^{m-3} \times \mathbb{P}^{m-2}
     \dashrightarrow X_m$, line 323).
   * `isRationalOver_affineOrbitSchemeOver_of_four_le`, `varietyDim_affineOrbitSchemeOver` ($2m-5$),
     `topologicalKrullDim_affineOrbitSchemeOver`, and the **Headline Theorem**
     `isRationalOver_affineOrbitSchemeOver_iff` / `isRationalOver_affineOrbitScheme_iff` /
     `rationality_and_dim_affineOrbitScheme` (lines 265–266: "$X_m$ is rational iff. $m \ge 4$,
     in which case it has dimension $2m-5$").
3. **Solution-space and cone-base corollaries**:
   * `isEmpty_nonPermPTEOrbit_of_le_three` and `infinite_nonPermPTEOrbit_of_four_le` (triviality
     for $m \le 3$ and infinitely many permutation-and-affine orbits for $m \ge 4$, line 246).
   * `exists_ratPoint_mem_open_affineOrbitScheme` (scheme-theoretic Zariski density of
     $\mathbb{Q}$-points `Spec (.of ℚ) ⟶ affineOrbitScheme hm1`, line 269).
   * `not_coneBase_ratPoints_subset_finite_union_hyperplanes` (for $m \ge 5$, rational points on
     the cone base $V(\sum v_i, \sum v_i^3)$ are not contained in any finite union of proper
     linear subspaces, line 277).

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), lines 246, 265–277,
  315–323.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TopologicalSpace
open scoped LinearAlgebra.Projectivization TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Principal open chart `chartParamOpenScheme` and four open immersions ($m \ge 4$) -/

section BirationalCharts

private theorem specMap_algHom_comp_over {K A B : Type u} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (Spec (.of A) ↘ Spec (.of K)) =
      (Spec (.of B) ↘ Spec (.of K)) := by
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K A)) =
    Spec.map (CommRingCat.ofHom (algebraMap K B))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))

private theorem specMap_algebraMap_over {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (Spec (.of A) ↘ Spec (.of K)) =
      (Spec (.of B) ↘ Spec (.of K)) :=
  specMap_algHom_comp_over (IsScalarTower.toAlgHom K A B)

private theorem spec_mapIso_algEquiv_over {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom ≫
        (Spec (.of A) ↘ Spec (.of K)) =
      (Spec (.of B) ↘ Spec (.of K)) := by
  rw [show (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) from rfl]
  exact specMap_algHom_comp_over e.toAlgHom

private theorem spec_self_over (K : Type u) [CommRing K] :
    (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

private theorem isSmooth_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    Smooth (projectiveSpace K n ↘ Spec (.of K)) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth)
    (fun i ↦ ⟨projectiveSpaceBasicOpen K n i, isAffineOpen_projectiveSpaceBasicOpen K n i⟩)
    (iSup_projectiveSpaceBasicOpen K n) fun i ↦ ?_
  let V := projectiveSpaceBasicOpen K n i
  let f := projectiveSpace K n ↘ Spec (.of K)
  have hs : Smooth (V.ι ≫ f) := by
    have heq : V.ι ≫ f = (projectiveSpaceChartIsoSpec K n i).hom ≫
        (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) := by
      change projectiveSpaceChartι K n i ≫ (projectiveSpace K n ↘ Spec (.of K)) = _
      rw [comp_over, ← comp_over (projectiveSpaceChartIsoSpec K n i).hom (Spec (.of K))]
    rw [heq]
    have _ : Smooth (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) :=
      Spec.smooth_mvPolynomial K n
    exact smooth_comp (projectiveSpaceChartIsoSpec K n i).hom
      (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K))
  have _ : IsAffine V.toScheme := isAffineOpen_projectiveSpaceBasicOpen K n i
  have hs' := hs.smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top
  have eV : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have hι_iso : IsIso (V.ι.appLE V ⊤ eV) := by
    rw [Scheme.Opens.ι_appLE]
    have himg : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by simp
    change IsIso ((projectiveSpace K n).presheaf.map (homOfLE himg.le).op)
    rw [show homOfLE himg.le = eqToHom himg from rfl]
    infer_instance
  have hcomp := Scheme.Hom.appLE_comp_appLE V.ι f ⊤ V ⊤ le_top eV
  have heq_map : f.appLE ⊤ V le_top =
      (V.ι ≫ f).appLE ⊤ ⊤ le_top ≫ inv (V.ι.appLE V ⊤ eV) := by
    rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [heq_map, CommRingCat.hom_comp]
  exact RingHom.Smooth.comp hs'
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _))

/-- Every projective space `projectiveSpace K n` over a field `K` is a geometrically integral
variety over `K`. -/
theorem isGeometricallyIntegralVarietyOver_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).IsGeometricallyIntegralVarietyOver K := by
  have _ : AlgebraicGeometry.IsIntegral (projectiveSpace K n) := isIntegral_projectiveSpace K n
  have _ : Smooth (projectiveSpace K n ↘ Spec (.of K)) := isSmooth_projectiveSpace K n
  have _ : (projectiveSpace K n).IsProperVarietyOver K := Scheme.IsProperVarietyOver.of_isProper K
  have _ : (projectiveSpace K n).IsSmoothVarietyOver K :=
    { toIsIntegral := ‹_›, toSmooth := ‹_› }
  let ev0 : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval (0 : Fin n → K)
  let σ : Spec (.of K) ⟶ projectiveSpace K n :=
    Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫
      (projectiveSpaceChartIsoSpec K n 0).inv ≫ projectiveSpaceChartι K n 0
  have hσ : σ ≫ (projectiveSpace K n ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    dsimp only [σ]
    rw [Category.assoc, Category.assoc, comp_over, comp_over, specMap_algHom_comp_over ev0,
      spec_self_over]
  exact Scheme.IsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section K hσ

/-- Principal open chart `D(chartParamH K hm4)` in `𝔸^{2m-5}_K` for $m \ge 4$. -/
noncomputable def chartParamOpenScheme (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.{u} :=
  Spec (.of (Localization.Away (chartParamH K hm4)))

/-- Definitional unfolding of `chartParamOpenScheme`. -/
theorem chartParamOpenScheme_def (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamOpenScheme K hm4 = Spec (.of (Localization.Away (chartParamH K hm4))) := by
  rfl

noncomputable instance instOverChartParamOpenScheme (K : Type u) [Field K] {m : ℕ}
    (hm4 : 4 ≤ m) : (chartParamOpenScheme K hm4).Over (Spec (.of K)) :=
  inferInstanceAs ((Spec (.of (Localization.Away (chartParamH K hm4)))).Over (Spec (.of K)))

private theorem chartParamOpenScheme_over_eq (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    (eqToIso (chartParamOpenScheme_def K hm4)).hom ≫
      (Spec (.of (Localization.Away (chartParamH K hm4))) ↘ Spec (.of K)) =
      (chartParamOpenScheme K hm4 ↘ Spec (.of K)) :=
  rfl

instance instNonemptyChartParamOpenScheme (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : Nonempty (chartParamOpenScheme K hm4) := by
  have hdom : IsDomain (Localization.Away (chartParamH K hm4)) :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (chartParamH_ne_zero K hm4)))
  change Nonempty (PrimeSpectrum (Localization.Away (chartParamH K hm4)))
  infer_instance

/-- Dense open immersion from `chartParamOpenScheme K hm4` into `affineOrbitSchemeOver K hm1`. -/
noncomputable def chartOpenToAffineOrbit (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    chartParamOpenScheme K hm4 ⟶ affineOrbitSchemeOver K (by omega : 1 ≤ m) :=
  let hm1 : 1 ≤ m := by omega
  let I := affineOrbitIdeal K hm1
  let g := Ideal.Quotient.mk I.toIdeal (X (chartLastIdx hm1))
  let R_away := HomogeneousLocalization.Away I.quotientGrading g
  (eqToIso (chartParamOpenScheme_def K hm4)).hom ≫
    (Scheme.Spec.mapIso (chartLocAlgEquiv K hm4).toRingEquiv.toCommRingCatIso.op).hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap R_away (Localization.Away (chartAwayElem K hm4)))) ≫
    (Proj.basicOpenIsoSpec I.quotientGrading g
      (I.mk_X_mem_quotientGrading (chartLastIdx hm1)) Nat.one_pos).inv ≫
    (Proj.basicOpen I.quotientGrading g).ι ≫
    (eqToIso (affineOrbitSchemeOver_def K hm1)).inv

instance instIsOpenImmersionChartOpenToAffineOrbit (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : IsOpenImmersion (chartOpenToAffineOrbit K hm4) := by
  dsimp only [chartOpenToAffineOrbit]; infer_instance

instance instIsOverChartOpenToAffineOrbit (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : Scheme.Hom.IsOver (chartOpenToAffineOrbit K hm4) (Spec (.of K)) where
  comp_over := by
    let hm1 : 1 ≤ m := by omega
    let I := affineOrbitIdeal K hm1
    let g := Ideal.Quotient.mk I.toIdeal (X (chartLastIdx hm1))
    let R_away := HomogeneousLocalization.Away I.quotientGrading g
    let x_away : R_away := chartAwayElem K hm4
    dsimp only [chartOpenToAffineOrbit]
    have heq_over : (eqToIso (affineOrbitSchemeOver_def K hm1)).inv ≫
        (affineOrbitSchemeOver K hm1 ↘ Spec (.of K)) = Proj.toSpecCoeff I.quotientGrading := by
      rw [over_affineOrbitSchemeOver K hm1, ← Category.assoc,
        show (eqToIso (affineOrbitSchemeOver_def K hm1)).inv ≫
            eqToHom (affineOrbitSchemeOver_def K hm1) = 𝟙 _ from (eqToIso _).inv_hom_id,
        Category.id_comp]
    have hproj : (Proj.basicOpenIsoSpec I.quotientGrading g
          (I.mk_X_mem_quotientGrading (chartLastIdx hm1)) Nat.one_pos).inv ≫
        (Proj.basicOpen I.quotientGrading g).ι ≫ Proj.toSpecCoeff I.quotientGrading =
        Spec.map (CommRingCat.ofHom (algebraMap K R_away)) := by
      rw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecCoeff]
    simp only [Category.assoc]
    rw [heq_over, hproj,
      show Spec.map (CommRingCat.ofHom (algebraMap K R_away)) =
          (Spec (.of R_away) ↘ Spec (.of K)) from (specOverSpec_over).symm,
      specMap_algebraMap_over, spec_mapIso_algEquiv_over (chartLocAlgEquiv K hm4)]
    exact chartParamOpenScheme_over_eq K hm4

/-- Dense open immersion from `chartParamOpenScheme K hm4` into
`𝔸(ULift (Fin (2 * m - 5)); Spec K)`. -/
noncomputable def chartOpenToAffineSpace (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamOpenScheme K hm4 ⟶ 𝔸(ULift.{u} (Fin (2 * m - 5)); Spec (.of K)) :=
  (eqToIso (chartParamOpenScheme_def K hm4)).hom ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (chartParamVar m) K) (Localization.Away (chartParamH K hm4)))) ≫
    (Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv K (chartVarEquiv hm4)).symm.toRingEquiv.toCommRingCatIso.op).hom ≫
    (Spec.mvPolynomialIsoAffineSpace K (2 * m - 5)).hom

instance instIsOpenImmersionChartOpenToAffineSpace (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    IsOpenImmersion (chartOpenToAffineSpace K hm4) := by
  dsimp only [chartOpenToAffineSpace]; infer_instance

instance instIsOverChartOpenToAffineSpace (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.Hom.IsOver (chartOpenToAffineSpace K hm4) (Spec (.of K)) where
  comp_over := by
    dsimp only [chartOpenToAffineSpace]
    rw [Category.assoc, Category.assoc, Category.assoc, Spec.mvPolynomialIsoAffineSpace_hom_over,
      spec_mapIso_algEquiv_over (MvPolynomial.renameEquiv K (chartVarEquiv hm4)).symm,
      specMap_algebraMap_over]
    exact chartParamOpenScheme_over_eq K hm4

/-- Dense open immersion from `chartParamOpenScheme K hm4` into `projectiveSpace K (2 * m - 5)`. -/
noncomputable def chartOpenToProjectiveSpace (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamOpenScheme K hm4 ⟶ projectiveSpace K (2 * m - 5) :=
  (eqToIso (chartParamOpenScheme_def K hm4)).hom ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (chartParamVar m) K) (Localization.Away (chartParamH K hm4)))) ≫
    (Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv K (chartVarEquiv hm4)).symm.toRingEquiv.toCommRingCatIso.op).hom ≫
    (projectiveSpaceChartIsoSpec K (2 * m - 5) 0).inv ≫
    projectiveSpaceChartι K (2 * m - 5) 0

instance instIsOpenImmersionChartOpenToProjectiveSpace (K : Type u) [Field K] {m : ℕ}
    (hm4 : 4 ≤ m) : IsOpenImmersion (chartOpenToProjectiveSpace K hm4) := by
  dsimp only [chartOpenToProjectiveSpace]; infer_instance

instance instIsOverChartOpenToProjectiveSpace (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.Hom.IsOver (chartOpenToProjectiveSpace K hm4) (Spec (.of K)) where
  comp_over := by
    dsimp only [chartOpenToProjectiveSpace]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, comp_over,
      ← comp_over (projectiveSpaceChartIsoSpec K (2 * m - 5) 0).hom (Spec (.of K)),
      Iso.inv_hom_id_assoc,
      spec_mapIso_algEquiv_over (MvPolynomial.renameEquiv K (chartVarEquiv hm4)).symm,
      specMap_algebraMap_over]
    exact chartParamOpenScheme_over_eq K hm4

private noncomputable def prodChartEquiv (K : Type u) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin (m - 3)) K ⊗[K] MvPolynomial (Fin (m - 2)) K ≃ₐ[K]
      MvPolynomial (chartParamVar m) K :=
  (MvPolynomial.tensorEquivSum K (Fin (m - 3)) (Fin (m - 2)) K).trans
    (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin (m - 3)) (Fin (m - 2))))

private noncomputable def prodChartProjOpenMap (K : Type u) [Field K] (m : ℕ) :
    pullback (Spec (.of (MvPolynomial (Fin (m - 3)) K)) ↘ Spec (.of K))
        (Spec (.of (MvPolynomial (Fin (m - 2)) K)) ↘ Spec (.of K)) ⟶
      (projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2)) :=
  let j₁ : Spec (.of (MvPolynomial (Fin (m - 3)) K)) ⟶ projectiveSpace K (m - 3) :=
    (projectiveSpaceChartIsoSpec K (m - 3) 0).inv ≫ projectiveSpaceChartι K (m - 3) 0
  let j₂ : Spec (.of (MvPolynomial (Fin (m - 2)) K)) ⟶ projectiveSpace K (m - 2) :=
    (projectiveSpaceChartIsoSpec K (m - 2) 0).inv ≫ projectiveSpaceChartι K (m - 2) 0
  have hj₁ : (Spec (.of (MvPolynomial (Fin (m - 3)) K)) ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) =
      j₁ ≫ (projectiveSpace K (m - 3) ↘ Spec (.of K)) := by
    rw [Category.comp_id]; dsimp only [j₁]; rw [Category.assoc, comp_over, comp_over]
  have hj₂ : (Spec (.of (MvPolynomial (Fin (m - 2)) K)) ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) =
      j₂ ≫ (projectiveSpace K (m - 2) ↘ Spec (.of K)) := by
    rw [Category.comp_id]; dsimp only [j₂]; rw [Category.assoc, comp_over, comp_over]
  pullback.map _ _ _ _ j₁ j₂ (𝟙 (Spec (.of K))) hj₁ hj₂

private instance instIsOpenImmersionProdChartProjOpenMap (K : Type u) [Field K] (m : ℕ) :
    IsOpenImmersion (prodChartProjOpenMap K m) := by
  dsimp only [prodChartProjOpenMap]
  have : IsOpenImmersion ((projectiveSpaceChartIsoSpec K (m - 3) 0).inv ≫
      projectiveSpaceChartι K (m - 3) 0) := inferInstance
  have : IsOpenImmersion ((projectiveSpaceChartIsoSpec K (m - 2) 0).inv ≫
      projectiveSpaceChartι K (m - 2) 0) := inferInstance
  exact Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _

private theorem prodChartProjOpenMap_fst (K : Type u) [Field K] (m : ℕ) :
    prodChartProjOpenMap K m ≫
      (projectiveSpace K (m - 3)).prodOverFieldFst K (projectiveSpace K (m - 2)) =
      pullback.fst (Spec (.of (MvPolynomial (Fin (m - 3)) K)) ↘ Spec (.of K))
        (Spec (.of (MvPolynomial (Fin (m - 2)) K)) ↘ Spec (.of K)) ≫
        ((projectiveSpaceChartIsoSpec K (m - 3) 0).inv ≫ projectiveSpaceChartι K (m - 3) 0) :=
  pullback.lift_fst _ _ _

/-- Dense open immersion from `chartParamOpenScheme K hm4` into
`ℙ^{m-3}_K ×_K ℙ^{m-2}_K`. -/
noncomputable def chartOpenToProdProjectiveSpace (K : Type u) [Field K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    chartParamOpenScheme K hm4 ⟶
      (projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2)) :=
  (eqToIso (chartParamOpenScheme_def K hm4)).hom ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (chartParamVar m) K) (Localization.Away (chartParamH K hm4)))) ≫
    (Scheme.Spec.mapIso (prodChartEquiv K m).toRingEquiv.toCommRingCatIso.op).hom ≫
    (pullbackSpecIso' K (MvPolynomial (Fin (m - 3)) K) (MvPolynomial (Fin (m - 2)) K)).inv ≫
    prodChartProjOpenMap K m

instance instIsOpenImmersionChartOpenToProdProjectiveSpace (K : Type u) [Field K] {m : ℕ}
    (hm4 : 4 ≤ m) : IsOpenImmersion (chartOpenToProdProjectiveSpace K hm4) := by
  dsimp only [chartOpenToProdProjectiveSpace]; infer_instance

instance instIsOverChartOpenToProdProjectiveSpace (K : Type u) [Field K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    Scheme.Hom.IsOver (chartOpenToProdProjectiveSpace K hm4) (Spec (.of K)) where
  comp_over := by
    let A := MvPolynomial (Fin (m - 3)) K
    let B := MvPolynomial (Fin (m - 2)) K
    dsimp only [chartOpenToProdProjectiveSpace]
    have hpb_over :
        (pullbackSpecIso' K A B).inv ≫ prodChartProjOpenMap K m ≫
          ((projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2)) ↘
            Spec (.of K)) =
          (Spec (.of (A ⊗[K] B)) ↘ Spec (.of K)) := by
      rw [← comp_over ((projectiveSpace K (m - 3)).prodOverFieldFst K (projectiveSpace K (m - 2)))
          (Spec (.of K)),
        ← Category.assoc (prodChartProjOpenMap K m), prodChartProjOpenMap_fst,
        Category.assoc, Category.assoc, comp_over, comp_over, ← Category.assoc,
        show (pullbackSpecIso' K A B).inv ≫ pullback.fst _ _ =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) from
            pullbackSpecIso_inv_fst K A B]
      exact specMap_algHom_comp_over (IsScalarTower.toAlgHom K A (A ⊗[K] B))
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hpb_over,
      spec_mapIso_algEquiv_over (prodChartEquiv K m), specMap_algebraMap_over]
    exact chartParamOpenScheme_over_eq K hm4

end BirationalCharts

/-! ### 2. Birationality, dimension, dominant projection, and Headline Theorem -/

section MainTheorem

/-- The rational projection $p : X_m \dashrightarrow \mathbb{P}^{m-2}_K$ (`projPartialHom`) is
dominant (`millicharge.tex`, line 315). -/
theorem isDominant_projPartialHom (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m) :
    IsDominant (projPartialHom K hm2) :=
  have _ : Surjective (projPartialHom K hm2) := ⟨surjective_projPartialHom K hm2⟩
  inferInstance

/-- Explicit birational equivalence over `Spec K` between $X_m$ and $\mathbb{A}^{2m-5}_K$ for
$m \ge 4$ over any characteristic-zero field `K`. -/
theorem birationalOver_affineOrbitSchemeOver_affineSpace (K : Type u) [Field K] [CharZero K]
    {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.BirationalOver
      (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K))
      (𝔸(ULift.{u} (Fin (2 * m - 5)); Spec (.of K)) ↘ Spec (.of K)) := by
  have _ : AlgebraicGeometry.IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) :=
    isIntegral_affineOrbitSchemeOver K hm4
  have _ : AlgebraicGeometry.IsIntegral 𝔸(ULift.{u} (Fin (2 * m - 5)); Spec (.of K)) :=
    inferInstance
  have h1 := IsOpenImmersion.birationalOver_of_irreducibleSpace (chartOpenToAffineOrbit K hm4)
    (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K))
    (chartParamOpenScheme K hm4 ↘ Spec (.of K))
    (comp_over (chartOpenToAffineOrbit K hm4) (Spec (.of K)))
  have h2 := IsOpenImmersion.birationalOver_of_irreducibleSpace (chartOpenToAffineSpace K hm4)
    (𝔸(ULift.{u} (Fin (2 * m - 5)); Spec (.of K)) ↘ Spec (.of K))
    (chartParamOpenScheme K hm4 ↘ Spec (.of K))
    (comp_over (chartOpenToAffineSpace K hm4) (Spec (.of K)))
  exact h1.symm.trans h2

/-- Explicit birational equivalence over `Spec K` between $X_m$ and $\mathbb{P}^{2m-5}_K$ for
$m \ge 4$ over any characteristic-zero field `K`. -/
theorem birationalOver_affineOrbitSchemeOver_projectiveSpace (K : Type u) [Field K] [CharZero K]
    {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.BirationalOver
      (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K))
      (projectiveSpace K (2 * m - 5) ↘ Spec (.of K)) := by
  have _ : AlgebraicGeometry.IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) :=
    isIntegral_affineOrbitSchemeOver K hm4
  have _ : AlgebraicGeometry.IsIntegral (projectiveSpace K (2 * m - 5)) :=
    isIntegral_projectiveSpace K (2 * m - 5)
  have h1 := IsOpenImmersion.birationalOver_of_irreducibleSpace (chartOpenToAffineOrbit K hm4)
    (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K))
    (chartParamOpenScheme K hm4 ↘ Spec (.of K))
    (comp_over (chartOpenToAffineOrbit K hm4) (Spec (.of K)))
  have h2 := IsOpenImmersion.birationalOver_of_irreducibleSpace
    (chartOpenToProjectiveSpace K hm4)
    (projectiveSpace K (2 * m - 5) ↘ Spec (.of K))
    (chartParamOpenScheme K hm4 ↘ Spec (.of K))
    (comp_over (chartOpenToProjectiveSpace K hm4) (Spec (.of K)))
  exact h1.symm.trans h2

/-- Explicit birational equivalence over `Spec K` between $X_m$ and
$\mathbb{P}^{m-3}_K \times_K \mathbb{P}^{m-2}_K$ (`millicharge.tex`, line 323) for $m \ge 4$. -/
theorem birationalOver_affineOrbitSchemeOver_prod (K : Type u) [Field K] [CharZero K]
    {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.BirationalOver
      (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K))
      ((projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2)) ↘ Spec (.of K)) := by
  have _ : AlgebraicGeometry.IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) :=
    isIntegral_affineOrbitSchemeOver K hm4
  have _ := isGeometricallyIntegralVarietyOver_projectiveSpace K (m - 3)
  have _ := isGeometricallyIntegralVarietyOver_projectiveSpace K (m - 2)
  have _ : AlgebraicGeometry.IsIntegral
      ((projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2))) :=
    (inferInstance :
      ((projectiveSpace K (m - 3)).prodOverField K
        (projectiveSpace K (m - 2))).IsVarietyOver K).toIsIntegral
  have h1 := IsOpenImmersion.birationalOver_of_irreducibleSpace (chartOpenToAffineOrbit K hm4)
    (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K))
    (chartParamOpenScheme K hm4 ↘ Spec (.of K))
    (comp_over (chartOpenToAffineOrbit K hm4) (Spec (.of K)))
  have h2 := IsOpenImmersion.birationalOver_of_irreducibleSpace
    (chartOpenToProdProjectiveSpace K hm4)
    ((projectiveSpace K (m - 3)).prodOverField K (projectiveSpace K (m - 2)) ↘ Spec (.of K))
    (chartParamOpenScheme K hm4 ↘ Spec (.of K))
    (comp_over (chartOpenToProdProjectiveSpace K hm4) (Spec (.of K)))
  exact h1.symm.trans h2

/-- Forward rationality direction over any characteristic-zero field `K`: for $m \ge 4$,
`affineOrbitSchemeOver K hm` is rational over `Spec (.of K)`. -/
theorem isRationalOver_affineOrbitSchemeOver_of_four_le (K : Type u) [Field K] [CharZero K]
    {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.IsRationalOver (affineOrbitSchemeOver K (by omega : 1 ≤ m) ↘ Spec (.of K)) :=
  (birationalOver_affineOrbitSchemeOver_affineSpace K hm4).isRationalOver

/-- Forward rationality direction over $\mathbb{Q}$: for $m \ge 4$, `affineOrbitScheme hm` is
rational over `Spec (.of ℚ)`. -/
theorem isRationalOver_affineOrbitScheme_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    Scheme.IsRationalOver (affineOrbitScheme (by omega : 1 ≤ m) ↘ Spec (.of ℚ)) :=
  isRationalOver_affineOrbitSchemeOver_of_four_le ℚ hm4

/-- Algebraic dimension of `affineOrbitSchemeOver K hm` over $K$ equals $2m - 5$ for
$m \ge 4$. -/
theorem varietyDim_affineOrbitSchemeOver (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    @Scheme.varietyDim K _ (affineOrbitSchemeOver K (by omega : 1 ≤ m)) _
      (isIntegral_affineOrbitSchemeOver K hm4) = 2 * m - 5 := by
  have _ : AlgebraicGeometry.IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) :=
    isIntegral_affineOrbitSchemeOver K hm4
  have _ : AlgebraicGeometry.IsIntegral 𝔸(ULift.{u} (Fin (2 * m - 5)); Spec (.of K)) :=
    inferInstance
  have h1 := Scheme.varietyDim_eq_of_isOpenImmersion K (chartOpenToAffineOrbit K hm4)
  have h2 := Scheme.varietyDim_eq_of_isOpenImmersion K (chartOpenToAffineSpace K hm4)
  exact h1.symm.trans (h2.trans (AffineSpace.varietyDim_fin K (2 * m - 5)))

/-- Algebraic dimension of `affineOrbitScheme hm` over $\mathbb{Q}$ equals $2m - 5$ for
$m \ge 4$. -/
theorem varietyDim_affineOrbitScheme {m : ℕ} (hm4 : 4 ≤ m) :
    @Scheme.varietyDim ℚ _ (affineOrbitScheme (by omega : 1 ≤ m)) _
      (isIntegral_affineOrbitScheme hm4) = 2 * m - 5 :=
  varietyDim_affineOrbitSchemeOver ℚ hm4

/-- Topological Krull dimension of `affineOrbitSchemeOver K hm` equals `2 * m - 5` for $m \ge 4$. -/
theorem topologicalKrullDim_affineOrbitSchemeOver (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    topologicalKrullDim (affineOrbitSchemeOver K (by omega : 1 ≤ m)) = (2 * m - 5 : ℕ) := by
  have _ : (affineOrbitSchemeOver K (by omega : 1 ≤ m)).IsProperVarietyOver K :=
    isProperVarietyOver_affineOrbitSchemeOver K hm4
  have _ : AlgebraicGeometry.IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) :=
    isIntegral_affineOrbitSchemeOver K hm4
  rw [Scheme.topologicalKrullDim_eq_varietyDim K, varietyDim_affineOrbitSchemeOver K hm4]

/-- Topological Krull dimension of `affineOrbitScheme hm` equals `2 * m - 5` for $m \ge 4$. -/
theorem topologicalKrullDim_affineOrbitScheme {m : ℕ} (hm4 : 4 ≤ m) :
    topologicalKrullDim (affineOrbitScheme (by omega : 1 ≤ m)) = (2 * m - 5 : ℕ) :=
  topologicalKrullDim_affineOrbitSchemeOver ℚ hm4

/-- **Headline Theorem over any characteristic-zero field `K` (`millicharge.tex`, lines 265–266)**:
for $m \ge 1$, `affineOrbitSchemeOver K hm1` is rational over `Spec (.of K)` if and only if
$m \ge 4$. -/
theorem isRationalOver_affineOrbitSchemeOver_iff (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm1 : 1 ≤ m) :
    Scheme.IsRationalOver (affineOrbitSchemeOver K hm1 ↘ Spec (.of K)) ↔ 4 ≤ m := by
  refine ⟨fun hrat ↦ ?_, fun hm4 ↦ isRationalOver_affineOrbitSchemeOver_of_four_le K hm4⟩
  by_contra! hm_lt
  exact not_isRationalOver_affineOrbitSchemeOver_of_lt_four K hm1 hm_lt hrat

/-- **Headline Theorem over $\mathbb{Q}$ (`millicharge.tex`, lines 265–266)**: for $m \ge 1$,
$X_m$ is rational over $\mathrm{Spec}\,\mathbb{Q}$ if and only if $m \ge 4$. -/
theorem isRationalOver_affineOrbitScheme_iff {m : ℕ} (hm1 : 1 ≤ m) :
    Scheme.IsRationalOver (affineOrbitScheme hm1 ↘ Spec (.of ℚ)) ↔ 4 ≤ m :=
  isRationalOver_affineOrbitSchemeOver_iff ℚ hm1

/-- Combined statement of the main theorem of Gripaios (`millicharge.tex`, lines 265–266):
$X_m$ is rational over $\mathrm{Spec}\,\mathbb{Q}$ if and only if $m \ge 4$, in which case its
algebraic and Krull dimensions equal $2m - 5$. -/
theorem rationality_and_dim_affineOrbitScheme {m : ℕ} (hm1 : 1 ≤ m) :
    (Scheme.IsRationalOver (affineOrbitScheme hm1 ↘ Spec (.of ℚ)) ↔ 4 ≤ m) ∧
      (∀ hm4 : 4 ≤ m,
        @Scheme.varietyDim ℚ _ (affineOrbitScheme hm1) _
            (isIntegral_affineOrbitScheme hm4) = 2 * m - 5 ∧
          topologicalKrullDim (affineOrbitScheme hm1) = (2 * m - 5 : ℕ)) :=
  ⟨isRationalOver_affineOrbitScheme_iff hm1, fun hm4 ↦
    ⟨varietyDim_affineOrbitScheme hm4, topologicalKrullDim_affineOrbitScheme hm4⟩⟩

end MainTheorem

/-! ### 3. Corollaries: infinite orbits, scheme-theoretic density, and cone hyperplanes -/

section Corollaries

private theorem sum_eq_three_of_ge {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → M) (hf : ∀ j : Fin n, 3 ≤ j.1 → f j = 0) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  let s : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦
    hf j (by simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj; omega)]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton, add_assoc]

private theorem sum_eq_four_of_ge {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n → M) (hf : ∀ j : Fin n, 4 ≤ j.1 → f j = 0) :
    ∑ j : Fin n, f j =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  let s : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦
    hf j (by simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj; omega)]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
  simp only [add_assoc]

private theorem sum_fin_split_mid {M : Type*} [AddCommMonoid M] {m : ℕ} (hm2 : 2 ≤ m)
    (f : Fin m → M) :
    ∑ i : Fin m, f i =
      f ⟨0, by omega⟩ + (∑ j : Fin (m - 2), f ⟨j.1 + 1, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  let e₁ : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
  let e₂ : Fin ((m - 2) + 1) ≃ Fin (m - 1) := finCongr (by omega)
  rw [← e₁.sum_comp, Fin.sum_univ_castSucc]
  have hmid : ∑ j : Fin (m - 1), f (e₁ j.castSucc) =
      f ⟨0, by omega⟩ + ∑ j : Fin (m - 2), f ⟨j.1 + 1, by omega⟩ := by
    rw [← e₂.sum_comp, Fin.sum_univ_succ]; congr 1
  rw [hmid, show e₁ (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ from Fin.ext (by simp [e₁])]

private def infFamilyV (K : Type*) [Field K] {m : ℕ} (_hm4 : 4 ≤ m) : Fin m → K :=
  fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then 1 else if i.1 = 2 then 1
    else if i.1 = 3 then -3 else 0

private def infFamilyT (K : Type*) [Field K] {m : ℕ} (_hm4 : 4 ≤ m) (c : K) : Fin m → K :=
  fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -c - 1 else if i.1 = 2 then c else 0

private theorem sum_infFamilyV (K : Type*) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    ∑ i : Fin m, infFamilyV K hm4 i = 0 := by
  rw [sum_eq_four_of_ge hm4 _ fun i hi ↦ by
    simp [infFamilyV, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega,
      show i.1 ≠ 2 by omega, show i.1 ≠ 3 by omega]]
  simp [infFamilyV]; ring

private theorem infFamilyT_mem_fiberSubspace (K : Type*) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (c : K) :
    infFamilyT K hm4 c ∈ fiberSubspace (infFamilyV K hm4) := by
  rw [mem_fiberSubspace_iff]
  refine ⟨?_, ?_⟩
  · rw [sum_eq_three_of_ge (by omega : 3 ≤ m) _ fun i hi ↦ by
      simp [infFamilyT, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]]
    simp [infFamilyT]
  · rw [sum_eq_three_of_ge (by omega : 3 ≤ m) _ fun i hi ↦ by
      simp [infFamilyT, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]]
    simp [infFamilyT, infFamilyV]

private theorem sum_sq_infFamilyT_mul_V (K : Type*) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (c : K) :
    ∑ i : Fin m, infFamilyT K hm4 c i ^ 2 * infFamilyV K hm4 i = 2 * c ^ 2 + 2 * c + 2 := by
  rw [sum_eq_three_of_ge (by omega : 3 ≤ m) _ fun i hi ↦ by
    simp [infFamilyT, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]]
  simp [infFamilyT, infFamilyV]; ring

/-- For $m \le 3$ over any characteristic-zero field `K`, every degree-3 PTE solution satisfies
$y = x \circ \sigma$ for some permutation $\sigma \in S_m$, so `NonPermPTEOrbit K m` is empty
(`millicharge.tex`, Footnote 1, line 234). -/
theorem isEmpty_nonPermPTEOrbit_of_le_three (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm3 : m ≤ 3) : IsEmpty (NonPermPTEOrbit K m) :=
  ⟨fun q ↦ Quotient.inductionOn q fun p ↦
    let ⟨σ, hσ⟩ := exists_perm_of_isPTE_of_le hm3 (isDegreeThreePTE_def p.1.1 p.1.2 ▸ p.2.1)
    p.2.2 σ hσ⟩

/-- For $m \ge 4$ over any characteristic-zero field `K`, there are infinitely many orbits of
degree-3 PTE solutions modulo both permutation ($S_m \times S_m$) and affine ($K^\times \ltimes
K$) symmetries after removing all pairs with $y_i = x_i$ (and all permutation solutions
$y = x \circ \sigma$) (`millicharge.tex`, line 246). -/
theorem infinite_nonPermPTEOrbitOver_of_four_le (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm4 : 4 ≤ m) : Infinite (NonPermPTEOrbit K m) := by
  let v := infFamilyV K hm4
  let s := sectionU v
  have hs_pte : IsPTEUV s v := isPTEUV_sectionU (sum_infFamilyV K hm4)
  have hv0 : v ⟨0, by omega⟩ = 1 := by simp [v, infFamilyV]
  have hv1 : v ⟨1, by omega⟩ = 1 := by simp [v, infFamilyV]
  have hv2 : v ⟨2, by omega⟩ = 1 := by simp [v, infFamilyV]
  have hv3 : v ⟨3, by omega⟩ = -3 := by simp [v, infFamilyV]
  have hs1 : s ⟨1, by omega⟩ = s ⟨0, by omega⟩ + 2 := by
    have h := sectionU_succ_sub (K := K) (m := m) (k := 0) (by omega) v
    dsimp only [s] at *; rw [hv0, hv1] at h; linear_combination h
  have hs2 : s ⟨2, by omega⟩ = s ⟨0, by omega⟩ + 4 := by
    have h := sectionU_succ_sub (K := K) (m := m) (k := 1) (by omega) v
    dsimp only [s] at *; rw [hv1, hv2, hs1] at h; linear_combination h
  have hs3 : s ⟨3, by omega⟩ = s ⟨0, by omega⟩ + 2 := by
    have h := sectionU_succ_sub (K := K) (m := m) (k := 2) (by omega) v
    dsimp only [s] at *; rw [hv2, hv3, hs2] at h; linear_combination h
  have hsum_st : ∀ k : K, ∑ i : Fin m, s i * infFamilyT K hm4 k i * v i = -2 + 2 * k := by
    intro k
    rw [sum_eq_three_of_ge (by omega : 3 ≤ m) _ fun i hi ↦ by
      simp [infFamilyT, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]]
    have ht0 : infFamilyT K hm4 k ⟨0, by omega⟩ = 1 := by simp [infFamilyT]
    have ht1 : infFamilyT K hm4 k ⟨1, by omega⟩ = -k - 1 := by simp [infFamilyT]
    have ht2 : infFamilyT K hm4 k ⟨2, by omega⟩ = k := by simp [infFamilyT]
    rw [ht0, ht1, ht2, hv0, hv1, hv2, hs1, hs2]
    ring
  have hden_pos : ∀ c : ℕ,
      (0 : K) ≠ 2 * ((c + 2 : ℕ) : K) ^ 2 + 2 * ((c + 2 : ℕ) : K) + 2 := fun c heq ↦ by
    have hnat : (2 * (c + 2) ^ 2 + 2 * (c + 2) + 2 : ℕ) = 0 := by
      apply Nat.cast_injective (R := K); push_cast at heq ⊢; exact heq.symm
    omega
  have hden_ne : ∀ c : ℕ, ((c + 2 : ℕ) : K) ^ 2 + ((c + 2 : ℕ) : K) + 1 ≠ 0 := by
    intro c h0
    apply (hden_pos c).symm
    linear_combination 2 * h0
  have hlam_ne : ∀ c : ℕ, secantLambda s (infFamilyT K hm4 ((c + 2 : ℕ) : K)) v ≠ 0 := by
    intro c
    rw [secantLambda_def, sum_sq_infFamilyT_mul_V K hm4 ((c + 2 : ℕ) : K),
      hsum_st ((c + 2 : ℕ) : K)]
    refine div_ne_zero (fun h0 ↦ ?_) (hden_pos c).symm
    have hnat : (4 * c + 4 : ℕ) = 0 := by
      apply Nat.cast_injective (R := K); push_cast at h0 ⊢; linear_combination -h0
    omega
  have hlam_eq : ∀ c : ℕ,
      secantLambda s (infFamilyT K hm4 ((c + 2 : ℕ) : K)) v =
        (2 - 2 * ((c + 2 : ℕ) : K)) /
          (((c + 2 : ℕ) : K) ^ 2 + ((c + 2 : ℕ) : K) + 1) := by
    intro c
    rw [secantLambda_def, sum_sq_infFamilyT_mul_V K hm4 ((c + 2 : ℕ) : K),
      hsum_st ((c + 2 : ℕ) : K)]
    have hd := hden_ne c
    field_simp [hd]
    ring
  let uF : ℕ → Fin m → K := fun c ↦ secantPoint s (infFamilyT K hm4 ((c + 2 : ℕ) : K)) v
  have hu_pte : ∀ c : ℕ, IsPTEUV (uF c) v := fun c ↦
    isPTEUV_secantPoint hs_pte (infFamilyT_mem_fiberSubspace K hm4 ((c + 2 : ℕ) : K))
      (by rw [sum_sq_infFamilyT_mul_V]; exact (hden_pos c).symm)
  have hne_join : ∀ c : ℕ, joinUV (uF c) v ≠ 0 := fun c h ↦ by
    have h0 := congrFun ((joinUV_eq_zero_iff).mp h).2 ⟨0, by omega⟩
    simp [v, infFamilyV] at h0
  let pt : ℕ → affineOrbitPointSet K m := fun c ↦
    ⟨Projectivization.mk K (joinUV (uF c) v) (hne_join c),
      (mem_affineOrbitPointSet_mk_iff (uF c) v (hne_join c)).mpr (hu_pte c)⟩
  have hpt_inj : Function.Injective pt := by
    intro c₁ c₂ heq
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (congrArg Subtype.val heq)
    have ha1 : (a : K) = 1 := by
      have hv0' := congrFun ha (vCoord ⟨0, by omega⟩)
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, joinUV_vCoord, v, infFamilyV,
        ↓reduceIte, mul_one] at hv0'
      exact hv0'
    have hu0 : uF c₁ ⟨0, by omega⟩ = uF c₂ ⟨0, by omega⟩ := by
      have hu := congrFun ha (uCoord ⟨0, by omega⟩)
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, ha1, one_mul, joinUV_uCoord] at hu
      exact hu.symm
    have hu2 : uF c₁ ⟨2, by omega⟩ = uF c₂ ⟨2, by omega⟩ := by
      have hu := congrFun ha (uCoord ⟨2, by omega⟩)
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, ha1, one_mul, joinUV_uCoord] at hu
      exact hu.symm
    simp only [uF, secantPoint_apply, infFamilyT, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at hu0 hu2
    have hlam_eq' : secantLambda s (infFamilyT K hm4 ((c₁ + 2 : ℕ) : K)) v =
        secantLambda s (infFamilyT K hm4 ((c₂ + 2 : ℕ) : K)) v := by
      linear_combination hu0
    have hc_eq : ((c₁ + 2 : ℕ) : K) = ((c₂ + 2 : ℕ) : K) := by
      apply mul_left_cancel₀ (hlam_ne c₁)
      linear_combination hu2 - ((c₂ + 2 : ℕ) : K) * hlam_eq'
    have hnat : c₁ + 2 = c₂ + 2 := Nat.cast_injective hc_eq
    omega
  let s0 : K := s ⟨0, by omega⟩
  let dP : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  let lP : Polynomial K := 2 - 2 * Polynomial.X
  let u0P : Polynomial K := Polynomial.C s0 * dP + lP
  let u1P : Polynomial K := Polynomial.C (s0 + 2) * dP + lP * (-Polynomial.X - 1)
  let u2P : Polynomial K := Polynomial.C (s0 + 4) * dP + lP * Polynomial.X
  let u3P : Polynomial K := Polynomial.C (s0 + 2) * dP
  let ΔPoly : Polynomial K :=
    u0P ^ 3 + u1P ^ 3 + u2P ^ 3 - 3 * u3P ^ 3 + dP ^ 2 * (u0P + u1P + u2P - 27 * u3P)
  have hΔ2 : ΔPoly.eval (2 : K) = -2880 := by
    simp only [ΔPoly, u0P, u1P, u2P, u3P, lP, dP, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  have hΔ_ne : ΔPoly ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero] at hΔ2
    norm_num at hΔ2
  have hpow4_diff : ∀ c : ℕ,
      powerSum 4 (fromUVX (uF c) v) - powerSum 4 (fromUVY (uF c) v) =
        8 * ΔPoly.eval ((c + 2 : ℕ) : K) /
          (((c + 2 : ℕ) : K) ^ 2 + ((c + 2 : ℕ) : K) + 1) ^ 3 := by
    intro c
    let k : K := ((c + 2 : ℕ) : K)
    let D : K := k ^ 2 + k + 1
    let l : K := 2 - 2 * k
    have hd : D ≠ 0 := hden_ne c
    rw [eq_div_iff (pow_ne_zero 3 hd)]
    have hsub : powerSum 4 (fromUVX (uF c) v) - powerSum 4 (fromUVY (uF c) v) =
        ∑ i : Fin m, (fromUVX (uF c) v i ^ 4 - fromUVY (uF c) v i ^ 4) := by
      simp only [powerSum_apply, Finset.sum_sub_distrib]
    rw [hsub, sum_eq_four_of_ge hm4 _ fun i hi ↦ by
      simp [fromUVX_apply, fromUVY_apply, v, infFamilyV,
        show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega,
        show i.1 ≠ 2 by omega, show i.1 ≠ 3 by omega]]
    have hxy : ∀ (a b : K), (a + b) ^ 4 - (a - b) ^ 4 = 8 * (a ^ 3 * b + a * b ^ 3) :=
      fun a b ↦ by ring
    simp only [fromUVX_apply, fromUVY_apply, hxy]
    have hu_mul : ∀ i : Fin m, D * uF c i = s i * D + l * infFamilyT K hm4 k i := by
      intro i
      dsimp only [uF]
      rw [secantPoint_apply, hlam_eq c]
      change D * (s i + (l / D) * infFamilyT K hm4 k i) = s i * D + l * infFamilyT K hm4 k i
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd]
      ring
    have hmul3 : ∀ i : Fin m,
        (uF c i ^ 3 * v i + uF c i * v i ^ 3) * D ^ 3 =
          (D * uF c i) ^ 3 * v i + D ^ 2 * (D * uF c i) * v i ^ 3 := fun i ↦ by ring
    have hfac : ∀ a b c' d' : K,
        (8 * a + 8 * b + 8 * c' + 8 * d') * D ^ 3 =
          8 * (a * D ^ 3 + b * D ^ 3 + c' * D ^ 3 + d' * D ^ 3) := fun _ _ _ _ ↦ by ring
    rw [hfac, hmul3 ⟨0, by omega⟩, hmul3 ⟨1, by omega⟩, hmul3 ⟨2, by omega⟩, hmul3 ⟨3, by omega⟩,
      hu_mul ⟨0, by omega⟩, hu_mul ⟨1, by omega⟩, hu_mul ⟨2, by omega⟩, hu_mul ⟨3, by omega⟩,
      hv0, hv1, hv2, hv3, hs1, hs2, hs3]
    simp only [infFamilyT, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    simp only [ΔPoly, u0P, u1P, u2P, u3P, lP, dP, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    dsimp only [s0, D, l, k]
    ring
  let C := {c : ℕ // ΔPoly.eval ((c + 2 : ℕ) : K) ≠ 0}
  have hC_inf : Infinite C := by
    classical
    have hfin : ({c : ℕ | ΔPoly.eval ((c + 2 : ℕ) : K) = 0}).Finite := by
      refine Finite.of_injective
        (fun c : {c : ℕ | ΔPoly.eval ((c + 2 : ℕ) : K) = 0} ↦
          (⟨((c.1 + 2 : ℕ) : K), Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hΔ_ne).mpr c.2)⟩ : ΔPoly.roots.toFinset))
        fun c₁ c₂ h ↦ Subtype.ext <| by
          have hc : ((c₁.1 + 2 : ℕ) : K) = ((c₂.1 + 2 : ℕ) : K) := congrArg Subtype.val h
          have hnat : c₁.1 + 2 = c₂.1 + 2 := Nat.cast_injective hc
          omega
    have hset_inf : ({c : ℕ | ΔPoly.eval ((c + 2 : ℕ) : K) ≠ 0}).Infinite :=
      ((Set.infinite_univ (α := ℕ)).sdiff hfin).mono fun _ hc ↦ by simpa using hc
    exact hset_inf.to_subtype
  have hnonperm : ∀ c : C, ∀ σ : Equiv.Perm (Fin m),
      fromUVY (uF c.1) v ≠ fromUVX (uF c.1) v ∘ σ := by
    intro c σ hσ
    have hpow_eq : powerSum 4 (fromUVY (uF c.1) v) = powerSum 4 (fromUVX (uF c.1) v) := by
      rw [hσ]; simp only [powerSum_apply, Function.comp_apply]
      exact Equiv.sum_comp σ fun i ↦ fromUVX (uF c.1) v i ^ 4
    have hdiff0 : powerSum 4 (fromUVX (uF c.1) v) - powerSum 4 (fromUVY (uF c.1) v) = 0 :=
      sub_eq_zero.mpr hpow_eq.symm
    rw [hpow4_diff c.1] at hdiff0
    have hnum0 := (div_eq_zero_iff.mp hdiff0).resolve_right (pow_ne_zero 3 (hden_ne c.1))
    have h80 : (8 : K) ≠ 0 := by norm_num
    exact c.2 ((mul_eq_zero.mp hnum0).resolve_left h80)
  let pair : C → NonPermPTEPair K m := fun c ↦
    ⟨(fromUVX (uF c.1) v, fromUVY (uF c.1) v),
      (isPTEUV_iff_isDegreeThreePTE_fromUV.mp (hu_pte c.1)).1, hnonperm c⟩
  by_contra hnot
  have : Finite (NonPermPTEOrbit K m) := not_infinite_iff_finite.mp hnot
  let o : C → NonPermPTEOrbit K m := fun c ↦ Quotient.mk (nonPermPTESetoid K m) (pair c)
  have hex_perm : ∀ c : C, ∃ (σ τ : Equiv.Perm (Fin m)),
      AffinePairEquiv (((o c).out.1.1 ∘ σ), ((o c).out.1.2 ∘ τ)) (pair c).1 := by
    intro c
    have heq : PermAffinePairEquiv (o c).out.1 (pair c).1 :=
      Quotient.exact (Quotient.out_eq (o c))
    rw [permAffinePairEquiv_iff] at heq
    rcases heq with ⟨σ, τ, a, b, h1, h2⟩
    exact ⟨σ, τ, affinePairEquiv_iff.mpr ⟨a, b, h1, h2⟩⟩
  let σc : C → Equiv.Perm (Fin m) := fun c ↦ (hex_perm c).choose
  let τc : C → Equiv.Perm (Fin m) := fun c ↦ (hex_perm c).choose_spec.choose
  let enc : C → NonPermPTEOrbit K m × Equiv.Perm (Fin m) × Equiv.Perm (Fin m) :=
    fun c ↦ (o c, σc c, τc c)
  have henc_inj : Function.Injective enc := by
    intro c₁ c₂ heq
    have ho : o c₁ = o c₂ := congrArg Prod.fst heq
    have hσ : σc c₁ = σc c₂ := congrArg (fun x ↦ x.2.1) heq
    have hτ : τc c₁ = τc c₂ := congrArg (fun x ↦ x.2.2) heq
    have haff1 : AffinePairEquiv (((o c₁).out.1.1 ∘ σc c₁), ((o c₁).out.1.2 ∘ τc c₁))
        (pair c₁).1 := (hex_perm c₁).choose_spec.choose_spec
    have haff2 : AffinePairEquiv (((o c₂).out.1.1 ∘ σc c₂), ((o c₂).out.1.2 ∘ τc c₂))
        (pair c₂).1 := (hex_perm c₂).choose_spec.choose_spec
    rw [← ho, ← hσ, ← hτ] at haff2
    have haff12 : AffinePairEquiv (pair c₁).1 (pair c₂).1 := haff1.symm.trans haff2
    let nc : C → NonConstantPTEPair K m := fun c ↦
      ⟨(fromUVX (uF c.1) v, fromUVY (uF c.1) v),
        (isPTEUV_iff_isDegreeThreePTE_fromUV.mp (hu_pte c.1)).1, (pair c).not_isConstantPair⟩
    have hquot : Quotient.mk (nonConstantPTESetoid K m) (nc c₁) =
        Quotient.mk (nonConstantPTESetoid K m) (nc c₂) :=
      Quotient.sound haff12
    have hpt_eq : pt c₁.1 = pt c₂.1 := by
      dsimp only [pt]
      rw [← nonConstantPTEOrbitEquiv_mk_fromUV (by omega : 1 ≤ m) (hu_pte c₁.1)
          (hne_join c₁.1) (pair c₁).not_isConstantPair,
        ← nonConstantPTEOrbitEquiv_mk_fromUV (by omega : 1 ≤ m) (hu_pte c₂.1)
          (hne_join c₂.1) (pair c₂).not_isConstantPair]
      exact congrArg (nonConstantPTEOrbitEquiv K (by omega : 1 ≤ m)) hquot
    exact Subtype.ext (hpt_inj hpt_eq)
  have : Finite C := Finite.of_injective enc henc_inj
  exact not_finite C

/-- Over $\mathbb{Q}$, there are infinitely many permutation-and-affine orbits of non-trivial
degree-3 PTE solutions for every $m \ge 4$ (`millicharge.tex`, line 246). -/
theorem infinite_nonPermPTEOrbit_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    Infinite (NonPermPTEOrbit ℚ m) :=
  infinite_nonPermPTEOrbitOver_of_four_le ℚ hm4

/-- **Scheme-theoretic Zariski density of rational points on $X_m$** (`millicharge.tex`, line
269): for $m \ge 4$, every nonempty open subscheme `W` of `affineOrbitScheme hm1` contains a
$\mathbb{Q}$-rational point $\sigma : \mathrm{Spec}\,\mathbb{Q} \to X_m$. -/
theorem exists_ratPoint_mem_open_affineOrbitScheme {m : ℕ} (hm4 : 4 ≤ m)
    (W : (affineOrbitScheme (by omega : 1 ≤ m)).Opens)
    (hW : (W : Set (affineOrbitScheme (by omega : 1 ≤ m))).Nonempty) :
    ∃ σ : Spec (.of ℚ) ⟶ affineOrbitScheme (by omega : 1 ≤ m),
      σ (IsLocalRing.closedPoint ℚ) ∈ W := by
  let X := affineOrbitScheme (by omega : 1 ≤ m)
  let j := chartOpenToAffineOrbit ℚ hm4
  have _ : AlgebraicGeometry.IsIntegral X := isIntegral_affineOrbitScheme hm4
  let W_U : (chartParamOpenScheme ℚ hm4).Opens := j ⁻¹ᵁ W
  have hW_U : (W_U : Set (chartParamOpenScheme ℚ hm4)).Nonempty :=
    (j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).exists_mem_open
      W.isOpen hW
  let R_param := CommRingCat.of (MvPolynomial (chartParamVar m) ℚ)
  let U0 : (Spec R_param).Opens := PrimeSpectrum.basicOpen (chartParamH ℚ hm4)
  let eBasic : U0.toScheme ≅ Spec (.of (Localization.Away (chartParamH ℚ hm4))) :=
    basicOpenIsoSpecAway (R := R_param) (chartParamH ℚ hm4)
  let eIso : U0.toScheme ≅ chartParamOpenScheme ℚ hm4 :=
    eBasic.trans (eqToIso (chartParamOpenScheme_def ℚ hm4)).symm
  let W0 : (Spec R_param).Opens := U0.ι ''ᵁ (eIso.hom ⁻¹ᵁ W_U)
  have hW0_ne : (W0 : Set (Spec R_param)).Nonempty := by
    obtain ⟨u, hu⟩ := hW_U
    refine ⟨U0.ι (eIso.inv u), eIso.inv u, ?_, rfl⟩
    change eIso.hom (eIso.inv u) ∈ W_U
    rw [← Scheme.Hom.comp_apply, eIso.inv_hom_id]
    exact hu
  obtain ⟨z, hzW0⟩ := hW0_ne
  let W0_set : Set (PrimeSpectrum (MvPolynomial (chartParamVar m) ℚ)) :=
    (W0 : Set (Spec R_param))
  have hzW0' : (z : PrimeSpectrum (MvPolynomial (chartParamVar m) ℚ)) ∈ W0_set := hzW0
  obtain ⟨_, ⟨f, rfl⟩, hfz, hf_le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzW0' W0.isOpen
  have hf_ne : f ≠ 0 := by
    rintro rfl
    dsimp only at hfz
    rw [PrimeSpectrum.basicOpen_zero, TopologicalSpace.Opens.coe_bot] at hfz
    exact hfz
  have hfH_ne : f * chartParamH ℚ hm4 ≠ 0 := mul_ne_zero hf_ne (chartParamH_ne_zero ℚ hm4)
  have hex : ∃ x : chartParamVar m → ℚ, MvPolynomial.eval x (f * chartParamH ℚ hm4) ≠ 0 := by
    by_contra! hall
    exact hfH_ne (MvPolynomial.funext_iff.mpr fun x ↦ by simpa using hall x)
  obtain ⟨x, hx⟩ := hex
  rw [map_mul] at hx
  have hx_f : MvPolynomial.eval x f ≠ 0 := left_ne_zero_of_mul hx
  have hx_H : MvPolynomial.eval x (chartParamH ℚ hm4) ≠ 0 := right_ne_zero_of_mul hx
  let ψ : Localization.Away (chartParamH ℚ hm4) →ₐ[ℚ] ℚ :=
    IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval x) (chartParamH ℚ hm4)
      (isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.coe_aeval_eq_eval] using hx_H))
  let σU : Spec (.of ℚ) ⟶ chartParamOpenScheme ℚ hm4 :=
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (eqToIso (chartParamOpenScheme_def ℚ hm4)).inv
  refine ⟨σU ≫ j, ?_⟩
  have hσU_mem : σU (IsLocalRing.closedPoint ℚ) ∈ W_U := by
    have hpt_W0 : (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom))
        (IsLocalRing.closedPoint ℚ) ∈ (PrimeSpectrum.basicOpen f :
          Set (PrimeSpectrum (MvPolynomial (chartParamVar m) ℚ))) := by
      change f ∉ (PrimeSpectrum.comap (MvPolynomial.aeval x).toRingHom
        (IsLocalRing.closedPoint ℚ)).asIdeal
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      change MvPolynomial.eval x f ∉ (IsLocalRing.closedPoint ℚ).asIdeal
      intro hmem
      have h0 : MvPolynomial.eval x f = 0 := by
        simpa [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint ℚ).asIdeal] using hmem
      exact hx_f h0
    have hW0_pt : (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom))
        (IsLocalRing.closedPoint ℚ) ∈ W0 := hf_le hpt_W0
    have hcomp_spec :
        σU ≫ eIso.inv ≫ U0.ι =
          Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) := by
      have heinv : eIso.inv = (eqToIso (chartParamOpenScheme_def ℚ hm4)).hom ≫ eBasic.inv := rfl
      have hbasic :
          eBasic.inv ≫ U0.ι =
            Spec.map (CommRingCat.ofHom
              (algebraMap (MvPolynomial (chartParamVar m) ℚ)
                (Localization.Away (chartParamH ℚ hm4)))) := by
        dsimp only [eBasic]
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := R_param), Iso.inv_hom_id_assoc]
      dsimp only [σU]
      rw [Category.assoc, heinv, Category.assoc, hbasic, Iso.inv_hom_id_assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      refine RingHom.ext fun p ↦ ?_
      change ψ (algebraMap _ _ p) = MvPolynomial.aeval x p
      exact (IsLocalization.Away.liftAlgHom_apply _ _ _).trans
        (IsLocalization.Away.lift_eq _ _ p)
    rw [← hcomp_spec] at hW0_pt
    obtain ⟨y, hy_mem, hy_eq⟩ := hW0_pt
    have hy_eq' : y = eIso.inv (σU (IsLocalRing.closedPoint ℚ)) :=
      U0.ι.isOpenEmbedding.injective hy_eq
    change eIso.hom y ∈ W_U at hy_mem
    rw [hy_eq', ← Scheme.Hom.comp_apply, eIso.inv_hom_id] at hy_mem
    exact hy_mem
  exact hσU_mem

private theorem exists_coneBase_real_avoiding_hyperplanes {m : ℕ} (hm5 : 5 ≤ m)
    {κ : Type*} [Finite κ] (c : κ → Fin m → ℝ)
    (hc : ∀ r : κ, ∃ i j : Fin m, c r i ≠ c r j) :
    ∃ P ∈ coneBasePointSet ℝ m, ∀ r : κ, ∑ i : Fin m, c r i * P.rep i ≠ 0 := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let n : ℕ := m - 2
  have hn3 : 3 ≤ n := by omega
  let eRest : Fin n → Fin m := fun j ↦ ⟨j.1 + 1, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  let S' : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, X j
  let T' : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, X j ^ 3
  let a : κ → ℝ := fun r ↦ c r ⟨0, by omega⟩ - c r last
  let M : κ → MvPolynomial (Fin n) ℝ := fun r ↦ ∑ j : Fin n, C (c r (eRest j) - c r last) * X j
  have hLM_ne : ∀ r : κ, a r ≠ 0 ∨ M r ≠ 0 := fun r ↦ by
    by_cases har : a r = 0
    · right
      obtain ⟨i, j, hij⟩ := hc r
      have hdiff : ∃ k : Fin m, c r k ≠ c r last := by
        by_contra! hall
        exact hij ((hall i).trans (hall j).symm)
      obtain ⟨k, hk⟩ := hdiff
      have hk0 : k ≠ ⟨0, by omega⟩ :=
        fun h0 ↦ hk (sub_eq_zero.mp (by simpa [a, h0] using har))
      have hkl : k ≠ last := fun hl ↦ hk (congrArg (c r) hl)
      have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hkl' : k.1 ≠ m - 1 := fun h ↦ hkl (Fin.ext h)
      let j₀ : Fin n := ⟨k.1 - 1, by have := k.2; omega⟩
      intro hM0
      have hev := congrArg (MvPolynomial.eval (Pi.single j₀ 1)) hM0
      have hj₀_eq : eRest j₀ = k := Fin.ext (by dsimp [eRest, j₀]; omega)
      simp only [M, map_sum, map_mul, eval_C, eval_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hj₀_eq, map_zero] at hev
      exact hk (sub_eq_zero.mp hev)
    · exact Or.inl har
  let F_r : κ → MvPolynomial (Fin n) ℝ := fun r ↦
    if a r = 0 then M r
    else -3 * S' * M r ^ 2 + 3 * C (a r) * S' ^ 2 * M r + C (a r ^ 2) * (T' - S' ^ 3)
  have hFr_ne : ∀ r : κ, F_r r ≠ 0 := fun r ↦ by
    dsimp only [F_r]; split_ifs with har
    · exact (hLM_ne r).resolve_left (not_not.mpr har)
    · let z : Fin n → ℝ := fun j ↦
        if j.1 = 0 then 1 else if j.1 = 1 then 1 else if j.1 = 2 then -2 else 0
      have hz_sum : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ j : Fin n, f (z j) = f 1 + f 1 + f (-2) :=
        fun f hf0 ↦ by
          rw [sum_eq_three_of_ge hn3 _ fun j hj ↦ by
            simp [z, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega,
              show j.1 ≠ 2 by omega, hf0]]
          simp [z]
      have hzS : MvPolynomial.eval z S' = 0 := by
        simpa [S', map_sum, eval_X] using (hz_sum id rfl).trans (by norm_num)
      have hzT : MvPolynomial.eval z T' = -6 := by
        simpa [T', map_sum, map_pow, eval_X] using
          (hz_sum (· ^ 3) (by norm_num)).trans (by norm_num)
      intro h0
      have hev := congrArg (MvPolynomial.eval z) h0
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, eval_C, hzS, hzT,
        map_zero] at hev
      have har2 : a r ^ 2 * (-6 : ℝ) = 0 := by linear_combination hev
      exact har (sq_eq_zero_iff.mp ((mul_eq_zero.mp har2).resolve_right (by norm_num)))
  let F : MvPolynomial (Fin n) ℝ := ∏ r : κ, F_r r
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hFr_ne r
  let U : Set (Fin n → ℝ) :=
    {y | 0 < MvPolynomial.eval y S' ∧ 0 < 4 * MvPolynomial.eval y T' - MvPolynomial.eval y S' ^ 3}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (MvPolynomial.continuous_eval S')).inter
      (isOpen_lt continuous_const
        ((continuous_const.mul (MvPolynomial.continuous_eval T')).sub
          ((MvPolynomial.continuous_eval S').pow 3)))
  have he0_mem : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) ∈ U := by
    have hS1 : MvPolynomial.eval (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) S' = 1 := by
      simp [S', map_sum, eval_X, Pi.single_apply]
    have hT1 : MvPolynomial.eval (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) T' = 1 := by
      simp [T', map_sum, map_pow, eval_X, Pi.single_apply]
    simp [U, hS1, hT1]
  have h_ex : ∃ y ∈ U, MvPolynomial.eval y F ≠ 0 := by
    by_contra! hall
    have h_int : (interior U).Nonempty :=
      ⟨Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), hU_open.interior_eq.symm ▸ he0_mem⟩
    exact hF_ne (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior h_int fun y hy ↦
      hall y hy)
  obtain ⟨y, hyU, hyF⟩ := h_ex
  let s' := MvPolynomial.eval y S'
  let t' := MvPolynomial.eval y T'
  have hs'_pos : 0 < s' := hyU.1
  have hdisc_pos : 0 < 4 * t' - s' ^ 3 := hyU.2
  let d := Real.sqrt (3 * s' * (4 * t' - s' ^ 3))
  have hd_sq : d ^ 2 = 3 * s' * (4 * t' - s' ^ 3) :=
    Real.sq_sqrt (mul_pos (mul_pos (by norm_num) hs'_pos) hdisc_pos).le
  let y0 : ℝ := (-3 * s' ^ 2 + d) / (6 * s')
  have hq0 : -3 * s' * y0 ^ 2 - 3 * s' ^ 2 * y0 + (t' - s' ^ 3) = 0 := by
    dsimp only [y0]; field_simp [hs'_pos.ne']; linear_combination -3 * hd_sq
  let v : Fin m → ℝ := fun i ↦
    if i.1 = 0 then y0 else if h : i.1 < m - 1 then y ⟨i.1 - 1, by omega⟩ else -(y0 + s')
  have hv0 : v ⟨0, by omega⟩ = y0 := by simp [v]
  have hvmid : ∀ j : Fin n, v ⟨j.1 + 1, by omega⟩ = y j := fun j ↦ by
    simp [v, show j.1 + 1 < m - 1 by omega]
  have hvlast : v ⟨m - 1, by omega⟩ = -(y0 + s') := by
    simp [v, show m - 1 ≠ 0 by omega]
  have hv_sum : ∑ i : Fin m, v i = 0 := by
    rw [sum_fin_split_mid (by omega : 2 ≤ m), hv0, hvlast,
      Finset.sum_congr rfl fun j _ ↦ hvmid j,
      show ∑ j : Fin n, y j = s' by simp [s', S', map_sum]]
    ring
  have hv_cube : ∑ i : Fin m, v i ^ 3 = 0 := by
    rw [sum_fin_split_mid (by omega : 2 ≤ m), hv0, hvlast,
      Finset.sum_congr rfl fun j _ ↦ by rw [hvmid j],
      show ∑ j : Fin n, y j ^ 3 = t' by simp [t', T', map_sum]]
    linear_combination hq0
  have hv_ne : v ≠ 0 := by
    intro h0
    have hs0 : s' = 0 := by
      have hs' : s' = ∑ j : Fin n, y j := by simp [s', S', map_sum]
      rw [hs']; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := congrFun h0 (eRest j)
      simpa [eRest, hvmid j] using hj
    linarith
  let P := Projectivization.mk ℝ v hv_ne
  refine ⟨P, (mem_coneBasePointSet_mk_iff v hv_ne).mpr ⟨hv_sum, hv_cube⟩, fun r hzero ↦ ?_⟩
  obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff ℝ P.rep v P.rep_ne_zero hv_ne).mp
    (Projectivization.mk_rep P)
  have hsum_v : ∑ i : Fin m, c r i * v i = 0 := by
    have hscaled : (α : ℝ) * ∑ i : Fin m, c r i * v i = ∑ i : Fin m, c r i * P.rep i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrFun hα.symm i
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi
      rw [hi]; ring
    rw [hzero] at hscaled
    exact (mul_eq_zero.mp hscaled).resolve_left (Units.ne_zero α)
  have hlin_eq : a r * y0 + MvPolynomial.eval y (M r) = ∑ i : Fin m, c r i * v i := by
    rw [sum_fin_split_mid (by omega : 2 ≤ m), hv0, hvlast,
      Finset.sum_congr rfl fun j _ ↦ by rw [hvmid j]]
    have hs'_eq : ∑ j : Fin n, y j = s' := by simp [s', S', map_sum]
    simp only [M, eRest, last, a, map_sum, map_mul, eval_C, eval_X, sub_mul,
      Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hs'_eq]
    ring
  have hF_r_zero : MvPolynomial.eval y (F_r r) = 0 := by
    have hL0 : a r * y0 + MvPolynomial.eval y (M r) = 0 := hlin_eq.trans hsum_v
    dsimp only [F_r]; split_ifs with har
    · simpa [har] using hL0
    · have hy0_eq : y0 = -MvPolynomial.eval y (M r) / a r :=
        eq_div_of_mul_eq har (by linear_combination hL0)
      have hq0' := hq0
      rw [hy0_eq] at hq0'
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, eval_C]
      change -3 * s' * MvPolynomial.eval y (M r) ^ 2 +
          3 * a r * s' ^ 2 * MvPolynomial.eval y (M r) + a r ^ 2 * (t' - s' ^ 3) = 0
      have hscaled := congrArg (a r ^ 2 * ·) hq0'
      field_simp [har] at hscaled
      linear_combination hscaled
  rw [show F = ∏ s : κ, F_r s from rfl, map_prod] at hyF
  exact hyF (Finset.prod_eq_zero (Finset.mem_univ r) hF_r_zero)

/-- **Cone-base Zariski hyperplane avoidance (`millicharge.tex`, line 277)**: for $m \ge 5$,
given any finite family of proper linear hyperplanes inside $\sum v_i = 0$ (defined by
non-constant linear forms `c r`), there exists a $\mathbb{Q}$-rational point on
`coneBasePointSet ℚ m` avoiding every hyperplane in the family. -/
theorem not_coneBase_ratPoints_subset_finite_union_hyperplanes {m : ℕ} (hm5 : 5 ≤ m)
    {κ : Type*} [Finite κ] (c : κ → Fin m → ℝ)
    (hc : ∀ r : κ, ∃ i j : Fin m, c r i ≠ c r j) :
    ∃ q ∈ coneBasePointSet ℚ m,
      ∀ r : κ, ∑ i : Fin m, c r i * ((ratToRealProj q).rep i) ≠ 0 := by
  let _ : TopologicalSpace (ℙ ℝ (Fin m → ℝ)) := Projectivization.projZariskiTopology ℝ (Fin m)
  let H : κ → Set (ℙ ℝ (Fin m → ℝ)) := fun r ↦ {P | ∑ i : Fin m, c r i * P.rep i = 0}
  have hH_closed : ∀ r : κ, IsClosed (H r) := by
    intro r
    let L : MvPolynomial (Fin m) ℝ := ∑ i : Fin m, C (c r i) * X i
    have hL_hom : L.IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_C _ _).mul (isHomogeneous_X ℝ i)
    have hHeq : H r = L.hypersurfaceLocus := by
      ext P
      rw [mem_hypersurfaceLocus_iff_eval_rep hL_hom]
      change (∑ i : Fin m, c r i * P.rep i = 0) ↔ MvPolynomial.eval P.rep L = 0
      simp [L, map_sum, map_mul]
    rw [hHeq]
    exact Projectivization.isClosed_projZariski_hypersurfaceLocus L
  have hU_closed : IsClosed (⋃ r : κ, H r) := isClosed_iUnion_of_finite hH_closed
  obtain ⟨P, hP_mem, hP_avoid⟩ := exists_coneBase_real_avoiding_hyperplanes hm5 c hc
  have hP_not_mem : P ∉ ⋃ r : κ, H r := by
    simp only [Set.mem_iUnion, H, Set.mem_ofPred_eq, not_exists]
    exact hP_avoid
  have hP_cl := dense_ratPoints_coneBasePointSet_projZariski hm5 hP_mem
  obtain ⟨Q, hQ_open, hQ_rat⟩ :=
    mem_closure_iff.mp hP_cl (⋃ r : κ, H r)ᶜ hU_closed.isOpen_compl hP_not_mem
  obtain ⟨q, hq_mem, rfl⟩ := hQ_rat
  refine ⟨q, hq_mem, fun r hr ↦ hQ_open (Set.mem_iUnion.mpr ⟨r, hr⟩)⟩

end Corollaries

end Papers.arxiv_2610_26092

end
