module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiheng Xia, "The Auslander--Reiten
   conjecture for quantum complete intersections", arXiv:2609.24007 (v1),
   https://arxiv.org/abs/2609.24007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.AlmostSplit
public import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.GradedModuleCat.Resolution
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.Basic

/-!
# Graded Homological Decomposition and Scalar Extension of `Ext`

This module formalizes Section 2.2 (`lem:graded-facts`, `eq:Ext-decomp`, `lem:base-change`, and
`eq:base-Ext`, lines 187--256) of Weiheng Xia, *"The Auslander--Reiten conjecture for quantum
complete intersections"*, `arXiv:2609.24007v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_24007.paperShift`, `Papers.arxiv_2609_24007.paperShiftFunctor`:
  degree shift `U(d)_r = U_{r + d}` (`U.shiftObj (-d)`) on `ℤ`-graded modules and the induced
  endofunctor.
* `Papers.arxiv_2609_24007.homPaperShiftDirectSumEquiv`: `k`-linear decomposition of ungraded
  `B`-linear maps into homogeneous maps `⨁ d : ℤ, (U ⟶ paperShift V d) ≃ₗ[k] (U →ₗ[B] V)`
  (`lem:graded-facts`(1)).
* `Papers.arxiv_2609_24007.enoughProjectives_graded`,
  `Papers.arxiv_2609_24007.projective_iff_underlying`,
  `Papers.arxiv_2609_24007.exists_finiteDimensional_gradedProjectiveResolution`:
  enough projectives in `GradedModuleCat 𝒜`, equivalence with underlying projectivity, and
  existence of graded projective resolutions with finite-dimensional graded terms and degree-zero
  differentials (`lem:graded-facts`(2)).
* `Papers.arxiv_2609_24007.extPaperShiftDirectSumEquiv`: graded decomposition of ordinary `Ext`
  groups `Ext_B^n(U, V) ≃ₗ[k] ⨁ d : ℤ, Ext_{gmod B}^n(U, paperShift V d)` (`lem:graded-facts`(3),
  `eq:Ext-decomp`).
* `Papers.arxiv_2609_24007.scalarExtFunctor`: exact `k`-linear scalar-extension functor
  `K ⊗[k] - : ModuleCat A ⥤ ModuleCat (K ⊗[k] A)` along a field extension `K / k`.
* `Papers.arxiv_2609_24007.extBaseChangeEquiv`,
  `Papers.arxiv_2609_24007.projective_scalarExt_iff`: scalar-extension `K`-linear isomorphism
  `K ⊗[k] Ext_A^n(M, N) ≃ₗ[K] Ext_{A_K}^n(M_K, N_K)` (`eq:base-Ext`) and projectivity ascent and
  descent along `K / k` (`lem:base-change`).

## Source correspondence

* Section 2.2 (`\label{lem:graded-facts}`, `\label{eq:Ext-decomp}`, L187--223): `paperShift`,
  `mem_paperShift_piece_iff`, `homPaperShiftDirectSumEquiv`, `enoughProjectives_graded`,
  `projective_iff_underlying`, `exists_finiteDimensional_gradedProjectiveResolution`,
  `extPaperShiftDirectSumEquiv`.
* Section 2.2 (`\label{lem:base-change}`, `\label{eq:base-Ext}`, L225--256): `scalarExtFunctor`,
  `extBaseChangeEquiv`, `subsingleton_ext_scalarExt_iff`, `projective_scalarExt_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_24007

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped DirectSum TensorProduct ModuleCat

universe u

/-! ### 1. Paper Shift Convention and Graded Homological Facts (`lem:graded-facts`) -/

section GradedFacts

variable {k : Type u} [Field k] {B : Type u} [Ring B] [Algebra k B]

local instance instHasExtGradedModuleCat (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] :
    HasExt.{u} (TauCeti.GradedModuleCat.{u} 𝒜) :=
  hasExt_of_enoughProjectives.{u} (TauCeti.GradedModuleCat.{u} 𝒜)

/-- Grading shift `U(d)` on a `ℤ`-graded `B`-module `U` with homogeneous pieces
`U(d)_r = U_{r + d}`, defined as `U.shiftObj (-d)`. -/
abbrev paperShift {𝒜 : ℤ → Submodule k B} (U : TauCeti.GradedModuleCat.{u} 𝒜) (d : ℤ) :
    TauCeti.GradedModuleCat.{u} 𝒜 :=
  U.shiftObj (-d)

/-- Unfolded characterization of `paperShift` in terms of `TauCeti.GradedModuleCat.shiftObj`. -/
theorem paperShift_def {𝒜 : ℤ → Submodule k B} (U : TauCeti.GradedModuleCat.{u} 𝒜) (d : ℤ) :
    paperShift U d = U.shiftObj (-d) := by
  rfl

/-- Membership in the degree-`r` homogeneous piece of `paperShift U d` is membership in the
degree-`(r + d)` homogeneous piece of `U`. -/
theorem mem_paperShift_piece_iff {𝒜 : ℤ → Submodule k B} (U : TauCeti.GradedModuleCat.{u} 𝒜)
    (d r : ℤ) (x : U) :
    x ∈ (paperShift U d).grading.piece r ↔ x ∈ U.grading.piece (r + d) := by
  rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff, sub_neg_eq_add]

/-- Every graded morphism `f : U ⟶ paperShift V d` maps homogeneous elements of degree `r` in `U`
into homogeneous elements of degree `r + d` in `V`. -/
theorem hom_mem_piece_add_of_paperShift {𝒜 : ℤ → Submodule k B}
    {U V : TauCeti.GradedModuleCat.{u} 𝒜} {d : ℤ} (f : U ⟶ paperShift V d)
    {r : ℤ} {x : U} (hx : x ∈ U.grading.piece r) :
    f.hom x ∈ V.grading.piece (r + d) :=
  (mem_paperShift_piece_iff V d r (f.hom x)).mp (TauCeti.GradedModuleCat.map_mem f hx)

/-- Endofunctor on `GradedModuleCat 𝒜` sending `U` to `paperShift U d` and acting as the identity
on underlying `B`-linear maps. -/
abbrev paperShiftFunctor {𝒜 : ℤ → Submodule k B} (d : ℤ) :
    TauCeti.GradedModuleCat.{u} 𝒜 ⥤ TauCeti.GradedModuleCat.{u} 𝒜 :=
  TauCeti.GradedModuleCat.shiftFunctor (-d)

/-- Object action of `paperShiftFunctor d`. -/
theorem paperShiftFunctor_obj {𝒜 : ℤ → Submodule k B} (d : ℤ)
    (U : TauCeti.GradedModuleCat.{u} 𝒜) :
    (paperShiftFunctor d).obj U = paperShift U d := by
  rfl

/-- Underlying `B`-linear map of a morphism under `paperShiftFunctor d`. -/
theorem hom_paperShiftFunctor_map {𝒜 : ℤ → Submodule k B} (d : ℤ)
    {U V : TauCeti.GradedModuleCat.{u} 𝒜} (f : U ⟶ V) :
    ((paperShiftFunctor d).map f).hom = f.hom := by
  rfl

private theorem finiteDimensional_kernelObj {𝒜 : ℤ → Submodule k B}
    {P M : TauCeti.GradedModuleCat.{u} 𝒜} (hP : FiniteDimensional k P) (f : P ⟶ M) :
    FiniteDimensional k (TauCeti.GradedModuleCat.kernelObj f) := by
  let S : Submodule k P := (LinearMap.ker f.hom).restrictScalars k
  have : FiniteDimensional k S := Submodule.finiteDimensional_of_le (le_top : S ≤ ⊤)
  exact this

section HomAndExtDecomp

variable (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜]

/-- Decomposition of every `B`-linear map out of a finitely generated `ℤ`-graded `B`-module `U`
into a finite sum of degree-`d` homogeneous maps, realized as a `k`-linear equivalence between
`⨁ d : ℤ, (U ⟶ paperShift V d)` and `U →ₗ[B] V`. -/
noncomputable def homPaperShiftDirectSumEquiv
    (U V : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B U] :
    (⨁ d : ℤ, (U ⟶ paperShift V d)) ≃ₗ[k] (U →ₗ[B] V) :=
  ((DirectSum.lequivCongrLeft k (Equiv.neg ℤ)
      (M := fun j : ℤ ↦ (U ⟶ V.shiftObj j))).symm).trans
    (PaperLib.GradedModuleCat.homShiftDirectSumEquivRing (R := k) U V)

/-- Unfolded characterization of `homPaperShiftDirectSumEquiv`. -/
theorem homPaperShiftDirectSumEquiv_def
    (U V : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B U] :
    homPaperShiftDirectSumEquiv 𝒜 U V =
      ((DirectSum.lequivCongrLeft k (Equiv.neg ℤ)
          (M := fun j : ℤ ↦ (U ⟶ V.shiftObj j))).symm).trans
        (PaperLib.GradedModuleCat.homShiftDirectSumEquivRing (R := k) U V) := by
  rfl

/-- On the degree-`d` summand, `homPaperShiftDirectSumEquiv` sends a graded morphism
`f : U ⟶ paperShift V d` to its underlying `B`-linear map `f.hom`. -/
@[simp, grind =]
theorem homPaperShiftDirectSumEquiv_lof
    (U V : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B U]
    (d : ℤ) (f : U ⟶ paperShift V d) :
    homPaperShiftDirectSumEquiv 𝒜 U V
      (DirectSum.lof k ℤ (fun d : ℤ ↦ U ⟶ paperShift V d) d f) = f.hom := by
  let f' : U ⟶ V.shiftObj ((Equiv.neg ℤ).symm d) := f
  have h1 := DirectSum.lequivCongrLeft_symm_lof (R := k)
    (M := fun j : ℤ ↦ (U ⟶ V.shiftObj j)) (h := Equiv.neg ℤ) (k := d) (x := f')
  have h2 := PaperLib.GradedModuleCat.homShiftDirectSumEquivRing_of (R := k) U V (-d) f
  rw [DirectSum.lof_eq_of] at h1
  exact (congrArg (PaperLib.GradedModuleCat.homShiftDirectSumEquivRing (R := k) U V) h1).trans h2

/-- The abelian category `GradedModuleCat 𝒜` of `ℤ`-graded `B`-modules has enough projectives. -/
theorem enoughProjectives_graded :
    EnoughProjectives (TauCeti.GradedModuleCat.{u} 𝒜) :=
  inferInstance

/-- An object `P` of `GradedModuleCat 𝒜` is projective if and only if its underlying ungraded
`B`-module `toModuleCat.obj P` is projective in `ModuleCat B`. -/
theorem projective_iff_underlying (P : TauCeti.GradedModuleCat.{u} 𝒜) :
    Projective P ↔ Projective (TauCeti.GradedModuleCat.toModuleCat.obj P) :=
  (PaperLib.GradedModuleCat.projective_toModuleCat_obj_iff P).symm

/-- Auxiliary single-step data for building a finite-dimensional graded projective resolution of a
finite-dimensional graded `B`-module. -/
private structure GradedFreeSurjectionStep
    (M : TauCeti.GradedModuleCat.{u} 𝒜) where
  /-- Covering finite-dimensional projective graded module. -/
  P : TauCeti.GradedModuleCat.{u} 𝒜
  /-- Projectivity of the underlying `B`-module of `P`. -/
  projective_P : Module.Projective B P
  /-- Finite-dimensionality of `P` over `k`. -/
  finiteDimensional_P : FiniteDimensional k P
  /-- Surjective degree-zero graded morphism `P ⟶ M`. -/
  π : P ⟶ M
  /-- Surjectivity of `π` on underlying elements. -/
  surjective_π : Function.Surjective π.hom

private theorem finiteDimensional_free_of_finite [FiniteDimensional k B]
    {I : Type u} [Finite I] (d : I → ℤ) :
    FiniteDimensional k (TauCeti.GradedModuleCat.free 𝒜 d) := by
  classical
  cases nonempty_fintype I
  exact LinearEquiv.finiteDimensional
    (DirectSum.linearEquivFunOnFintype k I (fun _ : I ↦ B)).symm

private noncomputable def chooseGradedFreeSurjectionStep [FiniteDimensional k B]
    (M : TauCeti.GradedModuleCat.{u} 𝒜) (hM : FiniteDimensional k M) :
    GradedFreeSurjectionStep 𝒜 M := by
  have : Module.Finite B M := Module.Finite.of_restrictScalars_finite k B M
  have hex := TauCeti.GradedModuleCat.exists_finite_free_surjection (𝒜 := 𝒜) M
  let I : Type u := hex.choose
  have : Finite I := hex.choose_spec.choose
  let d : I → ℤ := hex.choose_spec.choose_spec.choose
  let f : TauCeti.GradedModuleCat.free 𝒜 d ⟶ M := hex.choose_spec.choose_spec.choose_spec.choose
  have hf : Function.Surjective f.hom := hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hprojCat : Projective (TauCeti.GradedModuleCat.free 𝒜 d) := inferInstance
  exact
    { P := TauCeti.GradedModuleCat.free 𝒜 d
      projective_P :=
        (PaperLib.GradedModuleCat.projective_iff_module_projective
          (TauCeti.GradedModuleCat.free 𝒜 d)).mp hprojCat
      finiteDimensional_P := finiteDimensional_free_of_finite 𝒜 d
      π := f
      surjective_π := hf }

private structure SyzygyChain where
  /-- Current graded syzygy module `Z_n`. -/
  Z : TauCeti.GradedModuleCat.{u} 𝒜
  /-- Proof that `Z_n` is finite-dimensional over `k`. -/
  finiteDimensional_Z : FiniteDimensional k Z
  /-- Chosen finite graded free cover `P_n ⟶ Z_n`. -/
  step : GradedFreeSurjectionStep 𝒜 Z

/-- Every finite-dimensional `ℤ`-graded module `U` over a finite-dimensional `ℤ`-graded
`k`-algebra `B` admits a graded projective resolution whose terms are finite-dimensional over `k`
and whose differentials are homogeneous of internal degree `0`. -/
theorem exists_finiteDimensional_gradedProjectiveResolution [FiniteDimensional k B]
    (U : TauCeti.GradedModuleCat.{u} 𝒜) [hU : FiniteDimensional k U] :
    ∃ r : TauCeti.GradedProjectiveResolution.{u, u, u, u} 𝒜 U.grading,
      ∀ n : ℕ, FiniteDimensional k (r.X n) := by
  let C : ℕ → SyzygyChain 𝒜 :=
    @Nat.rec (fun _ ↦ SyzygyChain 𝒜)
      { Z := U
        finiteDimensional_Z := hU
        step := chooseGradedFreeSurjectionStep 𝒜 U hU }
      (fun _ prev ↦
        let Z' := TauCeti.GradedModuleCat.kernelObj prev.step.π
        let hZ' := finiteDimensional_kernelObj prev.step.finiteDimensional_P prev.step.π
        { Z := Z'
          finiteDimensional_Z := hZ'
          step := chooseGradedFreeSurjectionStep 𝒜 Z' hZ' })
  let dHom : ∀ n : ℕ, (C (n + 1)).step.P ⟶ (C n).step.P := fun n ↦
    (C (n + 1)).step.π ≫ TauCeti.GradedModuleCat.kernelι (C n).step.π
  refine ⟨
    { X := fun n ↦ (C n).step.P
      grading := fun n ↦ (C n).step.P.grading
      projective := fun n ↦ (C n).step.projective_P
      d := fun n ↦ (dHom n).hom
      π := (C 0).step.π.hom
      isHomogeneous_d := fun n ↦ (dHom n).isHomogeneous
      isHomogeneous_π := (C 0).step.π.isHomogeneous
      surjective_π := (C 0).step.surjective_π
      exact_d_π := fun y ↦ by
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := (C 1).step.surjective_π ⟨y, hy⟩
          exact ⟨x, congrArg (TauCeti.GradedModuleCat.kernelι (C 0).step.π).hom hx⟩
        · rintro ⟨x, rfl⟩
          have hcomp : dHom 0 ≫ (C 0).step.π = 0 := by
            change ((C 1).step.π ≫ TauCeti.GradedModuleCat.kernelι (C 0).step.π) ≫
              (C 0).step.π = 0
            rw [Category.assoc, TauCeti.GradedModuleCat.kernelι_comp, Limits.comp_zero]
          simpa using LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom hcomp) x
      exact_d_d := fun n y ↦ by
        constructor
        · intro hy
          have hsub :
              (TauCeti.GradedModuleCat.kernelι (C n).step.π).hom
                ((C (n + 1)).step.π.hom y) = 0 := hy
          rw [TauCeti.GradedModuleCat.hom_kernelι] at hsub
          have hyker : (C (n + 1)).step.π.hom y = 0 := Submodule.coe_eq_zero.mp hsub
          obtain ⟨x, hx⟩ := (C (n + 2)).step.surjective_π ⟨y, hyker⟩
          exact ⟨x, congrArg (TauCeti.GradedModuleCat.kernelι (C (n + 1)).step.π).hom hx⟩
        · rintro ⟨x, rfl⟩
          have hcomp : dHom (n + 1) ≫ dHom n = 0 := by
            change ((C (n + 2)).step.π ≫ TauCeti.GradedModuleCat.kernelι (C (n + 1)).step.π) ≫
              ((C (n + 1)).step.π ≫ TauCeti.GradedModuleCat.kernelι (C n).step.π) = 0
            rw [Category.assoc,
              ← Category.assoc (TauCeti.GradedModuleCat.kernelι (C (n + 1)).step.π),
              TauCeti.GradedModuleCat.kernelι_comp, Limits.zero_comp, Limits.comp_zero]
          simpa using LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom hcomp) x },
    fun n ↦ (C n).step.finiteDimensional_P⟩

private noncomputable def directSumCongrRight {ι : Type*}
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    (e : ∀ i, M i ≃ₗ[k] N i) :
    (⨁ i, M i) ≃ₗ[k] (⨁ i, N i) where
  toLinearMap := DirectSum.lmap fun i ↦ (e i).toLinearMap
  invFun := DirectSum.lmap fun i ↦ (e i).symm.toLinearMap
  left_inv x := by
    have hcomp := (DirectSum.lmap_comp (R := k)
      (f := fun i ↦ (e i).toLinearMap) (g := fun i ↦ (e i).symm.toLinearMap)).symm
    have hid : (fun i ↦ (e i).symm.toLinearMap ∘ₗ (e i).toLinearMap) =
        fun i ↦ LinearMap.id (R := k) (M := M i) := by
      funext i; ext m; simp
    simpa [hid, DirectSum.lmap_id] using LinearMap.congr_fun hcomp x
  right_inv y := by
    have hcomp := (DirectSum.lmap_comp (R := k)
      (f := fun i ↦ (e i).symm.toLinearMap) (g := fun i ↦ (e i).toLinearMap)).symm
    have hid : (fun i ↦ (e i).toLinearMap ∘ₗ (e i).symm.toLinearMap) =
        fun i ↦ LinearMap.id (R := k) (M := N i) := by
      funext i; ext m; simp
    simpa [hid, DirectSum.lmap_id] using LinearMap.congr_fun hcomp y

/-- Graded decomposition of ordinary `Ext` groups over a finite-dimensional `ℤ`-graded `k`-algebra
`B`: for any finitely generated graded `B`-module `U`, graded `B`-module `V`, and homological
degree `n : ℕ`, `Ext_B^n(U, V)` is `k`-linearly isomorphic to
`⨁ d : ℤ, Ext_{gmod B}^n(U, paperShift V d)`. -/
noncomputable def extPaperShiftDirectSumEquiv [FiniteDimensional k B]
    (U V : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B U] (n : ℕ) :
    Ext.{u}
      (TauCeti.GradedModuleCat.toModuleCat.obj U)
      (TauCeti.GradedModuleCat.toModuleCat.obj V) n ≃ₗ[k]
    ⨁ d : ℤ, Ext.{u} U (paperShift V d) n := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  exact
    ((TauCeti.GradedModuleCat.gradedExtForgetEquiv (𝒜 := 𝒜) U V n).symm.trans
      (DirectSum.lequivCongrLeft k (Equiv.neg ℤ)
        (M := fun j : ℤ ↦ TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) U V n j))).trans
      (directSumCongrRight fun d : ℤ ↦
        TauCeti.extLinearEquivOfIso k (Iso.refl U)
          ((TauCeti.GradedModuleCat.shiftPowIso 𝒜 (-d)).app V) n)

/-- Applying the inverse of `extPaperShiftDirectSumEquiv` to a homogeneous `Ext` class
`x : Ext^n(U, paperShift V d)` in internal degree `d` forgets the grading via `toModuleCat` and
identifies the underlying `B`-module of `paperShift V d` with that of `V`. -/
theorem extPaperShiftDirectSumEquiv_symm_lof [FiniteDimensional k B]
    (U V : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B U] (n : ℕ) (d : ℤ)
    (x : Ext.{u} U (paperShift V d) n) :
    (extPaperShiftDirectSumEquiv 𝒜 U V n).symm
      (DirectSum.lof k ℤ (fun d : ℤ ↦ Ext.{u} U (paperShift V d) n) d x) =
      TauCeti.GradedModuleCat.gradedExtForgetComponent 𝒜 U V n (-d)
        ((TauCeti.extLinearEquivOfIso k (Iso.refl U)
          ((TauCeti.GradedModuleCat.shiftPowIso 𝒜 (-d)).app V) n).symm x) := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  let φ : ∀ i : ℤ, Ext.{u} U (paperShift V i) n →ₗ[k]
      TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) U V n (-i) := fun i ↦
    (TauCeti.extLinearEquivOfIso k (Iso.refl U)
      ((TauCeti.GradedModuleCat.shiftPowIso 𝒜 (-i)).app V) n).symm.toLinearMap
  have hlmap : DirectSum.lmap φ
      (DirectSum.lof k ℤ (fun i : ℤ ↦ Ext.{u} U (paperShift V i) n) d x) =
        DirectSum.lof k ℤ
          (fun i : ℤ ↦ TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) U V n (-i))
          d (φ d x) :=
    DirectSum.lmap_lof (f := φ) d x
  let y : TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) U V n
      ((Equiv.neg ℤ).symm d) := φ d x
  have hcongr := DirectSum.lequivCongrLeft_symm_lof (R := k)
    (M := fun j : ℤ ↦ TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) U V n j)
    (h := Equiv.neg ℤ) (k := d) (x := y)
  have h1 := congrArg
    ((DirectSum.lequivCongrLeft k (Equiv.neg ℤ)
      (M := fun j : ℤ ↦ TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) U V n j)).symm)
    hlmap
  have h2 := congrArg (TauCeti.GradedModuleCat.gradedExtForgetEquiv U V n) (h1.trans hcongr)
  refine h2.trans ?_
  rw [TauCeti.GradedModuleCat.gradedExtForgetEquiv_apply, DirectSum.lof_eq_of,
    TauCeti.GradedModuleCat.gradedExtForget_of,
    ← TauCeti.GradedModuleCat.gradedExtForgetComponent_apply]
  rfl

end HomAndExtDecomp

end GradedFacts

/-! ### 2. Scalar Extension along a Field Extension (`lem:base-change`) -/

section BaseChange

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable {A : Type u} [Ring A] [Algebra k A]

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- Exact `k`-linear scalar-extension functor `K ⊗[k] - : ModuleCat A ⥤ ModuleCat (K ⊗[k] A)`
associated to a field extension `K / k` and a `k`-algebra `A`. -/
@[expose]
noncomputable def scalarExtFunctor :
    ModuleCat.{u} A ⥤ ModuleCat.{u} (K ⊗[k] A) where
  obj M := ModuleCat.of (K ⊗[k] A) (K ⊗[k] M)
  map f := ModuleCat.ofHom (TauCeti.CentralBaseChange.map K f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    exact TauCeti.CentralBaseChange.map_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact TauCeti.CentralBaseChange.map_comp g.hom f.hom

/-- Underlying `(K ⊗[k] A)`-linear map of `(scalarExtFunctor k K).map f`. -/
@[simp, grind =]
theorem hom_scalarExtFunctor_map {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    ((scalarExtFunctor k K).map f).hom = TauCeti.CentralBaseChange.map K f.hom := by
  rfl

/-- Action of `(scalarExtFunctor k K).map f` on pure tensors `c ⊗ₜ m`. -/
theorem scalarExtFunctor_map_tmul {M N : ModuleCat.{u} A} (f : M ⟶ N) (c : K) (m : M) :
    ((scalarExtFunctor k K).map f).hom (c ⊗ₜ[k] m) = c ⊗ₜ[k] f.hom m :=
  TauCeti.CentralBaseChange.map_tmul f.hom c m

/-- Compatibility between the `K`-action via `algebraMap K (K ⊗[k] A)` and the left tensor factor
`K`-action on `K ⊗[k] M`. -/
private theorem algebraMap_smul_eq_left_smul (M : ModuleCat.{u} A) (c : K) (z : K ⊗[k] M) :
    (algebraMap K (K ⊗[k] A) c) • z = c • z := by
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
      change (c ⊗ₜ[k] (1 : A)) • (s ⊗ₜ[k] m) = (c * s) ⊗ₜ[k] m
      rw [TauCeti.CentralBaseChange.tmul_smul_tmul, one_smul]
  | add x y hx hy =>
      rw [smul_add, smul_add, hx, hy]

/-- Compatibility between the `k`-action via `algebraMap k (K ⊗[k] A)` and `algebraMap k K` on
`K ⊗[k] M`. -/
private theorem algebraMap_base_smul_eq (M : ModuleCat.{u} A) (r : k) (z : K ⊗[k] M) :
    (algebraMap k (K ⊗[k] A) r) • z = algebraMap k K r • z := by
  have halg : algebraMap k (K ⊗[k] A) r = algebraMap K (K ⊗[k] A) (algebraMap k K r) :=
    ((Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A).commutes r).symm
  rw [halg, algebraMap_smul_eq_left_smul]

/-- Additivity of `scalarExtFunctor k K`. -/
scoped instance instAdditiveScalarExtFunctor : (scalarExtFunctor (A := A) k K).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    have hadd := (TauCeti.CentralBaseChange.mapHom k K A M N).map_add f.hom g.hom
    rw [TauCeti.CentralBaseChange.mapHom_apply, TauCeti.CentralBaseChange.mapHom_apply,
      TauCeti.CentralBaseChange.mapHom_apply] at hadd
    exact hadd

/-- `k`-linearity of `scalarExtFunctor k K`. -/
scoped instance instLinearScalarExtFunctor : (scalarExtFunctor (A := A) k K).Linear k where
  map_smul {M N} f r := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z ↦ ?_
    let z' : K ⊗[k] M := z
    have hmap := LinearMap.congr_fun
      ((TauCeti.CentralBaseChange.mapHom k K A M N).map_smul r f.hom) z'
    rw [TauCeti.CentralBaseChange.mapHom_apply, TauCeti.CentralBaseChange.mapHom_apply,
      LinearMap.smul_apply] at hmap
    change TauCeti.CentralBaseChange.map K (r • f.hom) z' =
      (algebraMap k (K ⊗[k] A) r) • TauCeti.CentralBaseChange.map K f.hom z'
    rw [hmap, algebraMap_base_smul_eq, algebraMap_smul]

/-- `scalarExtFunctor k K` maps every exact short complex of `A`-modules to an exact short complex
of `(K ⊗[k] A)`-modules, by flatness of `K` over the field `k`. -/
theorem scalarExtFunctor_map_exact {S : ShortComplex (ModuleCat.{u} A)} (hS : S.Exact) :
    (S.map (scalarExtFunctor k K)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  have hex : Function.Exact
      ((S.f.hom.restrictScalars k).lTensor K)
      ((S.g.hom.restrictScalars k).lTensor K) :=
    Module.Flat.lTensor_exact K hS
  intro y
  change (TauCeti.CentralBaseChange.map K S.g.hom : K ⊗[k] S.X₂ → K ⊗[k] S.X₃) y = 0 ↔
    y ∈ Set.range (TauCeti.CentralBaseChange.map K S.f.hom : K ⊗[k] S.X₁ → K ⊗[k] S.X₂)
  rw [TauCeti.CentralBaseChange.coe_map, TauCeti.CentralBaseChange.coe_map]
  exact hex y

/-- `scalarExtFunctor k K` preserves homology in `ModuleCat A`. -/
scoped instance instPreservesHomologyScalarExtFunctor :
    (scalarExtFunctor (A := A) k K).PreservesHomology :=
  ((Functor.exact_tfae (scalarExtFunctor (A := A) k K)).out 2 3).mp fun _ hS ↦
    scalarExtFunctor_map_exact k K hS

/-- `scalarExtFunctor k K` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsScalarExtFunctor :
    PreservesFiniteLimits (scalarExtFunctor (A := A) k K) :=
  Functor.preservesFiniteLimits_of_preservesHomology (scalarExtFunctor (A := A) k K)

/-- `scalarExtFunctor k K` preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsScalarExtFunctor :
    PreservesFiniteColimits (scalarExtFunctor (A := A) k K) :=
  Functor.preservesFiniteColimits_of_preservesHomology (scalarExtFunctor (A := A) k K)

/-- Scalar extension preserves finite generation of modules over `A`. -/
scoped instance instModuleFiniteScalarExt (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite (K ⊗[k] A) ((scalarExtFunctor k K).obj M) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite A M›.fg_top
  refine ⟨⟨s.image (fun m : M ↦ ((1 : K) ⊗ₜ[k] m : (scalarExtFunctor k K).obj M)), ?_⟩⟩
  rw [eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul c m =>
      have hm : m ∈ Submodule.span A (s : Set M) := by
        rw [hs]; exact Submodule.mem_top
      have h1m : ((1 : K) ⊗ₜ[k] m : (scalarExtFunctor k K).obj M) ∈
          Submodule.span (K ⊗[k] A)
            ((s.image (fun m : M ↦ ((1 : K) ⊗ₜ[k] m : (scalarExtFunctor k K).obj M)) :
              Finset ((scalarExtFunctor k K).obj M)) : Set ((scalarExtFunctor k K).obj M)) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        · change ((1 : K) ⊗ₜ[k] (0 : M) : (scalarExtFunctor k K).obj M) ∈ _
          rw [TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          have hsmul :
              ((1 : K) ⊗ₜ[k] (a • x) : (scalarExtFunctor k K).obj M) =
                ((1 : K) ⊗ₜ[k] a) • ((1 : K) ⊗ₜ[k] x : (scalarExtFunctor k K).obj M) := by
            rw [TauCeti.CentralBaseChange.tmul_smul_tmul, one_mul]
          rw [hsmul]
          exact Submodule.smul_mem _ _ hx
      have hc : (c ⊗ₜ[k] m : (scalarExtFunctor k K).obj M) =
          (c ⊗ₜ[k] (1 : A)) • ((1 : K) ⊗ₜ[k] m : (scalarExtFunctor k K).obj M) := by
        rw [TauCeti.CentralBaseChange.tmul_smul_tmul, mul_one, one_smul]
      rw [hc]
      exact Submodule.smul_mem _ _ h1m

/-- Scalar extension preserves finite-dimensionality over the base field. -/
scoped instance instFiniteDimensionalScalarExt (M : ModuleCat.{u} A) [FiniteDimensional k M] :
    FiniteDimensional K ((scalarExtFunctor k K).obj M) := by
  let e : (K ⊗[k] M) ≃ₗ[K] ((scalarExtFunctor k K).obj M) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c z ↦ (algebraMap_smul_eq_left_smul k K M c z).symm }
  exact LinearEquiv.finiteDimensional e

/-- Scalar multiplication on `𝟙 ((scalarExtFunctor k K).obj M)` commutes with `algebraMap k K`. -/
private theorem scalarExtFunctor_map_smul_id (M : ModuleCat.{u} A) (r : k) :
    (scalarExtFunctor k K).map (r • 𝟙 M) =
      algebraMap k K r • 𝟙 ((scalarExtFunctor k K).obj M) := by
  refine ModuleCat.hom_ext (TauCeti.CentralBaseChange.hom_ext fun m ↦ ?_)
  change TauCeti.CentralBaseChange.map K (r • LinearMap.id (R := A) (M := M)) ((1 : K) ⊗ₜ[k] m) =
    (algebraMap K (K ⊗[k] A) (algebraMap k K r)) • ((1 : K) ⊗ₜ[k] m : K ⊗[k] M)
  rw [TauCeti.CentralBaseChange.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
    algebraMap_smul_eq_left_smul k K M (algebraMap k K r),
    TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- `Ext.mapExactFunctor (scalarExtFunctor k K)` is semilinear along `algebraMap k K : k →+* K`. -/
private theorem mapExactFunctor_scalarExtFunctor_smul {M N : ModuleCat.{u} A} {n : ℕ}
    (r : k) (x : Ext.{u} M N n) :
    (r • x).mapExactFunctor (scalarExtFunctor k K) =
      algebraMap k K r • x.mapExactFunctor (scalarExtFunctor k K) := by
  rw [Ext.smul_eq_comp_mk₀ x r, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    scalarExtFunctor_map_smul_id k K N r, ← Ext.smul_eq_comp_mk₀]

/-- Underlying `k`-linear map of `extBaseChangeLinearMap`. -/
private noncomputable def extBaseChangeLinearMapAux (M N : ModuleCat.{u} A) (n : ℕ) :
    K ⊗[k] Ext.{u} M N n →ₗ[k]
      RestrictScalars k K
        (Ext.{u} ((scalarExtFunctor k K).obj M) ((scalarExtFunctor k K).obj N) n) :=
  let E := Ext.{u} ((scalarExtFunctor k K).obj M) ((scalarExtFunctor k K).obj N) n
  TensorProduct.lift
    { toFun := fun c ↦
        { toFun := fun x ↦
            (RestrictScalars.addEquiv k K E).symm (c • x.mapExactFunctor (scalarExtFunctor k K))
          map_add' := fun x y ↦ by
            rw [Ext.mapExactFunctor_add, smul_add, map_add]
          map_smul' := fun r x ↦ by
            rw [mapExactFunctor_scalarExtFunctor_smul, ← mul_smul, mul_comm c _, mul_smul,
              RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply] }
      map_add' := fun c₁ c₂ ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [add_smul, map_add]
      map_smul' := fun r c ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        rw [Algebra.smul_def, mul_smul, RestrictScalars.addEquiv_symm_map_algebraMap_smul] }

/-- Canonical `K`-linear comparison map `K ⊗[k] Ext_A^n(M, N) →ₗ[K] Ext_{A_K}^n(M_K, N_K)`
sending `c ⊗ₜ x` to `c • x.mapExactFunctor (scalarExtFunctor k K)`. -/
noncomputable def extBaseChangeLinearMap (M N : ModuleCat.{u} A) (n : ℕ) :
    K ⊗[k] Ext.{u} M N n →ₗ[K]
      Ext.{u} ((scalarExtFunctor k K).obj M) ((scalarExtFunctor k K).obj N) n where
  toFun z :=
    RestrictScalars.addEquiv k K _ (extBaseChangeLinearMapAux k K M N n z)
  map_add' z₁ z₂ := by
    rw [(extBaseChangeLinearMapAux k K M N n).map_add, map_add]
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
        change RestrictScalars.addEquiv k K _
            (extBaseChangeLinearMapAux k K M N n ((c * s) ⊗ₜ[k] x)) =
          c • RestrictScalars.addEquiv k K _
            (extBaseChangeLinearMapAux k K M N n (s ⊗ₜ[k] x))
        simp only [extBaseChangeLinearMapAux, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, AddEquiv.apply_symm_apply]
        exact mul_smul c s (x.mapExactFunctor (scalarExtFunctor k K))
    | add z₁ z₂ hz₁ hz₂ =>
        rw [RingHom.id_apply] at hz₁ hz₂ ⊢
        change RestrictScalars.addEquiv k K _
            (extBaseChangeLinearMapAux k K M N n (c • (z₁ + z₂))) =
          c • RestrictScalars.addEquiv k K _
            (extBaseChangeLinearMapAux k K M N n (z₁ + z₂))
        rw [smul_add, (extBaseChangeLinearMapAux k K M N n).map_add, map_add, hz₁, hz₂,
          ← smul_add, ← map_add, ← (extBaseChangeLinearMapAux k K M N n).map_add]

/-- Action of `extBaseChangeLinearMap` on pure tensors `c ⊗ₜ x`. -/
@[simp, grind =]
theorem extBaseChangeLinearMap_tmul (M N : ModuleCat.{u} A) (n : ℕ)
    (c : K) (x : Ext.{u} M N n) :
    extBaseChangeLinearMap k K M N n (c ⊗ₜ[k] x) =
      c • x.mapExactFunctor (scalarExtFunctor k K) := by
  change RestrictScalars.addEquiv k K _ (extBaseChangeLinearMapAux k K M N n (c ⊗ₜ[k] x)) = _
  simp [extBaseChangeLinearMapAux]

/-- Finite free `A`-module `(ULift.{u} (Fin m) → A)` bundled in `ModuleCat.{u} A`. -/
private abbrev finFreeObj (m : ℕ) : ModuleCat.{u} A :=
  ModuleCat.of A (ULift.{u} (Fin m) → A)

/-- Existence of a surjective `A`-linear map from a finite free `A`-module onto any finitely
generated `A`-module `M`. -/
private theorem exists_finFree_surjection {M : ModuleCat.{u} A} [Module.Finite A M] :
    ∃ (m : ℕ) (g : finFreeObj (A := A) m →ₗ[A] M), Function.Surjective g := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' (R := A) (M := M)
  let e : (ULift.{u} (Fin m) → A) ≃ₗ[A] (Fin m → A) :=
    LinearEquiv.funCongrLeft A A Equiv.ulift.symm
  exact ⟨m, f.comp e.toLinearMap, hf.comp e.surjective⟩

/-- Scalar extension carries any finite free object `P` of `ModuleCat A` to a projective object of
`ModuleCat (K ⊗[k] A)`. -/
private theorem projective_scalarExt_of_free (P : ModuleCat.{u} A)
    [Module.Free A P] [Module.Finite A P] :
    Projective ((scalarExtFunctor k K).obj P) := by
  let ι := Module.Free.ChooseBasisIndex A P
  let b : Module.Basis ι A P := Module.Free.chooseBasis A P
  have : Finite ι := (Module.Free.ChooseBasisIndex.fintype A P).finite
  let e : (K ⊗[k] ↥P) ≃ₗ[K ⊗[k] A] (K ⊗[k] (ι → A)) :=
    TauCeti.CentralBaseChange.congr K b.equivFun
  have hprojRight : Projective (ModuleCat.of (K ⊗[k] A) (K ⊗[k] (ι → A))) :=
    (IsProjective.iff_projective (R := K ⊗[k] A) (K ⊗[k] (ι → A))).mp inferInstance
  exact Projective.of_iso e.toModuleIso.symm hprojRight

/-- Scalar extension carries `finFreeObj m` to a projective `(K ⊗[k] A)`-module. -/
private theorem projective_scalarExt_finFreeObj (m : ℕ) :
    Projective ((scalarExtFunctor k K).obj (finFreeObj (A := A) m)) := by
  have : Module.Free A (finFreeObj (A := A) m) :=
    inferInstanceAs (Module.Free A (ULift.{u} (Fin m) → A))
  have : Module.Finite A (finFreeObj (A := A) m) :=
    inferInstanceAs (Module.Finite A (ULift.{u} (Fin m) → A))
  exact projective_scalarExt_of_free k K (finFreeObj (A := A) m)

/-- Kernel short complex `0 ⟶ ker g ⟶ P ⟶ M ⟶ 0` in `ModuleCat A` associated to a surjective
`A`-linear map `g : P →ₗ[A] M` over a not-necessarily-commutative ring `A`. -/
private abbrev kerShortComplex {P M : ModuleCat.{u} A} (g : P →ₗ[A] M) :
    ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker g).subtype) (ModuleCat.ofHom g)
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ LinearMap.mem_ker.mp x.2)

private theorem shortExact_kerShortComplex {P M : ModuleCat.{u} A} {g : P →ₗ[A] M}
    (hg : Function.Surjective g) : (kerShortComplex g).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx ↦ ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

/-- Over a finite-dimensional `k`-algebra `A`, for every finitely generated `A`-module `M`,
arbitrary `A`-module `N`, and degree `n : ℕ`, `extBaseChangeLinearMap k K M N n` is bijective. -/
theorem bijective_extBaseChangeLinearMap [FiniteDimensional k A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Function.Bijective (extBaseChangeLinearMap k K M N n) := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  let F := scalarExtFunctor (A := A) k K
  induction n generalizing M with
  | zero =>
      have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
      let e₀ : Ext.{u} M N 0 ≃ₗ[k] (M →ₗ[A] N) :=
        (Ext.linearEquiv₀ (R := k)).trans
          { toFun := fun f ↦ f.hom, invFun := fun f ↦ ModuleCat.ofHom f,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let eK : Ext.{u} (F.obj M) (F.obj N) 0 ≃ₗ[K] (K ⊗[k] M →ₗ[K ⊗[k] A] K ⊗[k] N) :=
        (Ext.linearEquiv₀ (R := K)).trans
          { toFun := fun f ↦ f.hom, invFun := fun f ↦ ModuleCat.ofHom f,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_add' := fun _ _ ↦ rfl,
            map_smul' := fun c f ↦ by
              ext z; exact algebraMap_smul_eq_left_smul k K N c (f.hom ((1 : K) ⊗ₜ[k] z)) }
      let isoHom : K ⊗[k] (M →ₗ[A] N) ≃ₗ[K] (K ⊗[k] M →ₗ[K ⊗[k] A] K ⊗[k] N) :=
        TauCeti.CentralBaseChange.homEquiv k K A M N
      let e₀Tensor : K ⊗[k] Ext.{u} M N 0 ≃ₗ[k] K ⊗[k] (M →ₗ[A] N) :=
        LinearEquiv.lTensor K e₀
      let ψ₀ : K ⊗[k] Ext.{u} M N 0 →ₗ[K] Ext.{u} (F.obj M) (F.obj N) 0 :=
        extBaseChangeLinearMap k K M N 0
      suffices hcomp : (eK ∘ ψ₀ : K ⊗[k] Ext.{u} M N 0 → _) = isoHom ∘ e₀Tensor by
        have hbij : Function.Bijective (eK ∘ ψ₀) := by
          rw [hcomp]; exact isoHom.bijective.comp e₀Tensor.bijective
        exact (Function.Bijective.of_comp_iff' eK.bijective _).mp hbij
      funext z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simp only [Function.comp_apply, map_add] at hz₁ hz₂ ⊢
          rw [hz₁, hz₂]
      | tmul c x =>
          rcases (Ext.mk₀_bijective M N).2 x with ⟨f, rfl⟩
          have hf0 : Ext.linearEquiv₀ (R := k) (Ext.mk₀ f) = f :=
            (Ext.mk₀_bijective M N).1 (Ext.mk₀_linearEquiv₀_apply (R := k) (Ext.mk₀ f))
          have hfK : Ext.linearEquiv₀ (R := K) (Ext.mk₀ (F.map f)) = F.map f :=
            (Ext.mk₀_bijective (F.obj M) (F.obj N)).1
              (Ext.mk₀_linearEquiv₀_apply (R := K) (Ext.mk₀ (F.map f)))
          change eK (ψ₀ (c ⊗ₜ[k] Ext.mk₀ f)) = isoHom (c ⊗ₜ[k] e₀ (Ext.mk₀ f))
          rw [show ψ₀ (c ⊗ₜ[k] Ext.mk₀ f) = c • (Ext.mk₀ f).mapExactFunctor F from
            extBaseChangeLinearMap_tmul k K M N 0 c (Ext.mk₀ f),
            Ext.mapExactFunctor_mk₀, map_smul]
          have he0 : e₀ (Ext.mk₀ f) = f.hom := by simp [e₀, hf0]
          have heK : eK (Ext.mk₀ (F.map f)) = TauCeti.CentralBaseChange.map K f.hom := by
            change (Ext.linearEquiv₀ (R := K) (Ext.mk₀ (F.map f))).hom =
              TauCeti.CentralBaseChange.map K f.hom
            rw [hfK]; rfl
          rw [he0, heK, TauCeti.CentralBaseChange.homEquiv_tmul]
  | succ n ih =>
      obtain ⟨m, g, surjg⟩ := exists_finFree_surjection (M := M)
      let T : ShortComplex (ModuleCat.{u} A) := kerShortComplex g
      have hT : T.ShortExact := shortExact_kerShortComplex surjg
      have projP : Projective T.X₂ :=
        (IsProjective.iff_projective (R := A) (ULift.{u} (Fin m) → A)).mp inferInstance
      have finX2 : Module.Finite A T.X₂ :=
        inferInstanceAs (Module.Finite A (ULift.{u} (Fin m) → A))
      have noethX2 : IsNoetherian A (finFreeObj (A := A) m) :=
        isNoetherian_of_isNoetherianRing_of_finite A (ULift.{u} (Fin m) → A)
      have noethX1 : IsNoetherian A T.X₁ :=
        isNoetherian_of_submodule_of_noetherian A (finFreeObj (A := A) m) (LinearMap.ker g) noethX2
      have finX1 : Module.Finite A T.X₁ := @Module.IsNoetherian.finite A T.X₁ _ _ _ noethX1
      let TK : ShortComplex (ModuleCat.{u} (K ⊗[k] A)) := T.map F
      have hTK : TK.ShortExact := hT.map_of_exact F
      have projPK : Projective TK.X₂ := projective_scalarExt_finFreeObj k K m
      let α : Ext.{u} T.X₂ N n →ₗ[k] Ext.{u} T.X₁ N n :=
        Ext.precompOfLinear (Ext.mk₀ T.f) k N (zero_add n)
      let β : Ext.{u} T.X₁ N n →ₗ[k] Ext.{u} M N (n + 1) :=
        Ext.precompOfLinear hT.extClass k N (add_comm 1 n)
      have hαβ : Function.Exact α β := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₁' hT N n (n + 1) (add_comm 1 n))
      let f₁ := α.lTensor K
      let f₂ := β.lTensor K
      have hf₁₂ : Function.Exact f₁ f₂ := Module.Flat.lTensor_exact K hαβ
      let g₁ : Ext.{u} TK.X₂ (F.obj N) n →ₗ[K] Ext.{u} TK.X₁ (F.obj N) n :=
        Ext.precompOfLinear (Ext.mk₀ TK.f) K (F.obj N) (zero_add n)
      let g₂ : Ext.{u} TK.X₁ (F.obj N) n →ₗ[K] Ext.{u} (F.obj M) (F.obj N) (n + 1) :=
        Ext.precompOfLinear hTK.extClass K (F.obj N) (add_comm 1 n)
      have hg₁₂ : Function.Exact g₁ g₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₁' hTK (F.obj N) n (n + 1) (add_comm 1 n))
      have hsurjβ : Function.Surjective β := fun x₃ ↦
        Ext.contravariant_sequence_exact₃ hT N x₃
          (Ext.subsingleton_of_projective T.X₂ N n |>.elim _ _) (add_comm 1 n)
      have hsurjg₂ : Function.Surjective g₂ := fun x₃ ↦
        Ext.contravariant_sequence_exact₃ hTK (F.obj N) x₃
          (Ext.subsingleton_of_projective TK.X₂ (F.obj N) n |>.elim _ _) (add_comm 1 n)
      have hsurjf₂ : Function.Surjective f₂ := LinearMap.lTensor_surjective K hsurjβ
      refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
        f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom g₂.toAddMonoidHom
        (extBaseChangeLinearMap k K T.X₂ N n).toAddMonoidHom
        (extBaseChangeLinearMap k K T.X₁ N n).toAddMonoidHom
        (extBaseChangeLinearMap k K M N (n + 1)).toAddMonoidHom ?_ ?_ hf₁₂ hg₁₂
        (ih T.X₂).surjective (ih T.X₁) hsurjf₂ hsurjg₂
      · refine AddMonoidHom.ext fun z ↦ ?_
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
            simp only [map_add] at hx hy ⊢
            rw [hx, hy]
        | tmul c x =>
            change g₁ (extBaseChangeLinearMap k K T.X₂ N n (c ⊗ₜ[k] x)) =
              extBaseChangeLinearMap k K T.X₁ N n (f₁ (c ⊗ₜ[k] x))
            simp only [f₁, LinearMap.lTensor_tmul, extBaseChangeLinearMap_tmul]
            change (Ext.mk₀ TK.f).comp (c • x.mapExactFunctor F) (zero_add n) =
              c • ((Ext.mk₀ T.f).comp x (zero_add n)).mapExactFunctor F
            rw [Ext.comp_smul, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
            rfl
      · refine AddMonoidHom.ext fun z ↦ ?_
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
            simp only [map_add] at hx hy ⊢
            rw [hx, hy]
        | tmul c x =>
            change g₂ (extBaseChangeLinearMap k K T.X₁ N n (c ⊗ₜ[k] x)) =
              extBaseChangeLinearMap k K M N (n + 1) (f₂ (c ⊗ₜ[k] x))
            simp only [f₂, LinearMap.lTensor_tmul, extBaseChangeLinearMap_tmul]
            change hTK.extClass.comp (c • x.mapExactFunctor F) (add_comm 1 n) =
              c • (hT.extClass.comp x (add_comm 1 n)).mapExactFunctor F
            rw [Ext.comp_smul, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

/-- Scalar-extension `K`-linear equivalence `K ⊗[k] Ext_A^n(M, N) ≃ₗ[K] Ext_{A_K}^n(M_K, N_K)`
over a finite-dimensional `k`-algebra `A` for any finitely generated `A`-module `M`, arbitrary
`A`-module `N`, and degree `n : ℕ`. -/
noncomputable def extBaseChangeEquiv [FiniteDimensional k A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    K ⊗[k] Ext.{u} M N n ≃ₗ[K]
      Ext.{u} ((scalarExtFunctor k K).obj M) ((scalarExtFunctor k K).obj N) n :=
  LinearEquiv.ofBijective (extBaseChangeLinearMap k K M N n)
    (bijective_extBaseChangeLinearMap k K M N n)

/-- Unfolded characterization of `extBaseChangeEquiv` in terms of `extBaseChangeLinearMap`. -/
theorem extBaseChangeEquiv_def [FiniteDimensional k A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    (extBaseChangeEquiv k K M N n).toLinearMap = extBaseChangeLinearMap k K M N n := by
  rfl

/-- Evaluation of `extBaseChangeEquiv` on pure tensors `c ⊗ₜ x`. -/
@[simp, grind =]
theorem extBaseChangeEquiv_tmul [FiniteDimensional k A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) (c : K) (x : Ext.{u} M N n) :
    extBaseChangeEquiv k K M N n (c ⊗ₜ[k] x) =
      c • x.mapExactFunctor (scalarExtFunctor k K) := by
  change extBaseChangeLinearMap k K M N n (c ⊗ₜ[k] x) = _
  exact extBaseChangeLinearMap_tmul k K M N n c x

private theorem one_tmul_injective {V : Type*} [AddCommGroup V] [Module k V] :
    Function.Injective (fun v : V ↦ (1 : K) ⊗ₜ[k] v) := by
  have hinj : Function.Injective ((Algebra.linearMap k K).rTensor V) :=
    Module.Flat.rTensor_preserves_injective_linearMap
      (Algebra.linearMap k K) (algebraMap k K).injective
  have hcomp : (fun v : V ↦ (1 : K) ⊗ₜ[k] v) =
      (Algebra.linearMap k K).rTensor V ∘ (TensorProduct.lid k V).symm := by
    funext v
    simp [TensorProduct.lid_symm_apply]
  rw [hcomp]
  exact hinj.comp (TensorProduct.lid k V).symm.injective

/-- Vanishing of `Ext_{A_K}^n(M_K, N_K)` is equivalent to vanishing of `Ext_A^n(M, N)` for any
finitely generated `A`-module `M` over a finite-dimensional `k`-algebra `A`. -/
theorem subsingleton_ext_scalarExt_iff [FiniteDimensional k A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Subsingleton (Ext.{u} ((scalarExtFunctor k K).obj M) ((scalarExtFunctor k K).obj N) n) ↔
      Subsingleton (Ext.{u} M N n) := by
  constructor
  · intro _
    have : Subsingleton (K ⊗[k] Ext.{u} M N n) :=
      (extBaseChangeEquiv k K M N n).injective.subsingleton
    exact (one_tmul_injective k K).subsingleton
  · intro _
    have : Subsingleton (K ⊗[k] Ext.{u} M N n) := by
      refine ⟨fun x y ↦ ?_⟩
      have hzero : ∀ z : K ⊗[k] Ext.{u} M N n, z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul c v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      rw [hzero x, hzero y]
    exact (extBaseChangeEquiv k K M N n).symm.injective.subsingleton

/-- For any finitely generated module `M` over a finite-dimensional `k`-algebra `A` and any field
extension `K / k`, the scalar-extended `(K ⊗[k] A)`-module `K ⊗[k] M` is projective if and only if
`M` is projective over `A`. -/
theorem projective_scalarExt_iff [FiniteDimensional k A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Projective ((scalarExtFunctor k K).obj M) ↔ Projective M := by
  obtain ⟨m, g, surjg⟩ := exists_finFree_surjection (M := M)
  let T : ShortComplex (ModuleCat.{u} A) := kerShortComplex g
  have hT : T.ShortExact := shortExact_kerShortComplex surjg
  have projPK : Projective ((scalarExtFunctor k K).obj T.X₂) :=
    projective_scalarExt_finFreeObj k K m
  constructor
  · intro hProjMK
    let TK : ShortComplex (ModuleCat.{u} (K ⊗[k] A)) := T.map (scalarExtFunctor k K)
    have hTK : TK.ShortExact := hT.map_of_exact (scalarExtFunctor k K)
    have hProjTK3 : Projective TK.X₃ := hProjMK
    have hExtK0 : hTK.extClass = 0 :=
      (Ext.subsingleton_of_projective TK.X₃ TK.X₁ 0).elim _ _
    have himg : extBaseChangeEquiv k K M T.X₁ 1 ((1 : K) ⊗ₜ[k] hT.extClass) = 0 := by
      rw [extBaseChangeEquiv_tmul, one_smul,
        Ext.mapExactFunctor_extClass (scalarExtFunctor k K) hT]
      exact hExtK0
    have htmul0 : ((1 : K) ⊗ₜ[k] hT.extClass : K ⊗[k] Ext.{u} M T.X₁ 1) = 0 :=
      (extBaseChangeEquiv k K M T.X₁ 1).map_eq_zero_iff.mp himg
    have hExt0 : hT.extClass = 0 :=
      one_tmul_injective k K
        (htmul0.trans (TensorProduct.tmul_zero (Ext.{u} M T.X₁ 1) (1 : K)).symm)
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ T.X₃ hT (Ext.mk₀ (𝟙 T.X₃)) (zero_add 1)
      (by rw [hExt0, Ext.comp_zero])
    rcases (Ext.mk₀_bijective T.X₃ T.X₂).2 x₂ with ⟨s, rfl⟩
    have hs : s ≫ T.g = 𝟙 T.X₃ :=
      (Ext.mk₀_bijective T.X₃ T.X₃).1 (by simpa [Ext.mk₀_comp_mk₀] using hx₂)
    have projP : Projective T.X₂ :=
      (IsProjective.iff_projective (R := A) (ULift.{u} (Fin m) → A)).mp inferInstance
    refine ⟨fun {E X} u e he ↦ ⟨s ≫ Projective.factorThru (T.g ≫ u) e, ?_⟩⟩
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hs, Category.id_comp]
  · intro hProjM
    have projT3 : Projective T.X₃ := hProjM
    have hEpi : Epi T.g := hT.epi_g
    let s : T.X₃ ⟶ T.X₂ := Projective.factorThru (𝟙 T.X₃) T.g
    have hs : s ≫ T.g = 𝟙 T.X₃ := Projective.factorThru_comp (𝟙 T.X₃) T.g
    have hsK : (scalarExtFunctor k K).map s ≫ (scalarExtFunctor k K).map T.g =
        𝟙 ((scalarExtFunctor k K).obj M) := by
      rw [← (scalarExtFunctor k K).map_comp, hs, (scalarExtFunctor k K).map_id]
    refine ⟨fun {E X} u e he ↦
      ⟨(scalarExtFunctor k K).map s ≫ Projective.factorThru ((scalarExtFunctor k K).map T.g ≫ u) e,
        ?_⟩⟩
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hsK, Category.id_comp]

end BaseChange

end Papers.arxiv_2609_24007
