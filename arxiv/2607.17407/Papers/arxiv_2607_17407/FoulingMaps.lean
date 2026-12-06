module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket

/-!
# Fouling Maps, Semi-Basic Forms, and Trace First Integrals

This module formalizes Section 3 (lines 293–481) of `arXiv:2607.17407v2`:

1. **Bundle maps over the identity and semi-basic `1`-forms**: the `ℝ`-linear isomorphism
   `bundleMapSemiBasicLinearEquiv` (`Ψ ↦ Ψ* Θ_Q`, inverse `bundleMapOfSemiBasic`) and linearity
   of `pulledBackSymplecticForm`.
2. **Basic and linear Hamiltonians, Poisson brackets, and spanning**: formulas for `X_{f ∘ π_Q}`
and `T π_Q(X_{Y^ℓ})`, brackets of basic
   and fiberwise linear functions, tangent spanning, and `isFoulingMap_iff_eval_basic_linear`.
3. **Lie-invariance of the trace of a `(1, 1)`-tensor field**: smoothness of
   `traceCotangentEnd` and `lieDeriv_traceCotangentEnd_eq_zero`.
4. **Trace powers of `L_Ψ` as constants of motion**: invariance `L_{X_H} L_Ψ^l = 0`, constancy
along integral
   curves of `X_H`, and `\mathrm{Tr}(L_Ψ^l) = 2 \mathrm{Tr}((D_p Ψ)^l)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Bijection between bundle maps over the identity and semi-basic `1`-forms -/

section SemiBasicEquiv

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- Pointwise evaluation of the pulled-back Liouville `1`-form `Ψ* Θ_Q` at `α ∈ T*Q`. -/
@[simp] theorem pulledBackLiouvilleForm_apply (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q)
    (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (pulledBackLiouvilleForm Ψ).1 α ![X] =
      Ψ.fiberMap α (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α X) := by
  rw [pulledBackLiouvilleForm_def,
    CotangentBundle.mpullback_liouvilleForm_apply_of_proj_eq Ψ.contMDiff Ψ.proj_apply α ![X],
    Matrix.cons_val_zero, BundleMapOverId.snd_apply]

@[simp] theorem degreeOneEquiv_pulledBackLiouvilleForm (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) :
    SmoothForm.degreeOneEquiv (pulledBackLiouvilleForm Ψ) α =
      (Ψ.fiberMap α).comp (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α) := by
  ext X; rw [SmoothForm.degreeOneEquiv_apply_apply_vec, pulledBackLiouvilleForm_apply,
    ContinuousLinearMap.comp_apply]

/-- For every bundle map `Ψ` over the identity on `T*Q`, `Ψ* Θ_Q` is a semi-basic `1`-form. -/
theorem isSemiBasicOneForm_pulledBackLiouvilleForm (Ψ : BundleMapOverId I Q) :
    IsSemiBasicOneForm (pulledBackLiouvilleForm Ψ) := by
  rw [isSemiBasicOneForm_iff]; intro α X hX; rw [pulledBackLiouvilleForm_apply, hX, map_zero]

private theorem semiBasic_apply_eq_of_mfderiv_proj_eq
    {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1}
    (hΘ : IsSemiBasicOneForm Θ) {α : CotangentBundle I Q}
    {Y Z : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α}
    (hYZ : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α Y =
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α Z) :
    Θ.1 α ![Y] = Θ.1 α ![Z] := by
  have h0 := (isSemiBasicOneForm_iff Θ).mp hΘ α (Y - Z) (by rw [map_sub, hYZ, sub_self])
  rwa [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, sub_eq_zero,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec] at h0

private def horizInl (α : CotangentBundle I Q) :
    TangentSpace I α.proj →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α :=
  ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)

private theorem mfderiv_proj_horizInl (α : CotangentBundle I Q) (u : TangentSpace I α.proj) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α (horizInl α u) = u := by
  rw [Bundle.mfderiv_proj]; rfl

/-- Smooth bundle map `Ψ_Θ : T*Q → T*Q` over the identity associated to a semi-basic `1`-form `Θ`
via `⟨Ψ_Θ(α), T_α π_Q(Y)⟩ = ⟨Θ(α), Y⟩`. -/
def bundleMapOfSemiBasic (Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1)
    (hΘ : IsSemiBasicOneForm Θ) : BundleMapOverId I Q where
  fiberMap α := (SmoothForm.degreeOneEquiv Θ α).comp (horizInl α)
  contMDiff_toMap z₀ := by
    set V : Q → Type _ := fun q ↦ TangentSpace I q →L[ℝ] ℝ
    set e := trivializationAt (E →L[ℝ] ℝ) V z₀.proj
    let f : CotangentBundle I Q → Q → CotangentBundle I Q :=
      fun z q ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := V) q (e.symm q (e z).2)
    have he_base : e.baseSet ∈ 𝓝 z₀.proj :=
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ z₀.proj)
    have hf_uncurry : ContMDiffAt ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (Function.uncurry f) (z₀, z₀.proj) := by
      have hz₀_id : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ id z₀ :=
        contMDiffAt_id
      have hz₀_snd := (Bundle.contMDiffAt_totalSpace_iff.mp hz₀_id).2
      refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_snd, ?_⟩
      refine (hz₀_snd.comp (z₀, z₀.proj) contMDiffAt_fst).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds he_base] with p hp
      change (e ⟨p.2, e.symm p.2 (e p.1).2⟩).2 = (e p.1).2
      rw [e.apply_mk_symm hp]
    have hf_diag : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z ↦ f z z.proj) z₀ :=
      hf_uncurry.comp z₀ (contMDiffAt_id.prodMk (Bundle.contMDiff_proj V z₀))
    let ΨΘ : CotangentBundle I Q →
        CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
      fun z ↦ TotalSpace.mk' _ (f z z.proj) (SmoothForm.degreeOneEquiv Θ (f z z.proj))
    have hΨΘ : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ)) ∞ ΨΘ z₀ :=
      ((SmoothForm.degreeOneEquiv Θ).contMDiff (f z₀ z₀.proj)).comp z₀ hf_diag
    refine (CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry (g := TotalSpace.proj) (f := f)
      (fun _ ↦ rfl) hΨΘ (Bundle.contMDiff_proj V z₀) hf_uncurry (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [(FiberBundle.continuous_proj (E →L[ℝ] ℝ) V).continuousAt.preimage_mem_nhds
      he_base] with z hz
    have hfz : f z z.proj = z := by
      cases z with | mk q p => exact congrArg (TotalSpace.mk' _ q) (e.symm_apply_apply_mk hz p)
    congr 1; ext u
    change SmoothForm.degreeOneEquiv Θ z (horizInl z u) =
      SmoothForm.degreeOneEquiv Θ (f z z.proj) (mfderiv I _ (f z) z.proj u)
    rw [hfz, SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
    refine (semiBasic_apply_eq_of_mfderiv_proj_eq hΘ ?_).symm
    have hfd : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f z) z.proj :=
      ((TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := e) (n := ∞)
        (e z).2).contMDiffAt (e.open_baseSet.mem_nhds hz)).mdifferentiableAt (by simp)
    have hlhs := DFunLike.congr_fun (Bundle.mfderiv_proj_comp_mfderiv_of_proj_comp_eq_id hfd rfl) u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfz] at hlhs
    rw [hlhs, mfderiv_proj_horizInl]

/-- Defining evaluation identity `⟨Ψ_Θ(α), T_α π_Q(Y)⟩ = ⟨Θ(α), Y⟩` for `bundleMapOfSemiBasic`. -/
@[simp]
theorem bundleMapOfSemiBasic_fiberMap_mfderiv
    (Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1)
    (hΘ : IsSemiBasicOneForm Θ) (α : CotangentBundle I Q)
    (Y : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (bundleMapOfSemiBasic Θ hΘ).fiberMap α
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α Y) = Θ.1 α ![Y] := by
  change SmoothForm.degreeOneEquiv Θ α (horizInl α _) = Θ.1 α ![Y]
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
  exact semiBasic_apply_eq_of_mfderiv_proj_eq hΘ (mfderiv_proj_horizInl α _)

/-- `bundleMapOfSemiBasic` is a left inverse to `pulledBackLiouvilleForm`. -/
@[simp]
theorem bundleMapOfSemiBasic_pulledBackLiouvilleForm (Ψ : BundleMapOverId I Q) :
    bundleMapOfSemiBasic (pulledBackLiouvilleForm Ψ)
        (isSemiBasicOneForm_pulledBackLiouvilleForm Ψ) = Ψ := by
  ext α u
  have hu := (mfderiv_proj_horizInl α u).symm
  nth_rw 1 [hu]
  rw [bundleMapOfSemiBasic_fiberMap_mfderiv, pulledBackLiouvilleForm_apply, ← hu]

/-- `pulledBackLiouvilleForm` is a right inverse to `bundleMapOfSemiBasic`. -/
@[simp]
theorem pulledBackLiouvilleForm_bundleMapOfSemiBasic
    (Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1)
    (hΘ : IsSemiBasicOneForm Θ) :
    pulledBackLiouvilleForm (bundleMapOfSemiBasic Θ hΘ) = Θ := by
  ext α v
  rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
    pulledBackLiouvilleForm_apply, bundleMapOfSemiBasic_fiberMap_mfderiv]

@[simp]
theorem pulledBackLiouvilleForm_zero : pulledBackLiouvilleForm (0 : BundleMapOverId I Q) = 0 := by
  ext α v
  rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
    pulledBackLiouvilleForm_apply, BundleMapOverId.zero_fiberMap, zero_apply]; rfl

@[simp]
theorem pulledBackLiouvilleForm_add (Ψ₁ Ψ₂ : BundleMapOverId I Q) :
    pulledBackLiouvilleForm (Ψ₁ + Ψ₂) =
      pulledBackLiouvilleForm Ψ₁ + pulledBackLiouvilleForm Ψ₂ := by
  ext α v
  rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
    pulledBackLiouvilleForm_apply, BundleMapOverId.add_fiberMap, add_apply,
    SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    pulledBackLiouvilleForm_apply, pulledBackLiouvilleForm_apply]

@[simp]
theorem pulledBackLiouvilleForm_smul (c : ℝ) (Ψ : BundleMapOverId I Q) :
    pulledBackLiouvilleForm (c • Ψ) = c • pulledBackLiouvilleForm Ψ := by
  ext α v
  rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
    pulledBackLiouvilleForm_apply, BundleMapOverId.smul_fiberMap, smul_apply,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    pulledBackLiouvilleForm_apply]

@[simp]
theorem pulledBackLiouvilleForm_neg (Ψ : BundleMapOverId I Q) :
    pulledBackLiouvilleForm (-Ψ) = -pulledBackLiouvilleForm Ψ := by
  rw [← neg_one_smul ℝ Ψ, pulledBackLiouvilleForm_smul, neg_one_smul]

@[simp]
theorem pulledBackLiouvilleForm_sub (Ψ₁ Ψ₂ : BundleMapOverId I Q) :
    pulledBackLiouvilleForm (Ψ₁ - Ψ₂) =
      pulledBackLiouvilleForm Ψ₁ - pulledBackLiouvilleForm Ψ₂ := by
  rw [sub_eq_add_neg, pulledBackLiouvilleForm_add, pulledBackLiouvilleForm_neg, sub_eq_add_neg]

@[simp]
theorem pulledBackLiouvilleForm_sum {ι : Type*} (s : Finset ι) (F : ι → BundleMapOverId I Q) :
    pulledBackLiouvilleForm (∑ i ∈ s, F i) = ∑ i ∈ s, pulledBackLiouvilleForm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, pulledBackLiouvilleForm_add, ih, Finset.sum_insert hi]

@[simp]
theorem pulledBackLiouvilleForm_idMap :
    pulledBackLiouvilleForm (BundleMapOverId.idMap (I := I) (Q := Q)) =
      CotangentBundle.liouvilleForm I Q := by
  ext α v
  rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
    pulledBackLiouvilleForm_apply, BundleMapOverId.idMap_fiberMap,
    CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero]

/-- Zero element of the subtype of semi-basic smooth `1`-forms on `T*Q`. -/
instance instZeroSemiBasicSubtype :
    Zero {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} := ⟨⟨0, by rw [isSemiBasicOneForm_iff]; intro _ _ _; rfl⟩⟩

/-- Addition on the subtype of semi-basic smooth `1`-forms on `T*Q`. -/
instance instAddSemiBasicSubtype :
    Add {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} := ⟨fun Θ₁ Θ₂ ↦ ⟨Θ₁.1 + Θ₂.1, by
  rw [isSemiBasicOneForm_iff]; intro α X hX
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    (isSemiBasicOneForm_iff Θ₁.1).mp Θ₁.2 α X hX,
    (isSemiBasicOneForm_iff Θ₂.1).mp Θ₂.2 α X hX, add_zero]⟩⟩

/-- Real scalar multiplication on the subtype of semi-basic smooth `1`-forms on `T*Q`. -/
instance instSMulRealSemiBasicSubtype :
    SMul ℝ {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} := ⟨fun c Θ ↦ ⟨c • Θ.1, by
  rw [isSemiBasicOneForm_iff]; intro α X hX
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    (isSemiBasicOneForm_iff Θ.1).mp Θ.2 α X hX, smul_zero]⟩⟩

/-- Negation on the subtype of semi-basic smooth `1`-forms on `T*Q`. -/
instance instNegSemiBasicSubtype :
    Neg {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} := ⟨fun Θ ↦ (-1 : ℝ) • Θ⟩

/-- Subtraction on the subtype of semi-basic smooth `1`-forms on `T*Q`. -/
instance instSubSemiBasicSubtype :
    Sub {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} := ⟨fun Θ₁ Θ₂ ↦ Θ₁ + -Θ₂⟩

/-- Additive commutative group structure on the subtype of semi-basic `1`-forms on `T*Q`. -/
instance instAddCommGroupSemiBasicSubtype :
    AddCommGroup {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} where
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _); zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl; add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel Θ := Subtype.ext <| by
    change (-1 : ℝ) • Θ.1 + Θ.1 = 0; rw [neg_one_smul, neg_add_cancel]

/-- Real vector space structure on the subtype of semi-basic `1`-forms on `T*Q`. -/
instance instModuleRealSemiBasicSubtype :
    Module ℝ {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ} where
  one_smul _ := Subtype.ext (one_smul ℝ _); mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _); smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _); zero_smul _ := Subtype.ext (zero_smul ℝ _)

/-- `ℝ`-linear isomorphism `Ψ ↦ Ψ* Θ_Q` between smooth bundle maps `T*Q → T*Q` over the identity
and semi-basic smooth `1`-forms on `T*Q`. -/
def bundleMapSemiBasicLinearEquiv :
    BundleMapOverId I Q ≃ₗ[ℝ]
      {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
        IsSemiBasicOneForm Θ} where
  toFun Ψ := ⟨pulledBackLiouvilleForm Ψ, isSemiBasicOneForm_pulledBackLiouvilleForm Ψ⟩
  invFun Θ := bundleMapOfSemiBasic Θ.1 Θ.2
  map_add' Ψ₁ Ψ₂ := Subtype.ext (pulledBackLiouvilleForm_add Ψ₁ Ψ₂)
  map_smul' c Ψ := Subtype.ext (pulledBackLiouvilleForm_smul c Ψ)
  left_inv Ψ := bundleMapOfSemiBasic_pulledBackLiouvilleForm Ψ
  right_inv Θ := Subtype.ext (pulledBackLiouvilleForm_bundleMapOfSemiBasic Θ.1 Θ.2)

@[simp] theorem bundleMapSemiBasicLinearEquiv_apply_coe (Ψ : BundleMapOverId I Q) :
    (bundleMapSemiBasicLinearEquiv Ψ :
      SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1) =
      pulledBackLiouvilleForm Ψ := by rfl

@[simp] theorem bundleMapSemiBasicLinearEquiv_symm_apply
    (Θ : {Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 //
      IsSemiBasicOneForm Θ}) :
    bundleMapSemiBasicLinearEquiv.symm Θ = bundleMapOfSemiBasic Θ.1 Θ.2 := by rfl

/-- The pulled-back two-form `ω_Ψ = Ψ* ω_Q` equals `-d(Ψ* Θ_Q)`. -/
theorem pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm
    (Ψ : BundleMapOverId I Q) :
    pulledBackSymplecticForm Ψ =
      -mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (pulledBackLiouvilleForm Ψ) := by
  rw [pulledBackSymplecticForm_def, pulledBackLiouvilleForm_def,
    CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg, SmoothForm.mextDerivₗ_mpullback]

@[simp] theorem pulledBackSymplecticForm_zero :
    pulledBackSymplecticForm (0 : BundleMapOverId I Q) = 0 := by
  rw [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm]
  have h0 : pulledBackLiouvilleForm (0 : BundleMapOverId I Q) = 0 := by
    ext α v
    rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
      pulledBackLiouvilleForm_apply, BundleMapOverId.zero_fiberMap, zero_apply]; rfl
  rw [h0, map_zero, neg_zero]

@[simp] theorem pulledBackSymplecticForm_add (Ψ₁ Ψ₂ : BundleMapOverId I Q) :
    pulledBackSymplecticForm (Ψ₁ + Ψ₂) =
      pulledBackSymplecticForm Ψ₁ + pulledBackSymplecticForm Ψ₂ := by
  simp only [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm,
    pulledBackLiouvilleForm_add, map_add, neg_add]

@[simp] theorem pulledBackSymplecticForm_smul (c : ℝ) (Ψ : BundleMapOverId I Q) :
    pulledBackSymplecticForm (c • Ψ) = c • pulledBackSymplecticForm Ψ := by
  simp only [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm,
    pulledBackLiouvilleForm_smul, map_smul, smul_neg]

@[simp] theorem pulledBackSymplecticForm_neg (Ψ : BundleMapOverId I Q) :
    pulledBackSymplecticForm (-Ψ) = -pulledBackSymplecticForm Ψ := by
  rw [← neg_one_smul ℝ Ψ, pulledBackSymplecticForm_smul, neg_one_smul]

@[simp] theorem pulledBackSymplecticForm_sub (Ψ₁ Ψ₂ : BundleMapOverId I Q) :
    pulledBackSymplecticForm (Ψ₁ - Ψ₂) =
      pulledBackSymplecticForm Ψ₁ - pulledBackSymplecticForm Ψ₂ := by
  rw [sub_eq_add_neg, pulledBackSymplecticForm_add, pulledBackSymplecticForm_neg, sub_eq_add_neg]

@[simp] theorem pulledBackSymplecticForm_sum {ι : Type*} (s : Finset ι)
    (F : ι → BundleMapOverId I Q) :
    pulledBackSymplecticForm (∑ i ∈ s, F i) = ∑ i ∈ s, pulledBackSymplecticForm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, pulledBackSymplecticForm_add, ih, Finset.sum_insert hi]

@[simp] theorem pulledBackSymplecticForm_idMap :
    pulledBackSymplecticForm (BundleMapOverId.idMap (I := I) (Q := Q)) =
      CotangentBundle.symplecticForm I Q := by
  rw [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm,
    pulledBackLiouvilleForm_idMap, CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]

end SemiBasicEquiv

/-! ### Basic and linear Hamiltonian vector fields, Poisson brackets, and spanning -/

section BasicAndLinearHamiltonians

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

omit [FiniteDimensional ℝ E] in
private theorem eval₂_symplecticForm_eq (α : CotangentBundle I Q)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) α v w =
      (w : E × (E →L[ℝ] ℝ)).2 (v : E × (E →L[ℝ] ℝ)).1 -
        (v : E × (E →L[ℝ] ℝ)).2 (w : E × (E →L[ℝ] ℝ)).1 :=
  (CotangentBundle.eval₂_symplecticForm α v w).trans
    (strongDualCotangentSymplecticForm_apply (v : E × (E →L[ℝ] ℝ)) (w : E × (E →L[ℝ] ℝ)))

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_basicFunction_apply (f : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q)
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (basicFunction f) α w =
      mvfderiv I f α.proj (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α w) := by
  have heq : (basicFunction f : CotangentBundle I Q → ℝ) = f ∘ TotalSpace.proj :=
    funext fun z ↦ basicFunction_apply f z
  have hproj_d : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I Q → Q) α :=
    (Bundle.contMDiff_proj (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) (n := ∞) α).mdifferentiableAt
      (by simp)
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, heq,
    mfderiv_comp_apply α (f.contMDiff.mdifferentiableAt (by simp)) hproj_d]

/-- In the preferred cotangent coordinates at `α ∈ T*Q`, the Hamiltonian vector field of a basic
function `f ∘ π_Q` is the negative vertical lift `(0, -df_{π_Q(α)})`. -/
theorem hamiltonianSection_basicFunction_apply (f : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q) :
    hamiltonianSection (basicFunction f) α =
      ((0 : E), -(mvfderiv I f α.proj : E →L[ℝ] ℝ)) := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  let u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α :=
    ((0 : E), -(mvfderiv I f α.proj : E →L[ℝ] ℝ))
  change hamiltonianSection (basicFunction f) α = u
  apply (hnd.isInvertible_flat α).injective; ext w
  rw [hamiltonianSection_apply, hnd.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply,
    eval₂_symplecticForm_eq, mvfderiv_basicFunction_apply, Bundle.mfderiv_proj]
  let wE : E × (E →L[ℝ] ℝ) := w
  let dfE : E →L[ℝ] ℝ := mvfderiv I f α.proj
  change dfE wE.1 = wE.2 0 - (-dfE) wE.1
  rw [map_zero, zero_sub, neg_apply, neg_neg]

/-- The Hamiltonian vector field `X_{f ∘ π_Q}` of a basic function is vertical. -/
theorem mfderiv_proj_hamiltonianSection_basicFunction (f : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
      (hamiltonianSection (basicFunction f) α) = 0 := by
  rw [hamiltonianSection_basicFunction_apply, Bundle.mfderiv_proj]; rfl

/-- The Hamiltonian vector field `X_{Y^ℓ}` of a fiberwise linear function `Y^ℓ` projects to `Y`
under `T π_Q`. -/
theorem mfderiv_proj_hamiltonianSection_linearFunction
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
      (hamiltonianSection (linearFunction Y) α) = Y α.proj := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  let p₀ : E →L[ℝ] ℝ := α.2
  let y₀ : E := Y α.proj
  have hpair : ∀ η : E →L[ℝ] ℝ,
      η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
        (hamiltonianSection (linearFunction Y) α) : E) = η y₀ := fun η ↦ by
    let ι : (E →L[ℝ] ℝ) → CotangentBundle I Q :=
      fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj p
    have hι_self : ι p₀ = α := by cases α; rfl
    have hι := CotangentBundle.hasMFDerivAt_mk (I := I) α.proj
      (hasMFDerivAt_id (I := 𝓘(ℝ, E →L[ℝ] ℝ)) p₀)
    have hcomp1 := (((linearFunction Y).contMDiff.mdifferentiableAt
      (by simp) (x := ι p₀)).hasMFDerivAt).comp p₀ hι
    have hlin_eq : (linearFunction Y : CotangentBundle I Q → ℝ) ∘ ι =
        ContinuousLinearMap.apply ℝ ℝ y₀ := funext fun p ↦ linearFunction_apply Y (ι p)
    have hcomp2 : HasMFDerivAt 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (linearFunction Y ∘ ι) p₀
        (ContinuousLinearMap.apply ℝ ℝ y₀) :=
      hlin_eq ▸ (ContinuousLinearMap.apply ℝ ℝ y₀).hasFDerivAt.hasMFDerivAt
    have hd := DFunLike.congr_fun (hcomp1.mfderiv.symm.trans hcomp2.mfderiv) η
    let wη : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α :=
      ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ) η
    have hd' : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) (linearFunction Y) α wη = η y₀ := by
      rw [← hι_self]; exact hd
    have hsymp := hnd.eval₂_hamiltonianVectorField (linearFunction Y) α wη
    rw [eval₂_symplecticForm_eq, ← hamiltonianSection_apply, mvfderiv_apply_eq_mfderiv_apply, hd']
      at hsymp
    let vα : E × (E →L[ℝ] ℝ) := hamiltonianSection (linearFunction Y) α
    have hsymp' : η vα.1 - vα.2 0 = η y₀ := hsymp
    rw [map_zero, sub_zero] at hsymp'
    rw [Bundle.mfderiv_proj]; exact hsymp'
  let b := Module.finBasis ℝ E
  change (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
    (hamiltonianSection (linearFunction Y) α) : E) = y₀
  refine b.ext_elem fun i ↦ ?_
  change (b.coord i).toContinuousLinearMap _ = (b.coord i).toContinuousLinearMap y₀
  exact hpair (b.coord i).toContinuousLinearMap

/-- The canonical Poisson bracket of two basic functions `f ∘ π_Q` and `g ∘ π_Q` vanishes. -/
@[simp] theorem poissonBracket_basicFunction_basicFunction (f g : C^∞⟮I, Q; ℝ⟯) :
    (CotangentBundle.symplecticForm I Q).poissonBracket (basicFunction f) (basicFunction g) =
      0 := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  ext α; rw [hnd.poissonBracket_eq_mvfderiv, ← hamiltonianSection_apply,
    mvfderiv_basicFunction_apply, mfderiv_proj_hamiltonianSection_basicFunction, map_zero,
    Pi.zero_apply]

/-- The canonical Poisson bracket `{f ∘ π_Q, Y^ℓ}` equals `Y(f) ∘ π_Q`. -/
@[simp] theorem poissonBracket_basicFunction_linearFunction (f : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    (CotangentBundle.symplecticForm I Q).poissonBracket (basicFunction f) (linearFunction Y) =
      basicFunction (SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y) := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  ext α; rw [hnd.poissonBracket_eq_mvfderiv, ← hamiltonianSection_apply,
    mvfderiv_basicFunction_apply, mfderiv_proj_hamiltonianSection_linearFunction,
    basicFunction_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

section BoundarylessSpanning

variable [T2Space Q]

private theorem exists_contMDiffMap_mvfderiv_eq (q₀ : Q) (ξ : TangentSpace I q₀ →L[ℝ] ℝ) :
    ∃ f : C^∞⟮I, Q; ℝ⟯, mvfderiv I f q₀ = ξ := by
  let ρ : SmoothBumpFunction I q₀ := Classical.arbitrary (SmoothBumpFunction I q₀)
  let ξE : E →L[ℝ] ℝ := ξ
  let g : Q → ℝ := fun q ↦ ξE (extChartAt I q₀ q - extChartAt I q₀ q₀)
  have hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g (chartAt H q₀).source :=
    ξE.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.sub contMDiffOn_const)
  let f : C^∞⟮I, Q; ℝ⟯ := ⟨fun q ↦ ρ q • g q, ρ.contMDiff_smul hg⟩
  refine ⟨f, ?_⟩
  have hfg : (f : Q → ℝ) =ᶠ[𝓝 q₀] g := by
    filter_upwards [ρ.eventuallyEq_one] with q hq
    have hq1 : ρ q = 1 := hq; change ρ q • g q = g q; rw [hq1, one_smul]
  have hext : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I q₀) q₀ (ContinuousLinearMap.id ℝ E) := by
    have hd :=
      ((contMDiffAt_extChartAt' (I := I) (n := ∞) (mem_chart_source H q₀)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    rwa [TauCeti.mfderiv_extChartAt_eq_id] at hd
  have hg_d : HasMFDerivAt I 𝓘(ℝ, ℝ) g q₀ (ξE.comp (ContinuousLinearMap.id ℝ E - 0)) :=
    ξE.hasFDerivAt.hasMFDerivAt.comp q₀ (hext.sub (hasMFDerivAt_const (extChartAt I q₀ q₀) q₀))
  ext u
  rw [hfg.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, hg_d.mfderiv]
  let uE : E := u
  change ξE ((ContinuousLinearMap.id ℝ E - 0) uE) = ξE uE
  rw [sub_apply, ContinuousLinearMap.id_apply, zero_apply, sub_zero]

/-- The canonical Poisson bracket `{Y^ℓ, Z^ℓ}` of two fiberwise linear functions equals
`-[Y, Z]^ℓ`. -/
@[simp] theorem poissonBracket_linearFunction_linearFunction
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    (CotangentBundle.symplecticForm I Q).poissonBracket (linearFunction Y) (linearFunction Z) =
      -⇑(linearFunction ⟨mlieBracket I Y Z,
        VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩) := by
  let _ : IsManifold I 1 Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) Q := IsManifold.of_le (n := ∞) (by simp)
  set σ := CotangentBundle.symplecticForm I Q
  have hsymp := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)
  have hnd := hsymp.isNondegenerate
  let W : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯ :=
    ⟨mlieBracket I Y Z, VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩
  let K : CotangentBundle I Q → ℝ :=
    σ.poissonBracket (linearFunction Y) (linearFunction Z) + linearFunction W
  have hK_smooth : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ K :=
    (hnd.contMDiff_poissonBracket le_rfl ((linearFunction Y).contMDiff.of_le (by simp))
      ((linearFunction Z).contMDiff.of_le (by simp))).add (linearFunction W).contMDiff
  have hbasic_K : ∀ (f : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q),
      σ.poissonBracket (basicFunction f) K α = 0 := fun f α ↦ by
    have hjac := hnd.poissonBracket_jacobi hsymp.isClosed
      ((basicFunction f).contMDiff.of_le (by simp)) ((linearFunction Y).contMDiff.of_le (by simp))
      ((linearFunction Z).contMDiff.of_le (by simp)) α
    have hZf : σ.poissonBracket (linearFunction Z) (basicFunction f) =
        -⇑(basicFunction (SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          Z)) := funext fun β ↦ by
      rw [← σ.neg_poissonBracket, poissonBracket_basicFunction_linearFunction, Pi.neg_apply]
    have hYfZ : σ.poissonBracket (linearFunction Y)
          (σ.poissonBracket (linearFunction Z) (basicFunction f)) α =
        mvfderiv I (SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Z)
          α.proj (Y α.proj) := by
      rw [hZf, σ.poissonBracket_neg_right, ← σ.neg_poissonBracket, neg_neg,
        poissonBracket_basicFunction_linearFunction, basicFunction_apply,
        SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    have hZfy : σ.poissonBracket (linearFunction Z)
          (σ.poissonBracket (basicFunction f) (linearFunction Y)) α =
        -mvfderiv I (SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y)
          α.proj (Z α.proj) := by
      rw [poissonBracket_basicFunction_linearFunction, ← σ.neg_poissonBracket,
        poissonBracket_basicFunction_linearFunction, basicFunction_apply,
        SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    have heval : ∀ U : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯,
        ⇑(SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) U) =
          fun q ↦ mvfderiv I f q (U q) := fun U ↦ funext fun q ↦ by
      rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    have hbr := mvfderiv_mlieBracket (f.contMDiff.contMDiffAt (x := α.proj)) (by simp)
      (Y.contMDiff.mdifferentiableAt (by simp) (x := α.proj))
      (Z.contMDiff.mdifferentiableAt (by simp) (x := α.proj))
    rw [σ.poissonBracket_add_right
      ((hnd.contMDiff_poissonBracket le_rfl ((linearFunction Y).contMDiff.of_le (by simp))
        ((linearFunction Z).contMDiff.of_le (by simp))).mdifferentiableAt (by simp))
      ((linearFunction W).contMDiff.mdifferentiableAt (by simp)),
      poissonBracket_basicFunction_linearFunction, basicFunction_apply,
      SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    rw [hYfZ, hZfy, heval Z, heval Y] at hjac
    change σ.poissonBracket (basicFunction f) _ α + mvfderiv I f α.proj (mlieBracket I Y Z α.proj)
      = 0
    rw [hbr]; linarith
  have hproj_XK : ∀ z : CotangentBundle I Q,
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj z (σ.hamiltonianVectorField K z) = 0 :=
    fun z ↦ by
      let b := Module.finBasis ℝ E
      let vE : E := mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj z
        (σ.hamiltonianVectorField K z)
      change vE = 0
      refine b.ext_elem fun i ↦ ?_
      obtain ⟨f, hf⟩ :=
        exists_contMDiffMap_mvfderiv_eq (I := I) z.proj (b.coord i).toContinuousLinearMap
      have h0 := hbasic_K f z
      rw [hnd.poissonBracket_eq_mvfderiv, mvfderiv_basicFunction_apply, hf] at h0
      rw [map_zero, Finsupp.zero_apply]; exact h0
  ext α
  let p₀ : E →L[ℝ] ℝ := α.2
  let z : ℝ → CotangentBundle I Q :=
    fun t ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj (t • p₀)
  have hderiv : ∀ t : ℝ, HasDerivAt (K ∘ z) 0 t := fun t ↦ by
    have hp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] ℝ) (fun s : ℝ ↦ s • p₀) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • p₀)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (((hasDerivAt_id' t).smul_const p₀).hasFDerivAt)
    have hKz := (hK_smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (CotangentBundle.hasMFDerivAt_mk α.proj hp)
    have hfd := hasMFDerivAt_iff_hasFDerivAt.mp hKz
    have hzero_clm : ((mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) K (z t)).comp
        ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • p₀))) : ℝ →L[ℝ] ℝ) = 0 := by
      apply ContinuousLinearMap.ext; intro r
      rw [zero_apply]
      let wr : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (z t) :=
        ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ) (r • ((1 : ℝ) • p₀))
      change mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) K (z t) wr = 0
      rw [← mvfderiv_apply_eq_mfderiv_apply, ← hnd.eval₂_hamiltonianVectorField,
        eval₂_symplecticForm_eq]
      have hpz : (σ.hamiltonianVectorField K (z t) : E × (E →L[ℝ] ℝ)).1 = 0 := by
        have h := hproj_XK (z t); rw [Bundle.mfderiv_proj] at h; exact h
      let vK : E × (E →L[ℝ] ℝ) := σ.hamiltonianVectorField K (z t)
      change (r • ((1 : ℝ) • p₀)) vK.1 - vK.2 0 = 0
      rw [hpz, map_zero, map_zero, sub_zero]
    have hfd0 : HasFDerivAt (K ∘ z) (0 : ℝ →L[ℝ] ℝ) t := hzero_clm ▸ hfd
    exact hfd0.hasDerivAt
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0
  have hz1 : z 1 = α := by
    cases α with | mk q p => exact congrArg (TotalSpace.mk' _ q) (one_smul ℝ p)
  rw [Function.comp_apply, Function.comp_apply, hz1] at hconst
  set z₀ := z 0
  have hz₀_snd : z₀.2 = 0 := zero_smul ℝ p₀
  have hzero_sec : ∀ U : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯,
      (σ.hamiltonianVectorField (linearFunction U) z₀ : E × (E →L[ℝ] ℝ)).2 = 0 := fun U ↦ by
    apply ContinuousLinearMap.ext; intro δq
    rw [zero_apply]
    let s₀ : Q → CotangentBundle I Q :=
      zeroSection (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)
    have hs₀_pt : s₀ α.proj = z₀ := congrArg (TotalSpace.mk' _ α.proj) hz₀_snd.symm
    have hs₀_chart : writtenInExtChartAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α.proj s₀
        =ᶠ[𝓝[range I] (extChartAt I α.proj α.proj)] fun u ↦ (u, (0 : E →L[ℝ] ℝ)) := by
      filter_upwards [extChartAt_target_mem_nhdsWithin α.proj] with u hu
      simp only [writtenInExtChartAt, Function.comp_apply]
      rw [CotangentBundle.extChartAt_apply (s₀ α.proj) (s₀ ((extChartAt I α.proj).symm u))]
      exact Prod.ext ((extChartAt I α.proj).right_inv hu) (by ext w; rfl)
    have hs₀_d : HasMFDerivAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s₀ α.proj
        (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)) :=
      ⟨(Bundle.contMDiff_zeroSection (n := ∞) (IB := I) ℝ
          (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)).continuous.continuousAt,
        ((hasFDerivAt_id (extChartAt I α.proj α.proj)).prodMk
          (hasFDerivAt_const (0 : E →L[ℝ] ℝ) _)).hasFDerivWithinAt.congr_of_eventuallyEq hs₀_chart
          (by
            simp only [writtenInExtChartAt, Function.comp_apply]
            rw [CotangentBundle.extChartAt_apply (s₀ α.proj)
              (s₀ ((extChartAt I α.proj).symm (extChartAt I α.proj α.proj)))]
            exact Prod.ext ((extChartAt I α.proj).right_inv (mem_extChartAt_target α.proj))
              (by ext w; rfl))⟩
    have hcomp := ((linearFunction U).contMDiff.mdifferentiableAt
      (by simp) (x := s₀ α.proj)).hasMFDerivAt.comp α.proj hs₀_d
    have hcomp0 : HasMFDerivAt I 𝓘(ℝ, ℝ) (linearFunction U ∘ s₀) α.proj 0 :=
      (show (linearFunction U : CotangentBundle I Q → ℝ) ∘ s₀ = fun _ ↦ 0 from
        funext fun q ↦ by simp [s₀, zeroSection]) ▸ hasMFDerivAt_const (0 : ℝ) α.proj
    have h0d := DFunLike.congr_fun (hcomp.mfderiv.symm.trans hcomp0.mfderiv) δq
    let wq : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ :=
      ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ) δq
    have h0d' : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (linearFunction U) z₀ wq = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← hs₀_pt]; exact h0d
    rw [← hnd.eval₂_hamiltonianVectorField, eval₂_symplecticForm_eq] at h0d'
    let vU : E × (E →L[ℝ] ℝ) := σ.hamiltonianVectorField (linearFunction U) z₀
    change (0 : E →L[ℝ] ℝ) vU.1 - vU.2 δq = 0 at h0d'
    rw [zero_apply, zero_sub, neg_eq_zero] at h0d'
    exact h0d'
  have hK0 : K z₀ = 0 := by
    change σ.poissonBracket (linearFunction Y) (linearFunction Z) z₀ + linearFunction W z₀ = 0
    rw [σ.poissonBracket_def, eval₂_symplecticForm_eq, hzero_sec Z, hzero_sec Y,
      linearFunction_apply, hz₀_snd, zero_apply, zero_apply, zero_apply, sub_self, add_zero]
  rw [Pi.neg_apply]
  exact eq_neg_of_add_eq_zero_left (hconst.trans hK0)

/-- At every point `α ∈ T*Q`, the tangent space `T_α(T*Q)` is spanned by Hamiltonian vector fields
of basic functions `f ∘ π_Q` and fiberwise linear functions `Y^ℓ`. -/
theorem tangentSpan_basic_and_linear (α : CotangentBundle I Q)
    (W : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    ∃ (f : C^∞⟮I, Q; ℝ⟯) (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯),
      W = hamiltonianSection (basicFunction f) α + hamiltonianSection (linearFunction Y) α := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E)
    (V := TangentSpace I) ∞ α.proj (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α W)
  rw [ContMDiffSection.evalLinearMap_apply] at hY
  let V : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α := W - hamiltonianSection (linearFunction Y) α
  let VE : E × (E →L[ℝ] ℝ) := V
  have hV_fst : VE.1 = 0 := by
    have hY' := mfderiv_proj_hamiltonianSection_linearFunction Y α
    rw [Bundle.mfderiv_proj] at hY hY'
    exact sub_eq_zero.mpr (hY.symm.trans hY'.symm)
  obtain ⟨f, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) α.proj (-VE.2)
  refine ⟨f, Y, ?_⟩
  have hbasic : hamiltonianSection (basicFunction f) α = V := by
    rw [hamiltonianSection_basicFunction_apply]
    exact Prod.ext hV_fst.symm (ContinuousLinearMap.ext fun u ↦ by
      change -(mvfderiv I f α.proj u) = VE.2 u
      rw [hf]; exact neg_neg (VE.2 u))
  rw [hbasic]; exact (sub_add_cancel W _).symm

/-- Characterization of fouling maps on `T*Q`: `Ψ` is a fouling map for `H` if and only if the
`2`-form `d(i_{X_H} ω_Ψ)` vanishes on all pairs `(X_{f ∘ π_Q}, X_{g ∘ π_Q})`,
`(X_{f ∘ π_Q}, X_{Y^ℓ})`, and `(X_{Y^ℓ}, X_{Z^ℓ})`. -/
theorem isFoulingMap_iff_eval_basic_linear
    (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) (Ψ : BundleMapOverId I Q) :
    IsFoulingMap H Ψ ↔
      (∀ (f g : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q),
        (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
          ((pulledBackSymplecticForm Ψ).interior (hamiltonianSection H))).1 α
          ![hamiltonianSection (basicFunction f) α,
            hamiltonianSection (basicFunction g) α] = 0) ∧
      (∀ (f : C^∞⟮I, Q; ℝ⟯) (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
          (α : CotangentBundle I Q),
        (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
          ((pulledBackSymplecticForm Ψ).interior (hamiltonianSection H))).1 α
          ![hamiltonianSection (basicFunction f) α,
            hamiltonianSection (linearFunction Y) α] = 0) ∧
      (∀ (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q),
        (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
          ((pulledBackSymplecticForm Ψ).interior (hamiltonianSection H))).1 α
          ![hamiltonianSection (linearFunction Y) α,
            hamiltonianSection (linearFunction Z) α] = 0) := by
  let _ : IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (CotangentBundle I Q) :=
    IsManifold.of_le (n := ∞) (by simp)
  rw [isFoulingMap_iff_mextDeriv_interior_eq_zero]
  set Ω : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
    mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm Ψ).interior (hamiltonianSection H))
  refine ⟨fun hΩ ↦ by rw [hΩ]; exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨hbb, hbl, hll⟩
  ext α v
  obtain ⟨f₁, Y₁, h₀⟩ := tangentSpan_basic_and_linear α (v 0)
  obtain ⟨f₂, Y₂, h₁⟩ := tangentSpan_basic_and_linear α (v 1)
  have heq2 : ∀ x y, Ω.flat α x y = Ω.1 α ![x, y] :=
    fun x y ↦ (Ω.flat_apply α x y).trans (SmoothBundleForm.eval₂_apply Ω α x y)
  rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl]
  change Ω.1 α ![v 0, v 1] = 0
  simp only [← heq2, h₀, h₁, map_add, add_apply]
  have hswap : Ω.1 α ![hamiltonianSection (linearFunction Y₁) α,
      hamiltonianSection (basicFunction f₂) α] =
      -Ω.1 α ![hamiltonianSection (basicFunction f₂) α,
        hamiltonianSection (linearFunction Y₁) α] := by
    have hs : Ω.1 α (![hamiltonianSection (basicFunction f₂) α,
        hamiltonianSection (linearFunction Y₁) α] ∘ Equiv.swap (0 : Fin 2) 1) =
        -Ω.1 α ![hamiltonianSection (basicFunction f₂) α,
          hamiltonianSection (linearFunction Y₁) α] :=
      (Ω.1 α).toAlternatingMap.map_swap
        ![hamiltonianSection (basicFunction f₂) α, hamiltonianSection (linearFunction Y₁) α]
        (by decide : (0 : Fin 2) ≠ 1)
    rwa [show (![hamiltonianSection (basicFunction f₂) α,
        hamiltonianSection (linearFunction Y₁) α] ∘ Equiv.swap (0 : Fin 2) 1) =
        ![hamiltonianSection (linearFunction Y₁) α,
          hamiltonianSection (basicFunction f₂) α] from funext fun i ↦ by fin_cases i <;> rfl] at hs
  rw [heq2, heq2, heq2, heq2, hswap, hbb f₁ f₂ α, hbl f₁ Y₂ α, hbl f₂ Y₁ α, hll Y₁ Y₂ α]; ring

end BoundarylessSpanning

end BasicAndLinearHamiltonians

/-! ### Smoothness and Lie-invariance of the trace of a `(1, 1)`-tensor field -/

section TraceLieInvariance

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold JM ∞ M] [T2Space M]

/-- The pointwise trace `traceCotangentEnd T` of a smooth `(1, 1)`-tensor field `T : T*M → T*M` is
smooth on `M`. -/
theorem contMDiff_traceCotangentEnd (T : CotangentEndField JM M) :
    ContMDiff JM 𝓘(ℝ, ℝ) ∞ (traceCotangentEnd T) := fun x₀ ↦ by
  set F := EM →L[ℝ] ℝ
  set V : M → Type _ := fun y ↦ TangentSpace JM y →L[ℝ] ℝ
  set e := trivializationAt F V x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  let b := Module.finBasis ℝ F
  obtain ⟨s, hs, hs_eq⟩ := Bundle.Trivialization.exists_contMDiff_eventuallyEq_localFrame
    (I := JM) e b hx₀
  let α : Fin (Module.finrank ℝ F) → SmoothForm JM M ℝ 1 :=
    fun i ↦ SmoothForm.degreeOneEquiv.symm ⟨s i, hs i⟩
  have hsum : ContMDiffAt JM 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ∑ i, e.localFrameCoeff JM b i y (T y (SmoothForm.degreeOneEquiv (α i) y))) x₀ :=
    ContMDiffAt.sum fun i _ ↦
      contMDiffAt_localFrameCoeff (I := JM) (e := e) b hx₀ (T.contMDiff_act (α i) x₀) i
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀, eventually_all.mpr hs_eq] with y hy hsy
  rw [traceCotangentEnd_def, TauCeti.Manifold.trace_eq_sum_localFrameCoeff JM b hy]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hαi : SmoothForm.degreeOneEquiv (α i) y = e.localFrame b i y := by
    change (SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm ⟨s i, hs i⟩)) y = _
    rw [SmoothForm.degreeOneEquiv.apply_symm_apply]; exact hsy i
  rw [hαi]; rfl

/-- Smooth trace function `x ↦ \mathrm{Tr}(T_x)` bundled as an element of `C^∞(M)`. -/
def traceCotangentEndMap (T : CotangentEndField JM M) : C^∞⟮JM, M; ℝ⟯ :=
  ⟨traceCotangentEnd T, contMDiff_traceCotangentEnd T⟩

@[simp] theorem traceCotangentEndMap_apply (T : CotangentEndField JM M) (x : M) :
    traceCotangentEndMap T x = traceCotangentEnd T x := by rfl

variable [JM.Boundaryless]

/-- If a smooth `(1, 1)`-tensor field `T : T*M → T*M` satisfies `L_X T = 0` along `X ∈ 𝔛(M)`,
then the directional derivative `X(\mathrm{Tr}(T))` vanishes identically on `M`. -/
theorem lieDeriv_traceCotangentEnd_eq_zero
    (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) (T : CotangentEndField JM M)
    (hT : IsLieDerivZeroEnd X T) (x₀ : M) :
    mvfderiv JM (traceCotangentEnd T) x₀ (X x₀) = 0 := by
  let _ : IsManifold JM 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold JM 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold JM (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  set d := Module.finrank ℝ EM
  let b : Module.Basis (Fin d) ℝ EM := Module.finBasis ℝ EM
  set e := trivializationAt EM (TangentSpace JM) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt EM (TangentSpace JM) x₀
  obtain ⟨s, hs, hs_eq⟩ := Bundle.Trivialization.exists_contMDiff_eventuallyEq_localFrame
    (I := JM) e b hx₀
  let E_vec : Fin d → Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯ := fun i ↦ ⟨s i, hs i⟩
  let ρ : SmoothBumpFunction JM x₀ := Classical.arbitrary (SmoothBumpFunction JM x₀)
  let c : Fin d → (EM →L[ℝ] ℝ) := fun i ↦ (b.coord i).toContinuousLinearMap
  let q : Fin d → C^∞⟮JM, M; ℝ⟯ := fun i ↦
    ⟨fun y ↦ ρ y • c i (extChartAt JM x₀ y),
      ρ.contMDiff_smul ((c i).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt (I := JM)))⟩
  let dq : Fin d → SmoothForm JM M ℝ 1 := fun i ↦ mextDerivₗ JM 0 (SmoothForm.ofFunction (q i))
  have hq_ev : ∀ j : Fin d, ∀ᶠ y in 𝓝 x₀, ∀ᶠ z in 𝓝 y, q j z = c j (extChartAt JM x₀ z) :=
    fun j ↦ eventually_eventually_nhds.mpr <| by
      filter_upwards [ρ.eventuallyEq_one] with z hz
      have hz1 : ρ z = 1 := hz
      change ρ z • c j (extChartAt JM x₀ z) = c j (extChartAt JM x₀ z); rw [hz1, one_smul]
  have hdual : ∀ᶠ y in 𝓝 x₀, ∀ j i : Fin d,
      SmoothForm.degreeOneEquiv (dq j) y (E_vec i y) = if j = i then 1 else 0 := by
    filter_upwards [(chartAt HM x₀).open_source.mem_nhds (mem_chart_source HM x₀),
      e.open_baseSet.mem_nhds hx₀, eventually_all.mpr hs_eq, eventually_all.mpr hq_ev]
      with y hy_chart hy_base hy_s hy_q j i
    rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, Filter.EventuallyEq.mvfderiv_eq (hy_q j)]
    have hEi : E_vec i y = e.symmL ℝ y (b i) :=
      (hy_s i).trans (TauCeti.Manifold.symmL_basis_eq_localFrame b hy_base i).symm
    rw [hEi, TangentBundle.symmL_trivializationAt hy_chart, JM.range_eq_univ,
      mfderivWithin_univ, mvfderiv_apply_eq_mfderiv_apply]
    have hchart_d : MDifferentiableAt JM 𝓘(ℝ, EM) (extChartAt JM x₀) y :=
      (contMDiffAt_extChartAt' (I := JM) (n := ∞) hy_chart).mdifferentiableAt (by simp)
    have hsymm_d : MDifferentiableAt 𝓘(ℝ, EM) JM (extChartAt JM x₀).symm (extChartAt JM x₀ y) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := JM)
        ((extChartAt JM x₀).map_source (by simpa [extChartAt_source] using hy_chart))
      rwa [JM.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hinv_ev : extChartAt JM x₀ ∘ (extChartAt JM x₀).symm
        =ᶠ[𝓝 (extChartAt JM x₀ y)] id := by
      have himg : extChartAt JM x₀ '' (extChartAt JM x₀).source ∈ 𝓝 (extChartAt JM x₀ y) := by
        rw [extChartAt_source]
        exact (chartAt HM x₀).extend_image_nhds_mem_nhds_of_boundaryless (I := JM)
          hy_chart ((chartAt HM x₀).open_source.mem_nhds hy_chart)
      filter_upwards [Filter.mem_of_superset himg
        (extChartAt JM x₀).image_source_eq_target.subset] with u hu
      exact (extChartAt JM x₀).right_inv hu
    let b_i_t : TangentSpace 𝓘(ℝ, EM) (extChartAt JM x₀ y) := b i
    let v_bi : TangentSpace JM y :=
      mfderiv 𝓘(ℝ, EM) JM (extChartAt JM x₀).symm (extChartAt JM x₀ y) b_i_t
    have hcomp_c : mfderiv JM 𝓘(ℝ, ℝ) (fun x ↦ c j (extChartAt JM x₀ x)) y v_bi =
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, ℝ) (c j) (extChartAt JM x₀ y)
          (mfderiv JM 𝓘(ℝ, EM) (extChartAt JM x₀) y v_bi) :=
      mfderiv_comp_apply y (((c j).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        hchart_d v_bi
    have hy_left : (extChartAt JM x₀).symm (extChartAt JM x₀ y) = y :=
      (extChartAt JM x₀).left_inv (by rwa [extChartAt_source])
    have hEq_pt : ∀ z (hz : z = y), (mfderiv JM 𝓘(ℝ, EM) (extChartAt JM x₀) z (v_bi : EM) : EM) =
        mfderiv JM 𝓘(ℝ, EM) (extChartAt JM x₀) y v_bi := by rintro _ rfl; rfl
    have hcomp_inv : mfderiv JM 𝓘(ℝ, EM) (extChartAt JM x₀) y v_bi = b_i_t := by
      have hc := (mfderiv_comp_apply (extChartAt JM x₀ y) (hy_left.symm ▸ hchart_d) hsymm_d
        b_i_t).symm
      rw [mfderiv_eq_fderiv, hinv_ev.fderiv_eq, fderiv_id] at hc
      exact (hEq_pt _ hy_left).symm.trans hc
    change mfderiv JM 𝓘(ℝ, ℝ) (fun x ↦ c j (extChartAt JM x₀ x)) y v_bi = if j = i then 1 else 0
    rw [hcomp_c, hcomp_inv, mfderiv_eq_fderiv, (c j).fderiv]
    change b.coord j (b i) = if j = i then 1 else 0
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]; simp only [eq_comm]
  have htrace_ev : traceCotangentEnd T =ᶠ[𝓝 x₀]
      fun y ↦ ∑ i : Fin d, (actOneForm T (dq i)).1 y ![E_vec i y] := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀, eventually_all.mpr hs_eq, hdual]
      with y hy_base hy_s hy_dual
    rw [traceCotangentEnd_def]
    let By : Module.Basis (Fin d) ℝ (TangentSpace JM y) := e.basisAt b hy_base
    have hBy : ∀ i, By i = E_vec i y := fun i ↦
      (TauCeti.Manifold.basisAt_apply b hy_base i).trans <|
        (TauCeti.Manifold.symmL_basis_eq_localFrame b hy_base i).trans (hy_s i).symm
    let Dy : Module.Basis (Fin d) ℝ (TangentSpace JM y →L[ℝ] ℝ) :=
      By.dualBasis.map LinearMap.toContinuousLinearMap
    have hDy_eq : ∀ j, Dy j = SmoothForm.degreeOneEquiv (dq j) y := fun j ↦
      ContinuousLinearMap.coe_injective <| By.ext fun i ↦ by
        change By.dualBasis j (By i) = SmoothForm.degreeOneEquiv (dq j) y (By i)
        rw [By.dualBasis_apply_self, hBy i, hy_dual j i]; simp only [eq_comm]
    rw [LinearMap.trace_eq_matrix_trace ℝ Dy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hDy_eq i, actOneForm_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, By.dualBasis_repr]
    change (T y (SmoothForm.degreeOneEquiv (dq i) y)) (By i) = _; rw [hBy i]
  let Bx₀ : Module.Basis (Fin d) ℝ (TangentSpace JM x₀) := e.basisAt b hx₀
  have hBx₀ : ∀ i, Bx₀ i = E_vec i x₀ := fun i ↦
    (TauCeti.Manifold.basisAt_apply b hx₀ i).trans <|
      (TauCeti.Manifold.symmL_basis_eq_localFrame b hx₀ i).trans ((hs_eq i).self_of_nhds).symm
  let Dx₀ : Module.Basis (Fin d) ℝ (TangentSpace JM x₀ →L[ℝ] ℝ) :=
    Bx₀.dualBasis.map LinearMap.toContinuousLinearMap
  have hDx₀_eq : ∀ j, Dx₀ j = SmoothForm.degreeOneEquiv (dq j) x₀ := fun j ↦
    ContinuousLinearMap.coe_injective <| Bx₀.ext fun i ↦ by
      change Bx₀.dualBasis j (Bx₀ i) = SmoothForm.degreeOneEquiv (dq j) x₀ (Bx₀ i)
      rw [Bx₀.dualBasis_apply_self, hBx₀ i, hdual.self_of_nhds j i]; simp only [eq_comm]
  have hcov_expand : ∀ ξ : TangentSpace JM x₀ →L[ℝ] ℝ,
      ξ = ∑ j : Fin d, (ξ (E_vec j x₀)) • SmoothForm.degreeOneEquiv (dq j) x₀ := fun ξ ↦ by
    conv_lhs => rw [← Dx₀.sum_repr ξ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hDx₀_eq j, Module.Basis.map_repr, LinearEquiv.trans_apply, Bx₀.dualBasis_repr]
    change (ξ (Bx₀ j)) • _ = _; rw [hBx₀ j]
  have hvec_expand : ∀ v : TangentSpace JM x₀,
      v = ∑ j : Fin d, (mvfderiv JM (q j) x₀ v) • E_vec j x₀ := fun v ↦ by
    conv_lhs => rw [← Bx₀.sum_repr v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hBx₀ j, ← Bx₀.dualBasis_apply]
    have hd_j : Bx₀.dualBasis j v = mvfderiv JM (q j) x₀ v := by
      have h := DFunLike.congr_fun (hDx₀_eq j) v
      rwa [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction] at h
    exact congrArg (· • E_vec j x₀) hd_j
  let Xc : Fin d → C^∞⟮JM, M; ℝ⟯ := fun i ↦ SmoothForm.evalVectorField (dq i) X
  have hlie_dq : ∀ i : Fin d,
      SmoothForm.degreeOneEquiv (SmoothForm.lieDeriv X (dq i)) x₀ = mvfderiv JM (Xc i) x₀ :=
    fun i ↦ by
      rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X
        (SmoothForm.isClosed_mextDerivₗ (SmoothForm.ofFunction (q i)))]
      have hint_eq : (dq i).interior X = SmoothForm.ofFunction (Xc i) := by
        ext y u; rw [Subsingleton.elim u 0, SmoothForm.interior_apply, SmoothForm.coe_ofFunction,
          RoughForm.ofFunction_apply, SmoothForm.evalVectorField_apply,
          SmoothForm.degreeOneEquiv_apply_apply_vec]
        congr 1; exact funext fun k ↦ by rw [Fin.fin_one_eq_zero k]; rfl
      rw [hint_eq, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  have hbr_coord : ∀ j i : Fin d,
      mvfderiv JM (q j) x₀ (mlieBracket JM X (E_vec i) x₀) =
        -mvfderiv JM (Xc j) x₀ (E_vec i x₀) := fun j i ↦ by
    rw [mvfderiv_mlieBracket ((q j).contMDiff.contMDiffAt (x := x₀)) (by simp)
      (X.contMDiff.mdifferentiableAt (by simp) (x := x₀))
      ((E_vec i).contMDiff.mdifferentiableAt (by simp) (x := x₀))]
    have hconst_ev : (fun y ↦ mvfderiv JM (q j) y (E_vec i y)) =ᶠ[𝓝 x₀]
        fun _ ↦ (if j = i then (1 : ℝ) else 0) := by
      filter_upwards [hdual] with y hy
      simpa [dq, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction] using hy j i
    have hXc_eq : (fun y ↦ mvfderiv JM (q j) y (X y)) = Xc j := funext fun y ↦
      ((SmoothForm.evalVectorField_apply (dq j) X y).trans
        (DFunLike.congr_fun (SmoothForm.degreeOneEquiv_mextDeriv_ofFunction (q j) y) (X y))).symm
    have h0_const : mvfderiv JM (fun _ : M ↦ if j = i then (1 : ℝ) else 0) x₀ (X x₀) = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
    rw [hconst_ev.mvfderiv_eq, h0_const, hXc_eq, zero_sub]
  rw [htrace_ev.mvfderiv_eq]
  let g_fn : Fin d → M → ℝ := fun i y ↦ (actOneForm T (dq i)).1 y ![E_vec i y]
  have hsum_fn : (fun y ↦ ∑ i : Fin d, g_fn i y) = ∑ i : Fin d, g_fn i :=
    funext fun y ↦ (Finset.sum_apply y Finset.univ g_fn).symm
  have hsum_d : HasMFDerivAt JM 𝓘(ℝ, ℝ) (∑ i : Fin d, g_fn i) x₀
      (∑ i : Fin d, mvfderiv JM (g_fn i) x₀) :=
    HasMFDerivAt.sum fun i _ ↦ by
      have hg_eq : g_fn i = SmoothForm.evalVectorField (actOneForm T (dq i)) (E_vec i) :=
        funext fun y ↦ ((SmoothForm.evalVectorField_apply (actOneForm T (dq i)) (E_vec i) y).trans
          (SmoothForm.degreeOneEquiv_apply_apply_vec (actOneForm T (dq i)) y (E_vec i y))).symm
      rw [hg_eq]
      exact ((SmoothForm.evalVectorField (actOneForm T (dq i))
        (E_vec i)).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hmfd_sum : mvfderiv JM (fun y ↦ ∑ i : Fin d, g_fn i y) x₀ (X x₀) =
      ∑ i : Fin d, mvfderiv JM (g_fn i) x₀ (X x₀) := by
    rw [hsum_fn, mvfderiv_apply_eq_mfderiv_apply]
    exact (DFunLike.congr_fun hsum_d.mfderiv (X x₀)).trans
      (sum_apply Finset.univ (fun i ↦ mvfderiv JM (g_fn i) x₀) (X x₀))
  rw [hmfd_sum]
  have hterm : ∀ i : Fin d,
      mvfderiv JM (g_fn i) x₀ (X x₀) =
        (∑ j : Fin d, mvfderiv JM (Xc i) x₀ (E_vec j x₀) *
          (T x₀ (SmoothForm.degreeOneEquiv (dq j) x₀) (E_vec i x₀))) -
        (∑ j : Fin d, mvfderiv JM (Xc j) x₀ (E_vec i x₀) *
          (T x₀ (SmoothForm.degreeOneEquiv (dq i) x₀) (E_vec j x₀))) := fun i ↦ by
    have hlie := SmoothForm.lieDeriv_apply_one X (E_vec i) (actOneForm T (dq i)) x₀
    have hd_eq : mvfderiv JM (g_fn i) x₀ (X x₀) =
        (SmoothForm.lieDeriv X (actOneForm T (dq i))).1 x₀ ![E_vec i x₀] +
          (actOneForm T (dq i)).1 x₀ ![mlieBracket JM X (E_vec i) x₀] := by linarith
    rw [hd_eq, (isLieDerivZeroEnd_iff X T).mp hT (dq i), actOneForm_apply, actOneForm_apply,
      hlie_dq i]
    have ht1 : T x₀ (mvfderiv JM (Xc i) x₀) (E_vec i x₀) =
        ∑ j : Fin d, mvfderiv JM (Xc i) x₀ (E_vec j x₀) *
          (T x₀ (SmoothForm.degreeOneEquiv (dq j) x₀) (E_vec i x₀)) := by
      conv_lhs => rw [hcov_expand (mvfderiv JM (Xc i) x₀)]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
    have ht2 : T x₀ (SmoothForm.degreeOneEquiv (dq i) x₀) (mlieBracket JM X (E_vec i) x₀) =
        -∑ j : Fin d, mvfderiv JM (Xc j) x₀ (E_vec i x₀) *
          (T x₀ (SmoothForm.degreeOneEquiv (dq i) x₀) (E_vec j x₀)) := by
      conv_lhs => rw [hvec_expand (mlieBracket JM X (E_vec i) x₀)]
      rw [map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hbr_coord j i, smul_eq_mul, neg_mul]
    rw [ht1, ht2, sub_eq_add_neg]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ mvfderiv JM (Xc j) x₀ (E_vec i x₀) *
      (T x₀ (SmoothForm.degreeOneEquiv (dq i) x₀) (E_vec j x₀)))]
  exact sub_self _

/-- Smooth `0`-form Lie-derivative formulation `\mathcal{L}_X(\mathrm{Tr}(T)) = 0` when
`\mathcal{L}_X T = 0`. -/
theorem lieDeriv_ofFunction_traceCotangentEndMap_eq_zero
    (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) (T : CotangentEndField JM M)
    (hT : IsLieDerivZeroEnd X T) :
    SmoothForm.lieDeriv X (SmoothForm.ofFunction (traceCotangentEndMap T)) = 0 := by
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
  ext x v
  rw [Subsingleton.elim v 0, SmoothForm.interior_apply,
    show Matrix.vecCons (X x) (0 : Fin 0 → TangentSpace JM x) = ![X x] from
      funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
    mextDerivₗ_zero_apply]
  have hfun : (fun y ↦ (SmoothForm.ofFunction (traceCotangentEndMap T)).1 y 0) =
      traceCotangentEnd T := funext fun y ↦ by
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, traceCotangentEndMap_apply]
  rw [hfun, lieDeriv_traceCotangentEnd_eq_zero X T hT x]; rfl

end TraceLieInvariance

/-! ### Constants of motion from fouling maps and the fiberwise trace formula -/

section FoulingFirstIntegrals

section AlgebraEnd

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold JM ∞ M]

@[simp] theorem actOneForm_cotangentEndId (α : SmoothForm JM M ℝ 1) :
    actOneForm (cotangentEndId (JM := JM) (M := M)) α = α := by
  apply SmoothForm.degreeOneEquiv.injective; ext x v
  rw [degreeOneEquiv_actOneForm, cotangentEndId_apply, ContinuousLinearMap.id_apply]

@[simp] theorem actOneForm_comp (S T : CotangentEndField JM M) (α : SmoothForm JM M ℝ 1) :
    actOneForm (S.comp T) α = actOneForm S (actOneForm T α) := by
  apply SmoothForm.degreeOneEquiv.injective; ext x v
  rw [degreeOneEquiv_actOneForm, CotangentEndField.comp_apply, ContinuousLinearMap.comp_apply,
    degreeOneEquiv_actOneForm, degreeOneEquiv_actOneForm]

/-- The identity `(1, 1)`-tensor field has vanishing Lie derivative along any smooth vector
field. -/
theorem isLieDerivZeroEnd_cotangentEndId
    (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) :
    IsLieDerivZeroEnd X (cotangentEndId (JM := JM) (M := M)) := by
  rw [isLieDerivZeroEnd_iff]; intro α; rw [actOneForm_cotangentEndId, actOneForm_cotangentEndId]

/-- Vanishing of the Lie derivative is preserved under composition of `(1, 1)`-tensor fields. -/
theorem IsLieDerivZeroEnd.comp {X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯}
    {S T : CotangentEndField JM M} (hS : IsLieDerivZeroEnd X S) (hT : IsLieDerivZeroEnd X T) :
    IsLieDerivZeroEnd X (S.comp T) := by
  rw [isLieDerivZeroEnd_iff] at hS hT ⊢
  intro α; rw [actOneForm_comp, hS (actOneForm T α), hT α, actOneForm_comp]

/-- If `\mathcal{L}_X T = 0`, then `\mathcal{L}_X (T^l) = 0` for every `l : ℕ`. -/
theorem IsLieDerivZeroEnd.cotangentEndPow {X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯}
    {T : CotangentEndField JM M} (hT : IsLieDerivZeroEnd X T) :
    ∀ l : ℕ, IsLieDerivZeroEnd X (cotangentEndPow T l)
  | 0 => cotangentEndPow_zero T ▸ isLieDerivZeroEnd_cotangentEndId X
  | l + 1 => cotangentEndPow_succ T l ▸ hT.comp (hT.cotangentEndPow l)

end AlgebraEnd

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

private theorem interiorₗ_eq_interior {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold JM ∞ M] (σ : SmoothTwoForm JM M)
    (Y : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) : σ.interiorₗ Y = σ.interior Y := by
  ext x v; rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, SmoothForm.interior_apply]

private theorem interiorEquiv_symm_lieDeriv_of_lieDeriv_eq_zero {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold JM ∞ M]
    {σ : SmoothTwoForm JM M} (hnd : σ.IsNondegenerate)
    {X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯} (hX : SmoothForm.lieDeriv X σ = 0)
    (η : SmoothForm JM M ℝ 1) :
    hnd.interiorEquiv.symm (SmoothForm.lieDeriv X η) =
      (LieAlgebroid.tangent JM M).bracket X (hnd.interiorEquiv.symm η) := by
  have hη : η = (σ : SmoothForm JM M ℝ 2).interior (hnd.interiorEquiv.symm η) := by
    rw [← interiorₗ_eq_interior, hnd.interiorₗ_interiorEquiv_symm]
  have hli := SmoothForm.lieDeriv_interior (k := 1) X (hnd.interiorEquiv.symm η) σ
  have h0 : (SmoothForm.lieDeriv X σ).interior (hnd.interiorEquiv.symm η) = 0 := by
    rw [hX, SmoothForm.interior_zero]
  have hlie : SmoothForm.lieDeriv X η =
      σ.interiorₗ ((LieAlgebroid.tangent JM M).bracket X (hnd.interiorEquiv.symm η)) :=
    (congrArg (SmoothForm.lieDeriv X) hη).trans <|
      (hli.trans ((congrArg (_ + ·) h0).trans (add_zero _))).trans
        (interiorₗ_eq_interior _ _).symm
  apply ContMDiffSection.ext; intro x; apply (hnd.isInvertible_flat x).injective
  rw [hnd.interiorEquiv_symm_apply, (hnd.isInvertible_flat x).self_apply_inverse, hlie,
    SmoothTwoForm.degreeOneEquiv_interiorₗ]

/-- The Lie bracket `[X_H, X_F]` of two Hamiltonian vector fields on `T*Q` equals `-X_{{H, F}}`. -/
theorem mlieBracket_hamiltonianSection
    (H F : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) :
    mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hamiltonianSection H) (hamiltonianSection F) =
      -(CotangentBundle.symplecticForm I Q).hamiltonianVectorField
        ((CotangentBundle.symplecticForm I Q).poissonBracket H F) := by
  have hsymp := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)
  have h := hsymp.isNondegenerate.hamiltonianVectorField_poissonBracket hsymp.isClosed
    (H.contMDiff.of_le (by simp)) (F.contMDiff.of_le (by simp))
  have hH : ⇑(hamiltonianSection H) =
      (CotangentBundle.symplecticForm I Q).hamiltonianVectorField H :=
    funext fun α ↦ hamiltonianSection_apply H α
  have hF : ⇑(hamiltonianSection F) =
      (CotangentBundle.symplecticForm I Q).hamiltonianVectorField F :=
    funext fun α ↦ hamiltonianSection_apply F α
  funext α; have hα := congrFun h α
  rw [← hH, ← hF, Pi.neg_apply] at hα; rw [Pi.neg_apply, hα, neg_neg]

/-- The canonical symplectic `2`-form `ω_Q` is Lie-invariant along every Hamiltonian vector field
`X_H` on `T*Q`. -/
@[simp] theorem lieDeriv_hamiltonianSection_symplecticForm
    (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) :
    SmoothForm.lieDeriv (hamiltonianSection H) (CotangentBundle.symplecticForm I Q) = 0 := by
  have hsymp := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed (hamiltonianSection H) hsymp.isClosed]
  have hint : (CotangentBundle.symplecticForm I Q).interior (hamiltonianSection H) =
      mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (SmoothForm.ofFunction H) := by
    ext α v; rw [show v = ![v 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl,
      SmoothForm.interior_apply, hamiltonianSection_apply,
      hsymp.isNondegenerate.apply_hamiltonianVectorField, mextDerivₗ_zero_apply]
    rw [show (fun y ↦ (SmoothForm.ofFunction H).1 y 0) = H from
      funext fun y ↦ by rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]]
  rw [hint]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0)
    (SmoothForm.ofFunction H)

/-- The symplectic musical isomorphism `#_{ω_Q}` intertwines `\mathcal{L}_{X_H}` on `1`-forms with
the Lie bracket `[X_H, ·]` on vector fields. -/
theorem interiorEquiv_symm_lieDeriv_hamiltonianSection
    (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯)
    (η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1) :
    (CotangentBundle.isSymplectic_symplecticForm (I := I)
        (M := Q)).isNondegenerate.interiorEquiv.symm
      (SmoothForm.lieDeriv (hamiltonianSection H) η) =
      (LieAlgebroid.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q)).bracket
        (hamiltonianSection H)
        ((CotangentBundle.isSymplectic_symplecticForm (I := I)
          (M := Q)).isNondegenerate.interiorEquiv.symm η) :=
  interiorEquiv_symm_lieDeriv_of_lieDeriv_eq_zero _ (lieDeriv_hamiltonianSection_symplecticForm H) η

/-- For a fouling map `Ψ` for `H`, the flat operator `♭_{ω_Ψ}` intertwines `[X_H, ·]` on vector
fields with `\mathcal{L}_{X_H}` on `1`-forms. -/
theorem lieDeriv_interior_pulledBackSymplecticForm
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ)
    (Y : Cₛ^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ); E × (E →L[ℝ] ℝ),
      (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) : CotangentBundle I Q → Type _)⟯) :
    SmoothForm.lieDeriv (hamiltonianSection H) ((pulledBackSymplecticForm Ψ).interior Y) =
      (pulledBackSymplecticForm Ψ).interior
        ((LieAlgebroid.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q)).bracket
          (hamiltonianSection H) Y) := by
  have hli := SmoothForm.lieDeriv_interior (k := 1) (hamiltonianSection H) Y
    (pulledBackSymplecticForm Ψ)
  have h0 : (SmoothForm.lieDeriv (hamiltonianSection H)
      (pulledBackSymplecticForm Ψ)).interior Y = 0 := by
    rw [(isFoulingMap_iff H Ψ).mp hΨ, SmoothForm.interior_zero]
  exact hli.trans ((congrArg (_ + ·) h0).trans (add_zero _))

/-- If `Ψ` is a fouling map for `H`, then the induced `(1, 1)`-tensor field `L_Ψ` is invariant
along `X_H` (`\mathcal{L}_{X_H} L_Ψ = 0`). -/
theorem isLieDerivZeroEnd_foulingOperator
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) : IsLieDerivZeroEnd (hamiltonianSection H) (foulingOperator Ψ) := by
  rw [isLieDerivZeroEnd_iff]; intro η
  rw [actOneForm_foulingOperator, actOneForm_foulingOperator, interiorₗ_eq_interior,
    interiorₗ_eq_interior, lieDeriv_interior_pulledBackSymplecticForm hΨ,
    interiorEquiv_symm_lieDeriv_hamiltonianSection]

/-- If `Ψ` is a fouling map for `H`, then every power `L_Ψ^l` satisfies
`\mathcal{L}_{X_H} L_Ψ^l = 0`. -/
theorem isLieDerivZeroEnd_foulingOperator_pow
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) (l : ℕ) :
    IsLieDerivZeroEnd (hamiltonianSection H) (cotangentEndPow (foulingOperator Ψ) l) :=
  (isLieDerivZeroEnd_foulingOperator hΨ).cotangentEndPow l

omit [FiniteDimensional ℝ E] in
private theorem t2Space_cotangentBundle [T2Space Q] : T2Space (CotangentBundle I Q) := by
  refine ⟨fun x y hxy ↦ ?_⟩; by_cases hproj : x.proj = y.proj
  · set e := trivializationAt (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) x.proj
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hy : y ∈ e.source := e.mem_source.mpr (hproj ▸ mem_baseSet_trivializationAt _ _ x.proj)
    obtain ⟨U, V, hU, hV, hexU, heyV, hdisj⟩ := t2_separation fun h ↦ hxy (e.injOn hx hy h)
    exact ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
      e.continuousOn.isOpen_inter_preimage e.open_source hU,
      e.continuousOn.isOpen_inter_preimage e.open_source hV,
      ⟨hx, hexU⟩, ⟨hy, heyV⟩, (hdisj.preimage e).mono inter_subset_right inter_subset_right⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hproj
    have hc := FiberBundle.continuous_proj (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)
    exact ⟨TotalSpace.proj ⁻¹' U, TotalSpace.proj ⁻¹' V, hU.preimage hc, hV.preimage hc,
      hxU, hyV, hdisj.preimage TotalSpace.proj⟩

section FirstIntegralTheorems

variable [T2Space Q] [I.Boundaryless]

/-- If `Ψ : T*Q → T*Q` is a fouling map for `H ∈ C^∞(T*Q)`, then for every `l : ℕ` the trace
`\mathrm{Tr}(L_Ψ^l)` has vanishing directional derivative along `X_H`. -/
theorem isFirstIntegral_trace_foulingOperator_pow
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) (l : ℕ) (α : CotangentBundle I Q) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l)) α
      (hamiltonianSection H α) = 0 := by
  let _ : T2Space (CotangentBundle I Q) := t2Space_cotangentBundle
  exact lieDeriv_traceCotangentEnd_eq_zero (hamiltonianSection H)
    (cotangentEndPow (foulingOperator Ψ) l) (isLieDerivZeroEnd_foulingOperator_pow hΨ l) α

/-- If `Ψ : T*Q → T*Q` is a fouling map for `H ∈ C^∞(T*Q)`, then for every `l : ℕ` the trace
`\mathrm{Tr}(L_Ψ^l)` Poisson-commutes with `H`: `\{\mathrm{Tr}(L_Ψ^l), H\} = 0`. -/
theorem poissonBracket_trace_foulingOperator_pow_eq_zero
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) (l : ℕ) :
    (CotangentBundle.symplecticForm I Q).poissonBracket
      (traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l)) H = 0 := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  ext α; rw [hnd.poissonBracket_eq_mvfderiv, ← hamiltonianSection_apply,
    isFirstIntegral_trace_foulingOperator_pow hΨ l α, Pi.zero_apply]

/-- Along any integral curve `γ : ℝ → T*Q` of `X_H` on a preconnected time set `s`, the trace
`\mathrm{Tr}(L_Ψ^l)` is constant whenever `Ψ` is a fouling map for `H`. -/
theorem trace_foulingOperator_pow_eq_of_isMIntegralCurveOn
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) (l : ℕ) {γ : ℝ → CotangentBundle I Q} {s : Set ℝ}
    (hs : IsPreconnected s) (hγ : IsMIntegralCurveOn γ (hamiltonianSection H) s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) (γ t₁) =
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) (γ t₂) := by
  let _ : T2Space (CotangentBundle I Q) := t2Space_cotangentBundle
  have hF := contMDiff_traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l)
  exact hγ.apply_eq_of_mvfderiv_apply_eq_zero hs (fun _ _ ↦ hF.mdifferentiableAt (by simp))
    (fun t _ ↦ isFirstIntegral_trace_foulingOperator_pow hΨ l (γ t)) ht₂ ht₁

/-- Along any global integral curve `γ : ℝ → T*Q` of `X_H`, the trace `\mathrm{Tr}(L_Ψ^l)` is
constant whenever `Ψ` is a fouling map for `H`. -/
theorem trace_foulingOperator_pow_eq_of_isMIntegralCurve
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) (l : ℕ) {γ : ℝ → CotangentBundle I Q}
    (hγ : IsMIntegralCurve γ (hamiltonianSection H)) (t₁ t₂ : ℝ) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) (γ t₁) =
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) (γ t₂) :=
  trace_foulingOperator_pow_eq_of_isMIntegralCurveOn hΨ l isPreconnected_univ
    (hγ.isMIntegralCurveOn _) (mem_univ t₁) (mem_univ t₂)

end FirstIntegralTheorems

/-! ### Fiberwise derivative and local block-triangular trace formula -/

omit [FiniteDimensional ℝ E] in
/-- Vertical fiberwise Fréchet derivative `D_p Ψ(α) : T_q*Q →L[ℝ] T_q*Q` of a bundle map `Ψ` over
the identity with respect to the momentum coordinate `p ∈ T_q*Q` at `α = (q, p)`. -/
def verticalFiberDeriv (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (TangentSpace I α.proj →L[ℝ] ℝ) →L[ℝ] (TangentSpace I α.proj →L[ℝ] ℝ) :=
  fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ (Ψ.fiberMap
    (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj p) : E →L[ℝ] ℝ))
    (α.2 : E →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
theorem verticalFiberDeriv_def (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (verticalFiberDeriv Ψ α : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) =
      fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ (Ψ.fiberMap
        (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj p) :
        E →L[ℝ] ℝ)) (α.2 : E →L[ℝ] ℝ) := by rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem verticalFiberDeriv_apply (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q)
    (δp : TangentSpace I α.proj →L[ℝ] ℝ) :
    verticalFiberDeriv Ψ α δp =
      fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ (Ψ.fiberMap
        (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj p) :
        E →L[ℝ] ℝ)) (α.2 : E →L[ℝ] ℝ) (δp : E →L[ℝ] ℝ) := by rfl

end FoulingFirstIntegrals

section TraceFiberDeriv

private theorem linearEquiv_conj_pow {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (e : U ≃ₗ[ℝ] W) (f : Module.End ℝ U) :
    ∀ m : ℕ, e.conj (f ^ m) = e.conj f ^ m
  | 0 => LinearMap.ext fun _ ↦ e.apply_symm_apply _
  | m + 1 => by rw [pow_succ', pow_succ', ← linearEquiv_conj_pow e f m]; exact e.conj_comp _ _

private theorem dual_transpose_pow {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : Module.End ℝ U) : ∀ m : ℕ, Module.Dual.transpose (f ^ m) = (Module.Dual.transpose f) ^ m
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', pow_succ, ← dual_transpose_pow f m]; exact Module.Dual.transpose_comp f (f ^ m)

private theorem trace_blockTriangular {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (P : U →ₗ[ℝ] U) (C : W →ₗ[ℝ] U) (R : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ (U × W) ((LinearMap.inl ℝ U W).comp (P.comp (LinearMap.fst ℝ U W)) +
      (LinearMap.inl ℝ U W).comp (C.comp (LinearMap.snd ℝ U W)) +
      (LinearMap.inr ℝ U W).comp (R.comp (LinearMap.snd ℝ U W))) =
      LinearMap.trace ℝ U P + LinearMap.trace ℝ W R := by
  have h1 : LinearMap.trace ℝ (U × W) ((LinearMap.inl ℝ U W).comp (P.comp (LinearMap.fst ℝ U W))) =
      LinearMap.trace ℝ U P := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      show (LinearMap.fst ℝ U W).comp (LinearMap.inl ℝ U W) = LinearMap.id by ext; rfl,
      LinearMap.id_comp]
  have h2 : LinearMap.trace ℝ (U × W)
      ((LinearMap.inl ℝ U W).comp (C.comp (LinearMap.snd ℝ U W))) = 0 := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      show (LinearMap.snd ℝ U W).comp (LinearMap.inl ℝ U W) = 0 by ext; rfl,
      LinearMap.zero_comp, map_zero]
  have h3 : LinearMap.trace ℝ (U × W) ((LinearMap.inr ℝ U W).comp (R.comp (LinearMap.snd ℝ U W))) =
      LinearMap.trace ℝ W R := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      show (LinearMap.snd ℝ U W).comp (LinearMap.inr ℝ U W) = LinearMap.id by ext; rfl,
      LinearMap.id_comp]
  rw [map_add, map_add, h1, h2, h3, add_zero]

private theorem blockTriangular_pow {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (P : U →ₗ[ℝ] U) (C : W →ₗ[ℝ] U) (R : W →ₗ[ℝ] W) :
    ∀ m : ℕ, ∃ C_m : W →ₗ[ℝ] U,
      (((LinearMap.inl ℝ U W).comp (P.comp (LinearMap.fst ℝ U W)) +
        (LinearMap.inl ℝ U W).comp (C.comp (LinearMap.snd ℝ U W)) +
        (LinearMap.inr ℝ U W).comp (R.comp (LinearMap.snd ℝ U W))) ^ m) =
      (LinearMap.inl ℝ U W).comp ((P ^ m).comp (LinearMap.fst ℝ U W)) +
        (LinearMap.inl ℝ U W).comp (C_m.comp (LinearMap.snd ℝ U W)) +
        (LinearMap.inr ℝ U W).comp ((R ^ m).comp (LinearMap.snd ℝ U W))
  | 0 => ⟨0, by apply LinearMap.ext; rintro ⟨u, w⟩; apply Prod.ext <;> simp⟩
  | m + 1 => by
    obtain ⟨C_m, hC_m⟩ := blockTriangular_pow P C R m; refine ⟨P.comp C_m + C.comp (R ^ m), ?_⟩
    rw [pow_succ', hC_m]; apply LinearMap.ext; rintro ⟨u, w⟩
    exact Prod.ext (by simp [pow_succ']; abel) (by simp [pow_succ'])

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

/-- At every covector `α ∈ T*Q` and every `l : ℕ`, the trace `\mathrm{Tr}(L_Ψ^l(α))` equals twice
the fiberwise trace `2 \mathrm{Tr}((D_p Ψ(α))^l)`. -/
theorem trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow
    (Ψ : BundleMapOverId I Q) (l : ℕ) (α : CotangentBundle I Q) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) α =
      2 * LinearMap.trace ℝ (TangentSpace I α.proj →L[ℝ] ℝ)
        ((verticalFiberDeriv Ψ α).toLinearMap ^ l) := by
  let _ : IsManifold I 1 Q := IsManifold.of_le (n := ∞) (by simp)
  set F := E →L[ℝ] ℝ; let p₀ : F := α.2
  let ι : F → CotangentBundle I Q :=
    fun p ↦ TotalSpace.mk' F (E := fun q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj p
  have hι_self : ι p₀ = α := by cases α; rfl
  let c : F → F := fun p ↦ (Ψ.fiberMap (ι p) : F)
  let B : F →L[ℝ] F := fderiv ℝ c p₀
  have hpow_end : ∀ m : ℕ, (cotangentEndPow (foulingOperator Ψ) m α).toLinearMap =
      (foulingOperator Ψ α).toLinearMap ^ m := fun m ↦ by
    induction m with
    | zero => ext γ v; rw [cotangentEndPow_zero, cotangentEndId_apply]; rfl
    | succ k ih =>
      ext γ v; rw [cotangentEndPow_succ, CotangentEndField.comp_apply, pow_succ']
      change foulingOperator Ψ α ((cotangentEndPow (foulingOperator Ψ) k α).toLinearMap γ) v =
        foulingOperator Ψ α (((foulingOperator Ψ α).toLinearMap ^ k) γ) v
      rw [ih]
  let D : (E × F) →L[ℝ] (E × F) := mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Ψ α
  have hD_fst : ∀ v : E × F, (D v).1 = v.1 := fun v ↦ by
    let vα : TangentSpace (I.prod 𝓘(ℝ, F)) α := v
    have hc := DFunLike.congr_fun (Bundle.mfderiv_proj_comp_mfderiv_of_proj_eq
      (Ψ.contMDiff.mdifferentiableAt (by simp)) Ψ.proj_apply) vα
    rw [ContinuousLinearMap.comp_apply, Bundle.mfderiv_proj, Bundle.mfderiv_proj] at hc; exact hc
  have hD_vert : ∀ δp : F, D (0, δp) = (0, B δp) := fun δp ↦ by
    have hι := CotangentBundle.hasMFDerivAt_mk (I := I) α.proj
      (hasMFDerivAt_id (I := 𝓘(ℝ, F)) p₀)
    have hΨd : HasMFDerivAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Ψ (ι p₀) D := by
      simpa [hι_self, D] using (Ψ.contMDiff.mdifferentiableAt (by simp) (x := α)).hasMFDerivAt
    have hcomp1 := hΨd.comp p₀ hι
    have hw_snd : Prod.snd ∘ writtenInExtChartAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) p₀ (Ψ ∘ ι) = c := by
      funext p; apply ContinuousLinearMap.ext; intro w
      simp only [Function.comp_apply, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
      rw [CotangentBundle.extChartAt_apply (Ψ (ι p₀)) (Ψ (ι p))]
      exact congrArg (Ψ.fiberMap (ι p)) (TauCeti.Manifold.symmL_trivializationAt_self α.proj w)
    have hw_diff : DifferentiableAt ℝ
        (writtenInExtChartAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) p₀ (Ψ ∘ ι)) p₀ := by
      simpa [differentiableWithinAt_univ] using hcomp1.2.differentiableWithinAt
    have hc_diff : DifferentiableAt ℝ c p₀ := hw_snd ▸ hw_diff.snd
    have hcomp2 := CotangentBundle.hasMFDerivAt_mk (I := I) α.proj hc_diff.hasFDerivAt.hasMFDerivAt
    exact DFunLike.congr_fun (hcomp1.mfderiv.symm.trans hcomp2.mfderiv) δp
  let A : E →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F).comp (D.comp (ContinuousLinearMap.inl ℝ E F))
  have hD_eq : ∀ v : E × F, D v = (v.1, A v.1 + B v.2) := fun v ↦ by
    conv_lhs => rw [show v = (v.1, 0) + (0, v.2) by ext <;> simp]
    rw [map_add, hD_vert v.2, show D (v.1, 0) = (v.1, A v.1) from Prod.ext (hD_fst (v.1, 0)) rfl]
    ext <;> simp
  let bE := Module.finBasis ℝ E
  let evalVec : (F →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun γ₂ ↦ ∑ i, (γ₂ (bE.coord i).toContinuousLinearMap) • bE i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hevalVec : ∀ (γ₂ : F →L[ℝ] ℝ) (δp : F), δp (evalVec γ₂) = γ₂ δp := fun γ₂ δp ↦ by
    change δp (∑ i, (γ₂ (bE.coord i).toContinuousLinearMap) • bE i) = γ₂ δp
    have hδp : δp = ∑ i, (δp (bE i)) • (bE.coord i).toContinuousLinearMap := by
      ext x; rw [FunLike.coe_sum, Finset.sum_apply]; conv_lhs => rw [← bE.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Module.Basis.coord_apply, mul_comm]
    conv_rhs => rw [hδp]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  let Φ : (TangentSpace (I.prod 𝓘(ℝ, F)) α →L[ℝ] ℝ) ≃ₗ[ℝ] F × (F →L[ℝ] ℝ) :=
    { toFun := fun γ ↦ ((γ : (E × F) →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ E F),
        (γ : (E × F) →L[ℝ] ℝ).comp (ContinuousLinearMap.inr ℝ E F))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ (p.1.comp (ContinuousLinearMap.fst ℝ E F) +
        p.2.comp (ContinuousLinearMap.snd ℝ E F) : (E × F) →L[ℝ] ℝ)
      left_inv := fun γ ↦ by
        let g : (E × F) →L[ℝ] ℝ := γ; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
        change g (x, 0) + g (0, y) = g (x, y)
        rw [← map_add]; exact congrArg g (Prod.ext (add_zero x) (zero_add y))
      right_inv := fun ⟨γ₁, γ₂⟩ ↦ Prod.ext
        (ContinuousLinearMap.ext fun x ↦ by change γ₁ x + γ₂ 0 = γ₁ x; rw [map_zero, add_zero])
        (ContinuousLinearMap.ext fun y ↦ by change γ₁ 0 + γ₂ y = γ₂ y; rw [map_zero, zero_add]) }
  let C : (F →L[ℝ] ℝ) →ₗ[ℝ] F :=
    { toFun := fun γ₂ ↦ A.flip (evalVec γ₂) - A (evalVec γ₂)
      map_add' := fun _ _ ↦ by apply ContinuousLinearMap.ext; intro v; simp [sub_add_sub_comm]
      map_smul' := fun _ _ ↦ by apply ContinuousLinearMap.ext; intro v; simp [smul_sub] }
  let B_dual : (F →L[ℝ] ℝ) →ₗ[ℝ] (F →L[ℝ] ℝ) :=
    { toFun := fun γ₂ ↦ γ₂.comp B, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let M_op : (F × (F →L[ℝ] ℝ)) →ₗ[ℝ] (F × (F →L[ℝ] ℝ)) :=
    (LinearMap.inl ℝ F (F →L[ℝ] ℝ)).comp (B.toLinearMap.comp (LinearMap.fst ℝ F (F →L[ℝ] ℝ))) +
      (LinearMap.inl ℝ F (F →L[ℝ] ℝ)).comp (C.comp (LinearMap.snd ℝ F (F →L[ℝ] ℝ))) +
      (LinearMap.inr ℝ F (F →L[ℝ] ℝ)).comp (B_dual.comp (LinearMap.snd ℝ F (F →L[ℝ] ℝ)))
  have hconj : Φ.conj (foulingOperator Ψ α).toLinearMap = M_op := by
    have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
    apply LinearMap.ext; rintro ⟨γ₁, γ₂⟩
    let u : TangentSpace (I.prod 𝓘(ℝ, F)) α := ((evalVec γ₂, -γ₁) : E × F)
    have hinv : ((CotangentBundle.symplecticForm I Q).flat α).inverse (Φ.symm (γ₁, γ₂)) = u := by
      apply (hnd.isInvertible_flat α).injective
      rw [(hnd.isInvertible_flat α).self_apply_inverse]
      apply ContinuousLinearMap.ext; intro w
      rw [SmoothTwoForm.flat_apply, eval₂_symplecticForm_eq]
      change γ₁ (w : E × F).1 + γ₂ (w : E × F).2 = (w : E × F).2 (evalVec γ₂) - (-γ₁) (w : E × F).1
      rw [hevalVec, neg_apply, sub_neg_eq_add, add_comm]
    have hflat_Ψ : ∀ v w : TangentSpace (I.prod 𝓘(ℝ, F)) α,
        (pulledBackSymplecticForm Ψ).flat α v w = (D w).2 (D v).1 - (D v).2 (D w).1 := fun v w ↦ by
      rw [SmoothTwoForm.flat_apply, pulledBackSymplecticForm_def, SmoothForm.eval₂_mpullback,
        eval₂_symplecticForm_eq]; rfl
    have hDu : D u = (evalVec γ₂, A (evalVec γ₂) + B (-γ₁)) := hD_eq (evalVec γ₂, -γ₁)
    apply Prod.ext
    · apply ContinuousLinearMap.ext; intro δq'
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, M_op, LinearMap.add_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        Prod.fst_add, add_zero]
      let wq : TangentSpace (I.prod 𝓘(ℝ, F)) α := ((δq', 0) : E × F)
      have hDwq : D wq = (δq', A δq' + B 0) := hD_eq (δq', 0)
      change (foulingOperator Ψ α (Φ.symm (γ₁, γ₂))) wq = (B γ₁ + C γ₂) δq'
      rw [foulingOperator_apply, ContinuousLinearMap.comp_apply, hinv, hflat_Ψ u wq, hDu, hDwq]
      simp only [map_zero, add_zero, map_neg, neg_apply, add_apply, sub_apply, C,
        LinearMap.coe_mk, AddHom.coe_mk]
      change (A δq') (evalVec γ₂) - ((A (evalVec γ₂)) δq' + -((B γ₁) δq')) =
        (B γ₁) δq' + ((A δq') (evalVec γ₂) - (A (evalVec γ₂)) δq')
      ring
    · apply ContinuousLinearMap.ext; intro δp'
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, M_op, LinearMap.add_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        Prod.snd_add, zero_add]
      let wp : TangentSpace (I.prod 𝓘(ℝ, F)) α := ((0, δp') : E × F)
      have hDwp : D wp = (0, A 0 + B δp') := hD_eq (0, δp')
      change (foulingOperator Ψ α (Φ.symm (γ₁, γ₂))) wp = γ₂ (B δp')
      rw [foulingOperator_apply, ContinuousLinearMap.comp_apply, hinv, hflat_Ψ u wp, hDu, hDwp]
      simp only [map_zero, zero_add, sub_zero, hevalVec]
  obtain ⟨C_l, hC_l⟩ := blockTriangular_pow B.toLinearMap C B_dual l
  have htr_L : traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) α =
      LinearMap.trace ℝ F (B.toLinearMap ^ l) + LinearMap.trace ℝ (F →L[ℝ] ℝ) (B_dual ^ l) := by
    rw [traceCotangentEnd_def, hpow_end l, ← LinearMap.trace_conj' _ Φ,
      linearEquiv_conj_pow Φ _ l, hconj, hC_l, trace_blockTriangular]
  let leF : Module.Dual ℝ F ≃ₗ[ℝ] (F →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have hB_dual1 : leF.symm.conj B_dual = Module.Dual.transpose B.toLinearMap := by ext φ p; rfl
  have htr_dual : LinearMap.trace ℝ (F →L[ℝ] ℝ) (B_dual ^ l) =
      LinearMap.trace ℝ F (B.toLinearMap ^ l) := by
    rw [← LinearMap.trace_conj' _ leF.symm, linearEquiv_conj_pow leF.symm B_dual l, hB_dual1,
      ← dual_transpose_pow, LinearMap.trace_transpose']
  let ψF : (TangentSpace I α.proj →L[ℝ] ℝ) ≃ₗ[ℝ] F :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hψ1 : ψF.conj (verticalFiberDeriv Ψ α).toLinearMap = B.toLinearMap := by ext p; rfl
  have htr_bridge : LinearMap.trace ℝ (TangentSpace I α.proj →L[ℝ] ℝ)
        ((verticalFiberDeriv Ψ α).toLinearMap ^ l) =
      LinearMap.trace ℝ F (B.toLinearMap ^ l) := by
    rw [← LinearMap.trace_conj' _ ψF, linearEquiv_conj_pow ψF _ l, hψ1]
  rw [htr_L, htr_dual, htr_bridge]; ring

/-- For any fouling map `Ψ` for `H` and any `l : ℕ`, the function
`α ↦ 2 \mathrm{Tr}((D_p Ψ(α))^l)` is a first integral of `X_H`. -/
theorem isFirstIntegral_two_mul_trace_verticalFiberDeriv_pow [T2Space Q] [I.Boundaryless]
    {H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯} {Ψ : BundleMapOverId I Q}
    (hΨ : IsFoulingMap H Ψ) (l : ℕ) (α : CotangentBundle I Q) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun β : CotangentBundle I Q ↦
        2 * LinearMap.trace ℝ (TangentSpace I β.proj →L[ℝ] ℝ)
          ((verticalFiberDeriv Ψ β).toLinearMap ^ l)) α
      (hamiltonianSection H α) = 0 := by
  rw [show (fun β : CotangentBundle I Q ↦
      2 * LinearMap.trace ℝ (TangentSpace I β.proj →L[ℝ] ℝ)
        ((verticalFiberDeriv Ψ β).toLinearMap ^ l)) =
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) from
    funext fun β ↦ (trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ l β).symm]
  exact isFirstIntegral_trace_foulingOperator_pow hΨ l α

end TraceFiberDeriv

end Papers.arxiv_2607_17407
