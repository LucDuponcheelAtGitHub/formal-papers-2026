module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset

import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Local Pullback, Kernel, and Restriction Helpers for `PreviousResults`

This auxiliary module provides open-subset pullback identities (`metricVolumeForm`, `hodgeStarForm`,
`emCurrentForm`, `IsForceFreeEMField`, `fieldKernelSubmodule`), pointwise algebraic kernel analysis
in 4D Lorentzian spacetimes (`lorentzian_null_kernel_pointwise`), and open-subset tangent section
constructors (`contMDiffAt_symm_tangentSpaceOpenEquiv'`, `contMDiffAt_g_apply'`, `mkOpenSec`,
`mextDeriv_smul_wedge_flat_vlu`) used by `Papers.arxiv_2603_14046.PreviousResults`.
-/

public section
open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
namespace Papers.arxiv_2603_14046
local notation "TVec(" I ", " E ", " M ")" => Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
local notation "GMet(" I ", " M ")" => ContMDiffNondegenerateMetric (I := I) (M := M)

section LocalHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Smoothness of lifting a smooth tangent-valued map along `Subtype.val` to `TVec` on `U`. -/
theorem contMDiffAt_symm_tangentSpaceOpenEquiv' {U : Opens M} {x₀ : U}
    (w : Π y : U, TangentSpace I (y : M))
    (hw : ContMDiffAt I I.tangent ∞ (fun y : U ↦ TotalSpace.mk' E (y : M) (w y)) x₀) :
    ContMDiffAt I I.tangent ∞
      (T% (fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (w y))) x₀ := by
  rw [contMDiffAt_section_iff]; let eU := trivializationAt E (TangentSpace I : U → Type _) x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  have hev : (fun y : U ↦ (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm (w y)⟩).2) =ᶠ[𝓝 x₀]
      fun y : U ↦ (eM ⟨y.1, w y⟩).2 := by
    filter_upwards [eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
      continuousAt_subtype_val.eventually
        (eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ (x₀ : M))),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hyU hyM hs
    set z : E := (eM ⟨y.1, w y⟩).2
    have hMz : eM.symmL ℝ y.1 z = w y := by
      have happ : eM ⟨y.1, eM.symmL ℝ y.1 z⟩ = eM ⟨y.1, w y⟩ := by
        rw [eM.symmL_apply hyM, eM.apply_mk_symm hyM]
        exact Prod.ext (eM.coe_fst (x := ⟨y.1, w y⟩) (eM.mem_source.mpr hyM)).symm rfl
      exact (eM.continuousLinearEquivAt ℝ y.1 hyM).injective (congrArg Prod.snd happ)
    have hUz : (tangentSpaceOpenEquiv (I := I) y).symm (w y) = eU.symmL ℝ y z :=
      (tangentSpaceOpenEquiv (I := I) y).injective
        (by rw [ContinuousLinearEquiv.apply_symm_apply, hs z, hMz])
    rw [hUz, eU.symmL_apply hyU, eU.apply_mk_symm hyU]
  exact ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_totalSpace_iff.mp hw).2 hev

omit [FiniteDimensional ℝ E] in
/-- Pointwise kernel of the pullback of a 2-form to an open subset `W : Opens M`. -/
theorem fieldKernelSubmodule_mpullback_subtype_val (F : SmoothForm I M ℝ 2) (W : Opens M) :
    fieldKernelSubmodule (SmoothForm.mpullback Subtype.val contMDiff_subtype_val F) =
      restrictDistribution W (fieldKernelSubmodule F) := by
  funext x; ext v
  have hcomp : ∀ u w : TangentSpace I x,
      (fun i : Fin 2 ↦ mfderiv I I (Subtype.val : W → M) x (![u, w] i)) =
        ![tangentSpaceOpenEquiv (I := I) x u, tangentSpaceOpenEquiv (I := I) x w] :=
    fun u w ↦ funext fun i ↦ by rw [mfderiv_subtype_val]; fin_cases i <;> rfl
  simp only [mem_fieldKernelSubmodule_iff, mem_restrictDistribution_iff,
    SmoothForm.coe_mpullback, TauCeti.mpullback_apply, hcomp]
  exact ⟨fun hv w ↦ by
      have h := hv ((tangentSpaceOpenEquiv (I := I) x).symm w)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h,
    fun hv w ↦ hv (tangentSpaceOpenEquiv (I := I) x w)⟩

omit [FiniteDimensional ℝ E] in
/-- If `ker F` equals `span {l, s}` in a null tetrad, then `finrank (ker F.bilinFormAt x) = 2`. -/
theorem finrank_ker_eq_two_of_span_tetrad (g : GMet(I, M)) {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (F : SmoothForm I M ℝ 2)
    (hspan : ∀ x, fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x}) (x : M) :
    Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2 := by
  rw [← fieldKernelSubmodule_def, hspan x]
  have hrg : ({l x, s x} : Set (TangentSpace I x)) = Set.range ![l x, s x] := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  have hcard := finrank_span_eq_card (linearIndependent_l_s_of_isNullTetrad g htet x)
  rw [← hrg, Fintype.card_fin] at hcard; exact hcard

/-- Pullback of `metricVolumeForm` along the inclusion `U → M` of an open subset. -/
theorem metricVolumeForm_mpullback_subtype_val (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4) (U : Opens M) :
    metricVolumeForm (g.restrictOpenTangentSpace U) (o.restrict U) h4 =
      SmoothForm.mpullback Subtype.val contMDiff_subtype_val (metricVolumeForm g o h4) := by
  refine SmoothBundleForm.ext fun x v ↦ DFunLike.congr_fun ?_ v
  have h4x : Module.finrank ℝ (TangentSpace I x) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
  let b := (Module.finBasisOfFinrankEq ℝ (TangentSpace I x) h4x).adjustToOrientation
    ((o.restrict U).orientationAt x)
  have hb : b.orientation = (o.restrict U).orientationAt x :=
    Module.Basis.orientation_adjustToOrientation _ _
  let D := tangentSpaceOpenEquiv (I := I) x
  let bM : Module.Basis (Fin 4) ℝ (TangentSpace I x.1) := b.map D.toLinearEquiv
  have hbM : bM.orientation = o.orientationAt x.1 :=
    ((Orientation.isOrientationPreservingAt_iff_of_basis b bM fun i ↦ by
      rw [mfderiv_subtype_val]; rfl).mp
      (Orientation.isOrientationPreservingAt_restrict o U x)).mp hb
  refine continuousAlternatingMap_eq_of_apply_basis b _ _ fun f ↦ ?_
  by_cases hf : Function.Injective f
  · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    rw [show b ∘ f = b ∘ σ from rfl, SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
      show (fun i ↦ mfderiv I I Subtype.val x ((b ∘ σ) i)) = bM ∘ σ from
        funext fun i ↦ by rw [mfderiv_subtype_val]; rfl]
    change ((metricVolumeForm (g.restrictOpenTangentSpace U)
          (o.restrict U) h4).1 x).toAlternatingMap (b ∘ σ) =
        ((metricVolumeForm g o h4).1 x.1).toAlternatingMap (bM ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    change Equiv.Perm.sign σ •
        (metricVolumeForm (g.restrictOpenTangentSpace U) (o.restrict U) h4).1 x b =
      Equiv.Perm.sign σ • (metricVolumeForm g o h4).1 x.1 bM
    rw [metricVolumeForm_apply_of_orientation (g.restrictOpenTangentSpace U)
        (o.restrict U) h4 b hb, metricVolumeForm_apply_of_orientation g o h4 bM hbM]
    rw [show (Matrix.of fun i j : Fin 4 ↦ (g.restrictOpenTangentSpace U) x (b i) (b j)) =
        Matrix.of fun i j : Fin 4 ↦ g x.1 (bM i) (bM j) from by
      ext i j; simp [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, bM, D]]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      dsimp [Function.Injective] at hf; push Not at hf; exact hf
    refine (ContinuousAlternatingMap.map_eq_zero_of_eq _ (b ∘ f) (congrArg b hij) hne).trans ?_
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    exact (ContinuousAlternatingMap.map_eq_zero_of_eq _ (mfderiv I I Subtype.val x ∘ b ∘ f)
      (congrArg (fun k ↦ mfderiv I I Subtype.val x (b k)) hij) hne).symm

/-- Naturality of `hodgeStarForm` under restriction to an open subset `U : Opens M`. -/
theorem hodgeStarForm_mpullback_subtype_val (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4) (U : Opens M)
    {k l : ℕ} (hkl : k + l = 4) (η : SmoothForm I M ℝ k) :
    hodgeStarForm (g.restrictOpenTangentSpace U) (o.restrict U) h4 hkl
        (SmoothForm.mpullback Subtype.val contMDiff_subtype_val η) =
      SmoothForm.mpullback Subtype.val contMDiff_subtype_val (hodgeStarForm g o h4 hkl η) := by
  ext x w
  have h4x : Module.finrank ℝ (TangentSpace I x.1) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
  let bM := Module.finBasisOfFinrankEq ℝ (TangentSpace I x.1) h4x
  let bdM : Fin 4 → TangentSpace I x.1 := fun j ↦
    ((bijective_toBilinForm g x.1).surjective (bM.coord j)).choose
  have hbdM : ∀ j i : Fin 4, g x.1 (bdM j) (bM i) = if j = i then (1 : ℝ) else 0 := fun j i ↦ by
    have h := LinearMap.congr_fun
      ((bijective_toBilinForm g x.1).surjective (bM.coord j)).choose_spec (bM i)
    change g x.1 (bdM j) (bM i) = bM.coord j (bM i) at h
    rw [h, Module.Basis.coord_apply, bM.repr_self]; simp [Finsupp.single_apply, eq_comm]
  let D := tangentSpaceOpenEquiv (I := I) x
  let b := bM.map D.symm.toLinearEquiv; let bd : Fin 4 → TangentSpace I x := fun j ↦ D.symm (bdM j)
  have hbd : ∀ j i : Fin 4,
      (g.restrictOpenTangentSpace U) x (bd j) (b i) = if j = i then (1 : ℝ) else 0 := fun j i ↦ by
    simp only [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, b, bd,
      Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, D,
      ContinuousLinearEquiv.apply_symm_apply]; exact hbdM j i
  have hrhs : (SmoothForm.mpullback Subtype.val contMDiff_subtype_val
      (hodgeStarForm g o h4 hkl η)).1 x w =
      (hodgeStarForm g o h4 hkl η).1 x.1 (mfderiv I I Subtype.val x ∘ w) := by
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]; rfl
  rw [hodgeStarForm_basis_expand (g.restrictOpenTangentSpace U) (o.restrict U) h4 hkl _ x b bd hbd
    w, hrhs, hodgeStarForm_basis_expand g o h4 hkl η x.1 bM bdM hbdM
    (mfderiv I I Subtype.val x ∘ w)]
  congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hηf : (SmoothForm.mpullback Subtype.val contMDiff_subtype_val η).1 x (b ∘ f) =
      η.1 x.1 (bM ∘ f) := by
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]; congr 1; ext i
    rw [mfderiv_subtype_val]; exact D.apply_symm_apply _
  have hΩf : (metricVolumeForm (g.restrictOpenTangentSpace U) (o.restrict U) h4).1 x
      (Fin.append (bd ∘ f) w ∘ Fin.cast hkl.symm) = (metricVolumeForm g o h4).1 x.1
        (Fin.append (bdM ∘ f) (mfderiv I I Subtype.val x ∘ w) ∘ Fin.cast hkl.symm) := by
    rw [metricVolumeForm_mpullback_subtype_val g o h4 U, SmoothForm.coe_mpullback,
      TauCeti.mpullback_apply]; congr 1; ext r; simp only [Function.comp_apply, mfderiv_subtype_val]
    by_cases hk : (r : ℕ) < k
    · rw [show Fin.cast hkl.symm r = Fin.castAdd l ⟨r, hk⟩ from Fin.ext rfl,
        Fin.append_left, Fin.append_left]; exact D.apply_symm_apply _
    · have hlt : (r : ℕ) - k < l := by have := r.isLt; omega
      rw [show Fin.cast hkl.symm r = Fin.natAdd k ⟨(r : ℕ) - k, hlt⟩ from
        Fin.ext (by simp; omega), Fin.append_right, Fin.append_right]; rfl
  rw [hηf, hΩf]

/-- Naturality of `emCurrentForm` under restriction to an open subset `U : Opens M`. -/
theorem emCurrentForm_mpullback_subtype_val (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4) (U : Opens M)
    (F : SmoothForm I M ℝ 2) :
    emCurrentForm (g.restrictOpenTangentSpace U) (o.restrict U) h4
        (SmoothForm.mpullback Subtype.val contMDiff_subtype_val F) =
      SmoothForm.mpullback Subtype.val contMDiff_subtype_val (emCurrentForm g o h4 F) := by
  rw [emCurrentForm_def, emCurrentForm_def, hodgeStarForm_mpullback_subtype_val g o h4 U,
    SmoothForm.mextDerivₗ_mpullback (Subtype.val : U → M) contMDiff_subtype_val 2 _,
    hodgeStarForm_mpullback_subtype_val g o h4 U]

/-- Force-freeness is preserved by pullback along the inclusion `U → M` of an open subset. -/
theorem isForceFreeEMField_mpullback_subtype_val (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4) (U : Opens M)
    (F : SmoothForm I M ℝ 2) (hff : IsForceFreeEMField g o h4 F) :
    IsForceFreeEMField (g.restrictOpenTangentSpace U) (o.restrict U) h4
      (SmoothForm.mpullback Subtype.val contMDiff_subtype_val F) := by
  let gU := g.restrictOpenTangentSpace U; let oU := o.restrict U
  let FU : SmoothForm I U ℝ 2 :=
    SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val F
  rw [isForceFreeEMField_iff]; intro x; rw [isForceFreeEMFieldAt_iff]; intro v
  let D := tangentSpaceOpenEquiv (I := I) x
  have hj : emCurrentVec gU oU h4 FU x = D.symm (emCurrentVec g o h4 F x.1) := by
    refine sub_eq_zero.mp ((gU.nondegenerate x).1 _ fun w ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero,
      g_emCurrentVec_eq, emCurrentForm_mpullback_subtype_val g o h4 U F, SmoothForm.coe_mpullback,
      TauCeti.mpullback_apply,
      show (fun i : Fin 1 ↦ mfderiv I I (Subtype.val : U → M) x (![w] i)) = ![D w]
        from funext fun i ↦ by fin_cases i; rw [mfderiv_subtype_val]; rfl,
      ← g_emCurrentVec_eq g o h4 F x.1 (D w),
      ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
    dsimp only [D]; rw [ContinuousLinearEquiv.apply_symm_apply]
  have harg : (fun i : Fin 2 ↦ mfderiv I I (Subtype.val : U → M) x
      (![D.symm (emCurrentVec g o h4 F x.1), v] i)) = ![emCurrentVec g o h4 F x.1, D v] := by
    ext i; rw [mfderiv_subtype_val]; fin_cases i
    · exact D.apply_symm_apply _
    · rfl
  rw [hj, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, harg]
  exact (isForceFreeEMFieldAt_iff g o h4 F x.1).mp
    ((isForceFreeEMField_iff g o h4 F).mp hff x.1) (D v)

/-- Pointwise algebraic structure of `ker F_x` for a null 2-form of kernel rank 2 in a 4D
Lorentzian metric: `ker F_x` is degenerate, spanned by a nonzero null vector `ℓ₀` orthogonal to
all of `ker F_x`, and strictly spacelike (`0 < g x v v`) outside `span {ℓ₀}`. -/
theorem lorentzian_null_kernel_pointwise (g : GMet(I, M)) (hg : IsLorentzianMetric 3 g)
    (h4 : Module.finrank ℝ E = 4) (F : SmoothForm I M ℝ 2) (x : M)
    (hnull : IsNullEMFieldAt g F x)
    (hrank : Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2) :
    ∃ ℓ₀ ∈ fieldKernelSubmodule F x, ℓ₀ ≠ 0 ∧
      (∀ v ∈ fieldKernelSubmodule F x, g x ℓ₀ v = 0) ∧
      (∀ v ∈ fieldKernelSubmodule F x, v ∉ Submodule.span ℝ {ℓ₀} → 0 < g x v v) := by
  let K := fieldKernelSubmodule F x
  have h4x : Module.finrank ℝ (TangentSpace I x) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
  obtain ⟨K', hKK'⟩ := K.exists_isCompl
  have hK'2 : Module.finrank ℝ K' = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hKK'
    rw [← fieldKernelSubmodule_def] at hrank; rw [hrank, h4x] at hadd; omega
  let c := Module.finBasisOfFinrankEq ℝ K' hK'2
  let a₀ : TangentSpace I x := c 0; let a₁ : TangentSpace I x := c 1
  have ha₀K : a₀ ∉ K := fun h ↦
    c.ne_zero 0 (Subtype.ext (Submodule.disjoint_def.mp hKK'.disjoint a₀ h (c 0).2))
  have hF_bilin : ∀ u v, F.1 x ![u, v] = F.bilinFormAt x u v := fun u v ↦ by
    rw [F.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  have hF_self : ∀ u, F.1 x ![u, u] = 0 := fun u ↦
    (F.1 x).map_eq_zero_of_eq _ (show (![u, u] : Fin 2 → _) 0 = _ by rfl) Fin.zero_ne_one
  have hF_swap : ∀ u v, F.1 x ![u, v] = -F.1 x ![v, u] := fun u v ↦ by
    simpa [Matrix.cons_swap] using (F.1 x).map_swap ![v, u] Fin.zero_ne_one
  have hF_ar : ∀ u v₁ v₂, F.1 x ![u, v₁ + v₂] = F.1 x ![u, v₁] + F.1 x ![u, v₂] :=
    fun _ _ _ ↦ by simp only [hF_bilin, map_add]
  have hF_sr : ∀ u (t : ℝ) v, F.1 x ![u, t • v] = t * F.1 x ![u, v] :=
    fun _ _ _ ↦ by simp only [hF_bilin, map_smul, smul_eq_mul]
  have hdecomp : ∀ w : TangentSpace I x, ∃ k ∈ K, ∃ β₀ β₁ : ℝ, w = k + β₀ • a₀ + β₁ • a₁ :=
    fun w ↦ by
      obtain ⟨k, hk, k', hk', rfl⟩ := Submodule.mem_sup.mp
        (show w ∈ K ⊔ K' by rw [hKK'.sup_eq_top]; exact Submodule.mem_top)
      have hs := congrArg (Subtype.val : K' → TangentSpace I x) (c.sum_repr ⟨k', hk'⟩).symm
      simp only [Submodule.coe_add, SetLike.val_smul, Fin.sum_univ_two] at hs
      exact ⟨k, hk, c.repr ⟨k', hk'⟩ 0, c.repr ⟨k', hk'⟩ 1,
        by rw [add_assoc]; exact congrArg (k + ·) hs⟩
  let r : ℝ := F.1 x ![a₀, a₁]
  have hr : r ≠ 0 := fun hr0 ↦ ha₀K <| (mem_fieldKernelSubmodule_iff F x a₀).mpr fun w ↦ by
    obtain ⟨k, hk, β₀, β₁, rfl⟩ := hdecomp w
    have hka₀ : F.1 x ![a₀, k] = 0 := by
      rw [hF_swap, (mem_fieldKernelSubmodule_iff F x k).mp hk a₀, neg_zero]
    rw [hF_ar, hF_ar, hF_sr, hF_sr, hka₀, hF_self a₀, show F.1 x ![a₀, a₁] = r from rfl, hr0]; ring
  let u₁ := ((bijective_toBilinForm g x).surjective (F.bilinFormAt x a₀)).choose
  let u₂ := ((bijective_toBilinForm g x).surjective (r⁻¹ • F.bilinFormAt x a₁)).choose
  have hu₁ : ∀ w, g x u₁ w = F.1 x ![a₀, w] := fun w ↦ by
    rw [hF_bilin, ← ContinuousLinearMap.toBilinForm_apply]
    exact LinearMap.congr_fun
      ((bijective_toBilinForm g x).surjective (F.bilinFormAt x a₀)).choose_spec w
  have hu₂ : ∀ w, g x u₂ w = r⁻¹ * F.1 x ![a₁, w] := fun w ↦ by
    rw [hF_bilin, ← ContinuousLinearMap.toBilinForm_apply]
    exact LinearMap.congr_fun
      ((bijective_toBilinForm g x).surjective (r⁻¹ • F.bilinFormAt x a₁)).choose_spec w
  have hF_eq : ∀ v w, F.1 x ![v, w] = g x u₁ v * g x u₂ w - g x u₂ v * g x u₁ w := fun v w ↦ by
    obtain ⟨kv, hkv, α₀, α₁, rfl⟩ := hdecomp v; obtain ⟨kw, hkw, β₀, β₁, rfl⟩ := hdecomp w
    have hkv' := (mem_fieldKernelSubmodule_iff F x kv).mp hkv
    have hkw' := (mem_fieldKernelSubmodule_iff F x kw).mp hkw
    have hkvl : ∀ z, F.1 x ![z, kv] = 0 := fun z ↦ by rw [hF_swap, hkv' z, neg_zero]
    have hkwl : ∀ z, F.1 x ![z, kw] = 0 := fun z ↦ by rw [hF_swap, hkw' z, neg_zero]
    have hF_al : ∀ z₁ z₂ w', F.1 x ![z₁ + z₂, w'] = F.1 x ![z₁, w'] + F.1 x ![z₂, w'] :=
      fun z₁ z₂ w' ↦ by rw [hF_swap, hF_ar, hF_swap z₁ w', hF_swap z₂ w']; ring
    have hF_sl : ∀ (t : ℝ) z w', F.1 x ![t • z, w'] = t * F.1 x ![z, w'] :=
      fun t z w' ↦ by rw [hF_swap, hF_sr, hF_swap z w']; ring
    simp only [hu₁, hu₂, hF_ar, hF_sr, hF_al, hF_sl, hF_self, hkvl, hkwl, hkv', hF_swap a₁ a₀,
      show F.1 x ![a₀, a₁] = r from rfl]; field_simp [hr]; ring
  have hF_ext : F.1 x = bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2
      (exteriorPower.ιMulti ℝ 2 ![u₁, u₂]) := by
    ext w; rw [show w = ![w 0, w 1] from funext fun i ↦ by fin_cases i <;> rfl,
      bilinFormExteriorEquiv_ιMulti_two, ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp only [oneFormOfLinear_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.toBilinForm_apply, Matrix.cons_val_fin_one]; rw [hF_eq (w 0) (w 1)]; ring
  have hdet0 : g x u₁ u₁ * g x u₂ u₂ - g x u₁ u₂ ^ 2 = 0 := by
    have hinv := ((isNullEMFieldAt_iff g F x).mp hnull).1; rw [emInvariantSq_def] at hinv
    rw [hF_ext, LinearEquiv.symm_apply_apply,
      LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti] at hinv
    simp only [ContinuousLinearMap.toBilinForm_apply, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, g.apply_comm x u₂ u₁] at hinv; linarith
  have hli_u : LinearIndependent ℝ ![u₁, u₂] := Fintype.linearIndependent_iff.mpr fun d hd ↦ by
    have ha1 := congrArg (fun z ↦ g x z a₁) hd; have ha0 := congrArg (fun z ↦ g x z a₀) hd
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, map_zero, zero_apply, hu₁, hu₂, hF_self,
      show F.1 x ![a₀, a₁] = r from rfl, hF_swap a₁ a₀] at ha1 ha0
    have hd0 : d 0 = 0 := (mul_eq_zero.mp (by simpa using ha1)).resolve_right hr
    have hd1 : d 1 = 0 := by
      have ha0' : d 1 * (r⁻¹ * -r) = 0 := by simpa [hd0] using ha0
      rw [show r⁻¹ * -r = -1 from by field_simp [hr]] at ha0'; linarith
    intro i; fin_cases i; exacts [hd0, hd1]
  have hmemK : ∀ v, v ∈ K ↔ g x u₁ v = 0 ∧ g x u₂ v = 0 := fun v ↦ by
    rw [mem_fieldKernelSubmodule_iff]
    exact ⟨fun hv ↦ ⟨by rw [hu₁, hF_swap, hv a₀, neg_zero],
      by rw [hu₂, hF_swap, hv a₁, neg_zero, mul_zero]⟩,
      fun ⟨h1, h2⟩ w ↦ by rw [hF_eq v w, h1, h2]; ring⟩
  let ℓ₀ : TangentSpace I x := if g x u₁ u₁ = 0 then u₁ else (g x u₁ u₂) • u₁ - (g x u₁ u₁) • u₂
  have hℓ₀_K : ℓ₀ ∈ K := (hmemK ℓ₀).mpr (by
    by_cases h0 : g x u₁ u₁ = 0
    · simp only [ℓ₀, h0, ↓reduceIte, true_and]; rw [g.apply_comm x u₂ u₁]
      exact sq_eq_zero_iff.mp (by rw [h0, zero_mul] at hdet0; linarith)
    · simp only [ℓ₀, h0, ↓reduceIte, map_sub, map_smul, smul_eq_mul]
      exact ⟨by ring, by rw [g.apply_comm x u₂ u₁]; linear_combination -hdet0⟩)
  have hℓ₀_ne : ℓ₀ ≠ 0 := by
    by_cases h0 : g x u₁ u₁ = 0
    · simp only [ℓ₀, h0, ↓reduceIte]; exact hli_u.ne_zero 0
    · simp only [ℓ₀, h0, ↓reduceIte]; intro hzero
      exact h0 (by simpa using (Fintype.linearIndependent_iff.mp hli_u ![g x u₁ u₂, -g x u₁ u₁]
        (by rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg, neg_smul] using hzero)) 1)
  have hℓ₀_orth : ∀ v ∈ K, g x ℓ₀ v = 0 := fun v hv ↦ by
    obtain ⟨hv1, hv2⟩ := (hmemK v).mp hv; by_cases h0 : g x u₁ u₁ = 0
    · simp only [ℓ₀, h0, ↓reduceIte, hv1]
    · simp only [ℓ₀, h0, ↓reduceIte, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hv1, hv2]; ring
  obtain ⟨T, hT⟩ : ∃ T : TangentSpace I x, g x T T < 0 := by
    by_contra hnt; push Not at hnt
    have hsig0 := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero
      (g x).toBilinForm.toQuadraticMap).mp fun T ↦ by
        simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hnt T
    have hsig1 := ContMDiffNondegenerateMetric.signature_snd g x
    rw [(isLorentzianMetric_iff 3 g).mp hg x] at hsig1; omega
  have hTℓ₀ : g x T ℓ₀ ≠ 0 := fun h0 ↦ by
    linarith [hg.pos_of_ortho_timelike hT h0 hℓ₀_ne, hℓ₀_orth ℓ₀ hℓ₀_K]
  refine ⟨ℓ₀, hℓ₀_K, hℓ₀_ne, hℓ₀_orth, fun v hvK hvsp ↦ ?_⟩
  let w : TangentSpace I x := (g x T ℓ₀) • v - (g x T v) • ℓ₀
  have hw_ne : w ≠ 0 := fun hw0 ↦ hvsp <| Submodule.mem_span_singleton.mpr
    ⟨(g x T ℓ₀)⁻¹ * g x T v, by
      have h1 : (g x T ℓ₀) • v = (g x T v) • ℓ₀ := sub_eq_zero.mp hw0
      rw [mul_smul, ← h1, inv_smul_smul₀ hTℓ₀]⟩
  have hww_pos : 0 < g x w w := hg.pos_of_ortho_timelike hT (by
    simp only [w, map_sub, map_smul, smul_eq_mul]; ring) hw_ne
  have hww_eq : g x w w = (g x T ℓ₀) ^ 2 * g x v v := by
    have hvℓ : g x v ℓ₀ = 0 := (g.apply_comm x v ℓ₀).trans (hℓ₀_orth v hvK)
    simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hℓ₀_orth ℓ₀ hℓ₀_K, hℓ₀_orth v hvK, hvℓ]; ring
  rw [hww_eq] at hww_pos; nlinarith [sq_pos_of_ne_zero hTℓ₀]

/-- Contraction $d(\varphi\, u^\flat \wedge l^\flat)(v, l, u) = \varphi\, g(\nabla_l l, v)$ for a
unit vector `u` orthogonal to `(v, l)` and null `l` orthogonal to `v`. -/
theorem mextDeriv_smul_wedge_flat_vlu (g : GMet(I, M))
    (u v l : TVec(I, E, M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (huu : ∀ x, g x (u x) (u x) = 1) (huv : ∀ x, g x (u x) (v x) = 0)
    (hul : ∀ x, g x (u x) (l x) = 0) (hvl : ∀ x, g x (v x) (l x) = 0)
    (hll : ∀ x, g x (l x) (l x) = 0) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = φ x • (SmoothForm.wedge (flatForm g u) (flatForm g l)).1 x) (x : M) :
    mextDeriv F.1 x ![v x, l x, u x] = φ x * g x (g.leviCivitaConnection l x (l x)) (v x) := by
  let η : SmoothForm I M ℝ 2 := SmoothForm.wedge (flatForm g u) (flatForm g l)
  have hlu := (g.apply_comm x (l x) (u x)).trans (hul x)
  have hlv := (g.apply_comm x (l x) (v x)).trans (hvl x)
  have hη_zero : η.1 x ![v x, l x] = 0 ∧ η.1 x ![v x, u x] = 0 ∧ η.1 x ![l x, u x] = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [η, SmoothForm.wedge_apply_one_one, flatForm_apply,
      Matrix.cons_val_zero, huv x, hlv, hll x, hul x, hlu, huu x] <;> ring
  have hdη : mextDeriv η.1 x ![v x, l x, u x] = g x (g.leviCivitaConnection l x (l x)) (v x) := by
    have hw := SmoothForm.mextDeriv_wedge_apply (flatForm g u) (flatForm g l) x ![v x, l x, u x]
    change mextDeriv (SmoothForm.wedge (flatForm g u) (flatForm g l)).1 x ![v x, l x, u x] = _
    rw [SmoothForm.coe_wedge, hw, show (![v x, l x, u x] ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1
      by rfl) : Fin 3 → TangentSpace I x) = ![v x, l x, u x] from
      funext fun i ↦ by fin_cases i <;> rfl]; simp only [pow_one, neg_smul, one_smul]
    let duF : SmoothForm I M ℝ 2 := ⟨mextDeriv (flatForm g u).1,
      mextDeriv_mem_smoothBundleForms (flatForm g u).isSmoothForm.mem_smoothBundleForms⟩
    let dlF : SmoothForm I M ℝ 2 := ⟨mextDeriv (flatForm g l).1,
      mextDeriv_mem_smoothBundleForms (flatForm g l).isSmoothForm.mem_smoothBundleForms⟩
    change (RoughForm.wedge duF.1 (flatForm g l).1) x ![v x, l x, u x] -
        (RoughForm.wedge (flatForm g u).1 dlF.1) x ![v x, l x, u x] = _
    rw [← SmoothForm.coe_wedge duF (flatForm g l), ← SmoothForm.coe_wedge (flatForm g u) dlF,
      wedge_two_one_apply duF _ x (v x) (l x) (u x), wedge_one_two_apply _ dlF x (v x) (l x) (u x)]
    simp only [duF, dlF, flatForm_apply, Matrix.cons_val_zero, hlu, hll x, hlv, huv x,
      hul x, huu x, mul_zero, sub_zero, add_zero, zero_mul, one_mul, zero_sub]
    rw [mextDeriv_flatForm_apply g l v l x, g_leviCivita_self_eq_zero_of_const g l hll x (v x)]
    ring
  rw [show F.1 = fun y ↦ φ y • η.1 y from funext hF,
    mextDeriv_fun_smul ((hφ.mdifferentiable (by simp)).mdifferentiableAt)
      (η.mdifferentiableAt x) ![v x, l x, u x],
    show (![v x, l x, u x] ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by rfl) :
      Fin 3 → TangentSpace I x) = ![v x, l x, u x] from
      funext fun i ↦ by fin_cases i <;> rfl]
  let dφF : SmoothForm I M ℝ 1 := ⟨mextDeriv (RoughForm.ofFunction I φ),
    mextDeriv_mem_smoothBundleForms (isSmoothForm_ofFunction_iff.mpr hφ).mem_smoothBundleForms⟩
  change (RoughForm.wedge dφF.1 η.1) x ![v x, l x, u x] + φ x • mextDeriv η.1 x ![v x, l x, u x] = _
  rw [← SmoothForm.coe_wedge dφF η, wedge_one_two_apply dφF η x (v x) (l x) (u x),
    hη_zero.1, hη_zero.2.1, hη_zero.2.2, hdη]; simp

omit [FiniteDimensional ℝ E] in
/-- Smoothness at `y₀` of the metric pairing `y ↦ gN y (A y) (B y)` of two smooth-at-`y₀` tangent
sections. -/
theorem contMDiffAt_g_apply' {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (gN : ContMDiffNondegenerateMetric (I := I) (M := N))
    {A B : Π y : N, TangentSpace I y} {y₀ : N}
    (hA : ContMDiffAt I I.tangent ∞ (T% A) y₀) (hB : ContMDiffAt I I.tangent ∞ (T% B) y₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : N ↦ gN y (A y) (B y)) y₀ :=
  (contMDiffAt_totalSpace_iff.mp
    (ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ) (gN.contMDiff y₀) hA hB)).2

omit [FiniteDimensional ℝ E] in
/-- Restrict a pointwise-smooth ambient tangent section `Z` on `W.1` to a smooth section on `W`. -/
def mkOpenSec (W : Opens M) (Z : Π y : M, TangentSpace I y)
    (hZ : ∀ y ∈ W.1, ContMDiffAt I I.tangent ∞ (T% Z) y) : TVec(I, E, W) :=
  ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm (Z y.1), fun y₀ ↦
    contMDiffAt_symm_tangentSpaceOpenEquiv' (fun y ↦ Z y.1)
      ((hZ y₀.1 y₀.2).comp y₀ contMDiff_subtype_val.contMDiffAt)⟩

omit [FiniteDimensional ℝ E] in
/-- Evaluation of `mkOpenSec W Z hZ y` under `tangentSpaceOpenEquiv y` recovers `Z y.1`. -/
theorem mkOpenSec_apply (W : Opens M) (Z : Π y : M, TangentSpace I y)
    (hZ : ∀ y ∈ W.1, ContMDiffAt I I.tangent ∞ (T% Z) y) (y : W) :
    tangentSpaceOpenEquiv (I := I) y (mkOpenSec W Z hZ y) = Z y.1 :=
  ContinuousLinearEquiv.apply_symm_apply _ _

end LocalHelpers
end Papers.arxiv_2603_14046
end
