module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.LinearSlice

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Finite-Codimension $C^1$ Banach Submanifolds and Near-Benchmark Hilbert Uniqueness

General Banach- and Hilbert-space differential-geometry and variational-calculus results without
ambient finite-dimensionality hypotheses, supporting Zhibo Cheng, Yuchao He, Sunan Wang, and
Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville equations:
variational selection and spectral matching* (`arXiv:2609.16481v2`).

Part 1 develops finite-codimension $C^1$ regular level-set submanifolds in an arbitrary real Banach
space $E$: closed-complement splittings for surjective operators $D : E \to F$ onto a
finite-dimensional space $F$, continuous linear equivalence of kernels of any two such operators,
local $C^1$ slice charts flattening $f^{-1}(\tau)$ onto $\ker Df(x_0)$ with exact tangent
characterization, local non-uniqueness when $E$ is infinite-dimensional, global $C^1$ embedded
Banach submanifold structure on $f^{-1}(\tau)$, and the codimension-$1$ hypersurface specialization
($F = \mathbb{R}$).

Part 2 proves the abstract Hilbert-space $C^2$ near-benchmark uniqueness and quadratic expansion:
near a regular benchmark point $c \in H$ of a $C^2$ scalar functional $F : H \to \mathbb{R}$ with
nonzero Riesz gradient $g = \nabla F(c)$, whenever global minimizers of
$\frac{1}{2}\|q - c\|_H^2$ on $\{F = \tau\}$ exist for $\tau$ near $F(c)$, the global minimizer
$q_\tau$ is unique and satisfies
$q_\tau = c + \frac{\tau - F(c)}{\|g\|_H^2} g + O(|\tau - F(c)|^2)$.

## Main declarations

- **Finite-codimension kernel splittings & model independence**:
  `equivKerProdOfSurjective`, `equivKerProdOfSurjective_snd`,
  `equivKerProdOfSurjective_symm_mk_zero`, `finrank_quotient_ker_eq`,
  `exists_continuousLinearEquiv_ker_of_surjective`.
- **Local $C^1$ slice charts & infinite-dimensional non-uniqueness**:
  `exists_sliceChart_preimage_of_surjective`,
  `exists_isManifold_local_preimage_of_surjective`,
  `local_nonunique_of_regular_infiniteDim`.
- **Global $C^1$ Banach submanifolds & hypersurfaces**:
  `exists_isManifold_preimage_regularValue`,
  `surjective_fderiv_real_iff_ne_zero`, `finrank_quotient_ker_real_eq_one`,
  `exists_isManifold_preimage_regularValue_real`,
  `local_nonunique_real_of_fderiv_ne_zero`.
- **Hilbert-space $C^2$ near-benchmark uniqueness & expansion**:
  `exists_unique_global_minimizer_near_of_contDiffAt_two`.

## Source correspondence

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`):
- Section 3 (`\label{thm:manifold}`, lines 1550--1563): `equivKerProdOfSurjective`,
  `finrank_quotient_ker_eq`, `exists_continuousLinearEquiv_ker_of_surjective`,
  `exists_isManifold_preimage_regularValue`, `exists_isManifold_preimage_regularValue_real`.
- Section 3 (`\label{thm:local-nonunique}`, lines
  1612--1641): `exists_sliceChart_preimage_of_surjective`,
  `exists_isManifold_local_preimage_of_surjective`,
  `local_nonunique_of_regular_infiniteDim`, `local_nonunique_real_of_fderiv_ne_zero`.
- Section 6 (`\label{thm:near-global-unique}`, lines 2138--2408):
  `exists_unique_global_minimizer_near_of_contDiffAt_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### 1. Finite-Codimension Closed Complements and Model Independence -/

section FiniteCodimKernel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The quotient by the kernel of a surjective continuous linear map `D : E →L[ℝ] F` has the same
dimension as `F`. -/
theorem finrank_quotient_ker_eq (D : E →L[ℝ] F) (hD : Function.Surjective D) :
    Module.finrank ℝ (E ⧸ D.ker) = Module.finrank ℝ F :=
  (D.toLinearMap.quotKerEquivOfSurjective hD).finrank_eq

variable [FiniteDimensional ℝ F]

/-- A surjective continuous linear map `D : E →L[ℝ] F` from a real Banach space onto a
finite-dimensional space splits `E` continuously as `D.ker × F`. -/
def equivKerProdOfSurjective [CompleteSpace E] (D : E →L[ℝ] F) (hD : Function.Surjective D) :
    E ≃L[ℝ] D.ker × F :=
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let hR := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hD
  let hker : D.ker.ClosedComplemented :=
    D.closedComplemented_ker_of_rightInverse hR.rightInverse hR.rightInverse_rightInverse
  (D.implicitCoordEquiv (LinearMap.range_eq_top.2 hD) hker).trans
    (ContinuousLinearEquiv.prodComm ℝ F D.ker)

/-- The second coordinate of `equivKerProdOfSurjective D hD` is `D`. -/
@[simp]
theorem equivKerProdOfSurjective_snd [CompleteSpace E] (D : E →L[ℝ] F)
    (hD : Function.Surjective D) (x : E) :
    (equivKerProdOfSurjective D hD x).2 = D x := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  simp [equivKerProdOfSurjective]

/-- The inverse of `equivKerProdOfSurjective D hD` restricts to the canonical inclusion on
`D.ker × {0}`. -/
@[simp]
theorem equivKerProdOfSurjective_symm_mk_zero [CompleteSpace E] (D : E →L[ℝ] F)
    (hD : Function.Surjective D) (v : D.ker) :
    (equivKerProdOfSurjective D hD).symm (v, 0) = (v : E) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  simp [equivKerProdOfSurjective]

/-- Helper equivalence identifying the kernels of `D₂|_{ker D₁}` and `D₁|_{ker D₂}`. -/
private def kerRestrictionEquiv (D₁ D₂ : E →L[ℝ] F) :
    (D₂.comp D₁.ker.subtypeL).ker ≃L[ℝ] (D₁.comp D₂.ker.subtypeL).ker where
  toFun x := ⟨⟨x.1.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)⟩,
    LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.1.2)⟩
  invFun y := ⟨⟨y.1.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 y.2)⟩,
    LinearMap.mem_ker.2 (LinearMap.mem_ker.1 y.1.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- For any two surjective continuous linear maps `D₁, D₂ : E →L[ℝ] F` onto a finite-dimensional
real normed space `F`, their kernels are continuously linearly equivalent. -/
theorem exists_continuousLinearEquiv_ker_of_surjective {D₁ D₂ : E →L[ℝ] F}
    (hD₁ : Function.Surjective D₁) (hD₂ : Function.Surjective D₂) :
    Nonempty (D₁.ker ≃L[ℝ] D₂.ker) := by
  let K₁ : Submodule ℝ E := D₁.ker
  let K₂ : Submodule ℝ E := D₂.ker
  let M : Submodule ℝ E := K₁ ⊓ K₂
  have hker_prod : (D₁.prod D₂).ker = M := by
    ext x
    simp [M, K₁, K₂]
  have hQ_fd : FiniteDimensional ℝ (E ⧸ M) := by
    rw [← hker_prod]
    exact (D₁.prod D₂).toLinearMap.quotKerEquivRange.symm.finiteDimensional
  let q₁ : (E ⧸ M) →ₗ[ℝ] F := M.liftQ D₁.toLinearMap inf_le_left
  let q₂ : (E ⧸ M) →ₗ[ℝ] F := M.liftQ D₂.toLinearMap inf_le_right
  have hq₁_surj : Function.Surjective q₁ := fun y ↦ by
    obtain ⟨x, rfl⟩ := hD₁ y
    exact ⟨M.mkQ x, rfl⟩
  have hq₂_surj : Function.Surjective q₂ := fun y ↦ by
    obtain ⟨x, rfl⟩ := hD₂ y
    exact ⟨M.mkQ x, rfl⟩
  have hdim_q₁ : Module.finrank ℝ (LinearMap.ker q₁) + Module.finrank ℝ F =
      Module.finrank ℝ (E ⧸ M) := by
    have h := LinearMap.finrank_range_add_finrank_ker q₁
    rw [LinearMap.range_eq_top.2 hq₁_surj, finrank_top, add_comm] at h
    exact h
  have hdim_q₂ : Module.finrank ℝ (LinearMap.ker q₂) + Module.finrank ℝ F =
      Module.finrank ℝ (E ⧸ M) := by
    have h := LinearMap.finrank_range_add_finrank_ker q₂
    rw [LinearMap.range_eq_top.2 hq₂_surj, finrank_top, add_comm] at h
    exact h
  have hdim_eq : Module.finrank ℝ (LinearMap.ker q₁) = Module.finrank ℝ (LinearMap.ker q₂) :=
    Nat.add_right_cancel (hdim_q₁.trans hdim_q₂.symm)
  let φ₁ : K₁ →L[ℝ] F := D₂.comp K₁.subtypeL
  let φ₂ : K₂ →L[ℝ] F := D₁.comp K₂.subtypeL
  obtain ⟨U₁, hU₁⟩ := φ₁.ker_closedComplemented_of_finiteDimensional_range.exists_isTopCompl
  obtain ⟨U₂, hU₂⟩ := φ₂.ker_closedComplemented_of_finiteDimensional_range.exists_isTopCompl
  let ψ₁ : K₁ →ₗ[ℝ] LinearMap.ker q₁ :=
    { toFun := fun x ↦ ⟨M.mkQ x.1, by simp [q₁, LinearMap.mem_ker.1 x.2]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hψ₁_surj : Function.Surjective ψ₁ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M y
    exact ⟨⟨x, LinearMap.mem_ker.2 (by simpa [q₁] using LinearMap.mem_ker.1 hy)⟩, rfl⟩
  have hψ₁_ker : LinearMap.ker ψ₁ = φ₁.ker := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    simp [ψ₁, M, K₁, K₂, φ₁, x.2]
  let eU₁ : U₁ ≃ₗ[ℝ] LinearMap.ker q₁ :=
    (φ₁.ker.quotientEquivOfIsCompl U₁ hU₁.isCompl).symm.trans
      ((Submodule.quotEquivOfEq _ _ hψ₁_ker.symm).trans (ψ₁.quotKerEquivOfSurjective hψ₁_surj))
  let ψ₂ : K₂ →ₗ[ℝ] LinearMap.ker q₂ :=
    { toFun := fun x ↦ ⟨M.mkQ x.1, by simp [q₂, LinearMap.mem_ker.1 x.2]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hψ₂_surj : Function.Surjective ψ₂ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M y
    exact ⟨⟨x, LinearMap.mem_ker.2 (by simpa [q₂] using LinearMap.mem_ker.1 hy)⟩, rfl⟩
  have hψ₂_ker : LinearMap.ker ψ₂ = φ₂.ker := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    simp [ψ₂, M, K₁, K₂, φ₂, x.2]
  let eU₂ : U₂ ≃ₗ[ℝ] LinearMap.ker q₂ :=
    (φ₂.ker.quotientEquivOfIsCompl U₂ hU₂.isCompl).symm.trans
      ((Submodule.quotEquivOfEq _ _ hψ₂_ker.symm).trans (ψ₂.quotKerEquivOfSurjective hψ₂_surj))
  have : FiniteDimensional ℝ U₁ := eU₁.symm.finiteDimensional
  have : FiniteDimensional ℝ U₂ := eU₂.symm.finiteDimensional
  let eU : U₁ ≃L[ℝ] U₂ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [eU₁.finrank_eq, eU₂.finrank_eq, hdim_eq])
  exact ⟨((Submodule.prodEquivOfIsTopCompl _ _ hU₁).symm.trans
    ((kerRestrictionEquiv D₁ D₂).prodCongr eU)).trans
      (Submodule.prodEquivOfIsTopCompl _ _ hU₂)⟩

end FiniteCodimKernel

/-! ### 2. Local `C¹` Slice Charts and Infinite-Dimensional Non-Uniqueness -/

section LocalSliceChart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Local `C¹` slice chart at a regular point.** If `f : E → F` is `C¹` at `x₀`, `f x₀ = τ`,
and `fderiv ℝ f x₀` is surjective onto the finite-dimensional space `F`, then there is a `C¹`
diffeomorphism `e` of an open neighborhood of `x₀` onto an open neighborhood of `(0, 0)` in
`(fderiv ℝ f x₀).ker × F` flattening `f ⁻¹' {τ}` onto `(fderiv ℝ f x₀).ker × {0}` whose inverse
slice curves have velocity `v` at `0` for every `v ∈ (fderiv ℝ f x₀).ker`. -/
theorem exists_sliceChart_preimage_of_surjective {f : E → F} {x₀ : E} {τ : F}
    (hf : ContDiffAt ℝ 1 f x₀) (hx₀ : f x₀ = τ)
    (hsurj : Function.Surjective (fderiv ℝ f x₀)) :
    ∃ e : OpenPartialHomeomorph E ((fderiv ℝ f x₀).ker × F),
      x₀ ∈ e.source ∧
      e x₀ = (0, 0) ∧
      ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target ∧
      TauCeti.IsSliceChart e
        ((Set.univ : Set (fderiv ℝ f x₀).ker) ×ˢ ({0} : Set F))
        (f ⁻¹' {τ}) ∧
      ∀ v : (fderiv ℝ f x₀).ker,
        HasDerivAt (fun t : ℝ ↦ e.symm (t • v, 0)) (v : E) 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let D : E →L[ℝ] F := fderiv ℝ f x₀
  let g : E → F := fun x ↦ f x - τ
  have hgs : HasStrictFDerivAt g D x₀ :=
    (hf.hasStrictFDerivAt_fderiv one_ne_zero).sub_const τ
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker : D.ker.ClosedComplemented := D.ker_closedComplemented_of_finiteDimensional_range
  have : CompleteSpace D.ker := hker.isClosed.completeSpace_coe
  obtain ⟨U, hU_cd, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.1 (hf.eventually (by simp))
  let W : Set E := U ∩ hgs.implicitCoordSource hD hker
  have hW_open : IsOpen W := hU_open.inter (hgs.isOpen_implicitCoordSource hD hker)
  have hx₀W : x₀ ∈ W := ⟨hU_mem, hgs.mem_implicitCoordSource hD hker⟩
  let Φ := hgs.implicitToOpenPartialHomeomorphOfComplemented g D hD hker
  let swap : (F × D.ker) ≃L[ℝ] (D.ker × F) := ContinuousLinearEquiv.prodComm ℝ F D.ker
  let e : OpenPartialHomeomorph E (D.ker × F) :=
    (Φ.restrOpen W hW_open).transHomeomorph swap.toHomeomorph
  have hx₀_Φ : x₀ ∈ Φ.source :=
    hgs.mem_implicitToOpenPartialHomeomorphOfComplemented_source hD hker
  have hΦ_x₀ : Φ x₀ = (0, 0) := by
    rw [hgs.implicitToOpenPartialHomeomorphOfComplemented_self hD hker]
    simp [g, hx₀]
  have he_cd : ContDiffOn ℝ 1 e e.source := fun z hz ↦
    (swap.contDiff.contDiffAt.comp z
      (hgs.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented
        ((hU_cd z hz.2.1).sub contDiffAt_const) hD hker)).contDiffWithinAt
  have he_symm_cd : ContDiffOn ℝ 1 e.symm e.target := fun w ⟨hwt, hwW⟩ ↦
    ((hgs.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem hD hker hwt hwW.2
      ((hU_cd _ hwW.1).sub contDiffAt_const)).comp w swap.symm.contDiff.contDiffAt).contDiffWithinAt
  have he_slice : TauCeti.IsSliceChart e
      ((Set.univ : Set D.ker) ×ˢ ({0} : Set F)) (f ⁻¹' {τ}) := by
    refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
    have hfst : (Φ z).1 = f z - τ :=
      hgs.implicitToOpenPartialHomeomorphOfComplemented_fst hD hker z
    simp only [e, OpenPartialHomeomorph.transHomeomorph_apply,
      OpenPartialHomeomorph.coe_restrOpen, ContinuousLinearEquiv.coe_toHomeomorph,
      Function.comp_apply, swap, ContinuousLinearEquiv.prodComm_apply, Prod.snd_swap,
      mem_preimage, mem_singleton_iff, mem_prod, mem_univ, true_and]
    rw [hfst, sub_eq_zero]
  have hderiv : ∀ v : D.ker, HasDerivAt (fun t : ℝ ↦ e.symm (t • v, 0)) (v : E) 0 := by
    intro v
    let J : E ≃L[ℝ] F × D.ker := D.implicitCoordEquiv hD hker
    have hΦ_fderiv : HasFDerivAt Φ (J : E →L[ℝ] F × D.ker) x₀ :=
      (hgs.hasStrictFDerivAt_implicitCoord hD hker).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall (hgs.implicitToOpenPartialHomeomorphOfComplemented_apply hD hker))
    have hΦ_target : (0, (0 : D.ker)) ∈ Φ.target := by
      simpa [hΦ_x₀] using Φ.map_source hx₀_Φ
    have hΦ_symm_zero : Φ.symm (0, (0 : D.ker)) = x₀ := by
      simpa [Φ, g, hx₀] using hgs.implicitToOpenPartialHomeomorphOfComplemented_symm_self hD hker
    have hΦ_symm_fderiv : HasFDerivAt Φ.symm (J.symm : F × D.ker →L[ℝ] E) (0, (0 : D.ker)) := by
      have h := Φ.hasFDerivAt_symm (f' := J) hΦ_target
      rw [hΦ_symm_zero] at h
      exact h hΦ_fderiv
    have he_symm_fderiv :
        HasFDerivAt (fun w : D.ker × F ↦ e.symm w)
          ((J.symm : F × D.ker →L[ℝ] E).comp (swap.symm : D.ker × F →L[ℝ] F × D.ker))
          ((0 : ℝ) • v, (0 : F)) := by
      have hcomp := hΦ_symm_fderiv.comp ((0 : D.ker), (0 : F)) swap.symm.hasFDerivAt
      have heq : (fun w : D.ker × F ↦ e.symm w) = (fun w : D.ker × F ↦ Φ.symm (swap.symm w)) :=
        rfl
      rw [heq, zero_smul]
      exact hcomp
    have hcurve : HasDerivAt (fun t : ℝ ↦ (t • v, (0 : F))) (v, (0 : F)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at h1
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : F))
    have hcomp := he_symm_fderiv.comp_hasDerivAt (0 : ℝ) hcurve
    refine hcomp.congr_deriv ?_
    simp [J, swap]
  exact ⟨e, ⟨hx₀_Φ, hx₀W⟩, by simp [e, hΦ_x₀, swap], he_cd, he_symm_cd, he_slice, hderiv⟩

/-- Near any regular point `x₀ ∈ f ⁻¹' {τ}` where `f` is `C¹`, there is an open neighborhood `U` of
`x₀` such that `U ∩ f ⁻¹' {τ}` is a `C¹` embedded Banach submanifold of `E` modelled on
`(fderiv ℝ f x₀).ker`. -/
theorem exists_isManifold_local_preimage_of_surjective {f : E → F} {x₀ : E} {τ : F}
    (hf : ContDiffAt ℝ 1 f x₀) (hx₀ : f x₀ = τ)
    (hsurj : Function.Surjective (fderiv ℝ f x₀)) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
      ∃ C : ChartedSpace (fderiv ℝ f x₀).ker (U ∩ f ⁻¹' {τ} : Set E),
        let := C
        IsManifold 𝓘(ℝ, (fderiv ℝ f x₀).ker) 1 (U ∩ f ⁻¹' {τ} : Set E) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, (fderiv ℝ f x₀).ker) 𝓘(ℝ, E) 1
          (Subtype.val : (U ∩ f ⁻¹' {τ} : Set E) → E) := by
  obtain ⟨e, hx₀_e, _, he_cd, he_symm_cd, he_slice, _⟩ :=
    exists_sliceChart_preimage_of_surjective hf hx₀ hsurj
  let K := (fderiv ℝ f x₀).ker
  let s : Set E := e.source ∩ f ⁻¹' {τ}
  have he_slice_s : TauCeti.IsSliceChart e ((Set.univ : Set K) ×ˢ ({0} : Set F)) s :=
    TauCeti.isSliceChart_iff.2 fun z hz ↦ by simpa [s, hz] using he_slice.mem_iff hz
  let A : s → (K × F) ≃L[ℝ] E :=
    fun _ ↦ (equivKerProdOfSurjective (fderiv ℝ f x₀) hsurj).symm
  have hcover : ∀ x : s, (x : E) ∈ e.source := fun x ↦ x.2.1
  have hs_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, K × F) 1 e e.source :=
    contMDiffOn_iff_contDiffOn.2 he_cd
  have hi_on : ContMDiffOn 𝓘(ℝ, K × F) 𝓘(ℝ, E) 1 e.symm e.target :=
    contMDiffOn_iff_contDiffOn.2 he_symm_cd
  refine ⟨e.source, e.open_source, hx₀_e,
    TauCeti.linearSliceChartedSpace (fun _ : s ↦ e) (fun _ ↦ he_slice_s) hcover, ?_, ?_⟩
  · exact TauCeti.isManifold_linearSliceChartedSpace (fun _ : s ↦ e) (fun _ ↦ he_slice_s)
      (fun _ z hz ↦ hs_on.contMDiffAt (e.open_source.mem_nhds hz))
      (fun _ z hz ↦ hi_on.contMDiffAt (e.open_target.mem_nhds hz)) hcover
  · exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace
      (fun _ : s ↦ e) (fun _ ↦ he_slice_s) A (fun _ ↦ hs_on) (fun _ ↦ hi_on) hcover

/-- **Local non-uniqueness at a regular point in an infinite-dimensional Banach space.**
If `E` is infinite-dimensional and `x₀ ∈ f ⁻¹' {τ}` is a regular point of a locally `C¹` map
`f : E → F` into a finite-dimensional space `F`, then:
1. the tangent kernel `(fderiv ℝ f x₀).ker` is infinite-dimensional;
2. every neighborhood `U ∈ 𝓝 x₀` meets `f ⁻¹' {τ}` in infinitely many points;
3. for any fixed direction `c₀ : E`, there exists `v ∈ (fderiv ℝ f x₀).ker` outside
   `Submodule.span ℝ {c₀}`. -/
theorem local_nonunique_of_regular_infiniteDim {f : E → F} {x₀ : E} {τ : F}
    (hinf : ¬ FiniteDimensional ℝ E) (hf : ContDiffAt ℝ 1 f x₀) (hx₀ : f x₀ = τ)
    (hsurj : Function.Surjective (fderiv ℝ f x₀)) :
    ¬ FiniteDimensional ℝ (fderiv ℝ f x₀).ker ∧
    (∀ U ∈ 𝓝 x₀, (U ∩ f ⁻¹' {τ}).Infinite) ∧
    (∀ c₀ : E, ∃ v ∈ (fderiv ℝ f x₀).ker, v ∉ Submodule.span ℝ {c₀}) := by
  let K := (fderiv ℝ f x₀).ker
  have hK_inf : ¬ FiniteDimensional ℝ K := fun hK_fd ↦ by
    have : FiniteDimensional ℝ (K × F) := inferInstance
    exact hinf (equivKerProdOfSurjective (fderiv ℝ f x₀) hsurj).symm.toLinearEquiv.finiteDimensional
  refine ⟨hK_inf, ?_, ?_⟩
  · intro U hU
    obtain ⟨e, hx₀_e, he_x₀, _, _, he_slice, _⟩ :=
      exists_sliceChart_preimage_of_surjective hf hx₀ hsurj
    have hK_nontriv : ∃ v : K, v ≠ 0 := by
      by_contra h
      push Not at h
      have : Subsingleton K := ⟨fun a b ↦ by rw [h a, h b]⟩
      exact hK_inf inferInstance
    obtain ⟨v, hv⟩ := hK_nontriv
    let γ : ℝ → K × F := fun t ↦ (t • v, (0 : F))
    have hγ_cont : Continuous γ := (continuous_id.smul continuous_const).prodMk continuous_const
    have h0_target : γ 0 ∈ e.target := by
      simpa [γ, zero_smul, he_x₀] using e.map_source hx₀_e
    have hsymm_0 : e.symm (γ 0) = x₀ := by
      simp [γ, zero_smul, ← he_x₀, e.left_inv hx₀_e]
    have hmem_target : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ e.target :=
      hγ_cont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0_target)
    have hmem_U : ∀ᶠ t : ℝ in 𝓝 0, e.symm (γ t) ∈ U :=
      ((e.continuousAt_symm h0_target).comp hγ_cont.continuousAt).preimage_mem_nhds
        (by simpa [hsymm_0] using hU)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hmem_target.and hmem_U)
    have hinj : Set.InjOn (fun t : ℝ ↦ e.symm (γ t)) (Metric.ball (0 : ℝ) δ) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have h1 : γ t₁ = γ t₂ := by
        have := congrArg e hEq
        rwa [e.right_inv (hδ ht₁).1, e.right_inv (hδ ht₂).1] at this
      exact smul_left_injective ℝ hv (congrArg Prod.fst h1)
    have hsub : (fun t : ℝ ↦ e.symm (γ t)) '' Metric.ball (0 : ℝ) δ ⊆ U ∩ f ⁻¹' {τ} := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hδ ht).2, he_slice.symm_mk_zero_mem (hδ ht).1⟩
    have hball_inf : (Metric.ball (0 : ℝ) δ).Infinite := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact Set.Ioo_infinite (neg_lt_self hδ_pos)
    exact (hball_inf.image hinj).mono hsub
  · intro c₀
    by_contra h
    push Not at h
    have hle : K ≤ Submodule.span ℝ ({c₀} : Set E) := fun v hv ↦ h v hv
    have : FiniteDimensional ℝ (Submodule.span ℝ ({c₀} : Set E)) :=
      Module.Finite.of_fg (Submodule.fg_span_singleton c₀)
    exact hK_inf (FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle))

end LocalSliceChart

/-! ### 3. Global `C¹` Finite-Codimension Banach Submanifolds and Hypersurfaces -/

section GlobalSubmanifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Global `C¹` finite-codimension Banach submanifold theorem.** If `f : E → F` into a
finite-dimensional space `F` is locally `C¹` with surjective derivative at every point of the
level set `f ⁻¹' {τ}`, and `x₀ ∈ f ⁻¹' {τ}`, then `f ⁻¹' {τ}` carries a `C¹` manifold structure
modelled on `K₀ = (fderiv ℝ f x₀).ker` (of codimension `finrank ℝ F`) for which the inclusion into
`E` is a `C¹` smooth embedding. -/
theorem exists_isManifold_preimage_regularValue {f : E → F} {τ : F} {x₀ : E}
    (hx₀ : x₀ ∈ f ⁻¹' {τ})
    (hreg : ∀ x ∈ f ⁻¹' {τ}, ContDiffAt ℝ 1 f x ∧ Function.Surjective (fderiv ℝ f x)) :
    ∃ C : ChartedSpace (fderiv ℝ f x₀).ker (f ⁻¹' {τ} : Set E),
      let := C
      IsManifold 𝓘(ℝ, (fderiv ℝ f x₀).ker) 1 (f ⁻¹' {τ} : Set E) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, (fderiv ℝ f x₀).ker) 𝓘(ℝ, E) 1
        (Subtype.val : (f ⁻¹' {τ} : Set E) → E) := by
  classical
  let s : Set E := f ⁻¹' {τ}
  let K₀ := (fderiv ℝ f x₀).ker
  have hx₀_surj : Function.Surjective (fderiv ℝ f x₀) := (hreg x₀ hx₀).2
  have hpoint : ∀ x : s,
      ∃ e : OpenPartialHomeomorph E (K₀ × F),
        (x : E) ∈ e.source ∧
        ContDiffOn ℝ 1 e e.source ∧
        ContDiffOn ℝ 1 e.symm e.target ∧
        TauCeti.IsSliceChart e ((Set.univ : Set K₀) ×ˢ ({0} : Set F)) s := by
    intro x
    obtain ⟨hcd, hsurj⟩ := hreg x.1 x.2
    obtain ⟨ex, hx_src, _, hex_cd, hex_symm, hex_slice, _⟩ :=
      exists_sliceChart_preimage_of_surjective hcd x.2 hsurj
    obtain ⟨Lx⟩ := exists_continuousLinearEquiv_ker_of_surjective hsurj hx₀_surj
    let Ψ : ((fderiv ℝ f x.1).ker × F) ≃L[ℝ] (K₀ × F) :=
      Lx.prodCongr (ContinuousLinearEquiv.refl ℝ F)
    let e : OpenPartialHomeomorph E (K₀ × F) := ex.transHomeomorph Ψ.toHomeomorph
    refine ⟨e, hx_src, Ψ.contDiff.comp_contDiffOn hex_cd, ?_, ?_⟩
    · intro w hw
      have hw' : Ψ.symm w ∈ ex.target := hw
      exact ((hex_symm.contDiffAt (ex.open_target.mem_nhds hw')).comp w
        Ψ.symm.contDiff.contDiffAt).contDiffWithinAt
    · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
      simpa [e, Ψ, s, mem_prod, mem_univ, mem_singleton_iff] using hex_slice.mem_iff hz
  choose e hcover he_cd he_symm he_slice using hpoint
  let A : s → (K₀ × F) ≃L[ℝ] E :=
    fun _ ↦ (equivKerProdOfSurjective (fderiv ℝ f x₀) hx₀_surj).symm
  have hs_on : ∀ x : s, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, K₀ × F) 1 (e x) (e x).source :=
    fun x ↦ contMDiffOn_iff_contDiffOn.2 (he_cd x)
  have hi_on : ∀ x : s, ContMDiffOn 𝓘(ℝ, K₀ × F) 𝓘(ℝ, E) 1 (e x).symm (e x).target :=
    fun x ↦ contMDiffOn_iff_contDiffOn.2 (he_symm x)
  refine ⟨TauCeti.linearSliceChartedSpace e he_slice hcover, ?_, ?_⟩
  · exact TauCeti.isManifold_linearSliceChartedSpace e he_slice
      (fun x z hz ↦ (hs_on x).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi_on x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover
  · exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace
      e he_slice A hs_on hi_on hcover

omit [CompleteSpace E] in
/-- A real-valued Fréchet derivative `fderiv ℝ f x : E →L[ℝ] ℝ` is surjective if and only if it is
nonzero. -/
theorem surjective_fderiv_real_iff_ne_zero {f : E → ℝ} {x : E} :
    Function.Surjective (fderiv ℝ f x) ↔ fderiv ℝ f x ≠ 0 :=
  (LinearMap.surjective_iff_ne_zero (f := (fderiv ℝ f x).toLinearMap)).trans
    (not_congr (ContinuousLinearMap.coe_inj (f := fderiv ℝ f x) (g := 0)))

omit [CompleteSpace E] in
/-- The kernel of a nonzero continuous linear functional `D : E →L[ℝ] ℝ` has codimension `1`. -/
theorem finrank_quotient_ker_real_eq_one (D : E →L[ℝ] ℝ) (hD : D ≠ 0) :
    Module.finrank ℝ (E ⧸ D.ker) = 1 := by
  have hsurj : Function.Surjective D :=
    (LinearMap.surjective_iff_ne_zero (f := D.toLinearMap)).2
      (fun h ↦ hD ((ContinuousLinearMap.coe_inj (f := D) (g := 0)).1 h))
  rw [finrank_quotient_ker_eq D hsurj, Module.finrank_self]

/-- **Hypersurface specialization (`F = ℝ`, codimension `1`).** If `f : E → ℝ` is `C¹` with nonzero
Fréchet derivative at every point of `f ⁻¹' {τ}`, and `x₀ ∈ f ⁻¹' {τ}`, then `f ⁻¹' {τ}` is a
codimension-`1` `C¹` embedded Banach submanifold of `E` modelled on `(fderiv ℝ f x₀).ker`. -/
theorem exists_isManifold_preimage_regularValue_real {f : E → ℝ} {τ : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ f ⁻¹' {τ})
    (hreg : ∀ x ∈ f ⁻¹' {τ}, ContDiffAt ℝ 1 f x ∧ fderiv ℝ f x ≠ 0) :
    Module.finrank ℝ (E ⧸ (fderiv ℝ f x₀).ker) = 1 ∧
    ∃ C : ChartedSpace (fderiv ℝ f x₀).ker (f ⁻¹' {τ} : Set E),
      let := C
      IsManifold 𝓘(ℝ, (fderiv ℝ f x₀).ker) 1 (f ⁻¹' {τ} : Set E) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, (fderiv ℝ f x₀).ker) 𝓘(ℝ, E) 1
        (Subtype.val : (f ⁻¹' {τ} : Set E) → E) :=
  ⟨finrank_quotient_ker_real_eq_one (fderiv ℝ f x₀) (hreg x₀ hx₀).2,
    exists_isManifold_preimage_regularValue hx₀
      fun x hx ↦ ⟨(hreg x hx).1, surjective_fderiv_real_iff_ne_zero.2 (hreg x hx).2⟩⟩

/-- **Local hypersurface and non-uniqueness specialization (`F = ℝ`).** At any point `x₀` of an
infinite-dimensional real Banach space `E` where `f : E → ℝ` is `C¹` with `fderiv ℝ f x₀ ≠ 0`,
the level set `f ⁻¹' {f x₀}` is locally an infinite-dimensional codimension-`1` `C¹` embedded
hypersurface near `x₀`. -/
theorem local_nonunique_real_of_fderiv_ne_zero {f : E → ℝ} {x₀ : E}
    (hinf : ¬ FiniteDimensional ℝ E) (hf : ContDiffAt ℝ 1 f x₀) (hD : fderiv ℝ f x₀ ≠ 0) :
    Module.finrank ℝ (E ⧸ (fderiv ℝ f x₀).ker) = 1 ∧
    ¬ FiniteDimensional ℝ (fderiv ℝ f x₀).ker ∧
    (∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
      ∃ C : ChartedSpace (fderiv ℝ f x₀).ker (U ∩ f ⁻¹' {f x₀} : Set E),
        let := C
        IsManifold 𝓘(ℝ, (fderiv ℝ f x₀).ker) 1 (U ∩ f ⁻¹' {f x₀} : Set E) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, (fderiv ℝ f x₀).ker) 𝓘(ℝ, E) 1
          (Subtype.val : (U ∩ f ⁻¹' {f x₀} : Set E) → E)) ∧
    (∀ U ∈ 𝓝 x₀, (U ∩ f ⁻¹' {f x₀}).Infinite) := by
  have hsurj : Function.Surjective (fderiv ℝ f x₀) := surjective_fderiv_real_iff_ne_zero.2 hD
  have hnonuniq := local_nonunique_of_regular_infiniteDim hinf hf rfl hsurj
  exact ⟨finrank_quotient_ker_real_eq_one (fderiv ℝ f x₀) hD, hnonuniq.1,
    exists_isManifold_local_preimage_of_surjective hf rfl hsurj, hnonuniq.2.1⟩

end GlobalSubmanifold

/-! ### 4. Hilbert-Space `C²` Near-Benchmark Uniqueness and Quadratic Expansion -/

section HilbertNearBenchmark

section OrthogonalHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sub_inner_smul_mem_orthogonal {e : H} (he : ‖e‖ = 1) (x : H) :
    x - ⟪e, x⟫ • e ∈ (Submodule.span ℝ ({e} : Set H))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [Submodule.mem_span_singleton] at hu
  obtain ⟨a, rfl⟩ := hu
  rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

private lemma norm_sq_add_smul_of_mem_orthogonal {e : H} (he : ‖e‖ = 1)
    {v : H} (hv : v ∈ (Submodule.span ℝ ({e} : Set H))ᗮ) (s : ℝ) :
    ‖v + s • e‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 := by
  have hve : ⟪v, e⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hv e (Submodule.subset_span (Set.mem_singleton e))
  rw [norm_add_sq_real, real_inner_smul_right, hve, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]

end OrthogonalHelpers

/-- A real-valued `C²` function `σ : ℝ → ℝ` at `t₀` with `σ t₀ = 0` and `deriv σ t₀ = 0` satisfies
`|σ t| ≤ C * |t - t₀| ^ 2` near `t₀`. -/
private lemma eventually_abs_le_mul_sq_of_contDiffAt_two {σ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContDiffAt ℝ 2 σ t₀) (h0 : σ t₀ = 0) (h1 : deriv σ t₀ = 0) :
    ∃ C ≥ 0, ∀ᶠ t : ℝ in 𝓝 t₀, |σ t| ≤ C * |t - t₀| ^ 2 := by
  have hσ'_diff : DifferentiableAt ℝ (deriv σ) t₀ := by
    have hf : DifferentiableAt ℝ (fderiv ℝ σ) t₀ :=
      (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : (fun t : ℝ ↦ fderiv ℝ σ t 1) = deriv σ := funext fun t ↦ fderiv_apply_one_eq_deriv
    rw [← heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t₀ hf
  have hbigO := hσ'_diff.isBigO_sub
  simp only [h1, sub_zero] at hbigO
  obtain ⟨C, hC_ev⟩ := hbigO.bound
  have hdiff_ev : ∀ᶠ t : ℝ in 𝓝 t₀, DifferentiableAt ℝ σ t :=
    (hσ.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hC_ev.and hdiff_ev)
  refine ⟨max C 0, le_max_right _ _, Metric.eventually_nhds_iff.2 ⟨δ, hδ_pos, fun t ht ↦ ?_⟩⟩
  let r : ℝ := |t - t₀|
  have hball_sub : Metric.closedBall t₀ r ⊆ Metric.ball t₀ δ := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Metric.mem_closedBall, Real.dist_eq] at hu
    rw [Real.dist_eq] at ht
    exact lt_of_le_of_lt hu ht
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall t₀ r)
    (C := max C 0 * r) (fun u hu ↦ (hδ (hball_sub hu)).2)
    (fun u hu ↦ by
      have hcu := (hδ (hball_sub hu)).1
      rw [Real.norm_eq_abs] at hcu ⊢
      rw [Metric.mem_closedBall, Real.dist_eq] at hu
      calc |deriv σ u| ≤ C * |u - t₀| := hcu
        _ ≤ max C 0 * |u - t₀| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max C 0 * r := mul_le_mul_of_nonneg_left hu (le_max_right _ _))
    (convex_closedBall t₀ r) (Metric.mem_closedBall_self (abs_nonneg _))
    (by rw [Metric.mem_closedBall, Real.dist_eq])
  simpa [h0, Real.norm_eq_abs, r, sq, mul_assoc] using hmvt

/-- Strong monotonicity and quadratic lower bound along a segment in `ball 0 r₀` when the partial
derivative of the `H₀`-gradient `G_v` stays within `1 / 2` of the identity. -/
private lemma strong_convexity_from_grad_deriv {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {Φ : H₀ × ℝ → ℝ} {G_v : H₀ × ℝ → H₀} {r₀ : ℝ} {v₁ v₂ : H₀} {τ : ℝ}
    (hv₁ : v₁ ∈ Metric.ball (0 : H₀) r₀) (hv₂ : v₂ ∈ Metric.ball (0 : H₀) r₀)
    (hΦ_deriv : ∀ v ∈ Metric.ball (0 : H₀) r₀,
      HasFDerivAt (fun w ↦ Φ (w, τ)) (InnerProductSpace.toDual ℝ H₀ (G_v (v, τ))) v)
    (hG_diff : ∀ v ∈ Metric.ball (0 : H₀) r₀, DifferentiableAt ℝ G_v (v, τ))
    (hA_bound : ∀ v ∈ Metric.ball (0 : H₀) r₀,
      ‖(fderiv ℝ G_v (v, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) -
        ContinuousLinearMap.id ℝ H₀‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) * ‖v₂ - v₁‖ ^ 2 ≤ ⟪G_v (v₂, τ) - G_v (v₁, τ), v₂ - v₁⟫ ∧
    (G_v (v₁, τ) = 0 → Φ (v₁, τ) + (1 / 4 : ℝ) * ‖v₂ - v₁‖ ^ 2 ≤ Φ (v₂, τ)) := by
  let h : H₀ := v₂ - v₁
  let γ : ℝ → H₀ := fun t ↦ v₁ + t • h
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : H₀) r₀ := fun t ht ↦ by
    have hconv : (1 - t) • v₁ + t • v₂ ∈ Metric.ball (0 : H₀) r₀ :=
      (convex_ball (0 : H₀) r₀) hv₁ hv₂ (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hEq : γ t = (1 - t) • v₁ + t • v₂ := by
      simp only [γ, h, sub_smul, smul_sub, one_smul]; abel
    rwa [hEq]
  let φ : ℝ → ℝ := fun t ↦ Φ (γ t, τ)
  let f₁ : ℝ → ℝ := fun t ↦ ⟪G_v (γ t, τ), h⟫
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ h t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add v₁
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (f₁ t) t := fun t ht ↦
    (hΦ_deriv (γ t) (hγ_ball t ht)).comp_hasDerivAt t (hγ_deriv t)
  have hf₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f₁
        ⟪(fderiv ℝ G_v (γ t, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) h, h⟫ t := by
    intro t ht
    have hGγ : HasDerivAt (fun s : ℝ ↦ G_v (γ s, τ))
        ((fderiv ℝ G_v (γ t, τ)) (h, (0 : ℝ))) t :=
      (hG_diff (γ t) (hγ_ball t ht)).hasFDerivAt.comp_hasDerivAt t
        ((hγ_deriv t).prodMk (hasDerivAt_const t τ))
    have hinner := (InnerProductSpace.toDual ℝ H₀ h).hasFDerivAt.comp_hasDerivAt t hGγ
    convert hinner using 1
    · funext s; simp [f₁, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    · simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hf₁_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * ‖h‖ ^ 2 ≤
        ⟪(fderiv ℝ G_v (γ t, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) h, h⟫ := by
    intro t ht
    let A := (fderiv ℝ G_v (γ t, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ)
    have hA : ‖A - ContinuousLinearMap.id ℝ H₀‖ ≤ 1 / 2 := hA_bound (γ t) (hγ_ball t ht)
    have hdecomp : ⟪A h, h⟫ = ‖h‖ ^ 2 + ⟪(A - ContinuousLinearMap.id ℝ H₀) h, h⟫ := by
      rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hcs : |⟪(A - ContinuousLinearMap.id ℝ H₀) h, h⟫| ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      calc |⟪(A - ContinuousLinearMap.id ℝ H₀) h, h⟫|
          ≤ ‖(A - ContinuousLinearMap.id ℝ H₀) h‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A - ContinuousLinearMap.id ℝ H₀‖ * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
        _ ≤ ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg h))
              (norm_nonneg h)
        _ = (1 / 2 : ℝ) * ‖h‖ ^ 2 := by ring
    linarith [(abs_le.1 hcs).1]
  let ψ : ℝ → ℝ := fun t ↦ f₁ t - (1 / 2 : ℝ) * ‖h‖ ^ 2 * t
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (⟪(fderiv ℝ G_v (γ t, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) h, h⟫ -
          (1 / 2 : ℝ) * ‖h‖ ^ 2) t := fun t ht ↦
    (hf₁_deriv t ht).sub (by simpa using (hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * ‖h‖ ^ 2))
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hψ_deriv t (interior_subset ht)).deriv]
        linarith [hf₁_lb t (interior_subset ht)])
  have hψ_01 : ψ 0 ≤ ψ 1 := hψ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hgrad_lb : (1 / 2 : ℝ) * ‖v₂ - v₁‖ ^ 2 ≤ ⟪G_v (v₂, τ) - G_v (v₁, τ), v₂ - v₁⟫ := by
    have hγ0 : γ 0 = v₁ := by simp [γ]
    have hγ1 : γ 1 = v₂ := by simp [γ, h]
    simp only [ψ, f₁, hγ0, hγ1, mul_zero, sub_zero, mul_one] at hψ_01
    rw [inner_sub_left]; linarith
  refine ⟨hgrad_lb, fun hcrit ↦ ?_⟩
  have hf₁_0 : f₁ 0 = 0 := by simp [f₁, γ, hcrit]
  have hf₁_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) * ‖h‖ ^ 2 * t ≤ f₁ t := fun t ht ↦ by
    have hle := hψ_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [ψ, hf₁_0, mul_zero, sub_zero] at hle
    linarith
  let χ : ℝ → ℝ := fun t ↦ φ t - (1 / 4 : ℝ) * ‖h‖ ^ 2 * t ^ 2
  have hχ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt χ (f₁ t - (1 / 2 : ℝ) * ‖h‖ ^ 2 * t) t := fun t ht ↦
    (hφ_deriv t ht).sub (by
      have h2 := (hasDerivAt_pow 2 t).const_mul ((1 / 4 : ℝ) * ‖h‖ ^ 2)
      convert h2 using 1; ring)
  have hχ_mono : MonotoneOn χ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hχ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hχ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hχ_deriv t (interior_subset ht)).deriv]
        linarith [hf₁_ge t (interior_subset ht)])
  have hχ_01 := hχ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hγ0 : γ 0 = v₁ := by simp [γ]
  have hγ1 : γ 1 = v₂ := by simp [γ, h]
  simp only [χ, φ, hγ0, hγ1, sq, mul_zero, sub_zero, mul_one] at hχ_01
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Step 1--2 of the near-benchmark proof: the `C²` implicit function `s : H₀ × ℝ → ℝ` solving
`F (c + v + s (v, τ) • e) = τ` along the unit gradient direction `e = ‖g‖⁻¹ • g`. -/
private lemma exists_local_level_parametrization {c : H} {F : H → ℝ}
    (hC2 : ContDiffAt ℝ 2 F c)
    (hg : (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ F c) ≠ 0) :
    let g : H := (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ F c)
    let e : H := ‖g‖⁻¹ • g
    let H₀ : Submodule ℝ H := (Submodule.span ℝ ({e} : Set H))ᗮ
    ∃ s : H₀ × ℝ → ℝ,
      ContDiffAt ℝ 2 s (0, F c) ∧
      s (0, F c) = 0 ∧
      HasFDerivAt s (‖g‖⁻¹ • ContinuousLinearMap.snd ℝ H₀ ℝ) (0, F c) ∧
      (∀ᶠ p : H₀ × ℝ in 𝓝 (0, F c), F (c + (p.1 : H) + s p • e) = p.2) ∧
      (∀ᶠ q : (H₀ × ℝ) × ℝ in 𝓝 ((0, F c), 0),
        F (c + (q.1.1 : H) + q.2 • e) = q.1.2 ↔ s q.1 = q.2) := by
  intro g e H₀
  set T_c : ℝ := F c
  have hgnorm_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hgnorm_ne : ‖g‖ ≠ 0 := hgnorm_pos.ne'
  have hfderiv_eq : ∀ x : H, fderiv ℝ F c x = ⟪g, x⟫ := fun x ↦ by
    have h : InnerProductSpace.toDual ℝ H g = fderiv ℝ F c :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply (fderiv ℝ F c)
    rw [← h, InnerProductSpace.toDual_apply_apply]
  have hfderiv_e : fderiv ℝ F c e = ‖g‖ := by
    rw [hfderiv_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgnorm_ne]
  have : CompleteSpace H₀ := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hH₀_orth : ∀ v : H₀, fderiv ℝ F c (v : H) = 0 := fun v ↦ by
    have hve : ⟪e, (v : H)⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 v.2 e (Submodule.subset_span (Set.mem_singleton e))
    have hg_eq : g = ‖g‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hgnorm_ne]
    rw [hfderiv_eq, hg_eq, inner_smul_left, hve, mul_zero]
  let G : (H₀ × ℝ) × ℝ → ℝ := fun p ↦ F (c + (p.1.1 : H) + p.2 • e) - p.1.2
  let u₀ : (H₀ × ℝ) × ℝ := ((0, T_c), 0)
  have hG_u₀ : G u₀ = 0 := by simp [G, u₀, T_c]
  let p₁ : (H₀ × ℝ) × ℝ →L[ℝ] H :=
    H₀.subtypeL.comp ((ContinuousLinearMap.fst ℝ H₀ ℝ).comp
      (ContinuousLinearMap.fst ℝ (H₀ × ℝ) ℝ))
  let p₂ : (H₀ × ℝ) × ℝ →L[ℝ] H := (ContinuousLinearMap.snd ℝ (H₀ × ℝ) ℝ).smulRight e
  let pτ : (H₀ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ H₀ ℝ).comp (ContinuousLinearMap.fst ℝ (H₀ × ℝ) ℝ)
  let aff : (H₀ × ℝ) × ℝ → H := fun p ↦ c + p₁ p + p₂ p
  have haff_u₀ : aff u₀ = c := by simp [aff, p₁, p₂, u₀]
  have haff_cd : ContDiff ℝ 2 aff := (contDiff_const.add p₁.contDiff).add p₂.contDiff
  have hG_cd : ContDiffAt ℝ 2 G u₀ :=
    ((haff_u₀.symm ▸ hC2).comp u₀ haff_cd.contDiffAt).sub pτ.contDiff.contDiffAt
  let L_G : (H₀ × ℝ) × ℝ →L[ℝ] ℝ := ‖g‖ • ContinuousLinearMap.snd ℝ (H₀ × ℝ) ℝ - pτ
  have hG_fderiv : HasFDerivAt G L_G u₀ := by
    have haff_fd : HasFDerivAt aff (p₁ + p₂) u₀ := (p₁.hasFDerivAt.const_add c).add p₂.hasFDerivAt
    have hF_fd : HasFDerivAt F (fderiv ℝ F c) (aff u₀) := by
      rw [haff_u₀]
      exact (hC2.differentiableAt (by norm_num)).hasFDerivAt
    refine ((hF_fd.comp u₀ haff_fd).sub pτ.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    change fderiv ℝ F c ((p.1.1 : H) + p.2 • e) - p.1.2 = ‖g‖ * p.2 - p.1.2
    rw [map_add, map_smul, hH₀_orth, zero_add, hfderiv_e, smul_eq_mul, mul_comm]
  have hG_inr : fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (H₀ × ℝ) ℝ =
      ‖g‖ • ContinuousLinearMap.id ℝ ℝ := by
    rw [hG_fderiv.fderiv]
    ext
    simp [L_G, pτ]
  let mulG : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ ‖g‖ * t
      invFun := fun t ↦ ‖g‖⁻¹ * t
      map_add' := fun a b ↦ mul_add _ _ _
      map_smul' := fun a b ↦ by simp [mul_left_comm]
      left_inv := fun t ↦ by simp [← mul_assoc, inv_mul_cancel₀ hgnorm_ne]
      right_inv := fun t ↦ by simp [← mul_assoc, mul_inv_cancel₀ hgnorm_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hG_eq_mulG : fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (H₀ × ℝ) ℝ = (mulG : ℝ →L[ℝ] ℝ) := by
    rw [hG_inr]; ext; simp [mulG]
  have hG_inv : (fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (H₀ × ℝ) ℝ).IsInvertible :=
    ⟨mulG, hG_eq_mulG.symm⟩
  let s : H₀ × ℝ → ℝ := hG_cd.implicitFunction (by norm_num) hG_inv
  refine ⟨s, hG_cd.contDiffAt_implicitFunction (by norm_num) hG_inv,
    hG_cd.implicitFunction_apply_self (by norm_num) hG_inv, ?_, ?_, ?_⟩
  · have hstrict := (hG_cd.hasStrictFDerivAt_implicitFunction (by norm_num) hG_inv).hasFDerivAt
    refine hstrict.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hinv_eq : (fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (H₀ × ℝ) ℝ).inverse =
        (mulG.symm : ℝ →L[ℝ] ℝ) := by
      rw [hG_eq_mulG]
      exact ContinuousLinearMap.inverse_equiv mulG
    change -((fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (H₀ × ℝ) ℝ).inverse
        ((fderiv ℝ G u₀ ∘L ContinuousLinearMap.inl ℝ (H₀ × ℝ) ℝ) p)) =
      (‖g‖⁻¹ • ContinuousLinearMap.snd ℝ H₀ ℝ) p
    rw [hinv_eq, ContinuousLinearMap.comp_apply, hG_fderiv.fderiv]
    change -(‖g‖⁻¹ * (‖g‖ * (0 : ℝ) - p.2)) = ‖g‖⁻¹ * p.2
    ring
  · filter_upwards [hG_cd.eventually_apply_implicitFunction (by norm_num) hG_inv] with p hp
    rw [hG_u₀] at hp
    exact sub_eq_zero.1 hp
  · filter_upwards [hG_cd.eventually_apply_eq_iff_implicitFunction (by norm_num) hG_inv] with q hq
    rw [hG_u₀] at hq
    simpa [G, sub_eq_zero] using hq

/-- Steps 3--4 of the near-benchmark proof: from the `C²` level-set parametrization `s : H₀ × ℝ → ℝ`
satisfying `∂_v s (0, T_c) = 0`, build the reduced gradient `G_v`, uniform strong-convexity radius
`r₀ > 0`, Lipschitz bound `M_s ≥ 0` for `Df s`, and `C¹` critical-point curve `v_map : ℝ → H₀`. -/
private lemma exists_critical_curve_of_level_param
    {c e : H} {F : H → ℝ} {T_c g_norm : ℝ}
    {s : (Submodule.span ℝ ({e} : Set H))ᗮ × ℝ → ℝ}
    (hs_C2 : ContDiffAt ℝ 2 s (0, T_c)) (hs_zero : s (0, T_c) = 0)
    (hs_fderiv : HasFDerivAt s
      (g_norm⁻¹ • ContinuousLinearMap.snd ℝ ((Submodule.span ℝ ({e} : Set H))ᗮ) ℝ) (0, T_c))
    (hs_eq : ∀ᶠ p : (Submodule.span ℝ ({e} : Set H))ᗮ × ℝ in 𝓝 (0, T_c),
      F (c + (p.1 : H) + s p • e) = p.2)
    (hs_iff : ∀ᶠ q : ((Submodule.span ℝ ({e} : Set H))ᗮ × ℝ) × ℝ in 𝓝 ((0, T_c), 0),
      F (c + (q.1.1 : H) + q.2 • e) = q.1.2 ↔ s q.1 = q.2) :
    let H₀ := (Submodule.span ℝ ({e} : Set H))ᗮ
    let Φ : H₀ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * (s p) ^ 2
    let extractGrad : (H₀ × ℝ →L[ℝ] ℝ) →L[ℝ] H₀ :=
      (InnerProductSpace.toDual ℝ H₀).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ H₀ (H₀ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ H₀ ℝ))
    let ψ : H₀ × ℝ → H₀ := fun p ↦ extractGrad (fderiv ℝ s p)
    let G_v : H₀ × ℝ → H₀ := fun p ↦ p.1 + s p • ψ p
    ∃ (r₀ : ℝ) (M_s : ℝ) (v_map : ℝ → H₀),
      0 < r₀ ∧ 0 ≤ M_s ∧
      ContDiffAt ℝ 1 ψ (0, T_c) ∧
      ψ (0, T_c) = 0 ∧
      (∀ p : H₀ × ℝ, DifferentiableAt ℝ s p →
        HasFDerivAt (fun w : H₀ ↦ Φ (w, p.2)) (InnerProductSpace.toDual ℝ H₀ (G_v p)) p.1) ∧
      (∀ v ∈ Metric.ball (0 : H₀) r₀, ∀ τ ∈ Metric.ball T_c r₀,
        DifferentiableAt ℝ s (v, τ) ∧ DifferentiableAt ℝ G_v (v, τ) ∧
        ‖(fderiv ℝ G_v (v, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) -
          ContinuousLinearMap.id ℝ H₀‖ ≤ 1 / 2 ∧
        F (c + (v : H) + s (v, τ) • e) = τ ∧ ‖fderiv ℝ s (v, τ)‖ ≤ M_s) ∧
      (∀ v ∈ Metric.ball (0 : H₀) r₀, ∀ τ ∈ Metric.ball T_c r₀,
        ∀ t ∈ Metric.ball (0 : ℝ) r₀, F (c + (v : H) + t • e) = τ ↔ s (v, τ) = t) ∧
      (∀ᶠ τ : ℝ in 𝓝 T_c, G_v (v_map τ, τ) = 0) ∧
      (∀ᶠ τ : ℝ in 𝓝 T_c, v_map τ ∈ Metric.ball (0 : H₀) r₀) := by
  intro H₀ Φ extractGrad ψ G_v
  have : CompleteSpace H₀ := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hDvs_zero : (fderiv ℝ s (0, T_c)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) = 0 := by
    rw [hs_fderiv.fderiv]; ext h; simp
  have hψ_zero : ψ (0, T_c) = 0 := by
    change (InnerProductSpace.toDual ℝ H₀).symm ((fderiv ℝ s (0, T_c)).comp (.inl ℝ H₀ ℝ)) = 0
    simp [hDvs_zero]
  have hGv_zero : G_v (0, T_c) = 0 := by simp [G_v, hs_zero]
  have hψ_C1 : ContDiffAt ℝ 1 ψ (0, T_c) :=
    extractGrad.contDiff.contDiffAt.comp (0, T_c) (hs_C2.fderiv_right (m := 1) (by norm_num))
  have hGv_C1 : ContDiffAt ℝ 1 G_v (0, T_c) :=
    contDiffAt_fst.add ((hs_C2.of_le (by norm_num)).smul hψ_C1)
  have hGv_fderiv : HasFDerivAt G_v (ContinuousLinearMap.fst ℝ H₀ ℝ) (0, T_c) := by
    have hsmul : HasFDerivAt (fun p ↦ s p • ψ p) (0 : H₀ × ℝ →L[ℝ] H₀) (0, T_c) := by
      have hs' := (hs_C2.differentiableAt (by norm_num)).hasFDerivAt
      have hψ' := (hψ_C1.differentiableAt one_ne_zero).hasFDerivAt
      refine (hs'.smul hψ').congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      change s (0, T_c) • fderiv ℝ ψ (0, T_c) p + fderiv ℝ s (0, T_c) p • ψ (0, T_c) = 0
      rw [hs_zero, hψ_zero, zero_smul, smul_zero, add_zero]
    refine ((ContinuousLinearMap.fst ℝ H₀ ℝ).hasFDerivAt.add hsmul).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    change p.1 + (0 : H₀) = p.1
    rw [add_zero]
  have hΦ_fderiv_v : ∀ p : H₀ × ℝ, DifferentiableAt ℝ s p →
      HasFDerivAt (fun w : H₀ ↦ Φ (w, p.2)) (InnerProductSpace.toDual ℝ H₀ (G_v p)) p.1 := by
    intro p hs_diff
    have hnorm : HasFDerivAt (fun w : H₀ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        (InnerProductSpace.toDual ℝ H₀ p.1) p.1 := by
      refine ((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    have hs_v : HasFDerivAt (fun w : H₀ ↦ s (w, p.2))
        ((fderiv ℝ s p).comp (ContinuousLinearMap.inl ℝ H₀ ℝ)) p.1 :=
      hs_diff.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    have hsq : HasFDerivAt (fun w : H₀ ↦ (1 / 2 : ℝ) * (s (w, p.2)) ^ 2)
        (s p • ((fderiv ℝ s p).comp (ContinuousLinearMap.inl ℝ H₀ ℝ))) p.1 := by
      refine ((hs_v.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp; ring
    refine (hnorm.add hsq).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp [G_v, ψ, extractGrad, map_add, map_smul]
  have hA_ev : ∀ᶠ p : H₀ × ℝ in 𝓝 (0, T_c),
      ‖(fderiv ℝ G_v p).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) -
        ContinuousLinearMap.id ℝ H₀‖ ≤ 1 / 2 := by
    let compInl : (H₀ × ℝ →L[ℝ] H₀) →L[ℝ] (H₀ →L[ℝ] H₀) :=
      (ContinuousLinearMap.compL ℝ H₀ (H₀ × ℝ) H₀).flip (ContinuousLinearMap.inl ℝ H₀ ℝ)
    have hA_cont : ContinuousAt
        (fun p : H₀ × ℝ ↦ (fderiv ℝ G_v p).comp (ContinuousLinearMap.inl ℝ H₀ ℝ)) (0, T_c) :=
      compInl.continuous.continuousAt.comp (hGv_C1.continuousAt_fderiv one_ne_zero)
    have hA_0 : (fderiv ℝ G_v (0, T_c)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ) =
        ContinuousLinearMap.id ℝ H₀ := by rw [hGv_fderiv.fderiv]; ext h; simp
    have hdist : ∀ᶠ p : H₀ × ℝ in 𝓝 (0, T_c),
        dist ((fderiv ℝ G_v p).comp (ContinuousLinearMap.inl ℝ H₀ ℝ))
          (ContinuousLinearMap.id ℝ H₀) < 1 / 2 := by
      rw [← hA_0]
      exact hA_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
    exact hdist.mono fun p hp ↦ by simpa [dist_eq_norm] using le_of_lt hp
  have hs_diff_ev : ∀ᶠ p : H₀ × ℝ in 𝓝 (0, T_c), DifferentiableAt ℝ s p :=
    (hs_C2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hGv_diff_ev : ∀ᶠ p : H₀ × ℝ in 𝓝 (0, T_c), DifferentiableAt ℝ G_v p :=
    (hGv_C1.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt one_ne_zero
  let M_s : ℝ := ‖fderiv ℝ s (0, T_c)‖ + 1
  have hMs_nonneg : 0 ≤ M_s := by positivity
  have hMs_ev : ∀ᶠ p : H₀ × ℝ in 𝓝 (0, T_c), ‖fderiv ℝ s p‖ ≤ M_s := by
    filter_upwards [(hs_C2.continuousAt_fderiv (by norm_num)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ zero_lt_one)] with p hp
    have hp' : dist (fderiv ℝ s p) (fderiv ℝ s (0, T_c)) < 1 := hp
    rw [dist_eq_norm] at hp'
    linarith [norm_sub_norm_le (fderiv ℝ s p) (fderiv ℝ s (0, T_c))]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1
    (hs_diff_ev.and (hGv_diff_ev.and (hA_ev.and (hs_eq.and hMs_ev))))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.1 hs_iff
  set r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  let H_map : ℝ × H₀ → H₀ := fun p ↦ G_v (p.2, p.1)
  have hH_C1 : ContDiffAt ℝ 1 H_map (T_c, (0 : H₀)) :=
    hGv_C1.comp (T_c, (0 : H₀)) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hH_fderiv : HasFDerivAt H_map (ContinuousLinearMap.snd ℝ ℝ H₀) (T_c, (0 : H₀)) := by
    have hswap : HasFDerivAt (fun p : ℝ × H₀ ↦ (p.2, p.1))
        ((ContinuousLinearMap.snd ℝ ℝ H₀).prod (ContinuousLinearMap.fst ℝ ℝ H₀)) (T_c, (0 : H₀)) :=
      (ContinuousLinearMap.snd ℝ ℝ H₀).hasFDerivAt.prodMk
        (ContinuousLinearMap.fst ℝ ℝ H₀).hasFDerivAt
    exact (hGv_fderiv.comp (T_c, (0 : H₀)) hswap).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ rfl)
  have hH_inv :
      (fderiv ℝ H_map (T_c, (0 : H₀)) ∘L ContinuousLinearMap.inr ℝ ℝ H₀).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ H₀,
      ContinuousLinearMap.ext fun h ↦ by rw [hH_fderiv.fderiv]; simp⟩
  let v_map : ℝ → H₀ := hH_C1.implicitFunction one_ne_zero hH_inv
  have hv_C1 : ContDiffAt ℝ 1 v_map T_c := hH_C1.contDiffAt_implicitFunction one_ne_zero hH_inv
  have hv_zero : v_map T_c = 0 := hH_C1.implicitFunction_apply_self one_ne_zero hH_inv
  refine ⟨r₀, M_s, v_map, hr₀_pos, hMs_nonneg, hψ_C1, hψ_zero, hΦ_fderiv_v, ?_, ?_, ?_, ?_⟩
  · intro v hv τ hτ
    refine hr₁ ?_
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.1 hv) (min_le_left _ _),
      lt_of_lt_of_le (Metric.mem_ball.1 hτ) (min_le_left _ _)⟩
  · intro v hv τ hτ t ht
    have hv' : dist v 0 < r₀ := Metric.mem_ball.1 hv
    have hτ' : dist τ T_c < r₀ := Metric.mem_ball.1 hτ
    have ht' : dist t 0 < r₀ := Metric.mem_ball.1 ht
    have hdist : dist ((v, τ), t) (((0 : H₀), T_c), (0 : ℝ)) < r₂ := by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      exact ⟨⟨lt_of_lt_of_le hv' (min_le_right _ _), lt_of_lt_of_le hτ' (min_le_right _ _)⟩,
        lt_of_lt_of_le ht' (min_le_right _ _)⟩
    exact hr₂ hdist
  · filter_upwards [hH_C1.eventually_apply_implicitFunction one_ne_zero hH_inv] with τ hτ
    simpa [H_map, hGv_zero] using hτ
  · have hcont : ContinuousAt v_map T_c := hv_C1.continuousAt
    rw [← hv_zero]
    exact hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hr₀_pos)

/-- Steps 5--7 of the near-benchmark proof: deduce global uniqueness and the quadratic expansion
from the local level parametrization `s` and critical-point curve `v_map`. -/
private lemma global_unique_and_quad_bound_of_critical_curve
    {c e : H} (he_norm : ‖e‖ = 1) {F : H → ℝ} {T_c g_norm : ℝ}
    {s : (Submodule.span ℝ ({e} : Set H))ᗮ × ℝ → ℝ}
    (hs_C2 : ContDiffAt ℝ 2 s (0, T_c)) (hs_zero : s (0, T_c) = 0)
    (hs_fderiv : HasFDerivAt s
      (g_norm⁻¹ • ContinuousLinearMap.snd ℝ ((Submodule.span ℝ ({e} : Set H))ᗮ) ℝ) (0, T_c))
    (hs_eq : ∀ᶠ p : (Submodule.span ℝ ({e} : Set H))ᗮ × ℝ in 𝓝 (0, T_c),
      F (c + (p.1 : H) + s p • e) = p.2)
    (hs_iff : ∀ᶠ q : ((Submodule.span ℝ ({e} : Set H))ᗮ × ℝ) × ℝ in 𝓝 ((0, T_c), 0),
      F (c + (q.1.1 : H) + q.2 • e) = q.1.2 ↔ s q.1 = q.2)
    (hexist : ∀ᶠ τ in 𝓝 T_c, ∃ q ∈ {q : H | F q = τ},
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {q : H | F q = τ} q) :
    ∃ η > 0, ∃ C > 0, ∀ τ : ℝ, |τ - T_c| < η →
      (∃! q_τ : H, F q_τ = τ ∧
        IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {q : H | F q = τ} q_τ) ∧
      (∀ q_τ : H, F q_τ = τ →
        IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {q : H | F q = τ} q_τ →
        ‖q_τ - (c + ((τ - T_c) / g_norm) • e)‖ ≤ C * |τ - T_c| ^ 2) := by
  let H₀ := (Submodule.span ℝ ({e} : Set H))ᗮ
  have : CompleteSpace H₀ := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let Φ : H₀ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * (s p) ^ 2
  let extractGrad : (H₀ × ℝ →L[ℝ] ℝ) →L[ℝ] H₀ :=
    (InnerProductSpace.toDual ℝ H₀).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ H₀ (H₀ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ H₀ ℝ))
  let ψ : H₀ × ℝ → H₀ := fun p ↦ extractGrad (fderiv ℝ s p)
  let G_v : H₀ × ℝ → H₀ := fun p ↦ p.1 + s p • ψ p
  obtain ⟨r₀, M_s, v_map, hr₀_pos, hMs_nonneg, hψ_C1, hψ_zero, hΦ_fderiv_v, hr₀_prop, hr₀_iff,
      hv_crit, hv_ball⟩ :=
    exists_critical_curve_of_level_param hs_C2 hs_zero hs_fderiv hs_eq hs_iff
  let s₀ : ℝ → ℝ := fun τ ↦ s (0, τ)
  have hs₀_C2 : ContDiffAt ℝ 2 s₀ T_c := hs_C2.comp T_c (contDiffAt_const.prodMk contDiffAt_id)
  have hs₀_deriv : HasDerivAt s₀ g_norm⁻¹ T_c := by
    have hcurve : HasDerivAt (fun τ : ℝ ↦ ((0 : H₀), τ)) ((0 : H₀), (1 : ℝ)) T_c :=
      (hasDerivAt_const T_c (0 : H₀)).prodMk (hasDerivAt_id T_c)
    have h1 := hs_fderiv.comp_hasDerivAt T_c hcurve
    refine h1.congr_deriv ?_
    change g_norm⁻¹ * (1 : ℝ) = g_norm⁻¹
    rw [mul_one]
  have hs₀_small : ∀ᶠ τ : ℝ in 𝓝 T_c, |s₀ τ| < r₀ := by
    filter_upwards [hs₀_C2.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (s₀ T_c) hr₀_pos)]
      with τ hτ
    have hτ' : dist (s₀ τ) (s₀ T_c) < r₀ := hτ
    rw [Real.dist_eq, show s₀ T_c = 0 from hs_zero, sub_zero] at hτ'
    exact hτ'
  let σ : ℝ → ℝ := fun τ ↦ s₀ τ - (τ - T_c) / g_norm
  have hσ_C2 : ContDiffAt ℝ 2 σ T_c :=
    hs₀_C2.sub ((contDiffAt_id.sub contDiffAt_const).div_const g_norm)
  have hσ_1 : deriv σ T_c = 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (τ - T_c) / g_norm) g_norm⁻¹ T_c := by
      have h := ((hasDerivAt_id T_c).sub_const T_c).div_const g_norm
      simpa [div_eq_mul_inv] using h
    have hsub : HasDerivAt σ (g_norm⁻¹ - g_norm⁻¹) T_c := hs₀_deriv.sub hlin
    rw [hsub.deriv, sub_self]
  obtain ⟨C_t, _, hσ_ev⟩ :=
    eventually_abs_le_mul_sq_of_contDiffAt_two hσ_C2 (by simp [σ, s₀, hs_zero]) hσ_1
  obtain ⟨C₁, hC₁_ev⟩ := (hs₀_C2.differentiableAt (by norm_num)).isBigO_sub.bound
  obtain ⟨C₂, hC₂_ev⟩ := ((hψ_C1.differentiableAt one_ne_zero).comp T_c
    ((differentiableAt_const (0 : H₀)).prodMk differentiableAt_id)).isBigO_sub.bound
  have hball_T : ∀ᶠ τ : ℝ in 𝓝 T_c, τ ∈ Metric.ball T_c r₀ :=
    Metric.ball_mem_nhds T_c hr₀_pos
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.1
    (hball_T.and (hv_ball.and (hv_crit.and (hs₀_small.and
      (hexist.and (hσ_ev.and (hC₁_ev.and hC₂_ev)))))))
  let C_v : ℝ := 2 * max C₁ 0 * max C₂ 0
  let C_tot : ℝ := (1 + M_s) * C_v + C_t + 1
  have hCtot_pos : 0 < C_tot := by
    have : 0 ≤ (1 + M_s) * C_v := by positivity
    linarith
  refine ⟨η, hη_pos, C_tot, hCtot_pos, fun τ hτ_lt ↦ ?_⟩
  have hτ_dist : dist τ T_c < η := by rwa [Real.dist_eq]
  obtain ⟨hτ_r₀, hv_r₀, hv_eq0, hs₀_lt, hmin_ex, hσ_bd, hs₀_bd, hψ₀_bd⟩ := hη hτ_dist
  let q_τ : H := c + (v_map τ : H) + s (v_map τ, τ) • e
  have hqτ_F : F q_τ = τ := (hr₀_prop (v_map τ) hv_r₀ τ hτ_r₀).2.2.2.1
  have hcomp_F : F (c + (0 : H) + s₀ τ • e) = τ :=
    (hr₀_prop 0 (Metric.mem_ball_self hr₀_pos) τ hτ_r₀).2.2.2.1
  have hunique : ∀ q : H, F q = τ →
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {x : H | F x = τ} q → q = q_τ := by
    intro q hFq hq_min
    have hle_comp : (1 / 2 : ℝ) * ‖q - c‖ ^ 2 ≤ (1 / 2 : ℝ) * |s₀ τ| ^ 2 := by
      have h := hq_min (show c + (0 : H) + s₀ τ • e ∈ {x : H | F x = τ} from hcomp_F)
      simpa [norm_smul, he_norm] using h
    have hnorm_q_lt : ‖q - c‖ < r₀ := by
      have hsq : ‖q - c‖ ^ 2 ≤ |s₀ τ| ^ 2 := by linarith
      have hle : ‖q - c‖ ≤ |s₀ τ| := by
        rw [← abs_of_nonneg (norm_nonneg (q - c)), ← abs_of_nonneg (abs_nonneg (s₀ τ))]
        exact sq_le_sq.1 hsq
      exact lt_of_le_of_lt hle hs₀_lt
    let t : ℝ := ⟪e, q - c⟫
    let w : H₀ := ⟨(q - c) - t • e, sub_inner_smul_mem_orthogonal he_norm (q - c)⟩
    have hq_decomp : q = c + (w : H) + t • e := by simp only [w]; abel
    have hpyth : ‖(w : H)‖ ^ 2 + t ^ 2 = ‖q - c‖ ^ 2 := by
      have h := norm_sq_add_smul_of_mem_orthogonal he_norm w.2 t
      have hsum : (w : H) + t • e = q - c := by simp [w]
      rw [hsum] at h; exact h.symm
    have hw_ball : w ∈ Metric.ball (0 : H₀) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖w‖ ^ 2 ≤ ‖q - c‖ ^ 2 := by
        have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
        change ‖(w : H)‖ ^ 2 ≤ ‖q - c‖ ^ 2
        linarith [hpyth, ht0]
      have h2 : ‖q - c‖ ^ 2 < r₀ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (q - c)]) hnorm_q_lt
      have hsq : ‖w‖ ^ 2 < r₀ ^ 2 := lt_of_le_of_lt h1 h2
      rw [← abs_of_nonneg (norm_nonneg w), ← abs_of_nonneg hr₀_pos.le]
      exact sq_lt_sq.1 hsq
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have h1 : t ^ 2 ≤ ‖q - c‖ ^ 2 := by
        have hw0 : 0 ≤ ‖(w : H)‖ ^ 2 := sq_nonneg _
        linarith [hpyth, hw0]
      have h2 : ‖q - c‖ ^ 2 < r₀ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (q - c)]) hnorm_q_lt
      have hsq : t ^ 2 < r₀ ^ 2 := lt_of_le_of_lt h1 h2
      rw [← abs_of_nonneg hr₀_pos.le]
      exact sq_lt_sq.1 hsq
    have ht_eq : s (w, τ) = t := (hr₀_iff w hw_ball τ hτ_r₀ t ht_ball).1 (by rwa [← hq_decomp])
    have hsc := (strong_convexity_from_grad_deriv (Φ := Φ) (G_v := G_v) hv_r₀ hw_ball
      (fun u hu ↦ hΦ_fderiv_v (u, τ) (hr₀_prop u hu τ hτ_r₀).1)
      (fun u hu ↦ (hr₀_prop u hu τ hτ_r₀).2.1)
      (fun u hu ↦ (hr₀_prop u hu τ hτ_r₀).2.2.1)).2 hv_eq0
    have hJq : (1 / 2 : ℝ) * ‖q - c‖ ^ 2 = Φ (w, τ) := by
      rw [← hpyth, ← ht_eq]
      change (1 / 2 : ℝ) * (‖w‖ ^ 2 + s (w, τ) ^ 2) =
        (1 / 2 : ℝ) * ‖w‖ ^ 2 + (1 / 2 : ℝ) * s (w, τ) ^ 2
      ring
    have hJqτ : (1 / 2 : ℝ) * ‖q_τ - c‖ ^ 2 = Φ (v_map τ, τ) := by
      have hsub : q_τ - c = (v_map τ : H) + s (v_map τ, τ) • e := by
        change c + (v_map τ : H) + s (v_map τ, τ) • e - c = _
        abel
      rw [hsub, norm_sq_add_smul_of_mem_orthogonal he_norm (v_map τ).2]
      change (1 / 2 : ℝ) * (‖v_map τ‖ ^ 2 + s (v_map τ, τ) ^ 2) =
        (1 / 2 : ℝ) * ‖v_map τ‖ ^ 2 + (1 / 2 : ℝ) * s (v_map τ, τ) ^ 2
      ring
    have hle_qτ : Φ (w, τ) ≤ Φ (v_map τ, τ) := by rw [← hJq, ← hJqτ]; exact hq_min hqτ_F
    have hzero : ‖w - v_map τ‖ ^ 2 ≤ 0 := by
      have h1 : Φ (v_map τ, τ) + (1 / 4 : ℝ) * ‖w - v_map τ‖ ^ 2 ≤ Φ (w, τ) := hsc
      linarith [h1, hle_qτ]
    have hw_eq : w = v_map τ := sub_eq_zero.1 (norm_eq_zero.1 (by
      have hnonneg : 0 ≤ ‖w - v_map τ‖ ^ 2 := sq_nonneg _
      have hsq0 : ‖w - v_map τ‖ ^ 2 = 0 := le_antisymm hzero hnonneg
      exact sq_eq_zero_iff.1 hsq0))
    rw [hq_decomp, ← ht_eq, hw_eq]
  obtain ⟨q₀, hq₀_F, hq₀_min⟩ := hmin_ex
  have hqτ_min : IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {x : H | F x = τ} q_τ :=
    hunique q₀ hq₀_F hq₀_min ▸ hq₀_min
  refine ⟨⟨q_τ, ⟨hqτ_F, hqτ_min⟩, fun q ⟨hFq, hq_min⟩ ↦ hunique q hFq hq_min⟩, ?_⟩
  intro q hFq hq_min
  rw [hunique q hFq hq_min]
  have hgrad_mono := (strong_convexity_from_grad_deriv (Φ := Φ) (G_v := G_v)
    hv_r₀ (Metric.mem_ball_self hr₀_pos)
    (fun u hu ↦ hΦ_fderiv_v (u, τ) (hr₀_prop u hu τ hτ_r₀).1)
    (fun u hu ↦ (hr₀_prop u hu τ hτ_r₀).2.1)
    (fun u hu ↦ (hr₀_prop u hu τ hτ_r₀).2.2.1)).1
  have hv_norm_le : ‖v_map τ‖ ≤ 2 * ‖G_v (0, τ)‖ := by
    have hv_eq0' : G_v (v_map τ, τ) = 0 := hv_eq0
    have hgrad_mono' : (1 / 2 : ℝ) * ‖0 - v_map τ‖ ^ 2 ≤
        ⟪G_v (0, τ) - G_v (v_map τ, τ), 0 - v_map τ⟫ := hgrad_mono
    rw [hv_eq0', sub_zero, zero_sub, norm_neg] at hgrad_mono'
    have hcs : ⟪G_v (0, τ), -v_map τ⟫ ≤ ‖G_v (0, τ)‖ * ‖v_map τ‖ := by
      have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm (G_v (0, τ)) (-v_map τ))
      simpa [norm_neg] using h1
    by_cases hv0 : ‖v_map τ‖ = 0
    · rw [hv0]; positivity
    · have : 0 < ‖v_map τ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      nlinarith
  have hv_quad : ‖v_map τ‖ ≤ C_v * |τ - T_c| ^ 2 := by
    have hs₀_abs : |s₀ τ| ≤ max C₁ 0 * |τ - T_c| := by
      rw [show s₀ T_c = 0 from hs_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hs₀_bd
      exact le_trans hs₀_bd (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hψ₀_norm : ‖ψ (0, τ)‖ ≤ max C₂ 0 * |τ - T_c| := by
      have hψ_zero' : ψ (0, T_c) = 0 := hψ_zero
      have hψ' : ‖ψ (0, τ) - ψ (0, T_c)‖ ≤ C₂ * ‖τ - T_c‖ := hψ₀_bd
      rw [hψ_zero', sub_zero, Real.norm_eq_abs] at hψ'
      exact le_trans hψ' (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hGv0_bd : ‖G_v (0, τ)‖ ≤ max C₁ 0 * max C₂ 0 * |τ - T_c| ^ 2 := by
      calc ‖G_v (0, τ)‖ = |s₀ τ| * ‖ψ (0, τ)‖ := by simp [G_v, s₀, norm_smul, Real.norm_eq_abs]
        _ ≤ (max C₁ 0 * |τ - T_c|) * (max C₂ 0 * |τ - T_c|) :=
            mul_le_mul hs₀_abs hψ₀_norm (norm_nonneg _) (by positivity)
        _ = max C₁ 0 * max C₂ 0 * |τ - T_c| ^ 2 := by ring
    calc ‖v_map τ‖ ≤ 2 * ‖G_v (0, τ)‖ := hv_norm_le
      _ ≤ 2 * (max C₁ 0 * max C₂ 0 * |τ - T_c| ^ 2) :=
          mul_le_mul_of_nonneg_left hGv0_bd (by norm_num)
      _ = C_v * |τ - T_c| ^ 2 := by simp [C_v]; ring
  have hs_lip : |s (v_map τ, τ) - s₀ τ| ≤ M_s * ‖v_map τ‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.ball (0 : H₀) r₀)
      (f := fun u : H₀ ↦ s (u, τ)) (C := M_s)
      (fun u hu ↦ (hr₀_prop u hu τ hτ_r₀).1.comp u
        (differentiableAt_id.prodMk (differentiableAt_const τ)))
      (fun u hu ↦ by
        have hcomp : HasFDerivAt (fun w : H₀ ↦ s (w, τ))
            ((fderiv ℝ s (u, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ)) u :=
          (hr₀_prop u hu τ hτ_r₀).1.hasFDerivAt.comp u
            ((hasFDerivAt_id u).prodMk (hasFDerivAt_const τ u))
        rw [hcomp.fderiv]
        exact (ContinuousLinearMap.opNorm_le_bound _ hMs_nonneg fun w ↦ by
          calc ‖((fderiv ℝ s (u, τ)).comp (ContinuousLinearMap.inl ℝ H₀ ℝ)) w‖
              = ‖fderiv ℝ s (u, τ) (w, (0 : ℝ))‖ := rfl
            _ ≤ ‖fderiv ℝ s (u, τ)‖ * ‖(w, (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_s * ‖w‖ := by
                have hnorm : ‖(w, (0 : ℝ))‖ = ‖w‖ := by simp [Prod.norm_def]
                rw [hnorm]
                exact mul_le_mul_of_nonneg_right (hr₀_prop u hu τ hτ_r₀).2.2.2.2 (norm_nonneg w)))
      (convex_ball (0 : H₀) r₀) (Metric.mem_ball_self hr₀_pos) hv_r₀
    simpa [s₀, Real.norm_eq_abs] using hmvt
  have hdiff_eq : q_τ - (c + ((τ - T_c) / g_norm) • e) =
      (v_map τ : H) + (s (v_map τ, τ) - (τ - T_c) / g_norm) • e := by
    simp only [q_τ, sub_smul]; abel
  rw [hdiff_eq]
  have htri : |s (v_map τ, τ) - (τ - T_c) / g_norm| ≤ |s (v_map τ, τ) - s₀ τ| + |σ τ| := by
    have : s (v_map τ, τ) - (τ - T_c) / g_norm = (s (v_map τ, τ) - s₀ τ) + σ τ := by simp [σ]
    rw [this]; exact abs_add_le _ _
  have hnorm_smul_e : ‖(s (v_map τ, τ) - (τ - T_c) / g_norm) • e‖ =
      |s (v_map τ, τ) - (τ - T_c) / g_norm| := by
    rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  calc ‖(v_map τ : H) + (s (v_map τ, τ) - (τ - T_c) / g_norm) • e‖
      ≤ ‖(v_map τ : H)‖ + ‖(s (v_map τ, τ) - (τ - T_c) / g_norm) • e‖ := norm_add_le _ _
    _ = ‖v_map τ‖ + |s (v_map τ, τ) - (τ - T_c) / g_norm| := by rw [hnorm_smul_e]; rfl
    _ ≤ (1 + M_s) * ‖v_map τ‖ + C_t * |τ - T_c| ^ 2 := by linarith
    _ ≤ (1 + M_s) * (C_v * |τ - T_c| ^ 2) + C_t * |τ - T_c| ^ 2 := by
        have : 0 ≤ 1 + M_s := by linarith
        nlinarith
    _ ≤ C_tot * |τ - T_c| ^ 2 := by simp only [C_tot]; nlinarith [sq_nonneg |τ - T_c|]

/-- **Near-benchmark global uniqueness and quadratic expansion in an arbitrary real Hilbert space.**
Let `F : H → ℝ` be `C²` at `c` with nonzero Riesz gradient `g = (toDual ℝ H).symm (fderiv ℝ F c)`.
Suppose the constrained minimum-norm problem `min { (1/2) ‖q - c‖² : F q = τ }` admits at least
one global minimizer for every `τ` in a neighborhood of `F c`. Then there exist `η > 0` and
`C > 0` such that for every `τ` with `|τ - F c| < η`, there is a unique global minimizer `q_τ`,
and it satisfies the first-order expansion
`‖q_τ - (c + ((τ - F c) / ‖g‖²) • g)‖ ≤ C * |τ - F c|²`. -/
theorem exists_unique_global_minimizer_near_of_contDiffAt_two
    {c : H} {F : H → ℝ} (hC2 : ContDiffAt ℝ 2 F c)
    (hg : (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ F c) ≠ 0)
    (hexist : ∀ᶠ τ in 𝓝 (F c), ∃ q ∈ {q : H | F q = τ},
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {q : H | F q = τ} q) :
    let g : H := (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ F c)
    ∃ η > 0, ∃ C > 0, ∀ τ : ℝ, |τ - F c| < η →
      (∃! q_τ : H, F q_τ = τ ∧
        IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {q : H | F q = τ} q_τ) ∧
      (∀ q_τ : H, F q_τ = τ →
        IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) {q : H | F q = τ} q_τ →
        ‖q_τ - (c + ((τ - F c) / ‖g‖ ^ 2) • g)‖ ≤ C * |τ - F c| ^ 2) := by
  intro g
  have hgnorm_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hgnorm_ne : ‖g‖ ≠ 0 := hgnorm_pos.ne'
  let e : H := ‖g‖⁻¹ • g
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hgnorm_pos, inv_mul_cancel₀ hgnorm_ne]
  obtain ⟨s, hs_C2, hs_zero, hs_fderiv, hs_eq, hs_iff⟩ :=
    exists_local_level_parametrization hC2 hg
  obtain ⟨η, hη_pos, C, hC_pos, hmain⟩ :=
    global_unique_and_quad_bound_of_critical_curve he_norm
      hs_C2 hs_zero hs_fderiv hs_eq hs_iff hexist
  refine ⟨η, hη_pos, C, hC_pos, fun τ hτ ↦ ?_⟩
  obtain ⟨huniq, hbd⟩ := hmain τ hτ
  refine ⟨huniq, fun q_τ hFq hmin ↦ ?_⟩
  have hlin_term : ((τ - F c) / ‖g‖ ^ 2) • g = ((τ - F c) / ‖g‖) • e := by
    simp only [e, smul_smul]
    congr 1
    field_simp [hgnorm_ne]
  rw [hlin_term]
  exact hbd q_τ hFq hmin

end HilbertNearBenchmark

end Papers.arxiv_2609_16481

end
