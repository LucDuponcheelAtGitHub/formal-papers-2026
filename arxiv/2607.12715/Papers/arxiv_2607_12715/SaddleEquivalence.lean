module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjing Li, Guanghua Ji, and Zhen Xu,
   "Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
   Applications", arXiv:2607.12715v1 (2026-07-14), https://arxiv.org/abs/2607.12715v1.
   Original paper copyright (c) 2026 Longjing Li, Guanghua Ji, and Zhen Xu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   theorems, and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Analysis.Matrix.PencilInertia
public import Papers.arxiv_2607_12715.WeightedOperators
public import TauCeti.Analysis.Calculus.Morse.Index

/-!
# Index-k Saddle Point Equivalence Across Mass-Conserving Operators

Formalization of index-`k` mass-conserving saddle points, their spectral and quadratic-form
characterizations, and the equilibrium equivalence theorem (Theorem 5) from Section 2.3 of
Longjing Li, Guanghua Ji, and Zhen Xu, *Mass-Conserving Saddle Dynamics via Generalized Inner
Product: Theory, Algorithms, and Applications* (`arXiv:2607.12715v1`,
https://arxiv.org/abs/2607.12715v1).

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_12715`:

* Restricted Hessian & symmetric model: `finrank_orthoWeightSubspace`, `projHessianSub`,
  `aHessianSub`, `aHessianModel`, `isSymmetric_aHessianModel`, `inner_aHessianModel_eq_sndFDeriv`.
* Index-`k` saddle points & characterizations: `restrictedHessianQuad`, `IsIndexKSaddlePoint`,
  `isIndexKSaddlePoint_iff_eigenbasis`, `isIndexKSaddlePoint_iff_sigNeg`.
* Theorem 5 (operator invariance): `aGrad_eq_zero_iff_of_isMassConservingOperator`,
  `bijective_aHessianSub_iff_of_isMassConservingOperator`, `orthoWeightOp`, `orthoProjHessianOp`,
  `negInertia_sqrt_congr_eq_of_isMassConservingOperator`,
  `isIndexKSaddlePoint_iff_of_isMassConservingOperator`.
* Non-vacuity witness on `Fin 3`: `finThreeIndefiniteQuad`,
  `isIndexKSaddlePoint_massProj_finThreeIndefiniteQuad`,
  `isIndexKSaddlePoint_finThreeDiffOp_finThreeIndefiniteQuad`, `finThree_saddleEquivalence_witness`.

## Source correspondence

* Section 2.1--2.2, restricted Hessian & `aInner`-orthonormal eigenbasis (Lemma 2):
  `projHessianSub`, `aHessianSub`, `aHessianModel`, `isSymmetric_aHessianModel`,
  `inner_aHessianModel_eq_sndFDeriv`, `isIndexKSaddlePoint_iff_eigenbasis`.
* Section 2.3, Theorem 5 (`cas-sc-template.tex:578-581`):
  `aGrad_eq_zero_iff_of_isMassConservingOperator`,
  `bijective_aHessianSub_iff_of_isMassConservingOperator`,
  `negInertia_sqrt_congr_eq_of_isMassConservingOperator`,
  `isIndexKSaddlePoint_iff_of_isMassConservingOperator`.
-/

public section

noncomputable section

open scoped Finset InnerProductSpace Matrix MatrixOrder
open QuadraticMap

namespace Papers.arxiv_2607_12715

/-! ### 1. Restricted Hessian and Symmetric Model -/

section RestrictedHessian

variable {ι : Type*} [Fintype ι]

/-- Dimension of the weighted orthogonal complement
`(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ` for nonempty `ι`. -/
theorem finrank_orthoWeightSubspace [Nonempty ι] {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) :
    Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ =
      Fintype.card ι - 1 := by
  rw [← (zeroMeanEquivOrthogonal w hw_pos).toLinearEquiv.finrank_eq]
  exact finrank_zeroMeanSubspace hw_pos

variable [DecidableEq ι]

/-- The projected weighted Hessian `P_h ∘ ∇²F(u)` restricted to `zeroMeanSubspace w`. -/
def projHessianSub (w : ι → ℝ) (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : zeroMeanSubspace w →ₗ[ℝ] zeroMeanSubspace w :=
  ((massProj w).comp (wHessian w F u)).toLinearMap.restrict
    fun _ _ ↦ massProj_mem_zeroMeanSubspace hw_sum _

theorem projHessianSub_def (w : ι → ℝ) (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    projHessianSub w hw_sum F u =
      ((massProj w).comp (wHessian w F u)).toLinearMap.restrict
        fun _ _ ↦ massProj_mem_zeroMeanSubspace hw_sum _ := by rfl

@[simp, grind =]
theorem coe_projHessianSub_apply (w : ι → ℝ) (hw_sum : ∑ i, w i = 1)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) (v : zeroMeanSubspace w) :
    ((projHessianSub w hw_sum F u v : zeroMeanSubspace w) : EuclideanSpace ℝ ι) =
      massProj w (wHessian w F u v) := by rfl

/-- Pairing `v₁` with `projHessianSub w hw_sum F u v₂` under `wInner w` evaluates
`D²F(u)(v₂, v₁)`. -/
theorem wInner_projHessianSub_right {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (v₁ v₂ : zeroMeanSubspace w) :
    wInner w (v₁ : EuclideanSpace ℝ ι) (projHessianSub w hw_sum F u v₂) =
      fderiv ℝ (fderiv ℝ F) u v₂ v₁ := by
  rw [coe_projHessianSub_apply, ← wInner_massProj_left,
    massProj_apply_of_mem_zeroMeanSubspace v₁.2, wInner_comm,
    wInner_wHessian_eq_sndFDeriv hw_pos]

/-- For `C²` functions, `projHessianSub` is symmetric with respect to `wInner w`. -/
theorem wInner_projHessianSub_symm {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 2 F u) (v₁ v₂ : zeroMeanSubspace w) :
    wInner w (projHessianSub w hw_sum F u v₁ : EuclideanSpace ℝ ι) v₂ =
      wInner w (v₁ : EuclideanSpace ℝ ι) (projHessianSub w hw_sum F u v₂) := by
  rw [wInner_comm, wInner_projHessianSub_right hw_pos hw_sum,
    wInner_projHessianSub_right hw_pos hw_sum, hF.isSymmSndFDerivAt (by simp) v₁ v₂]

/-- The restriction of the `A`-induced Hessian `aHessian w A F u` to `zeroMeanSubspace w`. -/
def aHessianSub (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : zeroMeanSubspace w →ₗ[ℝ] zeroMeanSubspace w :=
  (aHessian w A F u).toLinearMap.restrict fun _ _ ↦ aHessian_mem_zeroMeanSubspace hA F u _

theorem aHessianSub_def (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    aHessianSub w A hA F u =
      (aHessian w A F u).toLinearMap.restrict
        fun _ _ ↦ aHessian_mem_zeroMeanSubspace hA F u _ := by rfl

@[simp, grind =]
theorem coe_aHessianSub_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (v : zeroMeanSubspace w) :
    ((aHessianSub w A hA F u v : zeroMeanSubspace w) : EuclideanSpace ℝ ι) =
      aHessian w A F u v := by rfl

/-- Factorization `aHessianSub = A₀ ∘ projHessianSub` on `zeroMeanSubspace w`. -/
theorem aHessianSub_eq_zeroMeanEquiv_comp_projHessianSub {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    aHessianSub w A hA F u =
      (zeroMeanEquiv w A hw_pos hA).toLinearMap.comp (projHessianSub w hw_sum F u) := by
  ext v i
  have hL : ((aHessianSub w A hA F u v : zeroMeanSubspace w) : EuclideanSpace ℝ ι) =
      aHessian w A F u v := coe_aHessianSub_apply w A hA F u v
  have hR : ((((zeroMeanEquiv w A hw_pos hA).toLinearMap.comp
      (projHessianSub w hw_sum F u)) v : zeroMeanSubspace w) : EuclideanSpace ℝ ι) =
      A (massProj w (wHessian w F u v)) := by
    rw [LinearMap.comp_apply]
    change (((zeroMeanEquiv w A hw_pos hA) (projHessianSub w hw_sum F u v) :
      zeroMeanSubspace w) : EuclideanSpace ℝ ι) = _
    rw [coe_zeroMeanEquiv_apply, coe_projHessianSub_apply]
  rw [hL, hR, aHessian_apply, hA.apply_massProj]

/-- The symmetric model of `aHessian w A F u` on
`(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ` obtained by conjugating
`aHessianSub w A hA F u` via `aMetricIso w A hw_pos hw_sum hA`. -/
def aHessianModel (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ →ₗ[ℝ]
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
  (aMetricIso w A hw_pos hw_sum hA).toLinearMap.comp
    ((aHessianSub w A hA F u).comp (aMetricIso w A hw_pos hw_sum hA).symm.toLinearMap)

theorem aHessianModel_def (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    aHessianModel w A hw_pos hw_sum hA F u =
      (aMetricIso w A hw_pos hw_sum hA).toLinearMap.comp
        ((aHessianSub w A hA F u).comp (aMetricIso w A hw_pos hw_sum hA).symm.toLinearMap) := by rfl

@[simp, grind =]
theorem aHessianModel_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (x : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    aHessianModel w A hw_pos hw_sum hA F u x =
      aMetricIso w A hw_pos hw_sum hA
        (aHessianSub w A hA F u ((aMetricIso w A hw_pos hw_sum hA).symm x)) := by rfl

/-- Left-pairing identity for `aHessianModel` with the second Fréchet derivative of `F`. -/
theorem inner_aHessianModel_left_eq_sndFDeriv (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (x y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ⟪aHessianModel w A hw_pos hw_sum hA F u x, y⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) u
        ((aMetricIso w A hw_pos hw_sum hA).symm x : EuclideanSpace ℝ ι)
        ((aMetricIso w A hw_pos hw_sum hA).symm y : EuclideanSpace ℝ ι) := by
  let e := aMetricIso w A hw_pos hw_sum hA
  conv_lhs => rhs; rw [← e.apply_symm_apply y]
  rw [aHessianModel_apply, inner_aMetricIso_apply, coe_aHessianSub_apply]
  exact aInner_aHessian_eq_sndFDeriv hw_pos hw_sum hA F u _ (e.symm y).2

/-- For `C²` functionals, `⟪x, aHessianModel ... y⟫_ℝ` equals the second Fréchet derivative of
`F` evaluated on `(aMetricIso ...).symm x` and `(aMetricIso ...).symm y`. -/
theorem inner_aHessianModel_eq_sndFDeriv (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (hF : ContDiffAt ℝ 2 F u)
    (x y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ⟪x, aHessianModel w A hw_pos hw_sum hA F u y⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) u
        ((aMetricIso w A hw_pos hw_sum hA).symm x : EuclideanSpace ℝ ι)
        ((aMetricIso w A hw_pos hw_sum hA).symm y : EuclideanSpace ℝ ι) := by
  rw [real_inner_comm,
    inner_aHessianModel_left_eq_sndFDeriv w A hw_pos hw_sum hA F u y x,
    hF.isSymmSndFDerivAt (by simp) _ _]

/-- When `F` is `C²` at `u`, `aHessianModel w A hw_pos hw_sum hA F u` is symmetric. -/
theorem isSymmetric_aHessianModel (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) (hF : ContDiffAt ℝ 2 F u) :
    (aHessianModel w A hw_pos hw_sum hA F u).IsSymmetric := by
  intro x y
  rw [inner_aHessianModel_left_eq_sndFDeriv,
    inner_aHessianModel_eq_sndFDeriv w A hw_pos hw_sum hA F u hF]

/-- `aHessianModel` is bijective if and only if `aHessianSub` is bijective. -/
theorem bijective_aHessianModel_iff (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    Function.Bijective (aHessianModel w A hw_pos hw_sum hA F u) ↔
      Function.Bijective (aHessianSub w A hA F u) := by
  let e := aMetricIso w A hw_pos hw_sum hA
  constructor
  · intro h
    have hcomp : aHessianSub w A hA F u =
        e.symm.toLinearMap ∘ (aHessianModel w A hw_pos hw_sum hA F u) ∘ e.toLinearMap := by
      ext v i; simp [e]
    rw [hcomp]
    exact (e.symm.bijective.comp h).comp e.bijective
  · intro h
    exact (e.bijective.comp h).comp e.symm.bijective

end RestrictedHessian

/-! ### 2. Index-k Saddle Points, Eigenbasis, and Quadratic-Form Characterizations -/

section RestrictedHessianQuad

variable {ι : Type*} [Fintype ι]

/-- The Hessian quadratic form of `F` at `u` restricted to `zeroMeanSubspace w`. -/
def restrictedHessianQuad (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    QuadraticForm ℝ (zeroMeanSubspace w) :=
  (TauCeti.hessianQuadraticForm F u).comp (zeroMeanSubspace w).subtype

theorem restrictedHessianQuad_def (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    restrictedHessianQuad w F u =
      (TauCeti.hessianQuadraticForm F u).comp (zeroMeanSubspace w).subtype := by rfl

@[simp, grind =]
theorem restrictedHessianQuad_apply (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (v : zeroMeanSubspace w) :
    restrictedHessianQuad w F u v = fderiv ℝ (fderiv ℝ F) u v v := by
  simp [restrictedHessianQuad]

end RestrictedHessianQuad

section SaddlePointDefinition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A point `u` is a nondegenerate index-`k` saddle point of `F` under the admissible
mass-conserving operator `A` when `F` is `C²` at `u`, `aGrad w A F u = 0`, `aHessianSub w A hA F u`
is bijective, and `aHessianModel w A ... F u` has `k` negative eigenvalues. -/
structure IsIndexKSaddlePoint (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ) (u : EuclideanSpace ℝ ι) : Prop where
  /-- `F` is twice continuously differentiable at `u`. -/
  contDiffAt : ContDiffAt ℝ 2 F u
  /-- The `A`-induced gradient of `F` vanishes at `u`. -/
  aGrad_eq_zero : aGrad w A F u = 0
  /-- The restricted `A`-induced Hessian is bijective on `zeroMeanSubspace w`. -/
  hess_bijective : Function.Bijective (aHessianSub w A hA F u)
  /-- The symmetric model of `aHessian w A F u` has `k` strictly negative eigenvalues. -/
  neg_eig_count :
    #{i | (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u contDiffAt).eigenvalues
      (rfl : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = _) i < 0} =
      k

/-- Unfolding equivalence for `IsIndexKSaddlePoint`. -/
theorem isIndexKSaddlePoint_iff (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ) (u : EuclideanSpace ℝ ι) :
    IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u ↔
      ∃ hF : ContDiffAt ℝ 2 F u, aGrad w A F u = 0 ∧
        Function.Bijective (aHessianSub w A hA F u) ∧
        #{i | (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF).eigenvalues
          (rfl : Module.finrank ℝ
            (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = _) i < 0} = k :=
  ⟨fun h ↦ ⟨h.contDiffAt, h.aGrad_eq_zero, h.hess_bijective, h.neg_eig_count⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end SaddlePointDefinition

section SpectralAndQuadBridge

private lemma card_eigenvalues_lt_zero_of_toMatrix {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype κ] [DecidableEq κ]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (b : OrthonormalBasis κ ℝ E) :
    #{i : Fin (Module.finrank ℝ E) | hT.eigenvalues rfl i < 0} =
      ((LinearMap.isHermitian_toMatrix_iff b).mpr hT).negInertia := by
  let M := T.toMatrix b.toBasis b.toBasis
  have hM : M.IsHermitian := (LinearMap.isHermitian_toMatrix_iff b).mpr hT
  have hroots : Multiset.map hM.eigenvalues Finset.univ.val =
      Multiset.map (hT.eigenvalues rfl) Finset.univ.val := by
    have h1 := hM.roots_charpoly_eq_eigenvalues
    have h2 := hT.roots_charpoly_eq_eigenvalues rfl
    rw [T.charpoly_toMatrix b.toBasis, h2] at h1
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Function.comp_def] using h1.symm
  have hcard := congrArg (fun s ↦ Multiset.card (Multiset.filter (fun x : ℝ ↦ x < 0) s)) hroots
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def] at hcard
  rw [hM.negInertia_def]
  exact hcard.symm

private lemma card_eigenvalues_lt_zero_of_diagonal_toMatrix {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype κ] [DecidableEq κ]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (b : OrthonormalBasis κ ℝ E) {lam : κ → ℝ}
    (hdiag : T.toMatrix b.toBasis b.toBasis = Matrix.diagonal lam) :
    #{i : Fin (Module.finrank ℝ E) | hT.eigenvalues rfl i < 0} = #{j : κ | lam j < 0} := by
  rw [card_eigenvalues_lt_zero_of_toMatrix hT b]
  have hM : (T.toMatrix b.toBasis b.toBasis).IsHermitian :=
    (LinearMap.isHermitian_toMatrix_iff b).mpr hT
  have hd : (Matrix.diagonal lam).IsHermitian := Matrix.isHermitian_diagonal lam
  rw [Matrix.IsHermitian.negInertia_congr_eq hdiag hM hd]
  simp

private lemma inner_self_eq_toQuadraticForm'_toMatrix {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] [DecidableEq κ]
    (T : E →ₗ[ℝ] E) (b : OrthonormalBasis κ ℝ E) (x : κ → ℝ) :
    ⟪b.repr.symm (WithLp.toLp 2 x), T (b.repr.symm (WithLp.toLp 2 x))⟫_ℝ =
      (T.toMatrix b.toBasis b.toBasis).toQuadraticForm' x := by
  let y := b.repr.symm (WithLp.toLp 2 x)
  have hrepr : (b.repr y).ofLp = x := congrArg WithLp.ofLp (b.repr.apply_symm_apply _)
  have hmv : T.toMatrix b.toBasis b.toBasis *ᵥ x = (b.repr (T y)).ofLp := by
    have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T y
    have h1 : ⇑(b.toBasis.repr y) = x := by
      ext i; rw [b.coe_toBasis_repr_apply]; exact congrFun hrepr i
    have h2 : ⇑(b.toBasis.repr (T y)) = (b.repr (T y)).ofLp := by
      ext i; rw [b.coe_toBasis_repr_apply]
    rwa [h1, h2] at h
  rw [← b.repr.inner_map_map y (T y), EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    hrepr, ← hmv, dotProduct_comm, Matrix.toQuadraticForm'_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative inertia of the matrix of `aHessianModel` in any orthonormal basis equals the negative
eigenvalue count of `aHessianModel`. -/
theorem negInertia_toMatrix_aHessianModel_eq_card_lt_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (hF : ContDiffAt ℝ 2 F u)
    (b₀ : OrthonormalBasis κ ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ((LinearMap.isHermitian_toMatrix_iff b₀).mpr
        (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF)).negInertia =
      #{i | (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF).eigenvalues
        (rfl : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = _) i <
        0} :=
  (card_eigenvalues_lt_zero_of_toMatrix
    (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF) b₀).symm

/-- For `C²` functionals, `QuadraticMap.sigNeg (restrictedHessianQuad w F u)` equals the negative
eigenvalue count of `aHessianModel`. -/
theorem sigNeg_restrictedHessianQuad_eq_card_eigenvalues_lt_zero (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (hF : ContDiffAt ℝ 2 F u) :
    sigNeg (restrictedHessianQuad w F u) =
      #{i | (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF).eigenvalues
        (rfl : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = _) i <
        0} := by
  let hS := isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF
  let e := aMetricIso w A hw_pos hw_sum hA
  let b := hS.eigenvectorBasis rfl
  let Φ : (Fin (Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) → ℝ) ≃ₗ[ℝ]
      zeroMeanSubspace w :=
    (WithLp.linearEquiv 2 ℝ _).symm.trans (b.repr.symm.toLinearEquiv.trans e.symm.toLinearEquiv)
  have hequiv : (restrictedHessianQuad w F u).Equivalent
      (weightedSumSquares ℝ (hS.eigenvalues rfl)) := by
    refine ⟨{ toLinearEquiv := Φ.symm, map_app' := fun v ↦ ?_ }⟩
    conv_rhs => rw [← Φ.apply_symm_apply v]
    rw [restrictedHessianQuad_apply]
    change weightedSumSquares ℝ (hS.eigenvalues rfl) (Φ.symm v) =
      fderiv ℝ (fderiv ℝ F) u (e.symm (b.repr.symm (WithLp.toLp 2 (Φ.symm v))))
        (e.symm (b.repr.symm (WithLp.toLp 2 (Φ.symm v))))
    rw [← inner_aHessianModel_eq_sndFDeriv w A hw_pos hw_sum hA F u hF,
      inner_self_eq_toQuadraticForm'_toMatrix, hS.toMatrix_eigenvectorBasis rfl,
      Matrix.toQuadraticForm'_diagonal]
    rfl
  rw [hequiv.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]

/-- **Spectral characterization of `IsIndexKSaddlePoint`**: for `[Nonempty ι]` and any
`aInner`-orthonormal eigenbasis `(v, lam)` of `aHessian w A F u` on `zeroMeanSubspace w`,
`u` is an index-`k` saddle point iff `F` is `C²` at `u`, `aGrad w A F u = 0`, every `lam i ≠ 0`,
and exactly `k` eigenvalues `lam i` are strictly negative. -/
theorem isIndexKSaddlePoint_iff_eigenbasis [Nonempty ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ ι) {v : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ i, v i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0)
    (hv_eig : ∀ i, aHessian w A F u (v i) = lam i • v i) :
    IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u ↔
      ContDiffAt ℝ 2 F u ∧ aGrad w A F u = 0 ∧ (∀ i, lam i ≠ 0) ∧ #{i | lam i < 0} = k := by
  let e := aMetricIso w A hw_pos hw_sum hA
  let w₀ : Fin (Fintype.card ι - 1) → (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
    fun i ↦ e ⟨v i, hv_mem i⟩
  have hw₀ : Orthonormal ℝ w₀ := orthonormal_iff_ite.mpr fun i j ↦ by
    dsimp only [w₀]; rw [inner_aMetricIso_apply]; exact hv_orth i j
  have hcard : Fintype.card (Fin (Fintype.card ι - 1)) =
      Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ := by
    rw [Fintype.card_fin, finrank_orthoWeightSubspace hw_pos]
  let bas := basisOfLinearIndependentOfCardEqFinrank' w₀ hw₀.linearIndependent hcard
  have hw₀' : Orthonormal ℝ bas := by
    dsimp only [bas]; rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact hw₀
  let b₀ := bas.toOrthonormalBasis hw₀'
  have hb₀ : ∀ i, b₀ i = w₀ i := fun i ↦ by
    change (bas.toOrthonormalBasis hw₀' : Fin (Fintype.card ι - 1) → _) i = w₀ i
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  have heig_model : ∀ i, aHessianModel w A hw_pos hw_sum hA F u (b₀ i) = lam i • b₀ i := fun i ↦ by
    rw [hb₀ i]
    dsimp only [w₀]
    rw [aHessianModel_apply, e.symm_apply_apply]
    have hsub : aHessianSub w A hA F u ⟨v i, hv_mem i⟩ = lam i • ⟨v i, hv_mem i⟩ := by
      ext j; simpa using congrArg (fun z : EuclideanSpace ℝ ι ↦ z j) (hv_eig i)
    rw [hsub, map_smul]
  have hdiag : (aHessianModel w A hw_pos hw_sum hA F u).toMatrix b₀.toBasis b₀.toBasis =
      Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, b₀.coe_toBasis, heig_model j, map_smul,
      Finsupp.smul_apply, smul_eq_mul, b₀.coe_toBasis_repr_apply, b₀.repr_self]
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hij : i = j <;> simp [hij]
  have hbij_iff : Function.Bijective (aHessianSub w A hA F u) ↔ ∀ i, lam i ≠ 0 := by
    rw [← bijective_aHessianModel_iff w A hw_pos hw_sum hA F u]
    constructor
    · intro hbij i hlam
      have h0 : aHessianModel w A hw_pos hw_sum hA F u (b₀ i) = 0 := by
        rw [heig_model i, hlam, zero_smul]
      exact b₀.orthonormal.ne_zero i (hbij.1 (h0.trans (map_zero _).symm))
    · intro hlam
      have hinj : Function.Injective (aHessianModel w A hw_pos hw_sum hA F u) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        rw [← b₀.sum_repr' x]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hcoeff : b₀.repr x i * lam i = 0 := by
          calc b₀.repr x i * lam i
              = ∑ j, (b₀.repr x j * lam j) * (if i = j then 1 else 0) := by
                  simp [Finset.sum_ite_eq]
            _ = ⟪b₀ i, aHessianModel w A hw_pos hw_sum hA F u x⟫_ℝ := by
                  conv_rhs => rw [← b₀.sum_repr' x, map_sum]
                  simp_rw [map_smul, heig_model, inner_sum, inner_smul_right,
                    orthonormal_iff_ite.mp b₀.orthonormal]
                  refine Finset.sum_congr rfl fun j _ ↦ by rw [b₀.repr_apply_apply]; ring
            _ = 0 := by rw [hx, inner_zero_right]
        rw [b₀.repr_apply_apply] at hcoeff
        rw [(mul_eq_zero.mp hcoeff).resolve_right (hlam i), zero_smul]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  constructor
  · intro h
    refine ⟨h.contDiffAt, h.aGrad_eq_zero, hbij_iff.mp h.hess_bijective, ?_⟩
    rw [← card_eigenvalues_lt_zero_of_diagonal_toMatrix
      (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u h.contDiffAt) b₀ hdiag]
    exact h.neg_eig_count
  · rintro ⟨hF, hgrad, hlam, hcard_neg⟩
    refine ⟨hF, hgrad, hbij_iff.mpr hlam, ?_⟩
    rw [card_eigenvalues_lt_zero_of_diagonal_toMatrix
      (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF) b₀ hdiag]
    exact hcard_neg

/-- **Quadratic-form characterization of `IsIndexKSaddlePoint`**: `u` is an index-`k` saddle
point under `A` iff `F` is `C²` at `u`, `aGrad w A F u = 0`, `aHessianSub w A hA F u` is
bijective, and `QuadraticMap.sigNeg (restrictedHessianQuad w F u) = k`. -/
theorem isIndexKSaddlePoint_iff_sigNeg (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ ι) :
    IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u ↔
      ContDiffAt ℝ 2 F u ∧ aGrad w A F u = 0 ∧ Function.Bijective (aHessianSub w A hA F u) ∧
        sigNeg (restrictedHessianQuad w F u) = k := by
  constructor
  · intro h
    refine ⟨h.contDiffAt, h.aGrad_eq_zero, h.hess_bijective, ?_⟩
    rw [sigNeg_restrictedHessianQuad_eq_card_eigenvalues_lt_zero w A hw_pos hw_sum hA F u
      h.contDiffAt]
    exact h.neg_eig_count
  · rintro ⟨hF, hgrad, hbij, hsig⟩
    refine ⟨hF, hgrad, hbij, ?_⟩
    rw [← sigNeg_restrictedHessianQuad_eq_card_eigenvalues_lt_zero w A hw_pos hw_sum hA F u hF]
    exact hsig

end SpectralAndQuadBridge

/-! ### 3. Theorem 5: Equilibrium Equivalence Across Mass-Conserving Operators -/

section OrthoWeightOperator

variable {ι : Type*} [Fintype ι]

/-- The restricted admissible operator `A₀` transported across `zeroMeanEquivOrthogonal` onto
`(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`. -/
def orthoWeightOp (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) :
    (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ →ₗ[ℝ]
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
  (zeroMeanEquivOrthogonal w hw_pos).toLinearMap.comp
    ((zeroMeanEquiv w A hw_pos hA).toLinearMap.comp
      (zeroMeanEquivOrthogonal w hw_pos).symm.toLinearMap)

theorem orthoWeightOp_def (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) :
    orthoWeightOp w A hw_pos hA =
      (zeroMeanEquivOrthogonal w hw_pos).toLinearMap.comp
        ((zeroMeanEquiv w A hw_pos hA).toLinearMap.comp
          (zeroMeanEquivOrthogonal w hw_pos).symm.toLinearMap) := by rfl

@[simp, grind =]
theorem orthoWeightOp_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A)
    (x : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    orthoWeightOp w A hw_pos hA x =
      zeroMeanEquivOrthogonal w hw_pos
        (zeroMeanEquiv w A hw_pos hA ((zeroMeanEquivOrthogonal w hw_pos).symm x)) := by rfl

private theorem inner_orthoWeightOp_eq (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hA : IsMassConservingOperator w A)
    (x y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ⟪x, orthoWeightOp w A hw_pos hA y⟫_ℝ =
      wInner w ((zeroMeanEquivOrthogonal w hw_pos).symm x : EuclideanSpace ℝ ι)
        (A ((zeroMeanEquivOrthogonal w hw_pos).symm y)) := by
  let Φ₀ := zeroMeanEquivOrthogonal w hw_pos
  conv_lhs => lhs; rw [← Φ₀.apply_symm_apply x]
  change ⟪(Φ₀ (Φ₀.symm x) : EuclideanSpace ℝ ι),
    (Φ₀ (zeroMeanEquiv w A hw_pos hA (Φ₀.symm y)) : EuclideanSpace ℝ ι)⟫_ℝ = _
  rw [coe_zeroMeanEquivOrthogonal_apply, coe_zeroMeanEquivOrthogonal_apply,
    inner_weightedL2Equiv, coe_zeroMeanEquiv_apply]

/-- `orthoWeightOp` is symmetric on `(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`. -/
theorem isSymmetric_orthoWeightOp (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) :
    (orthoWeightOp w A hw_pos hA).IsSymmetric := by
  intro x y
  rw [real_inner_comm, inner_orthoWeightOp_eq, inner_orthoWeightOp_eq, ← hA.symm, wInner_comm]

/-- `orthoWeightOp` is strictly positive definite on
`(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`. -/
theorem inner_self_orthoWeightOp_pos (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hA : IsMassConservingOperator w A)
    {x : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ} (hx : x ≠ 0) :
    0 < ⟪x, orthoWeightOp w A hw_pos hA x⟫_ℝ := by
  rw [inner_orthoWeightOp_eq]
  have hsymm_ne : (zeroMeanEquivOrthogonal w hw_pos).symm x ≠ 0 := fun h0 ↦
    hx ((zeroMeanEquivOrthogonal w hw_pos).symm.injective (h0.trans (map_zero _).symm))
  simpa [coe_restrictZeroMean_apply] using wInner_self_restrictZeroMean_pos hw_pos A hA hsymm_ne

/-- In any orthonormal basis of `(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`, the
matrix of `orthoWeightOp` is positive definite. -/
theorem posDef_toMatrix_orthoWeightOp {κ : Type*} [Fintype κ] [DecidableEq κ] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hA : IsMassConservingOperator w A)
    (b₀ : OrthonormalBasis κ ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ((orthoWeightOp w A hw_pos hA).toMatrix b₀.toBasis b₀.toBasis).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((LinearMap.isHermitian_toMatrix_iff b₀).mpr (isSymmetric_orthoWeightOp w A hw_pos hA))
    fun z hz ↦ ?_
  rw [star_trivial, ← Matrix.toQuadraticForm'_apply,
    ← inner_self_eq_toQuadraticForm'_toMatrix (orthoWeightOp w A hw_pos hA) b₀ z]
  have hy_ne : b₀.repr.symm (WithLp.toLp 2 z) ≠ 0 := fun h0 ↦ hz <| by
    have h1 := congrArg b₀.repr h0
    rw [b₀.repr.apply_symm_apply, map_zero] at h1
    ext i; exact congrArg (fun u : EuclideanSpace ℝ κ ↦ u i) h1
  exact inner_self_orthoWeightOp_pos w A hw_pos hA hy_ne

end OrthoWeightOperator

section EquilibriumEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Critical-point equivalence across any two admissible mass-conserving operators `L` and `T`:
`aGrad w L F u = 0 ↔ aGrad w T F u = 0`. -/
theorem aGrad_eq_zero_iff_of_isMassConservingOperator {w : ι → ℝ}
    {L T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hL : IsMassConservingOperator w L)
    (hT : IsMassConservingOperator w T) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    aGrad w L F u = 0 ↔ aGrad w T F u = 0 := by
  rw [aGrad_eq_zero_iff_wGrad_eq_const hL, aGrad_eq_zero_iff_wGrad_eq_const hT]

/-- Nondegeneracy equivalence across any two admissible mass-conserving operators `L` and `T`:
`aHessianSub w L hL F u` is bijective iff `aHessianSub w T hT F u` is bijective. -/
theorem bijective_aHessianSub_iff_of_isMassConservingOperator {w : ι → ℝ}
    {L T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hL : IsMassConservingOperator w L)
    (hT : IsMassConservingOperator w T) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    Function.Bijective (aHessianSub w L hL F u) ↔
      Function.Bijective (aHessianSub w T hT F u) := by
  rw [aHessianSub_eq_zeroMeanEquiv_comp_projHessianSub hw_pos hw_sum hL,
    aHessianSub_eq_zeroMeanEquiv_comp_projHessianSub hw_pos hw_sum hT]
  change Function.Bijective ((zeroMeanEquiv w L hw_pos hL) ∘ projHessianSub w hw_sum F u) ↔
    Function.Bijective ((zeroMeanEquiv w T hw_pos hT) ∘ projHessianSub w hw_sum F u)
  rw [(zeroMeanEquiv w L hw_pos hL).bijective.of_comp_iff',
    (zeroMeanEquiv w T hw_pos hT).bijective.of_comp_iff']

/-- The projected weighted Hessian `projHessianSub w hw_sum F u` transported across
`zeroMeanEquivOrthogonal` onto `(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`. -/
def orthoProjHessianOp (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ →ₗ[ℝ]
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
  (zeroMeanEquivOrthogonal w hw_pos).toLinearMap.comp
    ((projHessianSub w hw_sum F u).comp (zeroMeanEquivOrthogonal w hw_pos).symm.toLinearMap)

theorem orthoProjHessianOp_def (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    orthoProjHessianOp w hw_pos hw_sum F u =
      (zeroMeanEquivOrthogonal w hw_pos).toLinearMap.comp
        ((projHessianSub w hw_sum F u).comp
          (zeroMeanEquivOrthogonal w hw_pos).symm.toLinearMap) := by rfl

@[simp, grind =]
theorem orthoProjHessianOp_apply (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (x : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    orthoProjHessianOp w hw_pos hw_sum F u x =
      zeroMeanEquivOrthogonal w hw_pos
        (projHessianSub w hw_sum F u ((zeroMeanEquivOrthogonal w hw_pos).symm x)) := by rfl

private theorem inner_orthoProjHessianOp_eq (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (x y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ⟪x, orthoProjHessianOp w hw_pos hw_sum F u y⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) u
        ((zeroMeanEquivOrthogonal w hw_pos).symm y : EuclideanSpace ℝ ι)
        ((zeroMeanEquivOrthogonal w hw_pos).symm x : EuclideanSpace ℝ ι) := by
  let Φ₀ := zeroMeanEquivOrthogonal w hw_pos
  conv_lhs => lhs; rw [← Φ₀.apply_symm_apply x]
  change ⟪(Φ₀ (Φ₀.symm x) : EuclideanSpace ℝ ι),
    (Φ₀ (projHessianSub w hw_sum F u (Φ₀.symm y)) : EuclideanSpace ℝ ι)⟫_ℝ = _
  rw [coe_zeroMeanEquivOrthogonal_apply, coe_zeroMeanEquivOrthogonal_apply,
    inner_weightedL2Equiv]
  exact wInner_projHessianSub_right hw_pos hw_sum F u _ _

/-- When `F` is `C²` at `u`, `orthoProjHessianOp` is symmetric on
`(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`. -/
theorem isSymmetric_orthoProjHessianOp (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (hF : ContDiffAt ℝ 2 F u) :
    (orthoProjHessianOp w hw_pos hw_sum F u).IsSymmetric := by
  intro x y
  rw [real_inner_comm, inner_orthoProjHessianOp_eq, inner_orthoProjHessianOp_eq,
    hF.isSymmSndFDerivAt (by simp) _ _]

/-- In any orthonormal basis of `(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`, the
matrix of `orthoProjHessianOp` is Hermitian (symmetric) when `F` is `C²` at `u`. -/
theorem isHermitian_toMatrix_orthoProjHessianOp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (hF : ContDiffAt ℝ 2 F u)
    (b₀ : OrthonormalBasis κ ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ((orthoProjHessianOp w hw_pos hw_sum F u).toMatrix b₀.toBasis b₀.toBasis).IsHermitian :=
  (LinearMap.isHermitian_toMatrix_iff b₀).mpr
    (isSymmetric_orthoProjHessianOp w hw_pos hw_sum F u hF)

private lemma sqrt_transpose_real {κ : Type*} [Fintype κ]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix κ κ ℝ) IsSelfAdjoint]
    (M : Matrix κ κ ℝ) : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq

/-- Matrix congruence bridge: in any orthonormal basis `b₀` of
`(Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ`, the negative inertia of the
matrix of `aHessianModel w A ... F u` equals the negative inertia of
`CFC.sqrt M_A * M_H * CFC.sqrt M_A`. -/
theorem negInertia_toMatrix_aHessianModel_eq_negInertia_sqrt_congr {κ : Type*} [Fintype κ]
    [DecidableEq κ] (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) (hF : ContDiffAt ℝ 2 F u)
    (b₀ : OrthonormalBasis κ ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    let M_A := (orthoWeightOp w A hw_pos hA).toMatrix b₀.toBasis b₀.toBasis
    let hM_H := isHermitian_toMatrix_orthoProjHessianOp w hw_pos hw_sum F u hF b₀
    ((LinearMap.isHermitian_toMatrix_iff b₀).mpr
        (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF)).negInertia =
      (Matrix.isHermitian_sqrt_mul_mul_sqrt M_A hM_H).negInertia := by
  intro M_A hM_H
  let M_H := (orthoProjHessianOp w hw_pos hw_sum F u).toMatrix b₀.toBasis b₀.toBasis
  let Φ₀ := zeroMeanEquivOrthogonal w hw_pos
  let e := aMetricIso w A hw_pos hw_sum hA
  let U : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ ≃ₗ[ℝ]
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
    e.symm.toLinearEquiv.trans Φ₀.toLinearEquiv
  let P := U.toLinearMap.toMatrix b₀.toBasis b₀.toBasis
  have hP_unit : IsUnit P.det := by
    have hmul : P * U.symm.toLinearMap.toMatrix b₀.toBasis b₀.toBasis = 1 := by
      rw [← LinearMap.toMatrix_comp, show U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id
        by ext x; simp [U], LinearMap.toMatrix_id]
    exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  have hop_eq : aHessianModel w A hw_pos hw_sum hA F u =
      U.toLinearMap.adjoint.comp ((orthoProjHessianOp w hw_pos hw_sum F u).comp U.toLinearMap) := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      inner_aHessianModel_eq_sndFDeriv _ _ _ _ _ _ _ hF, inner_orthoProjHessianOp_eq,
      hF.isSymmSndFDerivAt (by simp)]
    simp only [U, e, Φ₀, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.symm_apply_apply]
  have hmat_eq : (aHessianModel w A hw_pos hw_sum hA F u).toMatrix b₀.toBasis b₀.toBasis =
      Pᵀ * M_H * P := by
    rw [hop_eq, LinearMap.toMatrix_comp b₀.toBasis b₀.toBasis b₀.toBasis,
      LinearMap.toMatrix_comp b₀.toBasis b₀.toBasis b₀.toBasis,
      LinearMap.toMatrix_adjoint b₀ b₀, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mul_assoc]
  have hS_unit : IsUnit (CFC.sqrt M_A).det :=
    (posDef_toMatrix_orthoWeightOp w A hw_pos hA b₀).posDef_cfcSqrt.2
  have hcongr1 := Matrix.IsHermitian.negInertia_transpose_mul_mul (C := P) hP_unit hM_H
  have hcongr2 := Matrix.IsHermitian.negInertia_transpose_mul_mul (C := CFC.sqrt M_A) hS_unit hM_H
  rw [Matrix.IsHermitian.negInertia_congr_eq hmat_eq
      ((LinearMap.isHermitian_toMatrix_iff b₀).mpr
        (isSymmetric_aHessianModel w A hw_pos hw_sum hA F u hF))
      (Matrix.isHermitian_transpose_mul_mul P hM_H), hcongr1, ← hcongr2]
  exact Matrix.IsHermitian.negInertia_congr_eq (by rw [sqrt_transpose_real M_A]) _ _

/-- **Sylvester congruence bridge for Theorem 5**: for any two admissible mass-conserving
operators `L` and `T`, the normalized congruence matrices `M_L^{1/2} M_H M_L^{1/2}` and
`M_T^{1/2} M_H M_T^{1/2}` are congruent by the invertible matrix `C = M_T^{-1/2} M_L^{1/2}`,
hence have identical negative inertia by `Matrix.IsHermitian.negInertia_transpose_mul_mul`. -/
theorem negInertia_sqrt_congr_eq_of_isMassConservingOperator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) {L T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hL : IsMassConservingOperator w L)
    (hT : IsMassConservingOperator w T) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (hF : ContDiffAt ℝ 2 F u)
    (b₀ : OrthonormalBasis κ ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    let M_L := (orthoWeightOp w L hw_pos hL).toMatrix b₀.toBasis b₀.toBasis
    let M_T := (orthoWeightOp w T hw_pos hT).toMatrix b₀.toBasis b₀.toBasis
    let M_H := (orthoProjHessianOp w hw_pos hw_sum F u).toMatrix b₀.toBasis b₀.toBasis
    let hM_H := isHermitian_toMatrix_orthoProjHessianOp w hw_pos hw_sum F u hF b₀
    let C : Matrix κ κ ℝ := (CFC.sqrt M_T)⁻¹ * CFC.sqrt M_L
    IsUnit C.det ∧
      Cᵀ * (CFC.sqrt M_T * M_H * CFC.sqrt M_T) * C = CFC.sqrt M_L * M_H * CFC.sqrt M_L ∧
      (Matrix.isHermitian_sqrt_mul_mul_sqrt M_L hM_H).negInertia =
        (Matrix.isHermitian_sqrt_mul_mul_sqrt M_T hM_H).negInertia := by
  intro M_L M_T M_H hM_H C
  have hSL_det : IsUnit (CFC.sqrt M_L).det :=
    (posDef_toMatrix_orthoWeightOp w L hw_pos hL b₀).posDef_cfcSqrt.2
  have hST_det : IsUnit (CFC.sqrt M_T).det :=
    (posDef_toMatrix_orthoWeightOp w T hw_pos hT b₀).posDef_cfcSqrt.2
  have hC_det : IsUnit C.det := by
    dsimp only [C]
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hST_det).mul hSL_det
  have hST_inv_tr : ((CFC.sqrt M_T)⁻¹)ᵀ = (CFC.sqrt M_T)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, sqrt_transpose_real M_T]
  have hcongr : Cᵀ * (CFC.sqrt M_T * M_H * CFC.sqrt M_T) * C =
      CFC.sqrt M_L * M_H * CFC.sqrt M_L := by
    calc Cᵀ * (CFC.sqrt M_T * M_H * CFC.sqrt M_T) * C
        = (CFC.sqrt M_L * (CFC.sqrt M_T)⁻¹) * (CFC.sqrt M_T * M_H * CFC.sqrt M_T) *
            ((CFC.sqrt M_T)⁻¹ * CFC.sqrt M_L) := by
          dsimp only [C]
          rw [Matrix.transpose_mul, sqrt_transpose_real M_L, hST_inv_tr]
      _ = CFC.sqrt M_L * (((CFC.sqrt M_T)⁻¹ * CFC.sqrt M_T) * M_H *
            (CFC.sqrt M_T * (CFC.sqrt M_T)⁻¹)) * CFC.sqrt M_L := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt M_L * M_H * CFC.sqrt M_L := by
          rw [Matrix.nonsing_inv_mul _ hST_det, Matrix.mul_nonsing_inv _ hST_det,
            Matrix.one_mul, Matrix.mul_one]
  refine ⟨hC_det, hcongr, ?_⟩
  have hinert := Matrix.IsHermitian.negInertia_transpose_mul_mul hC_det
    (Matrix.isHermitian_sqrt_mul_mul_sqrt M_T hM_H)
  rwa [Matrix.IsHermitian.negInertia_congr_eq hcongr
    (Matrix.isHermitian_transpose_mul_mul C (Matrix.isHermitian_sqrt_mul_mul_sqrt M_T hM_H))
    (Matrix.isHermitian_sqrt_mul_mul_sqrt M_L hM_H)] at hinert

/-- **Theorem 5 (`cas-sc-template.tex:578-581`)**: for any two admissible mass-conserving
operators `L` and `T` with respect to positive weights `w` summing to `1`, a point `u` is an
index-`k` saddle point of `F` under `⟨·, ·⟩_L` if and only if it is an index-`k` saddle point
of `F` under `⟨·, ·⟩_T`. -/
theorem isIndexKSaddlePoint_iff_of_isMassConservingOperator {w : ι → ℝ}
    {L T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hL : IsMassConservingOperator w L)
    (hT : IsMassConservingOperator w T) (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ ι) :
    IsIndexKSaddlePoint w L hw_pos hw_sum hL F k u ↔
      IsIndexKSaddlePoint w T hw_pos hw_sum hT F k u := by
  let b₀ := stdOrthonormalBasis ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ
  have hcount : ∀ hF : ContDiffAt ℝ 2 F u,
      #{i | (isSymmetric_aHessianModel w L hw_pos hw_sum hL F u hF).eigenvalues
          (rfl : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = _) i <
          0} =
        #{i | (isSymmetric_aHessianModel w T hw_pos hw_sum hT F u hF).eigenvalues
          (rfl : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = _) i <
          0} := fun hF ↦ by
    rw [← negInertia_toMatrix_aHessianModel_eq_card_lt_zero w L hw_pos hw_sum hL F u hF b₀,
      ← negInertia_toMatrix_aHessianModel_eq_card_lt_zero w T hw_pos hw_sum hT F u hF b₀,
      negInertia_toMatrix_aHessianModel_eq_negInertia_sqrt_congr w L hw_pos hw_sum hL F u hF b₀,
      negInertia_toMatrix_aHessianModel_eq_negInertia_sqrt_congr w T hw_pos hw_sum hT F u hF b₀]
    exact (negInertia_sqrt_congr_eq_of_isMassConservingOperator w hw_pos hw_sum hL hT F u hF b₀).2.2
  rw [isIndexKSaddlePoint_iff, isIndexKSaddlePoint_iff]
  refine exists_congr fun hF ↦ ?_
  rw [aGrad_eq_zero_iff_of_isMassConservingOperator hL hT,
    bijective_aHessianSub_iff_of_isMassConservingOperator hw_pos hw_sum hL hT, hcount hF]

end EquilibriumEquivalence

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 3` -/

section Witnesses

private def finThreeCoordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ({ toFun := fun u ↦ u i
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private lemma finThreeCoordCLM_apply (i : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) :
    finThreeCoordCLM i u = u i := rfl

private def finThreeHessBilin :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  ({ toFun := fun u ↦ u 0 • finThreeCoordCLM 0 - u 1 • finThreeCoordCLM 1
     map_add' := fun u v ↦ by ext w; simp; ring
     map_smul' := fun c u ↦ by ext w; simp; ring } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toContinuousLinearMap

@[simp]
private lemma finThreeHessBilin_apply_apply (u w : EuclideanSpace ℝ (Fin 3)) :
    finThreeHessBilin u w = u 0 * w 0 - u 1 * w 1 := by
  change (u 0 • finThreeCoordCLM 0 - u 1 • finThreeCoordCLM 1) w = _
  simp

/-- Explicit indefinite quadratic functional `F(u) = (1 / 2) * (u 0 ^ 2 - u 1 ^ 2)` on
`EuclideanSpace ℝ (Fin 3)` having a nondegenerate index-`1` saddle point at `0`. -/
def finThreeIndefiniteQuad (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (u 0 ^ 2 - u 1 ^ 2)

theorem finThreeIndefiniteQuad_def (u : EuclideanSpace ℝ (Fin 3)) :
    finThreeIndefiniteQuad u = (1 / 2 : ℝ) * (u 0 ^ 2 - u 1 ^ 2) := by rfl

private theorem hasFDerivAt_finThreeIndefiniteQuad (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt finThreeIndefiniteQuad (finThreeHessBilin u) u := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (finThreeCoordCLM 0 x) ^ 2)
      ((2 * u 0) • finThreeCoordCLM 0) u := by
    have hp := ((finThreeCoordCLM 0).hasFDerivAt (x := u)).pow 2
    simpa [finThreeCoordCLM_apply] using hp
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (finThreeCoordCLM 1 x) ^ 2)
      ((2 * u 1) • finThreeCoordCLM 1) u := by
    have hp := ((finThreeCoordCLM 1).hasFDerivAt (x := u)).pow 2
    simpa [finThreeCoordCLM_apply] using hp
  have hsub := (h0.sub h1).const_mul (1 / 2 : ℝ)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, smul_eq_mul, finThreeCoordCLM_apply,
    finThreeHessBilin_apply_apply]
  ring

private theorem contDiff_finThreeIndefiniteQuad :
    ContDiff ℝ 2 finThreeIndefiniteQuad := by
  have hfun : finThreeIndefiniteQuad =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * ((finThreeCoordCLM 0 x) ^ 2 - (finThreeCoordCLM 1 x) ^ 2) := rfl
  rw [hfun]
  exact contDiff_const.mul
    (((finThreeCoordCLM 0).contDiff.pow 2).sub ((finThreeCoordCLM 1).contDiff.pow 2))

private theorem fderiv_fderiv_finThreeIndefiniteQuad_zero (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ finThreeIndefiniteQuad) 0 v w = v 0 * w 0 - v 1 * w 1 := by
  have hfd : fderiv ℝ finThreeIndefiniteQuad = ⇑finThreeHessBilin :=
    funext fun u ↦ (hasFDerivAt_finThreeIndefiniteQuad u).fderiv
  rw [hfd, finThreeHessBilin.fderiv, finThreeHessBilin_apply_apply]

private def zeroMeanEquivFinTwo (w : Fin 3 → ℝ) (hw_pos : ∀ i, 0 < w i) :
    zeroMeanSubspace w ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.1 0, v.1 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun a := ⟨WithLp.toLp 2 ![a 0, a 1, -(w 0 * a 0 + w 1 * a 1) / w 2], by
    rw [mem_zeroMeanSubspace_iff_wMean, wMean_eq_sum, Fin.sum_univ_three]
    change w 0 * a 0 + w 1 * a 1 + w 2 * (-(w 0 * a 0 + w 1 * a 1) / w 2) = 0
    have hw2 : w 2 ≠ 0 := (hw_pos 2).ne'
    field_simp [hw2]; ring⟩
  left_inv v := by
    ext i
    have hv := (mem_zeroMeanSubspace_iff_wMean w v.1).mp v.2
    rw [wMean_eq_sum, Fin.sum_univ_three] at hv
    fin_cases i
    · rfl
    · rfl
    · change -(w 0 * v.1 0 + w 1 * v.1 1) / w 2 = v.1 2
      exact (div_eq_iff (hw_pos 2).ne').mpr (by linarith)
  right_inv a := by ext i; fin_cases i <;> rfl

/-- On `EuclideanSpace ℝ (Fin 3)` with weights `finThreeWeights`, `0` is a nondegenerate
index-`1` saddle point of `finThreeIndefiniteQuad` under `massProj finThreeWeights`. -/
theorem isIndexKSaddlePoint_massProj_finThreeIndefiniteQuad :
    IsIndexKSaddlePoint finThreeWeights (massProj finThreeWeights) finThreeWeights_pos
      finThreeWeights_sum
      (IsMassConservingOperator.massProj finThreeWeights_pos finThreeWeights_sum)
      finThreeIndefiniteQuad 1 0 := by
  let hA := IsMassConservingOperator.massProj finThreeWeights_pos finThreeWeights_sum
  let eFin2 := zeroMeanEquivFinTwo finThreeWeights finThreeWeights_pos
  rw [isIndexKSaddlePoint_iff_sigNeg]
  refine ⟨contDiff_finThreeIndefiniteQuad.contDiffAt, ?_, ?_, ?_⟩
  · have hw0 : wGrad finThreeWeights finThreeIndefiniteQuad 0 = 0 := by
      ext i
      rw [wGrad_apply, (hasFDerivAt_finThreeIndefiniteQuad 0).fderiv, PiLp.zero_apply,
        finThreeHessBilin_apply_apply]
      simp
    rw [aGrad_apply, hw0, map_zero]
  · have hinj : Function.Injective (aHessianSub finThreeWeights (massProj finThreeWeights) hA
        finThreeIndefiniteQuad 0) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h0 : v.1 0 = 0 := by
        have hpair := aInner_aHessian_eq_sndFDeriv finThreeWeights_pos finThreeWeights_sum
          (hA := hA) finThreeIndefiniteQuad 0 v.1 (eFin2.symm ![1, 0]).2
        rw [← coe_aHessianSub_apply finThreeWeights (massProj finThreeWeights) hA, hv,
          Submodule.coe_zero, aInner_zero_left, fderiv_fderiv_finThreeIndefiniteQuad_zero] at hpair
        have hs0 : (eFin2.symm ![1, 0] : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
        have hs1 : (eFin2.symm ![1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
        rw [hs0, hs1] at hpair
        linarith
      have h1 : v.1 1 = 0 := by
        have hpair := aInner_aHessian_eq_sndFDeriv finThreeWeights_pos finThreeWeights_sum
          (hA := hA) finThreeIndefiniteQuad 0 v.1 (eFin2.symm ![0, 1]).2
        rw [← coe_aHessianSub_apply finThreeWeights (massProj finThreeWeights) hA, hv,
          Submodule.coe_zero, aInner_zero_left, fderiv_fderiv_finThreeIndefiniteQuad_zero] at hpair
        have hs0 : (eFin2.symm ![0, 1] : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
        have hs1 : (eFin2.symm ![0, 1] : EuclideanSpace ℝ (Fin 3)) 1 = 1 := rfl
        rw [hs0, hs1] at hpair
        linarith
      apply eFin2.injective
      ext i; fin_cases i <;> simpa [eFin2, zeroMeanEquivFinTwo]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · have hequiv : (restrictedHessianQuad finThreeWeights finThreeIndefiniteQuad 0).Equivalent
        (weightedSumSquares ℝ (![1, -1] : Fin 2 → ℝ)) := by
      refine ⟨{ toLinearEquiv := eFin2, map_app' := fun v ↦ ?_ }⟩
      rw [restrictedHessianQuad_apply, fderiv_fderiv_finThreeIndefiniteQuad_zero,
        weightedSumSquares_apply, Fin.sum_univ_two]
      dsimp only [eFin2, zeroMeanEquivFinTwo]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    rw [hequiv.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card',
      Set.toFinset_ofPred, show Finset.filter (fun i : Fin 2 ↦ (![1, -1] : Fin 2 → ℝ) i < 0)
        Finset.univ = {1} by ext i; fin_cases i <;> norm_num, Finset.card_singleton]

/-- On `EuclideanSpace ℝ (Fin 3)` with weights `finThreeWeights`, `0` is a nondegenerate
index-`1` saddle point of `finThreeIndefiniteQuad` under `finThreeDiffOp`, deduced from
`isIndexKSaddlePoint_massProj_finThreeIndefiniteQuad` via Theorem 5. -/
theorem isIndexKSaddlePoint_finThreeDiffOp_finThreeIndefiniteQuad :
    IsIndexKSaddlePoint finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
      isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad 1 0 :=
  (isIndexKSaddlePoint_iff_of_isMassConservingOperator finThreeWeights_pos finThreeWeights_sum
    (IsMassConservingOperator.massProj finThreeWeights_pos finThreeWeights_sum)
    isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad 1 0).mp
    isIndexKSaddlePoint_massProj_finThreeIndefiniteQuad

/-- Bundled non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: `finThreeDiffOp` and
`massProj finThreeWeights` are distinct admissible mass-conserving operators sharing the same
nondegenerate index-`1` saddle point `0` of `finThreeIndefiniteQuad`. -/
theorem finThree_saddleEquivalence_witness :
    finThreeDiffOp ≠ massProj finThreeWeights ∧
      IsIndexKSaddlePoint finThreeWeights (massProj finThreeWeights) finThreeWeights_pos
        finThreeWeights_sum
        (IsMassConservingOperator.massProj finThreeWeights_pos finThreeWeights_sum)
        finThreeIndefiniteQuad 1 0 ∧
      IsIndexKSaddlePoint finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad 1 0 :=
  ⟨finThreeDiffOp_ne_massProj, isIndexKSaddlePoint_massProj_finThreeIndefiniteQuad,
    isIndexKSaddlePoint_finThreeDiffOp_finThreeIndefiniteQuad⟩

end Witnesses

end Papers.arxiv_2607_12715

end
