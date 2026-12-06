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

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2607_12715.CGiSDDynamics
public import Papers.arxiv_2607_12715.SaddleEquivalence

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Spectral Decomposition and Fréchet Jacobian of Modified CGiSD

Formalization of Section 2.2 Lemma 3 (`cas-sc-template.tex:454-459`), the exact Fréchet derivative
and block Jacobian of Modified CGiSD (Eq. (15)), and characteristic polynomial / block
eigenvalue formulas from Longjing Li, Guanghua Ji, and Zhen Xu, *Mass-Conserving Saddle Dynamics
via Generalized Inner Product: Theory, Algorithms, and Applications* (`arXiv:2607.12715v1`,
https://arxiv.org/abs/2607.12715v1).

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_12715`:

* Spectral decomposition (Lemma 3): `aHessian_comp_massProj_eq_sum_outer`.
* Modified CGiSD Jacobian & Fréchet derivative: `rankTwoAInnerCLM`, `wHessianApplyFDeriv`,
  `mgisdJacobianU`, `mgisdJacobianUV`, `mgisdJacobianVU`, `mgisdJacobianVDiag`,
  `mgisdJacobianVOff`, `mgisdJacobian`, `hasFDerivAt_mgisdField`.
* Characteristic polynomial & block eigenvector actions:
  `charpoly_mgisdJacobian_eq_of_aGrad_eq_zero`,
  `isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero`, `wMeanCLM_mgisdJacobianU_apply`,
  `mgisdJacobianU_apply_of_lt`, `mgisdJacobianU_apply_of_ge`, `mgisdJacobianVDiag_onesVec`,
  `mgisdJacobianVDiag_apply_of_le`, `mgisdJacobianVDiag_apply_of_gt`.

## Source correspondence

* Section 2.2, Lemma 3 (`cas-sc-template.tex:454-459`):
  `aHessian_comp_massProj_eq_sum_outer`.
* Section 2.2, Jacobian of Eq. (15) (`cas-sc-template.tex:505-519`):
  `wHessianApplyFDeriv`, `mgisdJacobianU`, `mgisdJacobianUV`, `mgisdJacobianVU`,
  `mgisdJacobianVDiag`, `mgisdJacobianVOff`, `mgisdJacobian`, `hasFDerivAt_mgisdField`.
* Section 2.2, block spectrum of `J^*` (`cas-sc-template.tex:526-541`):
  `charpoly_mgisdJacobian_eq_of_aGrad_eq_zero`,
  `isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero`, `wMeanCLM_mgisdJacobianU_apply`,
  `mgisdJacobianU_apply_of_lt`, `mgisdJacobianU_apply_of_ge`, `mgisdJacobianVDiag_onesVec`,
  `mgisdJacobianVDiag_apply_of_le`, `mgisdJacobianVDiag_apply_of_gt`.
-/

public section

noncomputable section

open Filter Polynomial Set Topology
open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_2607_12715

/-! ### 1. Spectral decomposition of `∇²_A F(u) P_h` (Lemma 3) -/

section SpectralDecomposition

variable {ι : Type*} [Fintype ι]

private def aInnerBilinSpec {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun u ↦
       ({ toFun := fun v ↦ aInner w A hw_pos hw_sum hA u v
          map_add' := fun v₁ v₂ ↦ aInner_add_right w A hw_pos hw_sum hA u v₁ v₂
          map_smul' := fun c v ↦ by
            rw [aInner_smul_right, RingHom.id_apply, smul_eq_mul] } :
         EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap
     map_add' := fun u₁ u₂ ↦ by ext1 v; exact aInner_add_left w A hw_pos hw_sum hA u₁ u₂ v
     map_smul' := fun c u ↦ by ext1 v; exact aInner_smul_left w A hw_pos hw_sum hA c u v } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ).toContinuousLinearMap

private theorem aInner_sum_right {κ : Type*} {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (u : EuclideanSpace ℝ ι) (s : Finset κ) (f : κ → EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (∑ j ∈ s, f j) =
      ∑ j ∈ s, aInner w A hw_pos hw_sum hA u (f j) :=
  map_sum (aInnerBilinSpec hw_pos hw_sum hA u) f s

private theorem aInner_massProj_right {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (u x : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (massProj w x) = aInner w A hw_pos hw_sum hA u x := by
  rw [aInner_def, aInner_def, zeroMeanInvExt_apply, zeroMeanInvExt_apply]
  have hm : massProjRangeCLM w hw_sum (massProj w x) = massProjRangeCLM w hw_sum x :=
    Subtype.ext (by simp only [coe_massProjRangeCLM_apply, massProj_massProj hw_sum])
  rw [hm]

private theorem aInner_onesVec_left {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (u : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA onesVec u = 0 := by
  rw [aInner_comm, ← aInner_massProj_right hw_pos hw_sum hA, massProj_onesVec hw_sum,
    aInner_zero_right]

/-- Basis of `zeroMeanSubspace w` formed by `Fintype.card ι - 1` `aInner`-orthonormal vectors. -/
def zeroMeanOrthonormalBasis [Nonempty ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {v : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i, v i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0) :
    Module.Basis (Fin (Fintype.card ι - 1)) ℝ (zeroMeanSubspace w) :=
  let e := aMetricIso w A hw_pos hw_sum hA
  let w₀ : Fin (Fintype.card ι - 1) → (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
    fun i ↦ e ⟨v i, hv_mem i⟩
  have hw₀ : Orthonormal ℝ w₀ := orthonormal_iff_ite.mpr fun i j ↦ by
    dsimp only [w₀]; rw [inner_aMetricIso_apply]; exact hv_orth i j
  have hcard : Fintype.card (Fin (Fintype.card ι - 1)) =
      Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ := by
    rw [Fintype.card_fin, finrank_orthoWeightSubspace hw_pos]
  (basisOfLinearIndependentOfCardEqFinrank' w₀ hw₀.linearIndependent hcard).map
    e.symm.toLinearEquiv

/-- Evaluation of `zeroMeanOrthonormalBasis` at index `i` recovers `v i`. -/
theorem zeroMeanOrthonormalBasis_apply [Nonempty ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {v : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i, v i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0)
    (i : Fin (Fintype.card ι - 1)) :
    (zeroMeanOrthonormalBasis hw_pos hw_sum hA hv_mem hv_orth i : EuclideanSpace ℝ ι) = v i := by
  show (zeroMeanOrthonormalBasis hw_pos hw_sum hA hv_mem hv_orth i : EuclideanSpace ℝ ι) = v i
  simp [zeroMeanOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

private theorem sum_aInner_smul_eq_massProj [Nonempty ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {v : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i, v i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0)
    (x : EuclideanSpace ℝ ι) :
    massProj w x =
      ∑ i : Fin (Fintype.card ι - 1), aInner w A hw_pos hw_sum hA (v i) x • v i := by
  let b := zeroMeanOrthonormalBasis hw_pos hw_sum hA hv_mem hv_orth
  let y : zeroMeanSubspace w := ⟨massProj w x, massProj_mem_zeroMeanSubspace hw_sum x⟩
  have hy := congrArg Subtype.val (b.sum_repr y).symm
  rw [Submodule.coe_sum] at hy
  have hy' : massProj w x = ∑ i, b.repr y i • v i := hy.trans <|
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.coe_smul_of_tower, zeroMeanOrthonormalBasis_apply]
  rw [hy']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hinner := congrArg (aInner w A hw_pos hw_sum hA (v j)) hy'
  rw [aInner_massProj_right hw_pos hw_sum hA, aInner_sum_right hw_pos hw_sum hA] at hinner
  have hsum : ∑ i, aInner w A hw_pos hw_sum hA (v j) (b.repr y i • v i) = b.repr y j := by
    simp_rw [aInner_smul_right, hv_orth j, mul_ite, mul_one, mul_zero]; simp
  linarith

/-- **Lemma 3 (`cas-sc-template.tex:454-459`)**: if `v_1, ..., v_{d-1} ∈ zeroMeanSubspace w`
form an `aInner`-orthonormal family of eigenvectors of `∇²_A F(u) P_h` with eigenvalues
`λ_1, ..., λ_{d-1}`, then `∇²_A F(u) P_h x = ∑ i, (λ_i * ⟨v_i, x⟩_A) • v_i` for every
`x : EuclideanSpace ℝ ι`. -/
theorem aHessian_comp_massProj_eq_sum_outer [Nonempty ι] [DecidableEq ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) {v : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ i, v i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0)
    (hv_eig : ∀ i, aHessian w A F u (massProj w (v i)) = lam i • v i)
    (x : EuclideanSpace ℝ ι) :
    aHessian w A F u (massProj w x) =
      ∑ i : Fin (Fintype.card ι - 1), (lam i * aInner w A hw_pos hw_sum hA (v i) x) • v i := by
  conv_lhs => rw [sum_aInner_smul_eq_massProj hw_pos hw_sum hA hv_mem hv_orth x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi := hv_eig i
  rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem i)] at hvi
  rw [map_smul, hvi, smul_smul, mul_comm]

end SpectralDecomposition

/-! ### 2. Jacobian operators of Modified CGiSD and Fréchet derivative -/

section JacobianDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

omit [DecidableEq ι] in
/-- Symmetric rank-two operator `x ↦ 2 • (⟨x, b⟩_A • a + ⟨a, b⟩_A • x)` arising in the
directional derivatives of `cgisdReflection` and `cgisdVecProj`. -/
def rankTwoAInnerCLM (a b : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (2 : ℝ) • ({ toFun := fun x ↦
                 aInner w A hw_pos hw_sum hA x b • a + aInner w A hw_pos hw_sum hA a b • x
               map_add' := fun x y ↦ by simp only [aInner_add_left, add_smul, smul_add]; abel
               map_smul' := fun c x ↦ by
                 simp only [aInner_smul_left, RingHom.id_apply, smul_smul, smul_add,
                   smul_comm (aInner w A hw_pos hw_sum hA a b) c] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

omit [DecidableEq ι] in
@[simp, grind =]
theorem rankTwoAInnerCLM_apply (a b x : EuclideanSpace ℝ ι) :
    rankTwoAInnerCLM w A hw_pos hw_sum hA a b x =
      (2 : ℝ) • (aInner w A hw_pos hw_sum hA x b • a +
        aInner w A hw_pos hw_sum hA a b • x) := by rfl

variable (F : EuclideanSpace ℝ ι → ℝ)

/-- Directional derivative of `x ↦ wHessian w F x y` at `u` evaluated on `δu`, built from the
third Fréchet derivative of `F`. -/
def wHessianApplyFDeriv (u y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun δu ↦ WithLp.toLp 2 fun r ↦
       fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u δu y (EuclideanSpace.single r 1) / w r
     map_add' := fun x₁ x₂ ↦ by ext r; simp [add_div]
     map_smul' := fun c x ↦ by ext r; simp [mul_div_assoc] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

theorem wHessianApplyFDeriv_def (u y δu : EuclideanSpace ℝ ι) :
    wHessianApplyFDeriv w F u y δu =
      WithLp.toLp 2 fun r ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u δu y (EuclideanSpace.single r 1) / w r := by rfl

@[simp, grind =]
theorem wHessianApplyFDeriv_apply (u y δu : EuclideanSpace ℝ ι) (r : ι) :
    wHessianApplyFDeriv w F u y δu r =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u δu y (EuclideanSpace.single r 1) / w r := by rfl

/-- The `(u, u)` Jacobian block `J_u` of Modified CGiSD (Eq. (15)) at `(u, v)`. -/
def mgisdJacobianU (μ : ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  -(cgisdReflection w A hw_pos hw_sum hA v).comp (aHessian w A F u) -
    μ • (wMeanCLM w).smulRight onesVec

theorem mgisdJacobianU_def (μ : ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u δu : EuclideanSpace ℝ ι) :
    mgisdJacobianU w A hw_pos hw_sum hA F μ v u δu =
      -cgisdReflection w A hw_pos hw_sum hA v (aHessian w A F u δu) -
        μ • wMeanCLM w δu • onesVec := by rfl

@[simp, grind =]
theorem mgisdJacobianU_apply (μ : ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u δu : EuclideanSpace ℝ ι) :
    mgisdJacobianU w A hw_pos hw_sum hA F μ v u δu =
      -cgisdReflection w A hw_pos hw_sum hA v (aHessian w A F u δu) -
        μ • wMeanCLM w δu • onesVec := by rfl

/-- The `(u, v_i)` Jacobian block `J_{u,i}` of Modified CGiSD (Eq. (15)) at `(u, v)`. -/
def mgisdJacobianUV {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (i : Fin k) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  rankTwoAInnerCLM w A hw_pos hw_sum hA (v i) (aGrad w A F u)

@[simp, grind =]
theorem mgisdJacobianUV_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (i : Fin k) (δv : EuclideanSpace ℝ ι) :
    mgisdJacobianUV w A hw_pos hw_sum hA F v u i δv =
      (2 : ℝ) • (aInner w A hw_pos hw_sum hA δv (aGrad w A F u) • v i +
        aInner w A hw_pos hw_sum hA (v i) (aGrad w A F u) • δv) := by rfl

/-- At a constrained critical point `aGrad w A F u = 0`, every top-right block `J_{u,i}`
vanishes. -/
theorem mgisdJacobianUV_eq_zero_of_aGrad_eq_zero {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    {u : EuclideanSpace ℝ ι} (hgrad : aGrad w A F u = 0) (i : Fin k) :
    mgisdJacobianUV w A hw_pos hw_sum hA F v u i = 0 := by
  ext1 δv
  rw [mgisdJacobianUV_apply, hgrad, aInner_zero_right, aInner_zero_right, zero_smul, zero_smul,
    add_zero, smul_zero, zero_apply]

/-- The `(v_i, u)` Jacobian block of Modified CGiSD (Eq. (15)) at `(u, v)`. -/
def mgisdJacobianVU {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (i : Fin k) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (-cgisdVecProj w A hw_pos hw_sum hA v i).comp
    (A.comp (wHessianApplyFDeriv w F u (massProj w (v i))))

@[simp, grind =]
theorem mgisdJacobianVU_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (i : Fin k) (δu : EuclideanSpace ℝ ι) :
    mgisdJacobianVU w A hw_pos hw_sum hA F v u i δu =
      -cgisdVecProj w A hw_pos hw_sum hA v i
        (A (wHessianApplyFDeriv w F u (massProj w (v i)) δu)) := by rfl

/-- The diagonal `(v_i, v_i)` Jacobian block `J_i` of Modified CGiSD (Eq. (15)) at
`(u, v)`. -/
def mgisdJacobianVDiag (u : EuclideanSpace ℝ ι) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (i : Fin k) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun δv ↦
      -cgisdVecProj w A hw_pos hw_sum hA v i (aHessian w A F u (massProj w δv)) +
        aInner w A hw_pos hw_sum hA (v i) (aHessian w A F u (massProj w (v i))) • δv +
        aInner w A hw_pos hw_sum hA δv (aHessian w A F u (massProj w (v i))) • v i
     map_add' := fun x y ↦ by
       simp only [map_add, aInner_add_left, add_smul, smul_add, neg_add]; abel
     map_smul' := fun c x ↦ by
       simp only [map_smul, aInner_smul_left, RingHom.id_apply, smul_neg, smul_add, smul_smul,
         smul_comm (aInner w A hw_pos hw_sum hA (v i) (aHessian w A F u (massProj w (v i)))) c] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem mgisdJacobianVDiag_apply (u : EuclideanSpace ℝ ι) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) (δv : EuclideanSpace ℝ ι) :
    mgisdJacobianVDiag w A hw_pos hw_sum hA F u v i δv =
      -cgisdVecProj w A hw_pos hw_sum hA v i (aHessian w A F u (massProj w δv)) +
        aInner w A hw_pos hw_sum hA (v i) (aHessian w A F u (massProj w (v i))) • δv +
        aInner w A hw_pos hw_sum hA δv (aHessian w A F u (massProj w (v i))) • v i := by rfl

/-- The off-diagonal `(v_i, v_j)` Jacobian block `J_{i,j}` (`j < i`) of Modified CGiSD at
`(u, v)`. -/
def mgisdJacobianVOff (u : EuclideanSpace ℝ ι) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (i j : Fin k) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  if j < i then
    rankTwoAInnerCLM w A hw_pos hw_sum hA (v j) (aHessian w A F u (massProj w (v i)))
  else 0

@[simp, grind =]
theorem mgisdJacobianVOff_apply_of_lt (u : EuclideanSpace ℝ ι) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) {i j : Fin k} (hj : j < i) (δv : EuclideanSpace ℝ ι) :
    mgisdJacobianVOff w A hw_pos hw_sum hA F u v i j δv =
      (2 : ℝ) • (aInner w A hw_pos hw_sum hA δv (aHessian w A F u (massProj w (v i))) • v j +
        aInner w A hw_pos hw_sum hA (v j) (aHessian w A F u (massProj w (v i))) • δv) := by
  simp [mgisdJacobianVOff, rankTwoAInnerCLM, hj]

@[simp, grind =]
theorem mgisdJacobianVOff_apply_of_ge (u : EuclideanSpace ℝ ι) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) {i j : Fin k} (hj : i ≤ j) (δv : EuclideanSpace ℝ ι) :
    mgisdJacobianVOff w A hw_pos hw_sum hA F u v i j δv = 0 := by
  simp [mgisdJacobianVOff, not_lt.mpr hj]

/-- The full Jacobian operator `J(u, v)` of Modified CGiSD (Eq. (15)) on
`EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)`. -/
def mgisdJacobian (μ : ℝ) (k : ℕ) (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    (EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)) →L[ℝ]
      (EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)) :=
  ({ toFun := fun p ↦
      (mgisdJacobianU w A hw_pos hw_sum hA F μ v u p.1 +
        ∑ i, mgisdJacobianUV w A hw_pos hw_sum hA F v u i (p.2 i),
       fun i ↦ mgisdJacobianVU w A hw_pos hw_sum hA F v u i p.1 +
        mgisdJacobianVDiag w A hw_pos hw_sum hA F u v i (p.2 i) +
        ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u v i j (p.2 j))
     map_add' := fun p q ↦ Prod.ext
       (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
           abel)
       (funext fun i ↦ by
         simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
         abel)
     map_smul' := fun c p ↦ Prod.ext
       (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, Finset.smul_sum,
         RingHom.id_apply, smul_add])
       (funext fun i ↦ by
         simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, Finset.smul_sum,
           RingHom.id_apply, smul_add]) } :
    (EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)) →ₗ[ℝ]
      (EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι))).toContinuousLinearMap

@[simp, grind =]
theorem mgisdJacobian_apply (μ : ℝ) (k : ℕ) (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) (δu : EuclideanSpace ℝ ι)
    (δv : Fin k → EuclideanSpace ℝ ι) :
    mgisdJacobian w A hw_pos hw_sum hA F μ k u v (δu, δv) =
      (mgisdJacobianU w A hw_pos hw_sum hA F μ v u δu +
        ∑ i, mgisdJacobianUV w A hw_pos hw_sum hA F v u i (δv i),
       fun i ↦ mgisdJacobianVU w A hw_pos hw_sum hA F v u i δu +
        mgisdJacobianVDiag w A hw_pos hw_sum hA F u v i (δv i) +
        ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u v i j (δv j)) := by rfl

end JacobianDefs

section JacobianFDeriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

private def smulBilinCLM : ℝ →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun c ↦
       ({ toFun := fun v ↦ c • v
          map_add' := fun v₁ v₂ ↦ smul_add c v₁ v₂
          map_smul' := fun d v ↦ by rw [RingHom.id_apply, smul_comm] } :
         EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap
     map_add' := fun c₁ c₂ ↦ by ext1 v; exact add_smul c₁ c₂ v
     map_smul' := fun d c ↦ by ext1 v; simp [smul_smul] } :
    ℝ →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

private theorem hasFDerivAt_bilin {X Y₁ Y₂ Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Y₁ →L[ℝ] Y₂ →L[ℝ] Z) {g₁ : X → Y₁} {g₂ : X → Y₂}
    {g₁' : X →L[ℝ] Y₁} {g₂' : X →L[ℝ] Y₂} {x : X}
    (hg₁ : HasFDerivAt g₁ g₁' x) (hg₂ : HasFDerivAt g₂ g₂' x) :
    HasFDerivAt (fun z ↦ B (g₁ z) (g₂ z))
      ((B (g₁ x)).comp g₂' + ((B.comp g₁').flip (g₂ x))) x :=
  (B.hasFDerivAt.comp x hg₁).clm_apply hg₂

omit [DecidableEq ι] in
private theorem hasFDerivAt_aInner_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g₁ g₂ g₃ : X → EuclideanSpace ℝ ι}
    {g₁' g₂' g₃' : X →L[ℝ] EuclideanSpace ℝ ι} {x : X}
    (hg₁ : HasFDerivAt g₁ g₁' x) (hg₂ : HasFDerivAt g₂ g₂' x) (hg₃ : HasFDerivAt g₃ g₃' x) :
    ∃ D : X →L[ℝ] EuclideanSpace ℝ ι,
      HasFDerivAt (fun z ↦ aInner w A hw_pos hw_sum hA (g₁ z) (g₂ z) • g₃ z) D x ∧
      ∀ δx : X, D δx =
        (aInner w A hw_pos hw_sum hA (g₁' δx) (g₂ x) +
          aInner w A hw_pos hw_sum hA (g₁ x) (g₂' δx)) • g₃ x +
        aInner w A hw_pos hw_sum hA (g₁ x) (g₂ x) • g₃' δx := by
  have hsc := hasFDerivAt_bilin (aInnerBilinSpec hw_pos hw_sum hA) hg₁ hg₂
  refine ⟨_, hasFDerivAt_bilin smulBilinCLM hsc hg₃, fun δx ↦ ?_⟩
  change aInner w A hw_pos hw_sum hA (g₁ x) (g₂ x) • g₃' δx +
    (aInner w A hw_pos hw_sum hA (g₁ x) (g₂' δx) +
      aInner w A hw_pos hw_sum hA (g₁' δx) (g₂ x)) • g₃ x = _
  abel_nf

private theorem hasFDerivAt_aHessian {F : EuclideanSpace ℝ ι → ℝ} {u₀ : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 3 F u₀) :
    ∃ DH : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      HasFDerivAt (aHessian w A F) DH u₀ ∧
      ∀ δu y, DH δu y = A (wHessianApplyFDeriv w F u₀ y δu) := by
  have hF3 : ContDiffAt ℝ 2 (fderiv ℝ F) u₀ := hF.fderiv_right (m := 2) (by norm_num)
  have hfd2 : HasFDerivAt (fderiv ℝ (fderiv ℝ F)) (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u₀) u₀ :=
    hF3.hasFDerivAt_fderiv le_rfl
  let liftCLM : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    ({ toFun := fun T ↦ A.comp
        (({ toFun := fun y ↦ WithLp.toLp 2 fun r ↦
              T y (EuclideanSpace.single r 1) / w r
            map_add' := fun y₁ y₂ ↦ by ext r; simp [add_div]
            map_smul' := fun c y ↦ by ext r; simp [mul_div_assoc] } :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap)
       map_add' := fun T₁ T₂ ↦ by
         ext1 y; simp only [add_apply, ContinuousLinearMap.comp_apply, ← map_add]
         congr 1; ext r; simp [add_div]
       map_smul' := fun c T ↦ by
         ext1 y
         have hvec : (WithLp.toLp 2 fun r ↦ c • T y (EuclideanSpace.single r 1) / w r) =
             c • WithLp.toLp 2 fun r ↦ T y (EuclideanSpace.single r 1) / w r := by
           ext r; simp [smul_eq_mul, mul_div_assoc]
         simp only [smul_apply, ContinuousLinearMap.comp_apply, RingHom.id_apply,
           LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
           hvec, map_smul] } :
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toContinuousLinearMap
  refine ⟨_, (liftCLM.hasFDerivAt.comp u₀ hfd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_), fun δu y ↦ ?_⟩
  · ext1 y
    rw [Function.comp_apply, aHessian_apply, wHessian_def]
    rfl
  · simp only [ContinuousLinearMap.comp_apply, liftCLM, wHessianApplyFDeriv_def,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

private theorem hasFDerivAt_mgisdUField {F : EuclideanSpace ℝ ι → ℝ} (μ m₀ : ℝ) (k : ℕ)
    {u₀ : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 3 F u₀) (v₀ : Fin k → EuclideanSpace ℝ ι) :
    HasFDerivAt (fun p : EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) ↦
        mgisdUField w A hw_pos hw_sum hA F μ m₀ p.1 p.2)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (Fin k → EuclideanSpace ℝ ι)).comp
        (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀)) (u₀, v₀) := by
  let E := EuclideanSpace ℝ ι
  let V := Fin k → EuclideanSpace ℝ ι
  let fstCLM : (E × V) →L[ℝ] E := ContinuousLinearMap.fst ℝ E V
  let sndCLM : (E × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ E V
  let projCLM (i : Fin k) : (E × V) →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ E) i).comp sndCLM
  have hu_grad : HasFDerivAt (fun p : E × V ↦ aGrad w A F p.1)
      ((aHessian w A F u₀).comp fstCLM) (u₀, v₀) := by
    have h1 := (hasFDerivAt_aGrad w A (hF.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))).comp (u₀, v₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := V))
    exact h1
  choose Du hDu hDu_apply using fun i : Fin k ↦
    hasFDerivAt_aInner_smul hw_pos hw_sum hA (projCLM i).hasFDerivAt hu_grad
      (projCLM i).hasFDerivAt
  have hu_mean : HasFDerivAt (fun p : E × V ↦ μ • (wMean w p.1 - m₀) • (onesVec (ι := ι)))
      (μ • (((wMeanCLM w).comp fstCLM).smulRight (onesVec (ι := ι)))) (u₀, v₀) := by
    let L0 : (E × V) →L[ℝ] EuclideanSpace ℝ ι :=
      ((wMeanCLM w).comp fstCLM).smulRight (onesVec (ι := ι))
    let Lmean : (E × V) →L[ℝ] EuclideanSpace ℝ ι := μ • L0
    refine (Lmean.hasFDerivAt.sub_const ((μ * m₀) • (onesVec (ι := ι)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_)
    ext r
    simp only [Lmean, L0, fstCLM, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, wMeanCLM_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    change μ * ((wMean w p.1 - m₀) * onesVec.ofLp r) =
      μ * (wMean w p.1 * onesVec.ofLp r) - μ * m₀ * onesVec.ofLp r
    ring
  refine (((hu_grad.neg.add ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hDu i).const_smul
    (2 : ℝ))).sub hu_mean).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, mgisdUField_apply,
      cgisdUField_def, cgisdReflection_apply, projCLM, sndCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, sub_eq_add_neg]
    dsimp only [ContinuousLinearMap.snd, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.snd_apply]
    abel
  · refine ContinuousLinearMap.ext fun ⟨δu, δv⟩ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, mgisdJacobian_apply]
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, sum_apply, hDu_apply,
      mgisdJacobianU_apply, mgisdJacobianUV_apply, cgisdReflection_apply,
      fstCLM, sndCLM, projCLM,
      ContinuousLinearMap.proj_apply, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_add, sub_eq_add_neg]
    dsimp only [ContinuousLinearMap.fst, ContinuousLinearMap.snd, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply]
    module

private theorem hasFDerivAt_aHessian_massProj {F : EuclideanSpace ℝ ι → ℝ} (k : ℕ)
    {u₀ : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 3 F u₀) (v₀ : Fin k → EuclideanSpace ℝ ι)
    (j : Fin k) :
    HasFDerivAt (fun p : EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) ↦
        aHessian w A F p.1 (massProj w (p.2 j)))
      ((A.comp (wHessianApplyFDeriv w F u₀ (massProj w (v₀ j)))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (Fin k → EuclideanSpace ℝ ι)) +
        (aHessian w A F u₀).comp ((massProj w).comp
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ EuclideanSpace ℝ ι) j).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (Fin k → EuclideanSpace ℝ ι)))))
      (u₀, v₀) := by
  let E := EuclideanSpace ℝ ι
  let V := Fin k → EuclideanSpace ℝ ι
  let sndCLM : (E × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ E V
  let projCLM : (E × V) →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ E) j).comp sndCLM
  obtain ⟨DH, hH_at, hDH_apply⟩ := hasFDerivAt_aHessian hF
  refine ((hH_at.comp (u₀, v₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := V))).clm_apply
    ((massProj w).hasFDerivAt.comp (u₀, v₀) projCLM.hasFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨δu, δv⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, sndCLM, projCLM, ContinuousLinearMap.proj_apply, hDH_apply]
  exact add_comm _ _

private theorem hasFDerivAt_mgisdVField {F : EuclideanSpace ℝ ι → ℝ} (μ : ℝ) (k : ℕ)
    {u₀ : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 3 F u₀) (v₀ : Fin k → EuclideanSpace ℝ ι)
    (i : Fin k) :
    HasFDerivAt (fun p : EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) ↦
        cgisdVField w A hw_pos hw_sum hA F p.1 p.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ EuclideanSpace ℝ ι) i).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (Fin k → EuclideanSpace ℝ ι)).comp
          (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀))) (u₀, v₀) := by
  let E := EuclideanSpace ℝ ι
  let V := Fin k → EuclideanSpace ℝ ι
  let sndCLM : (E × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ E V
  let projCLM (j : Fin k) : (E × V) →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ E) j).comp sndCLM
  have hB := fun j : Fin k ↦ hasFDerivAt_aHessian_massProj (w := w) (A := A) k hF v₀ j
  obtain ⟨Ddiag, hDdiag, hDdiag_apply⟩ := hasFDerivAt_aInner_smul hw_pos hw_sum hA
    (projCLM i).hasFDerivAt (hB i) (projCLM i).hasFDerivAt
  choose Doff hDoff hDoff_apply using fun j : Fin k ↦
    hasFDerivAt_aInner_smul hw_pos hw_sum hA (projCLM j).hasFDerivAt (hB i)
      (projCLM j).hasFDerivAt
  refine ((((hB i).sub hDdiag).sub
    ((HasFDerivAt.fun_sum (u := Finset.Iio i) fun j _ ↦ hDoff j).const_smul
      (2 : ℝ))).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, cgisdVField_apply,
      cgisdVecProj_apply, projCLM, sndCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, sub_eq_add_neg]
    rfl
  · refine ContinuousLinearMap.ext fun ⟨δu, δv⟩ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, mgisdJacobian_apply]
    simp only [add_apply, neg_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hDdiag_apply, hDoff_apply,
      mgisdJacobianVU_apply, mgisdJacobianVDiag_apply, mgisdJacobianVOff,
      cgisdVecProj_apply, sndCLM, projCLM,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, aInner_add_right, smul_add,
      sub_eq_add_neg, neg_add, neg_neg]
    dsimp only [ContinuousLinearMap.fst, ContinuousLinearMap.snd, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply]
    have hcongr : ∑ j ∈ Finset.Iio i,
        ((if j < i then rankTwoAInnerCLM w A hw_pos hw_sum hA (v₀ j)
            (aHessian w A F u₀ (massProj w (v₀ i))) else 0) (δv j)) =
        ∑ j ∈ Finset.Iio i,
          ((2 : ℝ) • (aInner w A hw_pos hw_sum hA (δv j)
              (aHessian w A F u₀ (massProj w (v₀ i))) • v₀ j) +
            (2 : ℝ) • (aInner w A hw_pos hw_sum hA (v₀ j)
              (aHessian w A F u₀ (massProj w (v₀ i))) • δv j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [Finset.mem_Iio.mp hj, rankTwoAInnerCLM_apply]
    rw [hcongr, Finset.sum_add_distrib]; module

/-- **Exact Fréchet differentiability of Modified CGiSD (Eq. (15))**: for any `C³` functional
`F` at `u₀`, `mgisdField` has Fréchet derivative `mgisdJacobian` at `(u₀, v₀)`. -/
theorem hasFDerivAt_mgisdField {F : EuclideanSpace ℝ ι → ℝ} (μ m₀ : ℝ) (k : ℕ)
    {u₀ : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 3 F u₀) (v₀ : Fin k → EuclideanSpace ℝ ι) :
    HasFDerivAt (mgisdField w A hw_pos hw_sum hA F μ m₀ k)
      (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀) (u₀, v₀) := by
  refine (((hasFDerivAt_mgisdUField hw_pos hw_sum hA μ m₀ k hF v₀).prodMk
    (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_mgisdVField hw_pos hw_sum hA μ k hF v₀ i)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  exact mgisdField_apply w A hw_pos hw_sum hA F μ m₀ k u v

end JacobianFDeriv

/-! ### 3. Characteristic polynomial factorization and block eigenvector actions -/

section BlockSpectralAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

private theorem charpoly_finBlockLowerTriangular (n k : ℕ)
    (T : (Fin k → (Fin n → ℝ)) →ₗ[ℝ] (Fin k → (Fin n → ℝ)))
    (D : Fin k → ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (P : Fin k → Fin k → ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (hT : ∀ x i, T x i = D i (x i) + ∑ j ∈ Finset.Iio i, P i j (x j)) :
    T.charpoly = ∏ i : Fin k, (D i).charpoly := by
  let b0 := Pi.basisFun ℝ (Fin n)
  let bV : Module.Basis (Fin k × Fin n) ℝ (Fin k → (Fin n → ℝ)) :=
    (Pi.basis (fun _ : Fin k ↦ b0)).reindex (Equiv.sigmaEquivProd (Fin k) (Fin n))
  have hbV_apply : ∀ (i : Fin k) (s : Fin n), bV (i, s) = Pi.single i (b0 s) := fun i s ↦ by
    simp [bV, Equiv.sigmaEquivProd]
  have hbV_repr : ∀ (f : Fin k → (Fin n → ℝ)) (i : Fin k) (s : Fin n),
      bV.repr f (i, s) = f i s := fun f i s ↦ by
    simp [bV, b0, Equiv.sigmaEquivProd]
  let MV : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := LinearMap.toMatrix bV bV T
  let grp : Fin k × Fin n → OrderDual (Fin k) := fun p ↦ OrderDual.toDual p.1
  have hbt : MV.BlockTriangular grp := by
    intro p q hpq
    have hlt : p.1 < q.1 := OrderDual.ofDual_lt_ofDual.mp hpq
    dsimp only [MV]
    rw [LinearMap.toMatrix_apply, hbV_apply, hbV_repr, hT, Pi.single_eq_of_ne hlt.ne, map_zero,
      zero_add, Finset.sum_eq_zero fun j hj ↦ by
        rw [Pi.single_eq_of_ne ((Finset.mem_Iio.mp hj).trans hlt).ne, map_zero],
      Pi.zero_apply]
  rw [← LinearMap.charpoly_toMatrix T bV, hbt.charpoly]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.prod_eq_one, Finset.prod_eq_one]
    · intro i _; rw [← LinearMap.charpoly_toMatrix (D i) b0, Matrix.charpoly]
      simp [Matrix.det_isEmpty]
    · intro a ha; exfalso
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ha
      exact Fin.elim0 p.2
  · have himg : Finset.image grp Finset.univ = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(OrderDual.ofDual a, ⟨0, hn⟩), rfl⟩
    rw [himg]
    refine Finset.prod_equiv (OrderDual.toDual : Fin k ≃ OrderDual (Fin k)).symm
      (fun _ ↦ by simp) (fun i _ ↦ ?_)
    let ei : Fin n ≃ {p : Fin k × Fin n // grp p = i} :=
      { toFun := fun r ↦ ⟨(OrderDual.ofDual i, r), rfl⟩, invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨j, r⟩, hj⟩ ↦ by cases OrderDual.toDual.injective hj; rfl }
    rw [← LinearMap.charpoly_toMatrix (D (OrderDual.toDual.symm i)) b0,
      ← Matrix.charpoly_reindex ei.symm]
    congr 1; ext r s
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.toSquareBlock_def, Matrix.of_apply, ei, Equiv.coe_fn_mk, LinearMap.toMatrix_apply,
      MV, hbV_apply, hbV_repr, hT, Pi.single_eq_same, b0, Pi.basisFun_repr]
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [Pi.single_eq_of_ne (Finset.mem_Iio.mp hj).ne, map_zero], add_zero]
    rfl

private theorem charpoly_finBlockLower2x2 (n k : ℕ)
    (J : ((Fin n → ℝ) × (Fin k → (Fin n → ℝ))) →ₗ[ℝ]
      ((Fin n → ℝ) × (Fin k → (Fin n → ℝ))))
    (JU : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (JV : (Fin k → (Fin n → ℝ)) →ₗ[ℝ] (Fin k → (Fin n → ℝ)))
    (JVU : (Fin n → ℝ) →ₗ[ℝ] (Fin k → (Fin n → ℝ)))
    (hJ : ∀ x y, J (x, y) = (JU x, JVU x + JV y)) :
    J.charpoly = JU.charpoly * JV.charpoly := by
  let b0 := Pi.basisFun ℝ (Fin n)
  let bV : Module.Basis (Fin k × Fin n) ℝ (Fin k → (Fin n → ℝ)) :=
    (Pi.basis (fun _ : Fin k ↦ b0)).reindex (Equiv.sigmaEquivProd (Fin k) (Fin n))
  let bEV := b0.prod bV
  let MU := LinearMap.toMatrix b0 b0 JU
  let MV := LinearMap.toMatrix bV bV JV
  let MVU := LinearMap.toMatrix b0 bV JVU
  have hblocks : LinearMap.toMatrix bEV bEV J = Matrix.fromBlocks MU 0 MVU MV := by
    ext p q
    cases q with
    | inl s =>
      rw [LinearMap.toMatrix_apply]
      have hcol : J (bEV (Sum.inl s)) = (JU (b0 s), JVU (b0 s)) := by simp [bEV, hJ]
      rw [hcol]
      cases p <;> simp [bEV, MU, MVU, Matrix.fromBlocks, LinearMap.toMatrix_apply]
    | inr q =>
      rw [LinearMap.toMatrix_apply]
      have hcol : J (bEV (Sum.inr q)) = (0, JV (bV q)) := by simp [bEV, hJ]
      rw [hcol]
      cases p <;> simp [bEV, MV, Matrix.fromBlocks, LinearMap.toMatrix_apply]
  rw [← LinearMap.charpoly_toMatrix J bEV, hblocks, Matrix.charpoly_fromBlocks_zero₁₂,
    LinearMap.charpoly_toMatrix JU b0, LinearMap.charpoly_toMatrix JV bV]

/-- At a constrained critical point `aGrad w A F u₀ = 0`, the characteristic polynomial of
`mgisdJacobian` factors as the product of the characteristic polynomials of `mgisdJacobianU`
and the diagonal blocks `mgisdJacobianVDiag ... i`. -/
theorem charpoly_mgisdJacobian_eq_of_aGrad_eq_zero (F : EuclideanSpace ℝ ι → ℝ) (μ : ℝ) (k : ℕ)
    {u₀ : EuclideanSpace ℝ ι} (hgrad : aGrad w A F u₀ = 0)
    (v₀ : Fin k → EuclideanSpace ℝ ι) :
    ((mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀ :
        (EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)) →ₗ[ℝ] _)).charpoly =
      ((mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀ : EuclideanSpace ℝ ι →ₗ[ℝ] _)).charpoly *
        ∏ i : Fin k,
          ((mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i :
            EuclideanSpace ℝ ι →ₗ[ℝ] _)).charpoly := by
  let E := EuclideanSpace ℝ ι
  let V := Fin k → EuclideanSpace ℝ ι
  let JV : V →ₗ[ℝ] V :=
    { toFun := fun δv i ↦ mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (δv i) +
        ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (δv j)
      map_add' := fun x y ↦ funext fun i ↦ by
        change mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (x i + y i) +
            ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (x j + y j) =
          (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (x i) +
            ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (x j)) +
          (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (y i) +
            ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (y j))
        simp only [map_add, Finset.sum_add_distrib]; abel
      map_smul' := fun c x ↦ funext fun i ↦ by
        change mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (c • x i) +
            ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (c • x j) =
          c • (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (x i) +
            ∑ j ∈ Finset.Iio i, mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (x j))
        simp only [map_smul, Finset.smul_sum, smul_add] }
  let eE : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).repr.trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (Module.finrank ℝ E)))
  let eV : V ≃ₗ[ℝ] (Fin k → (Fin (Module.finrank ℝ E) → ℝ)) :=
    LinearEquiv.piCongrRight fun _ ↦ eE
  let eEV : (E × V) ≃ₗ[ℝ] ((Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin k → (Fin (Module.finrank ℝ E) → ℝ))) :=
    eE.prodCongr eV
  let J := (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀ : (E × V) →ₗ[ℝ] (E × V))
  let JU := (mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀ : E →ₗ[ℝ] E)
  let JVU : E →ₗ[ℝ] V :=
    { toFun := fun δu i ↦ mgisdJacobianVU w A hw_pos hw_sum hA F v₀ u₀ i δu
      map_add' := fun x y ↦ funext fun i ↦ map_add _ x y
      map_smul' := fun c x ↦ funext fun i ↦ map_smul _ c x }
  have hJV : JV.charpoly =
      ∏ i : Fin k,
        ((mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i : E →ₗ[ℝ] E)).charpoly := by
    rw [← eV.charpoly_conj JV,
      charpoly_finBlockLowerTriangular (Module.finrank ℝ E) k (eV.conj JV)
        (fun i ↦ eE.conj (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i : E →ₗ[ℝ] E))
        (fun i j ↦ eE.conj (mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j : E →ₗ[ℝ] E))]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [eE.charpoly_conj]
    · intro x i
      change eE (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (eE.symm (x i)) +
          ∑ j ∈ Finset.Iio i,
            mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (eE.symm (x j))) =
        eE (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (eE.symm (x i))) +
          ∑ j ∈ Finset.Iio i,
            eE (mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (eE.symm (x j)))
      rw [map_add, map_sum]
  rw [← eEV.charpoly_conj J,
    charpoly_finBlockLower2x2 (Module.finrank ℝ E) k (eEV.conj J) (eE.conj JU) (eV.conj JV)
      (eE.arrowCongr eV JVU),
    eE.charpoly_conj, eV.charpoly_conj, hJV]
  intro x y
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, eEV,
      LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_symm, J, ContinuousLinearMap.coe_coe,
      JU]
    rw [mgisdJacobian_apply]
    simp only [mgisdJacobianUV_eq_zero_of_aGrad_eq_zero w A hw_pos hw_sum hA F v₀ hgrad,
      zero_apply, Finset.sum_const_zero, add_zero]
  · change eE (mgisdJacobianVU w A hw_pos hw_sum hA F v₀ u₀ i (eE.symm x) +
        mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (eE.symm (y i)) +
        ∑ j ∈ Finset.Iio i,
          mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (eE.symm (y j))) =
      eE (mgisdJacobianVU w A hw_pos hw_sum hA F v₀ u₀ i (eE.symm x)) +
        eE (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (eE.symm (y i)) +
          ∑ j ∈ Finset.Iio i,
            mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ i j (eE.symm (y j)))
    rw [← map_add]; congr 1; exact add_assoc _ _ _

/-- At a constrained critical point `aGrad w A F u₀ = 0`, `mgisdJacobian` is Hurwitz stable iff
`mgisdJacobianU` and every diagonal block `mgisdJacobianVDiag ... i` are Hurwitz stable. -/
theorem isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero (F : EuclideanSpace ℝ ι → ℝ) (μ : ℝ)
    (k : ℕ) {u₀ : EuclideanSpace ℝ ι} (hgrad : aGrad w A F u₀ = 0)
    (v₀ : Fin k → EuclideanSpace ℝ ι) :
    (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀).IsHurwitzStable ↔
      (mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀).IsHurwitzStable ∧
        ∀ i : Fin k, (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i).IsHurwitzStable := by
  simp only [ContinuousLinearMap.isHurwitzStable_iff,
    charpoly_mgisdJacobian_eq_of_aGrad_eq_zero hw_pos hw_sum hA F μ k hgrad v₀,
    map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun i z hz ↦ h z (Or.inr ⟨i, hz⟩)⟩,
    fun ⟨hu, hv⟩ z hz ↦ Or.elim hz (hu z) fun ⟨i, hi⟩ ↦ hv i z hi⟩

/-- `wMeanCLM w` is a left-eigenvector of `mgisdJacobianU` with eigenvalue `-μ`. -/
theorem wMeanCLM_mgisdJacobianU_apply (F : EuclideanSpace ℝ ι → ℝ) (μ : ℝ) {k : ℕ}
    {v₀ : Fin k → EuclideanSpace ℝ ι} (hv_mem : ∀ i, v₀ i ∈ zeroMeanSubspace w)
    (u₀ δu : EuclideanSpace ℝ ι) :
    wMeanCLM w (mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀ δu) =
      (-μ) * wMeanCLM w δu := by
  have hmem : cgisdReflection w A hw_pos hw_sum hA v₀ (aHessian w A F u₀ δu) ∈
      zeroMeanSubspace w :=
    cgisdReflection_mem_zeroMeanSubspace hw_pos hw_sum hA hv_mem
      (aHessian_mem_zeroMeanSubspace hA F u₀ δu)
  simp only [mgisdJacobianU_apply, map_sub, map_neg, map_smul, wMeanCLM_apply,
    wMean_onesVec hw_sum, smul_eq_mul, mul_one, (mem_zeroMeanSubspace_iff_wMean w _).mp hmem,
    neg_zero, zero_sub, neg_mul]

/-- Action of `mgisdJacobianU` on a tracked eigenvector `vFull r` (`r.1 < k`). -/
theorem mgisdJacobianU_apply_of_lt (F : EuclideanSpace ℝ ι → ℝ) (μ : ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card ι - 1) (u₀ : EuclideanSpace ℝ ι)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    {r : Fin (Fintype.card ι - 1)} (hr : r.1 < k) :
    mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀ (vFull r) = lam r • vFull r := by
  rw [mgisdJacobianU_apply, wMeanCLM_apply, (mem_zeroMeanSubspace_iff_wMean w _).mp (hv_mem r),
    zero_smul, smul_zero, sub_zero, hv_eig r, map_smul, cgisdReflection_apply]
  have hsum : ∑ i : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (vFull r) • v₀ i = vFull r := by
    have hite : ∀ i : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (vFull r) • v₀ i =
        if i = ⟨r.1, hr⟩ then vFull r else 0 := fun i ↦ by
      rw [hv₀_eq i, hv_orth]
      by_cases hi : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card ι - 1)) = r
      · have hik : i = ⟨r.1, hr⟩ :=
          Fin.ext (congrArg (Fin.val : Fin (Fintype.card ι - 1) → ℕ) hi)
        simp [hik]
      · have hik : i ≠ ⟨r.1, hr⟩ :=
          fun h ↦ hi (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        simp [hi, hik]
    rw [Finset.sum_congr rfl fun i _ ↦ hite i, Finset.sum_ite_eq']; simp
  rw [hsum]; module

/-- Action of `mgisdJacobianU` on a complementary eigenvector `vFull r` (`k ≤ r.1`). -/
theorem mgisdJacobianU_apply_of_ge (F : EuclideanSpace ℝ ι → ℝ) (μ : ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card ι - 1) (u₀ : EuclideanSpace ℝ ι)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    {r : Fin (Fintype.card ι - 1)} (hr : k ≤ r.1) :
    mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀ (vFull r) = (-lam r) • vFull r := by
  rw [mgisdJacobianU_apply, wMeanCLM_apply, (mem_zeroMeanSubspace_iff_wMean w _).mp (hv_mem r),
    zero_smul, smul_zero, sub_zero, hv_eig r, map_smul, cgisdReflection_apply]
  have hsum : ∑ i : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (vFull r) • v₀ i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hv₀_eq i, hv_orth]
      have hne : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card ι - 1)) ≠ r := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
  rw [hsum]; module

/-- On `onesVec`, `mgisdJacobianVDiag ... i` acts by scalar multiplication by
`⟨v₀ i, ∇²_A F(u₀)[P_h v₀ i]⟩_A` (in particular, `μ_i^*` for unit eigenvectors). -/
theorem mgisdJacobianVDiag_onesVec (F : EuclideanSpace ℝ ι → ℝ) (u₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (v₀ : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i onesVec =
      aInner w A hw_pos hw_sum hA (v₀ i) (aHessian w A F u₀ (massProj w (v₀ i))) • onesVec := by
  rw [mgisdJacobianVDiag_apply, massProj_onesVec hw_sum, map_zero, map_zero, neg_zero, zero_add,
    aInner_onesVec_left hw_pos hw_sum hA, zero_smul, add_zero]

/-- Action of `mgisdJacobianVDiag ... i` on a basis vector `vFull j` (`j.1 ≤ i.1`). -/
theorem mgisdJacobianVDiag_apply_of_le (F : EuclideanSpace ℝ ι → ℝ)
    (u₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : k ≤ Fintype.card ι - 1)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (i : Fin k) {j : Fin (Fintype.card ι - 1)} (hj : j.1 ≤ i.1) :
    mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (vFull j) =
      (lam j + lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩) • vFull j := by
  let ik : Fin (Fintype.card ι - 1) := ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hvi : aHessian w A F u₀ (massProj w (v₀ i)) = lam ik • vFull ik := by
    rw [hv₀_eq i, massProj_apply_of_mem_zeroMeanSubspace (hv_mem ik), hv_eig ik]
  have hvj : aHessian w A F u₀ (massProj w (vFull j)) = lam j • vFull j := by
    rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem j), hv_eig j]
  rw [mgisdJacobianVDiag_apply, hvi, hvj, cgisdVecProj_apply, hv₀_eq i, aInner_smul_right,
    aInner_smul_right, aInner_smul_right, hv_orth]
  dsimp only [ik]
  rw [hv_orth, hv_orth]
  simp only [↓reduceIte, mul_one]
  rcases eq_or_lt_of_le hj with hji | hji
  · have hjeq : j = ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := Fin.ext hji
    subst hjeq
    have hsum0 : ∑ r ∈ Finset.Iio i,
        aInner w A hw_pos hw_sum hA (v₀ r) (lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ •
          vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩) • v₀ r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hv₀_eq r, aInner_smul_right, hv_orth]
        have hne : (⟨r.1, lt_of_lt_of_le r.2 hk⟩ : Fin (Fintype.card ι - 1)) ≠
            ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
          intro h; have := congrArg Fin.val h; have := Finset.mem_Iio.mp hr; dsimp at *; omega
        simp [hne]
    rw [hsum0]; simp; module
  · have hjne : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card ι - 1)) ≠ j :=
      fun h ↦ hji.ne' (congrArg Fin.val h)
    have hsum : ∑ r ∈ Finset.Iio i,
        aInner w A hw_pos hw_sum hA (v₀ r) (lam j • vFull j) • v₀ r = lam j • vFull j := by
      have hite : ∀ r ∈ Finset.Iio i,
          aInner w A hw_pos hw_sum hA (v₀ r) (lam j • vFull j) • v₀ r =
            if r = ⟨j.1, lt_trans hji i.2⟩ then lam j • vFull j else 0 := fun r _ ↦ by
        rw [hv₀_eq r, aInner_smul_right, hv_orth]
        by_cases hreq : (⟨r.1, lt_of_lt_of_le r.2 hk⟩ : Fin (Fintype.card ι - 1)) = j
        · have hrk : r = ⟨j.1, lt_trans hji i.2⟩ :=
            Fin.ext (congrArg (Fin.val : Fin (Fintype.card ι - 1) → ℕ) hreq)
          simp [hrk]
        · have hrk : r ≠ ⟨j.1, lt_trans hji i.2⟩ :=
            fun h ↦ hreq (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          simp [hreq, hrk]
      rw [Finset.sum_congr rfl fun r hr ↦ hite r hr, Finset.sum_ite_eq']
      simp [Finset.mem_Iio, Fin.lt_def, hji]
    rw [hsum]; simp [hjne, hjne.symm]; module

/-- Action of `mgisdJacobianVDiag ... i` on a basis vector `vFull j` (`i.1 < j.1`). -/
theorem mgisdJacobianVDiag_apply_of_gt (F : EuclideanSpace ℝ ι → ℝ)
    (u₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : k ≤ Fintype.card ι - 1)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (i : Fin k) {j : Fin (Fintype.card ι - 1)} (hj : i.1 < j.1) :
    mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i (vFull j) =
      (-lam j + lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩) • vFull j := by
  let ik : Fin (Fintype.card ι - 1) := ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hvi : aHessian w A F u₀ (massProj w (v₀ i)) = lam ik • vFull ik := by
    rw [hv₀_eq i, massProj_apply_of_mem_zeroMeanSubspace (hv_mem ik), hv_eig ik]
  have hvj : aHessian w A F u₀ (massProj w (vFull j)) = lam j • vFull j := by
    rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem j), hv_eig j]
  have hjne : ik ≠ j := fun h ↦ hj.ne (congrArg Fin.val h)
  have hsum0 : ∑ r ∈ Finset.Iio i,
      aInner w A hw_pos hw_sum hA (v₀ r) (lam j • vFull j) • v₀ r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [hv₀_eq r, aInner_smul_right, hv_orth]
      have hne : (⟨r.1, lt_of_lt_of_le r.2 hk⟩ : Fin (Fintype.card ι - 1)) ≠ j := by
        intro h; have := congrArg Fin.val h; have := Finset.mem_Iio.mp hr; dsimp at *; omega
      simp [hne]
  rw [mgisdJacobianVDiag_apply, hvi, hvj, cgisdVecProj_apply, hv₀_eq i, aInner_smul_right,
    aInner_smul_right, aInner_smul_right]
  dsimp only [ik] at hjne ⊢
  rw [hv_orth, hv_orth, hv_orth]
  simp only [↓reduceIte, mul_one, hsum0, hjne, hjne.symm]
  module

end BlockSpectralAnalysis

end Papers.arxiv_2607_12715

end
