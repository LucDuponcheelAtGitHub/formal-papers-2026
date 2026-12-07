module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2604_22055.TubularGeometry

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Normal Bundle Jacobian, Exchange Involution, and Gram Determinant Approximation

Formalizes the normal-bundle Jacobian operator and determinant, the block-triangular `normDet`
factorization for slice-chart tubular parametrizations, the deterministic replica-exchange
involution `S` on the admissible tube, Theorem 4.3(i), and the pointwise determinant
linearization bounds of `arXiv:2604.22055v1`.

## Main declarations

- `Papers.arxiv_2604_22055.tangentHessianOp`,
  `Papers.arxiv_2604_22055.tangentJacobianOp`,
  `Papers.arxiv_2604_22055.tangentJacobianMatrix`: shape perturbation `E(q, v)` and tangent
  Jacobian `A(q, v) = I + E(q, v)` on `cotangentSpace ξ q`, together with its matrix in any
  orthonormal tangent frame `U(q)`.
- `Papers.arxiv_2604_22055.tubularJac`,
  `Papers.arxiv_2604_22055.normDet_fderiv_normalBundleInv_comp`: normal-bundle Jacobian scalar
  `|det A(q, v)| √(det G(q))` and block-triangular `normDet` identity on
  `WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))`.
- `Papers.arxiv_2604_22055.involutiveTube`,
  `Papers.arxiv_2604_22055.exchangeMap`,
  `Papers.arxiv_2604_22055.exchangeMap_involutive`: admissible involutive domain and exact
  involution `S(S(z)) = z`.
- `Papers.arxiv_2604_22055.exactExchangeJac`,
  `Papers.arxiv_2604_22055.gramExchangeJac`,
  `Papers.arxiv_2604_22055.exactExchangeJac_eq_gram_mul_det_ratio`,
  `Papers.arxiv_2604_22055.exactExchangeJac_eq_frame_formula`: Theorem 4.3(i).
- `Papers.arxiv_2604_22055.det_tangentJacobianOp_bounds`,
  `Papers.arxiv_2604_22055.abs_det_tangentJacobianOp_sub_one_le`,
  `Papers.arxiv_2604_22055.exactExchangeJac_sub_gramExchangeJac_le`: pointwise eigenvalue
  linearization and Lipschitz control of `|exactExchangeJac - gramExchangeJac|`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Theorem 4.3(i)–(ii).

## Formalization Notes

None in Theorem 4.3(i); see `README.md#formalization-notes` for global integrability and
compactness hypotheses in Theorem 4.3(ii).
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

section TangentOperators

variable {n m : ℕ}

private lemma inner_orthogonalProjectionOnto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (y : K) (z : E) :
    ⟪y, K.orthogonalProjectionOnto z⟫_ℝ = ⟪(y : E), z⟫_ℝ := by
  have horth : z - (K.orthogonalProjectionOnto z : E) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal z
  have h0 : ⟪(y : E), z - (K.orthogonalProjectionOnto z : E)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal K _).mp horth y y.2
  rw [inner_sub_right] at h0
  change ⟪(y : E), (K.orthogonalProjectionOnto z : E)⟫_ℝ = ⟪(y : E), z⟫_ℝ
  linarith

/-- Dimension of `cotangentSpace ξ q` at any regular manifold point `q ∈ M` equals `n - m`,
with `m ≤ n`. -/
theorem finrank_cotangentSpace_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    m ≤ n ∧ Module.finrank ℝ (cotangentSpace ξ q) = n - m := by
  rw [cotangentSpace_eq_ker]
  have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ξ q).toLinearMap
  have hrng : (fderiv ℝ ξ q).toLinearMap.range = ⊤ := range_fderiv_eq_top_of_mem hξ hq
  rw [hrng, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
  change m + Module.finrank ℝ (fderiv ℝ ξ q).ker = n at hrk
  omega

/-- Dimension of `normalSpace ξ q` at any regular manifold point `q ∈ M` equals `m`. -/
theorem finrank_normalSpace_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    Module.finrank ℝ (normalSpace ξ q) = m := by
  have horth := Submodule.finrank_add_finrank_orthogonal (cotangentSpace ξ q)
  rw [orthogonal_cotangentSpace, finrank_euclideanSpace_fin] at horth
  obtain ⟨hmn, hcot⟩ := finrank_cotangentSpace_of_mem hξ hq
  omega

/-- Normal-bundle shape perturbation operator `E(q, v) : T_q^* M →L[ℝ] T_q^* M`, mapping
`w ∈ T_q^* M` to the orthogonal projection of `D(∇ξ)(q)(w)(v)` onto `T_q^* M`. -/
noncomputable def tangentHessianOp (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    cotangentSpace ξ q →L[ℝ] cotangentSpace ξ q :=
  (cotangentSpace ξ q).orthogonalProjectionOnto.comp
    (((fderiv ℝ (normalGrad ξ) q).comp (cotangentSpace ξ q).subtypeL).flip v)

lemma tangentHessianOp_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    tangentHessianOp ξ q v =
      (cotangentSpace ξ q).orthogonalProjectionOnto.comp
        (((fderiv ℝ (normalGrad ξ) q).comp (cotangentSpace ξ q).subtypeL).flip v) := by
  rfl

@[simp]
lemma tangentHessianOp_apply (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (w : cotangentSpace ξ q) :
    tangentHessianOp ξ q v w =
      (cotangentSpace ξ q).orthogonalProjectionOnto
        (fderiv ℝ (normalGrad ξ) q (w : EuclideanSpace ℝ (Fin n)) v) := by
  rfl

@[simp]
lemma tangentHessianOp_zero (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    tangentHessianOp ξ q 0 = 0 := by
  ext w
  simp [tangentHessianOp_apply]

/-- Tangent-block Jacobian operator `A(q, v) = I + E(q, v)` on `cotangentSpace ξ q`. -/
noncomputable def tangentJacobianOp (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    cotangentSpace ξ q →L[ℝ] cotangentSpace ξ q :=
  ContinuousLinearMap.id ℝ (cotangentSpace ξ q) + tangentHessianOp ξ q v

lemma tangentJacobianOp_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    tangentJacobianOp ξ q v =
      ContinuousLinearMap.id ℝ (cotangentSpace ξ q) + tangentHessianOp ξ q v := by
  rfl

@[simp]
lemma tangentJacobianOp_apply (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (w : cotangentSpace ξ q) :
    tangentJacobianOp ξ q v w = w + tangentHessianOp ξ q v w := by
  rfl

@[simp]
lemma tangentJacobianOp_zero (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    tangentJacobianOp ξ q 0 = ContinuousLinearMap.id ℝ (cotangentSpace ξ q) := by
  simp [tangentJacobianOp_def]

lemma det_tangentJacobianOp_zero (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    (tangentJacobianOp ξ q 0).toLinearMap.det = 1 := by
  simp [tangentJacobianOp_zero]

private noncomputable def adjointCLM' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun A := A.adjoint
  map_add' A B := map_add ContinuousLinearMap.adjoint A B
  map_smul' r A := by
    simpa only [RingHom.id_apply] using (map_smulₛₗ ContinuousLinearMap.adjoint r A).trans (by simp)
  cont := ContinuousLinearMap.adjoint.continuous

private lemma contDiff_normalGrad'
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (normalGrad ξ) := by
  rw [show normalGrad ξ = fun q ↦ adjointCLM' (fderiv ℝ ξ q) from funext (normalGrad_def ξ)]
  exact adjointCLM'.contDiff.comp (hξ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by norm_num))

private lemma hasFDerivAt_normalGrad'
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ x) :
    HasFDerivAt (normalGrad ξ) (adjointCLM'.comp (fderiv ℝ (fderiv ℝ ξ) x)) x := by
  rw [show normalGrad ξ = fun q ↦ adjointCLM' (fderiv ℝ ξ q) from funext (normalGrad_def ξ)]
  exact adjointCLM'.hasFDerivAt.comp x
    ((hξ.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt

/-- Coordinate expansion of `D(∇ξ)(q)(u)(v)` into `∑ i, v i • ∇²ξ_i(q) u` when `ξ` is `C²`
at `q`. -/
theorem fderiv_normalGrad_apply_eq_sum
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ q)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (normalGrad ξ) q u v =
      ∑ i : Fin m, v i • fderiv ℝ (gradient (coordConstraint ξ i)) q u := by
  have hev : (fun y ↦ normalGrad ξ y v) =ᶠ[𝓝 q]
      fun y ↦ ∑ i : Fin m, v i • gradient (coordConstraint ξ i) y := by
    filter_upwards [(hξ.of_le (m := (1 : WithTop ℕ∞)) (by norm_num)).eventually (by norm_num)]
      with y hy
    exact normalGrad_apply_eq_sum (hy.differentiableAt one_ne_zero) v
  have hleft : HasFDerivAt (fun y ↦ normalGrad ξ y v) ((fderiv ℝ (normalGrad ξ) q).flip v) q :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt.comp q
      (hasFDerivAt_normalGrad' hξ).differentiableAt.hasFDerivAt
  have hgrad_diff : ∀ i : Fin m, DifferentiableAt ℝ (gradient (coordConstraint ξ i)) q := fun i ↦ by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hc2 : ContDiffAt ℝ 2 (coordConstraint ξ i) q := by
      rw [show coordConstraint ξ i = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ξ from
        funext (coordConstraint_apply ξ i)]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q hξ
    exact L.differentiableAt.comp q
      ((hc2.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero)
  have hright : HasFDerivAt (fun y ↦ ∑ i : Fin m, v i • gradient (coordConstraint ξ i) y)
      (∑ i : Fin m, v i • fderiv ℝ (gradient (coordConstraint ξ i)) q) q := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m)))
      fun i _ ↦ (hgrad_diff i).hasFDerivAt.const_smul (v i)
  simpa only [ContinuousLinearMap.flip_apply, sum_apply, smul_apply] using
    DFunLike.congr_fun ((hleft.congr_of_eventuallyEq hev.symm).unique hright) u

/-- Bilinear form identity for `tangentHessianOp`:
`⟪y, E(q, v) w⟫ = ∑ i, v_i ⟪y, ∇²ξ_i(q) w⟫`. -/
theorem inner_tangentHessianOp_eq_sum
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ q)
    (v : EuclideanSpace ℝ (Fin m)) (y w : cotangentSpace ξ q) :
    ⟪y, tangentHessianOp ξ q v w⟫_ℝ =
      ∑ i : Fin m, v i *
        ⟪(y : EuclideanSpace ℝ (Fin n)),
          fderiv ℝ (gradient (coordConstraint ξ i)) q (w : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rw [tangentHessianOp_apply, inner_orthogonalProjectionOnto,
    fderiv_normalGrad_apply_eq_sum hξ, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _

/-- `tangentHessianOp ξ q v` is self-adjoint (`IsSymmetric`) when `ξ` is `C²` at `q`. -/
theorem isSymmetric_tangentHessianOp
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ q)
    (v : EuclideanSpace ℝ (Fin m)) :
    (tangentHessianOp ξ q v).toLinearMap.IsSymmetric := by
  intro w₁ w₂
  change ⟪tangentHessianOp ξ q v w₁, w₂⟫_ℝ = ⟪w₁, tangentHessianOp ξ q v w₂⟫_ℝ
  have hsymm : IsSymmSndFDerivAt ℝ ξ q := hξ.isSymmSndFDerivAt (by simp)
  have hfd := (hasFDerivAt_normalGrad' hξ).fderiv
  have h1 : ⟪tangentHessianOp ξ q v w₁, w₂⟫_ℝ =
      ⟪fderiv ℝ (fderiv ℝ ξ) q (w₁ : EuclideanSpace ℝ (Fin n))
        (w₂ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ := by
    rw [real_inner_comm, tangentHessianOp_apply, inner_orthogonalProjectionOnto, hfd]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 : ⟪w₁, tangentHessianOp ξ q v w₂⟫_ℝ =
      ⟪fderiv ℝ (fderiv ℝ ξ) q (w₂ : EuclideanSpace ℝ (Fin n))
        (w₁ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ := by
    rw [tangentHessianOp_apply, inner_orthogonalProjectionOnto, hfd]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [h1, h2, hsymm.eq]

/-- `tangentJacobianOp ξ q v` is self-adjoint (`IsSymmetric`) when `ξ` is `C²` at `q`. -/
theorem isSymmetric_tangentJacobianOp
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ q)
    (v : EuclideanSpace ℝ (Fin m)) :
    (tangentJacobianOp ξ q v).toLinearMap.IsSymmetric := by
  intro w₁ w₂
  have h := isSymmetric_tangentHessianOp hξ v w₁ w₂
  change ⟪tangentHessianOp ξ q v w₁, w₂⟫_ℝ = ⟪w₁, tangentHessianOp ξ q v w₂⟫_ℝ at h
  change ⟪(w₁ + tangentHessianOp ξ q v w₁ : cotangentSpace ξ q), w₂⟫_ℝ =
    ⟪w₁, (w₂ + tangentHessianOp ξ q v w₂ : cotangentSpace ξ q)⟫_ℝ
  rw [inner_add_left, inner_add_right, h]

/-- Operator-norm bound `‖tangentHessianOp ξ q v‖ ≤ C * (√m + 1) * ‖v‖` from coordinate
Hessian bounds at `q`. -/
theorem norm_tangentHessianOp_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C) (hξ : ContDiffAt ℝ 2 ξ q)
    (hH : ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) q‖ ≤ C)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖tangentHessianOp ξ q v‖ ≤ C * (Real.sqrt m + 1) * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [tangentHessianOp_apply]
  let z := fderiv ℝ (normalGrad ξ) q (w : EuclideanSpace ℝ (Fin n)) v
  have hproj : ‖(cotangentSpace ξ q).orthogonalProjectionOnto z‖ ≤ ‖z‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le _)
        (norm_nonneg _)).trans (one_mul _).le)
  have hng : ‖z‖ ≤ ‖fderiv ℝ (fderiv ℝ ξ) q‖ * ‖w‖ * ‖v‖ := by
    dsimp [z]; rw [(hasFDerivAt_normalGrad' hξ).fderiv]
    calc ‖(adjointCLM' (fderiv ℝ (fderiv ℝ ξ) q (w : EuclideanSpace ℝ (Fin n)))) v‖
      _ ≤ ‖adjointCLM' (fderiv ℝ (fderiv ℝ ξ) q (w : EuclideanSpace ℝ (Fin n)))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ ξ) q (w : EuclideanSpace ℝ (Fin n))‖ * ‖v‖ := by
          rw [show ‖adjointCLM' (fderiv ℝ (fderiv ℝ ξ) q (w : EuclideanSpace ℝ (Fin n)))‖ =
            ‖fderiv ℝ (fderiv ℝ ξ) q (w : EuclideanSpace ℝ (Fin n))‖ from
            LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _]
      _ ≤ (‖fderiv ℝ (fderiv ℝ ξ) q‖ * ‖w‖) * ‖v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
  calc ‖(cotangentSpace ξ q).orthogonalProjectionOnto z‖
    _ ≤ ‖fderiv ℝ (fderiv ℝ ξ) q‖ * ‖w‖ * ‖v‖ := hproj.trans hng
    _ ≤ (C * (Real.sqrt m + 1)) * ‖w‖ * ‖v‖ := by
        gcongr; exact norm_fderiv_fderiv_le_of_hessian_bound hC hξ hH
    _ = C * (Real.sqrt m + 1) * ‖v‖ * ‖w‖ := by ring

/-- Explicit `(n - m) × (n - m)` matrix `I_{n-m} + ∑ i, v_i U^T ∇²ξ_i(q) U` associated with an
ambient tangent frame `U : Fin (n - m) → ℝ^n` in Theorem 4.3. -/
noncomputable def tangentJacobianMatrix
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (U : Fin (n - m) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n - m)) (Fin (n - m)) ℝ :=
  1 + ∑ i : Fin m, v i • Matrix.of fun j k ↦
    ⟪U j, fderiv ℝ (gradient (coordConstraint ξ i)) q (U k)⟫_ℝ

lemma tangentJacobianMatrix_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (U : Fin (n - m) → EuclideanSpace ℝ (Fin n)) :
    tangentJacobianMatrix ξ q v U =
      1 + ∑ i : Fin m, v i • Matrix.of fun j k ↦
        ⟪U j, fderiv ℝ (gradient (coordConstraint ξ i)) q (U k)⟫_ℝ := by
  rfl

/-- Entrywise representation of `tangentJacobianOp ξ q v` in any `OrthonormalBasis` of
`cotangentSpace ξ q`. -/
theorem toMatrix_tangentJacobianOp_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ q)
    (v : EuclideanSpace ℝ (Fin m))
    (U : OrthonormalBasis (Fin (n - m)) ℝ (cotangentSpace ξ q)) :
    LinearMap.toMatrix U.toBasis U.toBasis (tangentJacobianOp ξ q v).toLinearMap =
      tangentJacobianMatrix ξ q v (fun j ↦ (U j : EuclideanSpace ℝ (Fin n))) := by
  ext j k
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe, tangentJacobianOp_apply,
    inner_add_right, orthonormal_iff_ite.mp U.orthonormal j k,
    inner_tangentHessianOp_eq_sum hξ v (U j) (U k), tangentJacobianMatrix_def,
    Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
  congr 1

/-- Basis-invariant determinant identity: `(tangentJacobianOp ξ q v).toLinearMap.det` equals the
determinant of `tangentJacobianMatrix` in any orthonormal basis of `cotangentSpace ξ q`. -/
theorem det_tangentJacobianOp_eq_det_matrix
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ q)
    (v : EuclideanSpace ℝ (Fin m))
    (U : OrthonormalBasis (Fin (n - m)) ℝ (cotangentSpace ξ q)) :
    (tangentJacobianOp ξ q v).toLinearMap.det =
      (tangentJacobianMatrix ξ q v (fun j ↦ (U j : EuclideanSpace ℝ (Fin n)))).det := by
  rw [← LinearMap.det_toMatrix U.toBasis, toMatrix_tangentJacobianOp_eq hξ v U]

/-- Existence of an ambient orthonormal frame `U : Fin (n - m) → ℝ^n` spanning `cotangentSpace ξ q`
(`U^T U = I_{n-m}` and `Dξ(q) U_j = 0`) at any `q ∈ M`. -/
theorem exists_orthonormal_cotangent_frame
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    ∃ U : Fin (n - m) → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ U ∧ ∀ j : Fin (n - m), fderiv ℝ ξ q (U j) = 0 := by
  let b : OrthonormalBasis (Fin (n - m)) ℝ (cotangentSpace ξ q) :=
    (stdOrthonormalBasis ℝ (cotangentSpace ξ q)).reindex
      (finCongr (finrank_cotangentSpace_of_mem hξ hq).2)
  exact ⟨fun j ↦ (b j : EuclideanSpace ℝ (Fin n)),
    (cotangentSpace ξ q).subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal,
    fun j ↦ (mem_cotangentSpace_iff).mp (b j).2⟩

/-- Determinant identity for any ambient orthonormal tangent frame `U : Fin (n - m) → ℝ^n`
satisfying `U^T U = I_{n-m}` and `Dξ(q) (U j) = 0`. -/
theorem det_tangentJacobianOp_eq_of_orthonormal
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (v : EuclideanSpace ℝ (Fin m))
    {U : Fin (n - m) → EuclideanSpace ℝ (Fin n)}
    (horth : Orthonormal ℝ U) (htan : ∀ j : Fin (n - m), fderiv ℝ ξ q (U j) = 0) :
    (tangentJacobianOp ξ q v).toLinearMap.det = (tangentJacobianMatrix ξ q v U).det := by
  have hd := (finrank_cotangentSpace_of_mem hξ hq).2
  by_cases h0 : n - m = 0
  · have : Subsingleton (cotangentSpace ξ q) :=
      (Module.finrank_zero_iff (R := ℝ) (M := cotangentSpace ξ q)).mp (hd.trans h0)
    have : IsEmpty (Fin (n - m)) := by rw [h0]; infer_instance
    rw [LinearMap.det_eq_one_of_subsingleton, Matrix.det_isEmpty]
  · have : Nonempty (Fin (n - m)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h0)
    let uSub : Fin (n - m) → cotangentSpace ξ q :=
      fun j ↦ ⟨U j, (mem_cotangentSpace_iff).mpr (htan j)⟩
    have horth_sub : Orthonormal ℝ uSub :=
      (cotangentSpace ξ q).subtypeₗᵢ.orthonormal_comp_iff.mp horth
    have hcard : Fintype.card (Fin (n - m)) = Module.finrank ℝ (cotangentSpace ξ q) :=
      (Fintype.card_fin _).trans hd.symm
    let b0 := basisOfOrthonormalOfCardEqFinrank horth_sub hcard
    let b : OrthonormalBasis (Fin (n - m)) ℝ (cotangentSpace ξ q) :=
      b0.toOrthonormalBasis ((coe_basisOfOrthonormalOfCardEqFinrank horth_sub hcard).symm ▸
        horth_sub)
    have hb : ∀ j, (b j : EuclideanSpace ℝ (Fin n)) = U j := fun j ↦ by
      simp [b, b0, uSub, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [det_tangentJacobianOp_eq_det_matrix ((hξ.smooth.contDiffAt (x := q)).of_le (by simp)) v b]
    simp_rw [hb]

end TangentOperators

section BlockTriangularNormDet

variable {n m : ℕ}

/-- Unconditional Gram determinant identity `(normalGrad ξ q).normDet = √(det G(q))`. -/
@[simp]
theorem normDet_normalGrad_eq_sqrt_det_gramMatrix
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    (normalGrad ξ q).toLinearMap.normDet = Real.sqrt (gramMatrix ξ q).det := by
  have hsq : ((normalGrad ξ q).toLinearMap.normDet) ^ 2 = (gramMatrix ξ q).det := by
    have h1 := LinearMap.normDet_sq (normalGrad ξ q).toLinearMap
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    have hadj : (normalGrad ξ q).toLinearMap.adjoint ∘ₗ (normalGrad ξ q).toLinearMap =
        (gramOp ξ q).toLinearMap := by
      apply LinearMap.ext
      intro v
      apply ext_inner_left ℝ
      intro u
      change ⟪u, (normalGrad ξ q).toLinearMap.adjoint (normalGrad ξ q v)⟫_ℝ =
        ⟪u, gramOp ξ q v⟫_ℝ
      rw [LinearMap.adjoint_inner_right, inner_gramOp_eq]
      rfl
    rw [h1, hadj, det_gramMatrix_eq]
  rw [← hsq, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

theorem normDet_normalGrad_pos_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    0 < (normalGrad ξ q).toLinearMap.normDet := by
  rw [normDet_normalGrad_eq_sqrt_det_gramMatrix]
  exact Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hq)

/-- Normal-bundle Jacobian scalar `|det A(q, v)| * √(det G(q))`. -/
noncomputable def tubularJac (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  |(tangentJacobianOp ξ q v).toLinearMap.det| * Real.sqrt (gramMatrix ξ q).det

lemma tubularJac_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    tubularJac ξ q v =
      |(tangentJacobianOp ξ q v).toLinearMap.det| * Real.sqrt (gramMatrix ξ q).det := by
  rfl

theorem tubularJac_nonneg (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ tubularJac ξ q v :=
  mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem tubularJac_zero (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    tubularJac ξ q 0 = Real.sqrt (gramMatrix ξ q).det := by
  simp [tubularJac_def]

private noncomputable def ambientTangentJacOp
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    (momentumProj ξ q).comp (((fderiv ℝ (normalGrad ξ) q).flip v).comp (momentumProj ξ q))

private lemma orthDecomp_normDet_eq {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : Submodule ℝ V) (f : U →ₗ[ℝ] V) :
    let decomp : V →ₗ[ℝ] WithLp 2 (K × Kᗮ) :=
      (WithLp.linearEquiv 2 ℝ (K × Kᗮ)).symm.toLinearMap ∘ₗ
        (K.orthogonalProjectionOnto.toLinearMap.prod Kᗮ.orthogonalProjectionOnto.toLinearMap)
    (decomp ∘ₗ f).normDet = f.normDet := by
  intro decomp
  let b := stdOrthonormalBasis ℝ U
  have hinner : ∀ x y : V, ⟪decomp x, decomp y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    change ⟪(K.orthogonalProjectionOnto x : V), (K.orthogonalProjectionOnto y : V)⟫_ℝ +
      ⟪(Kᗮ.orthogonalProjectionOnto x : V), (Kᗮ.orthogonalProjectionOnto y : V)⟫_ℝ = ⟪x, y⟫_ℝ
    have hx : x = (K.orthogonalProjectionOnto x : V) + (Kᗮ.orthogonalProjectionOnto x : V) := by
      rw [Submodule.orthogonalProjectionOnto_orthogonal]
      change x = K.starProjection x + (x - K.starProjection x)
      abel
    have hy : y = (K.orthogonalProjectionOnto y : V) + (Kᗮ.orthogonalProjectionOnto y : V) := by
      rw [Submodule.orthogonalProjectionOnto_orthogonal]
      change y = K.starProjection y + (y - K.starProjection y)
      abel
    have horth1 :
        ⟪(K.orthogonalProjectionOnto x : V), (Kᗮ.orthogonalProjectionOnto y : V)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal K _).mp (Kᗮ.orthogonalProjectionOnto y).2 _
        (K.orthogonalProjectionOnto x).2
    have horth2 :
        ⟪(Kᗮ.orthogonalProjectionOnto x : V), (K.orthogonalProjectionOnto y : V)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal K _).mp (Kᗮ.orthogonalProjectionOnto x).2 _
        (K.orthogonalProjectionOnto y).2
    conv_rhs => rw [hx, hy]
    rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2]
    ring
  have hgram : Matrix.gram ℝ (fun i ↦ (decomp ∘ₗ f) (b i)) =
      Matrix.gram ℝ (fun i ↦ f (b i)) := by
    ext i j
    exact hinner (f (b i)) (f (b j))
  have h1 := LinearMap.normDet_sq_eq_det_gram (decomp ∘ₗ f) b
  have h2 := LinearMap.normDet_sq_eq_det_gram f b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
  have hsq : (decomp ∘ₗ f).normDet ^ 2 = f.normDet ^ 2 := by rw [h1, hgram, ← h2]
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp hsq

private lemma det_ambientTangentJacOp_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (v : EuclideanSpace ℝ (Fin m)) :
    (ambientTangentJacOp ξ q v).toLinearMap.det =
      (tangentJacobianOp ξ q v).toLinearMap.det := by
  let K := cotangentSpace ξ q
  let bK := (stdOrthonormalBasis ℝ K).toBasis
  let bN := (stdOrthonormalBasis ℝ Kᗮ).toBasis
  let hcompl : IsCompl K Kᗮ := K.isCompl_orthogonal
  let e := Submodule.prodEquivOfIsCompl K Kᗮ hcompl
  let bProd := (bK.prod bN).map e
  rw [← LinearMap.det_toMatrix bProd, ← LinearMap.det_toMatrix bK]
  have hmat : LinearMap.toMatrix bProd bProd (ambientTangentJacOp ξ q v).toLinearMap =
      Matrix.fromBlocks
        (LinearMap.toMatrix bK bK (tangentJacobianOp ξ q v).toLinearMap) 0 0 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      Module.Basis.map_apply]
    cases j with
    | inl j₁ =>
      have hbj : e ((bK.prod bN) (Sum.inl j₁)) = (bK j₁ : EuclideanSpace ℝ (Fin n)) := by
        simp [e, Module.Basis.prod_apply]
      have hmp : momentumProj ξ q (bK j₁ : EuclideanSpace ℝ (Fin n)) =
          (bK j₁ : EuclideanSpace ℝ (Fin n)) := (momentumProj_eq_self_iff hξ hq _).mpr (bK j₁).2
      have himg : (ambientTangentJacOp ξ q v).toLinearMap (e ((bK.prod bN) (Sum.inl j₁))) =
          ((tangentJacobianOp ξ q v (bK j₁)) : EuclideanSpace ℝ (Fin n)) := by
        change (ambientTangentJacOp ξ q v) (e ((bK.prod bN) (Sum.inl j₁))) = _
        rw [hbj]
        change (bK j₁ : EuclideanSpace ℝ (Fin n)) +
          momentumProj ξ q (fderiv ℝ (normalGrad ξ) q
            (momentumProj ξ q (bK j₁ : EuclideanSpace ℝ (Fin n))) v) = _
        rw [hmp, momentumProj_eq_starProjection hξ hq]; rfl
      rw [himg, Submodule.prodEquivOfIsCompl_symm_apply_left K Kᗮ hcompl]
      cases i with
      | inl i₁ =>
        simp only [Module.Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
        rfl
      | inr i₂ => simp [Module.Basis.prod_repr_inr]
    | inr j₂ =>
      have hbj : e ((bK.prod bN) (Sum.inr j₂)) = (bN j₂ : EuclideanSpace ℝ (Fin n)) := by
        simp [e, Module.Basis.prod_apply]
      have hmemN : (bN j₂ : EuclideanSpace ℝ (Fin n)) ∈ normalSpace ξ q :=
        orthogonal_cotangentSpace ξ q ▸ (bN j₂).2
      obtain ⟨u, hu⟩ := mem_normalSpace_iff.mp hmemN
      have hmp0 : momentumProj ξ q (bN j₂ : EuclideanSpace ℝ (Fin n)) = 0 := by
        rw [← hu, momentumProj_normalGrad hξ hq]
      have himg : (ambientTangentJacOp ξ q v).toLinearMap (e ((bK.prod bN) (Sum.inr j₂))) =
          (bN j₂ : EuclideanSpace ℝ (Fin n)) := by
        change (ambientTangentJacOp ξ q v) (e ((bK.prod bN) (Sum.inr j₂))) = _
        rw [hbj]
        change (bN j₂ : EuclideanSpace ℝ (Fin n)) +
          momentumProj ξ q (fderiv ℝ (normalGrad ξ) q
            (momentumProj ξ q (bN j₂ : EuclideanSpace ℝ (Fin n))) v) = _
        rw [hmp0, map_zero, zero_apply, map_zero, add_zero]
      rw [himg, Submodule.prodEquivOfIsCompl_symm_apply_right K Kᗮ hcompl]
      cases i with
      | inl i₁ => simp [Module.Basis.prod_repr_inl]
      | inr i₂ =>
        simp [Module.Basis.prod_repr_inr, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma continuous_gramMatrix
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    Continuous (gramMatrix ξ) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  refine continuous_matrix fun i j ↦ ?_
  have hdf : Continuous (fun q ↦ fderiv ℝ ξ q) := hξ.smooth.continuous_fderiv (by simp)
  have hng : Continuous (normalGrad ξ) := (contDiff_normalGrad' hξ.smooth).continuous
  have heq : (fun q ↦ gramMatrix ξ q i j) =
      fun q ↦ (fderiv ℝ ξ q ∘L normalGrad ξ q) (b j) i := by
    ext q
    rw [gramMatrix_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
      gramOp_def]
  rw [heq]
  exact (EuclideanSpace.proj i).continuous.comp ((hdf.clm_comp hng).clm_apply continuous_const)

private lemma continuous_sum_univ {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {f : ι → X → E} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  suffices ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    exact (Continuous.add (hf a) ih).congr fun x ↦ by simp [Finset.sum_insert ha]

private lemma continuousOn_gramOpInv
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    ContinuousOn (gramOpInv ξ) (implicitManifold ξ) := by
  have hgram_cont := continuous_gramMatrix hξ
  have hinv_cont : ContinuousOn (fun q ↦ (gramMatrix ξ q)⁻¹) (implicitManifold ξ) := by
    have heq : (fun q ↦ (gramMatrix ξ q)⁻¹) =
        fun q ↦ ((gramMatrix ξ q).det)⁻¹ • (gramMatrix ξ q).adjugate := by
      ext q i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    refine ContinuousOn.smul (f := fun q ↦ ((gramMatrix ξ q).det)⁻¹) ?_
      hgram_cont.matrix_adjugate.continuousOn
    exact fun q hq ↦ ((hgram_cont.matrix_det.continuousAt).inv₀
      (det_gramMatrix_pos_of_mem hξ hq).ne').continuousWithinAt
  have hclm_cont : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦
      ∑ i : Fin m, ∑ j : Fin m,
        (M i j) • ((ContinuousLinearMap.smulRight (EuclideanSpace.proj j)
          (EuclideanSpace.single i (1 : ℝ)))) :=
    continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦ by
      have hrow : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i := continuous_apply i
      have hentry : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j :=
        (continuous_apply j).comp hrow
      let Eij : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
        ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)
          (EuclideanSpace.single i (1 : ℝ))
      exact (Continuous.smul hentry (continuous_const (y := Eij))).congr fun _ ↦ by rfl
  refine (hclm_cont.comp_continuousOn hinv_cont).congr fun q hq ↦ ?_
  ext v k
  have hdet : IsUnit (gramMatrix ξ q).det :=
    isUnit_iff_ne_zero.mpr (det_gramMatrix_pos_of_mem hξ hq).ne'
  let w : EuclideanSpace ℝ (Fin m) :=
    (∑ i : Fin m, ∑ j : Fin m,
      ((gramMatrix ξ q)⁻¹ i j) •
        (ContinuousLinearMap.smulRight (EuclideanSpace.proj j)
          (EuclideanSpace.single i (1 : ℝ)))) v
  have hw_coord : ∀ i : Fin m, w i = ∑ j : Fin m, (gramMatrix ξ q)⁻¹ i j * v j := fun i ↦ by
    simp [w, sum_apply, smul_apply, Pi.single_apply]
  have h2 : gramOp ξ q w = v := by
    have hmat_mul : Matrix.mulVec (gramMatrix ξ q) (fun i ↦ w i) = fun i ↦ v i := by
      rw [show (fun i ↦ w i) = Matrix.mulVec (gramMatrix ξ q)⁻¹ (fun j ↦ v j) from funext hw_coord,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    ext i
    have hw_sum : w = ∑ r : Fin m, w r • EuclideanSpace.basisFun (Fin m) ℝ r := by
      simpa [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w).symm
    have hgi : (gramOp ξ q w) i = Matrix.mulVec (gramMatrix ξ q) (fun r ↦ w r) i := by
      conv_lhs => rw [hw_sum]
      simp [map_sum, map_smul, Matrix.mulVec, dotProduct, gramMatrix_def,
        LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, mul_comm]
    rw [hgi, congrFun hmat_mul i]
  exact congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u k)
    ((gramOp_bijective_of_mem hξ hq).1 ((gramOp_gramOpInv_apply hξ hq v).trans h2.symm))

/-- Joint continuity of `(q, v) ↦ (tangentJacobianOp ξ q v).toLinearMap.det` on `M × ℝ^m`. -/
theorem continuousOn_det_tangentJacobianOp
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (tangentJacobianOp ξ p.1 p.2).toLinearMap.det)
      (implicitManifold ξ ×ˢ univ) := by
  have hdf : Continuous (fun q ↦ fderiv ℝ ξ q) := hξ.smooth.continuous_fderiv (by simp)
  have hng : Continuous (normalGrad ξ) := (contDiff_normalGrad' hξ.smooth).continuous
  have hdng : Continuous (fun q ↦ fderiv ℝ (normalGrad ξ) q) :=
    (contDiff_normalGrad' hξ.smooth).continuous_fderiv (by simp)
  have hmp : ContinuousOn (momentumProj ξ) (implicitManifold ξ) :=
    (continuousOn_const.sub (hng.continuousOn.clm_comp
      ((continuousOn_gramOpInv hξ).clm_comp hdf.continuousOn))).congr
      fun q _ ↦ momentumProj_def ξ q
  have hamb : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ambientTangentJacOp ξ p.1 p.2) (implicitManifold ξ ×ˢ univ) := by
    have hmp1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        momentumProj ξ p.1) (implicitManifold ξ ×ˢ univ) :=
      hmp.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hflip : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (fderiv ℝ (normalGrad ξ) p.1).flip p.2) := by
      let hbilin := ContinuousLinearMap.flipₗᵢ'
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
        (RingHom.id ℝ) (RingHom.id ℝ)
      exact ((hbilin.toLinearIsometry.continuous.comp (hdng.comp continuous_fst)).clm_apply
        continuous_snd).congr fun _ ↦ by rfl
    exact continuousOn_const.add (hmp1.clm_comp (hflip.continuousOn.clm_comp hmp1))
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet_clm : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      A.toLinearMap.det) := by
    rw [show (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      A.toLinearMap.det) = fun A ↦ (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).det from
      funext fun A ↦ (LinearMap.det_toMatrix b.toBasis A.toLinearMap).symm]
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    have hentry : (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j) = fun A ↦ A (b j) i := by
      ext A
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [hentry]
    exact (EuclideanSpace.proj i).continuous.comp (continuous_id.clm_apply continuous_const)
  exact (hdet_clm.comp_continuousOn hamb).congr fun p hp ↦
    (det_ambientTangentJacOp_eq hξ hp.1 p.2).symm

/-- Joint continuity of `(q, v) ↦ tubularJac ξ q v` on `M × ℝ^m`. -/
theorem continuousOn_tubularJac
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      tubularJac ξ p.1 p.2) (implicitManifold ξ ×ˢ univ) :=
  (continuous_abs.comp_continuousOn (continuousOn_det_tangentJacobianOp hξ)).mul
    ((((continuous_gramMatrix hξ).matrix_det.sqrt).comp continuous_fst).continuousOn)

/-- Differentiability of `Ψ(u, v) = normalBundleInv ξ (γ u, v)` on
`WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))`. -/
theorem differentiableAt_normalBundleInv_comp
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀] [FiniteDimensional ℝ K₀]
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {γ : K₀ → EuclideanSpace ℝ (Fin n)}
    {u : K₀} (hγ : DifferentiableAt ℝ γ u) (v : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ
      (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
        normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2))
      (WithLp.toLp 2 (u, v)) := by
  let p₀ := WithLp.toLp 2 (u, v)
  have : FiniteDimensional ℝ (WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))).symm
  let ofLpL := (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))).toContinuousLinearMap
  have hfst : DifferentiableAt ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      (WithLp.ofLp p).1) p₀ :=
    ((ContinuousLinearMap.fst ℝ K₀ (EuclideanSpace ℝ (Fin m))).comp ofLpL).differentiableAt
  have hsnd : DifferentiableAt ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      (WithLp.ofLp p).2) p₀ :=
    ((ContinuousLinearMap.snd ℝ K₀ (EuclideanSpace ℝ (Fin m))).comp ofLpL).differentiableAt
  have hγp : DifferentiableAt ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      γ (WithLp.ofLp p).1) p₀ := hγ.comp p₀ hfst
  have hng : DifferentiableAt ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      normalGrad ξ (γ (WithLp.ofLp p).1) (WithLp.ofLp p).2) p₀ :=
    (((contDiff_normalGrad' hξ.smooth).differentiable (by simp)).differentiableAt.comp p₀
      hγp).clm_apply hsnd
  rw [show (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2)) =
      fun p ↦ γ (WithLp.ofLp p).1 + normalGrad ξ (γ (WithLp.ofLp p).1) (WithLp.ofLp p).2 from
    funext fun _ ↦ normalBundleInv_def ξ _]
  exact hγp.add hng

/-- Block-triangular `normDet` identity for `Ψ(u, v) = normalBundleInv ξ (γ u, v)` on
`WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))`:
`(fderiv ℝ Ψ (u, v)).normDet = tubularJac ξ (γ u) v * (fderiv ℝ γ u).normDet`. -/
theorem normDet_fderiv_normalBundleInv_comp
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀] [FiniteDimensional ℝ K₀]
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {γ : K₀ → EuclideanSpace ℝ (Fin n)}
    {u : K₀} (hq : γ u ∈ implicitManifold ξ) (hγ : DifferentiableAt ℝ γ u)
    (hrange : ∀ δu : K₀, fderiv ℝ γ u δu ∈ cotangentSpace ξ (γ u))
    (hfin : Module.finrank ℝ K₀ = n - m) (v : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2))
      (WithLp.toLp 2 (u, v))).toLinearMap.normDet =
      tubularJac ξ (γ u) v * (fderiv ℝ γ u).toLinearMap.normDet := by
  classical
  set q := γ u
  let K := cotangentSpace ξ q
  let p₀ := WithLp.toLp 2 (u, v)
  let L := fderiv ℝ γ u
  have : FiniteDimensional ℝ (WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))).symm
  let ofLpCLM : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (K₀ × EuclideanSpace ℝ (Fin m)) :=
    (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))).toContinuousLinearMap
  let fstCLM := (ContinuousLinearMap.fst ℝ K₀ (EuclideanSpace ℝ (Fin m))).comp ofLpCLM
  let sndCLM := (ContinuousLinearMap.snd ℝ K₀ (EuclideanSpace ℝ (Fin m))).comp ofLpCLM
  have h1 : HasFDerivAt (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      γ (WithLp.ofLp p).1) (L.comp fstCLM) p₀ := hγ.hasFDerivAt.comp p₀ fstCLM.hasFDerivAt
  have hng_diff : HasFDerivAt (normalGrad ξ) (fderiv ℝ (normalGrad ξ) q) q :=
    (((contDiff_normalGrad' hξ.smooth).differentiable (by simp)).differentiableAt).hasFDerivAt
  let Ψ : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  have hΨ_fd : HasFDerivAt Ψ
      (L.comp fstCLM + ((normalGrad ξ q).comp sndCLM +
        (((fderiv ℝ (normalGrad ξ) q).comp (L.comp fstCLM)).flip v))) p₀ := by
    rw [show Ψ = fun p ↦
      γ (WithLp.ofLp p).1 + normalGrad ξ (γ (WithLp.ofLp p).1) (WithLp.ofLp p).2 from
      funext fun _ ↦ normalBundleInv_def ξ _]
    exact h1.add ((hng_diff.comp p₀ h1).clm_apply sndCLM.hasFDerivAt)
  change (fderiv ℝ Ψ p₀).toLinearMap.normDet = _
  rw [hΨ_fd.fderiv]
  set DΨ := (L.comp fstCLM + ((normalGrad ξ q).comp sndCLM +
    (((fderiv ℝ (normalGrad ξ) q).comp (L.comp fstCLM)).flip v))).toLinearMap
  let decomp : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] WithLp 2 (K × Kᗮ) :=
    (WithLp.linearEquiv 2 ℝ (K × Kᗮ)).symm.toLinearMap ∘ₗ
      (K.orthogonalProjectionOnto.toLinearMap.prod Kᗮ.orthogonalProjectionOnto.toLinearMap)
  rw [← orthDecomp_normDet_eq K DΨ]
  have hfinK : Module.finrank ℝ K₀ = Module.finrank ℝ K :=
    hfin.trans (finrank_cotangentSpace_of_mem hξ hq).2.symm
  have hfinN : m = Module.finrank ℝ Kᗮ := by
    rw [orthogonal_cotangentSpace, finrank_normalSpace_of_mem hξ hq]
  let bK₀ := stdOrthonormalBasis ℝ K₀
  let bK := (stdOrthonormalBasis ℝ K).reindex (finCongr hfinK.symm)
  let bm := EuclideanSpace.basisFun (Fin m) ℝ
  let bN := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hfinN.symm)
  let L_K : K₀ →ₗ[ℝ] K := L.toLinearMap.codRestrict K hrange
  let A_K : K₀ →ₗ[ℝ] K := (tangentJacobianOp ξ q v).toLinearMap ∘ₗ L_K
  have hng_mem : ∀ w : EuclideanSpace ℝ (Fin m), normalGrad ξ q w ∈ Kᗮ := fun w ↦ by
    rw [orthogonal_cotangentSpace, mem_normalSpace_iff]; exact ⟨w, rfl⟩
  let N_op : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Kᗮ :=
    (normalGrad ξ q).toLinearMap.codRestrict Kᗮ hng_mem
  let C_op : K₀ →ₗ[ℝ] Kᗮ :=
    Kᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ
      (((fderiv ℝ (normalGrad ξ) q).comp L).flip v).toLinearMap
  rw [LinearMap.normDet_eq_norm_det_toMatrix (decomp ∘ₗ DΨ) (bK₀.prod bm) (bK.prod bN)]
  have hmat : LinearMap.toMatrix (bK₀.prod bm).toBasis (bK.prod bN).toBasis (decomp ∘ₗ DΨ) =
      Matrix.fromBlocks
        (LinearMap.toMatrix bK₀.toBasis bK.toBasis A_K)
        0
        (LinearMap.toMatrix bK₀.toBasis bN.toBasis C_op)
        (LinearMap.toMatrix bm.toBasis bN.toBasis N_op) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.prod_apply, Sum.elim_inl,
          Function.comp_apply, WithLp.prod_inner_apply, LinearMap.inl_apply,
          inner_zero_left, add_zero]
        change ⟪bK i₁, K.orthogonalProjectionOnto
          (L (bK₀ j₁) + (normalGrad ξ q 0 + fderiv ℝ (normalGrad ξ) q (L (bK₀ j₁)) v))⟫_ℝ =
          ⟪bK i₁, A_K (bK₀ j₁)⟫_ℝ
        have hLK : K.orthogonalProjectionOnto (L (bK₀ j₁)) = L_K (bK₀ j₁) :=
          K.orthogonalProjectionOnto_mem_subspace_eq_self (L_K (bK₀ j₁))
        rw [map_zero, zero_add, map_add, hLK]; rfl
      | inr j₂ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
          WithLp.prod_inner_apply, LinearMap.inl_apply, inner_zero_left, add_zero]
        change ⟪bK i₁, K.orthogonalProjectionOnto
          (L 0 + (normalGrad ξ q (bm j₂) + fderiv ℝ (normalGrad ξ) q (L 0) v))⟫_ℝ = 0
        rw [map_zero, map_zero, zero_apply, add_zero, zero_add,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (hng_mem (bm j₂)),
          inner_zero_right]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        simp only [Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr,
          Function.comp_apply, WithLp.prod_inner_apply, LinearMap.inr_apply,
          inner_zero_left, zero_add]
        change ⟪bN i₂, Kᗮ.orthogonalProjectionOnto
          (L (bK₀ j₁) + (normalGrad ξ q 0 + fderiv ℝ (normalGrad ξ) q (L (bK₀ j₁)) v))⟫_ℝ =
          ⟪bN i₂, C_op (bK₀ j₁)⟫_ℝ
        rw [map_zero, zero_add, map_add,
          Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (hrange (bK₀ j₁)), zero_add]
        rfl
      | inr j₂ =>
        simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.prod_apply, Sum.elim_inr,
          Function.comp_apply, WithLp.prod_inner_apply, LinearMap.inr_apply,
          inner_zero_left, zero_add]
        change ⟪bN i₂, Kᗮ.orthogonalProjectionOnto
          (L 0 + (normalGrad ξ q (bm j₂) + fderiv ℝ (normalGrad ξ) q (L 0) v))⟫_ℝ =
          ⟪bN i₂, N_op (bm j₂)⟫_ℝ
        have hNO : Kᗮ.orthogonalProjectionOnto (normalGrad ξ q (bm j₂)) = N_op (bm j₂) :=
          Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (N_op (bm j₂))
        rw [map_zero, map_zero, zero_apply, add_zero, zero_add, hNO]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Real.norm_eq_abs, abs_mul]
  have hAK : |(LinearMap.toMatrix bK₀.toBasis bK.toBasis A_K).det| =
      |(tangentJacobianOp ξ q v).toLinearMap.det| * L.toLinearMap.normDet := by
    rw [← Real.norm_eq_abs, ← LinearMap.normDet_eq_norm_det_toMatrix A_K bK₀ bK,
      LinearMap.normDet_comp_of_finrank_eq L_K (tangentJacobianOp ξ q v).toLinearMap hfinK,
      LinearMap.normDet_eq_abs_det, LinearMap.normDet_codRestrict]
  have hN : |(LinearMap.toMatrix bm.toBasis bN.toBasis N_op).det| =
      Real.sqrt (gramMatrix ξ q).det := by
    rw [← Real.norm_eq_abs, ← LinearMap.normDet_eq_norm_det_toMatrix N_op bm bN,
      LinearMap.normDet_codRestrict, normDet_normalGrad_eq_sqrt_det_gramMatrix]
  rw [hAK, hN, tubularJac_def]
  ring

/-- Injectivity of `fderiv ℝ Ψ (u, v)` from positivity of `tubularJac` and injectivity of
`fderiv ℝ γ u`. -/
theorem injective_fderiv_normalBundleInv_comp
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀] [FiniteDimensional ℝ K₀]
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {γ : K₀ → EuclideanSpace ℝ (Fin n)}
    {u : K₀} (hq : γ u ∈ implicitManifold ξ) (hγ : DifferentiableAt ℝ γ u)
    (hγ_inj : Function.Injective (fderiv ℝ γ u))
    (hrange : ∀ δu : K₀, fderiv ℝ γ u δu ∈ cotangentSpace ξ (γ u))
    (hfin : Module.finrank ℝ K₀ = n - m) {v : EuclideanSpace ℝ (Fin m)}
    (hjac : 0 < tubularJac ξ (γ u) v) :
    Function.Injective (fderiv ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2))
      (WithLp.toLp 2 (u, v))) := by
  have : FiniteDimensional ℝ (WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))).symm
  have hnd_γ : (fderiv ℝ γ u).toLinearMap.normDet ≠ 0 := by
    rwa [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  have hnd_Ψ : (fderiv ℝ (fun p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) ↦
      normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2))
      (WithLp.toLp 2 (u, v))).toLinearMap.normDet ≠ 0 := by
    rw [normDet_fderiv_normalBundleInv_comp hξ hq hγ hrange hfin v]
    exact mul_ne_zero hjac.ne' hnd_γ
  rwa [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot] at hnd_Ψ

end BlockTriangularNormDet

section ExchangeMapAndInvolution

variable {n m : ℕ}

/-- Global tubular bijection and continuity of `tubularProj`/`tubularNormalCoord` for any radius
`0 < τ` bounded by Federer's reach `federerReachEdist (implicitManifold ξ)`. -/
theorem tubular_bijection_of_le_federerReachEdist
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    tubularDomain (implicitManifold ξ) τ ⊆ unpSet (implicitManifold ξ) ∧
    ContinuousOn (tubularProj ξ) (tubularDomain (implicitManifold ξ) τ) ∧
    ContinuousOn (tubularNormalCoord ξ) (tubularDomain (implicitManifold ξ) τ) ∧
    Set.BijOn (normalBundleInv ξ)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ}
      (tubularDomain (implicitManifold ξ) τ) ∧
    (∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      p.1 ∈ implicitManifold ξ → ‖normalGrad ξ p.1 p.2‖ < τ →
      normalBundleInv ξ p ∈ tubularDomain (implicitManifold ξ) τ ∧
      tubularProj ξ (normalBundleInv ξ p) = p.1 ∧
      tubularNormalCoord ξ (normalBundleInv ξ p) = p.2) ∧
    (∀ x ∈ tubularDomain (implicitManifold ξ) τ,
      tubularProj ξ x ∈ implicitManifold ξ ∧
      ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x)‖ < τ ∧
      normalBundleInv ξ (tubularProj ξ x, tubularNormalCoord ξ x) = x) := by
  have hM_closed : IsClosed (implicitManifold ξ) := isClosed_implicitManifold hξ.smooth.continuous
  have hunp : tubularDomain (implicitManifold ξ) τ ⊆ unpSet (implicitManifold ξ) := fun x hx ↦
    infDist_lt_subset_unpSet_of_le_federerReachEdist hM hM_closed hreach
      ((mem_tubularDomain_iff).mp hx)
  have hright : ∀ x ∈ tubularDomain (implicitManifold ξ) τ,
      tubularProj ξ x ∈ implicitManifold ξ ∧
      ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x)‖ < τ ∧
      normalBundleInv ξ (tubularProj ξ x, tubularNormalCoord ξ x) = x := fun x hx ↦ by
    have hx_unp := hunp hx
    have hq : tubularProj ξ x ∈ implicitManifold ξ := tubularProj_mem_of_mem_unpSet hx_unp
    have hmem : tubularProj ξ x ∈ metricProjSet (implicitManifold ξ) x := by
      rw [tubularProj_def]; exact nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp
    have hcone := sub_mem_federerNormalCone_of_mem_metricProjSet hmem
    rw [federerNormalCone_implicitManifold hξ hq, SetLike.mem_coe] at hcone
    have hnorm_lt : ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x)‖ < τ := by
      rw [normalGrad_tubularNormalCoord_eq hξ hx_unp hcone, ← dist_eq_norm, tubularProj_def,
        dist_nearestPointProj_of_mem_unpSet hx_unp]
      exact (mem_tubularDomain_iff).mp hx
    exact ⟨hq, hnorm_lt, normalBundleInv_tubularProj_tubularNormalCoord hξ hx_unp hcone⟩
  have hleft : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      p.1 ∈ implicitManifold ξ → ‖normalGrad ξ p.1 p.2‖ < τ →
      normalBundleInv ξ p ∈ tubularDomain (implicitManifold ξ) τ ∧
        tubularProj ξ (normalBundleInv ξ p) = p.1 ∧
        tubularNormalCoord ξ (normalBundleInv ξ p) = p.2 := by
    rintro ⟨q, v⟩ hq hv
    have hv_cone : normalGrad ξ q v ∈ federerNormalCone (implicitManifold ξ) q := by
      rw [federerNormalCone_implicitManifold hξ hq, SetLike.mem_coe, mem_normalSpace_iff]
      exact ⟨v, rfl⟩
    have hsing : metricProjSet (implicitManifold ξ) (q + normalGrad ξ q v) = {q} :=
      metricProjSet_add_eq_singleton_of_le_federerReachEdist hτ hreach hq hv_cone hv
    have hmem_nb : normalBundleInv ξ (q, v) ∈ tubularDomain (implicitManifold ξ) τ := by
      rw [mem_tubularDomain_iff, normalBundleInv_def]
      have hq_proj : q ∈ metricProjSet (implicitManifold ξ) (q + normalGrad ξ q v) := by
        rw [hsing]; exact mem_singleton q
      rwa [← (mem_metricProjSet_iff_dist_eq_infDist.mp hq_proj).2, dist_eq_norm,
        add_sub_cancel_left]
    have hproj : tubularProj ξ (normalBundleInv ξ (q, v)) = q := by
      rw [tubularProj_def]
      exact (eq_nearestPointProj_of_mem_unpSet (hunp hmem_nb)
        (by rw [normalBundleInv_def, hsing]; exact mem_singleton q)).symm
    exact ⟨hmem_nb, hproj, tubularNormalCoord_normalBundleInv_eq hξ hq hproj⟩
  have hP_cont : ContinuousOn (tubularProj ξ) (tubularDomain (implicitManifold ξ) τ) :=
    fun x hx ↦ by
      rw [show tubularProj ξ = nearestPointProj (implicitManifold ξ) from
        funext (tubularProj_def ξ)]
      exact (continuousAt_nearestPointProj hM hM_closed (hunp hx)).continuousWithinAt
  have hv_cont : ContinuousOn (tubularNormalCoord ξ) (tubularDomain (implicitManifold ξ) τ) := by
    have hdf : Continuous (fun q ↦ fderiv ℝ ξ q) := hξ.smooth.continuous_fderiv (by simp)
    have hginv := (continuousOn_gramOpInv hξ).comp hP_cont (fun x hx ↦ (hright x hx).1)
    have harg := (hdf.continuousOn.comp hP_cont (fun _ _ ↦ mem_univ _)).clm_apply
      (continuousOn_id.sub hP_cont)
    exact (hginv.clm_apply harg).congr fun x _ ↦ tubularNormalCoord_eq_tubularProj ξ x
  refine ⟨hunp, hP_cont, hv_cont, ⟨fun p hp ↦ (hleft p hp.1 hp.2).1,
    fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
      ((hleft p₁ hp₁.1 hp₁.2).2.1.symm.trans
        (congrArg (tubularProj ξ) heq |>.trans (hleft p₂ hp₂.1 hp₂.2).2.1))
      ((hleft p₁ hp₁.1 hp₁.2).2.2.symm.trans
        (congrArg (tubularNormalCoord ξ) heq |>.trans (hleft p₂ hp₂.1 hp₂.2).2.2)),
    fun x hx ↦ ⟨(tubularProj ξ x, tubularNormalCoord ξ x),
      ⟨(hright x hx).1, (hright x hx).2.1⟩, (hright x hx).2.2⟩⟩, hleft, hright⟩

/-- Admissible involutive domain in `M × T_τ(M)` where the reconstructed
proposal `x' = Φ⁻¹(q, v(x))` lies in `T_τ(M)` and projects back to `q`. -/
def involutiveTube (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ implicitManifold ξ ∧ z.2 ∈ tubularDomain (implicitManifold ξ) τ ∧
    normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2) ∈ tubularDomain (implicitManifold ξ) τ ∧
    tubularProj ξ (normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2)) = z.1}

lemma involutiveTube_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    involutiveTube ξ τ =
      {z | z.1 ∈ implicitManifold ξ ∧ z.2 ∈ tubularDomain (implicitManifold ξ) τ ∧
        normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2) ∈ tubularDomain (implicitManifold ξ) τ ∧
        tubularProj ξ (normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2)) = z.1} := by
  rfl

@[simp]
lemma mem_involutiveTube_iff {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ involutiveTube ξ τ ↔
      z.1 ∈ implicitManifold ξ ∧ z.2 ∈ tubularDomain (implicitManifold ξ) τ ∧
      normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2) ∈ tubularDomain (implicitManifold ξ) τ ∧
      tubularProj ξ (normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2)) = z.1 := by
  rfl

/-- Equivalent normal-ray characterization of `involutiveTube ξ τ` when `τ` is within reach:
`z ∈ involutiveTube ξ τ ↔ z.1 ∈ M ∧ z.2 ∈ T_τ(M) ∧ ‖∇ξ(z.1) v(z.2)‖ < τ`. -/
theorem mem_involutiveTube_iff_norm_normalGrad_lt
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ involutiveTube ξ τ ↔
      z.1 ∈ implicitManifold ξ ∧ z.2 ∈ tubularDomain (implicitManifold ξ) τ ∧
      ‖normalGrad ξ z.1 (tubularNormalCoord ξ z.2)‖ < τ := by
  obtain ⟨hunp, _, _, _, hleft, _⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  rw [mem_involutiveTube_iff]
  refine ⟨fun ⟨hz1, hz2, hnb, hproj⟩ ↦ ⟨hz1, hz2, ?_⟩, fun ⟨hz1, hz2, hng⟩ ↦ ⟨hz1, hz2, ?_⟩⟩
  · have hdist : dist (normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2))
        (tubularProj ξ (normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2))) < τ := by
      rw [tubularProj_def, dist_nearestPointProj_of_mem_unpSet (hunp hnb)]
      exact (mem_tubularDomain_iff).mp hnb
    rwa [hproj, dist_eq_norm, normalBundleInv_def, add_sub_cancel_left] at hdist
  · exact ⟨(hleft (z.1, tubularNormalCoord ξ z.2) hz1 hng).1,
      (hleft (z.1, tubularNormalCoord ξ z.2) hz1 hng).2.1⟩

theorem measurableSet_involutiveTube
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    MeasurableSet (involutiveTube ξ τ) := by
  obtain ⟨_, _, hv_cont, _, _, _⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let S := implicitManifold ξ ×ˢ tubularDomain (implicitManifold ξ) τ
  have hS : MeasurableSet S :=
    (isClosed_implicitManifold hξ.smooth.continuous).measurableSet.prod
      (measurableSet_tubularDomain _ _)
  have hmaps : MapsTo Prod.snd S (tubularDomain (implicitManifold ξ) τ) := fun _ hz ↦ hz.2
  have hcont : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖normalGrad ξ z.1 (tubularNormalCoord ξ z.2)‖) S :=
    (((contDiff_normalGrad' hξ.smooth).continuous.comp continuous_fst).continuousOn.clm_apply
      (hv_cont.comp continuousOn_snd hmaps)).norm
  have hsub_meas : MeasurableSet (S.domRestrict
      (fun z ↦ ‖normalGrad ξ z.1 (tubularNormalCoord ξ z.2)‖) ⁻¹' Iio τ) :=
    hcont.domRestrict.measurable measurableSet_Iio
  have himg_eq : ((Subtype.val : S → _) '' (S.domRestrict
      (fun z ↦ ‖normalGrad ξ z.1 (tubularNormalCoord ξ z.2)‖) ⁻¹' Iio τ)) =
      involutiveTube ξ τ := by
    ext z
    rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
    simp only [S, mem_image, Subtype.exists, mem_prod, mem_preimage, domRestrict_apply, mem_Iio,
      exists_and_left, exists_prop, exists_eq_right_right]
    tauto
  rw [← himg_eq]
  exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hsub_meas

/-- Deterministic replica-exchange map `S`, swapping manifold coordinates
while retaining the normal coordinate `v(x)` on `involutiveTube ξ τ`, and fixing states outside. -/
noncomputable def exchangeMap (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  exact if z ∈ involutiveTube ξ τ then
    (tubularProj ξ z.2, normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2))
  else z

lemma exchangeMap_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    exchangeMap ξ τ z =
      @ite _ (z ∈ involutiveTube ξ τ) (Classical.propDecidable _)
        (tubularProj ξ z.2, normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2)) z := by
  rfl

theorem exchangeMap_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ involutiveTube ξ τ) :
    exchangeMap ξ τ z =
      (tubularProj ξ z.2, normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2)) := by
  rw [exchangeMap_def]; exact ite_eq_left hz

theorem exchangeMap_of_not_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∉ involutiveTube ξ τ) :
    exchangeMap ξ τ z = z := by
  rw [exchangeMap_def]; exact ite_eq_right hz

/-- `exchangeMap ξ τ` maps `involutiveTube ξ τ` into `involutiveTube ξ τ` and satisfies
`S(S(z)) = z` everywhere. -/
theorem exchangeMap_mem_involutiveTube
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ involutiveTube ξ τ) :
    exchangeMap ξ τ z ∈ involutiveTube ξ τ := by
  obtain ⟨_, _, _, _, _, hright⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  rcases (mem_involutiveTube_iff).mp hz with ⟨hz1, hz2, hnb, hproj⟩
  obtain ⟨hqx, _, hx_inv⟩ := hright z.2 hz2
  have hv_eq := tubularNormalCoord_normalBundleInv_eq hξ hz1 hproj
  rw [exchangeMap_of_mem hz, mem_involutiveTube_iff]
  refine ⟨hqx, hnb, ?_, ?_⟩ <;> (dsimp only; rw [hv_eq, hx_inv])
  exact hz2

theorem exchangeMap_involutive
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    Function.Involutive (exchangeMap ξ τ) ∧
      exchangeMap ξ τ '' involutiveTube ξ τ = involutiveTube ξ τ := by
  obtain ⟨_, _, _, _, _, hright⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hinv : Function.Involutive (exchangeMap ξ τ) := fun z ↦ by
    by_cases hz : z ∈ involutiveTube ξ τ
    · have hSz := exchangeMap_mem_involutiveTube hξ hM hτ hreach hz
      rcases (mem_involutiveTube_iff).mp hz with ⟨hz1, hz2, _, hproj⟩
      rw [exchangeMap_of_mem hSz, exchangeMap_of_mem hz]
      dsimp only
      rw [hproj, tubularNormalCoord_normalBundleInv_eq hξ hz1 hproj, (hright z.2 hz2).2.2]
    · rw [exchangeMap_of_not_mem hz, exchangeMap_of_not_mem hz]
  exact ⟨hinv, Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact exchangeMap_mem_involutiveTube hξ hM hτ hreach hz)
    (fun z hz ↦ ⟨exchangeMap ξ τ z, exchangeMap_mem_involutiveTube hξ hM hτ hreach hz, hinv z⟩)⟩

theorem measurable_exchangeMap
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    Measurable (exchangeMap ξ τ) := by
  obtain ⟨_, hP_cont, hv_cont, _, _, _⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let D := involutiveTube ξ τ
  have hD : MeasurableSet D := measurableSet_involutiveTube hξ hM hτ hreach
  have hmaps : MapsTo Prod.snd D (tubularDomain (implicitManifold ξ) τ) := fun _ hz ↦ hz.2.1
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (tubularProj ξ z.2, normalBundleInv ξ (z.1, tubularNormalCoord ξ z.2))
  have hcont_on : ContinuousOn g D := by
    have hP := hP_cont.comp continuousOn_snd hmaps
    have hv := hv_cont.comp continuousOn_snd hmaps
    have hng :=
      (((contDiff_normalGrad' hξ.smooth).continuous.comp continuous_fst).continuousOn).clm_apply hv
    exact hP.prodMk ((continuousOn_fst.add hng).congr fun _ _ ↦ normalBundleInv_def ξ _)
  intro s hs
  have hg_meas : Measurable (D.domRestrict g) := hcont_on.domRestrict.measurable
  have hpre_eq : exchangeMap ξ τ ⁻¹' s =
      ((Subtype.val : D → _) '' (D.domRestrict g ⁻¹' s)) ∪ (Dᶜ ∩ s) := by
    ext z
    by_cases hz : z ∈ D
    · simp only [mem_preimage, exchangeMap_of_mem hz, mem_union, mem_image, Subtype.exists,
        domRestrict_apply, mem_inter_iff, mem_compl_iff, hz, not_true_eq_false, false_and,
        or_false]
      exact ⟨fun h ↦ ⟨z, hz, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ heq ▸ h⟩
    · simp only [mem_preimage, exchangeMap_of_not_mem hz, mem_union, mem_image, Subtype.exists,
        domRestrict_apply, mem_inter_iff, mem_compl_iff, hz, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, hz', _, heq⟩ ↦ (hz (heq ▸ hz')).elim) id⟩
  rw [hpre_eq]
  exact ((MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr (hg_meas hs)).union
    (hD.compl.inter hs)

end ExchangeMapAndInvolution

section ExchangeJacobianAndLinearization

variable {n m : ℕ}

/-- Exact exchange Jacobian scalar `|J_S(q, x)| = J(q, v(x)) / J(P(x), v(x))`. -/
noncomputable def exactExchangeJac (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  tubularJac ξ z.1 (tubularNormalCoord ξ z.2) /
    tubularJac ξ (tubularProj ξ z.2) (tubularNormalCoord ξ z.2)

lemma exactExchangeJac_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    exactExchangeJac ξ z =
      tubularJac ξ z.1 (tubularNormalCoord ξ z.2) /
        tubularJac ξ (tubularProj ξ z.2) (tubularNormalCoord ξ z.2) := by
  rfl

theorem exactExchangeJac_nonneg (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ exactExchangeJac ξ z :=
  div_nonneg (tubularJac_nonneg _ _ _) (tubularJac_nonneg _ _ _)

/-- Gram determinant exchange Jacobian approximation
`|\widehat{J}_S(q, x)| = √(det G(q) / det G(P(x)))`. -/
noncomputable def gramExchangeJac (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((gramMatrix ξ z.1).det / (gramMatrix ξ (tubularProj ξ z.2)).det)

lemma gramExchangeJac_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    gramExchangeJac ξ z =
      Real.sqrt ((gramMatrix ξ z.1).det / (gramMatrix ξ (tubularProj ξ z.2)).det) := by
  rfl

theorem gramExchangeJac_nonneg (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ gramExchangeJac ξ z :=
  Real.sqrt_nonneg _

/-- **Theorem 4.3(i)** (operator form):
`exactExchangeJac` factors into `gramExchangeJac` times the ratio of tangent Jacobian
determinants. -/
theorem exactExchangeJac_eq_gram_mul_det_ratio
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : z.1 ∈ implicitManifold ξ) (hqx : tubularProj ξ z.2 ∈ implicitManifold ξ) :
    exactExchangeJac ξ z =
      gramExchangeJac ξ z *
        (|(tangentJacobianOp ξ z.1 (tubularNormalCoord ξ z.2)).toLinearMap.det| /
          |(tangentJacobianOp ξ (tubularProj ξ z.2)
            (tubularNormalCoord ξ z.2)).toLinearMap.det|) := by
  have hgq := (det_gramMatrix_pos_of_mem hξ hq).le
  have hsqrt_ne : Real.sqrt (gramMatrix ξ (tubularProj ξ z.2)).det ≠ 0 :=
    (Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hqx)).ne'
  rw [exactExchangeJac_def, tubularJac_def, tubularJac_def, gramExchangeJac_def,
    Real.sqrt_div hgq]
  field_simp [hsqrt_ne]

/-- **Theorem 4.3(i)** (frame matrix form): explicit formula for
`exactExchangeJac` in any orthonormal tangent frames `U_q` at `q = z.1` and `U_qx` at
`q_x = P(z.2)`. -/
theorem exactExchangeJac_eq_frame_formula
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : z.1 ∈ implicitManifold ξ) (hqx : tubularProj ξ z.2 ∈ implicitManifold ξ)
    {U_q U_qx : Fin (n - m) → EuclideanSpace ℝ (Fin n)}
    (horth_q : Orthonormal ℝ U_q) (htan_q : ∀ j : Fin (n - m), fderiv ℝ ξ z.1 (U_q j) = 0)
    (horth_qx : Orthonormal ℝ U_qx)
    (htan_qx : ∀ j : Fin (n - m), fderiv ℝ ξ (tubularProj ξ z.2) (U_qx j) = 0) :
    exactExchangeJac ξ z =
      Real.sqrt ((gramMatrix ξ z.1).det / (gramMatrix ξ (tubularProj ξ z.2)).det) *
        (|(tangentJacobianMatrix ξ z.1 (tubularNormalCoord ξ z.2) U_q).det| /
          |(tangentJacobianMatrix ξ (tubularProj ξ z.2)
            (tubularNormalCoord ξ z.2) U_qx).det|) := by
  rw [exactExchangeJac_eq_gram_mul_det_ratio hξ hq hqx, gramExchangeJac_def,
    det_tangentJacobianOp_eq_of_orthonormal hξ hq _ horth_q htan_q,
    det_tangentJacobianOp_eq_of_orthonormal hξ hqx _ horth_qx htan_qx]

/-- Multiplicative involution identity `exactExchangeJac ξ z * exactExchangeJac ξ (S z) = 1`
on `involutiveTube ξ τ` whenever both tangent Jacobians are positive. -/
theorem exactExchangeJac_involutive_mul
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ involutiveTube ξ τ)
    (hjac1 : 0 < tubularJac ξ z.1 (tubularNormalCoord ξ z.2))
    (hjac2 : 0 < tubularJac ξ (tubularProj ξ z.2) (tubularNormalCoord ξ z.2)) :
    exactExchangeJac ξ z * exactExchangeJac ξ (exchangeMap ξ τ z) = 1 := by
  rcases (mem_involutiveTube_iff).mp hz with ⟨hz1, _, _, hproj⟩
  rw [exchangeMap_of_mem hz, exactExchangeJac_def, exactExchangeJac_def]
  dsimp only
  rw [hproj, tubularNormalCoord_normalBundleInv_eq hξ hz1 hproj]
  field_simp [hjac1.ne', hjac2.ne']

/-- Multiplicative involution identity `gramExchangeJac ξ z * gramExchangeJac ξ (S z) = 1`
on `involutiveTube ξ τ`. -/
theorem gramExchangeJac_involutive_mul
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ involutiveTube ξ τ) :
    gramExchangeJac ξ z * gramExchangeJac ξ (exchangeMap ξ τ z) = 1 := by
  obtain ⟨_, _, _, _, _, hright⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  rcases (mem_involutiveTube_iff).mp hz with ⟨hz1, hz2, _, hproj⟩
  have hg1 := det_gramMatrix_pos_of_mem hξ hz1
  have hg2 := det_gramMatrix_pos_of_mem hξ (hright z.2 hz2).1
  rw [exchangeMap_of_mem hz, gramExchangeJac_def, gramExchangeJac_def]
  dsimp only
  rw [hproj, Real.sqrt_div hg1.le, Real.sqrt_div hg2.le]
  have hs1 : Real.sqrt (gramMatrix ξ z.1).det ≠ 0 := (Real.sqrt_pos.mpr hg1).ne'
  have hs2 : Real.sqrt (gramMatrix ξ (tubularProj ξ z.2)).det ≠ 0 := (Real.sqrt_pos.mpr hg2).ne'
  field_simp [hs1, hs2]

private lemma abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι)
    (lam : ι → ℝ) {r : ℝ} (hr1 : r ≤ 1) (hlam : ∀ i ∈ s, |lam i| ≤ r) :
    |(∏ i ∈ s, (1 + lam i)) - 1| ≤ ((2 : ℝ) ^ s.card - 1) * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha_le : |lam a| ≤ r := hlam a (Finset.mem_insert_self a s)
    have hs_le : |(∏ i ∈ s, (1 + lam i)) - 1| ≤ ((2 : ℝ) ^ s.card - 1) * r :=
      ih fun i hi ↦ hlam i (Finset.mem_insert_of_mem hi)
    have h1a : |1 + lam a| ≤ 2 := by
      have := abs_add_le 1 (lam a); rw [abs_one] at this; linarith
    have hdecomp : (1 + lam a) * (∏ i ∈ s, (1 + lam i)) - 1 =
        (1 + lam a) * ((∏ i ∈ s, (1 + lam i)) - 1) + lam a := by ring
    rw [hdecomp]
    calc |(1 + lam a) * ((∏ i ∈ s, (1 + lam i)) - 1) + lam a|
      _ ≤ |1 + lam a| * |(∏ i ∈ s, (1 + lam i)) - 1| + |lam a| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (((2 : ℝ) ^ s.card - 1) * r) + r := by gcongr
      _ = ((2 : ℝ) ^ (s.card + 1) - 1) * r := by ring

/-- Pointwise eigenvalue bounds on `(tangentJacobianOp ξ q v).toLinearMap.det` when
`‖tangentHessianOp ξ q v‖ ≤ 1 / 2`: positivity `(1/2)^(n-m) ≤ det ≤ (3/2)^(n-m)` and
linearization `|det - 1| ≤ 2^(n-m) * ‖tangentHessianOp ξ q v‖`. -/
theorem det_tangentJacobianOp_bounds
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ implicitManifold ξ)
    {v : EuclideanSpace ℝ (Fin m)} (hE : ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ (n - m) ≤ (tangentJacobianOp ξ q v).toLinearMap.det ∧
    (tangentJacobianOp ξ q v).toLinearMap.det ≤ (3 / 2 : ℝ) ^ (n - m) ∧
    |(tangentJacobianOp ξ q v).toLinearMap.det - 1| ≤
      (2 : ℝ) ^ (n - m) * ‖tangentHessianOp ξ q v‖ := by
  have hc2 : ContDiffAt ℝ 2 ξ q := (hξ.smooth.contDiffAt (x := q)).of_le (by simp)
  have hsym := isSymmetric_tangentHessianOp hc2 v
  have hd : Module.finrank ℝ (cotangentSpace ξ q) = n - m :=
    (finrank_cotangentSpace_of_mem hξ hq).2
  let b := hsym.eigenvectorBasis hd
  let lam : Fin (n - m) → ℝ := fun j ↦ hsym.eigenvalues hd j
  have hlam_le : ∀ j : Fin (n - m), |lam j| ≤ ‖tangentHessianOp ξ q v‖ := fun j ↦ by
    have heig := hsym.apply_eigenvectorBasis hd j
    have hnorm_b : ‖b j‖ = 1 := b.orthonormal.1 j
    have h1 : ‖(tangentHessianOp ξ q v) (b j)‖ = |lam j| := by
      change ‖(tangentHessianOp ξ q v).toLinearMap (b j)‖ = |lam j|
      rw [heig, norm_smul, Real.norm_eq_abs, hnorm_b, mul_one]; rfl
    rw [← h1]
    exact (ContinuousLinearMap.le_opNorm (tangentHessianOp ξ q v) (b j)).trans
      (by rw [hnorm_b, mul_one])
  have hdet_eq : (tangentJacobianOp ξ q v).toLinearMap.det = ∏ j : Fin (n - m), (1 + lam j) := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis (tangentJacobianOp ξ q v).toLinearMap =
        Matrix.diagonal fun j ↦ 1 + lam j := by
      ext j k
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
        ContinuousLinearMap.coe_coe, tangentJacobianOp_apply, inner_add_right]
      change ⟪b j, b k⟫_ℝ + ⟪b j, (tangentHessianOp ξ q v).toLinearMap (b k)⟫_ℝ = _
      rw [hsym.apply_eigenvectorBasis hd k, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal j k]
      by_cases hjk : j = k
      · subst hjk; simp [lam]
      · simp [hjk]
    rw [hdiag, Matrix.det_diagonal]
  rw [hdet_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hconst : (∏ _j : Fin (n - m), (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (n - m) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
    linarith [(abs_le.mp ((hlam_le j).trans hE)).1]
  · have hconst : (∏ _j : Fin (n - m), (3 / 2 : ℝ)) = (3 / 2 : ℝ) ^ (n - m) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hconst]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
    · linarith [(abs_le.mp ((hlam_le j).trans hE)).1]
    · linarith [(abs_le.mp ((hlam_le j).trans hE)).2]
  · have hprod := abs_prod_one_add_sub_one_le (Finset.univ : Finset (Fin (n - m))) lam
      (r := ‖tangentHessianOp ξ q v‖) (hE.trans (by norm_num)) (fun j _ ↦ hlam_le j)
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg (tangentHessianOp ξ q v)))

theorem abs_det_tangentJacobianOp_sub_one_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ implicitManifold ξ) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) q‖ ≤ C)
    {v : EuclideanSpace ℝ (Fin m)} (hE : ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    |(tangentJacobianOp ξ q v).toLinearMap.det - 1| ≤
      (2 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1)) * ‖v‖ := by
  have hc2 : ContDiffAt ℝ 2 ξ q := (hξ.smooth.contDiffAt (x := q)).of_le (by simp)
  calc |(tangentJacobianOp ξ q v).toLinearMap.det - 1|
    _ ≤ (2 : ℝ) ^ (n - m) * ‖tangentHessianOp ξ q v‖ :=
        (det_tangentJacobianOp_bounds hξ hq hE).2.2
    _ ≤ (2 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1) * ‖v‖) := by
        gcongr; exact norm_tangentHessianOp_le hC hc2 hH v
    _ = (2 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1)) * ‖v‖ := by ring

/-- Pointwise Lipschitz bound on `|exactExchangeJac ξ z - gramExchangeJac ξ z|` and two-sided
positive bounds on `exactExchangeJac ξ z` and `gramExchangeJac ξ z` when `‖E(q, v)‖ ≤ 1 / 2`
and `det G ∈ [c_min, c_max]`. -/
theorem exactExchangeJac_sub_gramExchangeJac_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ConstraintAssumptions ξ)
    {C c_min c_max : ℝ} (hC : 0 ≤ C) (hc_min : 0 < c_min)
    (hH : ∀ q ∈ implicitManifold ξ, ∀ i : Fin m,
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) q‖ ≤ C)
    (hG : ∀ q ∈ implicitManifold ξ,
      c_min ≤ (gramMatrix ξ q).det ∧ (gramMatrix ξ q).det ≤ c_max)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : z.1 ∈ implicitManifold ξ) (hqx : tubularProj ξ z.2 ∈ implicitManifold ξ)
    (hE1 : ‖tangentHessianOp ξ z.1 (tubularNormalCoord ξ z.2)‖ ≤ 1 / 2)
    (hE2 : ‖tangentHessianOp ξ (tubularProj ξ z.2) (tubularNormalCoord ξ z.2)‖ ≤ 1 / 2) :
    |exactExchangeJac ξ z - gramExchangeJac ξ z| ≤
      Real.sqrt (c_max / c_min) *
        (2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1))) * ‖tubularNormalCoord ξ z.2‖ ∧
    Real.sqrt (c_min / c_max) * (1 / 3 : ℝ) ^ (n - m) ≤ exactExchangeJac ξ z ∧
    exactExchangeJac ξ z ≤ Real.sqrt (c_max / c_min) * (3 : ℝ) ^ (n - m) ∧
    Real.sqrt (c_min / c_max) ≤ gramExchangeJac ξ z ∧
    gramExchangeJac ξ z ≤ Real.sqrt (c_max / c_min) := by
  set v := tubularNormalCoord ξ z.2
  obtain ⟨h1_lo, h1_hi, _⟩ := det_tangentJacobianOp_bounds hξ hq hE1
  obtain ⟨h2_lo, h2_hi, _⟩ := det_tangentJacobianOp_bounds hξ hqx hE2
  have hd1_pos : 0 < (tangentJacobianOp ξ z.1 v).toLinearMap.det :=
    lt_of_lt_of_le (by positivity) h1_lo
  have hd2_pos : 0 < (tangentJacobianOp ξ (tubularProj ξ z.2) v).toLinearMap.det :=
    lt_of_lt_of_le (by positivity) h2_lo
  have h1_err := abs_det_tangentJacobianOp_sub_one_le hξ hq hC (hH z.1 hq) hE1
  have h2_err := abs_det_tangentJacobianOp_sub_one_le hξ hqx hC (hH _ hqx) hE2
  obtain ⟨hg1_lo, hg1_hi⟩ := hG z.1 hq
  obtain ⟨hg2_lo, hg2_hi⟩ := hG _ hqx
  have hc_max : 0 < c_max := lt_of_lt_of_le hc_min (hg1_lo.trans hg1_hi)
  have hgram_hi : gramExchangeJac ξ z ≤ Real.sqrt (c_max / c_min) := by
    rw [gramExchangeJac_def]
    exact Real.sqrt_le_sqrt (div_le_div₀ hc_max.le hg1_hi hc_min hg2_lo)
  have hgram_lo : Real.sqrt (c_min / c_max) ≤ gramExchangeJac ξ z := by
    rw [gramExchangeJac_def]
    exact Real.sqrt_le_sqrt
      (div_le_div₀ (hc_min.le.trans hg1_lo) hg1_lo (lt_of_lt_of_le hc_min hg2_lo) hg2_hi)
  rw [exactExchangeJac_eq_gram_mul_det_ratio hξ hq hqx, abs_of_pos hd1_pos, abs_of_pos hd2_pos]
  set d1 := (tangentJacobianOp ξ z.1 v).toLinearMap.det
  set d2 := (tangentJacobianOp ξ (tubularProj ξ z.2) v).toLinearMap.det
  have hrat_hi : d1 / d2 ≤ (3 : ℝ) ^ (n - m) := by
    rw [div_le_iff₀ hd2_pos]
    calc d1 ≤ (3 / 2 : ℝ) ^ (n - m) := h1_hi
      _ = (3 : ℝ) ^ (n - m) * (1 / 2 : ℝ) ^ (n - m) := by rw [← mul_pow]; norm_num
      _ ≤ (3 : ℝ) ^ (n - m) * d2 := by gcongr
  have hrat_lo : (1 / 3 : ℝ) ^ (n - m) ≤ d1 / d2 := by
    rw [le_div_iff₀ hd2_pos]
    calc (1 / 3 : ℝ) ^ (n - m) * d2 ≤ (1 / 3 : ℝ) ^ (n - m) * (3 / 2 : ℝ) ^ (n - m) := by gcongr
      _ = (1 / 2 : ℝ) ^ (n - m) := by rw [← mul_pow]; norm_num
      _ ≤ d1 := h1_lo
  have hrat_err : |d1 / d2 - 1| ≤
      (2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1))) * ‖v‖ := by
    have heq : d1 / d2 - 1 = ((d1 - 1) - (d2 - 1)) / d2 := by
      rw [div_sub_one hd2_pos.ne']; congr 1; ring
    rw [heq, abs_div, abs_of_pos hd2_pos, div_le_iff₀ hd2_pos]
    have hnum : |(d1 - 1) - (d2 - 1)| ≤
        2 * ((2 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1)) * ‖v‖) := by
      linarith [abs_sub (d1 - 1) (d2 - 1)]
    have hden : ((2 : ℝ) ^ (n - m))⁻¹ ≤ d2 := by
      rw [← inv_pow]; simpa [one_div] using h2_lo
    have hmul : (2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1))) * ‖v‖ *
        ((2 : ℝ) ^ (n - m))⁻¹ = 2 * ((2 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1)) * ‖v‖) := by
      have h4 : (4 : ℝ) ^ (n - m) = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (n - m) := by
        rw [← mul_pow]; norm_num
      have h2ne : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
      rw [h4]; field_simp [h2ne]
    calc |(d1 - 1) - (d2 - 1)|
      _ ≤ (2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1))) * ‖v‖ * ((2 : ℝ) ^ (n - m))⁻¹ := by
          rwa [hmul]
      _ ≤ (2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1))) * ‖v‖ * d2 := by gcongr
  refine ⟨?_, mul_le_mul hgram_lo hrat_lo (by positivity) (Real.sqrt_nonneg _),
    mul_le_mul hgram_hi hrat_hi (div_nonneg hd1_pos.le hd2_pos.le) (Real.sqrt_nonneg _),
    hgram_lo, hgram_hi⟩
  have hdiff : gramExchangeJac ξ z * (d1 / d2) - gramExchangeJac ξ z =
      gramExchangeJac ξ z * (d1 / d2 - 1) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (gramExchangeJac_nonneg _ _)]
  calc gramExchangeJac ξ z * |d1 / d2 - 1|
    _ ≤ Real.sqrt (c_max / c_min) *
        ((2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1))) * ‖v‖) :=
        mul_le_mul hgram_hi hrat_err (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

end ExchangeJacobianAndLinearization

end Papers.arxiv_2604_22055

