module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07206.Defs
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Precision-Weighted Projection, Gaussian Minimax Inference, and Block Misspecification

This module formalizes parts (i)--(iii) of Theorem 4 and Appendices C.1--C.4 of Zavier Li,
*Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions*
(`arXiv:2607.07206v2`).

## Main declarations

* `Papers.arxiv_2607_07206.precisionResidual`, `precisionShadow`,
  `existsUnique_precisionShadow`, `precisionShadow_variational_ineq`,
  `precisionResidual_dual_le`, `precisionResidual_dual_eq_at_opt`,
  `iSup_precisionResidual_dual`, `abs_precisionResidual_sub_le`, `precisionResidual_anti`.
* `Papers.arxiv_2607_07206.gaussianObsLaw`, `infoOp`, `glsCanonicalEstimator`,
  `gaussianObsLaw_eq_iff`, `existsUnique_orthogonal_repr_gaussianObsLaw`,
  `integral_norm_sq_glsCanonicalEstimator`, `minimax_lintegral_risk_eq_trace`,
  `minimax_real_risk_eq_trace`, `map_quadForm_glsCanonicalEstimator_eq_chiSquared`.
* `Papers.arxiv_2607_07206.map_norm_sq_starProjection_multivariateGaussian`,
  `whitenedResidualBlockOp`, `map_norm_sq_whitenedResidualBlock_eq_noncentralChiSquared`,
  `map_norm_sq_whitenedResidualBlock_eq_chiSquared`, `whitenedOrthogonalResidual`,
  `misspecified_gls_mse_decomposition`,
  `map_norm_sq_whitenedOrthogonalResidual_eq_noncentralChiSquared`.

## Source correspondence

* `sections/06_observation_design.tex`, Theorem 4(i), and
  `appendix/c_observation_proof.tex`, Section C.1, `\label{eq:projection-variational-inequality}`.
* `sections/06_observation_design.tex`, Theorem 4(ii), and
  `appendix/c_observation_proof.tex`, Section C.2.
* `sections/06_observation_design.tex`, Theorem 4(iii), and
  `appendix/c_observation_proof.tex`, Sections C.3--C.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open MeasureTheory ProbabilityTheory Matrix Submodule VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Precision-weighted projection, support duality, stability, and nesting -/

/-- Precision-weighted residual distance $\delta_{\mathcal{M}}(y) = \inf_{m \in \mathcal{M}}
\|y - m\|_{V^{-1}}$. -/
noncomputable def precisionResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (M : Set (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) : ℝ :=
  sInf ((fun m ↦ mahalanobisDist V m y) '' M)

private theorem posDefInvSqrt_whiten_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    Matrix.posDefInvSqrt V * V * (Matrix.posDefInvSqrt V)ᵀ = 1 := by
  have hcov : V = Matrix.covSqrt V * Matrix.covSqrt V := hV.posSemidef.covSqrt_mul_self.symm
  conv_lhs => rw [hV.isSymm_posDefInvSqrt.eq]; enter [1, 2]; rw [hcov]
  calc Matrix.posDefInvSqrt V * (Matrix.covSqrt V * Matrix.covSqrt V) * Matrix.posDefInvSqrt V
      = (Matrix.posDefInvSqrt V * Matrix.covSqrt V) *
          (Matrix.covSqrt V * Matrix.posDefInvSqrt V) := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hV.posDefInvSqrt_mul_covSqrt, hV.covSqrt_mul_posDefInvSqrt, one_mul]

private noncomputable def whitenLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.ofLinearMap (Matrix.posDefInvSqrt V).toEuclideanLin (Matrix.covSqrt V).toEuclideanLin
    (LinearMap.ext fun x ↦ PiLp.ext fun i ↦ by
      change (Matrix.posDefInvSqrt V *ᵥ (Matrix.covSqrt V *ᵥ x.ofLp)) i = x.ofLp i
      rw [Matrix.mulVec_mulVec, hV.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec])
    (LinearMap.ext fun x ↦ PiLp.ext fun i ↦ by
      change (Matrix.covSqrt V *ᵥ (Matrix.posDefInvSqrt V *ᵥ x.ofLp)) i = x.ofLp i
      rw [Matrix.mulVec_mulVec, hV.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec])

private theorem inner_whiten_eq_mahalanobis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (x z : EuclideanSpace ℝ ι) :
    ⟪(Matrix.posDefInvSqrt V).toEuclideanLin x,
      (Matrix.posDefInvSqrt V).toEuclideanLin z⟫_ℝ = ⟪x, V⁻¹.toEuclideanLin z⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  change (Matrix.posDefInvSqrt V *ᵥ z.ofLp) ⬝ᵥ (Matrix.posDefInvSqrt V *ᵥ x.ofLp) =
    (V⁻¹ *ᵥ z.ofLp) ⬝ᵥ x.ofLp
  rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    hV.isSymm_posDefInvSqrt.eq, Matrix.mulVec_mulVec, hV.posDefInvSqrt_mul_self, dotProduct_comm]

private theorem inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  exact dotProduct_comm _ _

/-- For positive definite `V`, `mahalanobisForm V y = ‖V^{-1/2} y‖_2^2`. -/
theorem mahalanobisForm_eq_norm_whiten_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (y : EuclideanSpace ℝ ι) :
    mahalanobisForm V y = ‖(Matrix.posDefInvSqrt V).toEuclideanLin y‖ ^ 2 := by
  rw [mahalanobisForm_def, ← inner_whiten_eq_mahalanobis hV y y, real_inner_self_eq_norm_sq]

/-- For positive definite `V`, `mahalanobisDist V m y = ‖V^{-1/2} (y - m)‖_2`. -/
theorem mahalanobisDist_eq_norm_whiten {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (m y : EuclideanSpace ℝ ι) :
    mahalanobisDist V m y = ‖(Matrix.posDefInvSqrt V).toEuclideanLin (y - m)‖ := by
  rw [mahalanobisDist_def, mahalanobisForm_eq_norm_whiten_sq hV, Real.sqrt_sq (norm_nonneg _)]

private theorem bddBelow_mahalanobisDist_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (M : Set (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    BddBelow ((fun m ↦ mahalanobisDist V m y) '' M) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _⟩

private theorem hilbert_convex_proj_existsUnique_and_vi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (u : E) :
    (∃! v : E, v ∈ K ∧ ∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖) ∧
      (∀ v ∈ K, (∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖) → ∀ w ∈ K, ⟪u - v, w - v⟫_ℝ ≤ 0) := by
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖u - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hvi_of_min : ∀ v ∈ K, (∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖) → ∀ w ∈ K, ⟪u - v, w - v⟫_ℝ ≤ 0 := by
    intro v hv hmin
    have h_eq : ‖u - v‖ = ⨅ w : K, ‖u - w‖ := le_antisymm
      (@le_ciInf ℝ K _ hK_ne.to_subtype (fun w : K ↦ ‖u - w‖) ‖u - v‖ fun w ↦ hmin w.1 w.2)
      (@ciInf_le ℝ K _ _ hbdd ⟨v, hv⟩)
    exact (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv).mp h_eq
  refine ⟨?_, hvi_of_min⟩
  obtain ⟨v₀, hv₀K, hv₀_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_cl.isComplete hK_conv u
  have hv₀_min : ∀ w ∈ K, ‖u - v₀‖ ≤ ‖u - w‖ := fun w hw ↦
    hv₀_eq ▸ @ciInf_le ℝ K _ _ hbdd ⟨w, hw⟩
  refine ⟨v₀, ⟨hv₀K, hv₀_min⟩, ?_⟩
  rintro v₁ ⟨hv₁K, hv₁_min⟩
  have hi₀ := hvi_of_min v₀ hv₀K hv₀_min v₁ hv₁K
  have hi₁ := hvi_of_min v₁ hv₁K hv₁_min v₀ hv₀K
  have hsum : ⟪v₁ - v₀, v₁ - v₀⟫_ℝ = ⟪u - v₀, v₁ - v₀⟫_ℝ + ⟪u - v₁, v₀ - v₁⟫_ℝ := by
    calc ⟪v₁ - v₀, v₁ - v₀⟫_ℝ = ⟪(u - v₀) - (u - v₁), v₁ - v₀⟫_ℝ := by congr 1; abel
      _ = ⟪u - v₀, v₁ - v₀⟫_ℝ - ⟪u - v₁, -(v₀ - v₁)⟫_ℝ := by rw [inner_sub_left, neg_sub]
      _ = ⟪u - v₀, v₁ - v₀⟫_ℝ + ⟪u - v₁, v₀ - v₁⟫_ℝ := by rw [inner_neg_right, sub_neg_eq_add]
  have h0 : ‖v₁ - v₀‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v₁ - v₀‖]))

/-- Every vector `y` admits a unique precision-weighted shadow $\widehat{m} \in \mathcal{M}$
minimizing $\frac{1}{2}\|y - m\|_{V^{-1}}^2$ over a nonempty closed convex class `M`. -/
theorem existsUnique_precisionShadow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι) :
    ∃! m : EuclideanSpace ℝ ι, m ∈ M ∧
      ∀ m' ∈ M, (1 / 2 : ℝ) * mahalanobisForm V (y - m) ≤
        (1 / 2 : ℝ) * mahalanobisForm V (y - m') := by
  let e := whitenLinearEquiv hV
  have hK_cl : IsClosed (e '' M) :=
    (Set.image_eq_preimage_of_inverse e.left_inv e.right_inv) ▸
      hM_cl.preimage e.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨⟨v₀, ⟨⟨m₀, hm₀M, rfl⟩, hv₀_min⟩, hv₀_uniq⟩, _⟩ :=
    hilbert_convex_proj_existsUnique_and_vi (hM_ne.image e) hK_cl
      (hM_conv.linear_image e.toLinearMap) (e y)
  have he_sq : ∀ u, mahalanobisForm V u = ‖e u‖ ^ 2 := mahalanobisForm_eq_norm_whiten_sq hV
  refine ⟨m₀, ⟨hm₀M, fun m' hm' ↦ ?_⟩, ?_⟩
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hv₀_min (e m') (Set.mem_image_of_mem e hm')) 2
    rw [he_sq, he_sq, map_sub, map_sub]; linarith
  · rintro m₁ ⟨hm₁M, hm₁_min⟩
    refine e.injective (hv₀_uniq (e m₁) ⟨Set.mem_image_of_mem e hm₁M, ?_⟩)
    rintro _ ⟨m', hm', rfl⟩
    have h := hm₁_min m' hm'; rw [he_sq, he_sq, map_sub, map_sub] at h
    nlinarith [norm_nonneg (e y - e m₁), norm_nonneg (e y - e m')]

/-- Unique precision-weighted projection $\widehat{m} \in \mathcal{M}$ of `y` onto `M`. -/
noncomputable def precisionShadow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (existsUnique_precisionShadow hV hM_ne hM_cl hM_conv y).choose

/-- Membership $\widehat{m} \in \mathcal{M}$ of `precisionShadow`. -/
theorem precisionShadow_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι) :
    precisionShadow hV hM_ne hM_cl hM_conv y ∈ M :=
  (existsUnique_precisionShadow hV hM_ne hM_cl hM_conv y).choose_spec.1.1

/-- Optimality of `precisionShadow` for $\frac{1}{2}\|y - m\|_{V^{-1}}^2$ over `M`. -/
theorem precisionShadow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι)
    {m : EuclideanSpace ℝ ι} (hm : m ∈ M) :
    (1 / 2 : ℝ) * mahalanobisForm V (y - precisionShadow hV hM_ne hM_cl hM_conv y) ≤
      (1 / 2 : ℝ) * mahalanobisForm V (y - m) :=
  (existsUnique_precisionShadow hV hM_ne hM_cl hM_conv y).choose_spec.1.2 m hm

/-- Residual identity $\delta_{\mathcal{M}}(y) = \|y - \widehat{m}\|_{V^{-1}}$. -/
theorem precisionResidual_eq_mahalanobisDist_shadow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι) :
    precisionResidual V M y =
      mahalanobisDist V (precisionShadow hV hM_ne hM_cl hM_conv y) y := by
  refine le_antisymm (csInf_le (bddBelow_mahalanobisDist_image V M y)
    ⟨_, precisionShadow_mem hV hM_ne hM_cl hM_conv y, rfl⟩) (le_csInf (hM_ne.image _) ?_)
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  have h := precisionShadow_le hV hM_ne hM_cl hM_conv y hm
  rw [mahalanobisForm_eq_norm_whiten_sq hV, mahalanobisForm_eq_norm_whiten_sq hV] at h
  rw [mahalanobisDist_eq_norm_whiten hV, mahalanobisDist_eq_norm_whiten hV]
  nlinarith [norm_nonneg ((Matrix.posDefInvSqrt V).toEuclideanLin
      (y - precisionShadow hV hM_ne hM_cl hM_conv y)),
    norm_nonneg ((Matrix.posDefInvSqrt V).toEuclideanLin (y - m))]

/-- First-order variational inequality $(y - \widehat{m})^\top V^{-1} (m - \widehat{m}) \le 0$
for all $m \in \mathcal{M}$. -/
theorem precisionShadow_variational_ineq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι)
    {m : EuclideanSpace ℝ ι} (hm : m ∈ M) :
    (y - precisionShadow hV hM_ne hM_cl hM_conv y).ofLp ⬝ᵥ
      (V⁻¹ *ᵥ (m - precisionShadow hV hM_ne hM_cl hM_conv y).ofLp) ≤ 0 := by
  set mHat := precisionShadow hV hM_ne hM_cl hM_conv y
  rw [← inner_toEuclideanLin_eq_dotProduct, ← inner_whiten_eq_mahalanobis hV]
  let e := whitenLinearEquiv hV
  have hK_cl : IsClosed (e '' M) :=
    (Set.image_eq_preimage_of_inverse e.left_inv e.right_inv) ▸
      hM_cl.preimage e.symm.toLinearMap.continuous_of_finiteDimensional
  have hvi := (hilbert_convex_proj_existsUnique_and_vi (hM_ne.image e) hK_cl
    (hM_conv.linear_image e.toLinearMap) (e y)).2 (e mHat)
    (Set.mem_image_of_mem e (precisionShadow_mem hV hM_ne hM_cl hM_conv y)) ?_
    (e m) (Set.mem_image_of_mem e hm)
  · simpa [e, whitenLinearEquiv, map_sub] using hvi
  · rintro _ ⟨m', hm', rfl⟩
    have h := precisionShadow_le hV hM_ne hM_cl hM_conv y hm'
    have he_sq : ∀ u, mahalanobisForm V u = ‖e u‖ ^ 2 := mahalanobisForm_eq_norm_whiten_sq hV
    rw [he_sq, he_sq, map_sub, map_sub] at h
    nlinarith [norm_nonneg (e y - e mHat), norm_nonneg (e y - e m')]

private theorem weighted_young_ineq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (q r : EuclideanSpace ℝ ι) :
    q.ofLp ⬝ᵥ r.ofLp - (1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp)) ≤
      (1 / 2 : ℝ) * mahalanobisDist V 0 r ^ 2 := by
  have hnonneg : 0 ≤ ‖(Matrix.covSqrt V).toEuclideanLin q -
      (Matrix.posDefInvSqrt V).toEuclideanLin r‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, ← show mahalanobisDist V 0 r =
      ‖(Matrix.posDefInvSqrt V).toEuclideanLin r‖ by
    simpa [sub_zero] using mahalanobisDist_eq_norm_whiten hV 0 r] at hnonneg
  have hSq : ‖(Matrix.covSqrt V).toEuclideanLin q‖ ^ 2 = q.ofLp ⬝ᵥ (V *ᵥ q.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change (Matrix.covSqrt V *ᵥ q.ofLp) ⬝ᵥ (Matrix.covSqrt V *ᵥ q.ofLp) = _
    conv_lhs => enter [1]; rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, (Matrix.isSymm_covSqrt V).eq, Matrix.mulVec_mulVec,
      hV.posSemidef.covSqrt_mul_self]
  have hSW : ⟪(Matrix.covSqrt V).toEuclideanLin q,
      (Matrix.posDefInvSqrt V).toEuclideanLin r⟫_ℝ = q.ofLp ⬝ᵥ r.ofLp := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    change (Matrix.posDefInvSqrt V *ᵥ r.ofLp) ⬝ᵥ (Matrix.covSqrt V *ᵥ q.ofLp) = _
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      (Matrix.isSymm_covSqrt V).eq, Matrix.mulVec_mulVec, hV.covSqrt_mul_posDefInvSqrt,
      Matrix.one_mulVec]
  linarith

private theorem innerₗ_euclideanSpace_eq_dotProduct {ι : Type*} [Fintype ι]
    (m q : EuclideanSpace ℝ ι) :
    innerₗ (EuclideanSpace ℝ ι) m q = q.ofLp ⬝ᵥ m.ofLp := by
  rw [innerₗ_apply_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

/-- Weak support-duality upper bound for all dual vectors `q : EuclideanSpace ℝ ι`. -/
theorem precisionResidual_dual_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)} (hM_ne : M.Nonempty)
    (y q : EuclideanSpace ℝ ι) :
    ((q.ofLp ⬝ᵥ y.ofLp : ℝ) : EReal) -
        VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q -
        (((1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp)) : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * precisionResidual V M y ^ 2 : ℝ) : EReal) := by
  rcases hM_ne with ⟨m₀, hm₀⟩
  cases hsup : VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q using EReal.rec
    with
  | bot =>
    have hle : ((q.ofLp ⬝ᵥ m₀.ofLp : ℝ) : EReal) ≤
        VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q := by
      simpa [innerₗ_euclideanSpace_eq_dotProduct m₀ q] using
        VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ ι)) hm₀ q
    rw [hsup] at hle; exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  | top => simp
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    set lhs := q.ofLp ⬝ᵥ y.ofLp - s - (1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp))
    have hall : ∀ m ∈ M, lhs ≤ (1 / 2 : ℝ) * mahalanobisDist V m y ^ 2 := fun m hm ↦ by
      have hm_le : ((q.ofLp ⬝ᵥ m.ofLp : ℝ) : EReal) ≤
          VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q := by
        simpa [innerₗ_euclideanSpace_eq_dotProduct m q] using
          VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ ι)) hm q
      rw [hsup, EReal.coe_le_coe_iff] at hm_le
      have hy := weighted_young_ineq hV q (y - m)
      have hmd : mahalanobisDist V 0 (y - m) = mahalanobisDist V m y := by
        simp [mahalanobisDist_def]
      have hd : q.ofLp ⬝ᵥ (y - m).ofLp = q.ofLp ⬝ᵥ y.ofLp - q.ofLp ⬝ᵥ m.ofLp := by
        simp [dotProduct_sub]
      dsimp only [lhs]; rw [hmd] at hy; linarith
    by_cases hlhs : lhs ≤ 0
    · nlinarith [sq_nonneg (precisionResidual V M y)]
    · have hlhs' : 0 < lhs := not_le.mp hlhs
      have hne : ((fun m ↦ mahalanobisDist V m y) '' M).Nonempty := ⟨_, m₀, hm₀, rfl⟩
      have hsqrt : √(2 * lhs) ≤ precisionResidual V M y := by
        refine le_csInf hne ?_
        rintro _ ⟨m, hm, rfl⟩
        exact Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, by linarith [hall m hm]⟩
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * lhs), Real.sqrt_nonneg (2 * lhs)]

/-- Attainment of the support-duality objective at $q^\star = V^{-1}(y - \widehat{m})$. -/
theorem precisionResidual_dual_eq_at_opt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι) :
    let mHat := precisionShadow hV hM_ne hM_cl hM_conv y
    let qStar := V⁻¹.toEuclideanLin (y - mHat)
    VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M qStar =
        ((qStar.ofLp ⬝ᵥ mHat.ofLp : ℝ) : EReal) ∧
      ((qStar.ofLp ⬝ᵥ y.ofLp : ℝ) : EReal) -
          VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M qStar -
          (((1 / 2 : ℝ) * (qStar.ofLp ⬝ᵥ (V *ᵥ qStar.ofLp)) : ℝ) : EReal) =
        (((1 / 2 : ℝ) * precisionResidual V M y ^ 2 : ℝ) : EReal) := by
  intro mHat qStar
  have hsupp : VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M qStar =
      ((qStar.ofLp ⬝ᵥ mHat.ofLp : ℝ) : EReal) := by
    refine le_antisymm
      ((VariationalAnalysis.supportFun_le_iff (B := innerₗ (EuclideanSpace ℝ ι))).mpr fun m hm ↦ ?_)
      (?_)
    · rw [innerₗ_euclideanSpace_eq_dotProduct m qStar, EReal.coe_le_coe_iff]
      have hvi := precisionShadow_variational_ineq hV hM_ne hM_cl hM_conv y hm
      have hd : qStar.ofLp ⬝ᵥ m.ofLp - qStar.ofLp ⬝ᵥ mHat.ofLp =
          (y - mHat).ofLp ⬝ᵥ (V⁻¹ *ᵥ (m - mHat).ofLp) := by
        rw [← dotProduct_sub]
        change (V⁻¹ *ᵥ (y - mHat).ofLp) ⬝ᵥ (m - mHat).ofLp = _
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
          ← Matrix.conjTranspose_eq_transpose_of_trivial, hV.inv.isHermitian.eq]
      linarith
    · rw [← innerₗ_euclideanSpace_eq_dotProduct mHat qStar]
      exact VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ ι))
        (precisionShadow_mem hV hM_ne hM_cl hM_conv y) qStar
  refine ⟨hsupp, ?_⟩
  rw [hsupp, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1
  have hVq : V *ᵥ qStar.ofLp = (y - mHat).ofLp := by
    change V *ᵥ (V⁻¹ *ᵥ (y - mHat).ofLp) = _
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit), Matrix.one_mulVec]
  have hqd : qStar.ofLp ⬝ᵥ y.ofLp - qStar.ofLp ⬝ᵥ mHat.ofLp =
      mahalanobisForm V (y - mHat) := by
    rw [← dotProduct_sub, mahalanobisForm_def, inner_toEuclideanLin_eq_dotProduct]
    exact dotProduct_comm (V⁻¹ *ᵥ (y - mHat).ofLp) (y - mHat).ofLp
  have hqVq : qStar.ofLp ⬝ᵥ (V *ᵥ qStar.ofLp) = mahalanobisForm V (y - mHat) := by
    rw [hVq, mahalanobisForm_def, inner_toEuclideanLin_eq_dotProduct]
    exact dotProduct_comm (V⁻¹ *ᵥ (y - mHat).ofLp) (y - mHat).ofLp
  have hres : precisionResidual V M y ^ 2 = mahalanobisForm V (y - mHat) := by
    rw [precisionResidual_eq_mahalanobisDist_shadow hV hM_ne hM_cl hM_conv y,
      mahalanobisDist_eq_norm_whiten hV, ← mahalanobisForm_eq_norm_whiten_sq hV]
  linarith

/-- Master support-duality identity $\frac{1}{2}\delta_{\mathcal{M}}(y)^2 =
\sup_q \{q^\top y - \sigma_{\mathcal{M}}(q) - \frac{1}{2} q^\top V q\}$. -/
theorem iSup_precisionResidual_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)}
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M) (y : EuclideanSpace ℝ ι) :
    (⨆ q : EuclideanSpace ℝ ι,
        (((q.ofLp ⬝ᵥ y.ofLp : ℝ) : EReal) -
          VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q -
          (((1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp)) : ℝ) : EReal))) =
      (((1 / 2 : ℝ) * precisionResidual V M y ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup_le (precisionResidual_dual_le hV hM_ne y)) ?_
  obtain ⟨_, hopt⟩ := precisionResidual_dual_eq_at_opt hV hM_ne hM_cl hM_conv y
  exact hopt ▸ le_iSup (fun q : EuclideanSpace ℝ ι ↦
    ((q.ofLp ⬝ᵥ y.ofLp : ℝ) : EReal) -
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q -
      (((1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp)) : ℝ) : EReal)) _

/-- One-Lipschitz stability $|\delta_{\mathcal{M}}(y) - \delta_{\mathcal{M}}(y')| \le
\|y - y'\|_{V^{-1}}$. -/
theorem abs_precisionResidual_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)} (hM_ne : M.Nonempty)
    (y y' : EuclideanSpace ℝ ι) :
    |precisionResidual V M y - precisionResidual V M y'| ≤ mahalanobisDist V y' y := by
  have hstep : ∀ a b : EuclideanSpace ℝ ι,
      precisionResidual V M a - mahalanobisDist V b a ≤ precisionResidual V M b := fun a b ↦ by
    refine le_csInf (hM_ne.image _) ?_; rintro _ ⟨m, hm, rfl⟩; dsimp only
    have h1 : precisionResidual V M a ≤ mahalanobisDist V m a :=
      csInf_le (bddBelow_mahalanobisDist_image V M a) ⟨m, hm, rfl⟩
    have htri : mahalanobisDist V m a ≤ mahalanobisDist V b a + mahalanobisDist V m b := by
      simp only [mahalanobisDist_eq_norm_whiten hV]
      rw [show a - m = (a - b) + (b - m) by abel, map_add]; exact norm_add_le _ _
    linarith
  have hsymm : mahalanobisDist V y y' = mahalanobisDist V y' y := mahalanobisDist_symm V y y'
  rw [abs_sub_le_iff]; exact ⟨by linarith [hstep y y'], by linarith [hstep y' y]⟩

/-- Nesting monotonicity: $\mathcal{M}_1 \subseteq \mathcal{M}_2 \implies
\delta_{\mathcal{M}_2}(y) \le \delta_{\mathcal{M}_1}(y)$ for nonempty $\mathcal{M}_1$. -/
theorem precisionResidual_anti {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ)
    {M₁ M₂ : Set (EuclideanSpace ℝ ι)} (hM₁_ne : M₁.Nonempty) (hM₁₂ : M₁ ⊆ M₂)
    (y : EuclideanSpace ℝ ι) :
    precisionResidual V M₂ y ≤ precisionResidual V M₁ y :=
  csInf_le_csInf (bddBelow_mahalanobisDist_image V M₂ y) (hM₁_ne.image _) (Set.image_mono hM₁₂)

/-! ### 2. Gaussian identifiability, generalized least squares, and exact minimaxity -/

/-- Gaussian linear observation law $P_z = \mathcal{N}(A z, V)$. -/
noncomputable def gaussianObsLaw {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z] [Module ℝ Z] (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (z : Z) :
    Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (A z) V

/-- Observational identifiability: $P_z = P_{z'} \iff z - z' \in \ker A$. -/
theorem gaussianObsLaw_eq_iff {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z] [Module ℝ Z] (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (z z' : Z) :
    gaussianObsLaw A V z = gaussianObsLaw A V z' ↔ z - z' ∈ LinearMap.ker A := by
  rw [gaussianObsLaw, gaussianObsLaw, LinearMap.mem_ker, map_sub, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hint := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂μ) h
  simpa [ProbabilityTheory.integral_id_multivariateGaussian] using hint

/-- Every coset modulo $\ker A$ has a unique representative in $(\ker A)^\perp$ with the same
Gaussian observation law. -/
theorem existsUnique_orthogonal_repr_gaussianObsLaw {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (z : Z) :
    ∃! z₀ : Z, z₀ ∈ (LinearMap.ker A)ᗮ ∧ gaussianObsLaw A V z₀ = gaussianObsLaw A V z := by
  let K := LinearMap.ker A
  have hk_sub : z - Kᗮ.starProjection z ∈ K := by
    have hd := Submodule.starProjection_add_starProjection_orthogonal (K := K) z
    rw [show z - Kᗮ.starProjection z = K.starProjection z by
      calc z - Kᗮ.starProjection z = (K.starProjection z + Kᗮ.starProjection z) -
          Kᗮ.starProjection z := by rw [hd]
        _ = K.starProjection z := add_sub_cancel_right _ _]
    exact Submodule.starProjection_apply_mem K z
  refine ⟨Kᗮ.starProjection z, ⟨Submodule.starProjection_apply_mem Kᗮ z, ?_⟩, ?_⟩
  · rw [gaussianObsLaw_eq_iff, show Kᗮ.starProjection z - z = -(z - Kᗮ.starProjection z) by abel]
    exact K.neg_mem hk_sub
  · rintro z₁ ⟨hz₁_orth, hz₁_law⟩
    rw [gaussianObsLaw_eq_iff] at hz₁_law
    have hbot : z₁ - Kᗮ.starProjection z ∈ K ⊓ Kᗮ :=
      ⟨by rw [show z₁ - Kᗮ.starProjection z = (z₁ - z) + (z - Kᗮ.starProjection z) by abel]
          exact K.add_mem hz₁_law hk_sub,
       Kᗮ.sub_mem hz₁_orth (Submodule.starProjection_apply_mem Kᗮ z)⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hbot; exact sub_eq_zero.mp hbot

/-- Precision-weighted Fisher information operator $\mathcal{I} = A^* V^{-1} A$. -/
noncomputable def infoOp {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) : Z →ₗ[ℝ] Z :=
  LinearMap.adjoint A ∘ₗ V⁻¹.toEuclideanLin ∘ₗ A

/-- Generalized least-squares canonical estimator
$\widehat{z}(y) = \mathcal{I}^\dagger A^* V^{-1} y$. -/
noncomputable def glsCanonicalEstimator {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] Z :=
  (infoOp A V).moorePenroseInverse ∘ₗ LinearMap.adjoint A ∘ₗ V⁻¹.toEuclideanLin

private theorem moorePenroseInverse_gram_identities
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) :
    ((LinearMap.adjoint T ∘ₗ T).moorePenroseInverse ∘ₗ LinearMap.adjoint T =
        T.moorePenroseInverse) ∧
      ((LinearMap.adjoint T ∘ₗ T).moorePenroseInverse =
        T.moorePenroseInverse ∘ₗ LinearMap.adjoint T.moorePenroseInverse) := by
  let G := LinearMap.adjoint T ∘ₗ T; let P := T.moorePenroseInverse
  have hT := T.isMoorePenroseInverse_moorePenroseInverse
  have hG := G.isMoorePenroseInverse_moorePenroseInverse
  have hG_sa : IsSelfAdjoint G :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint G).mp T.isSymmetric_adjoint_comp_self
  have hGmp_adj : LinearMap.adjoint G.moorePenroseInverse = G.moorePenroseInverse := by
    rw [← LinearMap.moorePenroseInverse_adjoint, LinearMap.isSelfAdjoint_iff'.mp hG_sa]
  constructor
  · refine T.isMoorePenroseInverse_iff_eq_moorePenroseInverse.mp ⟨?_, ?_, ?_, ?_⟩
    · ext x
      have hGx : G (G.moorePenroseInverse (G x) - x) = 0 := by
        simp [map_sub, hG.apply_apply_apply x]
      have hn : ‖T (G.moorePenroseInverse (G x) - x)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
        change ⟪G.moorePenroseInverse (G x) - x, G (G.moorePenroseInverse (G x) - x)⟫_ℝ = 0
        rw [hGx, inner_zero_right]
      have h0 : T (G.moorePenroseInverse (G x)) - T x = 0 := by
        simpa [map_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      exact sub_eq_zero.mp h0
    · ext y; exact congrArg (fun f : E →ₗ[ℝ] E ↦ f (LinearMap.adjoint T y)) hG.comp_comp_self'
    · rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff']
      dsimp only [G] at hGmp_adj
      ext y; simp [LinearMap.comp_assoc, LinearMap.adjoint_comp, hGmp_adj]
    · simpa [G, LinearMap.comp_assoc] using hG.isSymmetric_comp'
  · have hTP : LinearMap.adjoint (T ∘ₗ P) = T ∘ₗ P :=
      LinearMap.isSelfAdjoint_iff'.mp ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
        hT.isSymmetric_comp)
    have hPT : LinearMap.adjoint (P ∘ₗ T) = P ∘ₗ T :=
      LinearMap.isSelfAdjoint_iff'.mp ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
        hT.isSymmetric_comp')
    have hGC : G ∘ₗ (P ∘ₗ LinearMap.adjoint P) = P ∘ₗ T := by
      calc G ∘ₗ (P ∘ₗ LinearMap.adjoint P)
          = LinearMap.adjoint T ∘ₗ LinearMap.adjoint (T ∘ₗ P) ∘ₗ LinearMap.adjoint P := by
            rw [hTP]; simp [G, LinearMap.comp_assoc]
        _ = LinearMap.adjoint (P ∘ₗ (T ∘ₗ P ∘ₗ T)) := by
            simp [LinearMap.adjoint_comp, LinearMap.comp_assoc]
        _ = P ∘ₗ T := by rw [hT.comp_comp_self, hPT]
    have hCG : (P ∘ₗ LinearMap.adjoint P) ∘ₗ G = P ∘ₗ T := by
      calc (P ∘ₗ LinearMap.adjoint P) ∘ₗ G
          = P ∘ₗ LinearMap.adjoint (T ∘ₗ P) ∘ₗ T := by
            simp [G, LinearMap.adjoint_comp, LinearMap.comp_assoc]
        _ = P ∘ₗ (T ∘ₗ P ∘ₗ T) := by rw [hTP, LinearMap.comp_assoc]
        _ = P ∘ₗ T := by rw [hT.comp_comp_self]
    refine (G.isMoorePenroseInverse_iff_eq_moorePenroseInverse.mp ⟨?_, ?_,
      hGC ▸ hT.isSymmetric_comp', hCG ▸ hT.isSymmetric_comp'⟩).symm
    · calc G ∘ₗ (P ∘ₗ LinearMap.adjoint P) ∘ₗ G
          = LinearMap.adjoint (P ∘ₗ T) ∘ₗ (LinearMap.adjoint T ∘ₗ T) := by
            rw [← LinearMap.comp_assoc, hGC, hPT]
        _ = LinearMap.adjoint T ∘ₗ LinearMap.adjoint (T ∘ₗ P) ∘ₗ T := by
            simp [LinearMap.adjoint_comp, LinearMap.comp_assoc]
        _ = LinearMap.adjoint T ∘ₗ (T ∘ₗ P ∘ₗ T) := by rw [hTP]; simp [LinearMap.comp_assoc]
        _ = G := by rw [hT.comp_comp_self]
    · calc (P ∘ₗ LinearMap.adjoint P) ∘ₗ G ∘ₗ (P ∘ₗ LinearMap.adjoint P)
          = ((P ∘ₗ LinearMap.adjoint P) ∘ₗ G) ∘ₗ (P ∘ₗ LinearMap.adjoint P) := by
            simp [LinearMap.comp_assoc]
        _ = (P ∘ₗ T ∘ₗ P) ∘ₗ LinearMap.adjoint P := by rw [hCG]; simp [LinearMap.comp_assoc]
        _ = P ∘ₗ LinearMap.adjoint P := by rw [hT.comp_comp_self']

private theorem moorePenrose_proj_identities
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) :
    (∀ x : E, T.moorePenroseInverse (T x) = (LinearMap.ker T)ᗮ.starProjection x) ∧
      (∀ y : F, T (T.moorePenroseInverse y) = (LinearMap.range T).starProjection y) := by
  have hT := T.isMoorePenroseInverse_moorePenroseInverse
  constructor
  · intro x; let K := LinearMap.ker T
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := K) x,
      map_add, map_add]
    have hk : T (K.starProjection x) = 0 := Submodule.starProjection_apply_mem K x
    rw [hk, map_zero, zero_add]; set u := Kᗮ.starProjection x
    have hdiff_K : T.moorePenroseInverse (T u) - u ∈ K := by
      simp [K, LinearMap.mem_ker, map_sub, hT.apply_apply_apply u]
    have hQu_orth : T.moorePenroseInverse (T u) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv
      have hsymm := hT.isSymmetric_comp' v u
      simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero, inner_zero_left] at hsymm
      exact hsymm.symm
    have hbot : T.moorePenroseInverse (T u) - u ∈ K ⊓ Kᗮ :=
      ⟨hdiff_K, Kᗮ.sub_mem hQu_orth (Submodule.starProjection_apply_mem Kᗮ x)⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hbot; exact sub_eq_zero.mp hbot
  · intro y; let R := LinearMap.range T
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := R) y,
      map_add, map_add]
    rcases Submodule.starProjection_apply_mem R y with ⟨x₀, hx₀⟩
    have hr : T (T.moorePenroseInverse (R.starProjection y)) = R.starProjection y := by
      rw [← hx₀, hT.apply_apply_apply]
    have horth : T (T.moorePenroseInverse (Rᗮ.starProjection y)) = 0 := by
      apply ext_inner_left ℝ; intro w
      have hsymm := hT.isSymmetric_comp w (Rᗮ.starProjection y)
      simp only [LinearMap.comp_apply] at hsymm
      rw [inner_zero_right, ← hsymm]
      exact (Submodule.mem_orthogonal R _).mp (Submodule.starProjection_apply_mem Rᗮ y) _
        (LinearMap.mem_range_self T _)
    rw [hr, horth, add_zero]

/-- Whitened factorization $\mathcal{I} = (V^{-1/2} A)^* (V^{-1/2} A)$. -/
theorem infoOp_eq_whitened_gram {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    infoOp A V =
      LinearMap.adjoint ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A) ∘ₗ
        ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A) := by
  ext z; apply ext_inner_left ℝ; intro w
  rw [infoOp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.comp_apply,
    LinearMap.comp_apply, inner_whiten_eq_mahalanobis hV (A w) (A z),
    inner_toEuclideanLin_eq_dotProduct]

/-- Whitened factorization $\widehat{z}(y) = (V^{-1/2} A)^\dagger (V^{-1/2} y)$. -/
theorem glsCanonicalEstimator_eq_whitened_moorePenrose {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    glsCanonicalEstimator A V =
      ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A).moorePenroseInverse ∘ₗ
        (Matrix.posDefInvSqrt V).toEuclideanLin := by
  have hinv : V⁻¹.toEuclideanLin =
      LinearMap.adjoint (Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ
        (Matrix.posDefInvSqrt V).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hV.isSymm_posDefInvSqrt.eq]
    ext y i
    change (V⁻¹ *ᵥ y.ofLp) i = (Matrix.posDefInvSqrt V *ᵥ (Matrix.posDefInvSqrt V *ᵥ y.ofLp)) i
    rw [Matrix.mulVec_mulVec, hV.posDefInvSqrt_mul_self]
  rw [glsCanonicalEstimator, infoOp_eq_whitened_gram A hV, hinv]
  have hassoc : LinearMap.adjoint A ∘ₗ
      (LinearMap.adjoint (Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ
        (Matrix.posDefInvSqrt V).toEuclideanLin) =
      LinearMap.adjoint ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A) ∘ₗ
        (Matrix.posDefInvSqrt V).toEuclideanLin := by
    simp [LinearMap.adjoint_comp, LinearMap.comp_assoc]
  rw [hassoc, ← LinearMap.comp_assoc, (moorePenroseInverse_gram_identities _).1]

private theorem ker_whitened_eq_ker {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z] [Module ℝ Z] (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ}
    (hV : V.PosDef) :
    LinearMap.ker ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A) = LinearMap.ker A := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h ↦ (whitenLinearEquiv hV).injective (by simpa [whitenLinearEquiv] using h),
    fun h ↦ by simp [h]⟩

/-- Noiseless recovery $\widehat{z}(A z) = z$ on $(\ker A)^\perp$. -/
theorem glsCanonicalEstimator_apply_design {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {z : Z} (hz : z ∈ (LinearMap.ker A)ᗮ) : glsCanonicalEstimator A V (A z) = z := by
  rw [glsCanonicalEstimator_eq_whitened_moorePenrose A hV, LinearMap.comp_apply,
    ← LinearMap.comp_apply _ A z, (moorePenrose_proj_identities _).1, ker_whitened_eq_ker A hV]
  exact Submodule.starProjection_eq_self_iff.mpr hz

private theorem map_whiten_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (ProbabilityTheory.multivariateGaussian μ V).map
        (fun y ↦ (Matrix.posDefInvSqrt V).toEuclideanLin (y - μ)) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) := by
  have hfun : (fun y ↦ (Matrix.posDefInvSqrt V).toEuclideanLin (y - μ)) =
      (fun y ↦ (Matrix.posDefInvSqrt V).toEuclideanLin y +
        (- (Matrix.posDefInvSqrt V).toEuclideanLin μ)) := by ext y i; simp [sub_eq_add_neg]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ hV.posSemidef,
    add_neg_cancel, posDefInvSqrt_whiten_cov hV, ProbabilityTheory.multivariateGaussian_zero_one]

private theorem integrable_and_integral_finset_sum {α κ : Type*} [MeasurableSpace α]
    (s : Finset κ) {μ : Measure α} {f : κ → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ ∧
      ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)
    have hcons : (fun x ↦ ∑ k ∈ Finset.cons a s ha, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x :=
      funext fun _ ↦ Finset.sum_cons _
    have hfa := hf a (Finset.mem_cons_self a s)
    exact ⟨hcons ▸ hfa.add hint_s, by rw [hcons, Finset.sum_cons, integral_add hfa hint_s, heq_s]⟩

private theorem integrable_and_integral_norm_sq_linear_stdGaussian
    {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (B : EuclideanSpace ℝ ι →ₗ[ℝ] Z) :
    Integrable (fun η : EuclideanSpace ℝ ι ↦ ‖B η‖ ^ 2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ∧
      ∫ η, ‖B η‖ ^ 2 ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
        LinearMap.trace ℝ Z (B ∘ₗ LinearMap.adjoint B) := by
  let b := stdOrthonormalBasis ℝ Z
  have hparseval : (fun η ↦ ‖B η‖ ^ 2) =
      fun η ↦ ∑ k, ((innerSL ℝ (LinearMap.adjoint B (b k))) η) ^ 2 := by
    ext η; rw [← b.sum_sq_inner_right (B η)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← LinearMap.adjoint_inner_left]; rfl
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ Z))),
      Integrable (fun η ↦ ((innerSL ℝ (LinearMap.adjoint B (b k))) η) ^ 2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := fun k _ ↦
    (ProbabilityTheory.IsGaussian.memLp_dual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) _ 2 (by simp)).integrable_sq
  obtain ⟨hint_sum, heq_sum⟩ := integrable_and_integral_finset_sum Finset.univ hint_k
  refine ⟨hparseval ▸ hint_sum, ?_⟩
  rw [hparseval, heq_sum, LinearMap.trace_eq_sum_inner (B ∘ₗ LinearMap.adjoint B) b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (LinearMap.adjoint B (b k))
  have hvar := ProbabilityTheory.variance_dual_stdGaussian L
  have hmean := ProbabilityTheory.integral_strongDual_stdGaussian L
  have hnormL : ‖L‖ = ‖LinearMap.adjoint B (b k)‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _) _
  rw [ProbabilityTheory.variance_eq_sub (ProbabilityTheory.IsGaussian.memLp_dual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) L 2 (by simp)), hnormL] at hvar
  have hint0 : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))[L] = 0 := hmean
  rw [hint0] at hvar
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hvar
  rw [hvar, ← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    real_inner_comm]

/-- Square-integrability of $\|\widehat{z}(Y) - z\|^2$ under $\mathcal{N}(\mu, V)$. -/
theorem integrable_norm_sq_glsCanonicalEstimator_sub {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (μ : EuclideanSpace ℝ ι) (z : Z) :
    Integrable (fun y ↦ ‖glsCanonicalEstimator A V y - z‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian μ V) := by
  let W := (Matrix.posDefInvSqrt V).toEuclideanLin; let B := (W ∘ₗ A).moorePenroseInverse
  let c := glsCanonicalEstimator A V μ - z
  have hg_int : Integrable (fun η : EuclideanSpace ℝ ι ↦ ‖c + B η‖ ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
    have hrew : (fun η : EuclideanSpace ℝ ι ↦ ‖c + B η‖ ^ 2) =
        fun η ↦ (‖c‖ ^ 2 + 2 * (innerSL ℝ (LinearMap.adjoint B c)) η) + ‖B η‖ ^ 2 := by
      ext η; rw [norm_add_sq_real, ← LinearMap.adjoint_inner_left, innerSL_apply_apply]
    rw [hrew]
    exact ((integrable_const _).add (((ProbabilityTheory.IsGaussian.memLp_dual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) _ 2 (by simp)).integrable
        one_le_two).const_mul 2)).add
      (integrable_and_integral_norm_sq_linear_stdGaussian B).1
  rw [← map_whiten_sub_multivariateGaussian μ hV] at hg_int
  have hcont_g : Continuous (fun η : EuclideanSpace ℝ ι ↦ ‖c + B η‖ ^ 2) :=
    ((continuous_const.add B.continuous_of_finiteDimensional).norm).pow 2
  have hmeas_φ : Measurable (fun y ↦ W (y - μ)) :=
    (W.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).measurable
  refine ((integrable_map_measure hcont_g.aestronglyMeasurable
    hmeas_φ.aemeasurable).mp hg_int).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply, c, B, W]
  rw [glsCanonicalEstimator_eq_whitened_moorePenrose A hV]
  congr 2; simp only [LinearMap.comp_apply, map_sub]; abel

/-- For every $z \in (\ker A)^\perp$, $\mathbb{E}_z \|\widehat{z}(Y) - z\|^2 =
\mathrm{tr}(\mathcal{I}^\dagger)$. -/
theorem integral_norm_sq_glsCanonicalEstimator {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {z : Z} (hz : z ∈ (LinearMap.ker A)ᗮ) :
    ∫ y, ‖glsCanonicalEstimator A V y - z‖ ^ 2 ∂(gaussianObsLaw A V z) =
      LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse := by
  let W := (Matrix.posDefInvSqrt V).toEuclideanLin; let B := (W ∘ₗ A).moorePenroseInverse
  have hm : Measurable (fun y ↦ W (y - A z)) :=
    (W.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).measurable
  have hc : Continuous (fun η : EuclideanSpace ℝ ι ↦ ‖B η‖ ^ 2) :=
    (B.continuous_of_finiteDimensional.norm).pow 2
  calc ∫ y, ‖glsCanonicalEstimator A V y - z‖ ^ 2 ∂(gaussianObsLaw A V z)
      = ∫ y, ‖B (W (y - A z))‖ ^ 2 ∂(ProbabilityTheory.multivariateGaussian (A z) V) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        have h1 := glsCanonicalEstimator_apply_design A hV hz
        rw [glsCanonicalEstimator_eq_whitened_moorePenrose A hV] at h1 ⊢
        simp only [B, W, LinearMap.comp_apply, map_sub] at h1 ⊢; rw [h1]
    _ = ∫ η, ‖B η‖ ^ 2 ∂((ProbabilityTheory.multivariateGaussian (A z) V).map
          (fun y ↦ W (y - A z))) := (integral_map hm.aemeasurable hc.aestronglyMeasurable).symm
    _ = LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse := by
        rw [map_whiten_sub_multivariateGaussian (A z) hV,
          (integrable_and_integral_norm_sq_linear_stdGaussian B).2,
          infoOp_eq_whitened_gram A hV, (moorePenroseInverse_gram_identities _).2]

private theorem lintegral_sum_finset {α κ : Type*} [MeasurableSpace α] (s : Finset κ)
    {μ : Measure α} {f : κ → α → ℝ≥0∞} (hf : ∀ k ∈ s, Measurable (f k)) :
    ∫⁻ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫⁻ x, f k x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)]

private theorem tendsto_sum_finset {α β κ : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset κ) {l : Filter α} {f : κ → α → β} {g : κ → β}
    (hf : ∀ k ∈ s, Filter.Tendsto (f k) l (nhds (g k))) :
    Filter.Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (nhds (∑ k ∈ s, g k)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

private theorem one_dim_gaussian_bayes_lower_bound (s τ : ℝ) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ENNReal.ofReal ((τ⁻¹ ^ 2 + s ^ 2)⁻¹) ≤
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((ψ (s * τ * p.1 + p.2) - τ * p.1) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let r := √(1 + (s * τ) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + (s * τ) ^ 2 := Real.sq_sqrt (by positivity)
  let a := s * τ / r; let b := 1 / r
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]; rw [div_pow, div_pow, one_pow, ← add_div, hr_sq, add_comm]
    exact div_self (by positivity)
  let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else -a)
  have hOO : O * Oᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [O, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hab]
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hm1 : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ O.toEuclideanLin x) :=
    O.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm3 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) := by fun_prop
  let rotU : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ (O.toEuclideanLin (WithLp.toLp 2 u)).ofLp
  have hrot_m : Measurable rotU := hm3.comp (hm2.comp hm1)
  have hmap_u : μ₂.map rotU = μ₂ := by
    have h1 : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        μ₂.map (WithLp.toLp 2) := by
      simpa [μ₂] using
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2))
    have h2 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one O 0
    simp only [map_zero, add_zero, Matrix.mul_one, hOO] at h2
    have hlp : (μ₂.map (WithLp.toLp 2)).map (fun x ↦ O.toEuclideanLin x) =
        μ₂.map (WithLp.toLp 2) := by rw [← h1, h2]
    have h3 := congrArg (fun ν ↦ ν.map WithLp.ofLp) hlp
    rw [Measure.map_map hm2 hm1, Measure.map_map hm3 (hm2.comp hm1),
      Measure.map_map hm3 hm1] at h3
    exact h3.trans Measure.map_id
  have hpres_p := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((ψ (s * τ * p.1 + p.2) - τ * p.1) ^ 2)
  have hF_meas : Measurable F := by fun_prop
  have hrot_int : ∫⁻ p, F p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫⁻ u₁, ∫⁻ u₂, F (a * u₁ + b * u₂, b * u₁ - a * u₂)
        ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
    have hFp_m : Measurable (fun x : Fin 2 → ℝ ↦
        F (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) x)) :=
      hF_meas.comp (MeasurableEquiv.piFinTwo _).measurable
    rw [← hpres_p.map_eq, lintegral_map hF_meas (MeasurableEquiv.piFinTwo _).measurable]
    dsimp only [μ₂] at hmap_u; conv_lhs => rw [← hmap_u]
    rw [lintegral_map hFp_m hrot_m]
    have hcomp : (fun u : Fin 2 → ℝ ↦ F (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) (rotU u))) =
        fun u ↦ (fun q : ℝ × ℝ ↦ F (a * q.1 + b * q.2, b * q.1 - a * q.2))
          (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) u) := by
      ext u; change F ((O *ᵥ u) 0, (O *ᵥ u) 1) = _
      congr 1; simp [O, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    have hFq : Measurable (fun q : ℝ × ℝ ↦ F (a * q.1 + b * q.2, b * q.1 - a * q.2)) := by fun_prop
    rw [hcomp, ← lintegral_map hFq (MeasurableEquiv.piFinTwo _).measurable, hpres_p.map_eq,
      lintegral_prod _ hFq.aemeasurable]
  change _ ≤ ∫⁻ p, F p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
  rw [hrot_int]
  have halg : ∀ u₁ u₂ : ℝ, s * τ * (a * u₁ + b * u₂) + (b * u₁ - a * u₂) = r * u₁ := fun u₁ u₂ ↦ by
    have hne := hr_pos.ne'
    calc s * τ * (a * u₁ + b * u₂) + (b * u₁ - a * u₂)
        = (1 + (s * τ) ^ 2) * u₁ / r := by dsimp [a, b]; field_simp [hne]; ring
      _ = r * u₁ := by rw [← hr_sq]; field_simp [hne]
  have hmem_id : MemLp (ContinuousLinearMap.id ℝ ℝ) 2 (gaussianReal 0 1) :=
    ProbabilityTheory.IsGaussian.memLp_dual (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ) 2
      (by simp)
  have hint_id : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) := hmem_id.integrable one_le_two
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := hmem_id.integrable_sq
  have htau_b : (τ * b) ^ 2 = (τ⁻¹ ^ 2 + s ^ 2)⁻¹ := by
    dsimp [b]; have hτ0 := hτ.ne'
    have h1 : 1 + (s * τ) ^ 2 ≠ 0 := by positivity
    have h2 : τ⁻¹ ^ 2 + s ^ 2 ≠ 0 := by positivity
    calc (τ * (1 / r)) ^ 2 = τ ^ 2 / r ^ 2 := by ring
      _ = τ ^ 2 / (1 + (s * τ) ^ 2) := by rw [hr_sq]
      _ = (τ⁻¹ ^ 2 + s ^ 2)⁻¹ := by field_simp [hτ0, h1, h2]
  rw [show ENNReal.ofReal ((τ⁻¹ ^ 2 + s ^ 2)⁻¹) =
      ∫⁻ _ : ℝ, ENNReal.ofReal ((τ * b) ^ 2) ∂(gaussianReal 0 1) by
    rw [htau_b, lintegral_const, measure_univ, mul_one]]
  refine lintegral_mono fun u₁ ↦ ?_
  let c := ψ (r * u₁) - τ * a * u₁
  have hexp : (fun u₂ : ℝ ↦ (c - (τ * b) * u₂) ^ 2) =
      fun u₂ ↦ (c ^ 2 - 2 * c * (τ * b) * u₂) + (τ * b) ^ 2 * u₂ ^ 2 := by ext u₂; ring
  have hint_a : Integrable (fun u₂ : ℝ ↦ c ^ 2 - 2 * c * (τ * b) * u₂) (gaussianReal 0 1) :=
    (integrable_const _).sub (hint_id.const_mul _)
  have hint_p : Integrable (fun u₂ : ℝ ↦ (c - (τ * b) * u₂) ^ 2) (gaussianReal 0 1) :=
    hexp ▸ hint_a.add (hint_sq.const_mul _)
  rw [show (fun u₂ : ℝ ↦ F (a * u₁ + b * u₂, b * u₁ - a * u₂)) =
      fun u₂ ↦ ENNReal.ofReal ((c - (τ * b) * u₂) ^ 2) by
      ext u₂; dsimp [F, c]; rw [halg u₁ u₂]; congr 2; ring,
    ← ofReal_integral_eq_lintegral_ofReal hint_p (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hexp, integral_add hint_a (hint_sq.const_mul _),
    integral_sub (integrable_const (c ^ 2)) (hint_id.const_mul (2 * c * (τ * b))),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    ProbabilityTheory.integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal,
    NNReal.coe_one]
  nlinarith [sq_nonneg c]

private theorem trace_moorePenrose_eq_sum_inv_sq
    {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : Z →ₗ[ℝ] E) :
    LinearMap.trace ℝ Z (T.moorePenroseInverse ∘ₗ LinearMap.adjoint T.moorePenroseInverse) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ Z) ↦
        (T.singularValues i : ℝ) ≠ 0), ((T.singularValues i : ℝ) ^ 2)⁻¹ := by
  let v := T.rightSingularBasis
  rw [LinearMap.trace_eq_sum_inner _ v, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hadj : LinearMap.adjoint T.moorePenroseInverse (v i) =
      (T.singularValues i ^ 2)⁻¹ • T (v i) := by
    apply ext_inner_right ℝ; intro y
    rw [LinearMap.adjoint_inner_left, T.moorePenroseInverse_apply, inner_sum, inner_smul_left]
    rw [Finset.sum_eq_single i]
    · have h1 : ⟪v i, T.rightSingularBasis i⟫_ℝ = 1 := by simp [v]
      rw [inner_smul_right, inner_smul_right, h1, mul_one, conj_trivial]
      simp [v, RCLike.ofReal_real_eq_id]
    · intro x _ hxi
      have h0 : ⟪v i, T.rightSingularBasis x⟫_ℝ = 0 := by simp [v, Ne.symm hxi]
      rw [inner_smul_right, inner_smul_right, h0, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hadj, norm_smul, T.norm_apply_rightSingularBasis i, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hσ : (T.singularValues i : ℝ) = 0
  · simp [hσ]
  · have h2 : (T.singularValues i : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    simp only [hσ, ne_eq, not_false_eq_true, ↓reduceIte]
    field_simp [h2]

private def svdMeanCoord {p m : ℕ} (σ : Fin p → ℝ) (θ : Fin p → ℝ) (j : Fin m) : ℝ :=
  if hj : (j : ℕ) < p then σ ⟨j.1, hj⟩ * θ ⟨j.1, hj⟩ else 0

private theorem multi_coord_gaussian_bayes_lb {p m : ℕ} (σ : Fin p → ℝ)
    (hσ_lt : ∀ i : Fin p, σ i ≠ 0 → (i : ℕ) < m)
    {gC : Fin p → (Fin m → ℝ) → ℝ} (hg_meas : ∀ i, Measurable (gC i))
    {Rsup : ℝ≥0∞} {τ : ℝ} (hτ : 0 < τ)
    (hθ_le : ∀ z₁ : Fin p → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0),
        ∫⁻ η : Fin m → ℝ,
          ENNReal.ofReal ((gC i (svdMeanCoord σ (τ • z₁) + η) - τ * z₁ i) ^ 2)
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) ≤ Rsup) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0),
      ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹)) ≤ Rsup := by
  let μ_all : Measure (Fin p ⊕ Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let π_p : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let π_std : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let H : Fin p → (Fin p ⊕ Fin m → ℝ) → ℝ≥0∞ := fun i ω ↦
    ENNReal.ofReal ((gC i (svdMeanCoord σ (τ • (ω ∘ Sum.inl)) + (ω ∘ Sum.inr)) -
      τ * ω (Sum.inl i)) ^ 2)
  have hH_meas : ∀ i : Fin p, Measurable (H i) := fun i ↦ by
    have hm_arg : Continuous (fun ω : Fin p ⊕ Fin m → ℝ ↦
        svdMeanCoord σ (τ • (ω ∘ Sum.inl)) + (ω ∘ Sum.inr)) :=
      continuous_pi fun j ↦ by
        dsimp [svdMeanCoord]; split_ifs
        · exact (continuous_const.mul (continuous_const.mul (continuous_apply _))).add
            (continuous_apply _)
        · exact continuous_const.add (continuous_apply _)
    exact ENNReal.measurable_ofReal.comp ((((hg_meas i).comp hm_arg.measurable).sub
      (measurable_const.mul (continuous_apply (Sum.inl i)).measurable)).pow_const 2)
  have hcoord_lb : ∀ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0),
      ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹) ≤ ∫⁻ ω, H i ω ∂μ_all := fun i hi ↦ by
    have hσ := (Finset.mem_filter.mp hi).2
    have hi_lt : (i : ℕ) < m := hσ_lt i hσ
    let j₀ : Fin m := ⟨i.1, hi_lt⟩
    have hupd := TauCeti.measurePreserving_update_update
      (fun _ : Fin p ⊕ Fin m ↦ gaussianReal 0 1) (Sum.inl_ne_inr : Sum.inl i ≠ Sum.inr j₀)
    have hprod_eq : ∫⁻ ω, H i ω ∂μ_all =
        ∫⁻ ω₀ : Fin p ⊕ Fin m → ℝ, ∫⁻ q : ℝ × ℝ,
          H i (Function.update (Function.update ω₀ (Sum.inl i) q.1) (Sum.inr j₀) q.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ∂μ_all :=
      (hupd.lintegral_comp (hH_meas i)).symm.trans
        (lintegral_prod _ ((hH_meas i).comp hupd.measurable).aemeasurable)
    rw [hprod_eq]
    conv_lhs =>
      rw [show ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹) =
        ∫⁻ _ : Fin p ⊕ Fin m → ℝ, ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹) ∂μ_all by
        rw [lintegral_const, measure_univ, mul_one]]
    refine lintegral_mono fun ω₀ ↦ ?_
    let baseVec : Fin m → ℝ :=
      svdMeanCoord σ (τ • (Function.update ω₀ (Sum.inl i) 0 ∘ Sum.inl)) + (ω₀ ∘ Sum.inr)
    let ψ : ℝ → ℝ := fun wVal ↦ gC i (Function.update baseVec j₀ wVal)
    have hm_upd : Measurable (fun wVal : ℝ ↦ Function.update baseVec j₀ wVal) :=
      (continuous_pi fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simpa [Function.update_self] using continuous_id'
        · simpa [Function.update_of_ne hj] using continuous_const).measurable
    have hH_eq : ∀ q : ℝ × ℝ,
        H i (Function.update (Function.update ω₀ (Sum.inl i) q.1) (Sum.inr j₀) q.2) =
          ENNReal.ofReal ((ψ (σ i * τ * q.1 + q.2) - τ * q.1) ^ 2) := fun q ↦ by
      let ω := Function.update (Function.update ω₀ (Sum.inl i) q.1) (Sum.inr j₀) q.2
      have harg : svdMeanCoord σ (τ • (ω ∘ Sum.inl)) + (ω ∘ Sum.inr) =
          Function.update baseVec j₀ (σ i * τ * q.1 + q.2) := by
        ext j; dsimp [ω]; by_cases hj : j = j₀
        · rw [hj]
          have hj₀p : (j₀ : ℕ) < p := i.2
          simp only [Function.comp_apply, Function.update_self, svdMeanCoord, hj₀p, ↓reduceDIte,
            Pi.smul_apply, smul_eq_mul, show (⟨j₀.1, hj₀p⟩ : Fin p) = i from Fin.ext rfl,
            Function.update_of_ne Sum.inl_ne_inr]; ring
        · have hne_r : (Sum.inr j : Fin p ⊕ Fin m) ≠ Sum.inr j₀ := fun h ↦ hj (Sum.inr.inj h)
          simp only [Pi.add_apply, Function.comp_apply, Function.update_of_ne hj,
            Function.update_of_ne hne_r, Function.update_of_ne Sum.inr_ne_inl, baseVec]; congr 1
          by_cases hjp : (j : ℕ) < p
          · have hne_l : (Sum.inl (⟨j.1, hjp⟩ : Fin p) : Fin p ⊕ Fin m) ≠ Sum.inl i :=
              fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin p → ℕ) (Sum.inl.inj h)))
            simp only [svdMeanCoord, hjp, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
              Function.comp_apply, Function.update_of_ne Sum.inl_ne_inr,
              Function.update_of_ne hne_l]
          · simp [svdMeanCoord, hjp]
      change ENNReal.ofReal ((gC i (svdMeanCoord σ (τ • (ω ∘ Sum.inl)) + (ω ∘ Sum.inr)) -
        τ * ω (Sum.inl i)) ^ 2) = _
      rw [harg]; dsimp [ω, ψ]
      rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_self]
    rw [lintegral_congr hH_eq]
    exact one_dim_gaussian_bayes_lower_bound (σ i) τ hτ ((hg_meas i).comp hm_upd)
  have hsum_pi := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin p ⊕ Fin m ↦ gaussianReal 0 1)
  let S_idx := Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0)
  have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ S_idx, H i ω) :=
    Finset.measurable_sum S_idx fun i _ ↦ hH_meas i
  calc ∑ i ∈ S_idx, ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹)
      ≤ ∑ i ∈ S_idx, ∫⁻ ω, H i ω ∂μ_all := Finset.sum_le_sum hcoord_lb
    _ = ∫⁻ ω, (∑ i ∈ S_idx, H i ω) ∂μ_all := (lintegral_sum_finset _ fun i _ ↦ hH_meas i).symm
    _ = ∫⁻ z₁ : Fin p → ℝ, ∫⁻ η : Fin m → ℝ,
          (∑ i ∈ S_idx, H i ((MeasurableEquiv.sumPiEquivProdPi _).symm (z₁, η))) ∂π_std ∂π_p :=
        (hsum_pi.lintegral_comp hsum_meas).symm.trans
          (lintegral_prod _ (hsum_meas.comp hsum_pi.measurable).aemeasurable)
    _ ≤ ∫⁻ _ : Fin p → ℝ, Rsup ∂π_p := lintegral_mono fun z₁ ↦ by
        have heq : ∀ η : Fin m → ℝ,
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m ↦ ℝ)).symm (z₁, η) =
              Sum.elim z₁ η := fun η ↦ by ext x; cases x <;> rfl
        rw [lintegral_congr fun η ↦ Finset.sum_congr rfl fun i _ ↦ congrArg (H i) (heq η)]
        have hm_η : ∀ i, Measurable (fun η : Fin m → ℝ ↦ H i (Sum.elim z₁ η)) := fun i ↦
          (hH_meas i).comp (Continuous.measurable (continuous_pi fun x ↦ by
            cases x <;> [exact continuous_const; exact continuous_apply _]))
        rw [lintegral_sum_finset _ fun i _ ↦ hm_η i]; exact hθ_le z₁
    _ = Rsup := by rw [lintegral_const, measure_univ, mul_one]

private theorem bayes_sup_lower_bound_aux {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (hV_psd : V.PosSemidef)
    (W S : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hSW : ∀ y, S (W y) = y)
    (hker : LinearMap.ker (W ∘ₗ A) = LinearMap.ker A)
    (hmp : (infoOp A V).moorePenroseInverse =
      (W ∘ₗ A).moorePenroseInverse ∘ₗ LinearMap.adjoint (W ∘ₗ A).moorePenroseInverse)
    (hlaw_S : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map S =
      ProbabilityTheory.multivariateGaussian 0 V)
    {f : EuclideanSpace ℝ ι → Z} (hf : Measurable f) :
    ENNReal.ofReal (LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse) ≤
      ⨆ z ∈ (LinearMap.ker A)ᗮ,
        ∫⁻ y, ENNReal.ofReal (‖f y - z‖ ^ 2) ∂(gaussianObsLaw A V z) := by
  let T := W ∘ₗ A
  let p := Module.finrank ℝ Z; let m := Module.finrank ℝ (EuclideanSpace ℝ ι)
  let v := T.rightSingularBasis; let σ : Fin p → ℝ := fun i ↦ T.singularValues i
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  have htrace : LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0), (σ i ^ 2)⁻¹ := by
    rw [hmp]; exact trace_moorePenrose_eq_sum_inv_sq T
  let zParam : (Fin p → ℝ) → Z := fun θ ↦ ∑ i : Fin p, (if σ i ≠ 0 then θ i else 0) • v i
  have hz_orth : ∀ θ : Fin p → ℝ, zParam θ ∈ (LinearMap.ker A)ᗮ := fun θ ↦ by
    rw [← hker]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hσ : σ i = 0; · simp [hσ]
    refine Submodule.smul_mem _ _ ((Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_)
    have hTv : LinearMap.adjoint T (T (v i)) = (σ i ^ 2) • v i := by
      simpa [v, σ] using T.adjoint_comp_self_rightSingularBasis i
    have hvi : v i = (σ i ^ 2)⁻¹ • LinearMap.adjoint T (T (v i)) := by
      rw [hTv, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ), one_smul]
    rw [hvi, inner_smul_right, LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hu,
      inner_zero_left, mul_zero]
  let decY : (Fin m → ℝ) → EuclideanSpace ℝ ι := fun ξ ↦ S (w.repr.symm (WithLp.toLp 2 ξ))
  have hdecY_cont : Continuous decY :=
    S.continuous_of_finiteDimensional.comp
      (w.repr.symm.continuous.comp (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ))
  have hAz : ∀ θ : Fin p → ℝ, A (zParam θ) = decY (svdMeanCoord σ θ) := fun θ ↦ by
    have hTz : T (zParam θ) = w.repr.symm (WithLp.toLp 2 (svdMeanCoord σ θ)) := by
      apply w.repr.injective; rw [LinearIsometryEquiv.apply_symm_apply]; ext j
      rw [w.repr_apply_apply]; simp only [zParam, map_sum, map_smul, inner_sum, inner_smul_right]
      have hterm : ∀ i : Fin p, (if σ i ≠ 0 then θ i else 0) * ⟪w j, T (v i)⟫_ℝ =
          if (i : ℕ) = (j : ℕ) then σ i * θ i else 0 := fun i ↦ by
        by_cases hσ : σ i = 0; · simp [hσ]
        have hi_lt : (i : ℕ) < m :=
          lt_of_not_ge fun hge ↦ hσ (by exact_mod_cast T.singularValues_of_finrank_le_right hge)
        have hσ_nn : T.singularValues i ≠ 0 := fun h0 ↦ hσ (by simp [σ, h0])
        simp only [hσ, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [T.apply_rightSingularBasis i, ← hw i ⟨i.1, hi_lt⟩ rfl hσ_nn, inner_smul_right,
          orthonormal_iff_ite.mp w.orthonormal j ⟨i.1, hi_lt⟩]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hj_eq : j = ⟨i.1, hi_lt⟩ := Fin.ext hij.symm
          subst hj_eq; simp [σ, mul_comm]
        · have hj_ne : j ≠ ⟨i.1, hi_lt⟩ := fun h ↦ hij (congrArg Fin.val h.symm)
          simp [hij, hj_ne]
      simp_rw [hterm]
      by_cases hj : (j : ℕ) < p
      · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
        · simp [svdMeanCoord, hj]
        · intro i _ hij; simp [show (i : ℕ) ≠ j by intro hv; exact hij (Fin.ext hv)]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · simp only [svdMeanCoord, hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hxj
        · exact absurd (hxj ▸ x.2) hj
        · rfl
    exact (hSW (A (zParam θ))).symm.trans (congrArg S hTz)
  let π_std : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hlaw_obs : ∀ θ : Fin p → ℝ,
      gaussianObsLaw A V (zParam θ) = π_std.map (fun η ↦ decY (svdMeanCoord σ θ + η)) := fun θ ↦ by
    rw [gaussianObsLaw, hAz θ]
    have h4 : (ProbabilityTheory.multivariateGaussian 0 V).map (decY (svdMeanCoord σ θ) + ·) =
        ProbabilityTheory.multivariateGaussian (decY (svdMeanCoord σ θ)) V := by
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) hV_psd (decY (svdMeanCoord σ θ)) 1
    rw [← h4, ← hlaw_S, ← ProbabilityTheory.stdGaussian_map w.repr.symm,
      ← ProbabilityTheory.multivariateGaussian_zero_one,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    have hm1 : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
      (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ).measurable
    have hm2 : Measurable (w.repr.symm : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι) :=
      w.repr.symm.continuous.measurable
    have hm3 : Measurable S := S.continuous_of_finiteDimensional.measurable
    have hm4 : Measurable (decY (svdMeanCoord σ θ) + ·) :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hm2 hm1, Measure.map_map hm3 (hm2.comp hm1),
      Measure.map_map hm4 (hm3.comp (hm2.comp hm1))]
    congr 1; ext η; simp [decY, map_add]
  set Rsup := ⨆ z ∈ (LinearMap.ker A)ᗮ,
    ∫⁻ y, ENNReal.ofReal (‖f y - z‖ ^ 2) ∂(gaussianObsLaw A V z)
  let gC : Fin p → (Fin m → ℝ) → ℝ := fun i ξ ↦ ⟪v i, f (decY ξ)⟫_ℝ
  have hg_meas : ∀ i : Fin p, Measurable (gC i) := fun i ↦
    (continuous_const.inner continuous_id).measurable.comp (hf.comp hdecY_cont.measurable)
  have htau_bound : ∀ τ : ℝ, 0 < τ →
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0),
        ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹)) ≤ Rsup := fun τ hτ ↦
    multi_coord_gaussian_bayes_lb σ
      (fun i hσ ↦ lt_of_not_ge fun hge ↦
        hσ (by exact_mod_cast T.singularValues_of_finrank_le_right hge))
      hg_meas hτ fun z₁ ↦ by
        refine le_trans ?_ (le_biSup (fun z ↦ ∫⁻ y, ENNReal.ofReal (‖f y - z‖ ^ 2)
          ∂(gaussianObsLaw A V z)) (hz_orth (τ • z₁)))
        have hm_η : ∀ i, Measurable (fun η : Fin m → ℝ ↦
            ENNReal.ofReal ((gC i (svdMeanCoord σ (τ • z₁) + η) - τ * z₁ i) ^ 2)) := fun i ↦
          ENNReal.measurable_ofReal.comp
            ((((hg_meas i).comp (continuous_const.add continuous_id).measurable).sub
              measurable_const).pow_const 2)
        have hm_dec : Measurable (fun η : Fin m → ℝ ↦ decY (svdMeanCoord σ (τ • z₁) + η)) :=
          hdecY_cont.measurable.comp (continuous_const.add continuous_id).measurable
        have hm_loss : Measurable (fun y : EuclideanSpace ℝ ι ↦
            ENNReal.ofReal (‖f y - zParam (τ • z₁)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp (((hf.sub measurable_const).norm).pow_const 2)
        rw [hlaw_obs (τ • z₁), lintegral_map hm_loss hm_dec,
          ← lintegral_sum_finset _ fun i _ ↦ hm_η i]
        refine lintegral_mono fun η ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        apply ENNReal.ofReal_le_ofReal
        rw [← v.sum_sq_inner_right (f (decY (svdMeanCoord σ (τ • z₁) + η)) - zParam (τ • z₁))]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
        have hσ := (Finset.mem_filter.mp hi).2
        have hvz : ⟪v i, zParam (τ • z₁)⟫_ℝ = τ * z₁ i := by
          dsimp [zParam]; rw [inner_sum, Finset.sum_eq_single i]
          · have h1 : ⟪v i, v i⟫_ℝ = 1 := by simp [v]
            simp only [hσ, not_false_eq_true, ↓reduceIte, inner_smul_right, h1, mul_one]
          · intro k _ hki
            by_cases hk : σ k = 0
            · simp [hk]
            · have h0 : ⟪v i, v k⟫_ℝ = 0 := by simp [v, Ne.symm hki]
              simp [hk, inner_smul_right, h0]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        change (gC i (svdMeanCoord σ (τ • z₁) + η) - τ * z₁ i) ^ 2 = _
        rw [inner_sub_right, hvz]
  rw [htrace]
  have htend : Filter.Tendsto
      (fun τ : ℝ ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0),
        ENNReal.ofReal ((τ⁻¹ ^ 2 + σ i ^ 2)⁻¹)) Filter.atTop
      (nhds (ENNReal.ofReal
        (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i ≠ 0), (σ i ^ 2)⁻¹))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine tendsto_sum_finset _ fun i hi ↦ ENNReal.tendsto_ofReal ?_
    exact ((by simpa using (tendsto_inv_atTop_zero.pow 2).add_const (σ i ^ 2) :
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ ^ 2 + σ i ^ 2) Filter.atTop (nhds (σ i ^ 2)))).inv₀
      (pow_ne_zero 2 (Finset.mem_filter.mp hi).2)
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun τ hτ ↦
    htau_bound τ (lt_of_lt_of_le zero_lt_one hτ)⟩)

private theorem bayes_sup_lower_bound {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {f : EuclideanSpace ℝ ι → Z} (hf : Measurable f) :
    ENNReal.ofReal (LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse) ≤
      ⨆ z ∈ (LinearMap.ker A)ᗮ,
        ∫⁻ y, ENNReal.ofReal (‖f y - z‖ ^ 2) ∂(gaussianObsLaw A V z) := by
  have hSW : ∀ y : EuclideanSpace ℝ ι,
      (Matrix.covSqrt V).toEuclideanLin ((Matrix.posDefInvSqrt V).toEuclideanLin y) = y :=
    fun y ↦ PiLp.ext fun k ↦ by
      change (Matrix.covSqrt V *ᵥ (Matrix.posDefInvSqrt V *ᵥ y.ofLp)) k = y.ofLp k
      rw [Matrix.mulVec_mulVec, hV.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
  refine bayes_sup_lower_bound_aux A V hV.posSemidef
    (Matrix.posDefInvSqrt V).toEuclideanLin (Matrix.covSqrt V).toEuclideanLin
    hSW (ker_whitened_eq_ker A hV)
    (by rw [infoOp_eq_whitened_gram A hV, (moorePenroseInverse_gram_identities _).2]) ?_ hf
  have hcov : Matrix.covSqrt V * (1 : Matrix ι ι ℝ) * (Matrix.covSqrt V)ᵀ = V := by
    rw [mul_one, (Matrix.isSymm_covSqrt V).eq, hV.posSemidef.covSqrt_mul_self]
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (Matrix.covSqrt V) 0
  simp only [map_zero, add_zero, ProbabilityTheory.multivariateGaussian_zero_one, hcov] at h
  exact h

/-- Exact quotient minimax theorem in `ℝ≥0∞` over all measurable estimators. -/
theorem minimax_lintegral_risk_eq_trace {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (⨅ f : {f : EuclideanSpace ℝ ι → Z // Measurable f},
        ⨆ z ∈ (LinearMap.ker A)ᗮ,
          ∫⁻ y, ENNReal.ofReal (‖f.1 y - z‖ ^ 2) ∂(gaussianObsLaw A V z)) =
      ENNReal.ofReal (LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse) := by
  refine le_antisymm ?_ (le_iInf fun f ↦ bayes_sup_lower_bound A hV f.2)
  refine le_trans (iInf_le _ ⟨glsCanonicalEstimator A V,
    (glsCanonicalEstimator A V).continuous_of_finiteDimensional.measurable⟩) ?_
  refine iSup₂_le fun z hz ↦ ?_
  dsimp only
  have hint : Integrable (fun y ↦ ‖glsCanonicalEstimator A V y - z‖ ^ 2)
      (gaussianObsLaw A V z) := integrable_norm_sq_glsCanonicalEstimator_sub A hV (A z) z
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    integral_norm_sq_glsCanonicalEstimator A hV hz]

/-- Real-valued `sInf`/`sSup` minimax identity over measurable square-integrable estimators with
bounded worst-case risk on $(\ker A)^\perp$. -/
theorem minimax_real_risk_eq_trace {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    let Est := {f : EuclideanSpace ℝ ι → Z | Measurable f ∧
      (∀ z ∈ (LinearMap.ker A)ᗮ, Integrable (fun y ↦ ‖f y - z‖ ^ 2) (gaussianObsLaw A V z)) ∧
      BddAbove ((fun z ↦ ∫ y, ‖f y - z‖ ^ 2 ∂(gaussianObsLaw A V z)) ''
        ((LinearMap.ker A)ᗮ : Set Z))}
    sInf ((fun f ↦ sSup ((fun z ↦ ∫ y, ‖f y - z‖ ^ 2 ∂(gaussianObsLaw A V z)) ''
        ((LinearMap.ker A)ᗮ : Set Z))) '' Est) =
      LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse := by
  intro Est
  have hGLS : (glsCanonicalEstimator A V : EuclideanSpace ℝ ι → Z) ∈ Est :=
    ⟨(glsCanonicalEstimator A V).continuous_of_finiteDimensional.measurable,
      fun z _ ↦ integrable_norm_sq_glsCanonicalEstimator_sub A hV (A z) z,
      ⟨LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse,
        by rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [integral_norm_sq_glsCanonicalEstimator A hV hz]⟩⟩
  have hlb_all : ∀ x ∈ (fun f ↦ sSup ((fun z ↦ ∫ y, ‖f y - z‖ ^ 2 ∂(gaussianObsLaw A V z)) ''
      ((LinearMap.ker A)ᗮ : Set Z))) '' Est,
      LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse ≤ x := by
    rintro _ ⟨f, ⟨hf_m, hf_i, hf_b⟩, rfl⟩; dsimp only
    set r := sSup ((fun z ↦ ∫ y, ‖f y - z‖ ^ 2 ∂(gaussianObsLaw A V z)) ''
      ((LinearMap.ker A)ᗮ : Set Z))
    have hr0 : 0 ≤ r := le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
      (le_csSup hf_b ⟨0, Submodule.zero_mem _, rfl⟩)
    refine (ENNReal.ofReal_le_ofReal_iff hr0).mp (le_trans (bayes_sup_lower_bound A hV hf_m) ?_)
    refine iSup₂_le fun z hz ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_i z hz)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hf_b ⟨z, hz, rfl⟩)
  refine le_antisymm
    (le_trans (csInf_le ⟨_, hlb_all⟩ ⟨glsCanonicalEstimator A V, hGLS, rfl⟩) ?_)
    (le_csInf ⟨_, ⟨glsCanonicalEstimator A V, hGLS, rfl⟩⟩ hlb_all)
  refine csSup_le ⟨_, ⟨0, Submodule.zero_mem _, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [integral_norm_sq_glsCanonicalEstimator A hV hz]

/-- Exact central $\chi^2_r$ confidence law of
$\langle \widehat{z}(Y) - z, \mathcal{I}(\widehat{z}(Y) - z)\rangle$ under
$Y \sim \mathcal{N}(A z, V)$. -/
theorem map_quadForm_glsCanonicalEstimator_eq_chiSquared {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) (z : Z) :
    (gaussianObsLaw A V z).map
        (fun y ↦ ⟪glsCanonicalEstimator A V y - z,
          infoOp A V (glsCanonicalEstimator A V y - z)⟫_ℝ) =
      TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ (LinearMap.range A)) := by
  let e := whitenLinearEquiv hV; let W := (Matrix.posDefInvSqrt V).toEuclideanLin; let T := W ∘ₗ A
  have hran_dim : Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (LinearMap.range A) := by
    rw [show LinearMap.range T = (LinearMap.range A).map e.toLinearMap from
      LinearMap.range_comp A e.toLinearMap]
    exact LinearEquiv.finrank_map_eq e (LinearMap.range A)
  have hquad : (fun y ↦ ⟪glsCanonicalEstimator A V y - z,
        infoOp A V (glsCanonicalEstimator A V y - z)⟫_ℝ) =
      (fun η ↦ ‖(LinearMap.range T).starProjection η‖ ^ 2) ∘ (fun y ↦ W (y - A z)) := by
    ext y; dsimp only [Function.comp_apply]
    rw [infoOp_eq_whitened_gram A hV, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, glsCanonicalEstimator_eq_whitened_moorePenrose A hV]
    change ‖T (T.moorePenroseInverse (W y) - z)‖ ^ 2 = _
    rw [map_sub, (moorePenrose_proj_identities T).2,
      ← Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self T z),
      show T z = W (A z) from rfl, ← map_sub, ← map_sub W y (A z)]
  have hm1 : Measurable (fun y ↦ W (y - A z)) :=
    (W.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).measurable
  have hm2 : Measurable (fun η : EuclideanSpace ℝ ι ↦ ‖(LinearMap.range T).starProjection η‖ ^ 2) :=
    (((LinearMap.range T).starProjection.continuous.norm).pow 2).measurable
  rw [hquad, gaussianObsLaw, ← Measure.map_map hm2 hm1,
    map_whiten_sub_multivariateGaussian (A z) hV,
    Submodule.map_norm_sq_starProjection_stdGaussian, hran_dim]

/-! ### 3. Residualized block tests and exact misspecification decomposition -/

/-- Under $X \sim \mathcal{N}(m, I)$, $\|\mathrm{Proj}_S X\|^2 \sim
\chi^2_{\dim S}(\|\mathrm{Proj}_S m\|^2)$ for any subspace $S \subseteq \mathbb{R}^\iota$. -/
theorem map_norm_sq_starProjection_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (ProbabilityTheory.multivariateGaussian m (1 : Matrix ι ι ℝ)).map
        (fun x ↦ ‖S.starProjection x‖ ^ 2) =
      TauCeti.Probability.noncentralChiSquaredMeasure (Module.finrank ℝ S)
        (‖S.starProjection m‖₊ ^ 2) := by
  let k := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin k) ℝ S := stdOrthonormalBasis ℝ S
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    b.repr.toLinearIsometry.toContinuousLinearMap.comp S.orthogonalProjectionOnto
  have hnorm : ∀ x : EuclideanSpace ℝ ι, ‖L x‖ = ‖S.starProjection x‖ := fun x ↦ by
    change ‖b.repr (S.orthogonalProjectionOnto x)‖ = ‖(S.orthogonalProjectionOnto x :
      EuclideanSpace ℝ ι)‖
    rw [LinearIsometryEquiv.norm_map]; rfl
  have hshift1 : ProbabilityTheory.multivariateGaussian m (1 : Matrix ι ι ℝ) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (m + ·) := by
    simpa [ProbabilityTheory.multivariateGaussian_zero_one] using
      (TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one m 1).symm
  have hstd_L : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map L =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    rw [← ProbabilityTheory.stdGaussian_map b.repr,
      ← Submodule.map_orthogonalProjectionOnto_stdGaussian S,
      Measure.map_map b.repr.continuous.measurable S.orthogonalProjectionOnto.continuous.measurable]
    rfl
  have hlaw_L : (ProbabilityTheory.multivariateGaussian m (1 : Matrix ι ι ℝ)).map L =
      ProbabilityTheory.multivariateGaussian (L m) (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [hshift1, Measure.map_map L.continuous.measurable (by fun_prop),
      show L ∘ (m + ·) = (L m + ·) ∘ L by ext z; simp [map_add],
      ← Measure.map_map (by fun_prop) L.continuous.measurable, hstd_L]
    simpa [ProbabilityTheory.multivariateGaussian_zero_one] using
      TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k)) Matrix.PosSemidef.one (L m) 1
  rw [show (fun x : EuclideanSpace ℝ ι ↦ ‖S.starProjection x‖ ^ 2) =
      (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖ ^ 2) ∘ L by ext x; simp [hnorm],
    ← Measure.map_map (by fun_prop) L.continuous.measurable, hlaw_L,
    TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral]
  have hnnc : ‖L m‖₊ = ‖S.starProjection m‖₊ := Subtype.ext (hnorm m)
  simp [k, hnnc]

/-- Whitened nuisance-residualized block operator $B_G = (I - \Pi_{-G}) V^{-1/2} A_G$. -/
noncomputable def whitenedResidualBlockOp {ι Z₁ Z₂ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z₁] [Module ℝ Z₁] [AddCommGroup Z₂] [Module ℝ Z₂]
    (V : Matrix ι ι ℝ) (A_nuis : Z₁ →ₗ[ℝ] EuclideanSpace ℝ ι)
    (A_grp : Z₂ →ₗ[ℝ] EuclideanSpace ℝ ι) : Z₂ →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (LinearMap.id -
      ((LinearMap.range ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A_nuis)).starProjection :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)) ∘ₗ
    ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A_grp)

private theorem map_whiten_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (ProbabilityTheory.multivariateGaussian μ V).map (Matrix.posDefInvSqrt V).toEuclideanLin =
      ProbabilityTheory.multivariateGaussian
        ((Matrix.posDefInvSqrt V).toEuclideanLin μ) (1 : Matrix ι ι ℝ) := by
  simpa [posDefInvSqrt_whiten_cov hV] using
    TauCeti.Probability.map_affine_multivariateGaussian μ hV.posSemidef (Matrix.posDefInvSqrt V) 0

/-- Noncentral chi-squared law of the residualized block statistic
$\|\mathrm{Proj}_{\mathrm{range}(B_G)} V^{-1/2} Y\|^2 \sim
\chi^2_{\mathrm{rank}\,B_G}(\|B_G z_2\|^2)$. -/
theorem map_norm_sq_whitenedResidualBlock_eq_noncentralChiSquared
    {ι Z₁ Z₂ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z₁] [Module ℝ Z₁] [AddCommGroup Z₂] [Module ℝ Z₂]
    {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (A_nuis : Z₁ →ₗ[ℝ] EuclideanSpace ℝ ι) (A_grp : Z₂ →ₗ[ℝ] EuclideanSpace ℝ ι)
    (z₁ : Z₁) (z₂ : Z₂) :
    let B_G := whitenedResidualBlockOp V A_nuis A_grp
    (gaussianObsLaw (A_nuis.coprod A_grp) V (z₁, z₂)).map
        (fun y ↦ ‖(LinearMap.range B_G).starProjection
          ((Matrix.posDefInvSqrt V).toEuclideanLin y)‖ ^ 2) =
      TauCeti.Probability.noncentralChiSquaredMeasure
        (Module.finrank ℝ (LinearMap.range B_G)) (‖B_G z₂‖₊ ^ 2) := by
  intro B_G
  let W := (Matrix.posDefInvSqrt V).toEuclideanLin; let R_nuis := LinearMap.range (W ∘ₗ A_nuis)
  have hB_orth : LinearMap.range B_G ≤ R_nuisᗮ := by
    rintro _ ⟨u, rfl⟩
    rw [show B_G u = R_nuisᗮ.starProjection (W (A_grp u)) by
      rw [Submodule.starProjection_orthogonal_val]; rfl]
    exact Submodule.starProjection_apply_mem R_nuisᗮ _
  have hkill : ∀ w ∈ R_nuis, (LinearMap.range B_G).starProjection w = 0 := fun w hw ↦ by
    have hw_orth : w ∈ (LinearMap.range B_G)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal R_nuis v).mp (hB_orth hv) w hw
    have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := LinearMap.range B_G) w
    rw [Submodule.starProjection_eq_self_iff.mpr hw_orth] at h1
    simpa using h1
  have hproj_mean : (LinearMap.range B_G).starProjection
      (W ((A_nuis.coprod A_grp) (z₁, z₂))) = B_G z₂ := by
    simp only [LinearMap.coprod_apply, map_add]
    have hm1 : W (A_nuis z₁) ∈ R_nuis := LinearMap.mem_range_self (W ∘ₗ A_nuis) z₁
    have hsplit : W (A_grp z₂) = R_nuis.starProjection (W (A_grp z₂)) + B_G z₂ := by
      dsimp only [B_G, whitenedResidualBlockOp, W, R_nuis]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe]; abel
    rw [hkill _ hm1, zero_add]
    conv_lhs => rw [hsplit]
    rw [map_add, hkill _ (Submodule.starProjection_apply_mem R_nuis _), zero_add]
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self B_G z₂)
  have hm_sq : Measurable (fun u : EuclideanSpace ℝ ι ↦
      ‖(LinearMap.range B_G).starProjection u‖ ^ 2) := by fun_prop
  rw [gaussianObsLaw, show (fun y ↦ ‖(LinearMap.range B_G).starProjection (W y)‖ ^ 2) =
      (fun u ↦ ‖(LinearMap.range B_G).starProjection u‖ ^ 2) ∘ W from rfl,
    ← Measure.map_map hm_sq W.continuous_of_finiteDimensional.measurable,
    map_whiten_multivariateGaussian _ hV,
    map_norm_sq_starProjection_multivariateGaussian, hproj_mean]

/-- Central chi-squared law of the residualized block statistic under $B_G z_2 = 0$. -/
theorem map_norm_sq_whitenedResidualBlock_eq_chiSquared
    {ι Z₁ Z₂ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z₁] [Module ℝ Z₁] [AddCommGroup Z₂] [Module ℝ Z₂]
    {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (A_nuis : Z₁ →ₗ[ℝ] EuclideanSpace ℝ ι) (A_grp : Z₂ →ₗ[ℝ] EuclideanSpace ℝ ι)
    (z₁ : Z₁) {z₂ : Z₂} (hnull : whitenedResidualBlockOp V A_nuis A_grp z₂ = 0) :
    let B_G := whitenedResidualBlockOp V A_nuis A_grp
    (gaussianObsLaw (A_nuis.coprod A_grp) V (z₁, z₂)).map
        (fun y ↦ ‖(LinearMap.range B_G).starProjection
          ((Matrix.posDefInvSqrt V).toEuclideanLin y)‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ (LinearMap.range B_G)) := by
  intro B_G
  rw [map_norm_sq_whitenedResidualBlock_eq_noncentralChiSquared hV A_nuis A_grp z₁ z₂,
    show ‖B_G z₂‖₊ ^ 2 = 0 by simp [B_G, hnull],
    TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality]

/-- Whitened orthogonal lack-of-fit residual $(I - \Pi_A) V^{-1/2} y$. -/
noncomputable def whitenedOrthogonalResidual {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z] [Module ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - (LinearMap.range ((Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A)).starProjection)
    ((Matrix.posDefInvSqrt V).toEuclideanLin y)

/-- Exact misspecified GLS mean-squared error decomposition
$\mathbb{E}\|\widehat{z}(Y) - z\|^2 = \|b_\parallel\|^2 + \mathrm{tr}(\mathcal{I}^\dagger)$ under
$Y \sim \mathcal{N}(A z + b, V)$ for $z \in (\ker A)^\perp$. -/
theorem misspecified_gls_mse_decomposition {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {z : Z} (hz : z ∈ (LinearMap.ker A)ᗮ) (b : EuclideanSpace ℝ ι) :
    ∫ y, ‖glsCanonicalEstimator A V y - z‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian (A z + b) V) =
      ‖glsCanonicalEstimator A V b‖ ^ 2 +
        LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse := by
  let W := (Matrix.posDefInvSqrt V).toEuclideanLin; let B := (W ∘ₗ A).moorePenroseInverse
  let bPar := glsCanonicalEstimator A V b
  have hm : Measurable (fun y ↦ W (y - (A z + b))) :=
    (W.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).measurable
  have hc : Continuous (fun η : EuclideanSpace ℝ ι ↦ ‖bPar + B η‖ ^ 2) :=
    ((continuous_const.add B.continuous_of_finiteDimensional).norm).pow 2
  have hpt : ∀ y, glsCanonicalEstimator A V y - z = bPar + B (W (y - (A z + b))) := fun y ↦ by
    have hAz := glsCanonicalEstimator_apply_design A hV hz
    dsimp [bPar, B, W]; rw [glsCanonicalEstimator_eq_whitened_moorePenrose A hV] at hAz ⊢
    simp only [LinearMap.comp_apply, map_sub, map_add] at hAz ⊢; rw [hAz]; abel
  have hint_l : Integrable (fun η : EuclideanSpace ℝ ι ↦
      (innerSL ℝ (LinearMap.adjoint B bPar)) η)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
    (ProbabilityTheory.IsGaussian.memLp_dual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) _ 2 (by simp)).integrable one_le_two
  have hint_a : Integrable (fun η : EuclideanSpace ℝ ι ↦
      ‖bPar‖ ^ 2 + 2 * (innerSL ℝ (LinearMap.adjoint B bPar)) η)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_const _).add (hint_l.const_mul 2)
  calc ∫ y, ‖glsCanonicalEstimator A V y - z‖ ^ 2
          ∂(ProbabilityTheory.multivariateGaussian (A z + b) V)
      = ∫ y, ‖bPar + B (W (y - (A z + b)))‖ ^ 2
          ∂(ProbabilityTheory.multivariateGaussian (A z + b) V) :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hpt y])
    _ = ∫ η, ‖bPar + B η‖ ^ 2 ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
        rw [← map_whiten_sub_multivariateGaussian (A z + b) hV,
          integral_map hm.aemeasurable hc.aestronglyMeasurable]
    _ = ∫ η, ((‖bPar‖ ^ 2 + 2 * (innerSL ℝ (LinearMap.adjoint B bPar)) η) + ‖B η‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
          dsimp only; rw [norm_add_sq_real, ← LinearMap.adjoint_inner_left, innerSL_apply_apply])
    _ = ‖bPar‖ ^ 2 + LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse := by
        rw [integral_add hint_a (integrable_and_integral_norm_sq_linear_stdGaussian B).1,
          integral_add (integrable_const (‖bPar‖ ^ 2)) (hint_l.const_mul 2), integral_const_mul,
          ProbabilityTheory.integral_strongDual_stdGaussian,
          (integrable_and_integral_norm_sq_linear_stdGaussian B).2,
          infoOp_eq_whitened_gram A hV, (moorePenroseInverse_gram_identities (W ∘ₗ A)).2]
        dsimp only [B, W]; simp

/-- Bound $\mathrm{rank}(A) \le |\iota|$ guarding ambient residual degrees of freedom. -/
theorem finrank_range_le_card {ι Z : Type*} [Fintype ι] [AddCommGroup Z] [Module ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) :
    Module.finrank ℝ (LinearMap.range A) ≤ Fintype.card ι :=
  (Submodule.finrank_le (LinearMap.range A)).trans_eq finrank_euclideanSpace

/-- Exact noncentral chi-squared lack-of-fit law
$\|(I - \Pi_A) V^{-1/2} Y\|^2 \sim \chi^2_{n - r}(\|b_\perp\|^2)$ under
$Y \sim \mathcal{N}(A z + b, V)$. -/
theorem map_norm_sq_whitenedOrthogonalResidual_eq_noncentralChiSquared
    {ι Z : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup Z] [Module ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (z : Z) (b : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.multivariateGaussian (A z + b) V).map
        (fun y ↦ ‖whitenedOrthogonalResidual A V y‖ ^ 2) =
      TauCeti.Probability.noncentralChiSquaredMeasure
        ((Fintype.card ι - Module.finrank ℝ (LinearMap.range A) : ℕ) : ℝ)
        (‖whitenedOrthogonalResidual A V b‖₊ ^ 2) := by
  let e := whitenLinearEquiv hV; let W := (Matrix.posDefInvSqrt V).toEuclideanLin
  let R_A := LinearMap.range (W ∘ₗ A)
  have horth : ∀ y, whitenedOrthogonalResidual A V y = R_Aᗮ.starProjection (W y) := fun y ↦ by
    rw [whitenedOrthogonalResidual, ← Submodule.starProjection_orthogonal']
  have hmean : R_Aᗮ.starProjection (W (A z + b)) = whitenedOrthogonalResidual A V b := by
    have hmA : W (A z) ∈ R_A := LinearMap.mem_range_self (W ∘ₗ A) z
    rw [map_add, map_add, Submodule.starProjection_orthogonal_apply_eq_zero hmA, zero_add, horth b]
  have hdim : Module.finrank ℝ ↥(R_Aᗮ) = Fintype.card ι - Module.finrank ℝ (LinearMap.range A) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal R_A
    have hran : Module.finrank ℝ R_A = Module.finrank ℝ (LinearMap.range A) := by
      rw [show R_A = (LinearMap.range A).map e.toLinearMap from
        LinearMap.range_comp A e.toLinearMap]
      exact LinearEquiv.finrank_map_eq e (LinearMap.range A)
    rw [finrank_euclideanSpace, hran] at hsum; omega
  have hm_sq : Measurable (fun u : EuclideanSpace ℝ ι ↦ ‖R_Aᗮ.starProjection u‖ ^ 2) := by fun_prop
  rw [show (fun y ↦ ‖whitenedOrthogonalResidual A V y‖ ^ 2) =
      (fun u ↦ ‖R_Aᗮ.starProjection u‖ ^ 2) ∘ W by ext y; simp [horth],
    ← Measure.map_map hm_sq W.continuous_of_finiteDimensional.measurable,
    map_whiten_multivariateGaussian _ hV, map_norm_sq_starProjection_multivariateGaussian,
    hdim, hmean]

end Papers.arxiv_2607_07206
