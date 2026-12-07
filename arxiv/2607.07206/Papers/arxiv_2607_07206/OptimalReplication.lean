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

public import Papers.arxiv_2607_07206.GaussianInference
public import PaperLib.Order.MobiusInversion.SubsetInclusion
public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear

/-!
# Certified Action Selection, Optimal Replication, and Randomization Calibration

This module formalizes parts (iv)--(v) of the identifiable observation--inference--decision
calculus, the target-optimal replication corollary, exact group-randomization calibration, and the
combined summary theorem from Section 6 and Appendices C.5--C.8 of Zavier Li,
*Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions*
(`arXiv:2607.07206v2`).

## Main declarations

* `Papers.arxiv_2607_07206.norm_apply_sub_precisionShadow_le`, `actionLoss`, `chiSqCrit`,
  `chiSqCrit_nonneg`, `actionRadius`, `glsConfEllipsoid`,
  `abs_inner_le_sqrt_quadForm_mul_moorePenrose`, `one_sub_le_measureReal_glsConfEllipsoid`,
  `measureReal_glsConfEllipsoid_eq`, `actionLoss_oracle_regret`,
  `actionLoss_sub_sInf_le_two_actionRadius`, `exists_fintype_actionLoss_oracle_regret`.
* `Papers.arxiv_2607_07206.replicationInfoMatrix`, `colNormSq`, `replicationRisk`,
  `replicationInfoMatrix_inv`, `trace_replicationInfoMatrix_inv_eq_risk`,
  `optimalReplication`, `optimalReplicationRisk`, `optimalReplication_pos`,
  `sum_optimalReplication`, `replicationRisk_optimalReplication`,
  `optimalReplicationRisk_le_replicationRisk`, `replicationRisk_eq_optimal_iff`.
* `Papers.arxiv_2607_07206.booleanFullSupport`, `booleanIncidenceInv_apply`,
  `colNormSq_booleanIncidenceInv`, `sum_sqrt_colNormSq_booleanIncidenceInv`,
  `optimalReplication_boolean`, `optimalReplicationRisk_boolean`.
* `Papers.arxiv_2607_07206.targetReplicationCov`, `targetColNormSq`, `targetReplicationRisk`,
  `trace_targetReplicationCov_eq_risk`, `targetOptimalReplication`, `targetOptimalRisk`,
  `targetOptimalRisk_le_targetReplicationRisk`, `targetReplicationRisk_eq_optimal_iff`.
* `Papers.arxiv_2607_07206.groupRandomizationPValue_eq`,
  `measureReal_groupRandomizationPValue_le`, `continuous_precisionResidual`,
  `measureReal_randomizationPValue_precisionResidual_le`,
  `projection_information_decision`, `booleanTwo_inference_decision_sanity`.

## Source correspondence

* `sections/06_observation_design.tex`, and
  `appendix/c_observation_proof.tex`, Section C.5.
* `sections/06_observation_design.tex`, and
  `appendix/c_observation_proof.tex`, Section C.6.
* `sections/06_observation_design.tex`, and
  `appendix/c_observation_proof.tex`, Section C.7.
* `sections/06_observation_design.tex`, and
  `appendix/c_observation_proof.tex`, Section C.8.
* `sections/06_observation_design.tex`, `\label{thm:projection-information-decision}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open MeasureTheory ProbabilityTheory Matrix Submodule
open scoped ENNReal NNReal InnerProductSpace Kronecker

/-! ### 1. Downstream linear transfer and certified action selection -/

/-- Downstream continuous linear transfer bound
$\|L(y - \widehat{m})\| \le \|L V^{1/2}\|_{\mathrm{op}} \, \delta_{\mathcal{M}}(y)$. -/
theorem norm_apply_sub_precisionShadow_le {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {M : Set (EuclideanSpace ℝ ι)} (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_conv : Convex ℝ M) (L : EuclideanSpace ℝ ι →L[ℝ] F) (y : EuclideanSpace ℝ ι) :
    ‖L (y - precisionShadow hV hM_ne hM_cl hM_conv y)‖ ≤
      ‖L.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt V))‖ * precisionResidual V M y := by
  set r := y - precisionShadow hV hM_ne hM_cl hM_conv y
  let S := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt V)
  let W := (Matrix.posDefInvSqrt V).toEuclideanLin
  have hSW : S (W r) = r := by
    ext i; change (S (W r)).ofLp i = r.ofLp i; rw [Matrix.ofLp_toEuclideanCLM]
    change (Matrix.covSqrt V *ᵥ (Matrix.posDefInvSqrt V *ᵥ r.ofLp)) i = r.ofLp i
    rw [Matrix.mulVec_mulVec, hV.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
  calc ‖L r‖ = ‖(L.comp S) (W r)‖ := by rw [ContinuousLinearMap.comp_apply, hSW]
    _ ≤ ‖L.comp S‖ * ‖W r‖ := (L.comp S).le_opNorm (W r)
    _ = ‖L.comp S‖ * precisionResidual V M y := by
      rw [← mahalanobisDist_eq_norm_whiten hV _ _,
        precisionResidual_eq_mahalanobisDist_shadow hV hM_ne hM_cl hM_conv y]

/-- Linearized action loss $\Delta(\pi; z) = d_\pi + \langle \ell_\pi, z \rangle$. -/
def actionLoss {Act Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (d : Act → ℝ) (ℓ : Act → Z) (π : Act) (z : Z) : ℝ :=
  d π + ⟪ℓ π, z⟫_ℝ

/-- Unfolded function equation for `actionLoss`. -/
theorem actionLoss_def {Act Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (d : Act → ℝ) (ℓ : Act → Z) : actionLoss d ℓ = fun π z ↦ d π + ⟪ℓ π, z⟫_ℝ := by rfl

/-- Pointwise evaluation of `actionLoss`. -/
@[simp]
theorem actionLoss_apply {Act Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (d : Act → ℝ) (ℓ : Act → Z) (π : Act) (z : Z) : actionLoss d ℓ π z = d π + ⟪ℓ π, z⟫_ℝ := by rfl

/-- Upper $(1 - \delta)$ critical quantile $\chi^2_{r, 1 - \delta}$ of the central chi-squared
distribution with `r` degrees of freedom. -/
noncomputable def chiSqCrit (r : ℕ) (δ : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - δ)

/-- Definitional unfolding of `chiSqCrit`. -/
theorem chiSqCrit_def (r : ℕ) (δ : ℝ) :
    chiSqCrit r δ = (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - δ) := by rfl

/-- Nonnegativity $\chi^2_{r, 1 - \delta} \ge 0$ for $\delta \in (0, 1)$. -/
theorem chiSqCrit_nonneg (r : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ chiSqCrit r δ := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  exact Set.ordConnected_Ici.quantile_mem
    (TauCeti.Probability.ae_nonneg_chiSquaredMeasure r) (by linarith [hδ.2]) (by linarith [hδ.1])

/-- Certified action uncertainty radius
$\rho_\pi(\delta) = \sqrt{\chi^2_{r, 1 - \delta}} \sqrt{\langle \ell_\pi, \mathcal{I}^\dagger
\ell_\pi \rangle}$. -/
noncomputable def actionRadius {ι Z Act : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (ℓ : Act → Z)
    (r : ℕ) (δ : ℝ) (π : Act) : ℝ :=
  √(chiSqCrit r δ) * √⟪ℓ π, (infoOp A V).moorePenroseInverse (ℓ π)⟫_ℝ

/-- Generalized least-squares confidence ellipsoid event
$\{y : \langle \widehat{z}(y) - z, \mathcal{I}(\widehat{z}(y) - z) \rangle \le
\chi^2_{\mathrm{rank}\,A, 1 - \delta}\}$. -/
noncomputable def glsConfEllipsoid {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (δ : ℝ) (z : Z) :
    Set (EuclideanSpace ℝ ι) :=
  {y | ⟪glsCanonicalEstimator A V y - z, infoOp A V (glsCanonicalEstimator A V y - z)⟫_ℝ ≤
    chiSqCrit (Module.finrank ℝ (LinearMap.range A)) δ}

private theorem ker_orthogonal_eq_range_infoOp {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (LinearMap.ker A)ᗮ = LinearMap.range (infoOp A V) := by
  let T := (Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A
  have hgram := infoOp_eq_whitened_gram A hV
  have horth : (LinearMap.range (infoOp A V))ᗮ = LinearMap.ker A := by
    ext y; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.mem_ker]
    refine ⟨fun hy ↦ ?_, fun hy x ↦ ?_⟩
    · have h0 : ‖T y‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
        simpa [T, hgram] using hy y
      have hTy : T y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hSW : (Matrix.covSqrt V).toEuclideanLin (T y) = A y := by
        ext i; change (Matrix.covSqrt V *ᵥ (Matrix.posDefInvSqrt V *ᵥ (A y).ofLp)) i = (A y).ofLp i
        rw [Matrix.mulVec_mulVec, hV.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
      rw [← hSW, hTy, map_zero]
    · have hTy : T y = 0 := by simp [T, hy]
      rw [hgram, LinearMap.comp_apply, LinearMap.adjoint_inner_left, hTy, inner_zero_right]
  rw [← horth, Submodule.orthogonal_orthogonal]

/-- Generalized Cauchy--Schwarz inequality on $(\ker A)^\perp$: whenever
$\langle w, \mathcal{I} w \rangle \le c$ and $u \in (\ker A)^\perp$, one has
$0 \le \langle u, \mathcal{I}^\dagger u \rangle$ and
$|\langle u, w \rangle| \le \sqrt{c} \sqrt{\langle u, \mathcal{I}^\dagger u \rangle}$. -/
theorem abs_inner_le_sqrt_quadForm_mul_moorePenrose {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : Z →ₗ[ℝ] EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {u : Z} (hu : u ∈ (LinearMap.ker A)ᗮ) (w : Z) {c : ℝ} (hw : ⟪w, infoOp A V w⟫_ℝ ≤ c) :
    0 ≤ ⟪u, (infoOp A V).moorePenroseInverse u⟫_ℝ ∧
      |⟪u, w⟫_ℝ| ≤ √c * √⟪u, (infoOp A V).moorePenroseInverse u⟫_ℝ := by
  let T := (Matrix.posDefInvSqrt V).toEuclideanLin ∘ₗ A
  let Q := (infoOp A V).moorePenroseInverse
  have hgram := infoOp_eq_whitened_gram A hV
  have hinner : ∀ a b : Z, ⟪infoOp A V a, b⟫_ℝ = ⟪T a, T b⟫_ℝ := fun a b ↦ by
    rw [hgram, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  have hinner_r : ∀ a b : Z, ⟪a, infoOp A V b⟫_ℝ = ⟪T a, T b⟫_ℝ := fun a b ↦ by
    rw [hgram, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [ker_orthogonal_eq_range_infoOp A hV] at hu; rcases hu with ⟨x, rfl⟩
  have hIQ := (infoOp A V).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x
  have hTu_sq : ‖T (Q (infoOp A V x))‖ ^ 2 = ⟪infoOp A V x, Q (infoOp A V x)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← hinner, hIQ]
  have hTw_sq : ‖T w‖ ^ 2 ≤ c := by rw [← real_inner_self_eq_norm_sq, ← hinner_r]; exact hw
  refine ⟨by rw [← hTu_sq]; exact sq_nonneg _, ?_⟩
  have hcs : |⟪infoOp A V x, w⟫_ℝ| ≤ ‖T (Q (infoOp A V x))‖ * ‖T w‖ := by
    conv_lhs => rw [← hIQ, hinner]
    exact abs_real_inner_le_norm _ _
  have h1 : ‖T (Q (infoOp A V x))‖ = √⟪infoOp A V x, Q (infoOp A V x)⟫_ℝ := by
    rw [← hTu_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖T w‖ ≤ √c := by
    rw [← Real.sqrt_sq (norm_nonneg (T w))]; exact Real.sqrt_le_sqrt hTw_sq
  calc |⟪infoOp A V x, w⟫_ℝ| ≤ ‖T (Q (infoOp A V x))‖ * ‖T w‖ := hcs
    _ ≤ √⟪infoOp A V x, Q (infoOp A V x)⟫_ℝ * √c := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = √c * √⟪infoOp A V x, Q (infoOp A V x)⟫_ℝ := mul_comm _ _

private theorem measureReal_glsConfEllipsoid_eq_cdf {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) (δ : ℝ) (z : Z) :
    (gaussianObsLaw A V z).real (glsConfEllipsoid A V δ z) =
      ProbabilityTheory.cdf
        (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ (LinearMap.range A)))
        (chiSqCrit (Module.finrank ℝ (LinearMap.range A)) δ) := by
  let r := Module.finrank ℝ (LinearMap.range A)
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  let qForm : EuclideanSpace ℝ ι → ℝ := fun y ↦
    ⟪glsCanonicalEstimator A V y - z, infoOp A V (glsCanonicalEstimator A V y - z)⟫_ℝ
  have hq_cont : Continuous qForm := by
    have hest : Continuous (fun y ↦ glsCanonicalEstimator A V y - z) :=
      (glsCanonicalEstimator A V).continuous_of_finiteDimensional.sub continuous_const
    exact hest.inner ((infoOp A V).continuous_of_finiteDimensional.comp hest)
  rw [ProbabilityTheory.cdf_eq_real, ← map_quadForm_glsCanonicalEstimator_eq_chiSquared A hV z,
    Measure.real, Measure.real, Measure.map_apply hq_cont.measurable measurableSet_Iic]
  rfl

/-- Coverage lower bound $1 - \delta \le P_z(\mathrm{glsConfEllipsoid})$ for all $\delta \in (0, 1)$
and every linear design `A`. -/
theorem one_sub_le_measureReal_glsConfEllipsoid {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (z : Z) :
    1 - δ ≤ (gaussianObsLaw A V z).real (glsConfEllipsoid A V δ z) := by
  rw [measureReal_glsConfEllipsoid_eq_cdf A hV δ z, chiSqCrit]
  exact MeasureTheory.Measure.le_cdf_quantile _ (by linarith [hδ.1])

/-- Exact coverage $P_z(\mathrm{glsConfEllipsoid}) = 1 - \delta$ whenever $\mathrm{rank}(A) > 0$
and $\delta \in (0, 1)$. -/
theorem measureReal_glsConfEllipsoid_eq {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hr : 0 < Module.finrank ℝ (LinearMap.range A)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (z : Z) :
    (gaussianObsLaw A V z).real (glsConfEllipsoid A V δ z) = 1 - δ := by
  let r := Module.finrank ℝ (LinearMap.range A)
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg r)
  have : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr hr)
  rw [measureReal_glsConfEllipsoid_eq_cdf A hV δ z, chiSqCrit]
  exact MeasureTheory.Measure.cdf_quantile_of_noAtoms _ (by linarith [hδ.2]) (by linarith [hδ.1])

/-- Certified action oracle regret bound on the confidence ellipsoid: for any minimizer
$\widehat{\pi}$ of $\Delta(\pi; \widehat{z}(y)) + \rho_\pi(\delta)$ and any comparator action
$\pi^\star$, $\Delta(\widehat{\pi}; z) \le \Delta(\pi^\star; z) + 2 \rho_{\pi^\star}(\delta)$. -/
theorem actionLoss_oracle_regret {ι Z Act : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : Z →ₗ[ℝ] EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (d : Act → ℝ) {ℓ : Act → Z} (hℓ : ∀ π, ℓ π ∈ (LinearMap.ker A)ᗮ)
    {z : Z} {y : EuclideanSpace ℝ ι} {δ : ℝ} (hy : y ∈ glsConfEllipsoid A V δ z) {πHat : Act}
    (hπHat : ∀ π,
      actionLoss d ℓ πHat (glsCanonicalEstimator A V y) +
          actionRadius A V ℓ (Module.finrank ℝ (LinearMap.range A)) δ πHat ≤
        actionLoss d ℓ π (glsCanonicalEstimator A V y) +
          actionRadius A V ℓ (Module.finrank ℝ (LinearMap.range A)) δ π)
    (πStar : Act) :
    actionLoss d ℓ πHat z ≤ actionLoss d ℓ πStar z +
      2 * actionRadius A V ℓ (Module.finrank ℝ (LinearMap.range A)) δ πStar := by
  let r := Module.finrank ℝ (LinearMap.range A)
  let zHat := glsCanonicalEstimator A V y
  have hdev : ∀ π : Act, |actionLoss d ℓ π zHat - actionLoss d ℓ π z| ≤
      actionRadius A V ℓ r δ π := fun π ↦ by
    rw [show actionLoss d ℓ π zHat - actionLoss d ℓ π z = ⟪ℓ π, zHat - z⟫_ℝ by
      simp [actionLoss, inner_sub_right]]
    exact (abs_inner_le_sqrt_quadForm_mul_moorePenrose hV (hℓ π) (zHat - z) hy).2
  linarith [(abs_le.mp (hdev πHat)).1, hπHat πStar, (abs_le.mp (hdev πStar)).2]

/-- Certified oracle bound relative to the true infimum action loss when $\pi^\star$ attains
$\inf_\pi \Delta(\pi; z)$. -/
theorem actionLoss_sub_sInf_le_two_actionRadius {ι Z Act : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : Z →ₗ[ℝ] EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (d : Act → ℝ) {ℓ : Act → Z} (hℓ : ∀ π, ℓ π ∈ (LinearMap.ker A)ᗮ)
    {z : Z} {y : EuclideanSpace ℝ ι} {δ : ℝ} (hy : y ∈ glsConfEllipsoid A V δ z)
    {πHat πStar : Act}
    (hπHat : ∀ π,
      actionLoss d ℓ πHat (glsCanonicalEstimator A V y) +
          actionRadius A V ℓ (Module.finrank ℝ (LinearMap.range A)) δ πHat ≤
        actionLoss d ℓ π (glsCanonicalEstimator A V y) +
          actionRadius A V ℓ (Module.finrank ℝ (LinearMap.range A)) δ π)
    (hπStar : ∀ π, actionLoss d ℓ πStar z ≤ actionLoss d ℓ π z) :
    sInf (Set.range fun π ↦ actionLoss d ℓ π z) = actionLoss d ℓ πStar z ∧
      actionLoss d ℓ πHat z ≤ sInf (Set.range fun π ↦ actionLoss d ℓ π z) +
        2 * actionRadius A V ℓ (Module.finrank ℝ (LinearMap.range A)) δ πStar := by
  have hsinf : sInf (Set.range fun π ↦ actionLoss d ℓ π z) = actionLoss d ℓ πStar z :=
    le_antisymm
      (csInf_le ⟨actionLoss d ℓ πStar z, by rintro _ ⟨π, rfl⟩; exact hπStar π⟩ ⟨πStar, rfl⟩)
      (le_csInf ⟨_, πStar, rfl⟩ (by rintro _ ⟨π, rfl⟩; exact hπStar π))
  exact ⟨hsinf, hsinf.symm ▸ actionLoss_oracle_regret hV d hℓ hy hπHat πStar⟩

/-- For a nonempty finite action class `Act`, both empirical and oracle action minimizers exist and
satisfy the $2 \rho_{\pi^\star}(\delta)$ regret bound simultaneously on `glsConfEllipsoid`. -/
theorem exists_fintype_actionLoss_oracle_regret {ι Z Act : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Finite Act] [Nonempty Act]
    {A : Z →ₗ[ℝ] EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (d : Act → ℝ) {ℓ : Act → Z} (hℓ : ∀ π, ℓ π ∈ (LinearMap.ker A)ᗮ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (z : Z) :
    let r := Module.finrank ℝ (LinearMap.range A)
    1 - δ ≤ (gaussianObsLaw A V z).real (glsConfEllipsoid A V δ z) ∧
      (∃ πStar : Act, ∀ π, actionLoss d ℓ πStar z ≤ actionLoss d ℓ π z) ∧
      ∀ y ∈ glsConfEllipsoid A V δ z,
        ∃ πHat : Act,
          (∀ π, actionLoss d ℓ πHat (glsCanonicalEstimator A V y) + actionRadius A V ℓ r δ πHat ≤
            actionLoss d ℓ π (glsCanonicalEstimator A V y) + actionRadius A V ℓ r δ π) ∧
          ∀ πStar : Act, (∀ π, actionLoss d ℓ πStar z ≤ actionLoss d ℓ π z) →
            actionLoss d ℓ πHat z ≤ actionLoss d ℓ πStar z + 2 * actionRadius A V ℓ r δ πStar := by
  intro r
  let _ : Fintype Act := Fintype.ofFinite Act
  obtain ⟨πStar₀, -, hπStar₀⟩ :=
    Finset.univ.exists_min_image (fun π : Act ↦ actionLoss d ℓ π z) Finset.univ_nonempty
  refine ⟨one_sub_le_measureReal_glsConfEllipsoid A hV hδ z,
    ⟨πStar₀, fun π ↦ hπStar₀ π (Finset.mem_univ π)⟩, fun y hy ↦ ?_⟩
  obtain ⟨πHat, -, hπHat⟩ := Finset.univ.exists_min_image
    (fun π : Act ↦ actionLoss d ℓ π (glsCanonicalEstimator A V y) + actionRadius A V ℓ r δ π)
    Finset.univ_nonempty
  have hmin : ∀ π, actionLoss d ℓ πHat (glsCanonicalEstimator A V y) +
      actionRadius A V ℓ r δ πHat ≤
      actionLoss d ℓ π (glsCanonicalEstimator A V y) + actionRadius A V ℓ r δ π :=
    fun π ↦ hπHat π (Finset.mem_univ π)
  exact ⟨πHat, hmin, fun πStar _ ↦ actionLoss_oracle_regret hV d hℓ hy hmin πStar⟩

/-! ### 2. Exact A-optimal continuous replication and unrestricted Boolean risk -/

private theorem det_saturatedIncidence_aux {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) : (incidenceMatrix (Subtype.val : K → P) K).det = 1 := by
  let e : K ≃ LinearExtension K := ⟨toLinearExtension, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype (LinearExtension K) := Fintype.ofEquiv K e
  let _ : DecidableEq (LinearExtension K) := Equiv.decidableEq e.symm
  let M : Matrix (LinearExtension K) (LinearExtension K) ℝ :=
    Matrix.reindex e e (incidenceMatrix (Subtype.val : K → P) K)
  have hLow : M.IsLowerTriangular := fun i j hij ↦
    incidenceMatrix_apply_of_not_le _ _ (e.symm i) (e.symm j) fun hle ↦
      not_le_of_gt hij (toLinearExtension.monotone (Subtype.mk_le_mk.mpr hle))
  have hdetM : M.det = 1 := (Matrix.det_of_isLowerTriangular M hLow).trans
    (Finset.prod_eq_one fun i _ ↦ incidenceMatrix_apply_of_le _ K (e.symm i) (e.symm i) le_rfl)
  simpa [M] using
    (Matrix.det_reindex_self e (incidenceMatrix (Subtype.val : K → P) K)).symm.trans hdetM

/-- Invertibility of the inverse saturated incidence matrix $M = X_{\mathcal{K}, \mathcal{K}}^{-1}$
on any finite subset `K` of a poset `P`. -/
theorem isUnit_saturatedIncidenceMatrix_inv {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) : IsUnit ((incidenceMatrix (Subtype.val : K → P) K)⁻¹) := by
  have hdet : IsUnit (incidenceMatrix (Subtype.val : K → P) K).det := by
    rw [det_saturatedIncidence_aux K]; exact isUnit_one
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ hdet)

/-- Kronecker weighted replication Fisher information matrix
$\mathcal{I}(n) = (X \otimes I_d)^\top (\mathrm{diag}(n) \otimes \Sigma^{-1}) (X \otimes I_d)$. -/
noncomputable def replicationInfoMatrix {κ d_idx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype d_idx] [DecidableEq d_idx] (X : Matrix κ κ ℝ) (S_cov : Matrix d_idx d_idx ℝ)
    (n : κ → ℝ) : Matrix (κ × d_idx) (κ × d_idx) ℝ :=
  (X ⊗ₖ (1 : Matrix d_idx d_idx ℝ))ᵀ * (Matrix.diagonal n ⊗ₖ S_cov⁻¹) *
    (X ⊗ₖ (1 : Matrix d_idx d_idx ℝ))

/-- Squared Euclidean column norm $c_a = \|M_{:, a}\|_2^2 = \sum_t M_{t, a}^2$. -/
def colNormSq {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (a : κ) : ℝ :=
  ∑ t : κ, (M t a) ^ 2

/-- Strict positivity $c_a > 0$ of every squared column norm of an invertible matrix `M`. -/
theorem colNormSq_pos {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : IsUnit M) (a : κ) : 0 < colNormSq M a := by
  by_contra hle
  have h0 : colNormSq M a = 0 :=
    le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hall : ∀ t : κ, M t a = 0 := fun t ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 t
      (Finset.mem_univ t))
  have hinv := congrArg (fun B : Matrix κ κ ℝ ↦ B a a)
    (Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM))
  simp [Matrix.mul_apply, hall] at hinv

/-- Relaxed continuous replication total recovery risk
$R(n) = \mathrm{tr}(\Sigma) \sum_a c_a / n_a$. -/
noncomputable def replicationRisk {κ d_idx : Type*} [Fintype κ] [Fintype d_idx]
    (S_cov : Matrix d_idx d_idx ℝ) (M : Matrix κ κ ℝ) (n : κ → ℝ) : ℝ :=
  S_cov.trace * ∑ a : κ, colNormSq M a / n a

/-- Exact Kronecker inverse formula
$\mathcal{I}(n)^{-1} = (X^{-1} \mathrm{diag}(n_a^{-1}) X^{-\top}) \otimes \Sigma$. -/
theorem replicationInfoMatrix_inv {κ d_idx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype d_idx] [DecidableEq d_idx] {X : Matrix κ κ ℝ} (hX : IsUnit X)
    {S_cov : Matrix d_idx d_idx ℝ} (hS : S_cov.PosDef) {n : κ → ℝ} (hn : ∀ a, 0 < n a) :
    (replicationInfoMatrix X S_cov n)⁻¹ =
      (X⁻¹ * Matrix.diagonal (fun a ↦ (n a)⁻¹) * (X⁻¹)ᵀ) ⊗ₖ S_cov := by
  let M := X⁻¹; let D := Matrix.diagonal n; let D_inv := Matrix.diagonal fun a ↦ (n a)⁻¹
  let Id_d := (1 : Matrix d_idx d_idx ℝ)
  have htr : (X ⊗ₖ Id_d)ᵀ = Xᵀ ⊗ₖ Id_d := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Id_d, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  have hinfo : replicationInfoMatrix X S_cov n = (Xᵀ * D * X) ⊗ₖ S_cov⁻¹ := by
    rw [replicationInfoMatrix, htr, ← Matrix.mul_kronecker_mul, one_mul,
      ← Matrix.mul_kronecker_mul, mul_one]
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hSdet : IsUnit S_cov.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hDD : D * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext a; exact mul_inv_cancel₀ (hn a).ne'
  have hXM : X * M = 1 := Matrix.mul_nonsing_inv X hXdet
  have hXtMt : Xᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul X hXdet, Matrix.transpose_one]
  have hleft : (Xᵀ * D * X) * (M * D_inv * Mᵀ) = 1 := by
    calc (Xᵀ * D * X) * (M * D_inv * Mᵀ)
        = Xᵀ * (D * ((X * M) * D_inv)) * Mᵀ := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hXM, one_mul, hDD, mul_one, hXtMt]
  refine Matrix.inv_eq_right_inv ?_
  rw [hinfo, ← Matrix.mul_kronecker_mul, hleft, Matrix.nonsing_inv_mul _ hSdet,
    Matrix.one_kronecker_one]

/-- Exact trace identity $\mathrm{tr}(\mathcal{I}(n)^{-1}) =
\mathrm{tr}(\Sigma) \sum_a \|M_{:, a}\|_2^2 / n_a$ for saturated incidence designs. -/
theorem trace_replicationInfoMatrix_inv_eq_risk {P d_idx : Type*} [PartialOrder P] [DecidableEq P]
    [Fintype d_idx] [DecidableEq d_idx] (K : Finset P)
    {S_cov : Matrix d_idx d_idx ℝ} (hS : S_cov.PosDef) {n : K → ℝ} (hn : ∀ a, 0 < n a) :
    let X := incidenceMatrix (Subtype.val : K → P) K
    ((replicationInfoMatrix X S_cov n)⁻¹).trace = replicationRisk S_cov X⁻¹ n := by
  intro X
  have hX : IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det, det_saturatedIncidence_aux K]; exact isUnit_one
  let M := X⁻¹
  rw [replicationInfoMatrix_inv hX hS hn, Matrix.trace_kronecker, mul_comm, replicationRisk]
  congr 1
  change (∑ t : K, (M * Matrix.diagonal (fun a ↦ (n a)⁻¹) * Mᵀ) t t) = _
  have hdiag : ∀ t : K, (M * Matrix.diagonal (fun a ↦ (n a)⁻¹) * Mᵀ) t t =
      ∑ a : K, M t a ^ 2 / n a := fun t ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, div_eq_mul_inv]; ring
  simp_rw [hdiag]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_div Finset.univ (fun t ↦ M t a ^ 2) (n a)).symm

private theorem weighted_inv_sum_opt {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} (hw : ∀ a, 0 < w a) {N : ℝ} (hN : 0 < N) :
    let S := ∑ b : κ, w b
    let nStar : κ → ℝ := fun a ↦ N * w a / S
    (∀ a, 0 < nStar a) ∧ (∑ a : κ, nStar a = N) ∧
      (∑ a : κ, w a ^ 2 / nStar a = S ^ 2 / N) ∧
      ∀ n : κ → ℝ, (∀ a, 0 < n a) → ∑ a : κ, n a = N →
        S ^ 2 / N ≤ ∑ a : κ, w a ^ 2 / n a ∧
          (∑ a : κ, w a ^ 2 / n a = S ^ 2 / N ↔ n = nStar) := by
  intro S nStar
  have hS : 0 < S := Finset.sum_pos (fun a _ ↦ hw a) Finset.univ_nonempty
  have hnStar_pos : ∀ a, 0 < nStar a := fun a ↦ div_pos (mul_pos hN (hw a)) hS
  have hnStar_sum : ∑ a : κ, nStar a = N := by
    simp only [nStar, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ N hS.ne'
  have hnStar_val : ∑ a : κ, w a ^ 2 / nStar a = S ^ 2 / N := by
    have hterm : ∀ a : κ, w a ^ 2 / nStar a = w a * S / N := fun a ↦ by
      have hwa := (hw a).ne'; have hS0 := hS.ne'; have hN0 := hN.ne'
      dsimp [nStar]; field_simp [hwa, hS0, hN0]
    simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul]
    rw [show ∑ i : κ, w i = S from rfl, sq]
  refine ⟨hnStar_pos, hnStar_sum, hnStar_val, fun n hn_pos hn_sum ↦ ?_⟩
  have hsos : (∑ a : κ, w a ^ 2 / n a) - S ^ 2 / N =
      ∑ a : κ, n a * (w a / n a - S / N) ^ 2 := by
    have hterm : ∀ a : κ, n a * (w a / n a - S / N) ^ 2 =
        w a ^ 2 / n a - (2 * S / N) * w a + (S ^ 2 / N ^ 2) * n a := fun a ↦ by
      have hna := (hn_pos a).ne'; have hN0 := hN.ne'
      field_simp [hna, hN0]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ x : κ, w x = S from rfl, hn_sum]
    have hN0 := hN.ne'; field_simp [hN0]; ring
  have hnn : ∀ a ∈ (Finset.univ : Finset κ), 0 ≤ n a * (w a / n a - S / N) ^ 2 :=
    fun a _ ↦ mul_nonneg (hn_pos a).le (sq_nonneg _)
  refine ⟨by linarith [Finset.sum_nonneg hnn], ?_⟩
  rw [← sub_eq_zero, hsos, Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ funext fun a ↦ ?_, fun h a _ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h a (Finset.mem_univ a)) with h0 | hsq
    · exact absurd h0 (hn_pos a).ne'
    · have hsub : w a / n a = S / N := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hna := (hn_pos a).ne'; have hN0 := hN.ne'; have hS0 := hS.ne'
      dsimp [nStar]; field_simp [hna, hN0, hS0] at hsub ⊢; linarith
  · rw [h]; dsimp [nStar]
    have hwa := (hw a).ne'; have hS0 := hS.ne'; have hN0 := hN.ne'
    rw [show w a / (N * w a / S) = S / N by field_simp [hwa, hS0, hN0], sub_self, sq,
      mul_zero, mul_zero]

/-- Continuous A-optimal replication allocation
$n_a^\star = N \sqrt{c_a} / \sum_b \sqrt{c_b}$. -/
noncomputable def optimalReplication {κ : Type*} [Fintype κ] (N : ℝ) (M : Matrix κ κ ℝ)
    (a : κ) : ℝ :=
  N * √(colNormSq M a) / ∑ b : κ, √(colNormSq M b)

/-- Continuous A-optimal total recovery risk
$R^\star = \frac{\mathrm{tr}(\Sigma)}{N} (\sum_a \sqrt{c_a})^2$. -/
noncomputable def optimalReplicationRisk {κ d_idx : Type*} [Fintype κ] [Fintype d_idx]
    (N : ℝ) (S_cov : Matrix d_idx d_idx ℝ) (M : Matrix κ κ ℝ) : ℝ :=
  (S_cov.trace / N) * (∑ a : κ, √(colNormSq M a)) ^ 2

/-- Strict positivity $n_a^\star > 0$ of `optimalReplication` for invertible `M` and $N > 0$. -/
theorem optimalReplication_pos {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {N : ℝ} (hN : 0 < N) {M : Matrix κ κ ℝ} (hM : IsUnit M) (a : κ) :
    0 < optimalReplication N M a :=
  (weighted_inv_sum_opt (fun b ↦ Real.sqrt_pos.mpr (colNormSq_pos hM b)) hN).1 a

/-- Budget conservation $\sum_a n_a^\star = N$ of `optimalReplication`. -/
theorem sum_optimalReplication {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {N : ℝ} (hN : 0 < N) {M : Matrix κ κ ℝ} (hM : IsUnit M) :
    ∑ a : κ, optimalReplication N M a = N :=
  (weighted_inv_sum_opt (fun b ↦ Real.sqrt_pos.mpr (colNormSq_pos hM b)) hN).2.1

/-- Attainment $R(n^\star) = R^\star$ at `optimalReplication`. -/
theorem replicationRisk_optimalReplication {κ d_idx : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype d_idx] {N : ℝ} (hN : 0 < N)
    (S_cov : Matrix d_idx d_idx ℝ) {M : Matrix κ κ ℝ} (hM : IsUnit M) :
    replicationRisk S_cov M (optimalReplication N M) = optimalReplicationRisk N S_cov M := by
  have hw := (weighted_inv_sum_opt (fun b ↦ Real.sqrt_pos.mpr (colNormSq_pos hM b)) hN).2.2.1
  have hsq : ∀ a : κ, (√(colNormSq M a)) ^ 2 = colNormSq M a :=
    fun a ↦ Real.sq_sqrt (colNormSq_pos hM a).le
  simp_rw [hsq] at hw
  dsimp [replicationRisk, optimalReplication, optimalReplicationRisk]
  rw [hw]; ring

/-- Global optimality $R^\star \le R(n)$ over all positive continuous allocations summing to `N`. -/
theorem optimalReplicationRisk_le_replicationRisk {κ d_idx : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype d_idx] [Nonempty d_idx]
    {N : ℝ} (hN : 0 < N) {S_cov : Matrix d_idx d_idx ℝ} (hS : S_cov.PosDef)
    {M : Matrix κ κ ℝ} (hM : IsUnit M) {n : κ → ℝ}
    (hn_pos : ∀ a, 0 < n a) (hn_sum : ∑ a : κ, n a = N) :
    optimalReplicationRisk N S_cov M ≤ replicationRisk S_cov M n := by
  classical
  have htr : 0 < S_cov.trace := Finset.sum_pos (fun i _ ↦ hS.diag_pos) Finset.univ_nonempty
  have hopt := ((weighted_inv_sum_opt (fun b ↦ Real.sqrt_pos.mpr (colNormSq_pos hM b)) hN).2.2.2
    n hn_pos hn_sum).1
  have hsq : ∀ a : κ, (√(colNormSq M a)) ^ 2 = colNormSq M a :=
    fun a ↦ Real.sq_sqrt (colNormSq_pos hM a).le
  simp_rw [hsq] at hopt
  have hmul := mul_le_mul_of_nonneg_left hopt htr.le
  rw [optimalReplicationRisk, replicationRisk, div_mul_eq_mul_div, mul_div_assoc]
  exact hmul

/-- Strict uniqueness of the continuous A-optimal allocation: $R(n) = R^\star \iff n = n^\star$. -/
theorem replicationRisk_eq_optimal_iff {κ d_idx : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype d_idx] [Nonempty d_idx]
    {N : ℝ} (hN : 0 < N) {S_cov : Matrix d_idx d_idx ℝ} (hS : S_cov.PosDef)
    {M : Matrix κ κ ℝ} (hM : IsUnit M) {n : κ → ℝ}
    (hn_pos : ∀ a, 0 < n a) (hn_sum : ∑ a : κ, n a = N) :
    replicationRisk S_cov M n = optimalReplicationRisk N S_cov M ↔
      n = optimalReplication N M := by
  classical
  have htr : 0 < S_cov.trace := Finset.sum_pos (fun i _ ↦ hS.diag_pos) Finset.univ_nonempty
  have hiff := ((weighted_inv_sum_opt (fun b ↦ Real.sqrt_pos.mpr (colNormSq_pos hM b)) hN).2.2.2
    n hn_pos hn_sum).2
  have hsq : ∀ a : κ, (√(colNormSq M a)) ^ 2 = colNormSq M a :=
    fun a ↦ Real.sq_sqrt (colNormSq_pos hM a).le
  simp_rw [hsq] at hiff
  rw [replicationRisk, optimalReplicationRisk,
    show (S_cov.trace / N) * (∑ a : κ, √(colNormSq M a)) ^ 2 =
      S_cov.trace * ((∑ a : κ, √(colNormSq M a)) ^ 2 / N) by ring,
    mul_eq_mul_left_iff, or_iff_left htr.ne']
  exact hiff

/-- Full unrestricted Boolean support $\mathcal{K} = \mathcal{P}(\mathrm{Fin}\,m)$. -/
def booleanFullSupport (m : ℕ) : Finset (Finset (Fin m)) := Finset.univ

/-- Definitional unfolding of `booleanFullSupport`. -/
theorem booleanFullSupport_def (m : ℕ) :
    booleanFullSupport m = (Finset.univ : Finset (Finset (Fin m))) := by rfl

/-- Möbius inverse entry formula $M_{T, A} = (-1)^{|T| - |A|} \mathbf{1}\{A \subseteq T\}$ on the
unrestricted Boolean lattice $\mathcal{K} = \mathcal{P}(\mathrm{Fin}\,m)$. -/
theorem booleanIncidenceInv_apply (m : ℕ) (T A : booleanFullSupport m) :
    ((incidenceMatrix (Subtype.val : booleanFullSupport m → Finset (Fin m))
        (booleanFullSupport m))⁻¹) T A =
      if A.1 ⊆ T.1 then (-1 : ℝ) ^ (T.1.card - A.1.card) else 0 := by
  let K := booleanFullSupport m
  let X := incidenceMatrix (Subtype.val : K → Finset (Fin m)) K
  let mob : Matrix K K ℝ :=
    Matrix.of fun S B ↦ if B.1 ⊆ S.1 then (-1 : ℝ) ^ (S.1.card - B.1.card) else 0
  have hmem : ∀ S : Finset (Fin m), S ∈ K := fun S ↦ Finset.mem_univ S
  have hmul : X * mob = 1 := by
    ext B C; rw [Matrix.mul_apply]
    have hsum : (∑ S : K, X B S * mob S C) =
        ∑ S ∈ B.1.powerset.filter (fun S ↦ C.1 ⊆ S), (-1 : ℝ) ^ (S.card - C.1.card) := by
      rw [← Finset.sum_subtype (Finset.univ : Finset (Finset (Fin m)))
        (fun S ↦ ⟨fun _ ↦ hmem S, fun _ ↦ Finset.mem_univ S⟩)
        (fun S ↦ X B ⟨S, hmem S⟩ * mob ⟨S, hmem S⟩ C)]
      have hite : ∀ S : Finset (Fin m),
          X B ⟨S, hmem S⟩ * mob ⟨S, hmem S⟩ C =
            if S ∈ B.1.powerset.filter (fun S ↦ C.1 ⊆ S) then (-1 : ℝ) ^ (S.card - C.1.card)
            else 0 := fun S ↦ by
        dsimp [X, mob]; rw [incidenceMatrix_apply_decidable]
        change (if S ⊆ B.1 then (1 : ℝ) else 0) * _ = _
        simp only [Finset.mem_filter, Finset.mem_powerset]
        by_cases hSB : S ⊆ B.1 <;> by_cases hCS : C.1 ⊆ S <;> simp [hSB, hCS]
      simp_rw [hite]; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp
    rw [hsum]
    by_cases hCB : C.1 ⊆ B.1
    · have hpow : ∀ S ∈ B.1.powerset.filter (fun S ↦ C.1 ⊆ S),
          (-1 : ℝ) ^ (S.card - C.1.card) = (-1 : ℝ) ^ C.1.card * (-1 : ℝ) ^ S.card := fun S hS ↦ by
        have hCS : C.1.card ≤ S.card := Finset.card_le_card (Finset.mem_filter.mp hS).2
        calc (-1 : ℝ) ^ (S.card - C.1.card)
            = (-1 : ℝ) ^ (S.card - C.1.card) * ((-1 : ℝ) ^ 2) ^ C.1.card := by simp
          _ = (-1 : ℝ) ^ C.1.card * (-1 : ℝ) ^ (S.card - C.1.card + C.1.card) := by
            rw [← pow_mul]; ring
          _ = (-1 : ℝ) ^ C.1.card * (-1 : ℝ) ^ S.card := by rw [Nat.sub_add_cancel hCS]
      rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, Finset.sum_powerset_filter_neg_one_pow hCB]
      by_cases hBC : B = C
      · subst hBC; simp [← pow_add, ← two_mul, pow_mul]
      · have hne : C.1 ≠ B.1 := fun h ↦ hBC (Subtype.ext h.symm)
        simp [hBC, hne, Matrix.one_apply_ne]
    · have hemp : B.1.powerset.filter (fun S ↦ C.1 ⊆ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun S hS hCS ↦ hCB (hCS.trans (Finset.mem_powerset.mp hS))
      have hBC : B ≠ C := fun h ↦ hCB (h ▸ Finset.Subset.refl _)
      simp [hemp, hBC, Matrix.one_apply_ne]
  exact congrArg (fun N : Matrix K K ℝ ↦ N T A) (Matrix.inv_eq_right_inv hmul)

/-- Exact Boolean squared column norm $c_A = 2^{m - |A|}$. -/
theorem colNormSq_booleanIncidenceInv (m : ℕ) (A : booleanFullSupport m) :
    colNormSq ((incidenceMatrix (Subtype.val : booleanFullSupport m → Finset (Fin m))
      (booleanFullSupport m))⁻¹) A = (2 : ℝ) ^ (m - A.1.card) := by
  rw [colNormSq]; simp_rw [booleanIncidenceInv_apply]
  have hsq : ∀ T : booleanFullSupport m,
      (if A.1 ⊆ T.1 then (-1 : ℝ) ^ (T.1.card - A.1.card) else 0) ^ 2 =
        if A.1 ⊆ T.1 then (1 : ℝ) else 0 := fun T ↦ by
    split_ifs
    · rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    · simp
  simp_rw [hsq]
  let e : booleanFullSupport m ≃ Finset (Fin m) :=
    ⟨Subtype.val, fun S ↦ ⟨S, Finset.mem_univ S⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e (fun T : booleanFullSupport m ↦ if A.1 ⊆ T.1 then (1 : ℝ) else 0)
    (fun T : Finset (Fin m) ↦ if A.1 ⊆ T then (1 : ℝ) else 0) (fun _ ↦ rfl), Finset.sum_boole]
  have himg : (Finset.univ.filter fun T : Finset (Fin m) ↦ A.1 ⊆ T) =
      ((Finset.univ \ A.1).powerset).image (fun Z ↦ A.1 ∪ Z) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun hAT ↦ ⟨T \ A.1, ⟨Finset.subset_univ _, Finset.disjoint_sdiff.symm⟩,
      Finset.union_sdiff_of_subset hAT⟩,
      by rintro ⟨Z, -, rfl⟩; exact Finset.subset_union_left⟩
  have hdisj : ∀ Z ∈ (Finset.univ \ A.1).powerset, Disjoint A.1 Z := fun Z hZ ↦
    Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hZ)
  have hcard : ((Finset.univ.filter fun T : Finset (Fin m) ↦ A.1 ⊆ T)).card =
      2 ^ (m - A.1.card) := by
    rw [himg, Finset.card_image_of_injOn fun U hU V hV hUV ↦ by
        rw [← Finset.union_sdiff_cancel_left (hdisj U hU), hUV,
          Finset.union_sdiff_cancel_left (hdisj V hV)],
      Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ A.1),
      Finset.card_univ, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Binomial-square-root sum $\sum_{A \subseteq [m]} \sqrt{c_A} = (1 + \sqrt{2})^m$ on the
unrestricted Boolean lattice. -/
theorem sum_sqrt_colNormSq_booleanIncidenceInv (m : ℕ) :
    (∑ A : booleanFullSupport m, √(colNormSq ((incidenceMatrix
      (Subtype.val : booleanFullSupport m → Finset (Fin m)) (booleanFullSupport m))⁻¹) A)) =
      (1 + √2) ^ m := by
  have hsqrt : ∀ k : ℕ, √((2 : ℝ) ^ k) = (√2) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  simp_rw [colNormSq_booleanIncidenceInv, hsqrt]
  let e : booleanFullSupport m ≃ Finset (Fin m) :=
    ⟨Subtype.val, fun S ↦ ⟨S, Finset.mem_univ S⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e (fun A : booleanFullSupport m ↦ (√2) ^ (m - A.1.card))
    (fun A : Finset (Fin m) ↦ (√2) ^ (m - A.card)) (fun _ ↦ rfl)]
  have huniv : (Finset.univ : Finset (Finset (Fin m))) =
      (Finset.univ : Finset (Fin m)).powerset := by ext A; simp
  rw [huniv, Finset.sum_powerset, add_pow (1 : ℝ) (√2) m]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (√2) ^ (m - A.card) =
      ∑ _ ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (√2) ^ (m - k) :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
  rw [hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_pow, one_mul, mul_comm]

/-- Unrestricted Boolean A-optimal replication formula
$n_A^\star = N \cdot 2^{(m - |A|) / 2} / (1 + \sqrt{2})^m$. -/
theorem optimalReplication_boolean (m : ℕ) (N : ℝ) (A : booleanFullSupport m) :
    optimalReplication N ((incidenceMatrix
      (Subtype.val : booleanFullSupport m → Finset (Fin m)) (booleanFullSupport m))⁻¹) A =
      N * Real.rpow 2 (((m - A.1.card : ℕ) : ℝ) / 2) / (1 + √2) ^ m := by
  rw [optimalReplication, sum_sqrt_colNormSq_booleanIncidenceInv, colNormSq_booleanIncidenceInv]
  congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- Unrestricted Boolean A-optimal total recovery risk
$R^\star = \frac{\mathrm{tr}(\Sigma)}{N} (3 + 2 \sqrt{2})^m$. -/
theorem optimalReplicationRisk_boolean {d_idx : Type*} [Fintype d_idx] (m : ℕ) (N : ℝ)
    (S_cov : Matrix d_idx d_idx ℝ) :
    optimalReplicationRisk N S_cov ((incidenceMatrix
      (Subtype.val : booleanFullSupport m → Finset (Fin m)) (booleanFullSupport m))⁻¹) =
      (S_cov.trace / N) * (3 + 2 * √2) ^ m := by
  rw [optimalReplicationRisk, sum_sqrt_colNormSq_booleanIncidenceInv, ← pow_mul, mul_comm m 2,
    pow_mul]
  congr 2
  calc (1 + √2 : ℝ) ^ 2 = 1 + 2 * √2 + (√2) ^ 2 := by ring
    _ = 3 + 2 * √2 := by rw [Real.sq_sqrt zero_le_two]; ring

/-! ### 3. Target-optimal replication, group randomization, and combined summary -/

/-- Target effect covariance matrix $L M \mathrm{diag}(\sigma_a^2 / n_a) M^\top L^\top$. -/
noncomputable def targetReplicationCov {κ q_idx : Type*} [Fintype κ] [DecidableEq κ]
    (L : Matrix q_idx κ ℝ) (M : Matrix κ κ ℝ) (σ n : κ → ℝ) : Matrix q_idx q_idx ℝ :=
  L * M * Matrix.diagonal (fun a ↦ σ a ^ 2 / n a) * Mᵀ * Lᵀ

/-- Squared target column norm $c_a = \|L M_{:, a}\|_2^2 = \sum_j (L M)_{j, a}^2$. -/
def targetColNormSq {κ q_idx : Type*} [Fintype κ] [Fintype q_idx]
    (L : Matrix q_idx κ ℝ) (M : Matrix κ κ ℝ) (a : κ) : ℝ :=
  ∑ j : q_idx, ((L * M) j a) ^ 2

/-- Target replication risk $R_L(n) = \sum_a c_a \sigma_a^2 / n_a$. -/
noncomputable def targetReplicationRisk {κ : Type*} [Fintype κ] (c σ n : κ → ℝ) : ℝ :=
  ∑ a : κ, c a * σ a ^ 2 / n a

/-- Trace identity $\mathrm{tr}[L M \mathrm{diag}(\sigma_a^2 / n_a) M^\top L^\top] =
\sum_a c_a \sigma_a^2 / n_a$. -/
theorem trace_targetReplicationCov_eq_risk {κ q_idx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype q_idx] (L : Matrix q_idx κ ℝ) (M : Matrix κ κ ℝ) (σ n : κ → ℝ) :
    (targetReplicationCov L M σ n).trace =
      targetReplicationRisk (targetColNormSq L M) σ n := by
  change (∑ j : q_idx, (L * M * Matrix.diagonal (fun a ↦ σ a ^ 2 / n a) * Mᵀ * Lᵀ) j j) = _
  have hdiag : ∀ j : q_idx,
      (L * M * Matrix.diagonal (fun a ↦ σ a ^ 2 / n a) * Mᵀ * Lᵀ) j j =
        ∑ a : κ, ((L * M) j a) ^ 2 * σ a ^ 2 / n a := fun j ↦ by
    have hassoc : L * M * Matrix.diagonal (fun a ↦ σ a ^ 2 / n a) * Mᵀ * Lᵀ =
        (L * M) * Matrix.diagonal (fun a ↦ σ a ^ 2 / n a) * (L * M)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  simp_rw [hdiag]; rw [Finset.sum_comm, targetReplicationRisk]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [mul_div_assoc, ← Finset.sum_mul, targetColNormSq]

/-- Target-optimal continuous replication allocation
$n_a^\star = N \sigma_a \sqrt{c_a} / \sum_b \sigma_b \sqrt{c_b}$. -/
noncomputable def targetOptimalReplication {κ : Type*} [Fintype κ]
    (N : ℝ) (σ c : κ → ℝ) (a : κ) : ℝ :=
  N * (σ a * √(c a)) / ∑ b : κ, σ b * √(c b)

/-- Target-optimal continuous risk
$R_L^\star = \frac{1}{N} (\sum_a \sigma_a \sqrt{c_a})^2$. -/
noncomputable def targetOptimalRisk {κ : Type*} [Fintype κ] (N : ℝ) (σ c : κ → ℝ) : ℝ :=
  (1 / N) * (∑ a : κ, σ a * √(c a)) ^ 2

/-- Feasibility, attainment, and global lower bound of `targetOptimalReplication` when
$\sigma_a > 0$ and $c_a > 0$. -/
theorem targetOptimalRisk_le_targetReplicationRisk {κ : Type*} [Fintype κ] [Nonempty κ]
    {N : ℝ} (hN : 0 < N) {σ c : κ → ℝ} (hσ : ∀ a, 0 < σ a) (hc : ∀ a, 0 < c a) :
    (∀ a, 0 < targetOptimalReplication N σ c a) ∧
      (∑ a : κ, targetOptimalReplication N σ c a = N) ∧
      targetReplicationRisk c σ (targetOptimalReplication N σ c) = targetOptimalRisk N σ c ∧
      ∀ n : κ → ℝ, (∀ a, 0 < n a) → ∑ a : κ, n a = N →
        targetOptimalRisk N σ c ≤ targetReplicationRisk c σ n := by
  have hw_pos : ∀ a : κ, 0 < σ a * √(c a) := fun a ↦ mul_pos (hσ a) (Real.sqrt_pos.mpr (hc a))
  obtain ⟨hpos, hsum, hval, hall⟩ := weighted_inv_sum_opt hw_pos hN
  have hsq : ∀ a : κ, (σ a * √(c a)) ^ 2 = c a * σ a ^ 2 := fun a ↦ by
    rw [mul_pow, Real.sq_sqrt (hc a).le, mul_comm]
  simp_rw [hsq] at hval hall
  refine ⟨hpos, hsum, ?_, fun n hn_pos hn_sum ↦ ?_⟩
  · dsimp [targetReplicationRisk, targetOptimalReplication, targetOptimalRisk]
    rw [hval]; ring
  · rw [targetOptimalRisk, targetReplicationRisk, one_div_mul_eq_div]
    exact (hall n hn_pos hn_sum).1

/-- Strict uniqueness $R_L(n) = R_L^\star \iff n = n^\star$ for target-optimal replication. -/
theorem targetReplicationRisk_eq_optimal_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {N : ℝ} (hN : 0 < N) {σ c : κ → ℝ} (hσ : ∀ a, 0 < σ a) (hc : ∀ a, 0 < c a)
    {n : κ → ℝ} (hn_pos : ∀ a, 0 < n a) (hn_sum : ∑ a : κ, n a = N) :
    targetReplicationRisk c σ n = targetOptimalRisk N σ c ↔
      n = targetOptimalReplication N σ c := by
  have hw_pos : ∀ a : κ, 0 < σ a * √(c a) := fun a ↦ mul_pos (hσ a) (Real.sqrt_pos.mpr (hc a))
  have hiff := ((weighted_inv_sum_opt hw_pos hN).2.2.2 n hn_pos hn_sum).2
  have hsq : ∀ a : κ, (σ a * √(c a)) ^ 2 = c a * σ a ^ 2 := fun a ↦ by
    rw [mul_pow, Real.sq_sqrt (hc a).le, mul_comm]
  simp_rw [hsq] at hiff
  rw [targetReplicationRisk, targetOptimalRisk, one_div_mul_eq_div]
  exact hiff

/-- Equivalence between `ProbabilityTheory.randomizationPValue` and the indicator orbit sum
$\frac{1}{|G|} \sum_{g \in G} \mathbf{1}\{T(g \cdot y) \ge T(y)\}$. -/
theorem groupRandomizationPValue_eq (G : Type*) [Fintype G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (y : 𝒳) :
    ProbabilityTheory.randomizationPValue G T y =
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, @ite ℝ (T y ≤ T (g • y)) (Classical.propDecidable _) 1 0 := by
  classical
  rw [ProbabilityTheory.randomizationPValue_def, ProbabilityTheory.orbitGeCount_def,
    one_div_mul_eq_div]
  congr 1; simp only [Finset.sum_boole]

/-- Exact finite-group randomization super-uniformity $P_0\{p_G(Y) \le \alpha\} \le \alpha$ under
any $G$-invariant null probability law $P_0$. -/
theorem measureReal_groupRandomizationPValue_le (G : Type*) [Group G] [Fintype G]
    {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]
    {P₀ : Measure 𝒳} [IsProbabilityMeasure P₀]
    (hP₀ : ProbabilityTheory.IsGroupInvariantLaw G P₀)
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P₀.real {y : 𝒳 | ProbabilityTheory.randomizationPValue G T y ≤ α} ≤ α :=
  ProbabilityTheory.measureReal_randomizationPValue_le G hP₀ hT hα

/-- Continuity of the precision-weighted residual distance `precisionResidual V M` for positive
definite `V` and nonempty `M`. -/
theorem continuous_precisionResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)} (hM_ne : M.Nonempty) :
    Continuous (precisionResidual V M) := by
  let W := (Matrix.posDefInvSqrt V).toEuclideanLin.toContinuousLinearMap
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ⟨ε / (‖W‖ + 1), div_pos hε (by positivity), ?_⟩
  intro y' hy'; rw [dist_eq_norm] at hy'; rw [Real.dist_eq]
  calc |precisionResidual V M y' - precisionResidual V M y|
      ≤ mahalanobisDist V y y' := abs_precisionResidual_sub_le hV hM_ne y' y
    _ = ‖W (y' - y)‖ := mahalanobisDist_eq_norm_whiten hV y y'
    _ ≤ ‖W‖ * ‖y' - y‖ := W.le_opNorm (y' - y)
    _ ≤ (‖W‖ + 1) * ‖y' - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖W‖ + 1) * (ε / (‖W‖ + 1)) := mul_lt_mul_of_pos_left hy' (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Exact non-Gaussian group-randomization super-uniformity calibrating `precisionResidual V M`
directly without auxiliary measurability assumptions. -/
theorem measureReal_randomizationPValue_precisionResidual_le {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    [MulAction G (EuclideanSpace ℝ ι)] [MeasurableConstSMul G (EuclideanSpace ℝ ι)]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {M : Set (EuclideanSpace ℝ ι)} (hM_ne : M.Nonempty)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hP₀ : ProbabilityTheory.IsGroupInvariantLaw G P₀) {α : ℝ} (hα : 0 ≤ α) :
    P₀.real {y | ProbabilityTheory.randomizationPValue G (precisionResidual V M) y ≤ α} ≤ α :=
  ProbabilityTheory.measureReal_randomizationPValue_le G hP₀
    (continuous_precisionResidual hV hM_ne).measurable hα

/-- Unified five-part identifiable observation--inference--decision summary combining support
duality, quotient minimaxity, misspecified decomposition, downstream transfer and confidence
coverage, and Boolean A-optimal continuous replication risk. -/
theorem projection_information_decision {ι Z F d_idx : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype d_idx] (A : Z →ₗ[ℝ] EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {M : Set (EuclideanSpace ℝ ι)} (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_conv : Convex ℝ M) (L : EuclideanSpace ℝ ι →L[ℝ] F) (y b : EuclideanSpace ℝ ι)
    {z : Z} (hz : z ∈ (LinearMap.ker A)ᗮ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (m : ℕ) (N : ℝ) (S_cov : Matrix d_idx d_idx ℝ) :
    ((⨆ q : EuclideanSpace ℝ ι,
        (((q.ofLp ⬝ᵥ y.ofLp : ℝ) : EReal) -
          VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ ι)) M q -
          (((1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (V *ᵥ q.ofLp)) : ℝ) : EReal))) =
      (((1 / 2 : ℝ) * precisionResidual V M y ^ 2 : ℝ) : EReal)) ∧
    ((⨅ f : {f : EuclideanSpace ℝ ι → Z // Measurable f},
        ⨆ z' ∈ (LinearMap.ker A)ᗮ,
          ∫⁻ y', ENNReal.ofReal (‖f.1 y' - z'‖ ^ 2) ∂(gaussianObsLaw A V z')) =
      ENNReal.ofReal (LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse)) ∧
    (∫ y', ‖glsCanonicalEstimator A V y' - z‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian (A z + b) V) =
      ‖glsCanonicalEstimator A V b‖ ^ 2 +
        LinearMap.trace ℝ Z (infoOp A V).moorePenroseInverse) ∧
    (‖L (y - precisionShadow hV hM_ne hM_cl hM_conv y)‖ ≤
      ‖L.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt V))‖ * precisionResidual V M y ∧
      1 - δ ≤ (gaussianObsLaw A V z).real (glsConfEllipsoid A V δ z)) ∧
    (optimalReplicationRisk N S_cov ((incidenceMatrix
      (Subtype.val : booleanFullSupport m → Finset (Fin m)) (booleanFullSupport m))⁻¹) =
      (S_cov.trace / N) * (3 + 2 * √2) ^ m) :=
  ⟨iSup_precisionResidual_dual hV hM_ne hM_cl hM_conv y,
    minimax_lintegral_risk_eq_trace A hV,
    misspecified_gls_mse_decomposition A hV hz b,
    ⟨norm_apply_sub_precisionShadow_le hV hM_ne hM_cl hM_conv L y,
      one_sub_le_measureReal_glsConfEllipsoid A hV hδ z⟩,
    optimalReplicationRisk_boolean m N S_cov⟩

/-- Concrete non-degenerate two-factor (`m = 2`) Boolean lattice sanity check verifying joint
inhabitation of all projection, full-rank confidence, and A-optimal replication hypotheses. -/
theorem booleanTwo_inference_decision_sanity :
    let K := booleanFullSupport 2
    let V : Matrix K K ℝ := 1
    let M : Set (EuclideanSpace ℝ K) := {y | ∀ i : K, 0 ≤ y.ofLp i}
    let A : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K :=
      (incidenceMatrix (Subtype.val : K → Finset (Fin 2)) K).toEuclideanLin
    V.PosDef ∧ M.Nonempty ∧ IsClosed M ∧ Convex ℝ M ∧
      Module.finrank ℝ (LinearMap.range A) = 4 ∧
      optimalReplicationRisk 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((incidenceMatrix (Subtype.val : K → Finset (Fin 2)) K)⁻¹) = (3 + 2 * √2) ^ 2 := by
  intro K V M A
  have hV : V.PosDef := Matrix.PosDef.one
  have hM_ne : M.Nonempty := ⟨0, fun _ ↦ le_rfl⟩
  have hM_cl : IsClosed M := by
    rw [show M = ⋂ i : K, {y : EuclideanSpace ℝ K | 0 ≤ y.ofLp i} by ext y; simp [M]]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : K ↦ ℝ))
  have hM_conv : Convex ℝ M := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hsurj : Function.Surjective A := fun y ↦ by
    let X := incidenceMatrix (Subtype.val : K → Finset (Fin 2)) K
    have hdet : IsUnit X.det := by rw [det_saturatedIncidence_aux K]; exact isUnit_one
    refine ⟨X⁻¹.toEuclideanLin y, PiLp.ext fun i ↦ ?_⟩
    change (X *ᵥ (X⁻¹ *ᵥ y.ofLp)) i = y.ofLp i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv X hdet, Matrix.one_mulVec]
  have hran : Module.finrank ℝ (LinearMap.range A) = 4 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace, Fintype.card_coe]
    change (booleanFullSupport 2).card = 4
    rw [booleanFullSupport_def]; decide
  have hrisk := optimalReplicationRisk_boolean 2 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_one, div_one, one_mul] at hrisk
  exact ⟨hV, hM_ne, hM_cl, hM_conv, hran, hrisk⟩

end Papers.arxiv_2607_07206
