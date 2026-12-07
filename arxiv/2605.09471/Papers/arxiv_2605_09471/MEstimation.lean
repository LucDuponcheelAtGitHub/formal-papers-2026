module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubgaussianTail
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Sub-Gaussian M-Estimation: Self-Bounding Norm Bounds, Counterexample, and Repaired Projected Tails

This module formalizes the M-estimation concentration theory accompanying the parametric setup in
`JMLR-sections/setup_v3.tex` and
`JMLR-supp/m-est.tex` (`arXiv:2605.09471v1`) under standard Lean
axioms:

1. **Regularity predicates**: `IsMEstimationScoreSubgaussian`,
   `IsStrongConvexHessian`, and `HasLipschitzHessian` on `EuclideanSpace ℝ (Fin d)`.
2. **Vector FTC and self-bounding norm bounds**: `grad_sub_eq_intervalIntegral_hess`,
   `mEstimator_self_bounding_norm_bound`, `mEstimator_norm_tail`, and `mEstimator_norm_tail_one`.
3. **Repaired 1D projected tail under Hessian concentration**: `strongConvexSymmCLMEquiv`,
   `mEstimator_hessian_linear_eq`, `mEstimator_proj_abs_le_of_hessian_conc`,
   `mEstimator_proj_tail_of_hessian_conc`, and `mEstimator_proj_tail_of_exact_hessian`.
4. **Counterexample to unconditioned 1D projected tail**:
   `m_estimation_projected_tail_counterexample` at `d = 256, n = 1, μ = 1, σS = 1, L_H = 1 / 32`.
5. **Positive Gaussian quadratic witness**: `quadraticGaussianMEstimator_subgaussian_tail` proving
   Eq. (2.1) with `Cτ = 1` and `τ = σS`.

## Main declarations

- `IsMEstimationScoreSubgaussian`, `IsStrongConvexHessian`, `HasLipschitzHessian`,
  `grad_sub_eq_intervalIntegral_hess`
- `mEstimator_self_bounding_norm_bound`, `mEstimator_norm_tail`, `mEstimator_norm_tail_one`,
  `strongConvexSymmCLMEquiv`
- `mEstimator_proj_abs_le_of_hessian_conc`, `mEstimator_proj_tail_of_hessian_conc`,
  `mEstimator_proj_tail_of_exact_hessian`
- `m_estimation_projected_tail_counterexample`, `quadraticGaussianMEstimator_subgaussian_tail`

## Source correspondence

- `setup_v3.tex` (`arXiv:2605.09471v1`): Eq. (2.1), Example 3
  -> `quadraticGaussianMEstimator_subgaussian_tail`.
- `m-est.tex` (`arXiv:2605.09471v1`): Assumption 24 ->
  `IsMEstimationScoreSubgaussian`, `IsStrongConvexHessian`, `HasLipschitzHessian`;
  Eq. (A.8) -> `mEstimator_self_bounding_norm_bound`, `mEstimator_norm_tail`,
  `mEstimator_norm_tail_one`; Theorem 25, Eq. (A.1) -> refuted by
  `m_estimation_projected_tail_counterexample`, repaired in `mEstimator_proj_tail_of_hessian_conc`.

## Formalization notes

In `JMLR-supp/m-est.tex` (`arXiv:2605.09471v1`),
Step 3 deduces `⟨v, θ̃ - θ*⟩ ≤ 2 μ |S_n(v)|` from `θ̃ - θ* = -Ĥ_n(θ̄)⁻¹ ∇L̂_n(θ*)` and
`‖Ĥ_n(θ̄)⁻¹‖_op ≤ 2μ`. Operator-norm bounds control `‖Ĥ_n(θ̄)⁻¹ ∇L̂_n(θ*)‖` rather than
individual coordinate projections when the random Hessian `Ĥ_n(θ̄)` aligns eigenvectors with
`∇L̂_n(θ*)`. `m_estimation_projected_tail_counterexample` exhibits a convex quadratic loss on
`EuclideanSpace ℝ (Fin 256)` with `n = 1, μ = 1, σ_S = 1, L_H = 1 / 32` satisfying every assumption
and `‖θ̃ - θ*‖ ≤ 1 / (2 μ L_H) = 16` deterministically, yet failing Eq. (A.1) at `t = 4`.
Valid substitutes are `mEstimator_norm_tail`, `mEstimator_norm_tail_one`, and
`mEstimator_proj_tail_of_hessian_conc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09471

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### 1. M-Estimation Regularity Predicates -/

section Assumptions

/-- Score sub-Gaussianity (Assumption 24 (1)): `0 < σS`, and for every unit vector
`v` (`‖v‖ = 1`), the directional score `z ↦ ⟪v, gradLoss θStar z⟫_ℝ` has a centered sub-Gaussian
MGF with variance proxy `σS ^ 2` under `P`. -/
@[expose] def IsMEstimationScoreSubgaussian {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (σS : ℝ) (P : Measure 𝒵) : Prop :=
  0 < σS ∧ ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
    HasSubgaussianMGF (fun z ↦ ⟪v, gradLoss θStar z⟫_ℝ) (NNReal.mk (σS ^ 2) (sq_nonneg σS)) P

/-- Definitional expansion of `IsMEstimationScoreSubgaussian`. -/
lemma isMEstimationScoreSubgaussian_def {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (σS : ℝ) (P : Measure 𝒵) :
    IsMEstimationScoreSubgaussian gradLoss θStar σS P = (0 < σS ∧ ∀ v, ‖v‖ = 1 →
      HasSubgaussianMGF (fun z ↦ ⟪v, gradLoss θStar z⟫_ℝ) (NNReal.mk (σS ^ 2) (sq_nonneg σS)) P) :=
  rfl

/-- Characterization of `IsMEstimationScoreSubgaussian`. -/
@[simp, grind =]
theorem isMEstimationScoreSubgaussian_iff {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (σS : ℝ) (P : Measure 𝒵) :
    IsMEstimationScoreSubgaussian gradLoss θStar σS P ↔ 0 < σS ∧ ∀ v, ‖v‖ = 1 →
      HasSubgaussianMGF (fun z ↦ ⟪v, gradLoss θStar z⟫_ℝ) (NNReal.mk (σS ^ 2) (sq_nonneg σS)) P :=
  Iff.rfl

/-- Positivity of the score sub-Gaussian scale `σS`. -/
theorem IsMEstimationScoreSubgaussian.pos_scale {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ} {P : Measure 𝒵}
    (h : IsMEstimationScoreSubgaussian gradLoss θStar σS P) : 0 < σS := h.1

/-- Extracting directional score sub-Gaussianity along a unit vector `v`. -/
theorem IsMEstimationScoreSubgaussian.hasSubgaussianMGF_inner {d : ℕ} {𝒵 : Type*}
    [MeasurableSpace 𝒵] {gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ} {P : Measure 𝒵}
    (h : IsMEstimationScoreSubgaussian gradLoss θStar σS P) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) : HasSubgaussianMGF (fun z ↦ ⟪v, gradLoss θStar z⟫_ℝ)
      (NNReal.mk (σS ^ 2) (sq_nonneg σS)) P := h.2 v hv

/-- Score sub-Gaussianity implies `gradLoss θStar` is a sub-Gaussian random vector with variance
proxy `σS ^ 2`. -/
theorem IsMEstimationScoreSubgaussian.isSubgaussianVec {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ} {P : Measure 𝒵} [IsZeroOrProbabilityMeasure P]
    (h : IsMEstimationScoreSubgaussian gradLoss θStar σS P) :
    IsSubgaussianVec (gradLoss θStar) (NNReal.mk (σS ^ 2) (sq_nonneg σS)) P := by
  rw [isSubgaussianVec_iff_forall_norm_le_one]; intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    simpa only [inner_zero_left] using (HasSubgaussianMGF.fun_zero (Ω := 𝒵) (μ := P)).mono zero_le
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let a : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    have ha : ‖a‖ = 1 := by
      dsimp only [a]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle : NNReal.mk (‖u‖ ^ 2) (sq_nonneg ‖u‖) * NNReal.mk (σS ^ 2) (sq_nonneg σS) ≤
        NNReal.mk (σS ^ 2) (sq_nonneg σS) := by
      change ‖u‖ ^ 2 * σS ^ 2 ≤ σS ^ 2
      have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      nlinarith [sq_nonneg σS]
    refine (((h.hasSubgaussianMGF_inner ha).const_mul ‖u‖).mono hle).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [a]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Score sub-Gaussianity forces centered directional scores under a probability measure `P`. -/
theorem IsMEstimationScoreSubgaussian.integral_inner_eq_zero {d : ℕ} {𝒵 : Type*}
    [MeasurableSpace 𝒵] {gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ} {P : Measure 𝒵} [IsProbabilityMeasure P]
    (h : IsMEstimationScoreSubgaussian gradLoss θStar σS P) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪v, gradLoss θStar z⟫_ℝ ∂P = 0 := (h.isSubgaussianVec v).integral_eq_zero

/-- Empirical average score `- n⁻¹ • ∑ i, gradLoss θStar (Z i ω)` projected onto `u` has
sub-Gaussian MGF with variance proxy `‖u‖ ^ 2 * σS ^ 2 / n` when `1 ≤ n`. -/
theorem IsMEstimationScoreSubgaussian.hasSubgaussianMGF_empScore_inner {d n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} {P : Measure 𝒵} [IsProbabilityMeasure P]
    {gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ}
    (hScore : IsMEstimationScoreSubgaussian gradLoss θStar σS P)
    (hMeas : Measurable (gradLoss θStar))
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasSubgaussianMGF (fun ω ↦ ⟪u, -(n : ℝ)⁻¹ • ∑ i : Fin n, gradLoss θStar (Z i ω)⟫_ℝ)
      (NNReal.mk (‖u‖ ^ 2 * σS ^ 2 / n) (by positivity)) μProb := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω ↦ ⟪u, gradLoss θStar (Z i ω)⟫_ℝ)
        (‖u‖₊ ^ 2 * NNReal.mk (σS ^ 2) (sq_nonneg σS)) μProb := fun i _ ↦
    HasSubgaussianMGF.of_map (Y := Z i) (X := fun z ↦ ⟪u, gradLoss θStar z⟫_ℝ)
      (hZ_law i).aemeasurable (by rw [(hZ_law i).map_eq]; exact hScore.isSubgaussianVec u)
  have hindep_u : iIndepFun (fun i ω ↦ ⟪u, gradLoss θStar (Z i ω)⟫_ℝ) μProb :=
    hZ_indep.comp (fun _ z ↦ ⟪u, gradLoss θStar z⟫_ℝ)
      fun _ ↦ (continuous_const.inner continuous_id).measurable.comp hMeas
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun hindep_u h1).const_mul (-(n : ℝ)⁻¹)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (hscaled.mono ?_).congr (ae_of_all _ fun ω ↦ ?_)
  · change (-(n : ℝ)⁻¹) ^ 2 * ↑(∑ _i : Fin n, ‖u‖₊ ^ 2 * NNReal.mk (σS ^ 2) (sq_nonneg σS)) ≤
        ‖u‖ ^ 2 * σS ^ 2 / n
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [hn_pos.ne'])
  · dsimp only; rw [neg_smul, inner_neg_right, real_inner_smul_right, inner_sum]; ring

/-- Empirical average score `- n⁻¹ • ∑ i, gradLoss θStar (Z i ω)` is a sub-Gaussian random vector
with variance proxy `σS ^ 2 / n` when `1 ≤ n`. -/
theorem IsMEstimationScoreSubgaussian.isSubgaussianVec_empScore {d n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} {P : Measure 𝒵} [IsProbabilityMeasure P]
    {gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ}
    (hScore : IsMEstimationScoreSubgaussian gradLoss θStar σS P)
    (hMeas : Measurable (gradLoss θStar))
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb) :
    IsSubgaussianVec (fun ω ↦ -(n : ℝ)⁻¹ • ∑ i : Fin n, gradLoss θStar (Z i ω))
      (NNReal.mk (σS ^ 2 / n) (by positivity)) μProb := fun u ↦ by
  have hproxy : ‖u‖₊ ^ 2 * NNReal.mk (σS ^ 2 / n) (by positivity) =
      NNReal.mk (‖u‖ ^ 2 * σS ^ 2 / n) (by positivity) := by
    apply NNReal.eq; simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, NNReal.coe_mk]; ring
  rw [hproxy]; exact hScore.hasSubgaussianMGF_empScore_inner hn hMeas hZ_indep hZ_law u

/-- Uniform strong convexity of the Hessian (Assumption 24 (2)): `0 < μ`, each
operator `hess θ z` is symmetric, and for every unit vector `v` (`‖v‖ = 1`), parameter `θ`,
and sample `z`, `μ⁻¹ ≤ ⟪v, hess θ z v⟫_ℝ`. -/
@[expose] def IsStrongConvexHessian {d : ℕ} {𝒵 : Type*} (μ : ℝ)
    (hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < μ ∧
    (∀ θ z, (hess θ z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) ∧
    ∀ v θ z, ‖v‖ = 1 → μ⁻¹ ≤ ⟪v, hess θ z v⟫_ℝ

/-- Definitional expansion of `IsStrongConvexHessian`. -/
lemma isStrongConvexHessian_def {d : ℕ} {𝒵 : Type*} (μ : ℝ)
    (hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsStrongConvexHessian μ hess = (0 < μ ∧
      (∀ θ z, (hess θ z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) ∧
      ∀ v θ z, ‖v‖ = 1 → μ⁻¹ ≤ ⟪v, hess θ z v⟫_ℝ) := rfl

/-- Characterization of `IsStrongConvexHessian`. -/
@[simp, grind =]
theorem isStrongConvexHessian_iff {d : ℕ} {𝒵 : Type*} (μ : ℝ)
    (hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsStrongConvexHessian μ hess ↔ 0 < μ ∧
      (∀ θ z, (hess θ z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) ∧
      ∀ v θ z, ‖v‖ = 1 → μ⁻¹ ≤ ⟪v, hess θ z v⟫_ℝ := Iff.rfl

/-- Scaling a unit-sphere strong convexity lower bound `μ⁻¹ ≤ ⟪v, H v⟫_ℝ` to all vectors `w`. -/
theorem inner_ge_inv_mul_norm_sq_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →L[ℝ] E) {μ : ℝ} (hunit : ∀ v : E, ‖v‖ = 1 → μ⁻¹ ≤ ⟪v, H v⟫_ℝ) (w : E) :
    μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, H w⟫_ℝ := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hv := hunit (‖w‖⁻¹ • w) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne'])
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hv
    calc μ⁻¹ * ‖w‖ ^ 2 ≤ (‖w‖⁻¹ * (‖w‖⁻¹ * ⟪w, H w⟫_ℝ)) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = ⟪w, H w⟫_ℝ := by field_simp [hpos.ne']

/-- Positivity of the curvature bound parameter `μ`. -/
theorem IsStrongConvexHessian.pos {d : ℕ} {𝒵 : Type*} {μ : ℝ}
    {hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : IsStrongConvexHessian μ hess) : 0 < μ := h.1

/-- Symmetry of each Hessian operator under `IsStrongConvexHessian`. -/
theorem IsStrongConvexHessian.isSymmetric {d : ℕ} {𝒵 : Type*} {μ : ℝ}
    {hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : IsStrongConvexHessian μ hess) (θ : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    (hess θ z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := h.2.1 θ z

/-- Quadratic strong convexity inequality `μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, hess θ z w⟫_ℝ` for all `w`. -/
theorem IsStrongConvexHessian.inner_ge {d : ℕ} {𝒵 : Type*} {μ : ℝ}
    {hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : IsStrongConvexHessian μ hess) (w θ : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, hess θ z w⟫_ℝ :=
  inner_ge_inv_mul_norm_sq_of_unit (hess θ z) (fun v hv ↦ h.2.2 v θ z hv) w

/-- Lipschitz Hessian regularity (Assumption 24 (3)): `0 ≤ L_H`, and `P`-almost
surely `θ ↦ hess θ z` is `L_H`-Lipschitz in operator norm. -/
@[expose] def HasLipschitzHessian {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (L_H : ℝ)
    (hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (P : Measure 𝒵) : Prop :=
  0 ≤ L_H ∧ ∀ᵐ z ∂P, ∀ θ θ' : EuclideanSpace ℝ (Fin d), ‖hess θ z - hess θ' z‖ ≤ L_H * ‖θ - θ'‖

/-- Definitional expansion of `HasLipschitzHessian`. -/
lemma hasLipschitzHessian_def {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (L_H : ℝ)
    (hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (P : Measure 𝒵) :
    HasLipschitzHessian L_H hess P =
      (0 ≤ L_H ∧ ∀ᵐ z ∂P, ∀ θ θ', ‖hess θ z - hess θ' z‖ ≤ L_H * ‖θ - θ'‖) := rfl

/-- Characterization of `HasLipschitzHessian`. -/
@[simp, grind =]
theorem hasLipschitzHessian_iff {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (L_H : ℝ)
    (hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (P : Measure 𝒵) :
    HasLipschitzHessian L_H hess P ↔
      0 ≤ L_H ∧ ∀ᵐ z ∂P, ∀ θ θ', ‖hess θ z - hess θ' z‖ ≤ L_H * ‖θ - θ'‖ := Iff.rfl

/-- Nonnegativity of the Hessian Lipschitz constant `L_H`. -/
theorem HasLipschitzHessian.nonneg {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] {L_H : ℝ}
    {hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {P : Measure 𝒵}
    (h : HasLipschitzHessian L_H hess P) : 0 ≤ L_H := h.1

/-- Constructor for `HasLipschitzHessian` from a pointwise-everywhere Lipschitz bound. -/
theorem HasLipschitzHessian.of_forall {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] {L_H : ℝ}
    {hess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {P : Measure 𝒵} (hL : 0 ≤ L_H)
    (h : ∀ θ θ' : EuclideanSpace ℝ (Fin d), ∀ z : 𝒵, ‖hess θ z - hess θ' z‖ ≤ L_H * ‖θ - θ'‖) :
    HasLipschitzHessian L_H hess P := ⟨hL, ae_of_all P fun z θ θ' ↦ h θ θ' z⟩

end Assumptions

/-! ### 2. Vector Fundamental Theorem of Calculus and Self-Bounding Norm Bounds -/

section SelfBoundingNorm

/-- **Vector Fundamental Theorem of Calculus along a segment**: if
`s ↦ fGrad (θStar + s • (θHat - θStar))` has derivative
`s ↦ hess (θStar + s • (θHat - θStar)) (θHat - θStar)` on `[0, 1]` and `s ↦ hess (θStar + s •
(θHat - θStar))` is continuous on `[0, 1]`, then
`fGrad θHat - fGrad θStar = ∫ s in (0 : ℝ)..1, hess (θStar + s • (θHat - θStar)) (θHat - θStar)`. -/
theorem grad_sub_eq_intervalIntegral_hess {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (fGrad : E → E) (hess : E → (E →L[ℝ] E)) (θStar θHat : E)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
        (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s)
    (hcont : ContinuousOn (fun s : ℝ ↦ hess (θStar + s • (θHat - θStar))) (Set.Icc 0 1)) :
    fGrad θHat - fGrad θStar =
      ∫ s in (0 : ℝ)..1, hess (θStar + s • (θHat - θStar)) (θHat - θStar) := by
  have hderiv' : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
        (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s := by
    rw [Set.uIcc_of_le zero_le_one]; exact hderiv
  have hint := (hcont.clm_apply (continuousOn_const (c := θHat - θStar))).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint).symm

/-- Operator-integral form of `grad_sub_eq_intervalIntegral_hess`, identifying
`(∫ s in (0 : ℝ)..1, hess (θStar + s • (θHat - θStar))) (θHat - θStar)` with
`fGrad θHat - fGrad θStar`. -/
theorem intervalIntegral_hess_apply_eq_grad_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (fGrad : E → E) (hess : E → (E →L[ℝ] E)) (θStar θHat : E)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
      (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s)
    (hcont : ContinuousOn (fun s : ℝ ↦ hess (θStar + s • (θHat - θStar))) (Set.Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, hess (θStar + s • (θHat - θStar))) (θHat - θStar) =
      fGrad θHat - fGrad θStar := by
  rw [ContinuousLinearMap.intervalIntegral_apply
    (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  exact (grad_sub_eq_intervalIntegral_hess fGrad hess θStar θHat hderiv hcont).symm

private lemma continuousOn_segment_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {hess : E → F} {L_H : ℝ} (hL : 0 ≤ L_H)
    (hLip : ∀ θ θ' : E, ‖hess θ - hess θ'‖ ≤ L_H * ‖θ - θ'‖) (θStar Δ : E) :
    ContinuousOn (fun s : ℝ ↦ hess (θStar + s • Δ)) (Set.Icc 0 1) :=
  ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_H) fun x y ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L_H hL] using hLip x y).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn

private lemma norm_integral_hess_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hess : E → (E →L[ℝ] E)) (θStar Δ : E) {L_H : ℝ} (hL : 0 ≤ L_H)
    (hLip : ∀ θ θ' : E, ‖hess θ - hess θ'‖ ≤ L_H * ‖θ - θ'‖) :
    ‖(∫ s in (0 : ℝ)..1, hess (θStar + s • Δ)) - hess θStar‖ ≤ L_H * ‖Δ‖ := by
  have hint := (continuousOn_segment_of_lipschitz hL hLip θStar Δ).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hdiff : (∫ s in (0 : ℝ)..1, hess (θStar + s • Δ)) - hess θStar =
      ∫ s in (0 : ℝ)..1, (hess (θStar + s • Δ) - hess θStar) := by
    conv_lhs => rhs; rw [show hess θStar = ∫ _s in (0 : ℝ)..1, hess θStar by simp]
    exact (intervalIntegral.integral_sub hint intervalIntegrable_const).symm
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ L_H * ‖Δ‖) zero_le_one
    (ae_of_all _ fun s hs ↦ ?_) intervalIntegrable_const).trans_eq (by simp)
  calc ‖hess (θStar + s • Δ) - hess θStar‖
      ≤ L_H * ‖(θStar + s • Δ) - θStar‖ := hLip _ θStar
    _ = L_H * (|s| * ‖Δ‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    _ ≤ L_H * (1 * ‖Δ‖) := by
        have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1.le]; exact hs.2
        gcongr
    _ = L_H * ‖Δ‖ := by rw [one_mul]

private lemma norm_sub_le_two_mul_of_hess_approx {d : ℕ}
    {HBar HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Δ gStar : EuclideanSpace ℝ (Fin d)} {μ δ : ℝ} (hμ : 0 < μ) (hHBar : HBar Δ = -gStar)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (hApprox : ‖HBar - HStar‖ ≤ δ) (hSmall : 2 * μ * δ ≤ 1) :
    ‖Δ‖ ≤ 2 * μ * ‖gStar‖ := by
  by_cases hΔ : Δ = 0
  · rw [hΔ, norm_zero]; positivity
  · have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
    have hδ : δ ≤ (2 * μ)⁻¹ := by rw [← one_div, le_div_iff₀ (by positivity : 0 < 2 * μ)]; linarith
    have hcs : |⟪Δ, (HBar - HStar) Δ⟫_ℝ| ≤ ‖HBar - HStar‖ * ‖Δ‖ ^ 2 := calc
      |⟪Δ, (HBar - HStar) Δ⟫_ℝ| ≤ ‖Δ‖ * ‖(HBar - HStar) Δ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ‖ * (‖HBar - HStar‖ * ‖Δ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖HBar - HStar‖ * ‖Δ‖ ^ 2 := by ring
    have hquad_err : -δ * ‖Δ‖ ^ 2 ≤ ⟪Δ, (HBar - HStar) Δ⟫_ℝ := by
      nlinarith [(abs_le.mp hcs).1, sq_nonneg ‖Δ‖]
    have hsplit : ⟪Δ, HBar Δ⟫_ℝ = ⟪Δ, HStar Δ⟫_ℝ + ⟪Δ, (HBar - HStar) Δ⟫_ℝ := by
      rw [sub_apply, inner_sub_right]; ring
    have hmu2 : μ⁻¹ - (2 * μ)⁻¹ = (2 * μ)⁻¹ := by field_simp [hμ.ne']; ring
    have hquad : (2 * μ)⁻¹ * ‖Δ‖ ^ 2 ≤ ⟪Δ, HBar Δ⟫_ℝ := by
      rw [hsplit]; nlinarith [hCurv Δ, hquad_err, hmu2, sq_nonneg ‖Δ‖]
    have hrhs : ⟪Δ, HBar Δ⟫_ℝ ≤ ‖Δ‖ * ‖gStar‖ := by
      rw [hHBar, inner_neg_right]; exact (neg_le_abs _).trans (abs_real_inner_le_norm Δ gStar)
    have hmul_le : (2 * μ)⁻¹ * ‖Δ‖ ≤ ‖gStar‖ := le_of_mul_le_mul_right (by nlinarith) hΔ_pos
    calc ‖Δ‖ = 2 * μ * ((2 * μ)⁻¹ * ‖Δ‖) := by field_simp [hμ.ne']
      _ ≤ 2 * μ * ‖gStar‖ := mul_le_mul_of_nonneg_left hmul_le (by positivity)

/-- **Self-bounding deterministic norm bound (division-free form, valid for `0 ≤ L_H`)**:
when `fGrad θHat = 0`, `2 * μ * L_H * ‖θHat - θStar‖ ≤ 1`, strong convexity
`μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, hess θStar w⟫_ℝ` holds at `θStar`, and `hess` is `L_H`-Lipschitz, one has
`‖θHat - θStar‖ ≤ 2 * μ * ‖fGrad θStar‖`. -/
theorem mEstimator_self_bounding_norm_bound_of_mul_le {d : ℕ}
    (fGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hess : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θStar θHat : EuclideanSpace ℝ (Fin d)) {μ L_H : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L_H)
    (hGrad : fGrad θHat = 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
      (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, hess θStar w⟫_ℝ)
    (hLip : ∀ θ θ' : EuclideanSpace ℝ (Fin d), ‖hess θ - hess θ'‖ ≤ L_H * ‖θ - θ'‖)
    (hBall : 2 * μ * L_H * ‖θHat - θStar‖ ≤ 1) :
    ‖θHat - θStar‖ ≤ 2 * μ * ‖fGrad θStar‖ := by
  have heq := intervalIntegral_hess_apply_eq_grad_sub fGrad hess θStar θHat hderiv
    (continuousOn_segment_of_lipschitz hL hLip θStar (θHat - θStar))
  rw [hGrad, zero_sub] at heq
  exact norm_sub_le_two_mul_of_hess_approx hμ heq hCurv
    (norm_integral_hess_sub_le hess θStar (θHat - θStar) hL hLip) (by linarith)

/-- **Self-bounding deterministic norm bound**: when `fGrad θHat = 0`,
`‖θHat - θStar‖ ≤ 1 / (2 * μ * L_H)`, strong convexity `μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, hess θStar w⟫_ℝ`
holds at `θStar`, and `hess` is `L_H`-Lipschitz (`0 < L_H`), one has
`‖θHat - θStar‖ ≤ 2 * μ * ‖fGrad θStar‖`. -/
theorem mEstimator_self_bounding_norm_bound {d : ℕ}
    (fGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hess : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θStar θHat : EuclideanSpace ℝ (Fin d)) {μ L_H : ℝ} (hμ : 0 < μ) (hL : 0 < L_H)
    (hGrad : fGrad θHat = 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
        (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, hess θStar w⟫_ℝ)
    (hLip : ∀ θ θ' : EuclideanSpace ℝ (Fin d), ‖hess θ - hess θ'‖ ≤ L_H * ‖θ - θ'‖)
    (hBall : ‖θHat - θStar‖ ≤ 1 / (2 * μ * L_H)) :
    ‖θHat - θStar‖ ≤ 2 * μ * ‖fGrad θStar‖ :=
  mEstimator_self_bounding_norm_bound_of_mul_le fGrad hess θStar θHat hμ hL.le
    hGrad hderiv hCurv hLip ((le_div_iff₀' (by positivity : 0 < 2 * μ * L_H)).mp hBall)

private lemma ae_empHess_lipschitz {d n : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} {P : Measure 𝒵}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {L_H : ℝ} (hLip : HasLipschitzHessian L_H ℓhess P)
    {Z : Fin n → Ω → 𝒵} (hZ_law : ∀ i, HasLaw (Z i) P μProb) :
    ∀ᵐ ω ∂μProb, ∀ i : Fin n, ∀ θ θ' : EuclideanSpace ℝ (Fin d),
      ‖ℓhess θ (Z i ω) - ℓhess θ' (Z i ω)‖ ≤ L_H * ‖θ - θ'‖ :=
  ae_all_iff.mpr fun i ↦ ae_of_ae_map (hZ_law i).aemeasurable
    (by rw [(hZ_law i).map_eq]; exact hLip.2)

private lemma empHess_lipschitz_of_forall {d n : ℕ} (hn : 1 ≤ n) {𝒵 : Type*}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {L_H : ℝ} (z : Fin n → 𝒵)
    (hz : ∀ i : Fin n, ∀ θ θ' : EuclideanSpace ℝ (Fin d),
      ‖ℓhess θ (z i) - ℓhess θ' (z i)‖ ≤ L_H * ‖θ - θ'‖) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ (z i) -
        (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ' (z i)‖ ≤ L_H * ‖θ - θ'‖ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiff : (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ (z i) - (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ' (z i) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (ℓhess θ (z i) - ℓhess θ' (z i)) := by
    ext v; simp [Finset.sum_sub_distrib, smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (ℓhess θ (z i) - ℓhess θ' (z i))‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ℓhess θ (z i) - ℓhess θ' (z i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L_H * ‖θ - θ'‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hz i θ θ') (by positivity)
    _ = L_H * ‖θ - θ'‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma empHess_strongConvex {d n : ℕ} (hn : 1 ≤ n) {𝒵 : Type*}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} (hConvex : IsStrongConvexHessian μ ℓhess) (z : Fin n → 𝒵)
    (θ w : EuclideanSpace ℝ (Fin d)) :
    μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, ((n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ (z i)) w⟫_ℝ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [smul_apply, sum_apply, real_inner_smul_right, inner_sum]
  calc μ⁻¹ * ‖w‖ ^ 2 = (n : ℝ)⁻¹ * ∑ _i : Fin n, (μ⁻¹ * ‖w‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪w, ℓhess θ (z i) w⟫_ℝ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hConvex.inner_ge w θ (z i))
          (by positivity)

private lemma empScore_directional_tail {d n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {P : Measure 𝒵} [IsProbabilityMeasure P]
    {ℓgrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS : ℝ}
    (hScore : IsMEstimationScoreSubgaussian ℓgrad θStar σS P) (hMeas : Measurable (ℓgrad θStar))
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    (a : EuclideanSpace ℝ (Fin d)) (ha : ‖a‖ = 1) {s : ℝ} (hs : 0 < s) :
    μProb.real {ω | s < ⟪a, -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ} ≤
      (1 : ℝ) * Real.exp (-s ^ 2 / (2 * (σS / √n) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ_pos : 0 < σS := hScore.pos_scale
  have hmgf : HasSubgaussianMGF (fun ω ↦ ⟪a, -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ)
      (NNReal.mk (σS ^ 2 / n) (by positivity)) μProb :=
    (hScore.hasSubgaussianMGF_empScore_inner hn hMeas hZ_indep hZ_law a).mono
      (by change ‖a‖ ^ 2 * σS ^ 2 / n ≤ σS ^ 2 / n; rw [ha]; norm_num)
  have hc_pos : (0 : ℝ≥0) < NNReal.mk (σS ^ 2 / n) (by positivity) := by
    change (0 : ℝ) < σS ^ 2 / n; positivity
  have hsub_lt : {ω | s < ⟪a, -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ} ⊆
      {ω | s ≤ ⟪a, -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ} :=
    fun _ hω ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hω).le
  refine (measureReal_mono hsub_lt (measure_ne_top μProb _)).trans
    ((hmgf.measure_ge_le_of_pos hc_pos hs.le).trans_eq ?_)
  rw [one_mul, div_pow, Real.sq_sqrt hn_pos.le]; rfl

private lemma measureReal_inter_le_of_ae_conull {Ω : Type*} [MeasurableSpace Ω]
    {μProb : Measure Ω} [IsFiniteMeasure μProb] (G B E T : Set Ω) {b : ℝ}
    (hae : ∀ᵐ ω ∂μProb, ω ∈ B) (hsub : G ∩ E ⊆ T ∪ Bᶜ) (hT : μProb.real T ≤ b) :
    μProb.real (G ∩ E) ≤ b ∧ μProb.real E ≤ b + μProb.real Gᶜ := by
  have hB_compl : μProb.real Bᶜ = 0 := by
    rw [measureReal_def, show μProb Bᶜ = 0 from ae_iff.mp hae, ENNReal.toReal_zero]
  have hG_bound : μProb.real (G ∩ E) ≤ b := (measureReal_mono hsub (measure_ne_top μProb _)).trans
    ((measureReal_union_le _ _).trans (by rw [hB_compl, add_zero]; exact hT))
  have hfull_sub : E ⊆ (G ∩ E) ∪ Gᶜ := fun ω hω ↦ by
    by_cases hG : ω ∈ G
    · exact Or.inl ⟨hG, hω⟩
    · exact Or.inr hG
  exact ⟨hG_bound, (measureReal_mono hfull_sub (measure_ne_top μProb _)).trans
    ((measureReal_union_le _ _).trans (by linarith))⟩

private lemma norm_gt_subset_empScore_gt {d n : ℕ} (hn : 1 ≤ n) {Ω 𝒵 : Type*}
    {ℓgrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {μ L_H : ℝ} (hConvex : IsStrongConvexHessian μ ℓhess)
    (hL : 0 ≤ L_H) {Z : Fin n → Ω → 𝒵} {θHat : Ω → EuclideanSpace ℝ (Fin d)} (G : Set Ω)
    (hOpt : ∀ ω ∈ G, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θHat ω) (Z i ω) = 0)
    (hderiv : ∀ ω ∈ G, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θStar + t • (θHat ω - θStar)) (Z i ω))
      (((n : ℝ)⁻¹ • ∑ i : Fin n,
        ℓhess (θStar + s • (θHat ω - θStar)) (Z i ω)) (θHat ω - θStar)) s)
    (hBall : ∀ ω ∈ G, 2 * μ * L_H * ‖θHat ω - θStar‖ ≤ 1) (t : ℝ) :
    G ∩ {ω | t < ‖θHat ω - θStar‖} ⊆
      {ω | t / (2 * μ) < ‖-(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)‖} ∪
      {ω | ∀ i : Fin n, ∀ θ θ', ‖ℓhess θ (Z i ω) - ℓhess θ' (Z i ω)‖ ≤ L_H * ‖θ - θ'‖}ᶜ :=
  fun ω hω ↦ by
    by_cases hB : ∀ i : Fin n, ∀ θ θ', ‖ℓhess θ (Z i ω) - ℓhess θ' (Z i ω)‖ ≤ L_H * ‖θ - θ'‖
    · left; have hμ_pos := hConvex.pos
      have hnorm_le := mEstimator_self_bounding_norm_bound_of_mul_le
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θ (Z i ω))
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ (Z i ω))
        θStar (θHat ω) hμ_pos hL (hOpt ω hω.1) (hderiv ω hω.1)
        (fun w ↦ empHess_strongConvex hn hConvex (fun i ↦ Z i ω) θStar w)
        (empHess_lipschitz_of_forall hn (fun i ↦ Z i ω) hB) (hBall ω hω.1)
      rw [show ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)‖ =
          ‖-(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)‖ by simp [neg_smul]] at hnorm_le
      exact (div_lt_iff₀' (by positivity : 0 < 2 * μ)).mpr (hω.2.trans_le hnorm_le)
    · exact Or.inr hB

/-- **Euclidean norm tail bound (`d ≥ 1`)**: under score sub-Gaussianity, strong convexity, and
`L_H`-Lipschitz Hessian, on an event `G` where `θHat` is stationary and satisfies
`2 * μ * L_H * ‖θHat ω - θStar‖ ≤ 1`, for every `0 < ε < 1` and `t > 0`,
`μProb.real (G ∩ {ω | t < ‖θHat ω - θStar‖}) ≤ (1 + 2 / ε) ^ d * exp (-(1 - ε) ^ 2 * n * t ^ 2 /
(2 * (4 * μ ^ 2 * σS ^ 2)))`. -/
theorem mEstimator_norm_tail {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {P : Measure 𝒵} [IsProbabilityMeasure P]
    {ℓgrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {σS μ L_H : ℝ}
    (hScore : IsMEstimationScoreSubgaussian ℓgrad θStar σS P)
    (hConvex : IsStrongConvexHessian μ ℓhess) (hLip : HasLipschitzHessian L_H ℓhess P)
    (hMeas : Measurable (ℓgrad θStar))
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} (G : Set Ω)
    (hOpt : ∀ ω ∈ G, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θHat ω) (Z i ω) = 0)
    (hderiv : ∀ ω ∈ G, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θStar + t • (θHat ω - θStar)) (Z i ω))
      (((n : ℝ)⁻¹ • ∑ i : Fin n,
        ℓhess (θStar + s • (θHat ω - θStar)) (Z i ω)) (θHat ω - θStar)) s)
    (hBall : ∀ ω ∈ G, 2 * μ * L_H * ‖θHat ω - θStar‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℝ} (ht : 0 < t) :
    μProb.real (G ∩ {ω | t < ‖θHat ω - θStar‖}) ≤
      (1 + 2 / ε) ^ d * Real.exp (-(1 - ε) ^ 2 * n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2))) ∧
    μProb.real {ω | t < ‖θHat ω - θStar‖} ≤
      (1 + 2 / ε) ^ d * Real.exp (-(1 - ε) ^ 2 * n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2))) +
        μProb.real Gᶜ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ_pos := hScore.pos_scale; have hμ_pos := hConvex.pos
  have htail_Sn := measureReal_norm_gt_le_euclideanSpace (d := d) hd (μ := μProb)
    (Z := fun ω ↦ -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)) (C := 1) (σ := σS / √n)
    zero_lt_one (fun a ha s hs ↦ empScore_directional_tail hn hScore hMeas hZ_indep hZ_law a ha hs)
    hε0 hε1 (div_pos ht (by positivity : 0 < 2 * μ))
  have hexp_eq : -(1 - ε) ^ 2 * (t / (2 * μ)) ^ 2 / (2 * (σS / √n) ^ 2) =
      -(1 - ε) ^ 2 * n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2)) := by
    rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hμ_pos.ne', hσ_pos.ne', hn_pos.ne']; ring
  rw [one_mul, hexp_eq] at htail_Sn
  exact measureReal_inter_le_of_ae_conull G _ _ _ (ae_empHess_lipschitz hLip hZ_law)
    (norm_gt_subset_empScore_gt hn hConvex hLip.nonneg G hOpt hderiv hBall t) htail_Sn

/-- **One-dimensional sharp Euclidean norm tail bound (`d = 1`)**: under score sub-Gaussianity,
strong convexity, and `L_H`-Lipschitz Hessian, on an event `G` where `θHat` is stationary and
satisfies `2 * μ * L_H * ‖θHat ω - θStar‖ ≤ 1`, for every `t > 0`,
`μProb.real (G ∩ {ω | t < ‖θHat ω - θStar‖}) ≤
  2 * exp (-n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2)))`. -/
theorem mEstimator_norm_tail_one {n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {P : Measure 𝒵} [IsProbabilityMeasure P]
    {ℓgrad : EuclideanSpace ℝ (Fin 1) → 𝒵 → EuclideanSpace ℝ (Fin 1)}
    {ℓhess : EuclideanSpace ℝ (Fin 1) → 𝒵 →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    {θStar : EuclideanSpace ℝ (Fin 1)} {σS μ L_H : ℝ}
    (hScore : IsMEstimationScoreSubgaussian ℓgrad θStar σS P)
    (hConvex : IsStrongConvexHessian μ ℓhess) (hLip : HasLipschitzHessian L_H ℓhess P)
    (hMeas : Measurable (ℓgrad θStar))
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    {θHat : Ω → EuclideanSpace ℝ (Fin 1)} (G : Set Ω)
    (hOpt : ∀ ω ∈ G, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θHat ω) (Z i ω) = 0)
    (hderiv : ∀ ω ∈ G, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θStar + t • (θHat ω - θStar)) (Z i ω))
      (((n : ℝ)⁻¹ • ∑ i : Fin n,
        ℓhess (θStar + s • (θHat ω - θStar)) (Z i ω)) (θHat ω - θStar)) s)
    (hBall : ∀ ω ∈ G, 2 * μ * L_H * ‖θHat ω - θStar‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    μProb.real (G ∩ {ω | t < ‖θHat ω - θStar‖}) ≤
      2 * Real.exp (-n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2))) ∧
    μProb.real {ω | t < ‖θHat ω - θStar‖} ≤
      2 * Real.exp (-n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2))) + μProb.real Gᶜ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ_pos := hScore.pos_scale; have hμ_pos := hConvex.pos
  have htail_Sn := measureReal_norm_gt_le_euclideanSpace_one (μ := μProb)
    (Z := fun ω ↦ -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)) (C := 1) (σ := σS / √n)
    (fun a ha s hs ↦ empScore_directional_tail hn hScore hMeas hZ_indep hZ_law a ha hs)
    (div_pos ht (by positivity : 0 < 2 * μ))
  have hexp_eq : -(t / (2 * μ)) ^ 2 / (2 * (σS / √n) ^ 2) =
      -n * t ^ 2 / (2 * (4 * μ ^ 2 * σS ^ 2)) := by
    rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hμ_pos.ne', hσ_pos.ne', hn_pos.ne']; ring
  rw [mul_one, hexp_eq] at htail_Sn
  exact measureReal_inter_le_of_ae_conull G _ _ _ (ae_empHess_lipschitz hLip hZ_law)
    (norm_gt_subset_empScore_gt hn hConvex hLip.nonneg G hOpt hderiv hBall t) htail_Sn

end SelfBoundingNorm

/-! ### 3. Repaired 1D Projected Tail Under Hessian Concentration -/

section RepairedProjectedTail

private lemma norm_le_mul_of_strongConvex {d : ℕ}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ‖w‖ ≤ μ * ‖HStar w‖ := by
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; exact mul_nonneg hμ.le (norm_nonneg _)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hcs : μ⁻¹ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖HStar w‖ :=
      (hCurv w).trans ((le_abs_self _).trans (abs_real_inner_le_norm w (HStar w)))
    have hmul : μ⁻¹ * ‖w‖ ≤ ‖HStar w‖ := le_of_mul_le_mul_right (by nlinarith) hw_pos
    calc ‖w‖ = μ * (μ⁻¹ * ‖w‖) := by field_simp [hμ.ne']
      _ ≤ μ * ‖HStar w‖ := mul_le_mul_of_nonneg_left hmul hμ.le

/-- Continuous linear equivalence inverting a strongly convex operator `HStar` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def strongConvexSymmCLMEquiv {d : ℕ}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let hinj : Function.Injective (HStar : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x y hxy ↦ by
      have h0 : HStar (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
      have hle := norm_le_mul_of_strongConvex HStar hμ hCurv (x - y)
      rw [h0, norm_zero, mul_zero] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  e.toContinuousLinearEquivOfBounds ‖HStar‖ μ (fun x ↦ HStar.le_opNorm x) fun y ↦ by
    simpa [show HStar (e.symm y) = y from e.apply_symm_apply y] using
      norm_le_mul_of_strongConvex HStar hμ hCurv (e.symm y)

/-- Evaluation of `strongConvexSymmCLMEquiv` agrees with `HStar`. -/
@[simp, grind =]
theorem strongConvexSymmCLMEquiv_apply {d : ℕ}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    strongConvexSymmCLMEquiv HStar hμ hCurv x = HStar x := rfl

/-- Operator-norm bound `‖(strongConvexSymmCLMEquiv HStar hμ hCurv).symm‖ ≤ μ`. -/
theorem norm_strongConvexSymmCLMEquiv_symm_le {d : ℕ}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ) :
    ‖((strongConvexSymmCLMEquiv HStar hμ hCurv).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ μ := by
  let e := strongConvexSymmCLMEquiv HStar hμ hCurv
  refine ContinuousLinearMap.opNorm_le_bound _ hμ.le fun y ↦ ?_
  simpa [show HStar (e.symm y) = y from e.apply_symm_apply y] using
    norm_le_mul_of_strongConvex HStar hμ hCurv (e.symm y)

/-- Symmetry of `(strongConvexSymmCLMEquiv HStar hμ hCurv).symm` when `HStar` is symmetric. -/
theorem isSymmetric_strongConvexSymmCLMEquiv_symm {d : ℕ}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (hSymm : (HStar : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    ((strongConvexSymmCLMEquiv HStar hμ hCurv).symm :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun x y ↦ by
  let e := strongConvexSymmCLMEquiv HStar hμ hCurv
  calc ⟪e.symm x, y⟫_ℝ = ⟪e.symm x, HStar (e.symm y)⟫_ℝ := by
        rw [show HStar (e.symm y) = y from e.apply_symm_apply y]
    _ = ⟪HStar (e.symm x), e.symm y⟫_ℝ := (hSymm (e.symm x) (e.symm y)).symm
    _ = ⟪x, e.symm y⟫_ℝ := by rw [show HStar (e.symm x) = x from e.apply_symm_apply x]

private lemma norm_symm_unit_le {d : ℕ}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ‖(strongConvexSymmCLMEquiv HStar hμ hCurv).symm v‖ ≤ μ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (strongConvexSymmCLMEquiv HStar hμ hCurv).symm
  calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ μ * 1 := mul_le_mul (norm_strongConvexSymmCLMEquiv_symm_le HStar hμ hCurv) hv.le
        (norm_nonneg _) hμ.le
    _ = μ := mul_one μ

/-- **Linearized Hessian identity**: when `fGrad θHat = 0` and
`HBar := ∫ s in (0 : ℝ)..1, hess (θStar + s • (θHat - θStar))` satisfies the segment FTC,
`HStar (θHat - θStar) = -fGrad θStar - (HBar - HStar) (θHat - θStar)`. -/
theorem mEstimator_hessian_linear_eq {d : ℕ}
    (fGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hess : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θStar θHat : EuclideanSpace ℝ (Fin d)) (hGrad : fGrad θHat = 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
      (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s)
    (hcont : ContinuousOn (fun s : ℝ ↦ hess (θStar + s • (θHat - θStar))) (Set.Icc 0 1)) :
    HStar (θHat - θStar) = -fGrad θStar -
      ((∫ s in (0 : ℝ)..1, hess (θStar + s • (θHat - θStar))) - HStar) (θHat - θStar) := by
  have hHBar := intervalIntegral_hess_apply_eq_grad_sub fGrad hess θStar θHat hderiv hcont
  rw [hGrad, zero_sub] at hHBar; rw [sub_apply, hHBar]; abel

/-- **Deterministic 1D projection bound under Hessian concentration**:
on the good event where `‖hess θStar - HStar‖ ≤ ε_H`, `‖θHat - θStar‖ ≤ r`, and
`μ * (ε_H + L_H * r) ≤ 1 / 2`, every unit direction `v` satisfies
`|⟪v, θHat - θStar⟫_ℝ| ≤ |⟪(strongConvexSymmCLMEquiv HStar hμ hCurv).symm v, fGrad θStar⟫_ℝ| +
2 * μ ^ 2 * (ε_H + L_H * r) * ‖fGrad θStar‖`. -/
theorem mEstimator_proj_abs_le_of_hessian_conc {d : ℕ}
    (fGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hess : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θStar θHat : EuclideanSpace ℝ (Fin d)) {μ L_H ε_H r : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L_H) (hεH : 0 ≤ ε_H) (hr : 0 ≤ r)
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (hSymm : (HStar : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    (hGrad : fGrad θHat = 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ fGrad (θStar + t • (θHat - θStar)))
      (hess (θStar + s • (θHat - θStar)) (θHat - θStar)) s)
    (hLip : ∀ θ θ' : EuclideanSpace ℝ (Fin d), ‖hess θ - hess θ'‖ ≤ L_H * ‖θ - θ'‖)
    (hH_conc : ‖hess θStar - HStar‖ ≤ ε_H) (hR : ‖θHat - θStar‖ ≤ r)
    (hSmall : μ * (ε_H + L_H * r) ≤ 1 / 2) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    |⟪v, θHat - θStar⟫_ℝ| ≤
      |⟪(strongConvexSymmCLMEquiv HStar hμ hCurv).symm v, fGrad θStar⟫_ℝ| +
        2 * μ ^ 2 * (ε_H + L_H * r) * ‖fGrad θStar‖ := by
  let Δ := θHat - θStar
  let HBar := ∫ s in (0 : ℝ)..1, hess (θStar + s • Δ)
  let e := strongConvexSymmCLMEquiv HStar hμ hCurv
  have hcont := continuousOn_segment_of_lipschitz hL hLip θStar Δ
  have hHBar_sub : ‖HBar - HStar‖ ≤ ε_H + L_H * r := by
    have h1 := (norm_integral_hess_sub_le hess θStar Δ hL hLip).trans
      (mul_le_mul_of_nonneg_left hR hL)
    calc ‖HBar - HStar‖ = ‖(HBar - hess θStar) + (hess θStar - HStar)‖ := by congr 1; abel
      _ ≤ ‖HBar - hess θStar‖ + ‖hess θStar - HStar‖ := norm_add_le _ _
      _ ≤ ε_H + L_H * r := by linarith
  have hHBar_eq : HBar Δ = -fGrad θStar := by
    have heq := intervalIntegral_hess_apply_eq_grad_sub fGrad hess θStar θHat hderiv hcont
    rwa [hGrad, zero_sub] at heq
  have hΔ_norm : ‖Δ‖ ≤ 2 * μ * ‖fGrad θStar‖ :=
    norm_sub_le_two_mul_of_hess_approx hμ hHBar_eq hCurv hHBar_sub (by linarith)
  have hinv_eq : Δ = e.symm (-fGrad θStar - (HBar - HStar) Δ) := by
    conv_lhs => rw [← e.symm_apply_apply Δ]
    exact congrArg e.symm
      (mEstimator_hessian_linear_eq fGrad hess HStar θStar θHat hGrad hderiv hcont)
  have hse : ∀ y, ⟪v, e.symm y⟫_ℝ = ⟪e.symm v, y⟫_ℝ := fun y ↦
    (isSymmetric_strongConvexSymmCLMEquiv_symm HStar hμ hCurv hSymm v y).symm
  have hinner_eq : ⟪v, Δ⟫_ℝ = -⟪e.symm v, fGrad θStar⟫_ℝ - ⟪e.symm v, (HBar - HStar) Δ⟫_ℝ := calc
    ⟪v, Δ⟫_ℝ = ⟪v, e.symm (-fGrad θStar - (HBar - HStar) Δ)⟫_ℝ := congrArg (⟪v, ·⟫_ℝ) hinv_eq
    _ = -⟪v, e.symm (fGrad θStar)⟫_ℝ - ⟪v, e.symm ((HBar - HStar) Δ)⟫_ℝ := by
        rw [map_sub, map_neg, inner_sub_right, inner_neg_right]
    _ = -⟪e.symm v, fGrad θStar⟫_ℝ - ⟪e.symm v, (HBar - HStar) Δ⟫_ℝ := by rw [hse, hse]
  have hrem_le : |⟪e.symm v, (HBar - HStar) Δ⟫_ℝ| ≤
      2 * μ ^ 2 * (ε_H + L_H * r) * ‖fGrad θStar‖ := calc
    |⟪e.symm v, (HBar - HStar) Δ⟫_ℝ| ≤ ‖e.symm v‖ * ‖(HBar - HStar) Δ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖e.symm v‖ * (‖HBar - HStar‖ * ‖Δ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ μ * ((ε_H + L_H * r) * (2 * μ * ‖fGrad θStar‖)) :=
        mul_le_mul (norm_symm_unit_le HStar hμ hCurv hv)
          (mul_le_mul hHBar_sub hΔ_norm (norm_nonneg _) (add_nonneg hεH (mul_nonneg hL hr)))
          (by positivity) hμ.le
    _ = 2 * μ ^ 2 * (ε_H + L_H * r) * ‖fGrad θStar‖ := by ring
  rw [hinner_eq]
  calc |-⟪e.symm v, fGrad θStar⟫_ℝ - ⟪e.symm v, (HBar - HStar) Δ⟫_ℝ|
      ≤ |-⟪e.symm v, fGrad θStar⟫_ℝ| + |⟪e.symm v, (HBar - HStar) Δ⟫_ℝ| := abs_sub _ _
    _ = |⟪e.symm v, fGrad θStar⟫_ℝ| + |⟪e.symm v, (HBar - HStar) Δ⟫_ℝ| := by rw [abs_neg]
    _ ≤ |⟪e.symm v, fGrad θStar⟫_ℝ| + 2 * μ ^ 2 * (ε_H + L_H * r) * ‖fGrad θStar‖ := by gcongr

private lemma empScore_inv_proj_tail {d n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} {P : Measure 𝒵} [IsProbabilityMeasure P]
    {ℓgrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {θStar : EuclideanSpace ℝ (Fin d)} {σS μ : ℝ} (hμ : 0 < μ)
    (hScore : IsMEstimationScoreSubgaussian ℓgrad θStar σS P) (hMeas : Measurable (ℓgrad θStar))
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    μProb.real {ω | s ≤ |⟪(strongConvexSymmCLMEquiv HStar hμ hCurv).symm v,
        -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ|} ≤
      2 * Real.exp (-n * s ^ 2 / (2 * μ ^ 2 * σS ^ 2)) := by
  let e := strongConvexSymmCLMEquiv HStar hμ hCurv
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ_pos : 0 < σS := hScore.pos_scale
  have hmgf := hScore.hasSubgaussianMGF_empScore_inner hn hMeas hZ_indep hZ_law (e.symm v)
  have hle_proxy : NNReal.mk (‖e.symm v‖ ^ 2 * σS ^ 2 / n) (by positivity) ≤
      NNReal.mk (μ ^ 2 * σS ^ 2 / n) (by positivity) := by
    change ‖e.symm v‖ ^ 2 * σS ^ 2 / n ≤ μ ^ 2 * σS ^ 2 / n
    have hsq : ‖e.symm v‖ ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_symm_unit_le HStar hμ hCurv hv) 2
    gcongr
  have hc_pos : (0 : ℝ≥0) < NNReal.mk (μ ^ 2 * σS ^ 2 / n) (by positivity) := by
    change (0 : ℝ) < μ ^ 2 * σS ^ 2 / n; positivity
  refine ((hmgf.mono hle_proxy).measure_abs_ge_le hc_pos hs).trans_eq ?_
  congr 2; change -s ^ 2 / (2 * (μ ^ 2 * σS ^ 2 / n)) = -n * s ^ 2 / (2 * μ ^ 2 * σS ^ 2)
  field_simp [hμ.ne', hσ_pos.ne', hn_pos.ne']

/-- **Repaired 1D projected tail under Hessian concentration**:
under score sub-Gaussianity, `L_H`-Lipschitz Hessian, and a symmetric strongly convex population
Hessian `HStar`, on an event `G` where `θHat` is stationary, `‖Ĥ(θStar) - HStar‖ ≤ ε_H`, and
`‖θHat - θStar‖ ≤ r` with `μ * (ε_H + L_H * r) ≤ 1 / 2` and `0 < ε_H + L_H * r`, for any unit
vector `v`, `0 < η < 1`, and `t > 0`,
`μProb.real (G ∩ {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ}) ≤
  2 * exp (-n * (1 - η)^2 * t^2 / (2 * μ^2 * σS^2)) +
  5^d * exp (-n * η^2 * t^2 / (32 * μ^4 * (ε_H + L_H * r)^2 * σS^2))`. -/
theorem mEstimator_proj_tail_of_hessian_conc {d n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {P : Measure 𝒵} [IsProbabilityMeasure P]
    {ℓgrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {θStar : EuclideanSpace ℝ (Fin d)} {σS μ L_H ε_H r : ℝ}
    (hμ : 0 < μ) (hεH : 0 ≤ ε_H) (hr : 0 ≤ r) (hPos : 0 < ε_H + L_H * r)
    (hScore : IsMEstimationScoreSubgaussian ℓgrad θStar σS P)
    (hLip : HasLipschitzHessian L_H ℓhess P) (hMeas : Measurable (ℓgrad θStar))
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (hSymm : (HStar : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} (G : Set Ω)
    (hOpt : ∀ ω ∈ G, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θHat ω) (Z i ω) = 0)
    (hderiv : ∀ ω ∈ G, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θStar + t • (θHat ω - θStar)) (Z i ω))
      (((n : ℝ)⁻¹ • ∑ i : Fin n,
        ℓhess (θStar + s • (θHat ω - θStar)) (Z i ω)) (θHat ω - θStar)) s)
    (hH_conc : ∀ ω ∈ G, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θStar (Z i ω) - HStar‖ ≤ ε_H)
    (hR : ∀ ω ∈ G, ‖θHat ω - θStar‖ ≤ r) (hSmall : μ * (ε_H + L_H * r) ≤ 1 / 2)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (ht : 0 < t) :
    μProb.real (G ∩ {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ}) ≤
      2 * Real.exp (-n * (1 - η) ^ 2 * t ^ 2 / (2 * μ ^ 2 * σS ^ 2)) +
        5 ^ d * Real.exp (-n * η ^ 2 * t ^ 2 / (32 * μ ^ 4 * (ε_H + L_H * r) ^ 2 * σS ^ 2)) ∧
    μProb.real {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ} ≤
      2 * Real.exp (-n * (1 - η) ^ 2 * t ^ 2 / (2 * μ ^ 2 * σS ^ 2)) +
        5 ^ d * Real.exp (-n * η ^ 2 * t ^ 2 / (32 * μ ^ 4 * (ε_H + L_H * r) ^ 2 * σS ^ 2)) +
        μProb.real Gᶜ := by
  let S_n : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)
  let e := strongConvexSymmCLMEquiv HStar hμ hCurv
  let δ_H : ℝ := 2 * μ ^ 2 * (ε_H + L_H * r)
  have hδH_pos : 0 < δ_H := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ_pos : 0 < σS := hScore.pos_scale
  let B_lip : Set Ω := {ω | ∀ i : Fin n, ∀ θ θ' : EuclideanSpace ℝ (Fin d),
    ‖ℓhess θ (Z i ω) - ℓhess θ' (Z i ω)‖ ≤ L_H * ‖θ - θ'‖}
  have hsub_ev : G ∩ {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ} ⊆
      ({ω | (1 - η) * t ≤ |⟪e.symm v, S_n ω⟫_ℝ|} ∪ {ω | η * t / δ_H ≤ ‖S_n ω‖}) ∪ B_lipᶜ := by
    intro ω hω; by_cases hB : ω ∈ B_lip
    · left
      have hproj := mEstimator_proj_abs_le_of_hessian_conc
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θ (Z i ω))
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ (Z i ω))
        HStar θStar (θHat ω) hμ hLip.nonneg hεH hr hCurv hSymm
        (hOpt ω hω.1) (hderiv ω hω.1) (empHess_lipschitz_of_forall hn (fun i ↦ Z i ω) hB)
        (hH_conc ω hω.1) (hR ω hω.1) hSmall hv
      rw [show |⟪e.symm v, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ| =
          |⟪e.symm v, S_n ω⟫_ℝ| by dsimp only [S_n]; rw [neg_smul, inner_neg_right, abs_neg],
        show ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)‖ = ‖S_n ω‖ by simp [S_n, neg_smul]]
        at hproj
      have hle_sum : t ≤ |⟪e.symm v, S_n ω⟫_ℝ| + δ_H * ‖S_n ω‖ :=
        hω.2.trans ((le_abs_self _).trans hproj)
      by_cases h1 : (1 - η) * t ≤ |⟪e.symm v, S_n ω⟫_ℝ|
      · exact Or.inl h1
      · exact Or.inr ((div_le_iff₀' hδH_pos).mpr (by linarith))
    · exact Or.inr hB
  have hmain_tail : μProb.real {ω | (1 - η) * t ≤ |⟪e.symm v, S_n ω⟫_ℝ|} ≤
      2 * Real.exp (-n * (1 - η) ^ 2 * t ^ 2 / (2 * μ ^ 2 * σS ^ 2)) :=
    (empScore_inv_proj_tail hn HStar hμ hScore hMeas hCurv hZ_indep hZ_law hv
      (mul_nonneg (sub_nonneg.mpr hη1.le) ht.le)).trans_eq (by rw [mul_pow, ← mul_assoc])
  have hres_tail : μProb.real {ω | η * t / δ_H ≤ ‖S_n ω‖} ≤
      5 ^ d * Real.exp (-n * η ^ 2 * t ^ 2 / (32 * μ ^ 4 * (ε_H + L_H * r) ^ 2 * σS ^ 2)) := by
    have hc_pos : (0 : ℝ≥0) < NNReal.mk (σS ^ 2 / n) (by positivity) := by
      change (0 : ℝ) < σS ^ 2 / n; positivity
    refine ((hScore.isSubgaussianVec_empScore hn hMeas hZ_indep hZ_law
      |>.measure_norm_ge_le_five_pow_mul_exp hc_pos
        (div_nonneg (mul_nonneg hη0.le ht.le) hδH_pos.le))).trans_eq ?_
    congr 2; change -(η * t / δ_H) ^ 2 / (8 * (σS ^ 2 / n)) =
      -n * η ^ 2 * t ^ 2 / (32 * μ ^ 4 * (ε_H + L_H * r) ^ 2 * σS ^ 2)
    dsimp only [δ_H]; field_simp [hμ.ne', hσ_pos.ne', hn_pos.ne', hPos.ne']; ring
  exact measureReal_inter_le_of_ae_conull G B_lip _ _ (ae_empHess_lipschitz hLip hZ_law) hsub_ev
    ((measureReal_union_le _ _).trans (add_le_add hmain_tail hres_tail))

/-- **Repaired 1D projected tail under exact Hessian matching (`ε_H = 0, L_H = 0`)**:
when the empirical Hessian equals `HStar` at `θStar` and is constant (`L_H = 0`), the residual
term vanishes and `μProb.real (G ∩ {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ}) ≤ 2 * exp (-n * t^2 /
(2 * μ^2 * σS^2))`. -/
theorem mEstimator_proj_tail_of_exact_hessian {d n : ℕ} (hn : 1 ≤ n)
    {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {P : Measure 𝒵} [IsProbabilityMeasure P]
    {ℓgrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ℓhess : EuclideanSpace ℝ (Fin d) → 𝒵 →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (HStar : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {θStar : EuclideanSpace ℝ (Fin d)} {σS μ : ℝ} (hμ : 0 < μ)
    (hScore : IsMEstimationScoreSubgaussian ℓgrad θStar σS P)
    (hLip : HasLipschitzHessian 0 ℓhess P) (hMeas : Measurable (ℓgrad θStar))
    (hCurv : ∀ w : EuclideanSpace ℝ (Fin d), μ⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, HStar w⟫_ℝ)
    (hSymm : (HStar : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {Z : Fin n → Ω → 𝒵} (hZ_indep : iIndepFun Z μProb) (hZ_law : ∀ i, HasLaw (Z i) P μProb)
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} (G : Set Ω)
    (hOpt : ∀ ω ∈ G, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θHat ω) (Z i ω) = 0)
    (hderiv : ∀ ω ∈ G, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad (θStar + t • (θHat ω - θStar)) (Z i ω))
      (((n : ℝ)⁻¹ • ∑ i : Fin n,
        ℓhess (θStar + s • (θHat ω - θStar)) (Z i ω)) (θHat ω - θStar)) s)
    (hH_eq : ∀ ω ∈ G, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θStar (Z i ω) = HStar)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    μProb.real (G ∩ {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ}) ≤
      2 * Real.exp (-n * t ^ 2 / (2 * μ ^ 2 * σS ^ 2)) ∧
    μProb.real {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ} ≤
      2 * Real.exp (-n * t ^ 2 / (2 * μ ^ 2 * σS ^ 2)) + μProb.real Gᶜ := by
  let S_n : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -(n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)
  let e := strongConvexSymmCLMEquiv HStar hμ hCurv
  let B_lip : Set Ω := {ω | ∀ i : Fin n, ∀ θ θ' : EuclideanSpace ℝ (Fin d),
    ‖ℓhess θ (Z i ω) - ℓhess θ' (Z i ω)‖ ≤ 0 * ‖θ - θ'‖}
  have hsub_ev : G ∩ {ω | t ≤ ⟪v, θHat ω - θStar⟫_ℝ} ⊆
      {ω | t ≤ |⟪e.symm v, S_n ω⟫_ℝ|} ∪ B_lipᶜ := fun ω hω ↦ by
    by_cases hB : ω ∈ B_lip
    · left; have hproj := mEstimator_proj_abs_le_of_hessian_conc
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θ (Z i ω))
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓhess θ (Z i ω))
        HStar θStar (θHat ω) hμ le_rfl le_rfl (norm_nonneg _) hCurv hSymm
        (hOpt ω hω.1) (hderiv ω hω.1) (empHess_lipschitz_of_forall hn (fun i ↦ Z i ω) hB)
        (by rw [hH_eq ω hω.1, sub_self, norm_zero]) le_rfl (by ring_nf; norm_num) hv
      rw [show |⟪e.symm v, (n : ℝ)⁻¹ • ∑ i : Fin n, ℓgrad θStar (Z i ω)⟫_ℝ| =
          |⟪e.symm v, S_n ω⟫_ℝ| by dsimp only [S_n]; rw [neg_smul, inner_neg_right, abs_neg]]
        at hproj
      simp only [zero_mul, add_zero, mul_zero] at hproj
      exact hω.2.trans ((le_abs_self _).trans hproj)
    · exact Or.inr hB
  exact measureReal_inter_le_of_ae_conull G B_lip _ _ (ae_empHess_lipschitz hLip hZ_law) hsub_ev
    (empScore_inv_proj_tail hn HStar hμ hScore hMeas hCurv hZ_indep hZ_law hv ht.le)

end RepairedProjectedTail

/-! ### 4. Counterexample to Unconditioned 1D Projected Tail -/

section Counterexample

private lemma hasGradientAt_symm_quad_sub_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hSymm : (T : E →ₗ[ℝ] E).IsSymmetric) (g θ : E) :
    HasGradientAt (fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ - ⟪g, x⟫_ℝ) (T θ - g) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : E ↦ ((1 / 2 : ℝ) * ⟪θ + h, T (θ + h)⟫_ℝ - ⟪g, θ + h⟫_ℝ) -
      ((1 / 2 : ℝ) * ⟪θ, T θ⟫_ℝ - ⟪g, θ⟫_ℝ) - (InnerProductSpace.toDual ℝ E (T θ - g)) h) =
      fun h ↦ (1 / 2 : ℝ) * ⟪h, T h⟫_ℝ := by
    ext h; have h1 : ⟪T θ, h⟫_ℝ = ⟪θ, T h⟫_ℝ := hSymm θ h
    have h2 : ⟪h, T θ⟫_ℝ = ⟪θ, T h⟫_ℝ := by rw [real_inner_comm, h1]
    simp only [map_add, inner_add_left, inner_add_right, InnerProductSpace.toDual_apply_apply,
      inner_sub_left]; linarith
  rw [hrem, Asymptotics.isLittleO_iff]; intro c hc
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds 0 (div_pos hc (by positivity : 0 < ‖T‖ + 1))) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < c / (‖T‖ + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_le : (‖T‖ + 1) * ‖h‖ ≤ c := (mul_le_mul_of_nonneg_left hh_lt.le (by positivity)).trans_eq
    (mul_div_cancel₀ c (by positivity : 0 < ‖T‖ + 1).ne')
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |⟪h, T h⟫_ℝ| ≤ (1 / 2 : ℝ) * (‖h‖ * (‖T‖ * ‖h‖)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm h (T h)).trans
          (mul_le_mul_of_nonneg_left (T.le_opNorm h) (norm_nonneg h))) (by norm_num)
    _ = ((1 / 2 : ℝ) * ‖T‖) * ‖h‖ ^ 2 := by ring
    _ ≤ (‖T‖ + 1) * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg T]) (sq_nonneg ‖h‖)
    _ = ((‖T‖ + 1) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_le (norm_nonneg h)

private lemma contDiff_two_symm_quad_sub_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hSymm : (T : E →ₗ[ℝ] E).IsSymmetric) (g : E) :
    ContDiff ℝ 2 (fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ - ⟪g, x⟫_ℝ) := by
  let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ - ⟪g, x⟫_ℝ
  have hgrad := hasGradientAt_symm_quad_sub_linear T hSymm g
  have hfderiv : fderiv ℝ f = fun x ↦ InnerProductSpace.toDual ℝ E (T x - g) := by
    ext x v; exact congrArg (fun L ↦ L v) (hasGradientAt_iff_hasFDerivAt.mp (hgrad x)).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨fun x ↦ (hgrad x).differentiableAt, by simp,
    hfderiv ▸ (InnerProductSpace.toDual ℝ E).contDiff.comp (T.contDiff.sub contDiff_const)⟩

private lemma convexOn_symm_posSemidef_quad_sub_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E)
    (hSymm : (T : E →ₗ[ℝ] E).IsSymmetric) (hPos : ∀ w : E, 0 ≤ ⟪w, T w⟫_ℝ) (g : E) :
    ConvexOn ℝ Set.univ (fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ - ⟪g, x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsym : ⟪x, T y⟫_ℝ = ⟪y, T x⟫_ℝ := (hSymm x y).symm.trans (real_inner_comm _ _)
  have hexp : ⟪a • x + b • y, T (a • x + b • y)⟫_ℝ =
      a ^ 2 * ⟪x, T x⟫_ℝ + 2 * a * b * ⟪x, T y⟫_ℝ + b ^ 2 * ⟪y, T y⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym]; ring
  have hdiff : ⟪x - y, T (x - y)⟫_ℝ = ⟪x, T x⟫_ℝ - 2 * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring
  have hnonneg : 0 ≤ a * b * ⟪x - y, T (x - y)⟫_ℝ := mul_nonneg (mul_nonneg ha hb) (hPos (x - y))
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]; rw [hexp]
  have halg : a * ((1 / 2 : ℝ) * ⟪x, T x⟫_ℝ - ⟪g, x⟫_ℝ) +
      b * ((1 / 2 : ℝ) * ⟪y, T y⟫_ℝ - ⟪g, y⟫_ℝ) -
      ((1 / 2 : ℝ) * (a ^ 2 * ⟪x, T x⟫_ℝ + 2 * a * b * ⟪x, T y⟫_ℝ + b ^ 2 * ⟪y, T y⟫_ℝ) -
        (a * ⟪g, x⟫_ℝ + b * ⟪g, y⟫_ℝ)) = (1 / 2 : ℝ) * (a * b * ⟪x - y, T (x - y)⟫_ℝ) := by
    rw [hdiff, show b = 1 - a by linarith]; ring
  linarith

private lemma counterexample_rPerp_u_norm (ω : Fin 256 → Bool) :
    let g := rademacherEuclideanVec (Fin 256) ω
    let e₀ : EuclideanSpace ℝ (Fin 256) := EuclideanSpace.single 0 1
    let rPerp := g - ⟪e₀, g⟫_ℝ • e₀
    ⟪e₀, rPerp⟫_ℝ = 0 ∧ ‖rPerp‖ = √255 ∧ ‖(1 / √2) • e₀ + (1 / √(2 * 255)) • rPerp‖ = 1 := by
  intro g e₀ rPerp
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have horth : ⟪e₀, rPerp⟫_ℝ = 0 := by
    dsimp only [rPerp]; rw [inner_sub_right, real_inner_smul_right, he₀, mul_one, sub_self]
  have hsq : ‖rPerp‖ ^ 2 = 255 := by
    have hpyth : ‖g‖ ^ 2 = ‖⟪e₀, g⟫_ℝ • e₀‖ ^ 2 + ‖rPerp‖ ^ 2 := by
      conv_lhs => rw [show g = ⟪e₀, g⟫_ℝ • e₀ + rPerp by simp [rPerp]]
      rw [norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero, add_zero]
    have hg_sq : ‖g‖ ^ 2 = 256 := by rw [norm_rademacherEuclideanVec, Fintype.card_fin]; norm_num
    have h0_sq : ‖⟪e₀, g⟫_ℝ • e₀‖ ^ 2 = 1 := by
      have hg0 : |g 0| = 1 := by rw [rademacherEuclideanVec_apply]; cases ω 0 <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one,
        show ⟪e₀, g⟫_ℝ = g 0 by simp [e₀, EuclideanSpace.inner_single_left],
        sq_abs, ← sq_abs (g 0), hg0, one_pow]
    linarith
  have hrnorm : ‖rPerp‖ = √255 := by rw [← Real.sqrt_sq (norm_nonneg rPerp), hsq]
  have hu_sq : ‖(1 / √2) • e₀ + (1 / √(2 * 255)) • rPerp‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show ‖e₀‖ = 1 by simp [e₀], hrnorm, mul_one, mul_pow, div_pow, div_pow, one_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring
  exact ⟨horth, hrnorm, by rw [← Real.sqrt_sq (norm_nonneg _), hu_sq, Real.sqrt_one]⟩

private lemma counterexample_A_props (ω : Fin 256 → Bool) :
    let g := rademacherEuclideanVec (Fin 256) ω
    let e₀ : EuclideanSpace ℝ (Fin 256) := EuclideanSpace.single 0 1
    let rPerp := g - ⟪e₀, g⟫_ℝ • e₀
    let u := (1 / √2) • e₀ + (1 / √(2 * 255)) • rPerp
    let A : Matrix (Fin 256) (Fin 256) ℝ :=
      (2 : ℝ) • (1 : Matrix (Fin 256) (Fin 256) ℝ) - Matrix.vecMulVec u.ofLp u.ofLp
    let B : Matrix (Fin 256) (Fin 256) ℝ :=
      (1 / 2 : ℝ) • (1 : Matrix (Fin 256) (Fin 256) ℝ) +
        (1 / 2 : ℝ) • Matrix.vecMulVec u.ofLp u.ofLp
    (∀ θ : EuclideanSpace ℝ (Fin 256), A.toEuclideanLin θ = (2 : ℝ) • θ - ⟪u, θ⟫_ℝ • u) ∧
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ (Fin 256) →ₗ[ℝ] EuclideanSpace ℝ (Fin 256)).IsSymmetric ∧
    (∀ v : EuclideanSpace ℝ (Fin 256), ‖v‖ = 1 →
      (1 : ℝ)⁻¹ ≤ ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v⟫_ℝ) ∧
    A * B = 1 ∧ A⁻¹ = B := by
  intro g e₀ rPerp u A B
  have hu : ‖u‖ = 1 := (counterexample_rPerp_u_norm ω).2.2
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have h := (EuclideanSpace.inner_eq_star_dotProduct u u).symm
    rwa [star_trivial, real_inner_self_eq_norm_sq, hu, one_pow] at h
  have hlin : ∀ θ : EuclideanSpace ℝ (Fin 256),
      A.toEuclideanLin θ = (2 : ℝ) • θ - ⟪u, θ⟫_ℝ • u := fun θ ↦ by
    apply WithLp.ofLp_injective 2; dsimp only [A]
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, WithLp.ofLp_sub, WithLp.ofLp_smul]
    congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct u θ, star_trivial, dotProduct_comm]
  have hsymm : (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ (Fin 256) →ₗ[ℝ] EuclideanSpace ℝ (Fin 256)).IsSymmetric := fun x y ↦ by
    change ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ
    rw [hlin, hlin, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm x u, real_inner_comm y u]; ring
  have hcurv : ∀ v : EuclideanSpace ℝ (Fin 256), ‖v‖ = 1 →
      (1 : ℝ)⁻¹ ≤ ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v⟫_ℝ := fun v hv ↦ by
    rw [Matrix.toEuclideanCLM_apply, hlin, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, real_inner_comm u v]
    have hcs : |⟪u, v⟫_ℝ| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
    norm_num; nlinarith [(abs_le.mp hcs).1, (abs_le.mp hcs).2]
  have hmul : A * B = 1 := by
    dsimp only [A, B]; simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec, hu_dot, one_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  exact ⟨hlin, hsymm, hcurv, hmul, Matrix.inv_eq_right_inv hmul⟩

/-- **Counterexample (Theorem 25 without Hessian concentration)**:
at `d = 256`, `n = 1`, `μ = 1`, `σS = 1`, `L_H = 1 / 32` (`τ ^ 2 = 4 * μ ^ 2 * σS ^ 2 = 4`)
on `Ω := Fin 256 → Bool` with `P := rademacherProductMeasure (Fin 256)`, the convex quadratic
loss `ℓ θ ω := (1 / 2) * ⟪θ, (A ω).toEuclideanLin θ⟫_ℝ - ⟪g ω, θ⟫_ℝ` satisfies every hypothesis
of Assumption 24, has `θStar = 0` minimizing `L θ := ∫ ω, ℓ θ ω ∂P`, has
`θHat ω := (A ω)⁻¹.toEuclideanLin (g ω) = (1 / 2) • g ω + ((1 / 2) * ⟪u ω, g ω⟫_ℝ) • u ω`
globally minimizing `ℓ · ω` with `‖θHat ω - 0‖ ≤ 16 = 1 / (2 * μ * L_H)` for all `ω`, yet
`P.real {ω | 4 ≤ ⟪e₀, θHat ω - 0⟫_ℝ} ≥ 1 / 2 > 2 * exp (-1 * 4 ^ 2 / (2 * (4 * 1 ^ 2 * 1 ^ 2)))`. -/
theorem m_estimation_projected_tail_counterexample :
    let P := rademacherProductMeasure (Fin 256)
    let g := rademacherEuclideanVec (Fin 256)
    let e₀ : EuclideanSpace ℝ (Fin 256) := EuclideanSpace.single 0 1
    let rPerp := fun ω : Fin 256 → Bool ↦ g ω - ⟪e₀, g ω⟫_ℝ • e₀
    let u := fun ω : Fin 256 → Bool ↦ (1 / √2) • e₀ + (1 / √(2 * 255)) • rPerp ω
    let A := fun ω : Fin 256 → Bool ↦
      (2 : ℝ) • (1 : Matrix (Fin 256) (Fin 256) ℝ) - Matrix.vecMulVec (u ω).ofLp (u ω).ofLp
    let ℓ := fun (θ : EuclideanSpace ℝ (Fin 256)) (ω : Fin 256 → Bool) ↦
      (1 / 2 : ℝ) * ⟪θ, (A ω).toEuclideanLin θ⟫_ℝ - ⟪g ω, θ⟫_ℝ
    let gradLoss := fun (θ : EuclideanSpace ℝ (Fin 256)) (ω : Fin 256 → Bool) ↦
      (A ω).toEuclideanLin θ - g ω
    let hess := fun (_ : EuclideanSpace ℝ (Fin 256)) (ω : Fin 256 → Bool) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A ω)
    let θStar : EuclideanSpace ℝ (Fin 256) := 0
    let θHat := fun ω : Fin 256 → Bool ↦ (A ω)⁻¹.toEuclideanLin (g ω)
    (‖e₀‖ = 1) ∧ (∀ ω, ‖g ω‖ = 16 ∧ ‖rPerp ω‖ = √255 ∧ ‖u ω‖ = 1) ∧
    (∀ ω, ContDiff ℝ 2 (fun θ ↦ ℓ θ ω) ∧ ConvexOn ℝ Set.univ (fun θ ↦ ℓ θ ω) ∧
      (∀ θ, gradient (fun θ' ↦ ℓ θ' ω) θ = gradLoss θ ω) ∧
      (∀ θ, fderiv ℝ (fun θ' ↦ gradLoss θ' ω) θ = hess θ ω)) ∧
    IsMEstimationScoreSubgaussian gradLoss θStar 1 P ∧
    IsStrongConvexHessian 1 hess ∧ HasLipschitzHessian (1 / 32) hess P ∧
    (∀ θ, ∫ ω, ℓ θStar ω ∂P ≤ ∫ ω, ℓ θ ω ∂P) ∧
    (∀ ω, θHat ω = (1 / 2 : ℝ) • g ω + ((1 / 2 : ℝ) * ⟪u ω, g ω⟫_ℝ) • u ω ∧
      gradLoss (θHat ω) ω = 0 ∧ ∀ θ, ℓ (θHat ω) ω ≤ ℓ θ ω) ∧
    (∀ ω, ‖θHat ω - θStar‖ ≤ 16 ∧ (16 : ℝ) = 1 / (2 * 1 * (1 / 32))) ∧
    (1 / 2 : ℝ) ≤ P.real {ω | (4 : ℝ) ≤ ⟪e₀, θHat ω - θStar⟫_ℝ} ∧
    2 * Real.exp (-1 * (4 : ℝ) ^ 2 / (2 * (4 * 1 ^ 2 * 1 ^ 2))) <
      P.real {ω | (4 : ℝ) ≤ ⟪e₀, θHat ω - θStar⟫_ℝ} := by
  intro P g e₀ rPerp u A ℓ gradLoss hess θStar θHat
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgeom : ∀ ω, ‖g ω‖ = 16 ∧ ‖rPerp ω‖ = √255 ∧ ‖u ω‖ = 1 := fun ω ↦
    ⟨by dsimp only [g]; rw [norm_rademacherEuclideanVec, Fintype.card_fin,
          show ((256 : ℕ) : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      (counterexample_rPerp_u_norm ω).2⟩
  have hcalc : ∀ ω, ContDiff ℝ 2 (fun θ ↦ ℓ θ ω) ∧ ConvexOn ℝ Set.univ (fun θ ↦ ℓ θ ω) ∧
      (∀ θ, gradient (fun θ' ↦ ℓ θ' ω) θ = gradLoss θ ω) ∧
      (∀ θ, fderiv ℝ (fun θ' ↦ gradLoss θ' ω) θ = hess θ ω) := fun ω ↦ by
    obtain ⟨_, hsymm, hcurv, _, _⟩ := counterexample_A_props ω
    have hpos : ∀ w, 0 ≤ ⟪w, (hess 0 ω) w⟫_ℝ := fun w ↦
      le_trans (by positivity) (inner_ge_inv_mul_norm_sq_of_unit (hess 0 ω) hcurv w)
    exact ⟨contDiff_two_symm_quad_sub_linear (hess 0 ω) hsymm (g ω),
      convexOn_symm_posSemidef_quad_sub_linear (hess 0 ω) hsymm hpos (g ω),
      fun θ ↦ (hasGradientAt_symm_quad_sub_linear (hess 0 ω) hsymm (g ω) θ).gradient,
      fun θ ↦ ((hess 0 ω).hasFDerivAt.sub_const (g ω)).fderiv⟩
  have hScore : IsMEstimationScoreSubgaussian gradLoss θStar 1 P := by
    refine ⟨zero_lt_one, fun v hv ↦ ?_⟩
    have hneg_sub := (isSubgaussianVec_rademacherEuclideanVec (Fin 256)).neg v
    have hproxy : ‖v‖₊ ^ 2 * (1 : ℝ≥0) = NNReal.mk (1 ^ 2) (sq_nonneg 1) := by
      apply NNReal.eq; simp [hv]
    rw [hproxy] at hneg_sub
    exact hneg_sub.congr (ae_of_all _ fun ω ↦ by simp [gradLoss, θStar, g])
  have hConvex : IsStrongConvexHessian 1 hess :=
    ⟨zero_lt_one, fun _ ω ↦ (counterexample_A_props ω).2.1,
      fun v _ ω hv ↦ (counterexample_A_props ω).2.2.1 v hv⟩
  have hLip : HasLipschitzHessian (1 / 32) hess P :=
    HasLipschitzHessian.of_forall (by norm_num) fun _ _ _ ↦ by simp [hess]
  have hPop : ∀ θ, ∫ ω, ℓ θStar ω ∂P ≤ ∫ ω, ℓ θ ω ∂P := fun θ ↦ by
    have hmean_g : ∫ ω, ⟪g ω, θ⟫_ℝ ∂P = 0 := by
      simpa only [real_inner_comm] using
        (isSubgaussianVec_rademacherEuclideanVec (Fin 256) θ).integral_eq_zero
    have hquad_nn : ∀ ω, 0 ≤ (1 / 2 : ℝ) * ⟪θ, (A ω).toEuclideanLin θ⟫_ℝ := fun ω ↦
      mul_nonneg (by norm_num) (le_trans (by positivity)
        (inner_ge_inv_mul_norm_sq_of_unit (hess 0 ω) (counterexample_A_props ω).2.2.1 θ))
    rw [show ∫ ω, ℓ θStar ω ∂P = 0 by simp [ℓ, θStar]]; dsimp only [ℓ]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hmean_g, sub_zero]
    exact integral_nonneg hquad_nn
  have hEst : ∀ ω, θHat ω = (1 / 2 : ℝ) • g ω + ((1 / 2 : ℝ) * ⟪u ω, g ω⟫_ℝ) • u ω ∧
      gradLoss (θHat ω) ω = 0 ∧ ∀ θ, ℓ (θHat ω) ω ≤ ℓ θ ω := fun ω ↦ by
    have hlin : ∀ θ, (A ω).toEuclideanLin θ = (2 : ℝ) • θ - ⟪u ω, θ⟫_ℝ • u ω :=
      (counterexample_A_props ω).1
    have hsymm : (hess 0 ω : EuclideanSpace ℝ (Fin 256) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 256)).IsSymmetric := (counterexample_A_props ω).2.1
    have hcurv := (counterexample_A_props ω).2.2.1
    have hinv : (A ω)⁻¹ = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • Matrix.vecMulVec (u ω).ofLp (u ω).ofLp :=
      (counterexample_A_props ω).2.2.2.2
    have hform : θHat ω = (1 / 2 : ℝ) • g ω + ((1 / 2 : ℝ) * ⟪u ω, g ω⟫_ℝ) • u ω := by
      dsimp only [θHat]; rw [hinv]; apply WithLp.ofLp_injective 2
      simp only [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, WithLp.ofLp_add, WithLp.ofLp_smul, smul_smul]
      congr 3
      rw [EuclideanSpace.inner_eq_star_dotProduct (u ω) (g ω), star_trivial, dotProduct_comm]
    have hgrad0 : gradLoss (θHat ω) ω = 0 := by
      dsimp only [gradLoss]; rw [hform, hlin]
      have hinner_u : ⟪u ω, (1 / 2 : ℝ) • g ω + ((1 / 2 : ℝ) * ⟪u ω, g ω⟫_ℝ) • u ω⟫_ℝ =
          ⟪u ω, g ω⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, (hgeom ω).2.2, one_pow, mul_one]; ring
      rw [hinner_u, smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
        show (2 : ℝ) * ((1 / 2 : ℝ) * ⟪u ω, g ω⟫_ℝ) = ⟪u ω, g ω⟫_ℝ by ring, one_smul]; abel
    have hA_hat : (A ω).toEuclideanLin (θHat ω) = g ω := sub_eq_zero.mp hgrad0
    have hmin : ∀ θ, ℓ (θHat ω) ω ≤ ℓ θ ω := fun θ ↦ by
      let T := hess 0 ω
      have hT_hat : T (θHat ω) = g ω := hA_hat
      have hT_sym : ⟪θHat ω, T θ⟫_ℝ = ⟪θ, T (θHat ω)⟫_ℝ :=
        (hsymm (θHat ω) θ).symm.trans (real_inner_comm _ _)
      have hdiff_id : ℓ θ ω - ℓ (θHat ω) ω = (1 / 2 : ℝ) * ⟪θ - θHat ω, T (θ - θHat ω)⟫_ℝ := by
        change ((1 / 2 : ℝ) * ⟪θ, T θ⟫_ℝ - ⟪g ω, θ⟫_ℝ) -
            ((1 / 2 : ℝ) * ⟪θHat ω, T (θHat ω)⟫_ℝ - ⟪g ω, θHat ω⟫_ℝ) =
          (1 / 2 : ℝ) * ⟪θ - θHat ω, T (θ - θHat ω)⟫_ℝ
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hT_sym, hT_hat,
          real_inner_comm (g ω) θ, real_inner_comm (g ω) (θHat ω)]; ring
      have hnn : 0 ≤ ℓ θ ω - ℓ (θHat ω) ω := hdiff_id.symm ▸ mul_nonneg (by norm_num)
        (le_trans (by positivity) (inner_ge_inv_mul_norm_sq_of_unit T hcurv (θ - θHat ω)))
      linarith
    exact ⟨hform, hgrad0, hmin⟩
  have hDet : ∀ ω, ‖θHat ω - θStar‖ ≤ 16 ∧ (16 : ℝ) = 1 / (2 * 1 * (1 / 32)) := fun ω ↦ by
    refine ⟨?_, by norm_num⟩
    have hcurv := inner_ge_inv_mul_norm_sq_of_unit (hess 0 ω) (counterexample_A_props ω).2.2.1
      (θHat ω)
    have hA_hat : (A ω).toEuclideanLin (θHat ω) = g ω := sub_eq_zero.mp (hEst ω).2.1
    have hquad : ‖θHat ω‖ ^ 2 ≤ ‖θHat ω‖ * 16 := calc
      ‖θHat ω‖ ^ 2 = (1 : ℝ)⁻¹ * ‖θHat ω‖ ^ 2 := by norm_num
      _ ≤ ⟪θHat ω, (hess 0 ω) (θHat ω)⟫_ℝ := hcurv
      _ = ⟪θHat ω, g ω⟫_ℝ := by simp [hess, hA_hat]
      _ ≤ ‖θHat ω‖ * 16 := ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_eq
        (by rw [(hgeom ω).1])
    rw [sub_zero]; by_cases h0 : θHat ω = 0
    · rw [h0, norm_zero]; norm_num
    · exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr h0)
  have hTail : (1 / 2 : ℝ) ≤ P.real {ω | (4 : ℝ) ≤ ⟪e₀, θHat ω - θStar⟫_ℝ} := by
    have hsub : {ω : Fin 256 → Bool | ω 0 = true} ⊆ {ω | (4 : ℝ) ≤ ⟪e₀, θHat ω - θStar⟫_ℝ} := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
      have horth := (counterexample_rPerp_u_norm ω).1
      have hg0 : ⟪e₀, g ω⟫_ℝ = 1 := by
        simp [e₀, EuclideanSpace.inner_single_left, g, rademacherEuclideanVec_apply, hω]
      have hu_inner_e0 : ⟪e₀, u ω⟫_ℝ = 1 / √2 := by
        dsimp only [u]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], horth]; ring
      have hr_g : ⟪rPerp ω, g ω⟫_ℝ = 255 := by
        dsimp only [rPerp]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          (hgeom ω).1, hg0]; norm_num
      have hu_inner_g : ⟪u ω, g ω⟫_ℝ = 1 / √2 + (1 / √(2 * 255)) * 255 := by
        dsimp only [u]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hg0, hr_g]
        ring
      have hproj_val : ⟪e₀, θHat ω - θStar⟫_ℝ = 3 / 4 + √255 / 4 := by
        rw [sub_zero, (hEst ω).1, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, hg0, hu_inner_g, hu_inner_e0, Real.sqrt_mul (by norm_num)]
        have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs255 : √255 ^ 2 = 255 := Real.sq_sqrt (by norm_num)
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
          Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 255)]
        rw [hs2]; ring_nf; rw [hs255]; ring
      have hsqrt255 : (13 : ℝ) ≤ √255 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hprob_half : P.real {ω : Fin 256 → Bool | ω 0 = true} = 1 / 2 := by
      let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
      have hmp := measurePreserving_eval (fun _ : Fin 256 ↦ μ₀) (0 : Fin 256)
      have heq : P (Function.eval 0 ⁻¹' {true}) = μ₀ {true} := by
        dsimp only [P]; rw [rademacherProductMeasure_def]
        exact hmp.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet
      change (P (Function.eval 0 ⁻¹' {true})).toReal = 1 / 2; rw [heq]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
        (by decide)
    rw [← hprob_half]; exact measureReal_mono hsub (measure_ne_top P _)
  have hExp_lt : 2 * Real.exp (-1 * (4 : ℝ) ^ 2 / (2 * (4 * 1 ^ 2 * 1 ^ 2))) < 1 / 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have hsq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at hsq
    have hneg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
    rw [show -1 * (4 : ℝ) ^ 2 / (2 * (4 * 1 ^ 2 * 1 ^ 2)) = -2 by norm_num]; linarith
  exact ⟨he₀, hgeom, hcalc, hScore, hConvex, hLip, hPop, hEst, hDet, hTail, hExp_lt.trans_le hTail⟩

end Counterexample

/-! ### 5. Positive Gaussian Quadratic M-Estimator Witness -/

section GaussianWitness

private lemma hasSubgaussianMGF_id_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by rw [mgf_id_gaussianReal]; simp [mul_comm]

/-- **Positive Gaussian quadratic M-estimator witness**:
for the quadratic loss `ℓ θ z := (1 / 2) * ‖θ - z‖ ^ 2` with i.i.d. observations
`Z 1, ..., Z n ~ multivariateGaussian θStar (σS ^ 2 • 1)` (`1 ≤ n`, `0 < σS`), all conditions of
Assumption 24 hold with `μ = 1`, `σS`, and `L_H = 0`; `θStar` minimizes population
risk; `θHat ω := n⁻¹ • ∑ i, Z i ω` minimizes empirical risk; and `θHat` satisfies
Eq. (2.1) with `Cτ = 1` and `τ = σS`. -/
theorem quadraticGaussianMEstimator_subgaussian_tail {d n : ℕ} (hn : 1 ≤ n)
    (θStar : EuclideanSpace ℝ (Fin d)) {σS : ℝ} (hσ : 0 < σS)
    {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω} [IsProbabilityMeasure μProb]
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hZ_indep : iIndepFun Z μProb)
    (hZ_law : ∀ i, HasLaw (Z i) (multivariateGaussian θStar
      (σS ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) μProb) :
    let P := multivariateGaussian θStar (σS ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
    let ℓ := fun (θ z : EuclideanSpace ℝ (Fin d)) ↦ (1 / 2 : ℝ) * ‖θ - z‖ ^ 2
    let gradLoss := fun (θ z : EuclideanSpace ℝ (Fin d)) ↦ θ - z
    let hess := fun (_ _ : EuclideanSpace ℝ (Fin d)) ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    let θHat := fun ω : Ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω
    (∀ z, ContDiff ℝ 2 (fun θ ↦ ℓ θ z) ∧ ConvexOn ℝ Set.univ (fun θ ↦ ℓ θ z) ∧
      (∀ θ, gradient (fun θ' ↦ ℓ θ' z) θ = gradLoss θ z) ∧
      (∀ θ, fderiv ℝ (fun θ' ↦ gradLoss θ' z) θ = hess θ z)) ∧
    IsMEstimationScoreSubgaussian gradLoss θStar σS P ∧
    IsStrongConvexHessian 1 hess ∧ HasLipschitzHessian 0 hess P ∧
    (∀ θ, ∫ z, ℓ θStar z ∂P ≤ ∫ z, ℓ θ z ∂P) ∧
    (∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, gradLoss (θHat ω) (Z i ω) = 0 ∧
      ∀ θ, (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (θHat ω) (Z i ω) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (Z i ω)) ∧
    (∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      μProb.real {ω | t < ⟪a, θHat ω - θStar⟫_ℝ} ≤ 1 * Real.exp (-n * t ^ 2 / (2 * σS ^ 2)) ∧
      μProb.real {ω | t ≤ ⟪a, θHat ω - θStar⟫_ℝ} ≤
        1 * Real.exp (-n * t ^ 2 / (2 * σS ^ 2))) := by
  intro P ℓ gradLoss hess θHat
  have hS_psd : (σS ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σS)
  have hcalc : ∀ z, ContDiff ℝ 2 (fun θ ↦ ℓ θ z) ∧ ConvexOn ℝ Set.univ (fun θ ↦ ℓ θ z) ∧
      (∀ θ, gradient (fun θ' ↦ ℓ θ' z) θ = gradLoss θ z) ∧
      (∀ θ, fderiv ℝ (fun θ' ↦ gradLoss θ' z) θ = hess θ z) := fun z ↦ by
    have hsplit : (fun θ : EuclideanSpace ℝ (Fin d) ↦ ℓ θ z) =
        fun θ ↦ ((1 / 2 : ℝ) * ⟪θ, ContinuousLinearMap.id ℝ _ θ⟫_ℝ - ⟪z, θ⟫_ℝ) +
          (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext θ; dsimp only [ℓ]; rw [ContinuousLinearMap.id_apply, norm_sub_sq_real,
        real_inner_self_eq_norm_sq, real_inner_comm θ z]; ring
    have hsymm : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun _ _ ↦ rfl
    have hpos : ∀ w : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪w, ContinuousLinearMap.id ℝ _ w⟫_ℝ := fun w ↦
      by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity
    refine ⟨?_, ?_, fun θ ↦ ?_,
      fun θ ↦ ((ContinuousLinearMap.id ℝ _).hasFDerivAt.sub_const z).fderiv⟩
    · rw [hsplit]; exact (contDiff_two_symm_quad_sub_linear _ hsymm z).add contDiff_const
    · rw [hsplit]; exact (convexOn_symm_posSemidef_quad_sub_linear _ hsymm hpos z).add_const _
    · rw [hsplit]; exact (hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_symm_quad_sub_linear _ hsymm z θ)).add_const _)).gradient
  have hScore : IsMEstimationScoreSubgaussian gradLoss θStar σS P := by
    refine ⟨hσ, fun v hv ↦ ?_⟩
    have hmap_inner : P.map (fun z ↦ ⟪v, z⟫_ℝ) =
        gaussianReal ⟪v, θStar⟫_ℝ (NNReal.mk (σS ^ 2) (sq_nonneg σS)) := by
      have hm := TauCeti.Probability.map_inner_multivariateGaussian θStar v hS_psd
      have hvar : (⟪v, (σS ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ).toNNReal =
          NNReal.mk (σS ^ 2) (sq_nonneg σS) := by
        apply NNReal.eq; simp [real_inner_smul_right, hv, sq_nonneg σS]
      rwa [hvar] at hm
    have hmap_score : P.map (fun z ↦ ⟪v, gradLoss θStar z⟫_ℝ) =
        gaussianReal 0 (NNReal.mk (σS ^ 2) (sq_nonneg σS)) := by
      have hcomp : (fun z ↦ ⟪v, gradLoss θStar z⟫_ℝ) =
          (fun x ↦ ⟪v, θStar⟫_ℝ + (-1 : ℝ) * x) ∘ (fun z ↦ ⟪v, z⟫_ℝ) := by
        ext z; simp only [Function.comp_apply, gradLoss, inner_sub_right]; ring
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_inner,
        TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1; · ring
      · apply NNReal.eq; simp
    rw [← HasSubgaussianMGF.id_map_iff (by fun_prop), hmap_score]
    exact hasSubgaussianMGF_id_gaussianReal_zero (NNReal.mk (σS ^ 2) (sq_nonneg σS))
  have hConvex : IsStrongConvexHessian 1 hess :=
    ⟨zero_lt_one, fun _ _ _ _ ↦ rfl, fun v _ _ hv ↦ by simp [hess, hv]⟩
  have hLip : HasLipschitzHessian 0 hess P :=
    HasLipschitzHessian.of_forall le_rfl fun _ _ _ ↦ by simp [hess]
  have hPop : ∀ θ, ∫ z, ℓ θStar z ∂P ≤ ∫ z, ℓ θ z ∂P := fun θ ↦ by
    have hint_sub : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ θStar - z) P :=
      (integrable_const θStar).sub IsGaussian.integrable_fun_id
    have hint_ℓ : Integrable (fun z ↦ ℓ θStar z) P :=
      (((memLp_const θStar).sub (IsGaussian.memLp_two_id (μ := P))).norm.integrable_sq.const_mul
        (1 / 2)).congr (ae_of_all _ fun _ ↦ rfl)
    have hint_inner : Integrable (fun z ↦ ⟪θ - θStar, θStar - z⟫_ℝ) P :=
      (innerSL ℝ (θ - θStar)).integrable_comp hint_sub
    have hmean0 : ∫ z, ⟪θ - θStar, θStar - z⟫_ℝ ∂P = 0 := by
      have hcomm : ∫ z, (θStar - z) ∂P = 0 := by
        rw [integral_sub (integrable_const θStar) IsGaussian.integrable_fun_id, integral_const,
          probReal_univ, one_smul, integral_id_multivariateGaussian, sub_self]
      have hcomp := (innerSL ℝ (θ - θStar)).integral_comp_comm hint_sub
      simp only [innerSL_apply_apply, hcomm, map_zero] at hcomp; exact hcomp
    have hdiff_id : ∀ z, ℓ θ z = ℓ θStar z + ⟪θ - θStar, θStar - z⟫_ℝ +
        (1 / 2 : ℝ) * ‖θ - θStar‖ ^ 2 := fun z ↦ by
      dsimp only [ℓ]; rw [show θ - z = (θ - θStar) + (θStar - z) by abel, norm_add_sq_real]; ring
    have hint_sum : Integrable (fun z ↦ ℓ θStar z + ⟪θ - θStar, θStar - z⟫_ℝ) P :=
      hint_ℓ.add hint_inner
    rw [show (fun z ↦ ℓ θ z) = fun z ↦ (ℓ θStar z + ⟪θ - θStar, θStar - z⟫_ℝ) +
        (1 / 2 : ℝ) * ‖θ - θStar‖ ^ 2 from funext hdiff_id,
      integral_add hint_sum (integrable_const _), integral_add hint_ℓ hint_inner, hmean0, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith [sq_nonneg ‖θ - θStar‖]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hEmp : ∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, gradLoss (θHat ω) (Z i ω) = 0 ∧
      ∀ θ, (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (θHat ω) (Z i ω) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (Z i ω) := fun ω ↦ by
    have hsum_zero : ∑ i : Fin n, (θHat ω - Z i ω) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [θHat]
      rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
    refine ⟨by simpa [gradLoss] using smul_eq_zero_of_right (n : ℝ)⁻¹ hsum_zero, fun θ ↦ ?_⟩
    have hterm : ∀ i : Fin n, ℓ θ (Z i ω) = ℓ (θHat ω) (Z i ω) +
        ⟪θ - θHat ω, θHat ω - Z i ω⟫_ℝ + (1 / 2 : ℝ) * ‖θ - θHat ω‖ ^ 2 := fun i ↦ by
      dsimp only [ℓ]
      rw [show θ - Z i ω = (θ - θHat ω) + (θHat ω - Z i ω) by abel, norm_add_sq_real]; ring
    have hid : ∑ i : Fin n, ℓ θ (Z i ω) =
        ∑ i : Fin n, ℓ (θHat ω) (Z i ω) + (n : ℝ) * ((1 / 2 : ℝ) * ‖θ - θHat ω‖ ^ 2) := by
      simp_rw [hterm, Finset.sum_add_distrib, ← inner_sum, hsum_zero, inner_zero_right, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hid, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    linarith [sq_nonneg ‖θ - θHat ω‖]
  have hTail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      μProb.real {ω | t < ⟪a, θHat ω - θStar⟫_ℝ} ≤ 1 * Real.exp (-n * t ^ 2 / (2 * σS ^ 2)) ∧
      μProb.real {ω | t ≤ ⟪a, θHat ω - θStar⟫_ℝ} ≤
        1 * Real.exp (-n * t ^ 2 / (2 * σS ^ 2)) := fun a ha t ht ↦ by
    have hdiff_eq : ∀ ω, ⟪a, θHat ω - θStar⟫_ℝ =
        ⟪a, -(n : ℝ)⁻¹ • ∑ i : Fin n, gradLoss θStar (Z i ω)⟫_ℝ := fun ω ↦ by
      congr 1; dsimp only [θHat, gradLoss]
      rw [neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]; simp_rw [neg_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    have hmgf : HasSubgaussianMGF (fun ω ↦ ⟪a, -(n : ℝ)⁻¹ • ∑ i : Fin n, gradLoss θStar (Z i ω)⟫_ℝ)
        (NNReal.mk (σS ^ 2 / n) (by positivity)) μProb :=
      (hScore.hasSubgaussianMGF_empScore_inner hn (measurable_const.sub measurable_id)
        hZ_indep hZ_law a).mono (by change ‖a‖ ^ 2 * σS ^ 2 / n ≤ σS ^ 2 / n; rw [ha]; norm_num)
    have hc_pos : (0 : ℝ≥0) < NNReal.mk (σS ^ 2 / n) (by positivity) := by
      change (0 : ℝ) < σS ^ 2 / n; positivity
    have hle_tail : μProb.real {ω | t ≤ ⟪a, θHat ω - θStar⟫_ℝ} ≤
        1 * Real.exp (-n * t ^ 2 / (2 * σS ^ 2)) := by
      simp_rw [hdiff_eq]; refine (hmgf.measure_ge_le_of_pos hc_pos ht.le).trans_eq ?_
      rw [one_mul]; congr 1; change -t ^ 2 / (2 * (σS ^ 2 / n)) = -n * t ^ 2 / (2 * σS ^ 2)
      field_simp [hσ.ne', hn_pos.ne']
    have hsub_lt : {ω | t < ⟪a, θHat ω - θStar⟫_ℝ} ⊆ {ω | t ≤ ⟪a, θHat ω - θStar⟫_ℝ} :=
      fun _ hω ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hω).le
    exact ⟨(measureReal_mono hsub_lt (measure_ne_top μProb _)).trans hle_tail, hle_tail⟩
  exact ⟨hcalc, hScore, hConvex, hLip, hPop, hEmp, hTail⟩

end GaussianWitness

end Papers.arxiv_2605_09471

end
