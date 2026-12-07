module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.Defs

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Product Bound, Subspace Embedding, and Block Compression Setup

This module formalizes the foundational Gaussian product, subspace-embedding, and
generalized-inverse estimates for Section 5 of `arXiv:2609.23558v2`:

1. **Gaussian product operator-norm bound (`\label{eq:gaussian-product-norm}`, eq. `(5.1)`)**:
   `integral_opNorm_gaussian_mul_le` with exact constant `1` (derived from the Gordon–Chevet
   inequality `TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le`), together with
   its scaled left, right, and bilateral forms `integral_opNorm_scaledGaussian_mul_le`,
   `integral_opNorm_mul_scaledGaussian_le`, and
   `integral_opNorm_scaledGaussian_mul_mul_scaledGaussian_le`.
2. **Gaussian subspace embedding (`\label{eq:gaussian-subspace}`, eq. `(5.2)`)**:
   `measureReal_bad_subspace_embedding_le` and `measureReal_subspace_embedding_ge`, showing that
   a scaled `k × d` Gaussian matrix preserves Euclidean norms on a subspace `V` of dimension
   `≤ d₀` up to a factor of `2` with probability at least `0.999` once `k ≥ 900 * (d₀ + 1)`.
3. **Block compression map and generalized-inverse decomposition (`\label{eq:Phi}`, eqs.
`(5.8)`, `(5.10)`)**:
   `scaledGaussianMatrix`, `commonBlockCompression`, `left_right_inv_sub_identity`,
   `exists_left_inv_of_lower_bound`, and `exists_right_inv_of_transpose_lower_bound`.

## Main declarations

- `Papers.arxiv_2609_23558.scaledGaussianMatrix`,
  `Papers.arxiv_2609_23558.commonBlockCompression`
- `Papers.arxiv_2609_23558.integral_opNorm_gaussian_mul_le`,
  `Papers.arxiv_2609_23558.integral_opNorm_scaledGaussian_mul_le`,
  `Papers.arxiv_2609_23558.integral_opNorm_mul_scaledGaussian_le`,
  `Papers.arxiv_2609_23558.integral_opNorm_scaledGaussian_mul_mul_scaledGaussian_le`
- `Papers.arxiv_2609_23558.measureReal_bad_subspace_embedding_le`,
  `Papers.arxiv_2609_23558.measureReal_subspace_embedding_ge`
- `Papers.arxiv_2609_23558.left_right_inv_sub_identity`,
  `Papers.arxiv_2609_23558.exists_left_inv_of_lower_bound`,
  `Papers.arxiv_2609_23558.exists_right_inv_of_transpose_lower_bound`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:compression}` (lines 642–789):
  - `\label{eq:gaussian-product-norm}`, eq. `(5.1)` (lines 645–656) and bilateral bound
    (lines 709–718): `integral_opNorm_gaussian_mul_le`,
    `integral_opNorm_scaledGaussian_mul_le`, `integral_opNorm_mul_scaledGaussian_le`,
    `integral_opNorm_scaledGaussian_mul_mul_scaledGaussian_le`.
  - `\label{eq:gaussian-subspace}`, eq. `(5.2)` (lines 657–666):
    `measureReal_bad_subspace_embedding_le`, `measureReal_subspace_embedding_ge`.
  - `\label{eq:Phi}`, eq. `(5.8)` (lines 723–726) and `\label{eq:compression-identity}`,
    eq. `(5.10)` (lines 733–740): `scaledGaussianMatrix`, `commonBlockCompression`,
    `left_right_inv_sub_identity`, `exists_left_inv_of_lower_bound`,
    `exists_right_inv_of_transpose_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_23558

/-! ### 1. Scaled Gaussian Matrices and Block Compression Map -/

/-- Product standard Gaussian law on `k × n` real matrices `Fin k → Fin n → ℝ`. -/
def jlGaussianMatrixMeasure (k n : ℕ) : Measure (Fin k → Fin n → ℝ) :=
  Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1

/-- Definitional expansion of `jlGaussianMatrixMeasure`. -/
theorem jlGaussianMatrixMeasure_def (k n : ℕ) :
    jlGaussianMatrixMeasure k n =
      Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1 := by
  rfl

instance isProbabilityMeasure_jlGaussianMatrixMeasure (k n : ℕ) :
    IsProbabilityMeasure (jlGaussianMatrixMeasure k n) := by
  rw [jlGaussianMatrixMeasure_def]; infer_instance

/-- Scaled `k × d` matrix `(1 / √k) G` associated with a raw array `G : Fin k → Fin d → ℝ`. -/
@[expose] def scaledGaussianMatrix (k d : ℕ) (G : Fin k → Fin d → ℝ) :
    Matrix (Fin k) (Fin d) ℝ := (1 / Real.sqrt (k : ℝ)) • Matrix.of G

/-- Definitional expansion of `scaledGaussianMatrix`. -/
theorem scaledGaussianMatrix_def (k d : ℕ) (G : Fin k → Fin d → ℝ) :
    scaledGaussianMatrix k d G = (1 / Real.sqrt (k : ℝ)) • Matrix.of G := rfl

/-- Entrywise evaluation of `scaledGaussianMatrix`. -/
@[simp, grind =]
theorem scaledGaussianMatrix_apply (k d : ℕ) (G : Fin k → Fin d → ℝ) (i : Fin k) (j : Fin d) :
    scaledGaussianMatrix k d G i j = (1 / Real.sqrt (k : ℝ)) * G i j := rfl

/-- Scaled Gaussian projection linear map `v ↦ ((1 / √k) G) v` from `ℝ^n` to `ℝ^k`. -/
@[expose] def gaussianProjectionLinearMap {k n : ℕ} (G : Fin k → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (scaledGaussianMatrix k n G).toEuclideanLin

/-- Definitional expansion of `gaussianProjectionLinearMap`. -/
theorem gaussianProjectionLinearMap_def {k n : ℕ} (G : Fin k → Fin n → ℝ) :
    gaussianProjectionLinearMap G = (scaledGaussianMatrix k n G).toEuclideanLin := rfl

/-- Action of `scaledGaussianMatrix k d G` on `EuclideanSpace ℝ (Fin d)` agrees with
`gaussianProjectionLinearMap G`. -/
theorem scaledGaussianMatrix_toEuclideanLin (k d : ℕ) (G : Fin k → Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (scaledGaussianMatrix k d G).toEuclideanLin v = gaussianProjectionLinearMap G v := rfl

/-- Common block compression map `Φ(A) = [[P * A * Q, P * A], [A * Q, 0]]` reindexed onto
`Fin (k + d) × Fin (k + n)`. -/
@[expose] def commonBlockCompression {k d n : ℕ} (P : Matrix (Fin k) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin (k + d)) (Fin (k + n)) ℝ :=
  (Matrix.fromBlocks (P * A * Q) (P * A) (A * Q) 0).reindex finSumFinEquiv finSumFinEquiv

/-- Definitional expansion of `commonBlockCompression`. -/
theorem commonBlockCompression_def {k d n : ℕ} (P : Matrix (Fin k) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin d) (Fin n) ℝ) :
    commonBlockCompression P Q A =
      (Matrix.fromBlocks (P * A * Q) (P * A) (A * Q) 0).reindex finSumFinEquiv finSumFinEquiv :=
  rfl

/-- `commonBlockCompression P Q` vanishes at `0`. -/
@[simp]
theorem commonBlockCompression_zero {k d n : ℕ} (P : Matrix (Fin k) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) :
    commonBlockCompression P Q (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  ext i j
  simp only [commonBlockCompression_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp

/-- `commonBlockCompression P Q` distributes over matrix subtraction. -/
theorem commonBlockCompression_sub {k d n : ℕ} (P : Matrix (Fin k) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (A B : Matrix (Fin d) (Fin n) ℝ) :
    commonBlockCompression P Q (A - B) =
      commonBlockCompression P Q A - commonBlockCompression P Q B := by
  ext i j
  simp only [commonBlockCompression_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp

/-! ### 2. Gaussian Product Operator-Norm Bound -/

/-- Helper `toEuclCLM` for common Gaussian block compression. -/
def toEuclCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M

private lemma toEuclCLM_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : toEuclCLM (A * B) = (toEuclCLM A).comp (toEuclCLM B) := by
  ext x : 1; change (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x)
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

/-- Helper `continuous_toEuclCLM` for common Gaussian block compression. -/
theorem continuous_toEuclCLM {m n : ℕ} :
    Continuous (toEuclCLM : Matrix (Fin m) (Fin n) ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  LinearMap.continuous_of_finiteDimensional _

/-- Helper `continuous_scaledGaussianMatrix` for common Gaussian block compression. -/
theorem continuous_scaledGaussianMatrix {k d : ℕ} :
    Continuous (scaledGaussianMatrix k d) :=
  continuous_matrix fun _ _ ↦ continuous_const.mul (continuous_apply_apply _ _)

private lemma l2_opNorm_transpose_eq {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Helper `l2_opNorm_mul3` for common Gaussian block compression. -/
theorem l2_opNorm_mul3 {a b c d : ℕ} (X : Matrix (Fin a) (Fin b) ℝ)
    (Y : Matrix (Fin b) (Fin c) ℝ) (Z : Matrix (Fin c) (Fin d) ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
    (norm_nonneg _))

private lemma matrixFrobNorm_transpose_eq {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Matrix.matrixFrobNorm Aᵀ = Matrix.matrixFrobNorm A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.matrixFrobNorm_conjTranspose]

/-- Helper `transposeMeasurableEquiv` for common Gaussian block compression. -/
@[expose] def transposeMeasurableEquiv (n k : ℕ) : (Fin n → Fin k → ℝ) ≃ᵐ (Fin k → Fin n → ℝ) :=
  ((MeasurableEquiv.curry (Fin n) (Fin k) ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm (Fin n) (Fin k)))).trans
    (MeasurableEquiv.curry (Fin k) (Fin n) ℝ)

/-- Helper `transposeMeasurableEquiv_apply` for common Gaussian block compression. -/
theorem transposeMeasurableEquiv_apply {n k : ℕ} (Q : Fin n → Fin k → ℝ) (i : Fin k)
    (j : Fin n) : transposeMeasurableEquiv n k Q i j = Q j i := rfl

private lemma measurePreserving_curry_jlGaussian (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℝ)
      (Measure.pi fun _ : Fin a × Fin b ↦ gaussianReal (0 : ℝ) 1)
      (jlGaussianMatrixMeasure a b) := by
  let e := MeasurableEquiv.curry (Fin a) (Fin b) ℝ
  let toE : (Fin a → Fin b → ℝ) ≃ᵐ (Fin a → EuclideanSpace ℝ (Fin b)) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.toLp 2 (Fin b → ℝ)
  refine ⟨e.measurable, toE.map_measurableEquiv_injective ?_⟩
  rw [jlGaussianMatrixMeasure_def, Measure.map_map toE.measurable e.measurable,
    show (toE : (Fin a → Fin b → ℝ) → Fin a → EuclideanSpace ℝ (Fin b)) =
      fun M i ↦ WithLp.toLp 2 (M i) from rfl,
    Measure.pi_map_pi (fun _ ↦ (WithLp.measurable_toLp 2 (Fin b → ℝ)).aemeasurable)]
  refine MeasureTheory.charFun_eq_pi_iff.mp fun t ↦ ?_
  let t' : EuclideanSpace ℝ (Fin a × Fin b) := WithLp.toLp 2 fun p : Fin a × Fin b ↦ t p.1 p.2
  have hinner : ∀ f : Fin a × Fin b → ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (e f i)), t⟫ = ⟪WithLp.toLp 2 f, t'⟫ := fun f ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.inner_apply]; rfl
  have hm_e : Measurable ((fun M i ↦ WithLp.toLp 2 (M i)) ∘ ⇑e) := toE.measurable.comp e.measurable
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) hm_e, charFun_apply,
    integral_map ((WithLp.measurable_toLp 2 _).comp hm_e).aemeasurable (by fun_prop)]
  simp_rw [Function.comp_apply, hinner]
  rw [← integral_map (φ := WithLp.toLp 2)
      (f := fun v : EuclideanSpace ℝ (Fin a × Fin b) ↦ Complex.exp (↑⟪v, t'⟫ * Complex.I))
      (WithLp.measurable_toLp 2 _).aemeasurable (by fun_prop),
    ← charFun_apply, MeasureTheory.charFun_pi]
  simp_rw [MeasureTheory.charFun_pi, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1; rw [Fintype.sum_prod_type]

/-- Helper `measurePreserving_transpose_jlGaussian` for common Gaussian block compression. -/
theorem measurePreserving_transpose_jlGaussian (n k : ℕ) :
    MeasurePreserving (transposeMeasurableEquiv n k)
      (jlGaussianMatrixMeasure n k) (jlGaussianMatrixMeasure k n) :=
  (measurePreserving_curry_jlGaussian k n).comp
    ((measurePreserving_piCongrLeft (fun _ ↦ gaussianReal (0 : ℝ) 1)
      (Equiv.prodComm (Fin n) (Fin k))).comp (measurePreserving_curry_jlGaussian n k).symm)

/-- Helper `hasLaw_transpose_toEuclideanLin_of_norm_eq_one` for Gaussian block compression. -/
theorem hasLaw_transpose_toEuclideanLin_of_norm_eq_one {k d : ℕ}
    {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    HasLaw (fun G : Fin k → Fin d → ℝ ↦ (Matrix.of G)ᵀ.toEuclideanLin u)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (jlGaussianMatrixMeasure k d) := by
  rw [jlGaussianMatrixMeasure_def]
  let μ := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
  let R := fun (i : Fin k) (G : Fin k → Fin d → ℝ) ↦ WithLp.toLp 2 (G i)
  let W := fun (i : Fin k) (G : Fin k → Fin d → ℝ) ↦ (u i) • R i G
  have hR_m : ∀ i, Measurable (R i) := fun i ↦
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)
  have hW_m : ∀ i, Measurable (W i) := fun i ↦ (measurable_const_smul (u i)).comp (hR_m i)
  have hR_law : ∀ i, HasLaw (R i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ := fun i ↦
    ⟨(hR_m i).aemeasurable, by
      change Measure.map ((WithLp.toLp 2) ∘ fun G : Fin k → Fin d → ℝ ↦ G i) μ = _
      rw [← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) (measurable_pi_apply i),
        (measurePreserving_eval _ i).map_eq, map_pi_eq_stdGaussian]⟩
  have hindep : iIndepFun W μ :=
    ((iIndepFun_pi (X := fun _ : Fin k ↦ id) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ WithLp.toLp 2) (fun _ ↦ WithLp.measurable_toLp 2 _)).comp
      (fun i x ↦ (u i) • x) (fun i ↦ measurable_const_smul (u i))
  rw [show (fun G : Fin k → Fin d → ℝ ↦ (Matrix.of G)ᵀ.toEuclideanLin u) =
      fun G ↦ ∑ i : Fin k, W i G by
    ext G j; simp [W, R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm]]
  refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦ hW_m i).aemeasurable,
    Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin d)) (funext fun t ↦ ?_)⟩
  rw [ProbabilityTheory.iIndepFun.charFun_map_fun_sum_eq_prod
    (fun i ↦ (hW_m i).aemeasurable) hindep, Finset.prod_apply]
  have hterm : ∀ i, charFun (μ.map (W i)) t =
      Complex.exp (-((u i : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2)) := fun i ↦ by
    change charFun (μ.map ((fun x : EuclideanSpace ℝ (Fin d) ↦ (u i) • x) ∘ R i)) t = _
    rw [← Measure.map_map (measurable_const_smul (u i)) (hR_m i),
      (hR_law i).map_eq, charFun_map_smul, charFun_stdGaussian]
    congr 1; simp only [norm_smul, Real.norm_eq_abs]; norm_cast; rw [mul_pow, sq_abs]; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, ← Complex.exp_sum, charFun_stdGaussian]; congr 1
  have hu_sq : ∑ i : Fin k, (u i : ℂ) ^ 2 = 1 := by
    have h1 := EuclideanSpace.real_norm_sq_eq u; rw [hu, one_pow] at h1; exact_mod_cast h1.symm
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, hu_sq]; ring

private lemma hasLaw_toEuclideanLin_of_norm_eq_one {n k : ℕ}
    {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    HasLaw (fun Q : Fin n → Fin k → ℝ ↦ (Matrix.of Q).toEuclideanLin u)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (jlGaussianMatrixMeasure n k) := by
  have h1 := (hasLaw_transpose_toEuclideanLin_of_norm_eq_one hu).comp
    (measurePreserving_transpose_jlGaussian n k).hasLaw
  rwa [show ((fun G : Fin k → Fin n → ℝ ↦ (Matrix.of G)ᵀ.toEuclideanLin u) ∘
      transposeMeasurableEquiv n k) = fun Q ↦ (Matrix.of Q).toEuclideanLin u by
    ext Q i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      transposeMeasurableEquiv_apply]] at h1

private lemma integral_le_sqrt_integral_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf : MemLp f 2 μ) : ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have hvar := variance_nonneg f μ
  rw [variance_eq_sub hf] at hvar
  simp only [Pi.pow_apply] at hvar
  exact (Real.sqrt_sq (integral_nonneg hf_nn)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

private lemma memLp_norm_toEuclCLM_stdGaussian {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖toEuclCLM M g‖) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  MemLp.mono' (g := fun g ↦ ‖toEuclCLM M‖ * ‖g‖) (p := 2)
    ((IsGaussian.memLp_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) 2
      (ENNReal.ofNat_ne_top)).norm.const_mul _)
    (toEuclCLM M).continuous.norm.aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (toEuclCLM M).le_opNorm g)

private lemma integral_norm_toEuclideanLin_sq_stdGaussian {d n : ℕ}
    (D : Matrix (Fin d) (Fin n) ℝ) :
    ∫ h, ‖D.toEuclideanLin h‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      Matrix.matrixFrobNorm D ^ 2 := by
  have hrow : ∀ i : Fin d, ∀ h : EuclideanSpace ℝ (Fin n),
      (D.toEuclideanLin h).ofLp i = ⟪WithLp.toLp 2 (fun j ↦ D i j), h⟫ := fun i h ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hrow_int : ∀ i : Fin d, Integrable
      (fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪WithLp.toLp 2 (fun j ↦ D i j), h⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian (WithLp.toLp 2 (fun j ↦ D i j)) 2 (by simp)
        |>.integrable_norm_pow two_ne_zero)
  have hsum_sq : ∑ i : Fin d, ‖WithLp.toLp 2 (fun j ↦ D i j)‖ ^ 2 =
      Matrix.matrixFrobNorm D ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hpt : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖D.toEuclideanLin h‖ ^ 2 = ∑ i : Fin d, ⟪WithLp.toLp 2 (fun j ↦ D i j), h⟫ ^ 2 := fun h ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hrow]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hrow_int i, ← hsum_sq]
  exact Finset.sum_congr rfl fun i _ ↦ TauCeti.Probability.integral_sq_inner_stdGaussian _

/-- Helper `integral_norm_toEuclideanLin_le_frobNorm` for common Gaussian block compression. -/
theorem integral_norm_toEuclideanLin_le_frobNorm {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    ∫ g, ‖M.toEuclideanLin g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      Matrix.matrixFrobNorm M := by
  have h1 := integral_le_sqrt_integral_sq_of_memLp (fun _ ↦ norm_nonneg _)
    (memLp_norm_toEuclCLM_stdGaussian M)
  change ∫ g, ‖M.toEuclideanLin g‖ ∂_ ≤ Real.sqrt (∫ g, ‖M.toEuclideanLin g‖ ^ 2 ∂_) at h1
  exact h1.trans_eq (by
    rw [integral_norm_toEuclideanLin_sq_stdGaussian, Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg M)])

private lemma two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m :=
  (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    m).trans_eq (by rw [← Real.exp_nat_mul, mul_one])

private lemma measurePreserving_of_jlGaussian_to_stdGaussianMatrix (k d : ℕ) :
    MeasurePreserving (Matrix.of : (Fin k → Fin d → ℝ) → Matrix (Fin k) (Fin d) ℝ)
      (jlGaussianMatrixMeasure k d) (TauCeti.Probability.stdGaussianMatrix k d) := by
  simpa [Function.comp_def] using
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix k d).comp
      (measurePreserving_curry_jlGaussian k d).symm

/-- **Gaussian product operator-norm expectation bound**:
for an i.i.d. standard Gaussian `k × d` matrix `G` and any `E : Matrix (Fin d) (Fin n) ℝ`,
`𝔼 ‖G * E‖ ≤ ‖E‖_HS + √k * ‖E‖`. -/
theorem integral_opNorm_gaussian_mul_le (k d n : ℕ) (E : Matrix (Fin d) (Fin n) ℝ) :
    ∫ G, ‖Matrix.of G * E‖ ∂(jlGaussianMatrixMeasure k d) ≤
      Matrix.matrixFrobNorm E + Real.sqrt (k : ℝ) * ‖E‖ := by
  have hmp := measurePreserving_of_jlGaussian_to_stdGaussianMatrix k d
  have hcont : Continuous fun M : Matrix (Fin k) (Fin d) ℝ ↦
      ‖((1 : Matrix (Fin k) (Fin k) ℝ) * M * E).toEuclideanLin.toContinuousLinearMap‖ := by
    let φ : Matrix (Fin k) (Fin n) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact continuous_norm.comp ((LinearMap.continuous_of_finiteDimensional φ).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  have hint_eq : ∫ G, ‖Matrix.of G * E‖ ∂(jlGaussianMatrixMeasure k d) =
      ∫ M, ‖((1 : Matrix (Fin k) (Fin k) ℝ) * M * E).toEuclideanLin.toContinuousLinearMap‖
        ∂(TauCeti.Probability.stdGaussianMatrix k d) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    dsimp only; rw [Matrix.one_mul, Matrix.l2_opNorm_def]; rfl
  have h1_op : ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have hv : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap v = v := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hv]
  have h1_tr : ((1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1).trace = (k : ℝ) := by
    simp [Matrix.trace]
  have hE_tr : (Eᵀ * E).trace = Matrix.matrixFrobNorm E ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Real.norm_eq_abs, sq_abs]
    simp only [sq]
    rw [Finset.sum_comm]
  have hgc := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin k) (Fin k) ℝ) E
  rw [← hint_eq, h1_tr, hE_tr, Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg E)] at hgc
  have hE_op : ‖E.toEuclideanLin.toContinuousLinearMap‖ = ‖E‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hE_op] at hgc
  have hmul : ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
      Matrix.matrixFrobNorm E ≤ 1 * Matrix.matrixFrobNorm E :=
    mul_le_mul_of_nonneg_right h1_op (Matrix.matrixFrobNorm_nonneg E)
  linarith

/-- Left-scaled Gaussian product expectation bound: for `1 ≤ k`,
`𝔼 ‖((1 / √k) G) * E‖ ≤ ‖E‖_HS / √k + ‖E‖`. -/
theorem integral_opNorm_scaledGaussian_mul_le {k : ℕ} (hk : 1 ≤ k) (d n : ℕ)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    ∫ G, ‖scaledGaussianMatrix k d G * E‖ ∂(jlGaussianMatrixMeasure k d) ≤
      Matrix.matrixFrobNorm E / Real.sqrt (k : ℝ) + ‖E‖ := by
  have hk_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  simp_rw [show ∀ G, ‖scaledGaussianMatrix k d G * E‖ =
      (1 / Real.sqrt (k : ℝ)) * ‖Matrix.of G * E‖ from fun G ↦ by
    rw [scaledGaussianMatrix_def, Matrix.smul_mul, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hk_pos.le)]]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_opNorm_gaussian_mul_le k d n E)
    (by positivity)).trans_eq (by field_simp [hk_pos.ne'])

/-- Right-scaled Gaussian product expectation bound: for `1 ≤ k`,
`𝔼 ‖E * ((1 / √k) Q)‖ ≤ ‖E‖_HS / √k + ‖E‖`. -/
theorem integral_opNorm_mul_scaledGaussian_le {k : ℕ} (hk : 1 ≤ k) (d n : ℕ)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    ∫ Q, ‖E * ((1 / Real.sqrt (k : ℝ)) • Matrix.of Q)‖ ∂(jlGaussianMatrixMeasure n k) ≤
      Matrix.matrixFrobNorm E / Real.sqrt (k : ℝ) + ‖E‖ := by
  simp_rw [show ∀ Q : Fin n → Fin k → ℝ, ‖E * ((1 / Real.sqrt (k : ℝ)) • Matrix.of Q)‖ =
      ‖scaledGaussianMatrix k n (transposeMeasurableEquiv n k Q) * Eᵀ‖ from
    fun Q ↦ by rw [← l2_opNorm_transpose_eq, Matrix.transpose_mul]; congr 1]
  rw [(measurePreserving_transpose_jlGaussian n k).integral_comp
    (g := fun G ↦ ‖scaledGaussianMatrix k n G * Eᵀ‖)
    (transposeMeasurableEquiv n k).measurableEmbedding]
  simpa only [matrixFrobNorm_transpose_eq, l2_opNorm_transpose_eq] using
    integral_opNorm_scaledGaussian_mul_le hk n d Eᵀ

/-- Helper `integrable_opNorm_scaledGaussian_mul` for common Gaussian block compression. -/
theorem integrable_opNorm_scaledGaussian_mul {k d n : ℕ} (hk : 1 ≤ k)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    Integrable (fun G : Fin k → Fin d → ℝ ↦ ‖scaledGaussianMatrix k d G * E‖)
      (jlGaussianMatrixMeasure k d) := by
  let μ := jlGaussianMatrixMeasure k d; have hint_entry : ∀ (i : Fin k) (j : Fin d),
      Integrable (fun G : Fin k → Fin d → ℝ ↦ |G i j|) μ := fun i j ↦ by
    have h1 : HasLaw (fun G : Fin k → Fin d → ℝ ↦ G i j) (gaussianReal (0 : ℝ) 1) μ := by
      dsimp only [μ]; rw [jlGaussianMatrixMeasure_def]
      exact ⟨((measurable_pi_apply j).comp (measurable_pi_apply i)).aemeasurable, by
        rw [show (fun G : Fin k → Fin d → ℝ ↦ G i j) =
          (fun r : Fin d → ℝ ↦ r j) ∘ (fun G ↦ G i) from rfl,
          ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
          (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]⟩
    exact h1.integrable_comp (IsGaussian.integrable_id (μ := gaussianReal (0 : ℝ) 1)).norm
  refine ((integrable_finsetSum (Finset.univ : Finset (Fin k)) fun i _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦ hint_entry i j).const_mul
    ((1 / Real.sqrt (k : ℝ)) * ‖E‖)).mono' (continuous_toEuclCLM.comp
      (continuous_scaledGaussianMatrix.matrix_mul continuous_const)).norm.aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  have hk_nn : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hfrob_le : Matrix.matrixFrobNorm (Matrix.of G) ≤ ∑ i : Fin k, ∑ j : Fin d, |G i j| := by
    rw [Matrix.matrixFrobNorm_def, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs, Matrix.of_apply]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦
      abs_nonneg _).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have hop_le : ‖scaledGaussianMatrix k d G * E‖ ≤
      ((1 / Real.sqrt (k : ℝ)) * Matrix.matrixFrobNorm (Matrix.of G)) * ‖E‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [scaledGaussianMatrix_def, norm_smul, Real.norm_of_nonneg hk_nn]
    exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_le_matrixFrobNorm _) hk_nn
  have hmul_le : ((1 / Real.sqrt (k : ℝ)) * Matrix.matrixFrobNorm (Matrix.of G)) * ‖E‖ ≤
      ((1 / Real.sqrt (k : ℝ)) * ‖E‖) * ∑ i : Fin k, ∑ j : Fin d, |G i j| := by
    have := mul_le_mul_of_nonneg_left hfrob_le hk_nn
    nlinarith [norm_nonneg E]
  exact hop_le.trans hmul_le

/-- Helper `integrable_mul_scaledGaussian` for common Gaussian block compression. -/
theorem integrable_mul_scaledGaussian {k d n : ℕ} (hk : 1 ≤ k)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    Integrable (fun Q : Fin n → Fin k → ℝ ↦ ‖E * ((1 / Real.sqrt (k : ℝ)) • Matrix.of Q)‖)
      (jlGaussianMatrixMeasure n k) := by
  rw [show (fun Q : Fin n → Fin k → ℝ ↦ ‖E * ((1 / Real.sqrt (k : ℝ)) • Matrix.of Q)‖) =
      (fun G : Fin k → Fin n → ℝ ↦ ‖scaledGaussianMatrix k n G * Eᵀ‖) ∘
        transposeMeasurableEquiv n k by
    ext Q; dsimp; rw [← l2_opNorm_transpose_eq, Matrix.transpose_mul]; congr 1]
  exact ((measurePreserving_transpose_jlGaussian n k).integrable_comp_emb
    (transposeMeasurableEquiv n k).measurableEmbedding).mpr
    (integrable_opNorm_scaledGaussian_mul hk Eᵀ)

/-- Helper `integrable_norm_scaledGaussian` for common Gaussian block compression. -/
theorem integrable_norm_scaledGaussian {k d : ℕ} (hk : 1 ≤ k) :
    Integrable (fun G : Fin k → Fin d → ℝ ↦ ‖scaledGaussianMatrix k d G‖)
      (jlGaussianMatrixMeasure k d) := by
  simpa [Matrix.mul_one] using
    integrable_opNorm_scaledGaussian_mul hk (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Helper `integrable_norm_rightScaledGaussian` for common Gaussian block compression. -/
theorem integrable_norm_rightScaledGaussian {n k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun Q : Fin n → Fin k → ℝ ↦ ‖(1 / Real.sqrt (k : ℝ)) • Matrix.of Q‖)
      (jlGaussianMatrixMeasure n k) := by
  simpa [Matrix.one_mul] using integrable_mul_scaledGaussian hk (1 : Matrix (Fin n) (Fin n) ℝ)

/-! ### 3. Gaussian Subspace Embedding -/

private lemma sq_half_sub_cube_third_le_sub_log_one_add {η : ℝ} (hη : 0 ≤ η) :
    η ^ 2 / 2 - η ^ 3 / 3 ≤ η - Real.log (1 + η) := by
  let f : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - (x ^ 2 / 2 - x ^ 3 / 3)
  have hf : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (x ^ 3 / (1 + x)) x := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x
    have hpoly : HasDerivAt (fun t ↦ t ^ 2 / 2 - t ^ 3 / 3) (x - x ^ 2) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3) using 1
      ring
    have hderiv : HasDerivAt f (1 - 1 / (1 + x) - (x - x ^ 2)) x :=
      ((hasDerivAt_id x).sub hlog).sub hpoly
    convert hderiv using 1
    field_simp [h1x]; ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hf x hx0).deriv]
        positivity
  have h0 : f 0 ≤ f η := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hη hη
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

private lemma sq_half_le_neg_sub_log_one_sub {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    η ^ 2 / 2 ≤ -η - Real.log (1 - η) := by
  let g : ℝ → ℝ := fun x ↦ -x - Real.log (1 - x) - x ^ 2 / 2
  have hg : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g (x ^ 2 / (1 - x)) x := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x
    have hpoly : HasDerivAt (fun t ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hderiv : HasDerivAt g (-1 - -1 / (1 - x) - x) x :=
      ((hasDerivAt_id x).neg.sub hlog).sub hpoly
    convert hderiv using 1
    field_simp [h1x]; ring
  have hmono : MonotoneOn g (Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hg x hx').deriv]
        exact div_nonneg (sq_nonneg x) (by linarith [hx'.2])
  have h0 : g 0 ≤ g η := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hη0, hη1⟩ hη0
  simp only [g, neg_zero, sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

private lemma hasLaw_norm_sq_stdGaussian (k : ℕ) :
    HasLaw (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (k : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2) :=
    continuous_norm.pow 2 |>.measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map hmeas (WithLp.measurable_toLp 2 (Fin k → ℝ))]
  have hcomp : ((fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2) ∘ WithLp.toLp 2) =
      fun x : Fin k → ℝ ↦ ∑ i : Fin k, x i ^ 2 := by
    ext x; exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  rw [hcomp, TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin k) (v := 1)]
  simp [Fintype.card_fin]

private lemma measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le {k n : ℕ}
    (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (v : EuclideanSpace ℝ (Fin n)) :
    (jlGaussianMatrixMeasure k n).real
        {G | ‖gaussianProjectionLinearMap G v‖ ^ 2 < (1 - η) * ‖v‖ ^ 2 ∨
          (1 + η) * ‖v‖ ^ 2 < ‖gaussianProjectionLinearMap G v‖ ^ 2} ≤
      2 * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  let μ := jlGaussianMatrixMeasure k n
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, lt_self_iff_false, or_self, Set.ofPred_false, measureReal_empty]
    positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    let S : (Fin k → Fin n → ℝ) → ℝ := fun G ↦ ‖(Matrix.of G).toEuclideanLin u‖ ^ 2
    have hS_law : HasLaw S (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) μ :=
      (hasLaw_norm_sq_stdGaussian k).comp (hasLaw_toEuclideanLin_of_norm_eq_one hu)
    have hproj_sq : ∀ G : Fin k → Fin n → ℝ,
        ‖gaussianProjectionLinearMap G v‖ ^ 2 = (S G / (k : ℝ)) * ‖v‖ ^ 2 := fun G ↦ by
      have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      have hlin : gaussianProjectionLinearMap G v =
          (‖v‖ / Real.sqrt (k : ℝ)) • (Matrix.of G).toEuclideanLin u := by
        conv_lhs => rw [hv_eq, gaussianProjectionLinearMap_def, scaledGaussianMatrix_def]
        rw [map_smul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, smul_smul,
          mul_one_div]
      rw [hlin, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
        Real.sq_sqrt hk_pos.le]
      dsimp only [S]; ring
    have hsub :
        {G | ‖gaussianProjectionLinearMap G v‖ ^ 2 < (1 - η) * ‖v‖ ^ 2 ∨
          (1 + η) * ‖v‖ ^ 2 < ‖gaussianProjectionLinearMap G v‖ ^ 2} ⊆
        {G | S G ≤ (1 - η) * (k : ℝ)} ∪ {G | (1 + η) * (k : ℝ) ≤ S G} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, hproj_sq G] at hG
      have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      rcases hG with hlo | hhi
      · left
        have h1 : S G / (k : ℝ) < 1 - η := lt_of_mul_lt_mul_right hlo hv2.le
        exact ((div_lt_iff₀ hk_pos).mp h1).le
      · right
        have h1 : 1 + η < S G / (k : ℝ) := lt_of_mul_lt_mul_right hhi hv2.le
        exact ((lt_div_iff₀ hk_pos).mp h1).le
    let ν := TauCeti.Probability.chiSquaredMeasure (k : ℝ)
    have : IsProbabilityMeasure ν :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
    have hupper : μ.real {G | (1 + η) * (k : ℝ) ≤ S G} ≤
        Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
      have hmeas_eq : μ.real {G | (1 + η) * (k : ℝ) ≤ S G} =
          ν.real {x | (1 + η) * (k : ℝ) ≤ x} := by
        dsimp only [ν]
        rw [Measure.real_def, Measure.real_def, ← hS_law.map_eq]
        change (μ (S ⁻¹' Set.Ici ((1 + η) * (k : ℝ)))).toReal =
          ((Measure.map S μ) (Set.Ici ((1 + η) * (k : ℝ)))).toReal
        rw [Measure.map_apply_of_aemeasurable hS_law.aemeasurable measurableSet_Ici]
      rw [hmeas_eq]
      let t₁ : ℝ := η / (2 * (1 + η))
      have ht₁_nn : 0 ≤ t₁ := by positivity
      have ht₁_lt : t₁ < 1 / 2 := by
        dsimp only [t₁]; rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
      have ht₁_int : Integrable (fun x ↦ Real.exp (t₁ * id x)) ν := by
        have hmem : t₁ ∈ integrableExpSet id ν := by
          rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
          exact ht₁_lt
        exact hmem
      refine (ProbabilityTheory.measure_ge_le_exp_cgf ((1 + η) * (k : ℝ)) ht₁_nn ht₁_int).trans ?_
      rw [TauCeti.Probability.cgf_id_chiSquaredMeasure hk_pos.le (by simpa using ht₁_lt)]
      refine Real.exp_le_exp.mpr ?_
      have h12t : 1 - 2 * t₁ = (1 + η)⁻¹ := by
        dsimp only [t₁]; field_simp [show (1 : ℝ) + η ≠ 0 by linarith]; ring
      have ht1_mul : -t₁ * ((1 + η) * (k : ℝ)) = -(k : ℝ) / 2 * η := by
        dsimp only [t₁]; field_simp [show (1 : ℝ) + η ≠ 0 by linarith]
      rw [h12t, Real.log_inv, ht1_mul]
      have hlog := sq_half_sub_cube_third_le_sub_log_one_add hη0
      nlinarith
    have hlower : μ.real {G | S G ≤ (1 - η) * (k : ℝ)} ≤
        Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
      have hmeas_eq : μ.real {G | S G ≤ (1 - η) * (k : ℝ)} =
          ν.real {x | x ≤ (1 - η) * (k : ℝ)} := by
        dsimp only [ν]
        rw [Measure.real_def, Measure.real_def, ← hS_law.map_eq]
        change (μ (S ⁻¹' Set.Iic ((1 - η) * (k : ℝ)))).toReal =
          ((Measure.map S μ) (Set.Iic ((1 - η) * (k : ℝ)))).toReal
        rw [Measure.map_apply_of_aemeasurable hS_law.aemeasurable measurableSet_Iic]
      rw [hmeas_eq]
      let t₂ : ℝ := -η / (2 * (1 - η))
      have ht₂_np : t₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have ht₂_lt : t₂ < 1 / 2 := lt_of_le_of_lt ht₂_np (by norm_num)
      have ht₂_int : Integrable (fun x ↦ Real.exp (t₂ * id x)) ν := by
        have hmem : t₂ ∈ integrableExpSet id ν := by
          rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
          exact ht₂_lt
        exact hmem
      refine (ProbabilityTheory.measure_le_le_exp_cgf ((1 - η) * (k : ℝ)) ht₂_np ht₂_int).trans ?_
      rw [TauCeti.Probability.cgf_id_chiSquaredMeasure hk_pos.le (by simpa using ht₂_lt)]
      refine Real.exp_le_exp.mpr ?_
      have h12t : 1 - 2 * t₂ = (1 - η)⁻¹ := by
        dsimp only [t₂]; field_simp [show (1 : ℝ) - η ≠ 0 by linarith]; ring
      have ht2_mul : -t₂ * ((1 - η) * (k : ℝ)) = (k : ℝ) / 2 * η := by
        dsimp only [t₂]; field_simp [show (1 : ℝ) - η ≠ 0 by linarith]
      rw [h12t, Real.log_inv, ht2_mul]
      have hlog := sq_half_le_neg_sub_log_one_sub hη0 hη1
      have hcube : 0 ≤ η ^ 3 / 3 := by positivity
      nlinarith
    calc μ.real {G | ‖gaussianProjectionLinearMap G v‖ ^ 2 < (1 - η) * ‖v‖ ^ 2 ∨
            (1 + η) * ‖v‖ ^ 2 < ‖gaussianProjectionLinearMap G v‖ ^ 2}
        ≤ μ.real ({G | S G ≤ (1 - η) * (k : ℝ)} ∪ {G | (1 + η) * (k : ℝ) ≤ S G}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ μ.real {G | S G ≤ (1 - η) * (k : ℝ)} + μ.real {G | (1 + η) * (k : ℝ) ≤ S G} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) +
            Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := add_le_add hlower hupper
      _ = 2 * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by ring

/-- **Gaussian subspace embedding tail bound**:
for `1 ≤ k` and a subspace `V` of `EuclideanSpace ℝ (Fin d)` of dimension `≤ d₀`, the probability
that `gaussianProjectionLinearMap G` fails to embed `V` with distortion factor `2` is at most
`2 * 33 ^ d₀ * exp (-(5 / 384) * k)`. -/
theorem measureReal_bad_subspace_embedding_le {d k d₀ : ℕ} (hk : 1 ≤ k)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ d₀) :
    (jlGaussianMatrixMeasure k d).real
        {G | ¬ ∀ v ∈ V,
          (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
            ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} ≤
      2 * (33 : ℝ) ^ d₀ * Real.exp (-(5 / 384 : ℝ) * (k : ℝ)) := by
  let μ := jlGaussianMatrixMeasure k d; set r : ℕ := Module.finrank ℝ V
  let e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ V).repr.symm
  obtain ⟨N₀, _, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
    exists_finset_isCover_closedBall_card_le r (ε := 1 / 16) (by norm_num)
  let N : Finset (EuclideanSpace ℝ (Fin d)) := N₀.image fun u ↦ (e u : EuclideanSpace ℝ (Fin d))
  have hN_V : ∀ w ∈ N, w ∈ V := fun w hw ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact (e u).2
  have hN_norm : ∀ w ∈ N, ‖w‖ ≤ 1 := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hu' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hN₀_sub (Finset.mem_coe.mpr hu))
    change ‖e u‖ ≤ 1; rwa [e.norm_map]
  have hN_approx : ∀ v ∈ V, ‖v‖ = 1 → ∃ w ∈ N, ‖v - w‖ ≤ (1 / 16 : ℝ) := by
    intro v hv hv1; let u₀ := e.symm ⟨v, hv⟩
    obtain ⟨u₁, hu₁_mem, hdist⟩ := hN₀_cov.exists_norm_sub_le (x := u₀) (by
      rw [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map]; simp [hv1])
    refine ⟨(e u₁ : EuclideanSpace ℝ (Fin d)),
      Finset.mem_image_of_mem _ (Finset.mem_coe.mp hu₁_mem), ?_⟩
    rw [show ‖v - (e u₁ : EuclideanSpace ℝ (Fin d))‖ = ‖(⟨v, hv⟩ : V) - e u₁‖ from rfl,
      show (⟨v, hv⟩ : V) = e u₀ from (e.apply_symm_apply ⟨v, hv⟩).symm, ← map_sub, e.norm_map]
    simpa [dist_eq_norm] using hdist
  let BadNet : Finset (EuclideanSpace ℝ (Fin d)) → Set (Fin k → Fin d → ℝ) := fun S ↦
    ⋃ w ∈ S, {G | ‖gaussianProjectionLinearMap G w‖ ^ 2 < (3 / 4 : ℝ) * ‖w‖ ^ 2 ∨
      (5 / 4 : ℝ) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap G w‖ ^ 2}
  have hsub_bad :
      {G | ¬ ∀ v ∈ V,
        (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
          ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} ⊆ BadNet N := by
    intro G hG; by_contra hnot; apply hG; have hgood_net : ∀ w ∈ N,
        (3 / 4 : ℝ) * ‖w‖ ≤ ‖gaussianProjectionLinearMap G w‖ ∧
          ‖gaussianProjectionLinearMap G w‖ ≤ (5 / 4 : ℝ) * ‖w‖ := by
      intro w hw
      have hw_not : ¬ (‖gaussianProjectionLinearMap G w‖ ^ 2 < (3 / 4 : ℝ) * ‖w‖ ^ 2 ∨
          (5 / 4 : ℝ) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap G w‖ ^ 2) :=
        fun hbad ↦ hnot (Set.mem_biUnion hw hbad)
      push Not at hw_not
      refine ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖w‖]),
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith [sq_nonneg ‖w‖])⟩
    let LV : V →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ((gaussianProjectionLinearMap G).comp V.subtype).toContinuousLinearMap
    have hLV_le : ‖LV‖ ≤ 2 := by
      have hbound : ‖LV‖ ≤ 5 / 4 + (1 / 16 : ℝ) * ‖LV‖ := by
        refine ContinuousLinearMap.opNorm_le_bound LV (by positivity) fun x ↦ ?_
        by_cases hx : x = 0
        · subst hx; simp
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          let x₁ : V := ‖x‖⁻¹ • x; have hx₁_norm : ‖(x₁ : EuclideanSpace ℝ (Fin d))‖ = 1 := by
            rw [Submodule.norm_coe, norm_smul, norm_inv, Real.norm_of_nonneg hx_pos.le,
              inv_mul_cancel₀ hx_pos.ne']
          obtain ⟨w, hw, hxw⟩ := hN_approx (x₁ : EuclideanSpace ℝ (Fin d)) x₁.2 hx₁_norm
          let wV : V := ⟨w, hN_V w hw⟩
          have htri := (norm_add_le (LV wV) (LV (x₁ - wV))).trans_eq'
            (by rw [← map_add, add_sub_cancel])
          have hsub_le : ‖LV (x₁ - wV)‖ ≤ ‖LV‖ * (1 / 16 : ℝ) :=
            (LV.le_opNorm (x₁ - wV)).trans (mul_le_mul_of_nonneg_left hxw (norm_nonneg LV))
          have hwV_le : ‖LV wV‖ ≤ 5 / 4 :=
            (hgood_net w hw).2.trans (by nlinarith [hN_norm w hw])
          have hx₁_le : ‖LV x₁‖ ≤ 5 / 4 + (1 / 16 : ℝ) * ‖LV‖ := by linarith
          have hscale : ‖LV x‖ = ‖x‖ * ‖LV x₁‖ := by
            rw [← Real.norm_of_nonneg hx_pos.le, ← norm_smul, ← map_smul, smul_smul,
              mul_inv_cancel₀ hx_pos.ne', one_smul]
          nlinarith
      linarith
    intro v hv; by_cases hv0 : v = 0
    · subst hv0; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let v₁ : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v; have hv₁_V : v₁ ∈ V := V.smul_mem _ hv
      have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_smul, norm_inv, inv_mul_cancel₀ hv_pos.ne']
      obtain ⟨w, hw, hvw⟩ := hN_approx v₁ hv₁_V hv₁_norm
      have hdiff_le : ‖gaussianProjectionLinearMap G (v₁ - w)‖ ≤ 2 * (1 / 16 : ℝ) :=
        (LV.le_opNorm ⟨v₁ - w, V.sub_mem hv₁_V (hN_V w hw)⟩).trans
          (mul_le_mul hLV_le hvw (norm_nonneg _) zero_le_two)
      have hv₁_ge : (1 / 2 : ℝ) ≤ ‖gaussianProjectionLinearMap G v₁‖ := by
        have h1 := norm_add_le (gaussianProjectionLinearMap G v₁)
          (gaussianProjectionLinearMap G (w - v₁))
        rw [← map_add, add_sub_cancel, ← neg_sub v₁ w, map_neg, norm_neg] at h1
        have hw_ge : 15 / 16 ≤ ‖w‖ := by
          have h2 := norm_add_le w (v₁ - w); rw [add_sub_cancel, hv₁_norm] at h2; linarith
        linarith [(hgood_net w hw).1]
      have hv₁_le : ‖gaussianProjectionLinearMap G v₁‖ ≤ 2 :=
        (LV.le_opNorm ⟨v₁, hv₁_V⟩).trans
          ((mul_le_mul_of_nonneg_right hLV_le (norm_nonneg _)).trans (by simp [hv₁_norm]))
      have hscale : ‖gaussianProjectionLinearMap G v‖ =
          ‖v‖ * ‖gaussianProjectionLinearMap G v₁‖ := by
        rw [← Real.norm_of_nonneg hv_pos.le, ← norm_smul, ← map_smul, smul_smul,
          mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hscale]; exact ⟨by nlinarith, by nlinarith⟩
  have hsingle : ∀ w ∈ N,
      μ.real {G | ‖gaussianProjectionLinearMap G w‖ ^ 2 < (3 / 4 : ℝ) * ‖w‖ ^ 2 ∨
        (5 / 4 : ℝ) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap G w‖ ^ 2} ≤
      2 * Real.exp (-(5 / 384 : ℝ) * (k : ℝ)) := fun w _ ↦ by
    have htail := measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le (n := d)
      hk (η := 1 / 4) (by norm_num) (by norm_num) w
    rw [show {G : Fin k → Fin d → ℝ |
        ‖gaussianProjectionLinearMap G w‖ ^ 2 < (3 / 4 : ℝ) * ‖w‖ ^ 2 ∨
          (5 / 4 : ℝ) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap G w‖ ^ 2} =
        {G : Fin k → Fin d → ℝ |
          ‖gaussianProjectionLinearMap G w‖ ^ 2 < (1 - 1 / 4) * ‖w‖ ^ 2 ∨
            (1 + 1 / 4) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap G w‖ ^ 2} by ext G; norm_num,
      ← show -(k : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 3 / 3) / 2 =
        -(5 / 384 : ℝ) * (k : ℝ) by ring]
    exact htail
  have hcard_le : (N.card : ℝ) ≤ (33 : ℝ) ^ d₀ := by
    rw [show (1 + 2 / ((1 / 16 : ℝ≥0) : ℝ)) = 33 by norm_num] at hN₀_card
    exact (Nat.cast_le.mpr Finset.card_image_le).trans
      (hN₀_card.trans (pow_le_pow_right₀ (by norm_num) hV))
  calc μ.real {G | ¬ ∀ v ∈ V,
          (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
            ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖}
      ≤ μ.real (BadNet N) := measureReal_mono hsub_bad (measure_ne_top μ _)
    _ ≤ ∑ w ∈ N, μ.real {G | ‖gaussianProjectionLinearMap G w‖ ^ 2 < (3 / 4 : ℝ) * ‖w‖ ^ 2 ∨
          (5 / 4 : ℝ) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap G w‖ ^ 2} :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ _w ∈ N, (2 * Real.exp (-(5 / 384 : ℝ) * (k : ℝ))) := Finset.sum_le_sum hsingle
    _ ≤ 2 * (33 : ℝ) ^ d₀ * Real.exp (-(5 / 384 : ℝ) * (k : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [Real.exp_pos (-(5 / 384 : ℝ) * (k : ℝ))]

/-- Helper `measurableSet_subspace_embedding` for common Gaussian block compression. -/
theorem measurableSet_subspace_embedding {d k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet {G : Fin k → Fin d → ℝ | ∀ v ∈ V,
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
        ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} := by
  rw [show {G : Fin k → Fin d → ℝ | ∀ v ∈ V,
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
        ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} =
      ⋂ v ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
        {G : Fin k → Fin d → ℝ | (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
          ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} by ext G; simp]
  refine (isClosed_biInter fun v _ ↦ ?_).measurableSet
  have hcont : Continuous (fun G : Fin k → Fin d → ℝ ↦ ‖gaussianProjectionLinearMap G v‖) := by
    simp_rw [← scaledGaussianMatrix_toEuclideanLin]
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) v).continuous.comp
      (continuous_toEuclCLM.comp continuous_scaledGaussianMatrix)).norm
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- Helper `two_mul_33_pow_mul_exp_le` for common Gaussian block compression. -/
theorem two_mul_33_pow_mul_exp_le {d₀ k : ℕ} (hk : 900 * (d₀ + 1) ≤ k) :
    2 * (33 : ℝ) ^ d₀ * Real.exp (-(5 / 384 : ℝ) * (k : ℝ)) ≤ 1 / 1000 := by
  have h33 : (33 : ℝ) ^ d₀ ≤ Real.exp (6 * (d₀ : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) (by have h := two_pow_le_exp 6; norm_num at h; linarith)
      d₀).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have hk_real : (900 : ℝ) * ((d₀ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp11 : Real.exp (-11) ≤ (2048 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num)
      (by have h := two_pow_le_exp 11; norm_num at h; linarith)
  calc 2 * (33 : ℝ) ^ d₀ * Real.exp (-(5 / 384 : ℝ) * (k : ℝ))
      ≤ 2 * Real.exp (6 * (d₀ : ℝ)) * Real.exp (-(5 / 384 : ℝ) * (k : ℝ)) := by gcongr
    _ = 2 * Real.exp (6 * (d₀ : ℝ) - (5 / 384 : ℝ) * (k : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-11) := by gcongr; nlinarith
    _ ≤ 2 * (2048 : ℝ)⁻¹ := by gcongr
    _ ≤ 1 / 1000 := by norm_num

/-- **Gaussian subspace embedding high-probability guarantee**:
when `900 * (d₀ + 1) ≤ k` and `Module.finrank ℝ V ≤ d₀`, the probability that
`gaussianProjectionLinearMap G` embeds `V` with distortion factor `2` is at least `999 / 1000`. -/
theorem measureReal_subspace_embedding_ge {d k d₀ : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ d₀)
    (hk : 900 * (d₀ + 1) ≤ k) : (999 / 1000 : ℝ) ≤
      (jlGaussianMatrixMeasure k d).real
        {G | ∀ v ∈ V,
          (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
            ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} := by
  let μ := jlGaussianMatrixMeasure k d
  have hbad := (measureReal_bad_subspace_embedding_le (d := d) (by omega) V hV).trans
    (two_mul_33_pow_mul_exp_le hk)
  have hcomp := measureReal_compl (μ := μ) (measurableSet_subspace_embedding V)
  have heq : {G : Fin k → Fin d → ℝ | ∀ v ∈ V,
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
        ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖}ᶜ =
      {G | ¬ ∀ v ∈ V, (1 / 2 : ℝ) * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖ ∧
        ‖gaussianProjectionLinearMap G v‖ ≤ 2 * ‖v‖} := rfl
  rw [probReal_univ, heq] at hcomp; dsimp only [μ] at hcomp; linarith

/-! ### 4. Common Gaussian Block Compression -/

/-- Helper `rightScaledGaussianMatrix` for common Gaussian block compression. -/
abbrev rightScaledGaussianMatrix (n k : ℕ) (Q : Fin n → Fin k → ℝ) :
    Matrix (Fin n) (Fin k) ℝ := (1 / Real.sqrt (k : ℝ)) • Matrix.of Q

/-- Helper `continuous_commonBlockCompression_param` for common Gaussian block compression. -/
theorem continuous_commonBlockCompression_param {Ω : Type*} [TopologicalSpace Ω]
    {k d n : ℕ} {P : Ω → Matrix (Fin k) (Fin d) ℝ} {Q : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (A : Matrix (Fin d) (Fin n) ℝ) :
    Continuous (fun x ↦ commonBlockCompression (P x) (Q x) A) :=
  (Continuous.matrix_fromBlocks ((hP.matrix_mul continuous_const).matrix_mul hQ)
    (hP.matrix_mul continuous_const) (continuous_const.matrix_mul hQ)
    continuous_const).matrix_reindex _ _

/-- Helper `continuous_rightScaledGaussianMatrix` for common Gaussian block compression. -/
theorem continuous_rightScaledGaussianMatrix {n k : ℕ} :
    Continuous (rightScaledGaussianMatrix n k) :=
  continuous_matrix fun _ _ ↦ continuous_const.mul (continuous_apply_apply _ _)

/-- Helper `integrable_opNorm_scaledGaussian_mul_scaledGaussian` for block compression. -/
theorem integrable_opNorm_scaledGaussian_mul_scaledGaussian {k d n : ℕ} (hk : 1 ≤ k)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    Integrable (fun PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ) ↦
      ‖scaledGaussianMatrix k d PQ.1 * E * rightScaledGaussianMatrix n k PQ.2‖)
      ((jlGaussianMatrixMeasure k d).prod (jlGaussianMatrixMeasure n k)) :=
  (((integrable_norm_scaledGaussian hk).const_mul ‖E‖).mul_prod
    (integrable_norm_rightScaledGaussian hk)).mono'
    (continuous_toEuclCLM.comp (((continuous_scaledGaussianMatrix.comp
      continuous_fst).matrix_mul continuous_const).matrix_mul
      (continuous_rightScaledGaussianMatrix.comp continuous_snd))).norm.aestronglyMeasurable
    (ae_of_all _ fun PQ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have := l2_opNorm_mul3 (scaledGaussianMatrix k d PQ.1) E (rightScaledGaussianMatrix n k PQ.2)
      linarith [show ‖scaledGaussianMatrix k d PQ.1‖ * ‖E‖ *
        ‖rightScaledGaussianMatrix n k PQ.2‖ =
        ‖E‖ * ‖scaledGaussianMatrix k d PQ.1‖ * ‖rightScaledGaussianMatrix n k PQ.2‖ by ring])

private lemma integral_frobNorm_mul_scaledGaussian_le {k d n : ℕ} (hk : 1 ≤ k)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    ∫ Q, Matrix.matrixFrobNorm (E * rightScaledGaussianMatrix n k Q)
        ∂(jlGaussianMatrixMeasure n k) ≤
      Matrix.matrixFrobNorm E := by
  let μQ := jlGaussianMatrixMeasure n k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let q := fun (l : Fin k) (Q : Fin n → Fin k → ℝ) ↦
    (Matrix.of Q).toEuclideanLin (EuclideanSpace.single l (1 : ℝ))
  have hq_law : ∀ l : Fin k, HasLaw (q l) (stdGaussian (EuclideanSpace ℝ (Fin n))) μQ := fun _ ↦
    hasLaw_toEuclideanLin_of_norm_eq_one (by simp)
  let ψ := fun Q : Fin n → Fin k → ℝ ↦ Matrix.matrixFrobNorm (E * rightScaledGaussianMatrix n k Q)
  have hψ_sq : ∀ Q, ψ Q ^ 2 = (1 / (k : ℝ)) * ∑ l : Fin k, ‖E.toEuclideanLin (q l Q)‖ ^ 2 :=
    fun Q ↦ by
      rw [Matrix.matrixFrobNorm_sq]
      simp_rw [show ∀ (i : Fin d) (l : Fin k), ‖(E * rightScaledGaussianMatrix n k Q) i l‖ ^ 2 =
          (1 / (k : ℝ)) * ((E.toEuclideanLin (q l Q)) i) ^ 2 from fun i l ↦ by
        have hentry : (E * rightScaledGaussianMatrix n k Q) i l =
            (1 / Real.sqrt (k : ℝ)) * (E.toEuclideanLin (q l Q)) i := by
          simp [q, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, mul_left_comm, Finset.mul_sum]
        rw [Real.norm_eq_abs, sq_abs, hentry, mul_pow, one_div_pow, Real.sq_sqrt hk_pos.le]]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; exact congrArg ((1 / (k : ℝ)) * ·)
        (Finset.sum_congr rfl fun l _ ↦ (EuclideanSpace.real_norm_sq_eq _).symm)
  have hterm_mem : ∀ l : Fin k, MemLp (fun Q ↦ ‖E.toEuclideanLin (q l Q)‖) 2 μQ := fun l ↦ by
    change MemLp ((fun g ↦ ‖toEuclCLM E g‖) ∘ q l) 2 μQ
    rw [← memLp_map_measure_iff (toEuclCLM E).continuous.norm.aestronglyMeasurable
      (hq_law l).aemeasurable, (hq_law l).map_eq]
    exact memLp_norm_toEuclCLM_stdGaussian E
  have hsum_mem : MemLp (fun Q ↦ ∑ l : Fin k, (1 / Real.sqrt (k : ℝ)) * ‖E.toEuclideanLin (q l Q)‖)
      2 μQ := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact memLp_const 0
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact ((hterm_mem a).const_mul _).add ih
  have hψ_mem : MemLp ψ 2 μQ := by
    refine MemLp.mono' hsum_mem (Matrix.continuous_matrixFrobNorm.comp
      (continuous_const.matrix_mul continuous_rightScaledGaussianMatrix)).aestronglyMeasurable
      (ae_of_all _ fun Q ↦ ?_)
    rw [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)]
    refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)).mp ?_
    rw [hψ_sq Q, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun l _ ↦ by
      rw [mul_pow, one_div_pow, Real.sq_sqrt hk_pos.le]).trans_le
      (Finset.sum_sq_le_sq_sum_of_nonneg fun l _ ↦ by positivity)
  have hsq_int : ∫ Q, ψ Q ^ 2 ∂μQ = Matrix.matrixFrobNorm E ^ 2 := by
    simp_rw [hψ_sq]
    rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ (hterm_mem l).integrable_sq]
    have hql_sq : ∀ l : Fin k, ∫ Q, ‖E.toEuclideanLin (q l Q)‖ ^ 2 ∂μQ =
        Matrix.matrixFrobNorm E ^ 2 := fun l ↦ by
      change ∫ Q, ((fun g ↦ ‖E.toEuclideanLin g‖ ^ 2) ∘ q l) Q ∂μQ = _
      rw [(hq_law l).integral_comp (by fun_prop), integral_norm_toEuclideanLin_sq_stdGaussian]
    simp_rw [hql_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  exact (integral_le_sqrt_integral_sq_of_memLp (fun _ ↦ Matrix.matrixFrobNorm_nonneg _) hψ_mem)
    |>.trans_eq (by rw [hsq_int, Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg E)])

/-- Bilateral Gaussian product operator-norm bound (from `\label{eq:gaussian-product-norm}`,
TeX line 717 in `\label{lem:compression}`): for independent scaled Gaussian matrices
`P ∈ ℝ^{k × d}` and `Q ∈ ℝ^{n × k}` (`k ≥ 1`),
`𝔼_{P,Q} ‖P E Q‖ ≤ 2 * ‖E‖_HS / √k + ‖E‖`. -/
theorem integral_opNorm_scaledGaussian_mul_mul_scaledGaussian_le {k d n : ℕ} (hk : 1 ≤ k)
    (E : Matrix (Fin d) (Fin n) ℝ) : ∫ PQ : (Fin k → Fin d → ℝ) × (Fin n → Fin k → ℝ),
      ‖scaledGaussianMatrix k d PQ.1 * E * ((1 / Real.sqrt (k : ℝ)) • Matrix.of PQ.2)‖
        ∂((jlGaussianMatrixMeasure k d).prod (jlGaussianMatrixMeasure n k)) ≤
      2 * (Matrix.matrixFrobNorm E / Real.sqrt (k : ℝ)) + ‖E‖ := by
  let μP := jlGaussianMatrixMeasure k d; let μQ := jlGaussianMatrixMeasure n k
  have hf_int := integrable_opNorm_scaledGaussian_mul_scaledGaussian (k := k) hk E
  have hfrob_int : Integrable (fun Q : Fin n → Fin k → ℝ ↦
      Matrix.matrixFrobNorm (E * rightScaledGaussianMatrix n k Q)) μQ :=
    ((integrable_norm_rightScaledGaussian hk).const_mul
      (Real.sqrt ((d * k : ℕ) : ℝ) * ‖E‖)).mono'
      (Matrix.continuous_matrixFrobNorm.comp
        (continuous_const.matrix_mul continuous_rightScaledGaussianMatrix)).aestronglyMeasurable
      (ae_of_all _ fun Q ↦ by
        rw [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)]
        have h1 := Matrix.matrixFrobNorm_le_sqrt_card_mul_l2_opNorm
          (E * rightScaledGaussianMatrix n k Q)
        have := Matrix.l2_opNorm_mul E (rightScaledGaussianMatrix n k Q)
        simp only [Fintype.card_fin] at h1; nlinarith [Real.sqrt_nonneg ((d * k : ℕ) : ℝ)])
  have hop_int := integrable_mul_scaledGaussian hk E; rw [integral_prod_symm _ hf_int]
  calc ∫ Q, (∫ P, ‖scaledGaussianMatrix k d P * E * rightScaledGaussianMatrix n k Q‖ ∂μP) ∂μQ
      ≤ ∫ Q, (Matrix.matrixFrobNorm (E * rightScaledGaussianMatrix n k Q) /
          Real.sqrt (k : ℝ) + ‖E * rightScaledGaussianMatrix n k Q‖) ∂μQ :=
        integral_mono hf_int.integral_prod_right
          ((hfrob_int.div_const _).add hop_int) fun Q ↦ by
            simpa only [Matrix.mul_assoc] using
              integral_opNorm_scaledGaussian_mul_le hk d k (E * rightScaledGaussianMatrix n k Q)
    _ = (∫ Q, Matrix.matrixFrobNorm (E * rightScaledGaussianMatrix n k Q) ∂μQ) /
          Real.sqrt (k : ℝ) + ∫ Q, ‖E * rightScaledGaussianMatrix n k Q‖ ∂μQ := by
        rw [integral_add (hfrob_int.div_const _) hop_int, integral_div]
    _ ≤ Matrix.matrixFrobNorm E / Real.sqrt (k : ℝ) +
          (Matrix.matrixFrobNorm E / Real.sqrt (k : ℝ) + ‖E‖) := by
        gcongr
        · exact integral_frobNorm_mul_scaledGaussian_le hk E
        · exact integral_opNorm_mul_scaledGaussian_le hk d n E
    _ = 2 * (Matrix.matrixFrobNorm E / Real.sqrt (k : ℝ)) + ‖E‖ := by ring

/-- Algebraic decomposition for left/right generalized
inverses `L * P * B₁ = B₁` and `B₂ * Q * R = B₂`. -/
theorem left_right_inv_sub_identity {k d n : ℕ} (L : Matrix (Fin d) (Fin k) ℝ)
    (P : Matrix (Fin k) (Fin d) ℝ) (B₁ B₂ : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ)
    (hL : L * P * B₁ = B₁) (hR : B₂ * Q * R = B₂) : B₁ - B₂ =
      L * P * (B₁ - B₂) + (B₁ - B₂) * Q * R - L * P * (B₁ - B₂) * Q * R := by
  have h1 : L * P * (B₁ - B₂) = B₁ - L * P * B₂ := by rw [Matrix.mul_sub, hL]
  have h2 : (B₁ - B₂) * Q * R = B₁ * Q * R - B₂ := by rw [Matrix.sub_mul, Matrix.sub_mul, hR]
  have h3 : L * P * (B₁ - B₂) * Q * R = B₁ * Q * R - L * P * B₂ := by
    rw [h1, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (L * P) B₂ Q,
      Matrix.mul_assoc (L * P) (B₂ * Q) R, hR]
  rw [h3, h1, h2]; abel

/-- Helper `exists_left_inv_of_lower_bound` for common Gaussian block compression. -/
theorem exists_left_inv_of_lower_bound {k d n : ℕ} (P : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ)
    (hP : ∀ v ∈ LinearMap.range B.toEuclideanLin, (1 / 2 : ℝ) * ‖v‖ ≤ ‖P.toEuclideanLin v‖) :
    ∃ L : Matrix (Fin d) (Fin k) ℝ, ‖L‖ ≤ 2 ∧ L * P * B = B := by
  let K := LinearMap.range B.toEuclideanLin
  let T : K →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := P.toEuclideanLin.comp K.subtype
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    have h1 := hP x x.2; change (1 / 2 : ℝ) * ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ ‖T x‖ at h1
    rw [hx, norm_zero] at h1
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  let Rsub := LinearMap.range T; let e : K ≃ₗ[ℝ] Rsub := LinearEquiv.ofInjective T hT_inj
  let L : Matrix (Fin d) (Fin k) ℝ := Matrix.toEuclideanLin.symm
    (K.subtype.comp (e.symm.toLinearMap.comp Rsub.orthogonalProjectionOnto.toLinearMap))
  refine ⟨L, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ ?_
    change ‖L.toEuclideanLin w‖ ≤ 2 * ‖w‖; rw [Matrix.toEuclideanLin.apply_symm_apply]
    let y : Rsub := Rsub.orthogonalProjectionOnto w; have h1 := hP (e.symm y) (e.symm y).2
    rw [show P.toEuclideanLin ((e.symm y : K) : EuclideanSpace ℝ (Fin d)) =
      (y : EuclideanSpace ℝ (Fin k)) from congrArg Subtype.val (e.apply_symm_apply y)] at h1
    have hR := Rsub.norm_orthogonalProjectionOnto_apply_le w
    change ‖(y : EuclideanSpace ℝ (Fin k))‖ ≤ ‖w‖ at hR
    change ‖((e.symm y : K) : EuclideanSpace ℝ (Fin d))‖ ≤ 2 * ‖w‖; linarith
  · apply Matrix.toEuclideanLin.injective; ext u : 1
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2),
      Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply, LinearMap.comp_apply]
    change L.toEuclideanLin (P.toEuclideanLin (B.toEuclideanLin u)) = B.toEuclideanLin u
    rw [Matrix.toEuclideanLin.apply_symm_apply]; let x : K := ⟨B.toEuclideanLin u, ⟨u, rfl⟩⟩
    change (e.symm (Rsub.orthogonalProjectionOnto (e x : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin d)) = (x : EuclideanSpace ℝ (Fin d))
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e x), e.symm_apply_apply]

/-- Helper `exists_right_inv_of_transpose_lower_bound` for common Gaussian block compression. -/
theorem exists_right_inv_of_transpose_lower_bound {k d n : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ)
    (hQ : ∀ u ∈ LinearMap.range Bᵀ.toEuclideanLin, (1 / 2 : ℝ) * ‖u‖ ≤ ‖Qᵀ.toEuclideanLin u‖) :
    ∃ R : Matrix (Fin k) (Fin n) ℝ, ‖R‖ ≤ 2 ∧ B * Q * R = B := by
  obtain ⟨L, hL_norm, hL_inv⟩ := exists_left_inv_of_lower_bound Qᵀ Bᵀ hQ
  refine ⟨Lᵀ, by rwa [l2_opNorm_transpose_eq], ?_⟩
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hL_inv


end Papers.arxiv_2609_23558
