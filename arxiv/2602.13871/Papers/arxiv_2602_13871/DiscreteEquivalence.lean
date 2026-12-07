module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Ravela, Jae Deok Kim, Kenneth Gee,
   Xingjian Yan, Samson Mercier, Lubna Albarghouty, and Anamitra Saha, "Ensemble-Conditional
   Gaussian Processes (Ens-CGP): Representation, Geometry, and Inference", arXiv:2602.13871,
   https://arxiv.org/abs/2602.13871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.Filtering.LinearObservation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.Data.Fin.VecNotation

/-!
# Discrete Equivalence Roadmap, Wahba RKHS Geometry, and Square Roots (`arXiv:2602.13871`)

This module formalizes the finite-dimensional equivalence chart and subspace geometry developed in
Sections 2, 7, 9, and 12.1 of *"Ensemble-Conditional Gaussian Processes (Ens-CGP): Representation,
Geometry, and Inference"* (`arXiv:2602.13871`):

1. **Definition 1 and Section 7.1–7.2 — Finite-Dimensional Conditional Gaussian Law**:
   - Schur-complement conditional law `cgp_general_condDistrib` for arbitrary jointly Gaussian
     vectors, linear-Gaussian joint moments `linearGaussian_joint_moments`, CGP gain `cgpGain`,
     posterior mean `cgpPosteriorMean`, posterior covariance
     `cgpPosteriorCov`, posterior measure `cgpPosteriorLaw`, regular
     conditional distribution `cgp_condDistrib_eq_posteriorLaw`, and conditional expectation
     `cgp_condMean_eq_posteriorMean`.
2. **Theorem 1 (`MainMain.tex:161-194`, Eq. (2)–(6)) and Section 7.2–7.3 / 12.1 — CGP =
   Classical Quadratic Form (MAP)**:
   - Quadratic MAP displacement objective `mapDispObjective`, negative log-posterior
     `negLogPosteriorObjective`, strict positivity of `mapHessianQ` on `Range(K)`, unique MAP
     minimizer `cgp_eq_qp_classical`, both ambient (`K ≻ 0`) and range-projected (`K ⪰ 0`) normal
     equations with a `2 × 2` singular boundary witness
     `singular_cov_ambient_normal_eq_counterexample`, compressed-Hessian Moore–Penrose identity
     `cgpPosteriorCov_eq_pinv_compressed_hessian`, and analytic Fréchet gradient/Hessian
     (`gradient_and_hessian_negLogPosteriorObjective`).
3. **Theorem 2 — Discrete RKHS and Wahba Equivalence**:
   - Finite-dimensional reproducing kernel Hilbert space `DiscreteKernelSpace` on `Range(K)` with
     inner product `uᵀ K† v` and reproducing kernel `K`, and equivalence `wahba_rkhs_equivalence`
     between CGP conditioning and RKHS-regularized regression.
4. **Theorem 3 and Section 9 — Square
   Roots, Gram Matrices, and Equivalent Representations**:
   - Rank-`r` square-root factorization `exists_square_root_gram_rkhs`, arbitrary square-root range
     invariance `range_eq_of_mul_transpose_eq`, thin-SVD covariance identity
     `svd_factorization_cov_eq`, and posterior/RKHS invariance `square_root_posterior_invariance`.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_13871

/-! ### Weighted Quadratic Norms and Moore–Penrose Range Geometry -/

section WeightedNormAndPseudoinverse

variable {ι : Type*} [Fintype ι]

/-- Weighted quadratic form `‖v‖_A² := vᵀ A v` on `EuclideanSpace ℝ ι`. -/
def weightedNormSq (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)

/-- Unfolding equation for `weightedNormSq`. -/
theorem weightedNormSq_def (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq A v = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by rfl

/-- Zero-matrix evaluation `weightedNormSq 0 v = 0`. -/
@[simp]
theorem weightedNormSq_zero_matrix (v : EuclideanSpace ℝ ι) :
    weightedNormSq (0 : Matrix ι ι ℝ) v = 0 := by
  simp [weightedNormSq]

/-- Inner-product representation `weightedNormSq A v = ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
theorem weightedNormSq_eq_inner [DecidableEq ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq A v = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [weightedNormSq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp i * (A *ᵥ v.ofLp) i = (A *ᵥ v.ofLp) i * v.ofLp i
  exact mul_comm _ _

/-- Composition of Euclidean matrix linear maps `(M * N).toEuclideanLin z =
M.toEuclideanLin (N.toEuclideanLin z)` across rectangular dimensions. -/
theorem toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (z : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin z = M.toEuclideanLin (N.toEuclideanLin z) := by
  ext i
  exact congrFun (Matrix.mulVec_mulVec z.ofLp M N).symm i

/-- Zero evaluation `weightedNormSq A 0 = 0`. -/
@[simp]
theorem weightedNormSq_zero (A : Matrix ι ι ℝ) : weightedNormSq A 0 = 0 := by
  simp [weightedNormSq]

/-- Negation invariance `weightedNormSq A (-v) = weightedNormSq A v`. -/
@[simp]
theorem weightedNormSq_neg (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq A (-v) = weightedNormSq A v := by
  rw [weightedNormSq, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rfl

/-- Symmetry of `A.toEuclideanLin` in the Euclidean inner product when `A.IsSymm`. -/
theorem inner_toEuclideanLin_symm [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- Polarization of `weightedNormSq A (u + v)` for symmetric `A`. -/
theorem weightedNormSq_add [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    weightedNormSq A (u + v) =
      weightedNormSq A u + 2 * ⟪u, A.toEuclideanLin v⟫_ℝ + weightedNormSq A v := by
  simp only [weightedNormSq_eq_inner]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  have hsym : ⟪v, A.toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hA v u, real_inner_comm]
  linarith

/-- Polarization of `weightedNormSq A (u - v)` for symmetric `A`. -/
theorem weightedNormSq_sub [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    weightedNormSq A (u - v) =
      weightedNormSq A u - 2 * ⟪u, A.toEuclideanLin v⟫_ℝ + weightedNormSq A v := by
  simp only [weightedNormSq_eq_inner]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have hsym : ⟪v, A.toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hA v u, real_inner_comm]
  linarith

/-- Nonnegativity `0 ≤ weightedNormSq A v` for `A ⪰ 0`. -/
theorem weightedNormSq_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ weightedNormSq A v := by
  rw [weightedNormSq]
  simpa using hA.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity `0 < weightedNormSq A v` for `A ≻ 0` and `v ≠ 0`. -/
theorem weightedNormSq_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) : 0 < weightedNormSq A v := by
  rw [weightedNormSq]
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero _).mp h0)
  simpa using hA.dotProduct_mulVec_pos hv'

/-- On any symmetric real matrix `A`, `Matrix.pinv` coincides with `Matrix.hermitianPseudoInverse`.
-/
theorem pinv_eq_hermitianPseudoInverse_of_isSymm [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    A.pinv = A.hermitianPseudoInverse := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  exact Matrix.eq_hermitianPseudoInverse_of_penrose hH
    (Matrix.mul_pinv_mul_self A) (Matrix.pinv_mul_self_mul_pinv A)
    (Matrix.isHermitian_mul_pinv A) (Matrix.isHermitian_pinv_mul A)

/-- For `A ≻ 0` (`DecidableEq ι`), the Moore–Penrose pseudoinverse `A.pinv` equals `A⁻¹`. -/
theorem pinv_eq_inv_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.pinv = A⁻¹ := by
  rw [pinv_eq_hermitianPseudoInverse_of_isSymm hA.isHermitian.isSymm]
  exact Matrix.hermitianPseudoInverse_of_posDef hA

/-- For `K ⪰ 0`, `K.pinv` is symmetric and positive semidefinite. -/
theorem posSemidef_pinv_of_posSemidef {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K.pinv.PosSemidef := by
  classical
  rw [pinv_eq_hermitianPseudoInverse_of_isSymm hK.isHermitian.isSymm]
  exact Matrix.posSemidef_hermitianPseudoInverse hK

/-- Strict positivity of `uᵀ K† u` for every nonzero `u ∈ Range(K)` when `K ⪰ 0`. -/
theorem weightedNormSq_pinv_pos_on_range [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {u : EuclideanSpace ℝ ι} (hu_mem : u ∈ LinearMap.range K.toEuclideanLin) (hu_ne : u ≠ 0) :
    0 < weightedNormSq K.pinv u := by
  obtain ⟨w, rfl⟩ := hu_mem
  rw [weightedNormSq_eq_inner, pinv_eq_hermitianPseudoInverse_of_isSymm hK.isHermitian.isSymm]
  have hpen : K.toEuclideanLin (K.hermitianPseudoInverse.toEuclideanLin (K.toEuclideanLin w)) =
      K.toEuclideanLin w := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, Matrix.mul_hermitianPseudoInverse_mul hK.isHermitian]
  have hsym := inner_toEuclideanLin_symm hK.isHermitian.isSymm w
    (K.hermitianPseudoInverse.toEuclideanLin (K.toEuclideanLin w))
  rw [← hsym, hpen]
  let S := CFC.sqrt K
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hSS : S * S = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hKw : K.toEuclideanLin w = S.toEuclideanLin (S.toEuclideanLin w) := by
    rw [← hSS, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hSw_ne : S.toEuclideanLin w ≠ 0 := fun h0 ↦ hu_ne (by rw [hKw, h0, map_zero])
  rw [hKw, inner_toEuclideanLin_symm hS_psd.isHermitian.isSymm w (S.toEuclideanLin w),
    real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hSw_ne)

end WeightedNormAndPseudoinverse

/-! ### Definition 1 and Section 7.1–7.2: Finite-Dimensional CGP -/

section ConditionalGaussianProcessFD

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Definition 1 — General Finite-Dimensional Conditional Gaussian Law**:
if `(f, y)` on `(Ω, P)` is jointly Gaussian with mean `μ_joint` and covariance `S_joint ⪰ 0`, then
`condDistrib f y P` is almost surely the Gaussian conditional kernel with Schur-complement mean
`μ_joint.gaussianCondMean S_joint` and covariance `S_joint.gaussianCondCov`. -/
theorem cgp_general_condDistrib [DecidableEq ι] [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (f : Ω → EuclideanSpace ℝ ι)
    (y : Ω → EuclideanSpace ℝ κ) (μ_joint : EuclideanSpace ℝ (ι ⊕ κ))
    {S_joint : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S_joint.PosSemidef)
    (hjoint : HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (f ω, y ω))
      (multivariateGaussian μ_joint S_joint) P) :
    condDistrib f y P =ᵐ[P.map y]
      fun y₀ ↦ multivariateGaussian (μ_joint.gaussianCondMean S_joint y₀)
        S_joint.gaussianCondCov := by
  let X : Ω → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (f ω, y ω)
  have h1 : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) = f := by
    funext ω
    simp [X]
  have h2 : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) = y := by
    funext ω
    simp [X]
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian X μ_joint hjoint hS
  rw [h1, h2] at hcd
  filter_upwards [hcd] with y₀ hy₀
  rw [hy₀, EuclideanSpace.gaussianCondKernel_apply]

/-- **Section 7.1 — Linear-Gaussian Joint Law and Moments**: under
`f ~ 𝒩(m, K)` (`K ⪰ 0`) and `y = H f + ε` with `ε ~ 𝒩(0, R)` (`R ⪰ 0`) independent of `f`, the
joint vector `(f, y)` has law `multivariateGaussian (linearObsJointMean H m)
(linearObsJointCov H K R)` with `𝔼[y] = H m`, `Cov(y, y) = H K Hᵀ + R`, and `Cov(f, y) = K Hᵀ`. -/
theorem linearGaussian_joint_moments [DecidableEq ι] [DecidableEq κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (H : Matrix κ ι ℝ)
    (m : EuclideanSpace ℝ ι) {K : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hK : K.PosSemidef) (hR : R.PosSemidef)
    {f : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hf : HasLaw f (multivariateGaussian m K) P)
    (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hind : IndepFun f ε P) :
    let y : Ω → EuclideanSpace ℝ κ := fun ω ↦ H.toEuclideanLin (f ω) + ε ω
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (f ω, y ω))
        (multivariateGaussian (linearObsJointMean H m) (linearObsJointCov H K R)) P ∧
      (linearObsJointCov H K R).submatrix Sum.inr Sum.inr = H * K * Hᵀ + R ∧
      (linearObsJointCov H K R).submatrix Sum.inl Sum.inr = K * Hᵀ ∧
      (EuclideanSpace.sumEquivProd (linearObsJointMean H m)).2 = H.toEuclideanLin m := by
  intro y
  have hprod : HasLaw (fun ω ↦ (f ω, ε ω))
      ((multivariateGaussian m K).prod (multivariateGaussian 0 R)) P :=
    hind.hasLaw_prod hf hε
  refine ⟨⟨?_, ?_⟩, linearObsJointCov_submatrix_inr_inr H K R,
    linearObsJointCov_submatrix_inl_inr H K R,
    (sumEquivProd_linearObsJointMean H m).symm ▸ rfl⟩
  · have hH_meas : Measurable (H.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
      H.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hy_meas : AEMeasurable y P :=
      (hH_meas.aemeasurable.comp_aemeasurable hf.aemeasurable).add hε.aemeasurable
    have he_meas : Measurable (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm :=
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm.continuous.measurable
    exact he_meas.aemeasurable.comp_aemeasurable (hf.aemeasurable.prodMk hy_meas)
  · have hcomp : (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (f ω, y ω)) =
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm
            (p.1, H.toEuclideanLin p.1 + p.2)) ∘ (fun ω ↦ (f ω, ε ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprod.aemeasurable,
      hprod.map_eq, map_linearObs_noisy H m hK hR]

/-- **CGP Kalman Gain** `G := K Hᵀ (H K Hᵀ + R)⁻¹`. -/
def cgpGain [DecidableEq κ] (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι κ ℝ :=
  K * Hᵀ * (H * K * Hᵀ + R)⁻¹

/-- Equality between `cgpGain K H R` and `ProbabilityTheory.kalmanFilterGain H R K`. -/
@[simp]
theorem cgpGain_eq_kalmanFilterGain [DecidableEq κ] (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) : cgpGain K H R = kalmanFilterGain H R K := by rfl

/-- **CGP Posterior Mean**
`m_post := m + K Hᵀ (H K Hᵀ + R)⁻¹ (y - H m)`. -/
def cgpPosteriorMean [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ ι) (K : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  m + (cgpGain K H R).toEuclideanLin (y - H.toEuclideanLin m)

/-- Unfolding equation for `cgpPosteriorMean`. -/
theorem cgpPosteriorMean_def [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ ι)
    (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) :
    cgpPosteriorMean m K H R y = m + (cgpGain K H R).toEuclideanLin (y - H.toEuclideanLin m) := by
  rfl

/-- **CGP Posterior Covariance**
`K_post := K - K Hᵀ (H K Hᵀ + R)⁻¹ H K`. -/
def cgpPosteriorCov [DecidableEq κ] (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι ι ℝ :=
  K - cgpGain K H R * H * K

/-- Unfolding equation for `cgpPosteriorCov`. -/
theorem cgpPosteriorCov_def [DecidableEq κ] (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) :
    cgpPosteriorCov K H R = K - cgpGain K H R * H * K := by
  rfl

/-- Equality between `cgpPosteriorCov K H R` and `ProbabilityTheory.kalmanMeasUpdateCov H R K`. -/
theorem cgpPosteriorCov_eq_kalmanMeasUpdateCov [DecidableEq ι] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    cgpPosteriorCov K H R = kalmanMeasUpdateCov H R K := by
  rw [cgpPosteriorCov, cgpGain_eq_kalmanFilterGain, kalmanMeasUpdateCov_eq_sub]

/-- Positive semidefiniteness of `cgpPosteriorCov K H R` for `K ⪰ 0` and `R ≻ 0`. -/
theorem posSemidef_cgpPosteriorCov [DecidableEq κ] {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosSemidef) (hR : R.PosDef) :
    (cgpPosteriorCov K H R).PosSemidef := by
  classical
  rw [cgpPosteriorCov_eq_kalmanMeasUpdateCov]
  exact posSemidef_kalmanMeasUpdateCov H hK hR

/-- **CGP Posterior Gaussian Law** `𝒩(m_post, K_post)` on `EuclideanSpace ℝ ι`. -/
def cgpPosteriorLaw [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ ι) (K : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (cgpPosteriorMean m K H R y) (cgpPosteriorCov K H R)

/-- **Section 7.2 — Linear-Gaussian CGP Conditioning
Theorem**: for `f ~ 𝒩(m, K)` (`K ⪰ 0`) and `y = H f + ε` with independent `ε ~ 𝒩(0, R)` (`R ≻ 0`),
the regular conditional distribution `condDistrib f y P` equals `cgpPosteriorLaw m K H R` almost
everywhere with respect to `P.map y`. -/
theorem cgp_condDistrib_eq_posteriorLaw [DecidableEq ι] [DecidableEq κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (H : Matrix κ ι ℝ)
    (m : EuclideanSpace ℝ ι) {K : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hK : K.PosSemidef) (hR : R.PosDef)
    {f : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hf : HasLaw f (multivariateGaussian m K) P)
    (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hind : IndepFun f ε P) :
    condDistrib f (fun ω ↦ H.toEuclideanLin (f ω) + ε ω) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (f ω) + ε ω)]
      cgpPosteriorLaw m K H R := by
  have hS : (H * K * Hᵀ + R).PosDef := posDef_kalmanInnovCov H hK hR
  filter_upwards [condDistrib_linearObs_noisy_of_posDef H m hK hR.posSemidef hS hf hε hind]
    with y₀ hy₀
  rw [hy₀, cgpPosteriorLaw, cgpPosteriorMean, cgpGain_eq_kalmanFilterGain,
    cgpPosteriorCov_eq_kalmanMeasUpdateCov]

/-- Mean of the posterior Gaussian law `cgpPosteriorLaw m K H R y` recovers `cgpPosteriorMean`. -/
@[simp]
theorem cgp_condMean_eq_posteriorMean [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ ι)
    (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) :
    ∫ z, z ∂cgpPosteriorLaw m K H R y = cgpPosteriorMean m K H R y :=
  integral_id_multivariateGaussian

end ConditionalGaussianProcessFD

/-! ### Theorem 1 & Section 7.2–7.3 / 12.1: CGP = MAP (QP) -/

section MAPQuadraticProgram

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Hessian / Precision Matrix** `Q := K† + Hᵀ R⁻¹ H`. -/
def mapHessianQ [DecidableEq κ] (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι ι ℝ :=
  K.pinv + Hᵀ * R⁻¹ * H

/-- **Linear Term** `q := -Hᵀ R⁻¹ d` where `d = y - H m`. -/
def mapLinearTerm [DecidableEq ι] [DecidableEq κ] (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  -(Hᵀ * R⁻¹).toEuclideanLin (y - H.toEuclideanLin m)

/-- **Constant Term** `c := (1/2) dᵀ R⁻¹ d` where `d = y - H m`. -/
def mapConstTerm [DecidableEq ι] [DecidableEq κ] (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq R⁻¹ (y - H.toEuclideanLin m)

/-- **Displacement Quadratic Form**
`𝒥(x) := (1/2) xᵀ Q x + qᵀ x + c`. -/
def mapDispObjective [DecidableEq ι] [DecidableEq κ] (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq (mapHessianQ K H R) x +
    ⟪mapLinearTerm H R m y, x⟫_ℝ + mapConstTerm H R m y

/-- **Negative Log-Posterior Quadratic Form**
`𝒥_nlp(g) := (1/2) ‖y - H g‖_{R⁻¹}² + (1/2) ‖g - m‖_{K†}²`. -/
def negLogPosteriorObjective [DecidableEq ι] [DecidableEq κ] (K : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq R⁻¹ (y - H.toEuclideanLin g) +
    (1 / 2 : ℝ) * weightedNormSq K.pinv (g - m)

/-- Symmetry of `mapHessianQ K H R` for symmetric `K` and `R`. -/
theorem isSymm_mapHessianQ [DecidableEq κ] {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosSemidef) (hR : R.PosDef) : (mapHessianQ K H R).IsSymm := by
  have h1 : K.pinv.IsSymm := (posSemidef_pinv_of_posSemidef hK).isHermitian.isSymm
  have h2 : (Hᵀ * R⁻¹ * H).IsSymm :=
    (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.isSymm
  exact h1.add h2

/-- When `K ≻ 0` and `R ≻ 0`, `mapHessianQ K H R` equals `K⁻¹ + Hᵀ R⁻¹ H` and is strictly positive
definite (`Q ≻ 0`). -/
theorem mapHessianQ_posDef [DecidableEq κ] {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosDef) (hR : R.PosDef) : (mapHessianQ K H R).PosDef := by
  classical
  rw [mapHessianQ, pinv_eq_inv_of_posDef hK]
  exact posDef_precision_of_posDef H hK hR

section WithDecidableEq

variable [DecidableEq ι] [DecidableEq κ]

/-- For any `K ⪰ 0` and `R ≻ 0`, `mapHessianQ K H R` is positive semidefinite and strictly positive
on every nonzero vector in `Range(K)`. -/
theorem mapHessianQ_pos_on_range {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ}
    (hK : K.PosSemidef) (hR : R.PosDef) :
    (mapHessianQ K H R).PosSemidef ∧
      ∀ v ∈ LinearMap.range K.toEuclideanLin, v ≠ 0 → 0 < weightedNormSq (mapHessianQ K H R) v := by
  have hHRH : (Hᵀ * R⁻¹ * H).PosSemidef := hR.inv.posSemidef.conjTranspose_mul_mul_same H
  refine ⟨(posSemidef_pinv_of_posSemidef hK).add hHRH, fun v hv_mem hv_ne ↦ ?_⟩
  have hsplit : weightedNormSq (mapHessianQ K H R) v =
      weightedNormSq K.pinv v + weightedNormSq (Hᵀ * R⁻¹ * H) v := by
    simp only [weightedNormSq_eq_inner, mapHessianQ, map_add, LinearMap.add_apply,
      inner_add_right]
  rw [hsplit]
  exact add_pos_of_pos_of_nonneg (weightedNormSq_pinv_pos_on_range hK hv_mem hv_ne)
    (weightedNormSq_nonneg hHRH v)

/-- **Section 7.3 — Algebraic Expansion of Negative Log-Posterior into `mapDispObjective`**:
writing `g = m + x` and `d = y - H m` yields `negLogPosteriorObjective K H R m y (m + x) =
mapDispObjective K H R m y x` (`MainMain.tex:169-184`, Eq. (2)–(5)). -/
theorem negLogPosteriorObjective_eq_mapDispObjective (K : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    negLogPosteriorObjective K H R m y (m + x) = mapDispObjective K H R m y x := by
  set d := y - H.toEuclideanLin m
  have hsub : y - H.toEuclideanLin (m + x) = d - H.toEuclideanLin x := by
    ext j
    simp [d, map_add]
    ring
  have hRsym : R⁻¹.IsSymm := hR.inv.isHermitian.isSymm
  have hadj (u : EuclideanSpace ℝ κ) :
      ⟪u, R⁻¹.toEuclideanLin (H.toEuclideanLin x)⟫_ℝ =
        ⟪(Hᵀ * R⁻¹).toEuclideanLin u, x⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hRsym, toEuclideanLin_mul_apply,
      ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hHx : weightedNormSq R⁻¹ (H.toEuclideanLin x) =
      weightedNormSq (Hᵀ * R⁻¹ * H) x := by
    simp only [weightedNormSq_eq_inner]
    rw [hadj (H.toEuclideanLin x), ← toEuclideanLin_mul_apply, real_inner_comm]
  have hQsplit : weightedNormSq (mapHessianQ K H R) x =
      weightedNormSq K.pinv x + weightedNormSq (Hᵀ * R⁻¹ * H) x := by
    simp only [weightedNormSq_eq_inner, mapHessianQ, map_add, LinearMap.add_apply,
      inner_add_right]
  rw [negLogPosteriorObjective, hsub, add_sub_cancel_left,
    weightedNormSq_sub hRsym d (H.toEuclideanLin x), hadj d, hHx,
    mapDispObjective, hQsplit, mapLinearTerm, mapConstTerm, inner_neg_left]
  ring

/-- Key operator identity `(P_K Q P_K) K_post = P_K` on `Range(K)` for all `K ⪰ 0` and `R ≻ 0`. -/
theorem rangeProj_mul_hessian_mul_posteriorCov {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosSemidef) (hR : R.PosDef) :
    let P := K.hermitianRangeProj
    (P * mapHessianQ K H R * P) * cgpPosteriorCov K H R = P := by
  intro P
  have hP_K : P * K = K := Matrix.hermitianRangeProj_mul_eq hK.isHermitian
  have hKpost_left : P * cgpPosteriorCov K H R = cgpPosteriorCov K H R := by
    rw [cgpPosteriorCov, cgpGain, Matrix.mul_sub, hP_K]
    have h2 : P * (K * Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) =
        (P * K) * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by
      simp only [Matrix.mul_assoc]
    rw [h2, hP_K]
    simp only [Matrix.mul_assoc]
  have hpinv : K.pinv = K.hermitianPseudoInverse :=
    pinv_eq_hermitianPseudoInverse_of_isSymm hK.isHermitian.isSymm
  have hgain_info : cgpGain K H R = cgpPosteriorCov K H R * Hᵀ * R⁻¹ := by
    rw [cgpGain_eq_kalmanFilterGain, cgpPosteriorCov_eq_kalmanMeasUpdateCov]
    exact kalmanFilterGain_eq_mul_inv H hK hR
  have hHRH_Kpost : (Hᵀ * R⁻¹ * H) * cgpPosteriorCov K H R =
      Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K := by
    have hpost_sym : (cgpPosteriorCov K H R).IsSymm :=
      (posSemidef_cgpPosteriorCov H hK hR).isHermitian.isSymm
    have hS_sym : (H * K * Hᵀ + R)⁻¹.IsSymm :=
      (posDef_kalmanInnovCov H hK hR).inv.isHermitian.isSymm
    have htr := congrArg Matrix.transpose hgain_info
    rw [cgpGain, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hK.isHermitian.isSymm.eq,
      hR.inv.isHermitian.isSymm.eq, hpost_sym.eq, hS_sym.eq] at htr
    calc
      (Hᵀ * R⁻¹ * H) * cgpPosteriorCov K H R
          = Hᵀ * (R⁻¹ * (H * cgpPosteriorCov K H R)) := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * ((H * K * Hᵀ + R)⁻¹ * (H * K)) := by
          have htr' : R⁻¹ * (H * cgpPosteriorCov K H R) = (H * K * Hᵀ + R)⁻¹ * (H * K) := by
            simpa only [Matrix.mul_assoc] using htr.symm
          rw [htr']
      _ = Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K := by simp only [Matrix.mul_assoc]
  have hPKpinv : P * K.pinv = K.hermitianPseudoInverse := by
    dsimp only [P]
    rw [hpinv, Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse K).eq,
      Matrix.hermitianPseudoInverse_mul_self_mul]
  have hKpinvK : K.hermitianPseudoInverse * K = P := by
    dsimp only [P]
    rw [Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse K).eq]
  calc
    (P * mapHessianQ K H R * P) * cgpPosteriorCov K H R
        = P * mapHessianQ K H R * (P * cgpPosteriorCov K H R) := by
          simp only [Matrix.mul_assoc]
    _ = P * (mapHessianQ K H R * cgpPosteriorCov K H R) := by
          rw [hKpost_left, Matrix.mul_assoc]
    _ = P * (K.pinv * cgpPosteriorCov K H R + (Hᵀ * R⁻¹ * H) * cgpPosteriorCov K H R) := by
          rw [mapHessianQ, Matrix.add_mul]
    _ = (P * K.pinv) * cgpPosteriorCov K H R + P * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by
          rw [hHRH_Kpost, Matrix.mul_add, Matrix.mul_assoc P K.pinv]
    _ = K.hermitianPseudoInverse * (K - K * Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) +
          P * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by
          rw [hPKpinv, cgpPosteriorCov, cgpGain]
    _ = P := by
          rw [Matrix.mul_sub, hKpinvK]
          have hsub_term :
              K.hermitianPseudoInverse * (K * Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) =
                P * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by
            calc
              K.hermitianPseudoInverse * (K * Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K)
                  = (K.hermitianPseudoInverse * K) * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by
                    simp only [Matrix.mul_assoc]
              _ = P * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by rw [hKpinvK]
          rw [hsub_term, sub_add_cancel]

/-- **Section 7.2 — Posterior Covariance Equals Moore–Penrose Pseudoinverse of Compressed Hessian**:
for any `K ⪰ 0` and `R ≻ 0`, `K_post = (P_K Q P_K)†` where `P_K = K K†` is the orthogonal projector
onto `Range(K)`; when `K ≻ 0`, `K_post = Q⁻¹`. -/
theorem cgpPosteriorCov_eq_pinv_compressed_hessian {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosSemidef) (hR : R.PosDef) :
    let P := K.hermitianRangeProj
    cgpPosteriorCov K H R = (P * mapHessianQ K H R * P).pinv := by
  intro P
  set M := P * mapHessianQ K H R * P
  set D := cgpPosteriorCov K H R
  have hP_sym : P.IsSymm := (Matrix.isHermitian_hermitianRangeProj K).isSymm
  have hQ_sym : (mapHessianQ K H R).IsSymm := isSymm_mapHessianQ H hK hR
  have hM_sym : M.IsSymm := by
    dsimp only [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hP_sym.eq, hQ_sym.eq,
      Matrix.mul_assoc]
  have hD_sym : D.IsSymm := (posSemidef_cgpPosteriorCov H hK hR).isHermitian.isSymm
  have hMD : M * D = P := rangeProj_mul_hessian_mul_posteriorCov H hK hR
  have hDM : D * M = P := by
    have htr := congrArg Matrix.transpose hMD
    rwa [Matrix.transpose_mul, hM_sym.eq, hD_sym.eq, hP_sym.eq] at htr
  have hPD : P * D = D := by
    dsimp only [D]
    have hP_K : P * K = K := Matrix.hermitianRangeProj_mul_eq hK.isHermitian
    rw [cgpPosteriorCov, cgpGain, Matrix.mul_sub, hP_K]
    have h2 : P * (K * Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) =
        (P * K) * (Hᵀ * (H * K * Hᵀ + R)⁻¹ * H * K) := by
      simp only [Matrix.mul_assoc]
    rw [h2, hP_K]
    simp only [Matrix.mul_assoc]
  have hPM : P * M = M := by
    dsimp only [M, P]
    rw [← Matrix.mul_assoc K.hermitianRangeProj (K.hermitianRangeProj * _),
      ← Matrix.mul_assoc K.hermitianRangeProj K.hermitianRangeProj,
      Matrix.hermitianRangeProj_mul_self]
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · rw [hMD, hPM]
  · rw [hDM, hPD]
  · rw [hMD]
    exact Matrix.isHermitian_hermitianRangeProj K
  · rw [hDM]
    exact Matrix.isHermitian_hermitianRangeProj K

/-- Nonsingular specialization: when `K ≻ 0` and `R ≻ 0`,
`cgpPosteriorCov K H R = (mapHessianQ K H R)⁻¹`. -/
theorem cgpPosteriorCov_eq_inv_hessian_of_posDef {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosDef) (hR : R.PosDef) :
    cgpPosteriorCov K H R = (mapHessianQ K H R)⁻¹ := by
  rw [cgpPosteriorCov_eq_kalmanMeasUpdateCov, mapHessianQ, pinv_eq_inv_of_posDef hK]
  exact kalmanMeasUpdateCov_eq_inv_precision H hK hR

/-- **Theorem 1 (`MainMain.tex:161-194`, Eq. (2)–(6)) —
CGP = Classical Quadratic Form (MAP)**:
1. The CGP posterior displacement `x_star := m_post - m` belongs to `Range(K)`.
2. `x_star` satisfies the subspace-projected normal equation `P_K (Q x_star) = -P_K q`
   (equivalently `∀ v ∈ Range(K), ⟪v, Q x_star + q⟫_ℝ = 0`), and when `K ≻ 0`, the ambient normal
   equation `Q x_star = -q` holds on all of `ℝ^ι`.
3. `x_star` is the unique global minimizer of `mapDispObjective K H R m y` on `Range(K)`: for all
   `x ∈ Range(K)`, `𝒥(x) - 𝒥(x_star) = (1/2) (x - x_star)ᵀ Q (x - x_star) ≥ 0`, with strict
   inequality `𝒥(x_star) < 𝒥(x)` whenever `x ≠ x_star`.
4. `m_post = m + x_star` equals the conditional expectation of `cgpPosteriorLaw m K H R y`. -/
theorem cgp_eq_qp_classical {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ}
    (hK : K.PosSemidef) (hR : R.PosDef) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    let x_star := cgpPosteriorMean m K H R y - m
    let P := K.hermitianRangeProj
    x_star ∈ LinearMap.range K.toEuclideanLin ∧
      P.toEuclideanLin ((mapHessianQ K H R).toEuclideanLin x_star) =
        -P.toEuclideanLin (mapLinearTerm H R m y) ∧
      (K.PosDef → (mapHessianQ K H R).toEuclideanLin x_star = -mapLinearTerm H R m y) ∧
      (∀ x ∈ LinearMap.range K.toEuclideanLin,
        mapDispObjective K H R m y x - mapDispObjective K H R m y x_star =
          (1 / 2 : ℝ) * weightedNormSq (mapHessianQ K H R) (x - x_star)) ∧
      (∀ x ∈ LinearMap.range K.toEuclideanLin, x ≠ x_star →
        mapDispObjective K H R m y x_star < mapDispObjective K H R m y x) ∧
      m + x_star = ∫ z, z ∂cgpPosteriorLaw m K H R y := by
  intro x_star P
  have hx_eq : x_star = (cgpGain K H R).toEuclideanLin (y - H.toEuclideanLin m) := by
    simp [x_star, cgpPosteriorMean]
  have hx_mem : x_star ∈ LinearMap.range K.toEuclideanLin := by
    rw [hx_eq, cgpGain, Matrix.mul_assoc, toEuclideanLin_mul_apply]
    exact ⟨_, rfl⟩
  have hgain_info : cgpGain K H R = cgpPosteriorCov K H R * Hᵀ * R⁻¹ := by
    rw [cgpGain_eq_kalmanFilterGain, cgpPosteriorCov_eq_kalmanMeasUpdateCov]
    exact kalmanFilterGain_eq_mul_inv H hK hR
  have hx_q : x_star = -(cgpPosteriorCov K H R).toEuclideanLin (mapLinearTerm H R m y) := by
    rw [hx_eq, hgain_info, mapLinearTerm, map_neg, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      neg_neg]
  have hPx : P.toEuclideanLin x_star = x_star :=
    (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hK.isHermitian x_star).mpr hx_mem
  have hP_norm : P.toEuclideanLin ((mapHessianQ K H R).toEuclideanLin x_star) =
      -P.toEuclideanLin (mapLinearTerm H R m y) := by
    conv_lhs => rw [← hPx, hx_q]
    rw [map_neg, map_neg, map_neg]
    simp only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmul : P * (mapHessianQ K H R * (P * cgpPosteriorCov K H R)) = P := by
      simpa only [Matrix.mul_assoc] using rangeProj_mul_hessian_mul_posteriorCov H hK hR
    rw [hmul]
  have hKpos_norm (hKpd : K.PosDef) :
      (mapHessianQ K H R).toEuclideanLin x_star = -mapLinearTerm H R m y := by
    have hP1 : P = 1 := by
      dsimp only [P]
      rw [Matrix.hermitianRangeProj_def, Matrix.hermitianPseudoInverse_of_posDef hKpd]
      exact Matrix.mul_nonsing_inv K ((K.isUnit_iff_isUnit_det).mp hKpd.isUnit)
    have h1 := hP_norm
    rwa [hP1, Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.id_apply] at h1
  have horth (v : EuclideanSpace ℝ ι) (hv : v ∈ LinearMap.range K.toEuclideanLin) :
      ⟪v, (mapHessianQ K H R).toEuclideanLin x_star + mapLinearTerm H R m y⟫_ℝ = 0 := by
    have hPv : P.toEuclideanLin v = v :=
      (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hK.isHermitian v).mpr hv
    rw [← hPv, ← inner_toEuclideanLin_symm (Matrix.isHermitian_hermitianRangeProj K).isSymm,
      map_add, hP_norm, neg_add_cancel, inner_zero_right]
  have hdiff (x : EuclideanSpace ℝ ι) (hx : x ∈ LinearMap.range K.toEuclideanLin) :
      mapDispObjective K H R m y x - mapDispObjective K H R m y x_star =
        (1 / 2 : ℝ) * weightedNormSq (mapHessianQ K H R) (x - x_star) := by
    set v := x - x_star
    have hv_mem : v ∈ LinearMap.range K.toEuclideanLin := Submodule.sub_mem _ hx hx_mem
    have hxv : x = x_star + v := (add_sub_cancel x_star x).symm
    have hQsym := isSymm_mapHessianQ H hK hR
    rw [hxv, mapDispObjective, mapDispObjective, weightedNormSq_add hQsym x_star v]
    have hlin : ⟪x_star, (mapHessianQ K H R).toEuclideanLin v⟫_ℝ +
        ⟪mapLinearTerm H R m y, v⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_symm hQsym x_star v, ← inner_add_left, real_inner_comm]
      exact horth v hv_mem
    rw [inner_add_right]
    linarith
  refine ⟨hx_mem, hP_norm, hKpos_norm, hdiff, fun x hx hne ↦ ?_, ?_⟩
  · have hpos := (mapHessianQ_pos_on_range H hK hR).2 (x - x_star)
      (Submodule.sub_mem _ hx hx_mem) (sub_ne_zero.mpr hne)
    linarith [hdiff x hx]
  · rw [cgp_condMean_eq_posteriorMean, add_sub_cancel]

/-- **Singular Boundary Witness for Eq. (6) (`MainMain.tex:188-191`)**: on `ℝ²` with singular prior
covariance `K = diag(1, 0)`, `R = I₂`, `H = [[1, 1], [0, 1]]`, `m = 0`, and `y = (2, 0)ᵀ`, the CGP
posterior displacement `x_star = (1, 0)ᵀ` uniquely minimizes `mapDispObjective` on `Range(K)` and
satisfies the projected normal equation `P_K (Q x_star) = -P_K q`, while `(Q x_star + q)_1 = -1 ≠ 0`
outside `Range(K)`. -/
theorem singular_cov_ambient_normal_eq_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![2, 0]
    let x_star := cgpPosteriorMean 0 K H R y - 0
    K.PosSemidef ∧ R.PosDef ∧
      x_star = toLp 2 ![1, 0] ∧
      (mapHessianQ K H R).toEuclideanLin x_star ≠ -mapLinearTerm H R 0 y := by
  intro K H R y x_star
  have hK : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ ?_
    suffices h0 : 0 ≤ v 0 * v 0 by
      simpa [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h0
    exact mul_self_nonneg (v 0)
  have hR : R.PosDef := Matrix.PosDef.one
  have hS : H * K * Hᵀ + R = !![2, 0; 0, 1] := by
    ext i j
    simp only [H, K, R, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hSinv : (!![2, (0 : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hx : x_star = toLp 2 ![1, 0] := by
    ext i
    simp only [x_star, sub_zero, cgpPosteriorMean, zero_add, map_zero, cgpGain, hS, hSinv]
    change (((K * Hᵀ * !![(1 / 2 : ℝ), 0; 0, 1]) *ᵥ y.ofLp) i) = (![(1 : ℝ), 0] : Fin 2 → ℝ) i
    simp only [H, K, y, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    fin_cases i <;> norm_num
  have hKpinv : K.pinv = K := by
    symm
    refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hK, hR, hx, fun heq ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  have hRinv : R⁻¹ = 1 := by simp [R]
  rw [hx, mapHessianQ, hKpinv, mapLinearTerm, hRinv] at h1
  simp only [map_zero, sub_zero, neg_neg, Matrix.mul_one] at h1
  change (((K + Hᵀ * H) *ᵥ ![(1 : ℝ), 0]) 1) = ((Hᵀ *ᵥ y.ofLp) 1) at h1
  simp only [H, K, y, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two] at h1
  norm_num at h1

/-- **Section 12.1 — Analytic Gradient and Constant Hessian
of the Negative Log-Posterior**: for `K ⪰ 0` and `R ≻ 0`, the Fréchet gradient of
`negLogPosteriorObjective K H R m y` at `g` is `-Hᵀ R⁻¹ (y - H g) + K† (g - m)`, and the Fréchet
derivative of the gradient is the constant linear operator `(Hᵀ R⁻¹ H + K†).toEuclideanLin`. -/
theorem gradient_and_hessian_negLogPosteriorObjective {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hK : K.PosSemidef) (hR : R.PosDef) (m : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    let J := negLogPosteriorObjective K H R m y
    let gradJ (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
      -(Hᵀ * R⁻¹).toEuclideanLin (y - H.toEuclideanLin g) + K.pinv.toEuclideanLin (g - m)
    (∀ g, HasGradientAt J (gradJ g) g) ∧
      ∀ g, HasFDerivAt gradJ (mapHessianQ K H R).toEuclideanLin.toContinuousLinearMap g := by
  intro J gradJ
  have hQsym := isSymm_mapHessianQ H hK hR
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hdiff (h : EuclideanSpace ℝ ι) :
        J (g + h) - J g - ⟪gradJ g, h⟫_ℝ =
          (1 / 2 : ℝ) * weightedNormSq (mapHessianQ K H R) h := by
      have hJ1 : J (g + h) = mapDispObjective K H R m y ((g - m) + h) :=
        (congrArg J (by abel : g + h = m + ((g - m) + h))).trans
          (negLogPosteriorObjective_eq_mapDispObjective K H hR m y ((g - m) + h))
      have hJ0 : J g = mapDispObjective K H R m y (g - m) :=
        (congrArg J (by abel : g = m + (g - m))).trans
          (negLogPosteriorObjective_eq_mapDispObjective K H hR m y (g - m))
      have hgrad_eq : gradJ g =
          (mapHessianQ K H R).toEuclideanLin (g - m) + mapLinearTerm H R m y := by
        have hy : y - H.toEuclideanLin g =
            (y - H.toEuclideanLin m) - H.toEuclideanLin (g - m) := by
          rw [map_sub]
          abel
        dsimp only [gradJ, mapLinearTerm]
        rw [hy, map_sub, ← toEuclideanLin_mul_apply, mapHessianQ, map_add Matrix.toEuclideanLin,
          LinearMap.add_apply]
        abel
      have hsym_gm : ⟪g - m, (mapHessianQ K H R).toEuclideanLin h⟫_ℝ =
          ⟪(mapHessianQ K H R).toEuclideanLin (g - m), h⟫_ℝ :=
        inner_toEuclideanLin_symm hQsym (g - m) h
      rw [hJ1, hJ0, hgrad_eq]
      dsimp only [mapDispObjective]
      rw [weightedNormSq_add hQsym (g - m) h, inner_add_right, inner_add_left, hsym_gm]
      ring
    simp_rw [hdiff]
    let Qclm := (mapHessianQ K H R).toEuclideanLin.toContinuousLinearMap
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
      (div_pos hc (add_pos_of_nonneg_of_pos (norm_nonneg Qclm) zero_lt_one))] with h hh
    rw [mem_ball_zero_iff] at hh
    have hquad : |weightedNormSq (mapHessianQ K H R) h| ≤ ‖Qclm‖ * ‖h‖ ^ 2 := by
      rw [weightedNormSq_eq_inner]
      calc
        |⟪h, Qclm h⟫_ℝ| ≤ ‖h‖ * ‖Qclm h‖ := abs_real_inner_le_norm h (Qclm h)
        _ ≤ ‖h‖ * (‖Qclm‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (Qclm.le_opNorm h) (norm_nonneg h)
        _ = ‖Qclm‖ * ‖h‖ ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlt : (‖Qclm‖ + 1) * ‖h‖ ≤ c :=
      le_of_lt ((mul_lt_mul_of_pos_left hh
        (add_pos_of_nonneg_of_pos (norm_nonneg Qclm) zero_lt_one)).trans_eq
        (mul_div_cancel₀ c (add_pos_of_nonneg_of_pos (norm_nonneg Qclm) zero_lt_one).ne'))
    nlinarith [hquad, norm_nonneg h, norm_nonneg Qclm]
  · let L := (mapHessianQ K H R).toEuclideanLin.toContinuousLinearMap
    have hlin (z : EuclideanSpace ℝ ι) : gradJ z = gradJ 0 + L z := by
      have hz1 : -(Hᵀ * R⁻¹).toEuclideanLin (y - H.toEuclideanLin z) =
          -(Hᵀ * R⁻¹).toEuclideanLin y + (Hᵀ * R⁻¹ * H).toEuclideanLin z := by
        rw [map_sub, neg_sub, ← toEuclideanLin_mul_apply]
        abel
      have hz0 : gradJ 0 = -(Hᵀ * R⁻¹).toEuclideanLin y - K.pinv.toEuclideanLin m := by
        simp [gradJ, sub_eq_add_neg]
      have hLz : L z = K.pinv.toEuclideanLin z + (Hᵀ * R⁻¹ * H).toEuclideanLin z := by
        change (mapHessianQ K H R).toEuclideanLin z = _
        rw [mapHessianQ, map_add Matrix.toEuclideanLin, LinearMap.add_apply]
      rw [hz0, hLz]
      dsimp only [gradJ]
      rw [hz1, map_sub]
      abel
    have hfn : gradJ = fun z ↦ gradJ 0 + L z := funext hlin
    rw [hfn]
    simpa using (L.hasFDerivAt (x := g)).const_add (gradJ 0)

end WithDecidableEq

end MAPQuadraticProgram

/-! ### Theorem 2: Discrete RKHS and Wahba Equivalence -/

section DiscreteRKHSAndWahba

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 2 — Finite-Dimensional Discrete RKHS `ℋ_K := Range(K)`**:
equipped with the inner product `⟪u, v⟫_{ℋ_K} := uᵀ K† v`. -/
structure DiscreteKernelSpace {K : Matrix ι ι ℝ} (hK : K.PosSemidef) where
  /-- Underlying vector in `EuclideanSpace ℝ ι`. -/
  val : EuclideanSpace ℝ ι
  /-- Range membership `val ∈ Range(K)`. -/
  property : val ∈ LinearMap.range K.toEuclideanLin

namespace DiscreteKernelSpace

variable {K : Matrix ι ι ℝ} {hK : K.PosSemidef}

/-- Equivalence with the submodule `LinearMap.range K.toEuclideanLin`. -/
def submoduleEquiv (hK : K.PosSemidef) :
    DiscreteKernelSpace hK ≃ LinearMap.range K.toEuclideanLin where
  toFun u := ⟨u.val, u.property⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv u := by cases u; rfl
  right_inv _ := rfl

instance instDFunLike (hK : K.PosSemidef) :
    DFunLike (DiscreteKernelSpace hK) ι (fun _ ↦ ℝ) where
  coe u i := u.val i
  coe_injective u v huv := by
    cases u
    cases v
    congr 1
    ext i
    exact congrFun huv i

@[ext]
theorem ext {u v : DiscreteKernelSpace hK} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  congr 1

instance instZero (hK : K.PosSemidef) : Zero (DiscreteKernelSpace hK) :=
  ⟨⟨0, Submodule.zero_mem _⟩⟩

instance instAdd (hK : K.PosSemidef) : Add (DiscreteKernelSpace hK) :=
  ⟨fun u v ↦ ⟨u.val + v.val, Submodule.add_mem _ u.property v.property⟩⟩

instance instNeg (hK : K.PosSemidef) : Neg (DiscreteKernelSpace hK) :=
  ⟨fun u ↦ ⟨-u.val, Submodule.neg_mem _ u.property⟩⟩

instance instSub (hK : K.PosSemidef) : Sub (DiscreteKernelSpace hK) :=
  ⟨fun u v ↦ ⟨u.val - v.val, Submodule.sub_mem _ u.property v.property⟩⟩

instance instSMulNat (hK : K.PosSemidef) : SMul ℕ (DiscreteKernelSpace hK) :=
  ⟨fun n u ↦ ⟨n • u.val, nsmul_mem u.property n⟩⟩

instance instSMulInt (hK : K.PosSemidef) : SMul ℤ (DiscreteKernelSpace hK) :=
  ⟨fun z u ↦ ⟨z • u.val, zsmul_mem u.property z⟩⟩

instance instSMulReal (hK : K.PosSemidef) : SMul ℝ (DiscreteKernelSpace hK) :=
  ⟨fun c u ↦ ⟨c • u.val, Submodule.smul_mem _ c u.property⟩⟩

instance instAddCommGroup (hK : K.PosSemidef) : AddCommGroup (DiscreteKernelSpace hK) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule (hK : K.PosSemidef) : Module ℝ (DiscreteKernelSpace hK) :=
  Function.Injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ ext) (fun _ _ ↦ rfl)

/-- Inner-product core `⟪u, v⟫_{ℋ_K} = uᵀ K† v` on `DiscreteKernelSpace hK`. -/
@[instance_reducible]
def innerCore (hK : K.PosSemidef) : InnerProductSpace.Core ℝ (DiscreteKernelSpace hK) where
  inner u v := ⟪u.val, K.pinv.toEuclideanLin v.val⟫_ℝ
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    rw [inner_toEuclideanLin_symm (posSemidef_pinv_of_posSemidef hK).isHermitian.isSymm,
      real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, ← weightedNormSq_eq_inner]
    exact weightedNormSq_nonneg (posSemidef_pinv_of_posSemidef hK) u.val
  definite u hu := by
    by_contra hne
    have hval_ne : u.val ≠ 0 := fun h0 ↦ hne (ext h0)
    have hpos := weightedNormSq_pinv_pos_on_range hK u.property hval_ne
    rw [weightedNormSq_eq_inner] at hpos
    exact hpos.ne' hu
  add_left u v w := inner_add_left _ _ _
  smul_left u v c := real_inner_smul_left _ _ _

instance instNormedAddCommGroup (hK : K.PosSemidef) :
    NormedAddCommGroup (DiscreteKernelSpace hK) :=
  (innerCore hK).toNormedAddCommGroup

instance instInnerProductSpace (hK : K.PosSemidef) :
    InnerProductSpace ℝ (DiscreteKernelSpace hK) :=
  InnerProductSpace.ofCore (innerCore hK).toCore

/-- Inner product formula `⟪u, v⟫_{ℋ_K} = uᵀ K† v`. -/
@[simp]
theorem inner_eq_pinv (u v : DiscreteKernelSpace hK) :
    ⟪u, v⟫_ℝ = ⟪u.val, K.pinv.toEuclideanLin v.val⟫_ℝ := by rfl

/-- Squared RKHS norm formula `‖u‖_{ℋ_K}² = uᵀ K† u`. -/
@[simp]
theorem norm_sq_eq_weightedNormSq_pinv (u : DiscreteKernelSpace hK) :
    ‖u‖ ^ 2 = weightedNormSq K.pinv u.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_pinv u u, weightedNormSq_eq_inner K.pinv u.val]

instance instFiniteDimensional (hK : K.PosSemidef) :
    FiniteDimensional ℝ (DiscreteKernelSpace hK) :=
  Module.Finite.equiv
    { toFun := (submoduleEquiv hK).symm
      invFun := submoduleEquiv hK
      left_inv := (submoduleEquiv hK).right_inv
      right_inv := (submoduleEquiv hK).left_inv
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

instance instCompleteSpace (hK : K.PosSemidef) : CompleteSpace (DiscreteKernelSpace hK) :=
  FiniteDimensional.completeSpace ℝ (DiscreteKernelSpace hK)

instance instRKHS (hK : K.PosSemidef) : RKHS ℝ (DiscreteKernelSpace hK) ι ℝ where
  coeCLM := LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ u.val i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  coeCLM_injective := DFunLike.coe_injective

/-- Reproducing kernel column `k_i := K e_i ∈ ℋ_K` and reproducing property `⟪u, k_i⟫_{ℋ_K} = u_i`.
-/
theorem reproducing_column (hK : K.PosSemidef) (i : ι) :
    let ki : DiscreteKernelSpace hK :=
      ⟨K.toEuclideanLin (EuclideanSpace.single i 1), ⟨EuclideanSpace.single i 1, rfl⟩⟩
    ∀ u : DiscreteKernelSpace hK, ⟪u, ki⟫_ℝ = u.val i := by
  intro ki u
  rw [inner_eq_pinv, pinv_eq_hermitianPseudoInverse_of_isSymm hK.isHermitian.isSymm]
  have hproj : K.hermitianPseudoInverse.toEuclideanLin
      (K.toEuclideanLin (EuclideanSpace.single i 1)) =
      K.hermitianRangeProj.toEuclideanLin (EuclideanSpace.single i 1) := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← (Matrix.commute_hermitianPseudoInverse K).eq, ← Matrix.hermitianRangeProj_def]
  rw [hproj, inner_toEuclideanLin_symm (Matrix.isHermitian_hermitianRangeProj K).isSymm,
    (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hK.isHermitian u.val).mpr
      u.property]
  simp [EuclideanSpace.inner_single_right]

end DiscreteKernelSpace

/-- **Theorem 2 — Quadratic Program = RKHS-Regularized Regression (Wahba,
discrete)**: `m_post` lies in the affine space `m + ℋ_K` and is the unique global minimizer over all
`g = m + u` (`u ∈ ℋ_K`) of `‖y - H g‖_{R⁻¹}² + ‖g - m‖_{ℋ_K}²`. -/
theorem wahba_rkhs_equivalence {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K : Matrix ι ι ℝ} (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ}
    (hK : K.PosSemidef) (hR : R.PosDef) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    let m_post := cgpPosteriorMean m K H R y
    ∃ u_star : DiscreteKernelSpace hK,
      m_post = m + u_star.val ∧
      ∀ u : DiscreteKernelSpace hK, u ≠ u_star →
        weightedNormSq R⁻¹ (y - H.toEuclideanLin m_post) + ‖u_star‖ ^ 2 <
          weightedNormSq R⁻¹ (y - H.toEuclideanLin (m + u.val)) + ‖u‖ ^ 2 := by
  intro m_post
  obtain ⟨hx_mem, _, _, _, hmin, _⟩ := cgp_eq_qp_classical H hK hR m y
  let u_star : DiscreteKernelSpace hK := ⟨m_post - m, hx_mem⟩
  refine ⟨u_star, (add_sub_cancel m m_post).symm, fun u hu_ne ↦ ?_⟩
  have hval_ne : u.val ≠ u_star.val := fun heq ↦ hu_ne (DiscreteKernelSpace.ext heq)
  have hlt := hmin u.val u.property hval_ne
  rw [← negLogPosteriorObjective_eq_mapDispObjective K H hR m y u_star.val,
    ← negLogPosteriorObjective_eq_mapDispObjective K H hR m y u.val] at hlt
  have hm_eq : m + u_star.val = m_post := add_sub_cancel m m_post
  rw [hm_eq] at hlt
  simp only [negLogPosteriorObjective, add_sub_cancel_left,
    DiscreteKernelSpace.norm_sq_eq_weightedNormSq_pinv] at hlt ⊢
  linarith

end DiscreteRKHSAndWahba

/-! ### Theorem 3 & Section 9: Square Roots -/

section SquareRootsAndGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 9.2 — Range Invariance Under Arbitrary Square-Root Factorizations**: for any matrix
`A : Matrix ι σ ℝ` (`[Fintype σ]`, `[DecidableEq σ]`) with `K = A * Aᵀ`, the Euclidean range of `K`
equals the Euclidean range of `A`. -/
theorem range_eq_of_mul_transpose_eq {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Matrix ι ι ℝ}
    {A : Matrix ι σ ℝ} (hKA : K = A * Aᵀ) :
    LinearMap.range K.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  subst hKA
  have hle : LinearMap.range (A * Aᵀ).toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
    rintro _ ⟨w, rfl⟩
    rw [toEuclideanLin_mul_apply]
    exact ⟨Aᵀ.toEuclideanLin w, rfl⟩
  refine le_antisymm hle ?_
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (A * Aᵀ).toEuclideanLin),
    ← Submodule.orthogonal_orthogonal (LinearMap.range A.toEuclideanLin)]
  refine Submodule.orthogonal_le fun z hz ↦ ?_
  rw [Submodule.mem_orthogonal] at hz ⊢
  have hzA : Aᵀ.toEuclideanLin z = 0 := by
    have h0 := hz ((A * Aᵀ).toEuclideanLin z) ⟨z, rfl⟩
    rw [toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h0
    exact inner_self_eq_zero.mp h0
  rintro _ ⟨w, rfl⟩
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hzA, inner_zero_right]

/-- **Theorem 3 — Rank-`r` Square-Root Factorization, Gram Matrix, and
Discrete RKHS Geometry**: for every positive-semidefinite `K : Matrix ι ι ℝ` of rank `r = K.rank`,
there exists a square-root factor `A : Matrix ι (Fin K.rank) ℝ` such that:
1. `K = A * Aᵀ`,
2. With feature matrix `φ := Aᵀ : Matrix (Fin K.rank) ι ℝ`, `K = φᵀ * φ` and
   `K i j = (fun k ↦ φ k i) ⬝ᵥ (fun k ↦ φ k j)`,
3. The dual Gram matrix `G_dual := φ * φᵀ` equals `Aᵀ * A`,
4. `Range(K) = Range(A)` (`DiscreteKernelSpace hK` has carrier `Range(A)` and inner product
   `uᵀ K† v`). -/
theorem exists_square_root_gram_rkhs {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    ∃ A : Matrix ι (Fin K.rank) ℝ,
      K = A * Aᵀ ∧
      (let φ := Aᵀ
      K = φᵀ * φ ∧
        (∀ i j : ι, K i j = dotProduct (fun k ↦ φ k i) (fun k ↦ φ k j)) ∧
        φ * φᵀ = Aᵀ * A) ∧
      LinearMap.range K.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  let S := CFC.sqrt K
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hS_sym : Sᵀ = S := hS_psd.isHermitian.isSymm.eq
  have hSS : S * S = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range K.toEuclideanLin
  have hSW : LinearMap.range S.toEuclideanLin = W := hK.range_toEuclideanLin_sqrt
  have hdim : Module.finrank ℝ W = K.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin K).symm
  let b : OrthonormalBasis (Fin K.rank) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  let E : Matrix ι (Fin K.rank) ℝ := Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ ι) i
  have hEET_on_W (w : EuclideanSpace ℝ ι) (hw : w ∈ W) :
      (E * Eᵀ).toEuclideanLin w = w := by
    let evalAt (i : ι) : W →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ (x : EuclideanSpace ℝ ι).ofLp i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    ext i
    have hev (u : W) : evalAt i u = (u : EuclideanSpace ℝ ι).ofLp i := rfl
    have hrepr_i : ∑ k : Fin K.rank,
        ⟪b k, ⟨w, hw⟩⟫_ℝ * (b k : EuclideanSpace ℝ ι).ofLp i = w.ofLp i := by
      have h0 := congrArg (evalAt i) (b.sum_repr' ⟨w, hw⟩)
      rw [map_sum] at h0
      simp_rw [map_smul, smul_eq_mul, hev] at h0
      exact h0
    rw [← hrepr_i]
    change ((E * Eᵀ) *ᵥ w.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, E,
      Matrix.of_apply]
    have hinner (k : Fin K.rank) :
        ⟪b k, ⟨w, hw⟩⟫_ℝ = ∑ j : ι, (b k : EuclideanSpace ℝ ι).ofLp j * w.ofLp j := by
      change ⟪(b k : EuclideanSpace ℝ ι), w⟫_ℝ = _
      simp [PiLp.inner_apply, mul_comm]
    simp_rw [hinner, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hEET_S : (E * Eᵀ) * S = S := by
    apply Matrix.toEuclideanLin.injective
    ext z i
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      hEET_on_W (S.toEuclideanLin z) (hSW ▸ ⟨z, rfl⟩)]
  let A : Matrix ι (Fin K.rank) ℝ := S * E
  have hKA : K = A * Aᵀ := by
    dsimp only [A]
    rw [Matrix.transpose_mul, hS_sym, Matrix.mul_assoc S E (Eᵀ * S), ← Matrix.mul_assoc E Eᵀ S,
      hEET_S, hSS]
  refine ⟨A, hKA, ⟨?_, fun i j ↦ ?_, rfl⟩, range_eq_of_mul_transpose_eq hKA⟩
  · simp [hKA]
  · have hij := congrFun (congrFun hKA i) j
    rw [hij, Matrix.mul_apply]
    rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **Section 9.2 — Thin-SVD Covariance Identity**: if `A = U_r * S_diag * Vᵀ` with `Vᵀ * V = 1`,
then `A * Aᵀ = U_r * S_diag² * U_rᵀ`. -/
theorem svd_factorization_cov_eq {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ]
    (U_r : Matrix ι ρ ℝ) (S_diag : Matrix ρ ρ ℝ) (V : Matrix σ ρ ℝ)
    (hS : S_diag.IsSymm) (hV : Vᵀ * V = 1) :
    let A := U_r * S_diag * Vᵀ
    A * Aᵀ = U_r * (S_diag ^ 2) * U_rᵀ := by
  intro A
  dsimp only [A]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq]
  calc
    U_r * S_diag * Vᵀ * (V * (S_diag * U_rᵀ))
        = U_r * S_diag * (Vᵀ * V) * S_diag * U_rᵀ := by simp only [Matrix.mul_assoc]
    _ = U_r * (S_diag ^ 2) * U_rᵀ := by
        rw [hV, Matrix.mul_one, sq, Matrix.mul_assoc U_r S_diag S_diag]

/-- **Section 9.2 — Square-Root Invariance of RKHS Geometry and CGP Posterior**: any two factor
matrices `A₁ : Matrix ι σ₁ ℝ` and `A₂ : Matrix ι σ₂ ℝ` with `A₁ * A₁ᵀ = A₂ * A₂ᵀ` induce the exact
same RKHS range subspace, the exact same RKHS inner product, and the exact same CGP posterior law.
-/
theorem square_root_posterior_invariance {σ₁ σ₂ κ : Type*} [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] [Fintype κ] [DecidableEq κ]
    (A₁ : Matrix ι σ₁ ℝ) (A₂ : Matrix ι σ₂ ℝ) (hA : A₁ * A₁ᵀ = A₂ * A₂ᵀ)
    (m : EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) :
    LinearMap.range A₁.toEuclideanLin = LinearMap.range A₂.toEuclideanLin ∧
      (A₁ * A₁ᵀ).pinv = (A₂ * A₂ᵀ).pinv ∧
      cgpPosteriorLaw m (A₁ * A₁ᵀ) H R y = cgpPosteriorLaw m (A₂ * A₂ᵀ) H R y := by
  refine ⟨?_, by rw [hA], by rw [hA]⟩
  rw [← range_eq_of_mul_transpose_eq rfl, hA, range_eq_of_mul_transpose_eq rfl]

end SquareRootsAndGram

end Papers.arxiv_2602_13871
