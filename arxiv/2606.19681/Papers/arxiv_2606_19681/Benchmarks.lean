module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Integral
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Picard
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2606_19681.DetFlow
public import Papers.arxiv_2606_19681.EulerianTransport
public import Papers.arxiv_2606_19681.FokkerPlanck
public import Papers.arxiv_2606_19681.MomentCovariance

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior
import Mathlib.MeasureTheory.OuterMeasure.AE

/-!
# Numerical Experiments: Examples 1 and 2

Formalization of Section 5.1 (Example 1, lines 687–785) and Section 5.2 (Example 2, lines 831–878)
of Shingyu Leung's preprint *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
Exponent Computation in Stochastic Flows* (`arXiv:2606.19681v1`). Section 5.3 (Example 3) and the
unconditional joint pipeline non-vacuity witness live in
`Papers.arxiv_2606_19681.AnisotropicBenchmark`.

## Main declarations

- **2D rotation, matrix norm, & Loewner positivity helpers**: `Papers.arxiv_2606_19681.rotMat2D`,
  `Papers.arxiv_2606_19681.rotMat2D_mul_transpose`,
  `Papers.arxiv_2606_19681.rotMat2D_transpose_mul`,
  `Papers.arxiv_2606_19681.rotMat2D_diagonal_loewner_sandwich`,
  `Papers.arxiv_2606_19681.posDef_and_eigenvalues₀_pos_of_smul_one_le`,
  `Papers.arxiv_2606_19681.charCovSol_smul_one_le_of_loewner`,
  `Papers.arxiv_2606_19681.norm_matrix_fin_two_le_of_entry_le`,
  `Papers.arxiv_2606_19681.abs_sqrt_sub_sqrt_le_of_le`.
- **Example 1 (Section 5.1, linear benchmark with analytic covariance)**:
  `Papers.arxiv_2606_19681.example1DriftMatrix`,
  `Papers.arxiv_2606_19681.example1DiffSqrt`,
  `Papers.arxiv_2606_19681.example1DiffTensor`,
  `Papers.arxiv_2606_19681.example1ExactCov`,
  `Papers.arxiv_2606_19681.diffusionTensor_example1DiffSqrt`,
  `Papers.arxiv_2606_19681.example1DiffTensor_loewner_sandwich`,
  `Papers.arxiv_2606_19681.charCovSol_example1_eq`,
  `Papers.arxiv_2606_19681.isCharacteristicCovSolution_example1ExactCov`,
  `Papers.arxiv_2606_19681.posDef_example1ExactCov`,
  `Papers.arxiv_2606_19681.covMatrix_example1_sde_eq_exactCov`,
  `Papers.arxiv_2606_19681.example1_multiWiener_covMatrix_eq`.
- **Example 2 (Section 5.2, double-gyre flow with isotropic diffusion)**:
  `Papers.arxiv_2606_19681.dgA`, `Papers.arxiv_2606_19681.dgEps`,
  `Papers.arxiv_2606_19681.dgOmega`, `Papers.arxiv_2606_19681.dgPolyF`,
  `Papers.arxiv_2606_19681.doubleGyreStream`, `Papers.arxiv_2606_19681.doubleGyreVel`,
  `Papers.arxiv_2606_19681.spatialDiv_doubleGyreVel`,
  `Papers.arxiv_2606_19681.doubleGyreVel_boundary_tangency`,
  `Papers.arxiv_2606_19681.doubleGyreVelTrunc`,
  `Papers.arxiv_2606_19681.doubleGyreVelTrunc_regularity`,
  `Papers.arxiv_2606_19681.posDef_charCovSol_doubleGyre_iso`,
  `Papers.arxiv_2606_19681.logb_anisotropy_charCovSol_doubleGyre_iso_nonneg`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 5 (Examples 1–2, lines 687–878).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ComplexOrder ENNReal InnerProductSpace Interval Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2606_19681

/-! ### 0. Two-Dimensional Rotation Matrices and Uniform Loewner Positivity Helpers -/

section Helpers

/-- Standard 2D counterclockwise rotation matrix `R(θ)`. -/
@[expose]
noncomputable def rotMat2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Unfolded definition of `rotMat2D`. -/
theorem rotMat2D_def (θ : ℝ) :
    rotMat2D θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

@[simp]
theorem rotMat2D_zero_zero (θ : ℝ) : rotMat2D θ 0 0 = Real.cos θ := rfl

@[simp]
theorem rotMat2D_zero_one (θ : ℝ) : rotMat2D θ 0 1 = -Real.sin θ := rfl

@[simp]
theorem rotMat2D_one_zero (θ : ℝ) : rotMat2D θ 1 0 = Real.sin θ := rfl

@[simp]
theorem rotMat2D_one_one (θ : ℝ) : rotMat2D θ 1 1 = Real.cos θ := rfl

/-- Orthogonality relation `R(θ) * R(θ)ᵀ = 1`. -/
theorem rotMat2D_mul_transpose (θ : ℝ) : rotMat2D θ * (rotMat2D θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Orthogonality relation `R(θ)ᵀ * R(θ) = 1`. -/
theorem rotMat2D_transpose_mul (θ : ℝ) : (rotMat2D θ)ᵀ * rotMat2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Every 2D rotation matrix `rotMat2D θ` is invertible. -/
theorem isUnit_rotMat2D (θ : ℝ) : IsUnit (rotMat2D θ) :=
  isUnit_iff_exists_inv.mpr ⟨(rotMat2D θ)ᵀ, rotMat2D_mul_transpose θ⟩

/-- Smoothness (`C^∞`) of `θ ↦ rotMat2D θ`. -/
theorem contDiff_rotMat2D (n : ℕ∞) : ContDiff ℝ n rotMat2D := by
  have hfn : rotMat2D = fun θ : ℝ ↦
      Real.cos θ • Matrix.single 0 0 (1 : ℝ) +
      (-Real.sin θ) • Matrix.single 0 1 (1 : ℝ) +
      Real.sin θ • Matrix.single 1 0 (1 : ℝ) +
      Real.cos θ • Matrix.single 1 1 (1 : ℝ) := by
    ext θ i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hfn]
  exact (((Real.contDiff_cos.of_le le_top).smul contDiff_const).add
    ((Real.contDiff_sin.neg.of_le le_top).smul contDiff_const)).add
    ((Real.contDiff_sin.of_le le_top).smul contDiff_const) |>.add
    ((Real.contDiff_cos.of_le le_top).smul contDiff_const)

/-- Loewner sandwich `cLo • 1 ≤ R(θ) diag(d₁, d₂) R(θ)ᵀ ≤ cHi • 1` from entry bounds. -/
theorem rotMat2D_diagonal_loewner_sandwich (θ d₁ d₂ cLo cHi : ℝ)
    (h1Lo : cLo ≤ d₁) (h2Lo : cLo ≤ d₂) (h1Hi : d₁ ≤ cHi) (h2Hi : d₂ ≤ cHi) :
    cLo • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        rotMat2D θ * Matrix.diagonal ![d₁, d₂] * (rotMat2D θ)ᵀ ∧
      rotMat2D θ * Matrix.diagonal ![d₁, d₂] * (rotMat2D θ)ᵀ ≤
        cHi • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  set R := rotMat2D θ
  set D := Matrix.diagonal ![d₁, d₂]
  have hRRT : R * Rᵀ = 1 := rotMat2D_mul_transpose θ
  have hc_conj : ∀ c : ℝ, R * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Rᵀ = c • 1 := fun c ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRRT]
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · have hdiag : D - cLo • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![d₁ - cLo, d₂ - cLo] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hsub : R * D * Rᵀ - cLo • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        R * Matrix.diagonal ![d₁ - cLo, d₂ - cLo] * Rᵀ := by
      rw [← hc_conj cLo, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
    rw [hsub]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal fun i : Fin 2 ↦ by
        fin_cases i
        · exact sub_nonneg.mpr h1Lo
        · exact sub_nonneg.mpr h2Lo).mul_mul_conjTranspose_same R
  · have hdiag : cHi • (1 : Matrix (Fin 2) (Fin 2) ℝ) - D =
        Matrix.diagonal ![cHi - d₁, cHi - d₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hsub : cHi • (1 : Matrix (Fin 2) (Fin 2) ℝ) - R * D * Rᵀ =
        R * Matrix.diagonal ![cHi - d₁, cHi - d₂] * Rᵀ := by
      rw [← hc_conj cHi, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
    rw [hsub]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal fun i : Fin 2 ↦ by
        fin_cases i
        · exact sub_nonneg.mpr h1Hi
        · exact sub_nonneg.mpr h2Hi).mul_mul_conjTranspose_same R

/-- Positive definiteness and eigenvalue positivity/ordering from `c • 1 ≤ M` (`c > 0`). -/
theorem posDef_and_eigenvalues₀_pos_of_smul_one_le {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hH : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hle : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M) :
    M.PosDef ∧
      0 < hH.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      hH.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hpd : M.PosDef := by
    have h1 : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hc
    have h2 : (M - c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hle
    simpa only [add_sub_cancel] using h1.add_posSemidef h2
  have hdiag : (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = Matrix.diagonal (fun _ : Fin d ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hHc : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [hdiag]; exact Matrix.isHermitian_diagonal _
  have hle_eig := hHc.eigenvalues₀_le_eigenvalues₀ hH hle
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hc_le : c ≤ hHc.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    have hmin := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin d ↦ c) (fun _ ↦ le_rfl)
    convert hmin using 2
  have hmin_pos : 0 < hH.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hc.trans_le (hc_le.trans hle_eig)
  have hmin_le_max : hH.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hH.eigenvalues₀_antitone (Fin.zero_le _)
  exact ⟨hpd, hmin_pos, hmin_le_max⟩

private lemma smul_one_le_of_rayleigh {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {c : ℝ}
    (hray : ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsubH : (A - c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  refine ⟨hsubH, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv_norm : ‖v‖ ^ 2 = star x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, sq]
  have hv_inner : ⟪v, A.toEuclideanLin v⟫_ℝ = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct_comm]
  have hquad : star x ⬝ᵥ ((A - c • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) =
      ⟪v, A.toEuclideanLin v⟫_ℝ - c * ‖v‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv_norm, hv_inner]
  rw [hquad]
  exact sub_nonneg.mpr (hray v)

/-- Uniform positive Loewner lower bound `c • 1 ≤ charCovSol u B 0 T hT.le 0 0 x₀ T` whenever
`dLo • 1 ≤ diffusionTensor B (detFlow u 0 T 0 x₀ s) s` (`dLo > 0`, `T > 0`). -/
theorem charCovSol_smul_one_le_of_loewner {d m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {K T dLo : ℝ} (hT : 0 < T) (hdLo : 0 < dLo)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc 0 T))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc 0 T ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc 0 T))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hD_lo : ∀ s ∈ Icc 0 T,
      dLo • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ diffusionTensor B (detFlow u 0 T 0 x₀ s) s) :
    ∃ c : ℝ, 0 < c ∧ c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      charCovSol u B 0 T hT.le 0 0 x₀ T := by
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let F : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ variationalMat u 0 T hT.le 0 x₀ T s
  let Finv : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ variationalMat u 0 T hT.le 0 x₀ s T
  have hFinv_cont : Continuous Finv := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_variationalMat_left ht₀ hu_cont hFu_cont hu_lip x₀ s T).continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_variationalMat_right ht₀ hu_cont hFu_cont hu_lip x₀ T s).continuousAt
  let clmInv : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Finv s)ᵀ
  have hclmInv_cont : Continuous clmInv :=
    Matrix.continuous_toEuclideanCLM.comp
      (continuous_matrix fun i j ↦ hFinv_cont.matrix_elem j i)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hclmInv_cont.norm.continuousOn
    (s := Icc 0 T)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
  have hM_bd : ∀ s ∈ Icc 0 T, ‖clmInv s‖ ≤ M := fun s hs ↦
    (le_abs_self _).trans ((hM₀ s hs).trans (le_max_left M₀ 1))
  have hgram_pt : ∀ s ∈ Icc 0 T,
      (1 / M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ F s * (F s)ᵀ := fun s hs ↦ by
    have hH : (F s * (F s)ᵀ).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    refine smul_one_le_of_rayleigh hH fun v ↦ ?_
    have hswap : (Finv s)ᵀ * (F s)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, variationalMat_mul_swap ht₀ hu_cont hFu_cont hu_lip x₀ T s,
        Matrix.transpose_one]
    have hclm_comp : (clmInv s).comp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (F s)ᵀ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      ext x i
      simp only [clmInv, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, ContinuousLinearMap.id_apply]
      change ((Finv s)ᵀ *ᵥ ((F s)ᵀ *ᵥ x.ofLp)) i = x.ofLp i
      rw [Matrix.mulVec_mulVec, hswap, Matrix.one_mulVec]
    have hv_eq : v = clmInv s ((F s)ᵀ.toEuclideanLin v) := by
      have h1 := DFunLike.congr_fun hclm_comp v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        Matrix.toEuclideanCLM_apply] using h1.symm
    have hnorm_v : ‖v‖ ≤ M * ‖(F s)ᵀ.toEuclideanLin v‖ := by
      calc ‖v‖ = ‖clmInv s ((F s)ᵀ.toEuclideanLin v)‖ := congrArg norm hv_eq
        _ ≤ ‖clmInv s‖ * ‖(F s)ᵀ.toEuclideanLin v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖(F s)ᵀ.toEuclideanLin v‖ :=
            mul_le_mul_of_nonneg_right (hM_bd s hs) (norm_nonneg _)
    have hsq_v : ‖v‖ ^ 2 ≤ M ^ 2 * ‖(F s)ᵀ.toEuclideanLin v‖ ^ 2 := by
      calc ‖v‖ ^ 2 ≤ (M * ‖(F s)ᵀ.toEuclideanLin v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2
        _ = M ^ 2 * ‖(F s)ᵀ.toEuclideanLin v‖ ^ 2 := by ring
    have hinner_sq : ‖(F s)ᵀ.toEuclideanLin v‖ ^ 2 = ⟪v, (F s * (F s)ᵀ).toEuclideanLin v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        (F s)ᵀ.inner_toEuclideanLin_toEuclideanLin 1 v
    rw [hinner_sq] at hsq_v
    rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos hM_pos)]
    linarith
  have hFF_cont : Continuous fun s ↦ F s * (F s)ᵀ :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum Finset.univ fun k _ ↦
        (hF_cont.matrix_elem i k).mul (hF_cont.matrix_elem j k)
  have hgram_int : (T / M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      ∫ s in (0 : ℝ)..T, F s * (F s)ᵀ := by
    have hconst_int : ∫ _ in (0 : ℝ)..T, ((1 / M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (T / M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul]
      congr 1; ring
    rw [← hconst_int]
    exact Matrix.intervalIntegral_le_of_le hT.le
      (continuous_const.intervalIntegrable 0 T) (hFF_cont.intervalIntegrable 0 T) hgram_pt
  have hD_cont : ContinuousOn (fun s ↦ diffusionTensor B (detFlow u 0 T 0 x₀ s) s) (Icc 0 T) := by
    have hBs : ContinuousOn (fun s ↦ B (detFlow u 0 T 0 x₀ s) s) (Icc 0 T) :=
      hB_cont.comp ((continuousOn_detFlow ht₀ hu_cont hu_lip x₀).prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_univ _, hs⟩
    rw [continuousOn_iff_continuous_domRestrict] at hBs ⊢
    exact continuous_matrix fun i j ↦ by
      simp only [Set.domRestrict_apply, diffusionTensor_apply]
      exact continuous_finsetSum Finset.univ fun k _ ↦
        (hBs.matrix_elem i k).mul (hBs.matrix_elem j k)
  have hFDF_int : IntervalIntegrable
      (fun s ↦ F s * diffusionTensor B (detFlow u 0 T 0 x₀ s) s * (F s)ᵀ) volume 0 T := by
    rw [Matrix.intervalIntegrable_iff_forall_intervalIntegrable_apply]
    intro i j
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT.le]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum Finset.univ fun l _ ↦
      (continuousOn_finsetSum Finset.univ fun r _ ↦
        (hF_cont.matrix_elem i r).continuousOn.fun_mul
          (continuousOn_pi.mp (continuousOn_pi.mp hD_cont r) l)).fun_mul
        (hF_cont.matrix_elem j l).continuousOn
  have hfn_smul : (fun s ↦ F s * (dLo • (1 : Matrix (Fin d) (Fin d) ℝ)) * (F s)ᵀ) =
      fun s ↦ dLo • (F s * (F s)ᵀ) := by
    ext s i j; simp
  have hmono := Matrix.intervalIntegral_mul_mul_transpose_mono_loewner hT.le F
    (M₁ := fun _ ↦ dLo • 1)
    (M₂ := fun s ↦ diffusionTensor B (detFlow u 0 T 0 x₀ s) s)
    (by rw [hfn_smul]; exact (hFF_cont.intervalIntegrable 0 T).smul dLo)
    hFDF_int hD_lo
  rw [hfn_smul, intervalIntegral.integral_smul] at hmono
  have hchar : charCovSol u B 0 T hT.le 0 0 x₀ T =
      ∫ s in (0 : ℝ)..T, F s * diffusionTensor B (detFlow u 0 T 0 x₀ s) s * (F s)ᵀ := by
    simp [charCovSol_def, F]
  refine ⟨dLo * (T / M ^ 2), mul_pos hdLo (div_pos hT (sq_pos_of_pos hM_pos)), ?_⟩
  rw [hchar, ← smul_smul]
  have hdiff_psd : (dLo • ((∫ s in (0 : ℝ)..T, F s * (F s)ᵀ) -
      (T / M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
    (Matrix.le_iff.mp hgram_int).smul hdLo.le
  rw [smul_sub] at hdiff_psd
  exact (Matrix.le_iff.mpr hdiff_psd).trans hmono

/-- Euclidean operator norm bound `‖M‖ ≤ 2 * ε` for a `2 × 2` real matrix whose entries satisfy
`|M i j| ≤ ε` (`ε ≥ 0`). -/
theorem norm_matrix_fin_two_le_of_entry_le {M : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ∀ i j : Fin 2, |M i j| ≤ ε) :
    ‖M‖ ≤ 2 * ε := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v‖ ^ 2 ≤ (2 * ε * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    have hrow : ∀ i : Fin 2, (∑ j : Fin 2, M i j * v j) ^ 2 ≤ (2 * ε ^ 2) * ‖v‖ ^ 2 :=
      fun i ↦ by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin 2 ↦ M i j)
          (fun j : Fin 2 ↦ v j)
        have hm : ∑ j : Fin 2, M i j ^ 2 ≤ 2 * ε ^ 2 := by
          rw [Fin.sum_univ_two]
          have h0 : M i 0 ^ 2 ≤ ε ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_nonneg hε] using hM i 0)
          have h1 : M i 1 ^ 2 ≤ ε ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_nonneg hε] using hM i 1)
          linarith
        have hv : ∑ j : Fin 2, v j ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [sq]
        rw [hv] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [Fin.sum_univ_two]
    linarith [hrow 0, hrow 1]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Lipschitz bound `|√a - √b| ≤ (2 * √c)⁻¹ * |a - b|` for `0 < c ≤ a, b`. -/
theorem abs_sqrt_sub_sqrt_le_of_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ (2 * Real.sqrt c)⁻¹ * |a - b| := by
  have ha0 : 0 ≤ a := hc.le.trans ha
  have hb0 : 0 ≤ b := hc.le.trans hb
  have hsa : Real.sqrt c ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hsum_ge : 2 * Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by linarith
  have hdiff : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1
    nlinarith [Real.mul_self_sqrt ha0, Real.mul_self_sqrt hb0]
  calc |Real.sqrt a - Real.sqrt b|
      = |a - b| * (Real.sqrt a + Real.sqrt b)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hsum_pos.ne').mpr hdiff
    _ ≤ |a - b| * (2 * Real.sqrt c)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsum_ge) (abs_nonneg _)
    _ = (2 * Real.sqrt c)⁻¹ * |a - b| := mul_comm _ _

end Helpers

/-! ### 1. Example 1: Linear Benchmark with Analytic Covariance (Section 5.1) -/

section Example1

/-- Constant linear drift matrix `A = [[0.30, 1.00], [-0.40, -0.10]]` of Example 1. -/
@[expose]
def example1DriftMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0.30, 1.00; -0.40, -0.10]

/-- Unfolded definition of `example1DriftMatrix`. -/
theorem example1DriftMatrix_def :
    example1DriftMatrix = !![0.30, 1.00; -0.40, -0.10] := rfl

/-- Constant diffusion square root `B = R(π/6) diag(1, √0.15)` of Example 1. -/
@[expose]
noncomputable def example1DiffSqrt : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat2D (Real.pi / 6) * Matrix.diagonal ![1, Real.sqrt 0.15]

/-- Unfolded definition of `example1DiffSqrt`. -/
theorem example1DiffSqrt_def :
    example1DiffSqrt = rotMat2D (Real.pi / 6) * Matrix.diagonal ![1, Real.sqrt 0.15] := rfl

/-- Constant anisotropic diffusion tensor `D = R(π/6) diag(1, 0.15) R(π/6)ᵀ` of Example 1. -/
@[expose]
noncomputable def example1DiffTensor : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat2D (Real.pi / 6) * Matrix.diagonal ![1, 0.15] * (rotMat2D (Real.pi / 6))ᵀ

/-- Unfolded definition of `example1DiffTensor`. -/
theorem example1DiffTensor_def :
    example1DiffTensor =
      rotMat2D (Real.pi / 6) * Matrix.diagonal ![1, 0.15] * (rotMat2D (Real.pi / 6))ᵀ := rfl

/-- Analytic arrival covariance `C_exact(T) = ∫₀^T exp((T - s) A) D exp((T - s) Aᵀ) ds`
of Example 1 (Section 5.1, line 748). -/
@[expose]
noncomputable def example1ExactCov (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ s in (0 : ℝ)..T,
    NormedSpace.exp ((T - s) • example1DriftMatrix) * example1DiffTensor *
      (NormedSpace.exp ((T - s) • example1DriftMatrix))ᵀ

/-- Unfolded definition of `example1ExactCov`. -/
theorem example1ExactCov_def (T : ℝ) :
    example1ExactCov T =
      ∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • example1DriftMatrix) * example1DiffTensor *
          (NormedSpace.exp ((T - s) • example1DriftMatrix))ᵀ := rfl

/-- `diffusionTensor` of `example1DiffSqrt` equals `example1DiffTensor` everywhere. -/
@[simp]
theorem diffusionTensor_example1DiffSqrt (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    diffusionTensor (fun _ _ ↦ example1DiffSqrt) x t = example1DiffTensor := by
  rw [diffusionTensor_def, example1DiffSqrt_def, example1DiffTensor_def, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
    ← Matrix.mul_assoc]
  congr 1
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 0.15)]

/-- Uniform Loewner sandwich `0.15 • 1 ≤ example1DiffTensor ≤ 1 • 1`. -/
theorem example1DiffTensor_loewner_sandwich :
    (0.15 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ example1DiffTensor ∧
      example1DiffTensor ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [example1DiffTensor_def]
  exact rotMat2D_diagonal_loewner_sandwich (Real.pi / 6) 1 0.15 0.15 1
    (by norm_num) le_rfl le_rfl (by norm_num)

/-- General Duhamel integral identity for `charCovSol` in Example 1 from initial time `t₀`. -/
theorem charCovSol_example1_from_eq {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
        (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 x₀ T =
      ∫ s in t₀..T,
        NormedSpace.exp ((T - s) • example1DriftMatrix) * example1DiffTensor *
          (NormedSpace.exp ((T - s) • example1DriftMatrix))ᵀ := by
  rw [charCovSol_def, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [variationalMat_const hab t₀ x₀ (fun y τ _ ↦ jacMatrix_linearVelocity _ _ y τ) T s,
    diffusionTensor_example1DiffSqrt]

/-- Exact equality of `charCovSol` with `example1ExactCov` for initial time `t₀ = 0`. -/
theorem charCovSol_example1_eq {b : ℝ} (hb : 0 ≤ b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
        (fun _ _ ↦ example1DiffSqrt) 0 b hb 0 0 x₀ T =
      example1ExactCov T :=
  charCovSol_example1_from_eq hb 0 x₀ T

/-- Spatial independence of the characteristic covariance across initial points `x₀, y₀`. -/
theorem charCovSol_example1_spatial_indep {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
        (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 x₀ T =
      charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
        (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 y₀ T := by
  rw [charCovSol_example1_from_eq hab t₀ x₀ T, charCovSol_example1_from_eq hab t₀ y₀ T]

/-- Spatial constancy of `momentVFTLE` across initial points `x₀, y₀` in Example 1. -/
theorem momentVFTLE_example1_spatial_const {a b : ℝ} (hab : a ≤ b) (t₀ ε : ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    momentVFTLE ε
        (charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
          (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 x₀ T) T =
      momentVFTLE ε
        (charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
          (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 y₀ T) T := by
  rw [charCovSol_example1_spatial_indep hab t₀ x₀ y₀ T]

/-- Spatial constancy of `normalizedMomentVFTLE` across initial points `x₀, y₀` in Example 1. -/
theorem normalizedMomentVFTLE_example1_spatial_const {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    normalizedMomentVFTLE
        (charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
          (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 x₀ T) T =
      normalizedMomentVFTLE
        (charCovSol (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
          (fun _ _ ↦ example1DiffSqrt) a b hab t₀ 0 y₀ T) T := by
  rw [charCovSol_example1_spatial_indep hab t₀ x₀ y₀ T]

/-- `example1ExactCov` solves the characteristic matrix Lyapunov ODE on `[0, b]` with zero
initial covariance. -/
theorem isCharacteristicCovSolution_example1ExactCov {b : ℝ} (hb : 0 ≤ b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsCharacteristicCovSolution
      (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
      (fun _ _ ↦ example1DiffSqrt) 0 b hb 0 0 x₀ example1ExactCov := by
  let u := linearVelocity (fun _ : ℝ ↦ example1DriftMatrix)
    (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
  let B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ example1DiffSqrt
  obtain ⟨K, hK⟩ := exists_lipschitz_linearVelocity
    (A := fun _ : ℝ ↦ example1DriftMatrix) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
    (continuousOn_const (s := Icc 0 b))
  have hsol := isCharacteristicCovSolution_charCovSol (u := u) (B := B)
    (a := 0) (b := b) ⟨le_rfl, hb⟩
    (continuousOn_uncurry_linearVelocity continuousOn_const continuousOn_const)
    (continuousOn_fderiv_linearVelocity _ continuousOn_const)
    hK continuousOn_const 0 x₀
  have hfn : charCovSol u B 0 b hb 0 0 x₀ = example1ExactCov :=
    funext fun T ↦ charCovSol_example1_eq hb x₀ T
  rwa [hfn] at hsol

/-- **Unconditional non-degenerate PDE witness (Section 3.2 & Section 5.1)**: the spatially
constant Example 1 covariance `Q(x, t) = example1ExactCov t` solves the Eulerian covariance
transport PDE `IsEulerianCovPDESolution` on `ℝ² × [0, b]` for the nonzero linear drift
`u(x, t) = example1DriftMatrix * x` and anisotropic diffusion `example1DiffSqrt`. -/
theorem isEulerianCovPDESolution_example1ExactCov {b : ℝ} (hb : 0 ≤ b) :
    IsEulerianCovPDESolution
      (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
      (fun _ _ ↦ example1DiffSqrt) 0 b 0 (fun _ ↦ 0) (fun _ t ↦ example1ExactCov t) := by
  let u := linearVelocity (fun _ : ℝ ↦ example1DriftMatrix)
    (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
  let B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ example1DiffSqrt
  have hchar := isCharacteristicCovSolution_example1ExactCov hb 0
  refine ⟨hchar.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2, fun _ ↦ hchar.init,
    fun x t ht ↦ ?_⟩
  have hderiv := hchar.hasDerivAt t ht
  let rhs : Matrix (Fin 2) (Fin 2) ℝ :=
    example1DriftMatrix * example1ExactCov t +
    example1ExactCov t * example1DriftMatrixᵀ +
    example1DiffTensor
  have hderiv' : HasDerivAt example1ExactCov rhs t := by
    have hgen : variationalGen u 0 b hb 0 0 t = example1DriftMatrix := by
      rw [variationalGen_of_mem u hb 0 0 (Ioo_subset_Icc_self ht)]
      simp [u, jacMatrix_linearVelocity]
    have hD : diffusionTensor B (detFlow u 0 b 0 0 t) t = example1DiffTensor :=
      diffusionTensor_example1DiffSqrt _ t
    change HasDerivAt example1ExactCov
      (variationalGen u 0 b hb 0 0 t * example1ExactCov t +
        example1ExactCov t * (variationalGen u 0 b hb 0 0 t)ᵀ +
        diffusionTensor B (detFlow u 0 b 0 0 t) t) t at hderiv
    simpa only [rhs, hgen, hD] using hderiv
  have hcomp := HasFDerivAt.comp (x, t) (g := example1ExactCov) hderiv'.hasFDerivAt
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt
  let DQ_t : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight rhs
  refine ⟨(0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ), DQ_t, ?_,
    by simp [DQ_t, rhs]⟩
  have hcoprod : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ).coprod DQ_t =
      (ContinuousLinearMap.toSpanSingleton ℝ rhs).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ Matrix.ext fun i j ↦ by simp [DQ_t]
  change HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ example1ExactCov p.2)
    ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ).coprod DQ_t) (x, t)
  rw [hcoprod]
  exact hcomp

/-- **Unconditional non-degenerate 2D component PDE witness (Section 3.2 & Section 5.1)**:
the three independent entries of `example1ExactCov t` satisfy `IsEulerianCov2DSolution` on
`ℝ² × [0, b]`. -/
theorem isEulerianCov2DSolution_example1ExactCov {b : ℝ} (hb : 0 ≤ b) :
    IsEulerianCov2DSolution
      (linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0))
      (fun _ _ ↦ example1DiffSqrt) 0 b 0
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ t ↦ example1ExactCov t 0 0) (fun _ t ↦ example1ExactCov t 0 1)
      (fun _ t ↦ example1ExactCov t 1 1) := by
  have hsymm : ∀ (x : EuclideanSpace ℝ (Fin 2)), ∀ t ∈ Icc (0 : ℝ) b,
      (example1ExactCov t).IsSymm := fun x t _ ↦ by
    rw [← charCovSol_example1_eq hb x t]
    exact isSymm_charCovSol _ _ 0 b hb 0 Matrix.isSymm_zero x t
  exact (isEulerianCovPDESolution_fin_two_iff _ _ ⟨le_rfl, hb⟩
    (fun _ ↦ Matrix.isSymm_zero) hsymm).mp (isEulerianCovPDESolution_example1ExactCov hb)

/-- Strict positive definiteness of `example1ExactCov T` for every `T > 0`. -/
theorem posDef_example1ExactCov {T : ℝ} (hT : 0 < T) : (example1ExactCov T).PosDef := by
  let u := linearVelocity (fun _ : ℝ ↦ example1DriftMatrix)
    (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
  let B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ example1DiffSqrt
  obtain ⟨K, hK⟩ := exists_lipschitz_linearVelocity
    (A := fun _ : ℝ ↦ example1DriftMatrix) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
    (continuousOn_const (s := Icc 0 T))
  obtain ⟨c, hc, hle⟩ := charCovSol_smul_one_le_of_loewner (u := u) (B := B) hT
    (by norm_num : (0 : ℝ) < 0.15)
    (continuousOn_uncurry_linearVelocity continuousOn_const continuousOn_const)
    (continuousOn_fderiv_linearVelocity _ continuousOn_const)
    hK continuousOn_const 0 fun s _ ↦ by
      rw [diffusionTensor_example1DiffSqrt]
      exact example1DiffTensor_loewner_sandwich.1
  rw [← charCovSol_example1_eq hT.le 0 T]
  exact (posDef_and_eigenvalues₀_pos_of_smul_one_le
    (isHermitian_charCovSol u B 0 T hT.le 0 Matrix.isSymm_zero 0 T) hc hle).1

/-- Strict positivity and ordering `0 < λ_min(C_exact(T)) ≤ λ_max(C_exact(T))` for `T > 0`. -/
theorem eigenvalues₀_example1ExactCov_pos {T : ℝ} (hT : 0 < T)
    (hH : (example1ExactCov T).IsHermitian) :
    0 < hH.eigenvalues₀ ⟨1, by decide⟩ ∧
      hH.eigenvalues₀ ⟨1, by decide⟩ ≤ hH.eigenvalues₀ ⟨0, by decide⟩ := by
  have hpd := posDef_example1ExactCov hT
  have hmin_pos : 0 < hH.eigenvalues₀ ⟨1, by decide⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    rw [← hH.eigenvalues_apply_equivOfCardEq ⟨1, by decide⟩]
    exact hpd.eigenvalues_pos (e ⟨1, by decide⟩)
  exact ⟨hmin_pos, hH.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)⟩

/-- Exact SDE arrival covariance recovery `Cov(X_T) = example1ExactCov T` for any strong solution
`X` of the Example 1 linear stochastic system on `[0, b]`. -/
theorem covMatrix_example1_sde_eq_exactCov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, (∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)))
    {b : ℝ} (hb : 0 ≤ b) (x₀ : EuclideanSpace ℝ (Fin 2))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsMultiSDESolution ℱ W P hW x₀
      (fun τ x ↦ linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0) x
        (Set.projIcc 0 b hb τ))
      (fun _ _ ↦ example1DiffSqrt) X)
    {T : ℝ≥0} (hT : (T : ℝ) ≤ b) :
    TauCeti.covMatrix (P.map (X T)) = example1ExactCov T := by
  have hcov := covMatrix_linear_sde_eq_charCovSol hW_cont hb
    (A := fun _ ↦ example1DriftMatrix) (a := fun _ ↦ 0) (B₀ := fun _ ↦ example1DiffSqrt)
    continuousOn_const continuousOn_const continuousOn_const x₀ hX hT
  exact hcov.trans (charCovSol_example1_eq hb x₀ T)

/-- Unconditional existence and exact covariance recovery for the Example 1 linear SDE on
`MultiWienerSpace (Fin 2)` (in particular at the paper's benchmark horizon `T = 5`). -/
theorem example1_multiWiener_covMatrix_eq (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0) :
    let b_sde : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ example1DriftMatrix.toEuclideanLin x
    let σ_sde : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ ↦ example1DiffSqrt
    let X := sdePicardSolMultiWiener x₀ b_sde σ_sde
    IsMultiSDESolution (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2)) isFilteredIndepPreBrownian_multiWienerCoord
        x₀ b_sde σ_sde X ∧
      TauCeti.covMatrix ((multiWienerMeasure (Fin 2)).map (X T)) = example1ExactCov T := by
  intro b_sde σ_sde X
  have hb_cont : Continuous (uncurry b_sde) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) example1DriftMatrix).continuous.comp continuous_snd
  have hσ_cont : ∀ i k : Fin 2,
      Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦ σ_sde p.1 p.2 i k :=
    fun _ _ ↦ continuous_const
  let opN := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) example1DriftMatrix‖
  have hLip : ∀ T₀ : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T₀, ∀ x y,
      ‖b_sde t x - b_sde t y‖ ^ 2 + ∑ i, ∑ k, (σ_sde t x i k - σ_sde t y i k) ^ 2 ≤
        L * ‖x - y‖ ^ 2 := fun _ ↦ ⟨opN ^ 2, sq_nonneg _, fun t _ x y ↦ by
    have hdiff : b_sde t x - b_sde t y =
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) example1DriftMatrix) (x - y) := by
      simp [b_sde, Matrix.toEuclideanCLM_apply, map_sub]
    have hnorm : ‖b_sde t x - b_sde t y‖ ≤ opN * ‖x - y‖ := by
      rw [hdiff]; exact ContinuousLinearMap.le_opNorm _ _
    simp only [σ_sde, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    calc ‖b_sde t x - b_sde t y‖ ^ 2 ≤ (opN * ‖x - y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = opN ^ 2 * ‖x - y‖ ^ 2 := by ring⟩
  have hX : IsMultiSDESolution (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
      (multiWienerMeasure (Fin 2)) isFilteredIndepPreBrownian_multiWienerCoord
      x₀ b_sde σ_sde X :=
    isMultiSDESolution_sdePicardSolMultiWiener x₀ b_sde σ_sde hb_cont hσ_cont hLip
  refine ⟨hX, ?_⟩
  have hX' : IsMultiSDESolution (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
      (multiWienerMeasure (Fin 2)) isFilteredIndepPreBrownian_multiWienerCoord x₀
      (fun τ x ↦ linearVelocity (fun _ ↦ example1DriftMatrix) (fun _ ↦ 0) x
        (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ))
      (fun _ _ ↦ example1DiffSqrt) X := by
    convert hX using 2
    ext τ x
    simp [linearVelocity_def, b_sde]
  exact covMatrix_example1_sde_eq_exactCov
    (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω) T.coe_nonneg x₀ hX' le_rfl

end Example1

/-! ### 2. Example 2: Double-Gyre Flow with Isotropic Diffusion (Section 5.2) -/

section Example2

/-- Standard double-gyre amplitude `A = 0.1` (Section 5.2, line 833). -/
@[expose]
def dgA : ℝ := 0.1

/-- Standard double-gyre gyre-oscillation amplitude `ε_g = 0.1` (Section 5.2, line 833). -/
@[expose]
def dgEps : ℝ := 0.1

/-- Standard double-gyre angular frequency `ω = 2π / 10` (Section 5.2, line 833). -/
@[expose]
noncomputable def dgOmega : ℝ := 2 * Real.pi / 10

/-- Time-modulated spatial polynomial `f(x, t) = ε_g sin(ω t) x² + (1 - 2 ε_g sin(ω t)) x`. -/
@[expose]
noncomputable def dgPolyF (eg ω x t : ℝ) : ℝ :=
  eg * Real.sin (ω * t) * x ^ 2 + (1 - 2 * eg * Real.sin (ω * t)) * x

/-- Unfolded definition of `dgPolyF`. -/
theorem dgPolyF_def (eg ω x t : ℝ) :
    dgPolyF eg ω x t = eg * Real.sin (ω * t) * x ^ 2 + (1 - 2 * eg * Real.sin (ω * t)) * x := rfl

/-- Spatial derivative `∂_x f(x, t) = 2 ε_g sin(ω t) x + (1 - 2 ε_g sin(ω t))`. -/
@[expose]
noncomputable def dgPolyFDerivX (eg ω x t : ℝ) : ℝ :=
  2 * eg * Real.sin (ω * t) * x + (1 - 2 * eg * Real.sin (ω * t))

/-- Unfolded definition of `dgPolyFDerivX`. -/
theorem dgPolyFDerivX_def (eg ω x t : ℝ) :
    dgPolyFDerivX eg ω x t = 2 * eg * Real.sin (ω * t) * x + (1 - 2 * eg * Real.sin (ω * t)) :=
  rfl

@[simp]
theorem dgPolyF_zero (eg ω t : ℝ) : dgPolyF eg ω 0 t = 0 := by simp [dgPolyF_def]

@[simp]
theorem dgPolyF_two (eg ω t : ℝ) : dgPolyF eg ω 2 t = 2 := by simp [dgPolyF_def]; ring

/-- Double-gyre stream function `ψ(x, y, t) = A sin(π f(x, t)) sin(π y)`. -/
@[expose]
noncomputable def doubleGyreStream (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  A * Real.sin (Real.pi * dgPolyF eg ω (p 0) t) * Real.sin (Real.pi * p 1)

/-- Unfolded definition of `doubleGyreStream`. -/
theorem doubleGyreStream_def (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreStream A eg ω p t =
      A * Real.sin (Real.pi * dgPolyF eg ω (p 0) t) * Real.sin (Real.pi * p 1) := rfl

/-- Double-gyre Hamiltonian velocity field `u = (-∂_y ψ, ∂_x ψ)ᵀ`. -/
@[expose]
noncomputable def doubleGyreVel (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    -(A * Real.pi * Real.sin (Real.pi * dgPolyF eg ω (p 0) t) * Real.cos (Real.pi * p 1)),
    A * Real.pi * dgPolyFDerivX eg ω (p 0) t *
      Real.cos (Real.pi * dgPolyF eg ω (p 0) t) * Real.sin (Real.pi * p 1)
  ]

/-- Unfolded definition of `doubleGyreVel`. -/
theorem doubleGyreVel_def (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreVel A eg ω p t = WithLp.toLp 2 ![
      -(A * Real.pi * Real.sin (Real.pi * dgPolyF eg ω (p 0) t) * Real.cos (Real.pi * p 1)),
      A * Real.pi * dgPolyFDerivX eg ω (p 0) t *
        Real.cos (Real.pi * dgPolyF eg ω (p 0) t) * Real.sin (Real.pi * p 1)
    ] := rfl

@[simp]
theorem doubleGyreVel_zero (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreVel A eg ω p t 0 =
      -(A * Real.pi * Real.sin (Real.pi * dgPolyF eg ω (p 0) t) * Real.cos (Real.pi * p 1)) := rfl

@[simp]
theorem doubleGyreVel_one (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreVel A eg ω p t 1 =
      A * Real.pi * dgPolyFDerivX eg ω (p 0) t *
        Real.cos (Real.pi * dgPolyF eg ω (p 0) t) * Real.sin (Real.pi * p 1) := rfl

/-- Exact `x`-derivative of `dgPolyF`. -/
theorem hasDerivAt_dgPolyF (eg ω x t : ℝ) :
    HasDerivAt (fun r ↦ dgPolyF eg ω r t) (dgPolyFDerivX eg ω x t) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ eg * Real.sin (ω * t) * r ^ 2)
      (eg * Real.sin (ω * t) * (2 * x)) x := by
    simpa [pow_one] using ((hasDerivAt_id x).pow 2).const_mul (eg * Real.sin (ω * t))
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 - 2 * eg * Real.sin (ω * t)) * r)
      (1 - 2 * eg * Real.sin (ω * t)) x := by
    simpa using (hasDerivAt_id x).const_mul (1 - 2 * eg * Real.sin (ω * t))
  refine (h1.add h2).congr_deriv ?_
  rw [dgPolyFDerivX_def]; ring

/-- Exact `x`-derivative of `dgPolyFDerivX`. -/
theorem hasDerivAt_dgPolyFDerivX (eg ω x t : ℝ) :
    HasDerivAt (fun r ↦ dgPolyFDerivX eg ω r t) (2 * eg * Real.sin (ω * t)) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * eg * Real.sin (ω * t) * r)
      (2 * eg * Real.sin (ω * t)) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * eg * Real.sin (ω * t))
  simpa [dgPolyFDerivX_def] using h1.add_const (1 - 2 * eg * Real.sin (ω * t))

/-- Exact `x`-partial derivative of the double-gyre stream function `∂_x ψ = u₂`. -/
theorem hasDerivAt_doubleGyreStream_x (A eg ω x y t : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreStream A eg ω (WithLp.toLp 2 ![r, y]) t)
      (doubleGyreVel A eg ω (WithLp.toLp 2 ![x, y]) t 1) x := by
  have harg : HasDerivAt (fun r ↦ Real.pi * dgPolyF eg ω r t)
      (Real.pi * dgPolyFDerivX eg ω x t) x :=
    (hasDerivAt_dgPolyF eg ω x t).const_mul Real.pi
  have hsin : HasDerivAt (fun r ↦ Real.sin (Real.pi * dgPolyF eg ω r t))
      (Real.cos (Real.pi * dgPolyF eg ω x t) * (Real.pi * dgPolyFDerivX eg ω x t)) x :=
    harg.sin
  refine ((hsin.const_mul A).mul_const (Real.sin (Real.pi * y))).congr_deriv ?_
  simp only [doubleGyreVel_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact `y`-partial derivative of the double-gyre stream function `∂_y ψ = -u₁`. -/
theorem hasDerivAt_doubleGyreStream_y (A eg ω x y t : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreStream A eg ω (WithLp.toLp 2 ![x, r]) t)
      (-doubleGyreVel A eg ω (WithLp.toLp 2 ![x, y]) t 0) y := by
  have harg : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  have hsin : HasDerivAt (fun r ↦ Real.sin (Real.pi * r)) (Real.cos (Real.pi * y) * Real.pi) y :=
    harg.sin
  refine (hsin.const_mul (A * Real.sin (Real.pi * dgPolyF eg ω x t))).congr_deriv ?_
  simp only [doubleGyreVel_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact `x`-partial derivative `∂_x u₁` of the first velocity component. -/
theorem hasDerivAt_doubleGyreVel_zero_x (A eg ω x y t : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreVel A eg ω (WithLp.toLp 2 ![r, y]) t 0)
      (-(A * Real.pi ^ 2 * dgPolyFDerivX eg ω x t *
        Real.cos (Real.pi * dgPolyF eg ω x t) * Real.cos (Real.pi * y))) x := by
  have hsin : HasDerivAt (fun r ↦ Real.sin (Real.pi * dgPolyF eg ω r t))
      (Real.cos (Real.pi * dgPolyF eg ω x t) * (Real.pi * dgPolyFDerivX eg ω x t)) x :=
    ((hasDerivAt_dgPolyF eg ω x t).const_mul Real.pi).sin
  refine ((hsin.const_mul (A * Real.pi)).mul_const (Real.cos (Real.pi * y))).neg.congr_deriv ?_
  ring

/-- Exact `y`-partial derivative `∂_y u₁` of the first velocity component. -/
theorem hasDerivAt_doubleGyreVel_zero_y (A eg ω x y t : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreVel A eg ω (WithLp.toLp 2 ![x, r]) t 0)
      (A * Real.pi ^ 2 * Real.sin (Real.pi * dgPolyF eg ω x t) * Real.sin (Real.pi * y)) y := by
  have hcos : HasDerivAt (fun r ↦ Real.cos (Real.pi * r))
      (-(Real.sin (Real.pi * y) * Real.pi)) y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi |>.cos
  refine (hcos.const_mul (A * Real.pi * Real.sin (Real.pi * dgPolyF eg ω x t))).neg.congr_deriv ?_
  ring

/-- Exact `x`-partial derivative `∂_x u₂` of the second velocity component. -/
theorem hasDerivAt_doubleGyreVel_one_x (A eg ω x y t : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreVel A eg ω (WithLp.toLp 2 ![r, y]) t 1)
      ((A * Real.pi * (2 * eg * Real.sin (ω * t)) * Real.cos (Real.pi * dgPolyF eg ω x t) -
        A * Real.pi ^ 2 * (dgPolyFDerivX eg ω x t) ^ 2 *
          Real.sin (Real.pi * dgPolyF eg ω x t)) * Real.sin (Real.pi * y)) x := by
  have hfx := hasDerivAt_dgPolyFDerivX eg ω x t
  have hcos : HasDerivAt (fun r ↦ Real.cos (Real.pi * dgPolyF eg ω r t))
      (-Real.sin (Real.pi * dgPolyF eg ω x t) * (Real.pi * dgPolyFDerivX eg ω x t)) x :=
    ((hasDerivAt_dgPolyF eg ω x t).const_mul Real.pi).cos
  have hprod := (hfx.const_mul (A * Real.pi)).mul hcos
  refine (hprod.mul_const (Real.sin (Real.pi * y))).congr_deriv ?_
  ring

/-- Exact `y`-partial derivative `∂_y u₂` of the second velocity component. -/
theorem hasDerivAt_doubleGyreVel_one_y (A eg ω x y t : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreVel A eg ω (WithLp.toLp 2 ![x, r]) t 1)
      (A * Real.pi ^ 2 * dgPolyFDerivX eg ω x t *
        Real.cos (Real.pi * dgPolyF eg ω x t) * Real.cos (Real.pi * y)) y := by
  have hsin : HasDerivAt (fun r ↦ Real.sin (Real.pi * r)) (Real.cos (Real.pi * y) * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi |>.sin
  refine (hsin.const_mul (A * Real.pi * dgPolyFDerivX eg ω x t *
    Real.cos (Real.pi * dgPolyF eg ω x t))).congr_deriv ?_
  ring

/-- Smoothness (`C^∞`) of the uncurried double-gyre velocity field
`(p, t) ↦ doubleGyreVel A eg ω p t`. -/
theorem contDiff_uncurry_doubleGyreVel (A eg ω : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (uncurry (doubleGyreVel A eg ω)) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let px : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let py : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let pt : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hpx : ContDiff ℝ (n : WithTop ℕ∞) px := px.contDiff
  have hpy : ContDiff ℝ (n : WithTop ℕ∞) py := py.contDiff
  have hpt : ContDiff ℝ (n : WithTop ℕ∞) pt := pt.contDiff
  have hsin_wt : ContDiff ℝ (n : WithTop ℕ∞) (fun q ↦ Real.sin (ω * pt q)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hpt)
  have hf : ContDiff ℝ (n : WithTop ℕ∞) (fun q ↦ dgPolyF eg ω (px q) (pt q)) :=
    ((contDiff_const.mul hsin_wt).mul (hpx.pow 2)).add
      ((contDiff_const.sub ((contDiff_const.mul hsin_wt))).mul hpx)
  have hfx : ContDiff ℝ (n : WithTop ℕ∞) (fun q ↦ dgPolyFDerivX eg ω (px q) (pt q)) :=
    ((contDiff_const.mul hsin_wt).mul hpx).add
      (contDiff_const.sub (contDiff_const.mul hsin_wt))
  have hc0 : ContDiff ℝ (n : WithTop ℕ∞) (fun q ↦
      -(A * Real.pi * Real.sin (Real.pi * dgPolyF eg ω (px q) (pt q)) *
        Real.cos (Real.pi * py q))) :=
    (((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hf))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul hpy)))).neg
  have hc1 : ContDiff ℝ (n : WithTop ℕ∞) (fun q ↦
      A * Real.pi * dgPolyFDerivX eg ω (px q) (pt q) *
        Real.cos (Real.pi * dgPolyF eg ω (px q) (pt q)) * Real.sin (Real.pi * py q)) :=
    (((contDiff_const.mul hfx).mul (Real.contDiff_cos.comp (contDiff_const.mul hf))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hpy)))
  have hvec : ContDiff ℝ (n : WithTop ℕ∞)
      (fun (q : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2) ↦
        doubleGyreVel A eg ω q.1 q.2 i) := by
    rw [contDiff_pi]; intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hfull : uncurry (doubleGyreVel A eg ω) =
      e ∘ (fun (q : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2) ↦
        doubleGyreVel A eg ω q.1 q.2 i) := by
    ext q i
    simp [e, uncurry]
  rw [hfull]
  exact e.contDiff.comp hvec

/-- `C^2` smoothness of `uncurry (doubleGyreVel A eg ω)`. -/
theorem contDiff_two_doubleGyreVel (A eg ω : ℝ) :
    ContDiff ℝ 2 (uncurry (doubleGyreVel A eg ω)) :=
  contDiff_uncurry_doubleGyreVel A eg ω 2

/-- For fixed `t`, `p ↦ doubleGyreVel A eg ω p t` is `C^n` for every `n : ℕ∞`. -/
theorem contDiff_doubleGyreVel (A eg ω t : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun p ↦ doubleGyreVel A eg ω p t) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let px : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let py : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hpx : ContDiff ℝ (n : WithTop ℕ∞) px := px.contDiff
  have hpy : ContDiff ℝ (n : WithTop ℕ∞) py := py.contDiff
  have hf : ContDiff ℝ (n : WithTop ℕ∞) (fun p ↦ dgPolyF eg ω (px p) t) :=
    (contDiff_const.mul (hpx.pow 2)).add (contDiff_const.mul hpx)
  have hfx : ContDiff ℝ (n : WithTop ℕ∞) (fun p ↦ dgPolyFDerivX eg ω (px p) t) :=
    (contDiff_const.mul hpx).add contDiff_const
  have hc0 : ContDiff ℝ (n : WithTop ℕ∞) (fun p ↦
      -(A * Real.pi * Real.sin (Real.pi * dgPolyF eg ω (px p) t) *
        Real.cos (Real.pi * py p))) :=
    (((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hf))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul hpy)))).neg
  have hc1 : ContDiff ℝ (n : WithTop ℕ∞) (fun p ↦
      A * Real.pi * dgPolyFDerivX eg ω (px p) t *
        Real.cos (Real.pi * dgPolyF eg ω (px p) t) * Real.sin (Real.pi * py p)) :=
    (((contDiff_const.mul hfx).mul (Real.contDiff_cos.comp (contDiff_const.mul hf))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hpy)))
  have hvec : ContDiff ℝ (n : WithTop ℕ∞)
      (fun (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ doubleGyreVel A eg ω p t i) := by
    rw [contDiff_pi]; intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hfull : (fun p ↦ doubleGyreVel A eg ω p t) =
      e ∘ (fun (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ doubleGyreVel A eg ω p t i) := by
    ext p i
    simp [e]
  rw [hfull]
  exact e.contDiff.comp hvec

private lemma fderiv_euclideanFin2_single_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hg_diff : DifferentiableAt ℝ g p) {d₀ : ℝ}
    (hd₀ : HasDerivAt (fun r ↦ g (WithLp.toLp 2 ![r, p 1])) d₀ (p 0)) :
    fderiv ℝ g p (EuclideanSpace.single 0 1) = d₀ := by
  have hline : HasFDerivAt (fun r : ℝ ↦ p + r • EuclideanSpace.single (0 : Fin 2) 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) 1)) 0 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 2) 1)).const_add p :
      HasDerivAt (fun r : ℝ ↦ p + r • EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) 0).hasFDerivAt
  have hp0 : p = p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by simp
  have hg0 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) :=
    hp0 ▸ hg_diff.hasFDerivAt
  have h1 := hg0.comp (0 : ℝ) hline
  have hshift : HasFDerivAt (fun r : ℝ ↦ p 0 + r)
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) 0 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0) :
      HasDerivAt (fun r : ℝ ↦ p 0 + r) 1 0).hasFDerivAt
  have h0eq : p 0 = p 0 + (0 : ℝ) := by simp
  have hd₀' : HasFDerivAt (fun r ↦ g (WithLp.toLp 2 ![r, p 1]))
      (ContinuousLinearMap.toSpanSingleton ℝ d₀) (p 0 + (0 : ℝ)) :=
    h0eq ▸ hd₀.hasFDerivAt
  have h2 := hd₀'.comp (0 : ℝ) hshift
  have heq : (g ∘ fun r : ℝ ↦ p + r • EuclideanSpace.single (0 : Fin 2) 1) =
      ((fun r ↦ g (WithLp.toLp 2 ![r, p 1])) ∘ fun r : ℝ ↦ p 0 + r) := by
    ext r; simp only [Function.comp_apply]; congr 1; ext i; fin_cases i <;> simp
  rw [heq] at h1
  have huniq := DFunLike.congr_fun (h1.unique h2) 1
  simpa [ContinuousLinearMap.comp_apply] using huniq

private lemma fderiv_euclideanFin2_single_one {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hg_diff : DifferentiableAt ℝ g p) {d₁ : ℝ}
    (hd₁ : HasDerivAt (fun r ↦ g (WithLp.toLp 2 ![p 0, r])) d₁ (p 1)) :
    fderiv ℝ g p (EuclideanSpace.single 1 1) = d₁ := by
  have hline : HasFDerivAt (fun r : ℝ ↦ p + r • EuclideanSpace.single (1 : Fin 2) 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (1 : Fin 2) 1)) 0 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 2) 1)).const_add p :
      HasDerivAt (fun r : ℝ ↦ p + r • EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1) 0).hasFDerivAt
  have hp1 : p = p + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by simp
  have hg0 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) :=
    hp1 ▸ hg_diff.hasFDerivAt
  have h1 := hg0.comp (0 : ℝ) hline
  have hshift : HasFDerivAt (fun r : ℝ ↦ p 1 + r)
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) 0 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1) :
      HasDerivAt (fun r : ℝ ↦ p 1 + r) 1 0).hasFDerivAt
  have h1eq : p 1 = p 1 + (0 : ℝ) := by simp
  have hd₁' : HasFDerivAt (fun r ↦ g (WithLp.toLp 2 ![p 0, r]))
      (ContinuousLinearMap.toSpanSingleton ℝ d₁) (p 1 + (0 : ℝ)) :=
    h1eq ▸ hd₁.hasFDerivAt
  have h2 := hd₁'.comp (0 : ℝ) hshift
  have heq : (g ∘ fun r : ℝ ↦ p + r • EuclideanSpace.single (1 : Fin 2) 1) =
      ((fun r ↦ g (WithLp.toLp 2 ![p 0, r])) ∘ fun r : ℝ ↦ p 1 + r) := by
    ext r; simp only [Function.comp_apply]; congr 1; ext i; fin_cases i <;> simp
  rw [heq] at h1
  have huniq := DFunLike.congr_fun (h1.unique h2) 1
  simpa [ContinuousLinearMap.comp_apply] using huniq

/-- Exact Jacobian matrix entries of `doubleGyreVel A eg ω · t` at `p`. -/
theorem jacMatrix_doubleGyreVel (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    jacMatrix (fun q ↦ doubleGyreVel A eg ω q t) p =
      !![-(A * Real.pi ^ 2 * dgPolyFDerivX eg ω (p 0) t *
            Real.cos (Real.pi * dgPolyF eg ω (p 0) t) * Real.cos (Real.pi * p 1)),
          A * Real.pi ^ 2 * Real.sin (Real.pi * dgPolyF eg ω (p 0) t) * Real.sin (Real.pi * p 1);
         (A * Real.pi * (2 * eg * Real.sin (ω * t)) * Real.cos (Real.pi * dgPolyF eg ω (p 0) t) -
            A * Real.pi ^ 2 * (dgPolyFDerivX eg ω (p 0) t) ^ 2 *
              Real.sin (Real.pi * dgPolyF eg ω (p 0) t)) * Real.sin (Real.pi * p 1),
          A * Real.pi ^ 2 * dgPolyFDerivX eg ω (p 0) t *
            Real.cos (Real.pi * dgPolyF eg ω (p 0) t) * Real.cos (Real.pi * p 1)] := by
  have hdiff : Differentiable ℝ (fun q ↦ doubleGyreVel A eg ω q t) :=
    (contDiff_doubleGyreVel A eg ω t 1).differentiable one_ne_zero
  have hd0 : DifferentiableAt ℝ (fun q ↦ doubleGyreVel A eg ω q t 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp p (hdiff p)
  have hd1 : DifferentiableAt ℝ (fun q ↦ doubleGyreVel A eg ω q t 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp p (hdiff p)
  ext i j
  rw [jacMatrix_apply]
  have hproj : ∀ (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun q ↦ doubleGyreVel A eg ω q t) p v k =
        fderiv ℝ (fun q ↦ doubleGyreVel A eg ω q t k) p v := fun k v ↦ by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).hasFDerivAt.comp p
      (hdiff p).hasFDerivAt
    exact (DFunLike.congr_fun hcomp.fderiv v).symm
  rw [hproj i (EuclideanSpace.single j 1)]
  fin_cases i <;> fin_cases j
  · exact fderiv_euclideanFin2_single_zero hd0
      (hasDerivAt_doubleGyreVel_zero_x A eg ω (p 0) (p 1) t)
  · exact fderiv_euclideanFin2_single_one hd0
      (hasDerivAt_doubleGyreVel_zero_y A eg ω (p 0) (p 1) t)
  · exact fderiv_euclideanFin2_single_zero hd1
      (hasDerivAt_doubleGyreVel_one_x A eg ω (p 0) (p 1) t)
  · exact fderiv_euclideanFin2_single_one hd1
      (hasDerivAt_doubleGyreVel_one_y A eg ω (p 0) (p 1) t)

/-- **Incompressibility (divergence-free identity)**: `∇ · doubleGyreVel = 0` everywhere. -/
theorem spatialDiv_doubleGyreVel (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spatialDiv (fun q ↦ doubleGyreVel A eg ω q t) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ doubleGyreVel A eg ω q t) p :=
    ((contDiff_doubleGyreVel A eg ω t 1).differentiable one_ne_zero) p
  rw [spatialDiv_eq_trace_jacMatrix hdiff, jacMatrix_doubleGyreVel, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Free-slip / boundary tangency of `doubleGyreVel` on the rectangle `[0, 2] × [0, 1]`:
`u₁ = 0` along `x ∈ {0, 2}` and `u₂ = 0` along `y ∈ {0, 1}`. -/
theorem doubleGyreVel_boundary_tangency (A eg ω x y t : ℝ) :
    doubleGyreVel A eg ω (WithLp.toLp 2 ![0, y]) t 0 = 0 ∧
      doubleGyreVel A eg ω (WithLp.toLp 2 ![2, y]) t 0 = 0 ∧
      doubleGyreVel A eg ω (WithLp.toLp 2 ![x, 0]) t 1 = 0 ∧
      doubleGyreVel A eg ω (WithLp.toLp 2 ![x, 1]) t 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [show Real.pi * 2 = 2 * Real.pi by ring]
  · simp
  · simp

/-- Smooth radial cutoff bump equal to `1` on `closedBall 0 3` and supported in `ball 0 4`. -/
@[expose]
def dgCutoffBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) where
  rIn := 3
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth compactly-supported cutoff extension of `doubleGyreVel` agreeing with `doubleGyreVel`
on `closedBall 0 3 ⊇ [0, 2] × [0, 1]`. -/
@[expose]
noncomputable def doubleGyreVelTrunc (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  dgCutoffBump p • doubleGyreVel A eg ω p t

/-- Unfolded definition of `doubleGyreVelTrunc`. -/
theorem doubleGyreVelTrunc_def (A eg ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreVelTrunc A eg ω p t = dgCutoffBump p • doubleGyreVel A eg ω p t := rfl

/-- The double-gyre domain `[0, 2] × [0, 1]` is contained in `Metric.closedBall 0 3`. -/
theorem mem_closedBall_three_of_mem_dgDomain {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 ∈ Icc (0 : ℝ) 2) (hy : p 1 ∈ Icc (0 : ℝ) 1) :
    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hx2 : p 0 ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hy2 : p 1 ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

/-- `doubleGyreVelTrunc` agrees with `doubleGyreVel` on `Metric.closedBall 0 3`. -/
theorem doubleGyreVelTrunc_eq_of_mem_closedBall {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) (A eg ω t : ℝ) :
    doubleGyreVelTrunc A eg ω p t = doubleGyreVel A eg ω p t := by
  rw [doubleGyreVelTrunc_def, dgCutoffBump.one_of_mem_closedBall hp, one_smul]

/-- `doubleGyreVelTrunc` agrees with `doubleGyreVel` on `[0, 2] × [0, 1]`. -/
theorem doubleGyreVelTrunc_eq_on_dgDomain {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 ∈ Icc (0 : ℝ) 2) (hy : p 1 ∈ Icc (0 : ℝ) 1) (A eg ω t : ℝ) :
    doubleGyreVelTrunc A eg ω p t = doubleGyreVel A eg ω p t :=
  doubleGyreVelTrunc_eq_of_mem_closedBall (mem_closedBall_three_of_mem_dgDomain hx hy) A eg ω t

/-- `p ↦ doubleGyreVelTrunc A eg ω p t` has compact support for every `t`. -/
theorem hasCompactSupport_doubleGyreVelTrunc (A eg ω t : ℝ) :
    HasCompactSupport (fun p ↦ doubleGyreVelTrunc A eg ω p t) :=
  dgCutoffBump.hasCompactSupport.smul_right

/-- Smoothness (`C^n`) of `uncurry (doubleGyreVelTrunc A eg ω)` for every `n : ℕ∞`. -/
theorem contDiff_uncurry_doubleGyreVelTrunc (A eg ω : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (uncurry (doubleGyreVelTrunc A eg ω)) :=
  (dgCutoffBump.contDiff.comp contDiff_fst).smul (contDiff_uncurry_doubleGyreVel A eg ω n)

/-- `C^2` smoothness of `uncurry (doubleGyreVelTrunc A eg ω)`. -/
theorem contDiff_two_doubleGyreVelTrunc (A eg ω : ℝ) :
    ContDiff ℝ 2 (uncurry (doubleGyreVelTrunc A eg ω)) :=
  contDiff_uncurry_doubleGyreVelTrunc A eg ω 2

/-- For every fixed `t`, `p ↦ doubleGyreVelTrunc A eg ω p t` is globally Lipschitz on `ℝ²`. -/
theorem lipschitzWith_doubleGyreVelTrunc (A eg ω t : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun p ↦ doubleGyreVelTrunc A eg ω p t) :=
  ((contDiff_uncurry_doubleGyreVelTrunc A eg ω 2).comp
    (contDiff_id.prodMk contDiff_const)).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_doubleGyreVelTrunc A eg ω t) (by decide)

/-- Joint continuity, spatial Fréchet derivative continuity, and uniform spatial Lipschitz bound
for `doubleGyreVelTrunc A eg ω` on `[a, b]`. -/
theorem doubleGyreVelTrunc_regularity (A eg ω a b : ℝ) :
    ContinuousOn (uncurry (doubleGyreVelTrunc A eg ω)) (univ ×ˢ Icc a b) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun x ↦ doubleGyreVelTrunc A eg ω x p.1) p.2) (Icc a b ×ˢ univ) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc a b, ∀ x y,
        ‖doubleGyreVelTrunc A eg ω x τ - doubleGyreVelTrunc A eg ω y τ‖ ≤ K * ‖x - y‖ := by
  let u := doubleGyreVelTrunc A eg ω
  have hu_cd : ContDiff ℝ 2 (uncurry u) := contDiff_two_doubleGyreVelTrunc A eg ω
  have hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b) := hu_cd.continuous.continuousOn
  let inlCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hderiv_eq : ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun z ↦ u z τ) x = (fderiv ℝ (uncurry u) (x, τ)).comp inlCLM := fun τ x ↦ by
    have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z, τ)) inlCLM x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    have hu_at := ((hu_cd.differentiable (by decide)) (x, τ)).hasFDerivAt
    exact (hu_at.comp x hinl).fderiv
  have hFu_global : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2 := by
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun x ↦ u x p.1) p.2) =
        fun p ↦ (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2))).flip inlCLM
          (fderiv ℝ (uncurry u) (p.2, p.1)) := by
      funext p; exact hderiv_eq p.1 p.2
    rw [hfn]
    exact ContinuousLinearMap.continuous _ |>.comp
      ((hu_cd.continuous_fderiv (by decide)).comp (continuous_snd.prodMk continuous_fst))
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5)).exists_bound_of_continuousOn
    hFu_global.norm.continuousOn (s := Icc a b ×ˢ Metric.closedBall 0 5)
  let K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right K₀ 0
  have hFu_bd : ∀ τ ∈ Icc a b, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (fun z ↦ u z τ) x‖ ≤ K := fun τ hτ x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5
    · exact (le_abs_self _).trans ((hK₀ (τ, x) ⟨hτ, hx⟩).trans (le_max_left K₀ 0))
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hzero : (fun z ↦ u z τ) =ᶠ[𝓝 x] 0 := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) fun z hz ↦ ?_
        have hz4 : dgCutoffBump.rOut ≤ dist z 0 := by
          rw [dist_zero_right]
          have htri : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
          have hxz : ‖x - z‖ < 1 := by
            rw [norm_sub_rev]
            simpa [dist_eq_norm] using hz
          change (4 : ℝ) ≤ ‖z‖
          linarith
        simp [u, doubleGyreVelTrunc_def, dgCutoffBump.zero_of_le_dist hz4]
      rw [hzero.fderiv_eq]
      simp [hK_nn]
  refine ⟨hu_cont, hFu_global.continuousOn, K, hK_nn, fun τ hτ x y ↦ ?_⟩
  have hdiff_τ : Differentiable ℝ (fun z ↦ u z τ) := fun x ↦ by
    have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z, τ)) inlCLM x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    have hu_at := ((hu_cd.differentiable (by decide)) (x, τ)).hasFDerivAt
    exact (hu_at.comp x hinl).differentiableAt
  have hlip := lipschitzWith_of_nnNorm_fderiv_le hdiff_τ (C := K.toNNReal) fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K hK_nn]
    exact hFu_bd τ hτ x
  have hdist := hlip.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK_nn] at hdist

/-- Uniform global spatial Lipschitz bound for `doubleGyreVelTrunc` on any `[a, b]`. -/
theorem exists_lipschitz_doubleGyreVelTrunc (A eg ω a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc a b, ∀ x y,
      ‖doubleGyreVelTrunc A eg ω x τ - doubleGyreVelTrunc A eg ω y τ‖ ≤ K * ‖x - y‖ :=
  (doubleGyreVelTrunc_regularity A eg ω a b).2.2

/-- Strict positive definiteness of `charCovSol` for the truncated double-gyre flow with
isotropic unit diffusion `B = 1` and `0 < T`. -/
theorem posDef_charCovSol_doubleGyre_iso (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (charCovSol (doubleGyreVelTrunc A eg ω) (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      0 T hT.le 0 0 x₀ T).PosDef := by
  obtain ⟨hu_cont, hFu_cont, K, _, hu_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 T
  let B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  obtain ⟨c, hc, hle⟩ := charCovSol_smul_one_le_of_loewner (B := B) hT zero_lt_one
    hu_cont hFu_cont hu_lip continuousOn_const x₀ fun s _ ↦ by
      simp [B, diffusionTensor_def]
  exact (posDef_and_eigenvalues₀_pos_of_smul_one_le
    (isHermitian_charCovSol (doubleGyreVelTrunc A eg ω) B 0 T hT.le 0 Matrix.isSymm_zero x₀ T)
    hc hle).1

/-- Strict positivity and ordering `0 < λ_min ≤ λ_max` for `charCovSol` in the isotropic
double-gyre benchmark (`0 < T`). -/
theorem eigenvalues₀_charCovSol_doubleGyre_iso_pos (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hH : (charCovSol (doubleGyreVelTrunc A eg ω)
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 T hT.le 0 0 x₀ T).IsHermitian) :
    0 < hH.eigenvalues₀ ⟨1, by decide⟩ ∧
      hH.eigenvalues₀ ⟨1, by decide⟩ ≤ hH.eigenvalues₀ ⟨0, by decide⟩ := by
  have hpd := posDef_charCovSol_doubleGyre_iso A eg ω hT x₀
  have hmin_pos : 0 < hH.eigenvalues₀ ⟨1, by decide⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    rw [← hH.eigenvalues_apply_equivOfCardEq ⟨1, by decide⟩]
    exact hpd.eigenvalues_pos (e ⟨1, by decide⟩)
  exact ⟨hmin_pos, hH.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)⟩

/-- Nonnegativity of the base-10 covariance anisotropy diagnostic `log₁₀(λ_max / λ_min) ≥ 0`
in the isotropic double-gyre benchmark (`0 < T`). -/
theorem logb_anisotropy_charCovSol_doubleGyre_iso_nonneg (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hH : (charCovSol (doubleGyreVelTrunc A eg ω)
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 T hT.le 0 0 x₀ T).IsHermitian) :
    0 ≤ Real.logb 10 (hH.eigenvalues₀ ⟨0, by decide⟩ / hH.eigenvalues₀ ⟨1, by decide⟩) := by
  obtain ⟨hmin_pos, hmin_le_max⟩ := eigenvalues₀_charCovSol_doubleGyre_iso_pos A eg ω hT x₀ hH
  have hratio : 1 ≤ hH.eigenvalues₀ ⟨0, by decide⟩ / hH.eigenvalues₀ ⟨1, by decide⟩ :=
    (one_le_div hmin_pos).mpr hmin_le_max
  simpa only [Real.logb_one] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) zero_lt_one hratio

end Example2

end Papers.arxiv_2606_19681
