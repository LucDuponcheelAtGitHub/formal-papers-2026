module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnan Suresh, "Spectrally Corrected
   Polynomial Approximation for Quantum Singular Value Transformation", arXiv:2603.03998 (v2),
   https://arxiv.org/abs/2603.03998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Dirichlet2DSpectral
public import Papers.arxiv_2603_03998.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Poisson Discretizations, QSVT Metrics, Perturbation Stability, and Spectral Extension

Complete proofs under standard Lean axioms for the 1D and 2D finite-difference Poisson spectral
formulas, quantum-to-classical QSVT fidelity and compliance recovery identities, general
eigenvalue-residual accuracy bounds, eigenvalue-perturbation stability, and higher-degree
Chebyshev spectral extension in `arXiv:2603.03998v2` (`namespace Papers.arxiv_2603_03998`).

## Main declarations

- **1D and 2D Poisson finite-difference discretizations**:
  `poissonGridStep`, `poisson1DEig_eq`, `strictMono_poisson1DEig`, `posDef_poisson1DMatrix`,
  `spectrum_poisson1DMatrix`, `spectralCond_poisson1DMatrix`,
  `poisson1DEig_div_max_mem_Ioc`, `poisson1DEig_min_div_max_eq_inv_cond`,
  `tendsto_poisson1DCond_scaling`, `poisson2DEig_eq_add`, `poisson2DEig_eq`,
  `posDef_poisson2DMatrix`, `spectrum_poisson2DMatrix`, `poisson2DCond_eq_poisson1DCond`,
  `poisson2DEig_div_max_mem_Ioc`, `poisson2DEig_min_div_max_eq_inv_cond`,
  `poisson2DEig_card_distinct_le_and_lt`, `poisson1DEig_four_strictMono_and_pos`,
  `poisson2DEig_sixteen_modes_and_degeneracy`.
- **QSVT block-encoding bridge, compliance recovery, and eigenvalue-residual bounds**:
  `realToComplexState`, `postSelectProb_qsvt_eq`, `pureStateFidelity_qsvt_eq`,
  `qsvtUnitSol_normalizePoly`, `qsvtFidelity_normalizePoly`, `qsvtCompliance_normalizePoly`,
  `l2_opNorm_aeval_le_of_isQSVTPolyBounded`, `exists_qsvtBlockEncoding_aeval_one`,
  `qsvtPolyVec_eq_inv_mulVec_of_exact`, `qsvtFidelity_eq_one_of_exact`,
  `qsvtCompliance_eq_classicalCompliance_of_exact`, `classicalCompliance_pos`,
  `rel_compliance_error_le_maxEigResidual`, `qsvtCompliance_rel_error_le_maxEigResidual`,
  `qsvtPolyVec_ne_zero_of_maxEigResidual_lt_one`, `one_sub_sq_le_qsvtFidelity`,
  `div_sq_le_qsvtFidelity`, `qsvt_end_to_end_pipeline_witness`.
- **Robustness to eigenvalue perturbations**:
  `perturbedEig`, `perturbedEig_mul_spectralCorrectedPoly_eval`,
  `abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le`,
  `abs_eval_sub_eval_le_of_abs_derivative_le`,
  `abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le_linear`,
  `exists_linear_bound_spectralCorrectedPoly_perturbedEig`,
  `tendsto_spectralCorrectedPoly_perturbedEig_residual_zero`.
- **Spectral extension**:
  `spectralExtMatrix_mulVec_spectralExtCoeff`, `mul_spectralExtPoly_eval`,
  `hasDiscreteAccuracy_spectralExtPoly`, `spectralExtPoly_oddChebyshevExpand`,
  `oddChebyshevEquiv_symm_spectralExtPoly_left`, `spectralExtPoly_mem_oddPolySubmodule`,
  `natDegree_spectralExtPoly_le`, `isUnit_spectralExtMatrix_one_one_witness`.

## Source correspondence

- `main.tex` (`arXiv:2603.03998v2`):
  - `sec:experiments`, §5.1 (`eq:eig_fd_1d`, `eq:eig_fd_2d`): 1D and 2D Dirichlet Laplacian
    eigenvalues on `h = 1 / (N + 1)`, condition numbers, normalized spectra, symmetry degeneracy,
    and `N = 4` / `N₁ = 16` instances.
  - `sec:experiments`, §5.2–§5.4 (`eq:fidelity`, `eq:compliance_qsvt`, `sec:exp_spectral`,
    `sec:exp_degree`, `sec:exp_qsvt`): post-selection probability, pure-state fidelity, compliance
    recovery, block-encoding realization, exact interpolation recovery, relative compliance bound,
    fidelity lower bounds, and end-to-end joint witness.
  - `sec:exp_perturbation` (§5.4.4) and `sec:limitations` (§6.1): multiplicative perturbation
    model `λ̂_k = λ_k (1 + δ_k)` and linear stability bounds.
  - `sec:future` (§6.4): spectral extension linear system, exact interpolation, preservation of
    existing Chebyshev coefficients, degree bound `d₀ + 2K`, and nonsingularity witness.
-/

public section

namespace Papers.arxiv_2603_03998

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial
  RealInnerProductSpace

/-! ### 1. 1D and 2D Poisson Finite-Difference Discretizations -/

section PoissonFiniteDifference

/-- Uniform interior grid spacing `h = 1 / (N + 1)` on `(0, 1)` with `N` interior nodes. -/
noncomputable def poissonGridStep (N : ℕ) : ℝ :=
  1 / ((N : ℝ) + 1)

/-- Definitional formula for `poissonGridStep`. -/
theorem poissonGridStep_def (N : ℕ) :
    poissonGridStep N = 1 / ((N : ℝ) + 1) := by
  rfl

/-- Strict positivity of `poissonGridStep N`. -/
theorem poissonGridStep_pos (N : ℕ) : 0 < poissonGridStep N := by
  rw [poissonGridStep_def]
  positivity

/-- Nonvanishing of `poissonGridStep N`. -/
theorem poissonGridStep_ne_zero (N : ℕ) : poissonGridStep N ≠ 0 :=
  (poissonGridStep_pos N).ne'

/-- Closed-form 1D Poisson finite-difference eigenvalues on `(0, 1)` with grid spacing
`h = 1 / (N + 1)`. -/
theorem poisson1DEig_eq (N : ℕ) (k : Fin N) :
    NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N) k =
      4 * ((N : ℝ) + 1) ^ 2 *
        Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 := by
  rw [NumericalAnalysis.dirichletLaplacian1DEig_eq, poissonGridStep_def]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Every 1D Poisson finite-difference eigenvalue is strictly positive. -/
theorem poisson1DEig_pos (N : ℕ) (k : Fin N) :
    0 < NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N) k :=
  NumericalAnalysis.dirichletLaplacian1DEig_pos N (poissonGridStep_ne_zero N) k

/-- Strict monotonicity of the 1D Poisson finite-difference eigenvalues on `Fin N`. -/
theorem strictMono_poisson1DEig (N : ℕ) :
    StrictMono (NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N)) :=
  NumericalAnalysis.strictMono_dirichletLaplacian1DEig N (poissonGridStep_ne_zero N)

/-- Symmetric positive definiteness of the 1D Poisson finite-difference matrix on `(0, 1)`. -/
theorem posDef_poisson1DMatrix (N : ℕ) :
    (Matrix.dirichletLaplacian1D N (poissonGridStep N)).PosDef :=
  Matrix.posDef_dirichletLaplacian1D N (poissonGridStep_ne_zero N)

/-- Exact real spectrum of the 1D Poisson finite-difference matrix on `(0, 1)`. -/
theorem spectrum_poisson1DMatrix (N : ℕ) :
    spectrum ℝ (Matrix.dirichletLaplacian1D N (poissonGridStep N)) =
      Set.range (NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N)) :=
  NumericalAnalysis.spectrum_dirichletLaplacian1D N (poissonGridStep N)

/-- Spectral condition number of the 1D Poisson finite-difference matrix for `1 ≤ N`. -/
theorem spectralCond_poisson1DMatrix {N : ℕ} (hN : 1 ≤ N) :
    (posDef_poisson1DMatrix N).spectralCond = NumericalAnalysis.dirichletLaplacian1DCond N :=
  NumericalAnalysis.spectralCond_dirichletLaplacian1D N hN (poissonGridStep_ne_zero N)

/-- Normalized 1D Poisson eigenvalues `λ_k / λ_max` lie in `(0, 1]` whenever `1 ≤ N`. -/
theorem poisson1DEig_div_max_mem_Ioc {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N) k /
      NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N)
        ⟨N - 1, Nat.sub_lt hN one_pos⟩ ∈ Set.Ioc 0 1 := by
  have hmax_pos :
      0 < NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N)
        ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
    poisson1DEig_pos N _
  exact ⟨div_pos (poisson1DEig_pos N k) hmax_pos,
    (div_le_one hmax_pos).mpr
      (NumericalAnalysis.dirichletLaplacian1DEig_le_max N hN (poissonGridStep N) k)⟩

/-- Reciprocal condition-number identity `λ_min / λ_max = κ⁻¹` for the 1D Poisson eigenvalues. -/
theorem poisson1DEig_min_div_max_eq_inv_cond {N : ℕ} (hN : 1 ≤ N) :
    NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N) ⟨0, hN⟩ /
      NumericalAnalysis.dirichletLaplacian1DEig N (poissonGridStep N)
        ⟨N - 1, Nat.sub_lt hN one_pos⟩ =
      (NumericalAnalysis.dirichletLaplacian1DCond N)⁻¹ := by
  rw [← NumericalAnalysis.dirichletLaplacian1DEig_max_div_min N hN (poissonGridStep_ne_zero N),
    inv_div]

/-- Asymptotic quadratic scaling `κ(N) / ((4 / π²) * (N + 1)²) → 1` as `N → ∞`. -/
theorem tendsto_poisson1DCond_scaling :
    Filter.Tendsto
      (fun N : ℕ ↦
        NumericalAnalysis.dirichletLaplacian1DCond N /
          ((4 / Real.pi ^ 2) * ((N : ℝ) + 1) ^ 2))
      Filter.atTop (nhds 1) :=
  NumericalAnalysis.tendsto_dirichletLaplacian1DCond_div

/-- Pairwise-sum decomposition of 2D square-grid Poisson eigenvalues into 1D eigenvalues. -/
theorem poisson2DEig_eq_add (N₁ : ℕ) (j k : Fin N₁) :
    NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁) (j, k) =
      NumericalAnalysis.dirichletLaplacian1DEig N₁ (poissonGridStep N₁) j +
        NumericalAnalysis.dirichletLaplacian1DEig N₁ (poissonGridStep N₁) k := by
  rfl

/-- Closed-form sine-squared formula for the 2D Poisson finite-difference eigenvalues on `(0, 1)²`
with `N₁` interior nodes per direction and `h = 1 / (N₁ + 1)`. -/
theorem poisson2DEig_eq (N₁ : ℕ) (j k : Fin N₁) :
    NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁) (j, k) =
      4 * ((N₁ : ℝ) + 1) ^ 2 *
        (Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N₁ : ℝ) + 1))) ^ 2 +
          Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N₁ : ℝ) + 1))) ^ 2) := by
  rw [poisson2DEig_eq_add, poisson1DEig_eq, poisson1DEig_eq]
  ring

/-- Symmetric positive definiteness of the 2D square-grid Poisson finite-difference matrix. -/
theorem posDef_poisson2DMatrix (N₁ : ℕ) :
    (NumericalAnalysis.dirichletLaplacian2DMatrix N₁ N₁
      (poissonGridStep N₁) (poissonGridStep N₁)).PosDef :=
  NumericalAnalysis.posDef_dirichletLaplacian2DMatrix N₁ N₁
    (poissonGridStep_ne_zero N₁) (poissonGridStep_ne_zero N₁)

/-- Exact real spectrum of the 2D square-grid Poisson finite-difference matrix. -/
theorem spectrum_poisson2DMatrix (N₁ : ℕ) :
    spectrum ℝ
        (NumericalAnalysis.dirichletLaplacian2DMatrix N₁ N₁
          (poissonGridStep N₁) (poissonGridStep N₁)) =
      Set.range (NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁)) :=
  NumericalAnalysis.spectrum_dirichletLaplacian2DMatrix N₁ N₁
    (poissonGridStep N₁) (poissonGridStep N₁)

/-- Exact equality between the 2D square-grid condition number and the 1D condition number for
`1 ≤ N₁`. -/
theorem poisson2DCond_eq_poisson1DCond {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    NumericalAnalysis.dirichletLaplacian2DCond N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁) =
      NumericalAnalysis.dirichletLaplacian1DCond N₁ ∧
      (posDef_poisson2DMatrix N₁).spectralCond =
        NumericalAnalysis.dirichletLaplacian1DCond N₁ := by
  have hc := NumericalAnalysis.dirichletLaplacian2DCond_square N₁ hN₁ (poissonGridStep_ne_zero N₁)
  refine ⟨hc, ?_⟩
  have hsc :=
    NumericalAnalysis.spectralCond_dirichletLaplacian2DMatrix N₁ N₁ hN₁ hN₁
      (h₁ := poissonGridStep N₁) (h₂ := poissonGridStep N₁)
      (Or.inl (poissonGridStep_ne_zero N₁))
  exact hsc.trans hc

/-- Normalized 2D square-grid Poisson eigenvalues `λ_{j,k} / λ_max` lie in `(0, 1]` whenever
`1 ≤ N₁`. -/
theorem poisson2DEig_div_max_mem_Ioc {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (jk : Fin N₁ × Fin N₁) :
    NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁) jk /
      NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁)
        (⟨N₁ - 1, Nat.sub_lt hN₁ one_pos⟩, ⟨N₁ - 1, Nat.sub_lt hN₁ one_pos⟩) ∈
      Set.Ioc 0 1 :=
  NumericalAnalysis.dirichletLaplacian2DEig_div_max_mem_Ioc N₁ N₁ hN₁ hN₁
    (Or.inl (poissonGridStep_ne_zero N₁)) jk

/-- Reciprocal condition-number identity `λ_min / λ_max = κ⁻¹` for the 2D square-grid Poisson
eigenvalues whenever `1 ≤ N₁`. -/
theorem poisson2DEig_min_div_max_eq_inv_cond {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁) (⟨0, hN₁⟩, ⟨0, hN₁⟩) /
      NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
        (poissonGridStep N₁) (poissonGridStep N₁)
        (⟨N₁ - 1, Nat.sub_lt hN₁ one_pos⟩, ⟨N₁ - 1, Nat.sub_lt hN₁ one_pos⟩) =
      (NumericalAnalysis.dirichletLaplacian1DCond N₁)⁻¹ := by
  rw [NumericalAnalysis.dirichletLaplacian2DEig_min_div_max_eq_inv_cond N₁ N₁ hN₁ hN₁,
    (poisson2DCond_eq_poisson1DCond hN₁).1, one_div]

/-- Square-grid symmetry degeneracy: for `2 ≤ N₁`, the 2D Poisson discretization has at most
`N₁ * (N₁ + 1) / 2` and strictly fewer than `N₁ * N₁` distinct eigenvalues. -/
theorem poisson2DEig_card_distinct_le_and_lt {N₁ : ℕ} (hN₁ : 2 ≤ N₁) :
    (Finset.univ.image
        (NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
          (poissonGridStep N₁) (poissonGridStep N₁))).card ≤ N₁ * (N₁ + 1) / 2 ∧
      (Finset.univ.image
        (NumericalAnalysis.dirichletLaplacian2DEig N₁ N₁
          (poissonGridStep N₁) (poissonGridStep N₁))).card < N₁ * N₁ :=
  ⟨NumericalAnalysis.card_image_dirichletLaplacian2DEig_le N₁ (poissonGridStep N₁),
    NumericalAnalysis.card_image_dirichletLaplacian2DEig_lt_sq N₁ hN₁ (poissonGridStep N₁)⟩

/-- Concrete `N = 4` 1D Poisson spectrum verification: all four interior eigenvalues are strictly
positive, strictly increasing, and pairwise distinct. -/
theorem poisson1DEig_four_strictMono_and_pos :
    StrictMono (NumericalAnalysis.dirichletLaplacian1DEig 4 (poissonGridStep 4)) ∧
      Function.Injective (NumericalAnalysis.dirichletLaplacian1DEig 4 (poissonGridStep 4)) ∧
      (Finset.univ.image
        (NumericalAnalysis.dirichletLaplacian1DEig 4 (poissonGridStep 4))).card = 4 ∧
      ∀ k : Fin 4, 0 < NumericalAnalysis.dirichletLaplacian1DEig 4 (poissonGridStep 4) k := by
  have hsm := strictMono_poisson1DEig 4
  have hinj := hsm.injective
  refine ⟨hsm, hinj, ?_, poisson1DEig_pos 4⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Concrete `N₁ = 16` 2D Poisson grid verification: the `16 × 16` interior grid has `256` modes
and at most `136 < 256` distinct eigenvalues due to swap symmetry. -/
theorem poisson2DEig_sixteen_modes_and_degeneracy :
    (Finset.univ : Finset (Fin 16 × Fin 16)).card = 256 ∧
      (Finset.univ.image
        (NumericalAnalysis.dirichletLaplacian2DEig 16 16
          (poissonGridStep 16) (poissonGridStep 16))).card ≤ 136 ∧
      (Finset.univ.image
        (NumericalAnalysis.dirichletLaplacian2DEig 16 16
          (poissonGridStep 16) (poissonGridStep 16))).card < 256 := by
  have hcard : (Finset.univ : Finset (Fin 16 × Fin 16)).card = 256 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hle :
      (Finset.univ.image
        (NumericalAnalysis.dirichletLaplacian2DEig 16 16
          (poissonGridStep 16) (poissonGridStep 16))).card ≤ 136 := by
    simpa using NumericalAnalysis.card_image_dirichletLaplacian2DEig_le 16 (poissonGridStep 16)
  exact ⟨hcard, hle, lt_of_le_of_lt hle (by omega)⟩

end PoissonFiniteDifference

/-! ### 2. QSVT Metrics: Block-Encoding Bridge, Compliance Recovery, and Error Bounds -/

section QSVTMetricsAndBounds

/-- Canonical embedding of a real vector `v : n → ℝ` into `EuclideanSpace ℂ n`. -/
noncomputable def realToComplexState {n : Type*} (v : n → ℝ) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ (v i : ℂ)

/-- Definitional formula for `realToComplexState`. -/
theorem realToComplexState_def {n : Type*} (v : n → ℝ) :
    realToComplexState v = WithLp.toLp 2 fun i ↦ (v i : ℂ) := by
  rfl

/-- Coordinate evaluation of `realToComplexState`. -/
@[simp, grind =]
theorem realToComplexState_apply {n : Type*} (v : n → ℝ) (i : n) :
    (realToComplexState v).ofLp i = (v i : ℂ) := by
  rfl

private lemma norm_realToComplexState {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖realToComplexState v‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖realToComplexState v‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.norm_real]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma inner_realToComplexState {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    ⟪realToComplexState u.ofLp, realToComplexState v.ofLp⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [realToComplexState_apply, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast
  rfl

private lemma map_ofReal_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (b : n → ℝ) :
    M.map Complex.ofReal *ᵥ (fun i ↦ (b i : ℂ)) = fun i ↦ ((M *ᵥ b) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma qsvtPolyVec_normalizePoly {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℝ) (pHat : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtPolyVec (normalizePoly τ pHat) A b = τ⁻¹ • qsvtPolyVec pHat A b := by
  rw [qsvtPolyVec_def, qsvtPolyVec_def, normalizePoly_def, map_smul, Matrix.smul_mulVec]

private lemma postSelectVec_qsvt_eq {ι n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ} {pHat : ℝ[X]} {τ : ℝ}
    (hblock : QuantumInformation.topLeftBlock anc0 U =
      ((τ⁻¹ : ℝ) : ℂ) • (Polynomial.aeval A pHat).map Complex.ofReal)
    (b : n → ℝ) :
    QuantumInformation.postSelectVec U anc0 (realToComplexState b) =
      realToComplexState (qsvtPolyVec (normalizePoly τ pHat) A b) := by
  ext i
  rw [QuantumInformation.postSelectVec_apply, hblock, Matrix.smul_mulVec,
    realToComplexState_def, map_ofReal_mulVec, Pi.smul_apply, realToComplexState_apply,
    qsvtPolyVec_normalizePoly, Pi.smul_apply, ← qsvtPolyVec_def]
  simp [smul_eq_mul]

/-- Post-selection probability of a unitary block encoding of `Polynomial.aeval A pHat` at
subnormalization `τ > 0` equals `qsvtPostSelectProb (normalizePoly τ pHat) A b` and
`‖pHat(A) b‖² / τ²`. -/
theorem postSelectProb_qsvt_eq {ι n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ} {pHat : ℝ[X]} {τ : ℝ}
    (hτ : 0 < τ)
    (hblock : QuantumInformation.topLeftBlock anc0 U =
      ((τ⁻¹ : ℝ) : ℂ) • (Polynomial.aeval A pHat).map Complex.ofReal)
    (b : n → ℝ) :
    QuantumInformation.postSelectProb U anc0 (realToComplexState b) =
      qsvtPostSelectProb (normalizePoly τ pHat) A b ∧
      qsvtPostSelectProb (normalizePoly τ pHat) A b =
        ‖WithLp.toLp 2 (qsvtPolyVec pHat A b)‖ ^ 2 / τ ^ 2 := by
  have hp1 :
      QuantumInformation.postSelectProb U anc0 (realToComplexState b) =
        qsvtPostSelectProb (normalizePoly τ pHat) A b := by
    rw [QuantumInformation.postSelectProb_def, postSelectVec_qsvt_eq hblock,
      norm_realToComplexState, qsvtPostSelectProb_def]
  have hp2 :
      qsvtPostSelectProb (normalizePoly τ pHat) A b =
        ‖WithLp.toLp 2 (qsvtPolyVec pHat A b)‖ ^ 2 / τ ^ 2 := by
    rw [qsvtPostSelectProb_def, qsvtPolyVec_normalizePoly]
    have hlp :
        WithLp.toLp 2 (τ⁻¹ • qsvtPolyVec pHat A b) =
          τ⁻¹ • WithLp.toLp 2 (qsvtPolyVec pHat A b) := rfl
    rw [hlp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), mul_pow, inv_pow,
      div_eq_inv_mul]
  exact ⟨hp1, hp2⟩

/-- Pure-state quantum fidelity between the complexified classical unit solution and normalized
post-selected state equals `qsvtFidelity A b (normalizePoly τ pHat)`. -/
theorem pureStateFidelity_qsvt_eq {ι n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℝ} {pHat : ℝ[X]} {τ : ℝ}
    (hblock : QuantumInformation.topLeftBlock anc0 U =
      ((τ⁻¹ : ℝ) : ℂ) • (Polynomial.aeval A pHat).map Complex.ofReal)
    (b : n → ℝ) :
    let ψOut := QuantumInformation.postSelectVec U anc0 (realToComplexState b)
    QuantumInformation.pureStateFidelity
        (realToComplexState (classicalUnitSol A b).ofLp) (‖ψOut‖⁻¹ • ψOut) =
      qsvtFidelity A b (normalizePoly τ pHat) ∧
      QuantumInformation.pureStateFidelity
        (realToComplexState (classicalUnitSol A b).ofLp)
        (realToComplexState (qsvtUnitSol (normalizePoly τ pHat) A b).ofLp) =
      qsvtFidelity A b (normalizePoly τ pHat) := by
  intro ψOut
  have hψ : ψOut = realToComplexState (qsvtPolyVec (normalizePoly τ pHat) A b) :=
    postSelectVec_qsvt_eq hblock b
  have hnorm_ψ :
      ‖ψOut‖⁻¹ • ψOut = realToComplexState (qsvtUnitSol (normalizePoly τ pHat) A b).ofLp := by
    ext i
    rw [hψ, norm_realToComplexState, qsvtUnitSol_def]
    simp [Complex.real_smul]
  have hfid :
      QuantumInformation.pureStateFidelity
        (realToComplexState (classicalUnitSol A b).ofLp)
        (realToComplexState (qsvtUnitSol (normalizePoly τ pHat) A b).ofLp) =
      qsvtFidelity A b (normalizePoly τ pHat) := by
    rw [QuantumInformation.pureStateFidelity_def, inner_realToComplexState,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, qsvtFidelity_def]
  exact ⟨by rw [hnorm_ψ, hfid], hfid⟩

/-- Positive rescaling `normalizePoly τ pHat` (`0 < τ`) leaves `qsvtUnitSol` invariant. -/
theorem qsvtUnitSol_normalizePoly {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℝ} (hτ : 0 < τ) (pHat : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtUnitSol (normalizePoly τ pHat) A b = qsvtUnitSol pHat A b := by
  rw [qsvtUnitSol_def, qsvtUnitSol_def, qsvtPolyVec_normalizePoly]
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (qsvtPolyVec pHat A b)
  have hlp : WithLp.toLp 2 (τ⁻¹ • qsvtPolyVec pHat A b) = τ⁻¹ • v := rfl
  rw [hlp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), mul_inv_rev, inv_inv,
    smul_smul]
  congr 1
  calc
    ‖v‖⁻¹ * τ * τ⁻¹ = ‖v‖⁻¹ * (τ * τ⁻¹) := by ring
    _ = ‖v‖⁻¹ := by rw [mul_inv_cancel₀ hτ.ne', mul_one]

/-- Positive rescaling `normalizePoly τ pHat` (`0 < τ`) leaves `qsvtFidelity` invariant. -/
theorem qsvtFidelity_normalizePoly {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℝ} (hτ : 0 < τ) (A : Matrix n n ℝ) (b : n → ℝ) (pHat : ℝ[X]) :
    qsvtFidelity A b (normalizePoly τ pHat) = qsvtFidelity A b pHat := by
  rw [qsvtFidelity_def, qsvtFidelity_def, qsvtUnitSol_normalizePoly hτ]

/-- Exact QSVT compliance recovery identity: for `0 < τ` and `p = normalizePoly τ pHat`,
`qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b)` recovers
`dotProduct b (qsvtPolyVec pHat A b)`. -/
theorem qsvtCompliance_normalizePoly {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℝ} (hτ : 0 < τ) (pHat : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    let p := normalizePoly τ pHat
    qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b) =
      dotProduct b (qsvtPolyVec pHat A b) := by
  intro p
  rw [qsvtCompliance_def, qsvtPostSelectProb_def, qsvtUnitSol_def,
    Real.sqrt_sq (norm_nonneg _)]
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 (qsvtPolyVec p A b)
  by_cases hw : qsvtPolyVec p A b = 0
  · have hw_hat : qsvtPolyVec pHat A b = 0 := by
      have hpv := qsvtPolyVec_normalizePoly τ pHat A b
      change qsvtPolyVec p A b = τ⁻¹ • qsvtPolyVec pHat A b at hpv
      rw [hw] at hpv
      exact (smul_eq_zero.mp hpv.symm).resolve_left (inv_ne_zero hτ.ne')
    have hw0 : w = 0 := by
      ext i
      simp [w, hw]
    change dotProduct b ((‖w‖⁻¹ • w).ofLp) * τ * ‖w‖ = dotProduct b (qsvtPolyVec pHat A b)
    rw [hw0, hw_hat, norm_zero, mul_zero, dotProduct_zero]
  · have hw_ne : w ≠ 0 := by
      intro h0
      apply hw
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) h0
    have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    have hdot : dotProduct b ((‖w‖⁻¹ • w).ofLp) = ‖w‖⁻¹ * dotProduct b (qsvtPolyVec p A b) := by
      change dotProduct b (‖w‖⁻¹ • qsvtPolyVec p A b) = _
      rw [dotProduct_smul, smul_eq_mul]
    change dotProduct b ((‖w‖⁻¹ • w).ofLp) * τ * ‖w‖ = dotProduct b (qsvtPolyVec pHat A b)
    rw [hdot]
    have hcancel :
        ‖w‖⁻¹ * dotProduct b (qsvtPolyVec p A b) * τ * ‖w‖ =
          τ * dotProduct b (qsvtPolyVec p A b) := by
      calc
        ‖w‖⁻¹ * dotProduct b (qsvtPolyVec p A b) * τ * ‖w‖ =
            (‖w‖⁻¹ * ‖w‖) * (τ * dotProduct b (qsvtPolyVec p A b)) := by ring
        _ = τ * dotProduct b (qsvtPolyVec p A b) := by rw [inv_mul_cancel₀ hnorm_ne, one_mul]
    rw [hcancel]
    change τ * dotProduct b (qsvtPolyVec (normalizePoly τ pHat) A b) =
      dotProduct b (qsvtPolyVec pHat A b)
    rw [qsvtPolyVec_normalizePoly, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hτ.ne', one_mul]

private lemma inv_mulVec_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (k : n) :
    A⁻¹ *ᵥ (hA.isHermitian.eigenvectorBasis k).ofLp =
      (hA.isHermitian.eigenvalues k)⁻¹ • (hA.isHermitian.eigenvectorBasis k).ofLp := by
  let v := (hA.isHermitian.eigenvectorBasis k).ofLp
  let lam := hA.isHermitian.eigenvalues k
  have hlam_ne : lam ≠ 0 := (hA.eigenvalues_pos k).ne'
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have heig : A *ᵥ v = lam • v := hA.isHermitian.mulVec_eigenvectorBasis k
  have hinv : v = lam • (A⁻¹ *ᵥ v) := by
    calc
      v = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
      _ = A⁻¹ *ᵥ (lam • v) := by rw [heig]
      _ = lam • (A⁻¹ *ᵥ v) := Matrix.mulVec_smul A⁻¹ lam v
  calc
    A⁻¹ *ᵥ v = (lam⁻¹ * lam) • (A⁻¹ *ᵥ v) := by rw [inv_mul_cancel₀ hlam_ne, one_smul]
    _ = lam⁻¹ • (lam • (A⁻¹ *ᵥ v)) := mul_smul lam⁻¹ lam _
    _ = lam⁻¹ • v := by rw [← hinv]

private lemma toLp_inv_mulVec_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (b : n → ℝ) :
    WithLp.toLp 2 (A⁻¹ *ᵥ b) =
      ∑ k : n,
        (⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ /
          hA.isHermitian.eigenvalues k) • hA.isHermitian.eigenvectorBasis k := by
  let v := hA.isHermitian.eigenvectorBasis
  let bE : EuclideanSpace ℝ n := WithLp.toLp 2 b
  have hb : b = ∑ k : n, ⟪v k, bE⟫_ℝ • (v k).ofLp := by
    ext i
    have hrepr := congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) (v.sum_repr' bE).symm
    simpa [bE] using hrepr
  have hmv :
      A⁻¹ *ᵥ b =
        ∑ k : n, (⟪v k, bE⟫_ℝ * (hA.isHermitian.eigenvalues k)⁻¹) • (v k).ofLp := by
    conv_lhs => rw [hb]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, inv_mulVec_eigenvectorBasis hA, smul_smul]
  ext i
  simp [hmv, v, bE, div_eq_mul_inv]

private lemma toLp_qsvtPolyVec_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) (b : n → ℝ) :
    WithLp.toLp 2 (qsvtPolyVec p A b) =
      ∑ k : n,
        (⟪hA.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ * p.eval (hA.eigenvalues k)) •
          hA.eigenvectorBasis k := by
  let v := hA.eigenvectorBasis
  let bE : EuclideanSpace ℝ n := WithLp.toLp 2 b
  have hb : b = ∑ k : n, ⟪v k, bE⟫_ℝ • (v k).ofLp := by
    ext i
    have hrepr := congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) (v.sum_repr' bE).symm
    simpa [bE] using hrepr
  have hmv :
      qsvtPolyVec p A b =
        ∑ k : n, (⟪v k, bE⟫_ℝ * p.eval (hA.eigenvalues k)) • (v k).ofLp := by
    rw [qsvtPolyVec_def]
    conv_lhs => rw [hb]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, hA.aeval_mulVec_eigenvectorBasis p, smul_smul]
  ext i
  simp [hmv, v, bE]

private lemma inner_sum_orthonormalBasis {n : Type*} [Fintype n]
    (v : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (α γ : n → ℝ) :
    ⟪∑ k : n, α k • v k, ∑ k : n, γ k • v k⟫_ℝ = ∑ k : n, α k * γ k := by
  classical
  rw [sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ l : n, ⟪α k • v k, γ l • v l⟫_ℝ = if k = l then α k * γ l else 0 := by
    intro l
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hkl : k = l
    · subst hkl
      rw [real_inner_self_eq_norm_mul_norm, v.orthonormal.1 k]
      simp
    · rw [v.orthonormal.2 hkl]
      simp [hkl]
  simp [hterm]

private lemma norm_sq_sum_orthonormalBasis {n : Type*} [Fintype n]
    (v : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (α : n → ℝ) :
    ‖∑ k : n, α k • v k‖ ^ 2 = ∑ k : n, α k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_orthonormalBasis]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma dotProduct_eq_inner_toLp {n : Type*} [Fintype n] (x y : n → ℝ) :
    dotProduct x y = ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When `pHat` interpolates the reciprocal of every eigenvalue of a positive-definite matrix `A`,
`qsvtPolyVec pHat A b` equals the exact classical solution `A⁻¹ *ᵥ b`. -/
theorem qsvtPolyVec_eq_inv_mulVec_of_exact {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {pHat : ℝ[X]}
    (hexact : ∀ k : n,
      hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1)
    (b : n → ℝ) :
    qsvtPolyVec pHat A b = A⁻¹ *ᵥ b := by
  have hlp : WithLp.toLp 2 (qsvtPolyVec pHat A b) = WithLp.toLp 2 (A⁻¹ *ᵥ b) := by
    rw [toLp_qsvtPolyVec_eq_sum hA.isHermitian, toLp_inv_mulVec_eq_sum hA]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : (hA.isHermitian.eigenvalues k) ≠ 0 := (hA.eigenvalues_pos k).ne'
    have hev : pHat.eval (hA.isHermitian.eigenvalues k) = (hA.isHermitian.eigenvalues k)⁻¹ :=
      eq_inv_of_mul_eq_one_right (hexact k)
    rw [hev, div_eq_mul_inv]
  ext i
  exact congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hlp

/-- Unit state fidelity `qsvtFidelity A b (normalizePoly τ pHat) = 1` under exact full-spectrum
interpolation for any `b ≠ 0` and `0 < τ`. -/
theorem qsvtFidelity_eq_one_of_exact {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {pHat : ℝ[X]}
    (hexact : ∀ k : n,
      hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1)
    {b : n → ℝ} (hb : b ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    qsvtFidelity A b (normalizePoly τ pHat) = 1 := by
  rw [qsvtFidelity_normalizePoly hτ, qsvtFidelity_def, classicalUnitSol_def, qsvtUnitSol_def,
    qsvtPolyVec_eq_inv_mulVec_of_exact hA hexact]
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (A⁻¹ *ᵥ b)
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hb
    have hinv0 : A⁻¹ *ᵥ b = 0 := by
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hx0
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    calc
      b = (A * A⁻¹) *ᵥ b := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ b) := (Matrix.mulVec_mulVec b A A⁻¹).symm
      _ = 0 := by rw [hinv0, Matrix.mulVec_zero]
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  change ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 = 1
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : ‖x‖⁻¹ * (‖x‖⁻¹ * ‖x‖ ^ 2) = 1 := by
    field_simp
  rw [h1, one_pow]

/-- Exact compliance equality `C_{QSVT} = C` under exact full-spectrum interpolation for any
`0 < τ`. -/
theorem qsvtCompliance_eq_classicalCompliance_of_exact {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {pHat : ℝ[X]}
    (hexact : ∀ k : n,
      hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1)
    (b : n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let p := normalizePoly τ pHat
    qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b) =
      classicalCompliance A b := by
  intro p
  rw [qsvtCompliance_normalizePoly hτ, qsvtPolyVec_eq_inv_mulVec_of_exact hA hexact,
    classicalCompliance_def]

private lemma classicalCompliance_eq_spectral_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (b : n → ℝ) :
    classicalCompliance A b =
      ∑ k : n,
        ⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ ^ 2 /
          hA.isHermitian.eigenvalues k := by
  rw [classicalCompliance_def, dotProduct_eq_inner_toLp, toLp_inv_mulVec_eq_sum hA, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm]
  ring

private lemma dotProduct_qsvtPolyVec_eq_spectral_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (pHat : ℝ[X]) (b : n → ℝ) :
    dotProduct b (qsvtPolyVec pHat A b) =
      ∑ k : n,
        ⟪hA.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ ^ 2 *
          pHat.eval (hA.eigenvalues k) := by
  rw [dotProduct_eq_inner_toLp, toLp_qsvtPolyVec_eq_sum hA, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm]
  ring

/-- Strict positivity of classical compliance `classicalCompliance A b = bᵀ A⁻¹ b` for any
positive-definite matrix `A` and nonzero load `b ≠ 0`. -/
theorem classicalCompliance_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {b : n → ℝ} (hb : b ≠ 0) :
    0 < classicalCompliance A b := by
  rw [classicalCompliance_eq_spectral_sum hA]
  let v := hA.isHermitian.eigenvectorBasis
  let bE : EuclideanSpace ℝ n := WithLp.toLp 2 b
  have hbE_ne : bE ≠ 0 := by
    intro h0
    apply hb
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) h0
  have hsum_sq_pos : 0 < ∑ k : n, ⟪v k, bE⟫_ℝ ^ 2 := by
    have h1 : ‖bE‖ ^ 2 = ∑ k : n, ⟪v k, bE⟫_ℝ ^ 2 := by
      conv_lhs => rw [(v.sum_repr' bE).symm]
      exact norm_sq_sum_orthonormalBasis v _
    rw [← h1]
    exact pow_pos (norm_pos_iff.mpr hbE_ne) 2
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_sq_pos.ne'
  refine Finset.sum_pos' (fun k _ ↦ div_nonneg (sq_nonneg _) (hA.eigenvalues_pos k).le)
    ⟨k₀, Finset.mem_univ k₀, div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk₀))
      (hA.eigenvalues_pos k₀)⟩

private lemma abs_eig_residual_le_maxEigResidual {N : ℕ} [NeZero N]
    (lam : Fin N → ℝ) (p : ℝ[X]) (k : Fin N) :
    |lam k * p.eval (lam k) - 1| ≤ maxEigResidual lam p := by
  rw [maxEigResidual_def]
  exact Finset.le_sup' (fun j ↦ |lam j * p.eval (lam j) - 1|) (Finset.mem_univ k)

/-- General relative compliance error bound: for any `N × N` positive-definite matrix `A` and
nonzero load `b`, the relative compliance error is bounded above by the maximum eigenvalue
residual `maxEigResidual hA.isHermitian.eigenvalues pHat`. -/
theorem rel_compliance_error_le_maxEigResidual {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {b : Fin N → ℝ} (hb : b ≠ 0)
    (pHat : ℝ[X]) :
    |dotProduct b (qsvtPolyVec pHat A b) - classicalCompliance A b| /
        classicalCompliance A b ≤
      maxEigResidual hA.isHermitian.eigenvalues pHat := by
  have hCpos : 0 < classicalCompliance A b := classicalCompliance_pos hA hb
  rw [div_le_iff₀ hCpos]
  let β : Fin N → ℝ := fun k ↦ ⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ
  let lam : Fin N → ℝ := hA.isHermitian.eigenvalues
  have hdiff :
      dotProduct b (qsvtPolyVec pHat A b) - classicalCompliance A b =
        ∑ k : Fin N, (β k ^ 2 / lam k) * (lam k * pHat.eval (lam k) - 1) := by
    rw [dotProduct_qsvtPolyVec_eq_spectral_sum hA.isHermitian,
      classicalCompliance_eq_spectral_sum hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlam_ne : lam k ≠ 0 := (hA.eigenvalues_pos k).ne'
    field_simp [β, lam]
    ring
  calc
    |dotProduct b (qsvtPolyVec pHat A b) - classicalCompliance A b|
        = |∑ k : Fin N, (β k ^ 2 / lam k) * (lam k * pHat.eval (lam k) - 1)| := by rw [hdiff]
    _ ≤ ∑ k : Fin N, |(β k ^ 2 / lam k) * (lam k * pHat.eval (lam k) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin N, (β k ^ 2 / lam k) * |lam k * pHat.eval (lam k) - 1| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (hA.eigenvalues_pos k).le)]
    _ ≤ ∑ k : Fin N, (β k ^ 2 / lam k) * maxEigResidual lam pHat := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (abs_eig_residual_le_maxEigResidual lam pHat k)
          (div_nonneg (sq_nonneg _) (hA.eigenvalues_pos k).le)
    _ = maxEigResidual lam pHat * classicalCompliance A b := by
        rw [← Finset.sum_mul, classicalCompliance_eq_spectral_sum hA, mul_comm]

/-- Relative compliance error bound directly on `qsvtCompliance` for the normalized polynomial
`p = normalizePoly τ pHat` (`0 < τ`). -/
theorem qsvtCompliance_rel_error_le_maxEigResidual {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {b : Fin N → ℝ} (hb : b ≠ 0)
    (pHat : ℝ[X]) {τ : ℝ} (hτ : 0 < τ) :
    let p := normalizePoly τ pHat
    |qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b) -
        classicalCompliance A b| / classicalCompliance A b ≤
      maxEigResidual hA.isHermitian.eigenvalues pHat := by
  intro p
  rw [qsvtCompliance_normalizePoly hτ]
  exact rel_compliance_error_le_maxEigResidual hA hb pHat

/-- Whenever `maxEigResidual hA.isHermitian.eigenvalues pHat ≤ ε < 1` and `b ≠ 0`, the
unnormalized QSVT output `qsvtPolyVec pHat A b` is nonzero. -/
theorem qsvtPolyVec_ne_zero_of_maxEigResidual_lt_one {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {b : Fin N → ℝ} (hb : b ≠ 0)
    {pHat : ℝ[X]} {ε : ℝ} (hres : maxEigResidual hA.isHermitian.eigenvalues pHat ≤ ε)
    (hε1 : ε < 1) :
    qsvtPolyVec pHat A b ≠ 0 := by
  intro hzero
  have hCpos : 0 < classicalCompliance A b := classicalCompliance_pos hA hb
  have herr := rel_compliance_error_le_maxEigResidual hA hb pHat
  rw [hzero, dotProduct_zero, zero_sub, abs_neg, abs_of_pos hCpos, div_self hCpos.ne'] at herr
  linarith

/-- Sharp quadratic QSVT state-fidelity lower bound: if
`maxEigResidual hA.isHermitian.eigenvalues pHat ≤ ε` with `0 ≤ ε < 1` and `b ≠ 0`, then
`1 - ε ^ 2 ≤ qsvtFidelity A b pHat` (so the fidelity loss `1 - F` is at most `ε ^ 2`). -/
theorem one_sub_sq_le_qsvtFidelity {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {b : Fin N → ℝ} (hb : b ≠ 0)
    {pHat : ℝ[X]} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hres : maxEigResidual hA.isHermitian.eigenvalues pHat ≤ ε) (hε1 : ε < 1) :
    1 - ε ^ 2 ≤ qsvtFidelity A b pHat := by
  let v := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  let α : Fin N → ℝ := fun k ↦ ⟪v k, WithLp.toLp 2 b⟫_ℝ / lam k
  let μ : Fin N → ℝ := fun k ↦ lam k * pHat.eval (lam k)
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (A⁻¹ *ᵥ b)
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (qsvtPolyVec pHat A b)
  have hx_eq : x = ∑ k : Fin N, α k • v k := toLp_inv_mulVec_eq_sum hA b
  have hy_eq : y = ∑ k : Fin N, (α k * μ k) • v k := by
    dsimp only [y]
    rw [toLp_qsvtPolyVec_eq_sum hA.isHermitian pHat b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlam_ne : lam k ≠ 0 := (hA.eigenvalues_pos k).ne'
    have hmul :
        ⟪v k, WithLp.toLp 2 b⟫_ℝ * pHat.eval (lam k) = α k * μ k := by
      dsimp [α, μ]
      field_simp
    rw [hmul]
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hb
    have hinv0 : A⁻¹ *ᵥ b = 0 := by
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp i) hx0
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    calc
      b = (A * A⁻¹) *ᵥ b := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ b) := (Matrix.mulVec_mulVec b A A⁻¹).symm
      _ = 0 := by rw [hinv0, Matrix.mulVec_zero]
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply qsvtPolyVec_ne_zero_of_maxEigResidual_lt_one hA hb hres hε1
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp i) hy0
  have hS0_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx_ne) 2
  have hS2_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy_ne) 2
  have hS0 : ‖x‖ ^ 2 = ∑ k : Fin N, α k ^ 2 := by
    rw [hx_eq, norm_sq_sum_orthonormalBasis]
  have hS2 : ‖y‖ ^ 2 = ∑ k : Fin N, (α k * μ k) ^ 2 := by
    rw [hy_eq, norm_sq_sum_orthonormalBasis]
  have hS1 : ⟪x, y⟫_ℝ = ∑ k : Fin N, α k * (α k * μ k) := by
    rw [hx_eq, hy_eq, inner_sum_orthonormalBasis]
  have hquad : (1 - ε ^ 2) * ‖x‖ ^ 2 ≤ 2 * ⟪x, y⟫_ℝ - ‖y‖ ^ 2 := by
    rw [hS0, hS1, hS2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_abs : |μ k - 1| ≤ ε :=
      (abs_eig_residual_le_maxEigResidual lam pHat k).trans hres
    have hk_sq : (μ k - 1) ^ 2 ≤ ε ^ 2 := by
      have h1 : |μ k - 1| ≤ |ε| := by rwa [abs_of_nonneg hε0]
      exact sq_le_sq.mpr h1
    nlinarith [sq_nonneg (α k)]
  have hprod : (1 - ε ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2) ≤ ⟪x, y⟫_ℝ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hquad hS2_pos.le
    nlinarith [sq_nonneg (⟪x, y⟫_ℝ - ‖y‖ ^ 2)]
  have hfid : qsvtFidelity A b pHat = ⟪x, y⟫_ℝ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [qsvtFidelity_def, classicalUnitSol_def, qsvtUnitSol_def]
    change ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫_ℝ ^ 2 = ⟪x, y⟫_ℝ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)
    rw [real_inner_smul_left, real_inner_smul_right]
    have hx_norm_ne : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx_ne).ne'
    have hy_norm_ne : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy_ne).ne'
    field_simp
  rw [hfid, le_div_iff₀ (mul_pos hS0_pos hS2_pos)]
  exact hprod

/-- Rational QSVT state-fidelity lower bound: if
`maxEigResidual hA.isHermitian.eigenvalues pHat ≤ ε` with `0 ≤ ε < 1` and `b ≠ 0`, then
`((1 - ε) / (1 + ε)) ^ 2 ≤ qsvtFidelity A b pHat`. -/
theorem div_sq_le_qsvtFidelity {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {b : Fin N → ℝ} (hb : b ≠ 0)
    {pHat : ℝ[X]} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hres : maxEigResidual hA.isHermitian.eigenvalues pHat ≤ ε) (hε1 : ε < 1) :
    ((1 - ε) / (1 + ε)) ^ 2 ≤ qsvtFidelity A b pHat := by
  have h1 := one_sub_sq_le_qsvtFidelity hA hb hε0 hres hε1
  have hle : ((1 - ε) / (1 + ε)) ^ 2 ≤ 1 - ε ^ 2 := by
    have hpos : 0 < (1 + ε) ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ hpos]
    nlinarith [sq_nonneg ε, mul_nonneg hε0 (sub_nonneg.mpr hε1.le)]
  exact hle.trans h1

/-- Euclidean operator norm bound `‖Polynomial.aeval A pHat‖ ≤ τ` whenever `A` is Hermitian with
spectrum in `[-1, 1]` and `normalizePoly τ pHat` (`0 < τ`) is bounded by `1` on `[-1, 1]`. -/
theorem l2_opNorm_aeval_le_of_isQSVTPolyBounded {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hspec : ∀ k : Fin N, hA.eigenvalues k ∈ Set.Icc (-1 : ℝ) 1)
    {τ : ℝ} (hτ : 0 < τ) {pHat : ℝ[X]}
    (hbdd : IsQSVTPolyBounded (normalizePoly τ pHat)) :
    ‖Polynomial.aeval A pHat‖ ≤ τ := by
  have hev : ∀ k : Fin N, |pHat.eval (hA.eigenvalues k)| ≤ τ := by
    intro k
    have hk := (isQSVTPolyBounded_iff _).mp hbdd (hA.eigenvalues k) (hspec k)
    rw [normalizePoly_eval, abs_mul, abs_of_pos (inv_pos.mpr hτ)] at hk
    simpa only [mul_one] using (inv_mul_le_iff₀ hτ).mp hk
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hτ.le fun x ↦ ?_
  have hvec :
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Polynomial.aeval A pHat) x = WithLp.toLp 2 (qsvtPolyVec pHat A x.ofLp) := by
    rw [qsvtPolyVec_def]; ext i; rfl
  rw [hvec]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ.le (norm_nonneg x))).mp ?_
  let v := hA.eigenvectorBasis
  have hnorm_x : ‖x‖ ^ 2 = ∑ k : Fin N, ⟪v k, x⟫_ℝ ^ 2 := by
    conv_lhs => rw [(v.sum_repr' x).symm]
    exact norm_sq_sum_orthonormalBasis v _
  rw [toLp_qsvtPolyVec_eq_sum hA pHat x.ofLp, norm_sq_sum_orthonormalBasis, mul_pow, hnorm_x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq_k : pHat.eval (hA.eigenvalues k) ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hτ.le).mpr (hev k)
  nlinarith [sq_nonneg ⟪v k, x⟫_ℝ]

/-- Existence of a `1`-ancilla Hermitian unitary block encoding of `Polynomial.aeval A pHat` at
subnormalization `τ > 0` whenever `A` is Hermitian with spectrum in `[-1, 1]` and
`normalizePoly τ pHat` is bounded by `1` on `[-1, 1]`, realizing the exact QSVT post-selection
probability and pure-state fidelity. -/
theorem exists_qsvtBlockEncoding_aeval_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hspec : ∀ k : Fin N, hA.eigenvalues k ∈ Set.Icc (-1 : ℝ) 1)
    {τ : ℝ} (hτ : 0 < τ) {pHat : ℝ[X]}
    (hbdd : IsQSVTPolyBounded (normalizePoly τ pHat)) :
    ∃ U : Matrix (Fin (2 ^ 1) × Fin N) (Fin (2 ^ 1) × Fin N) ℂ,
      QSVTBlockEncoding 1 U (Polynomial.aeval A pHat) τ ∧
        U.IsHermitian ∧
        (∀ b : Fin N → ℝ,
          QuantumInformation.postSelectProb U 0 (realToComplexState b) =
            qsvtPostSelectProb (normalizePoly τ pHat) A b) ∧
        (∀ b : Fin N → ℝ,
          let ψOut := QuantumInformation.postSelectVec U 0 (realToComplexState b)
          QuantumInformation.pureStateFidelity
              (realToComplexState (classicalUnitSol A b).ofLp) (‖ψOut‖⁻¹ • ψOut) =
            qsvtFidelity A b pHat) := by
  let P : Matrix (Fin N) (Fin N) ℂ := (Polynomial.aeval A pHat).map Complex.ofReal
  have hP_herm : P.IsHermitian := by
    ext i j
    simp only [P, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun (hA.aeval pHat).eq i) j)
  have hP_norm : ‖P‖ ≤ τ :=
    (QuantumInformation.l2_opNorm_map_ofReal _).trans_le
      (l2_opNorm_aeval_le_of_isQSVTPolyBounded hA hspec hτ hbdd)
  let U := QuantumInformation.halmosBlockUnitary (((τ⁻¹ : ℝ) : ℂ) • P)
  have hube := QuantumInformation.isUnitaryBlockEncoding_halmosBlockUnitary hP_herm hτ hP_norm
  refine ⟨U, (qsvtBlockEncoding_iff 1 U (Polynomial.aeval A pHat) τ).mpr hube,
    QuantumInformation.isHermitian_halmosBlockUnitary_smul hP_herm τ,
    fun b ↦ (postSelectProb_qsvt_eq hτ hube.topLeftBlock_eq b).1,
    fun b ↦ (pureStateFidelity_qsvt_eq hube.topLeftBlock_eq b).1.trans
      (qsvtFidelity_normalizePoly hτ A b pHat)⟩

/-- Unconditional end-to-end QSVT pipeline non-vacuity witness on `A = diag(1/2, 1)`,
`b = ![1, 0]`, `pHat(x) = (8/5) x`, and `τ = 2`: `A` is positive definite, `b ≠ 0`,
`maxEigResidual ≤ 3/5`, `normalizePoly τ pHat` is bounded by `1` on `[-1, 1]`, a `1`-ancilla
Hermitian unitary block encoding of `pHat(A)` exists, the relative compliance error is at most
`3/5`, and the QSVT state fidelity is at least `1 - (3/5)²`. -/
theorem qsvt_end_to_end_pipeline_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
    let b : Fin 2 → ℝ := ![1, 0]
    let pHat : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
    let τ : ℝ := 2
    ∃ hA : A.PosDef,
      b ≠ 0 ∧
        maxEigResidual hA.isHermitian.eigenvalues pHat ≤ 3 / 5 ∧
        IsQSVTPolyBounded (normalizePoly τ pHat) ∧
        (∃ U : Matrix (Fin (2 ^ 1) × Fin 2) (Fin (2 ^ 1) × Fin 2) ℂ,
          QSVTBlockEncoding 1 U (Polynomial.aeval A pHat) τ ∧ U.IsHermitian) ∧
        (let p := normalizePoly τ pHat;
          |qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b) -
              classicalCompliance A b| / classicalCompliance A b ≤ 3 / 5) ∧
        1 - (3 / 5 : ℝ) ^ 2 ≤ qsvtFidelity A b pHat := by
  intro A b pHat τ
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb : b ≠ 0 := fun h0 ↦ by simpa [b] using congrFun h0 0
  have heig_mem :
      ∀ k : Fin 2, hA.isHermitian.eigenvalues k = 1 / 2 ∨ hA.isHermitian.eigenvalues k = 1 := by
    intro k
    let v := (hA.isHermitian.eigenvectorBasis k).ofLp
    have hv_norm : ‖hA.isHermitian.eigenvectorBasis k‖ = 1 :=
      hA.isHermitian.eigenvectorBasis.orthonormal.1 k
    have hev := hA.isHermitian.mulVec_eigenvectorBasis k
    have hev0 : (1 / 2 : ℝ) * v 0 = hA.isHermitian.eigenvalues k * v 0 := by
      simpa [A, v, Matrix.mulVec_diagonal] using congrFun hev 0
    have hev1 : (1 : ℝ) * v 1 = hA.isHermitian.eigenvalues k * v 1 := by
      simpa [A, v, Matrix.mulVec_diagonal] using congrFun hev 1
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ by
        have hvz : hA.isHermitian.eigenvectorBasis k = 0 := by
          ext i; fin_cases i <;> simp [v, hv0, hv1]
        rw [hvz, norm_zero] at hv_norm; norm_num at hv_norm
      exact Or.inr (mul_right_cancel₀ hv1 (by linarith))
    · exact Or.inl (mul_right_cancel₀ hv0 (by linarith))
  have hspec : ∀ k : Fin 2, hA.isHermitian.eigenvalues k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    rcases heig_mem k with hk | hk <;> rw [hk] <;> constructor <;> norm_num
  have hres : maxEigResidual hA.isHermitian.eigenvalues pHat ≤ 3 / 5 := by
    rw [maxEigResidual_def, Finset.sup'_le_iff]
    intro k _; rcases heig_mem k with hk | hk <;> simp [pHat, hk] <;> norm_num
  have hbdd : IsQSVTPolyBounded (normalizePoly τ pHat) := by
    rw [isQSVTPolyBounded_iff]; intro x hx; rw [normalizePoly_eval]
    simp only [pHat, τ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_mul]
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx
    have hconst : |(2 : ℝ)⁻¹| * |8 / 5| = 4 / 5 := by norm_num
    nlinarith [abs_nonneg x]
  obtain ⟨U, hube, hUherm, _, _⟩ :=
    exists_qsvtBlockEncoding_aeval_one hA.isHermitian hspec (by norm_num : (0 : ℝ) < τ) hbdd
  refine ⟨hA, hb, hres, hbdd, ⟨U, hube, hUherm⟩,
    (qsvtCompliance_rel_error_le_maxEigResidual hA hb pHat (by norm_num : (0 : ℝ) < τ)).trans hres,
    one_sub_sq_le_qsvtFidelity hA hb (by norm_num : (0 : ℝ) ≤ 3 / 5) hres
      (by norm_num : (3 / 5 : ℝ) < 1)⟩

end QSVTMetricsAndBounds

/-! ### 3. Robustness to Eigenvalue Perturbations -/

section PerturbationStability

/-- Multiplicative eigenvalue perturbation model `λ̂_k = λ_k (1 + δ_k)`. -/
noncomputable def perturbedEig {K : ℕ} (lam δ : Fin K → ℝ) (k : Fin K) : ℝ :=
  lam k * (1 + δ k)

/-- Definitional formula for `perturbedEig`. -/
theorem perturbedEig_def {K : ℕ} (lam δ : Fin K → ℝ) :
    perturbedEig lam δ = fun k ↦ lam k * (1 + δ k) := by
  rfl

/-- Coordinate evaluation of `perturbedEig`. -/
@[simp, grind =]
theorem perturbedEig_apply {K : ℕ} (lam δ : Fin K → ℝ) (k : Fin K) :
    perturbedEig lam δ k = lam k * (1 + δ k) := by
  rfl

/-- At zero relative perturbation `δ = 0`, `perturbedEig lam 0 = lam`. -/
@[simp]
theorem perturbedEig_zero {K : ℕ} (lam : Fin K → ℝ) :
    perturbedEig lam 0 = lam := by
  ext k
  simp

/-- Positivity of perturbed eigenvalues when `0 < lam k` and `|δ k| ≤ η < 1`. -/
theorem perturbedEig_pos {K : ℕ} {lam δ : Fin K → ℝ} (hlam : ∀ k, 0 < lam k)
    {η : ℝ} (hη : η < 1) (hδ : ∀ k, |δ k| ≤ η) (k : Fin K) :
    0 < perturbedEig lam δ k := by
  rw [perturbedEig_apply]
  have h1 : -η ≤ δ k := (abs_le.mp (hδ k)).1
  exact mul_pos (hlam k) (by linarith)

private lemma mul_spectralCorrectedPoly_eval_aux {K n₀ : ℕ} {μ : Fin K → ℝ}
    (hKn : K ≤ n₀) (hinj : Function.Injective μ) (hpos : ∀ k, 0 < μ k)
    (p₀ : ℝ[X]) (k : Fin K) :
    μ k * (spectralCorrectedPoly μ n₀ p₀).eval (μ k) = 1 := by
  have hcoeff :
      spectralCorrCoeff μ n₀ p₀ =
        Polynomial.oddWeightedChebyshevPseudoinv μ n₀ *ᵥ spectralResidual μ p₀ := by
    rw [spectralCorrCoeff_def, spectralMultipliers_def, spectralGramMatrix_def,
      spectralBasisMatrix_def, Matrix.mulVec_mulVec,
      Polynomial.oddWeightedChebyshevPseudoinv_def]
  have hcorr :
      μ k * (spectralCorrPoly μ n₀ p₀).eval (μ k) = spectralResidual μ p₀ k := by
    rw [spectralCorrPoly_def, ← Polynomial.oddWeightedChebyshevMatrix_mulVec, hcoeff,
      Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv hKn hinj hpos]
  rw [spectralCorrectedPoly_eval, mul_add, hcorr, spectralResidual_apply]
  ring

/-- Exact interpolation of `spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀` at the supplied
perturbed eigenvalues `perturbedEig lam δ`. -/
theorem perturbedEig_mul_spectralCorrectedPoly_eval {K n₀ : ℕ} {lam δ : Fin K → ℝ}
    (hKn : K ≤ n₀) (hinj : Function.Injective (perturbedEig lam δ))
    (hpos : ∀ k, 0 < perturbedEig lam δ k) (p₀ : ℝ[X]) (k : Fin K) :
    perturbedEig lam δ k *
      (spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀).eval (perturbedEig lam δ k) = 1 :=
  mul_spectralCorrectedPoly_eval_aux hKn hinj hpos p₀ k

/-- Residual bound at each true eigenvalue `lam k` when `spectralCorrectedPoly` is constructed
from perturbed eigenvalues `perturbedEig lam δ` with `|δ k| ≤ η < 1`. -/
theorem abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le {K n₀ : ℕ} {lam δ : Fin K → ℝ}
    (hKn : K ≤ n₀) (hinj : Function.Injective (perturbedEig lam δ))
    (hpos : ∀ j, 0 < perturbedEig lam δ j) (p₀ : ℝ[X]) {η : ℝ} (hη : η < 1)
    {k : Fin K} (hδk : |δ k| ≤ η) :
    let pSC := spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀
    |lam k * pSC.eval (lam k) - 1| ≤
      η / (1 - η) + |lam k| * |pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)| := by
  intro pSC
  have hη0 : 0 ≤ η := (abs_nonneg (δ k)).trans hδk
  have h1mη : 0 < 1 - η := sub_pos.mpr hη
  have h1d_ge : 1 - η ≤ 1 + δ k := by linarith [(abs_le.mp hδk).1]
  have h1d_pos : 0 < 1 + δ k := lt_of_lt_of_le h1mη h1d_ge
  have hinterp : lam k * (1 + δ k) * pSC.eval (perturbedEig lam δ k) = 1 := by
    simpa [pSC] using perturbedEig_mul_spectralCorrectedPoly_eval hKn hinj hpos p₀ k
  have hval : lam k * pSC.eval (perturbedEig lam δ k) = 1 / (1 + δ k) := by
    apply eq_div_of_mul_eq h1d_pos.ne'
    linarith
  have hsplit :
      lam k * pSC.eval (lam k) - 1 =
        -(δ k / (1 + δ k)) + lam k * (pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)) := by
    have h1d_ne : 1 + δ k ≠ 0 := h1d_pos.ne'
    calc
      lam k * pSC.eval (lam k) - 1
          = (lam k * pSC.eval (perturbedEig lam δ k) - 1) +
              lam k * (pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)) := by ring
      _ = (1 / (1 + δ k) - 1) +
            lam k * (pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)) := by rw [hval]
      _ = -(δ k / (1 + δ k)) +
            lam k * (pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)) := by
            congr 1
            field_simp
            ring
  have hterm1 : |-(δ k / (1 + δ k))| ≤ η / (1 - η) := by
    rw [abs_neg, abs_div, abs_of_pos h1d_pos]
    exact div_le_div₀ hη0 hδk h1mη h1d_ge
  calc
    |lam k * pSC.eval (lam k) - 1|
        = |-(δ k / (1 + δ k)) +
            lam k * (pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k))| := by rw [hsplit]
    _ ≤ |-(δ k / (1 + δ k))| +
          |lam k * (pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k))| := abs_add_le _ _
    _ = |-(δ k / (1 + δ k))| +
          |lam k| * |pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)| := by rw [abs_mul]
    _ ≤ η / (1 - η) + |lam k| * |pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)| :=
        add_le_add hterm1 le_rfl

/-- Mean-value Lipschitz bound for any real polynomial `p` on `[u, v]`: if `|p'(t)| ≤ L` on
`[u, v]`, then `|p(x) - p(y)| ≤ L * |x - y|` for all `x, y ∈ [u, v]`. -/
theorem abs_eval_sub_eval_le_of_abs_derivative_le (p : ℝ[X]) {u v L : ℝ}
    (hderiv : ∀ t ∈ Set.Icc u v, |p.derivative.eval t| ≤ L)
    {x y : ℝ} (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    |p.eval x - p.eval y| ≤ L * |x - y| := by
  have hf : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ (fun s ↦ p.eval s) t :=
    fun t _ ↦ p.differentiableAt
  have hbound : ∀ t ∈ Set.Icc u v, ‖deriv (fun s ↦ p.eval s) t‖ ≤ L := by
    intro t ht
    rw [Polynomial.deriv, Real.norm_eq_abs]
    exact hderiv t ht
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hf hbound (convex_Icc u v) hy hx

/-- Explicit `O(η)` linear perturbation bound at normalized eigenvalues `lam k ∈ [0, 1]` when
`|p_{SC}'(t)| ≤ L` on `[0, 1 + η]`. -/
theorem abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le_linear
    {K n₀ : ℕ} {lam δ : Fin K → ℝ}
    (hKn : K ≤ n₀) (hinj : Function.Injective (perturbedEig lam δ))
    (hpos : ∀ j, 0 < perturbedEig lam δ j) (p₀ : ℝ[X]) {η L : ℝ}
    (hη : η < 1) {k : Fin K} (hlamk : lam k ∈ Set.Icc (0 : ℝ) 1) (hδk : |δ k| ≤ η)
    (hL0 : 0 ≤ L)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 + η),
      |(spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀).derivative.eval t| ≤ L) :
    let pSC := spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀
    |lam k * pSC.eval (lam k) - 1| ≤ (1 / (1 - η) + L) * η := by
  intro pSC
  have hη0 : 0 ≤ η := (abs_nonneg (δ k)).trans hδk
  have hx_mem : lam k ∈ Set.Icc (0 : ℝ) (1 + η) :=
    ⟨hlamk.1, hlamk.2.trans (by linarith)⟩
  have hy_mem : perturbedEig lam δ k ∈ Set.Icc (0 : ℝ) (1 + η) := by
    rw [perturbedEig_apply]
    have hd_lo : -η ≤ δ k := (abs_le.mp hδk).1
    have hd_hi : δ k ≤ η := (abs_le.mp hδk).2
    refine ⟨mul_nonneg hlamk.1 (by linarith), ?_⟩
    calc
      lam k * (1 + δ k) ≤ 1 * (1 + η) :=
        mul_le_mul hlamk.2 (by linarith) (by linarith) zero_le_one
      _ = 1 + η := one_mul _
  have hlip := abs_eval_sub_eval_le_of_abs_derivative_le pSC hderiv hx_mem hy_mem
  have hdiff : |lam k - perturbedEig lam δ k| ≤ |lam k| * η := by
    have heq : lam k - perturbedEig lam δ k = -(lam k * δ k) := by
      rw [perturbedEig_apply]
      ring
    rw [heq, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hδk (abs_nonneg _)
  have habs_lam : |lam k| ≤ 1 := by
    rw [abs_of_nonneg hlamk.1]
    exact hlamk.2
  have hbase := abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le hKn hinj hpos p₀ hη hδk
  have hstep1 :
      |lam k| * |pSC.eval (lam k) - pSC.eval (perturbedEig lam δ k)| ≤
        |lam k| * (L * |lam k - perturbedEig lam δ k|) :=
    mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  have hstep2 :
      |lam k| * (L * |lam k - perturbedEig lam δ k|) ≤
        |lam k| * (L * (|lam k| * η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hL0) (abs_nonneg _)
  have hstep3 : |lam k| * (L * (|lam k| * η)) ≤ L * η := by
    have h1 : |lam k| * η ≤ 1 * η := mul_le_mul_of_nonneg_right habs_lam hη0
    have h2 : L * (|lam k| * η) ≤ L * η := by
      simpa using mul_le_mul_of_nonneg_left h1 hL0
    calc
      |lam k| * (L * (|lam k| * η)) ≤ 1 * (L * η) :=
        mul_le_mul habs_lam h2 (by positivity) zero_le_one
      _ = L * η := one_mul _
  have hrhs : η / (1 - η) + L * η = (1 / (1 - η) + L) * η := by
    have h1mη : 1 - η ≠ 0 := (sub_pos.mpr hη).ne'
    field_simp
  linarith

/-- Unconditional `O(η)` linear perturbation stability: for any distinct positive perturbed
eigenvalues `perturbedEig lam δ` with `K ≤ n₀` and `|δ k| ≤ η < 1` at `lam k ∈ [0, 1]`, there
exists `L ≥ 0` (the maximum of `|p_{SC}'|` on `[0, 1 + η]`) such that
`|lam k * p_{SC}(lam k) - 1| ≤ (1 / (1 - η) + L) * η`. -/
theorem exists_linear_bound_spectralCorrectedPoly_perturbedEig
    {K n₀ : ℕ} {lam δ : Fin K → ℝ}
    (hKn : K ≤ n₀) (hinj : Function.Injective (perturbedEig lam δ))
    (hpos : ∀ j, 0 < perturbedEig lam δ j) (p₀ : ℝ[X]) {η : ℝ}
    (hη : η < 1) {k : Fin K} (hlamk : lam k ∈ Set.Icc (0 : ℝ) 1) (hδk : |δ k| ≤ η) :
    ∃ L : ℝ, 0 ≤ L ∧
      |lam k * (spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀).eval (lam k) - 1| ≤
        (1 / (1 - η) + L) * η := by
  let pSC := spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀
  have hη0 : 0 ≤ η := (abs_nonneg (δ k)).trans hδk
  have hs_ne : (Set.Icc (0 : ℝ) (1 + η)).Nonempty := ⟨0, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hs_ne
    pSC.derivative.continuous.abs.continuousOn
  exact ⟨|pSC.derivative.eval t₀|, abs_nonneg _,
    abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le_linear
      hKn hinj hpos p₀ hη hlamk hδk (abs_nonneg _) fun t ht ↦ ht₀_max ht⟩

private lemma continuousAt_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd : ContinuousAt (fun x ↦ f a x + ∑ i ∈ s, f i x) x₀ := h1.add h2
    refine hadd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.sum_insert ha]

/-- Exact vanishing of the true-eigenvalue residual in the small-perturbation limit `δ → 0`
for any fixed base polynomial `p₀` and distinct positive true eigenvalues `lam`. -/
theorem tendsto_spectralCorrectedPoly_perturbedEig_residual_zero
    {K n₀ : ℕ} {lam : Fin K → ℝ} (hKn : K ≤ n₀) (hinj : Function.Injective lam)
    (hpos : ∀ j, 0 < lam j) (p₀ : ℝ[X]) (k : Fin K) :
    Filter.Tendsto
      (fun δ : Fin K → ℝ ↦
        lam k * (spectralCorrectedPoly (perturbedEig lam δ) n₀ p₀).eval (lam k) - 1)
      (nhds 0) (nhds 0) := by
  let μ : (Fin K → ℝ) → Fin K → ℝ := fun δ ↦ perturbedEig lam δ
  have hμ_cont : Continuous μ := by
    refine continuous_pi fun j ↦ ?_
    exact continuous_const.mul (continuous_const.add (continuous_apply j))
  let B : (Fin K → ℝ) → Matrix (Fin K) (Fin n₀) ℝ :=
    fun δ ↦ spectralBasisMatrix (μ δ) n₀
  have hB_entry : ∀ i j, Continuous (fun δ ↦ B δ i j) := by
    intro i j
    simp only [B, spectralBasisMatrix_apply]
    exact ((continuous_apply i).comp hμ_cont).mul
      ((Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).continuous.comp
        ((continuous_apply i).comp hμ_cont))
  let G : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ := fun δ ↦ spectralGramMatrix (μ δ) n₀
  have hG_cont : Continuous G := by
    refine continuous_matrix fun i j ↦ ?_
    have hGij : (fun δ ↦ G δ i j) = fun δ ↦ ∑ l : Fin n₀, B δ i l * B δ j l := by
      ext δ
      dsimp only [G, B]
      rw [spectralGramMatrix_def, Matrix.mul_apply]
      rfl
    rw [hGij]
    exact continuous_iff_continuousAt.mpr fun x₀ ↦
      continuousAt_finset_sum_aux Finset.univ fun l _ ↦
        (hB_entry i l).continuousAt.mul (hB_entry j l).continuousAt
  have hG0_unit : IsUnit (G 0) := by
    simp only [G, μ, perturbedEig_zero, spectralGramMatrix_def, spectralBasisMatrix_def]
    exact Polynomial.isUnit_oddWeightedChebyshevMatrix_mul_transpose hKn hinj hpos
  have hdet0_ne : (G 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (G 0)).mp hG0_unit).ne_zero
  have hdet_cont : Continuous (fun δ ↦ (G δ).det) := hG_cont.matrix_det
  have hadj_cont : Continuous (fun δ ↦ (G δ).adjugate) := hG_cont.matrix_adjugate
  have hGinv_contAt : ContinuousAt (fun δ ↦ (G δ)⁻¹) 0 := by
    have hev_ne : ∀ᶠ δ in nhds (0 : Fin K → ℝ), (G δ).det ≠ 0 :=
      hdet_cont.continuousAt.eventually_ne hdet0_ne
    have hcongr :
        (fun δ ↦ (G δ)⁻¹) =ᶠ[nhds 0] fun δ ↦ ((G δ).det)⁻¹ • (G δ).adjugate := by
      filter_upwards [hev_ne] with δ hne
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ContinuousAt.congr
      ((hdet_cont.continuousAt.inv₀ hdet0_ne).smul hadj_cont.continuousAt) hcongr.symm
  let r : (Fin K → ℝ) → Fin K → ℝ := fun δ ↦ spectralResidual (μ δ) p₀
  have hr_entry : ∀ j, Continuous (fun δ ↦ r δ j) := by
    intro j
    simp only [r, spectralResidual_apply]
    exact continuous_const.sub
      (((continuous_apply j).comp hμ_cont).mul
        (p₀.continuous.comp ((continuous_apply j).comp hμ_cont)))
  have hmult_entry : ∀ l, ContinuousAt (fun δ ↦ spectralMultipliers (μ δ) n₀ p₀ l) 0 := by
    intro l
    have h_eq :
        (fun δ ↦ spectralMultipliers (μ δ) n₀ p₀ l) =
          fun δ ↦ ∑ m : Fin K, (G δ)⁻¹ l m * r δ m := by
      ext δ
      rw [spectralMultipliers_def]
      rfl
    rw [h_eq]
    refine continuousAt_finset_sum_aux Finset.univ fun m _ ↦ ?_
    have hinv_lm : ContinuousAt (fun δ ↦ (G δ)⁻¹ l m) 0 :=
      (continuous_apply m).continuousAt.comp ((continuous_apply l).continuousAt.comp hGinv_contAt)
    exact hinv_lm.mul (hr_entry m).continuousAt
  have hcoeff_entry : ∀ j, ContinuousAt (fun δ ↦ spectralCorrCoeff (μ δ) n₀ p₀ j) 0 := by
    intro j
    have h_eq :
        (fun δ ↦ spectralCorrCoeff (μ δ) n₀ p₀ j) =
          fun δ ↦ ∑ l : Fin K, B δ l j * spectralMultipliers (μ δ) n₀ p₀ l := by
      ext δ
      rw [spectralCorrCoeff_def]
      rfl
    rw [h_eq]
    refine continuousAt_finset_sum_aux Finset.univ fun l _ ↦ ?_
    exact (hB_entry l j).continuousAt.mul (hmult_entry l)
  have heval_contAt :
      ContinuousAt
        (fun δ ↦ lam k * (spectralCorrectedPoly (μ δ) n₀ p₀).eval (lam k) - 1) 0 := by
    have hsc_eq :
        (fun δ ↦ lam k * (spectralCorrectedPoly (μ δ) n₀ p₀).eval (lam k) - 1) =
          fun δ ↦ lam k * (p₀.eval (lam k) +
            ∑ j : Fin n₀, spectralCorrCoeff (μ δ) n₀ p₀ j *
              (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (lam k)) - 1 := by
      ext δ
      rw [spectralCorrectedPoly_eval, spectralCorrPoly_eval]
    rw [hsc_eq]
    refine (continuousAt_const.mul (continuousAt_const.add ?_)).sub continuousAt_const
    exact continuousAt_finset_sum_aux Finset.univ fun j _ ↦
      (hcoeff_entry j).mul continuousAt_const
  have hval0 :
      lam k * (spectralCorrectedPoly (μ 0) n₀ p₀).eval (lam k) - 1 = 0 := by
    simp only [μ, perturbedEig_zero]
    rw [mul_spectralCorrectedPoly_eval_aux hKn hinj hpos p₀ k, sub_self]
  have ht := heval_contAt.tendsto
  rw [hval0] at ht
  exact ht

end PerturbationStability

/-! ### 4. Spectral Extension -/

section SpectralExtension

/-- When `spectralExtMatrix n₀ lam` is nonsingular (`IsUnit`), `spectralExtCoeff n₀ lam p₀` is
the unique solution of the `K × K` spectral-extension linear system. -/
theorem spectralExtMatrix_mulVec_spectralExtCoeff {K : ℕ} {n₀ : ℕ} {lam : Fin K → ℝ}
    (hExt : IsUnit (spectralExtMatrix n₀ lam)) (p₀ : ℝ[X]) :
    spectralExtMatrix n₀ lam *ᵥ spectralExtCoeff n₀ lam p₀ = spectralResidual lam p₀ ∧
      ∀ e : Fin K → ℝ,
        spectralExtMatrix n₀ lam *ᵥ e = spectralResidual lam p₀ ↔
          e = spectralExtCoeff n₀ lam p₀ := by
  have hdet : IsUnit (spectralExtMatrix n₀ lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hExt
  have hsol :
      spectralExtMatrix n₀ lam *ᵥ spectralExtCoeff n₀ lam p₀ = spectralResidual lam p₀ := by
    rw [spectralExtCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  refine ⟨hsol, fun e ↦ ⟨fun he ↦ ?_, fun he ↦ he ▸ hsol⟩⟩
  rw [spectralExtCoeff_def, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Exact reciprocal interpolation `lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) = 1` at all
`K` eigenvalues whenever `IsUnit (spectralExtMatrix n₀ lam)`. -/
theorem mul_spectralExtPoly_eval {K : ℕ} {n₀ : ℕ} {lam : Fin K → ℝ}
    (hExt : IsUnit (spectralExtMatrix n₀ lam)) (p₀ : ℝ[X]) (k : Fin K) :
    lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) = 1 := by
  have hsys := congrFun (spectralExtMatrix_mulVec_spectralExtCoeff hExt p₀).1 k
  have hmv :
      (spectralExtMatrix n₀ lam *ᵥ spectralExtCoeff n₀ lam p₀) k =
        lam k * ∑ l : Fin K, spectralExtCoeff n₀ lam p₀ l *
          (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval (lam k) := by
    simp only [Matrix.mulVec, dotProduct, spectralExtMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [spectralExtPoly_eval, mul_add, ← hmv, hsys, spectralResidual_apply]
  ring

/-- Spectral extension achieves zero discrete residual `HasDiscreteAccuracy lam 0` whenever
`IsUnit (spectralExtMatrix n₀ lam)`. -/
theorem hasDiscreteAccuracy_spectralExtPoly {K : ℕ} {n₀ : ℕ} {lam : Fin K → ℝ}
    (hExt : IsUnit (spectralExtMatrix n₀ lam)) (p₀ : ℝ[X]) :
    HasDiscreteAccuracy lam 0 (spectralExtPoly n₀ lam p₀) := by
  rw [hasDiscreteAccuracy_iff]
  intro k
  rw [mul_spectralExtPoly_eval hExt p₀ k, sub_self, abs_zero]

/-- Chebyshev coefficient concatenation identity: extending
`p₀ = Polynomial.oddChebyshevExpand c₀` by `K` higher-degree odd Chebyshev terms appends
`spectralExtCoeff` while leaving all `n₀` base coefficients `c₀` untouched. -/
theorem spectralExtPoly_oddChebyshevExpand {K n₀ : ℕ} (lam : Fin K → ℝ) (c₀ : Fin n₀ → ℝ) :
    let p₀ := Polynomial.oddChebyshevExpand c₀
    spectralExtPoly n₀ lam p₀ =
      Polynomial.oddChebyshevExpand (Fin.append c₀ (spectralExtCoeff n₀ lam p₀)) := by
  intro p₀
  rw [Polynomial.oddChebyshevExpand_def, Fin.sum_univ_add]
  have hleft :
      (∑ j : Fin n₀,
        Polynomial.C (Fin.append c₀ (spectralExtCoeff n₀ lam p₀) (Fin.castAdd K j)) *
          Polynomial.Chebyshev.T ℝ (2 * (Fin.castAdd K j).1 + 1 : ℕ)) = p₀ := by
    rw [show p₀ = Polynomial.oddChebyshevExpand c₀ from rfl, Polynomial.oddChebyshevExpand_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_left]
  have hright :
      (∑ l : Fin K,
        Polynomial.C (Fin.append c₀ (spectralExtCoeff n₀ lam p₀) (Fin.natAdd n₀ l)) *
          Polynomial.Chebyshev.T ℝ (2 * (Fin.natAdd n₀ l).1 + 1 : ℕ)) =
      ∑ l : Fin K,
        Polynomial.C (spectralExtCoeff n₀ lam p₀ l) *
          Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Fin.append_right]
  rw [hleft, hright, ← spectralExtPoly_def]

/-- Subspace membership and odd parity of `spectralExtPoly`: if
`p₀ ∈ Polynomial.oddPolySubmodule n₀`, then
`spectralExtPoly n₀ lam p₀ ∈ Polynomial.oddPolySubmodule (n₀ + K)` and is odd. -/
theorem spectralExtPoly_mem_oddPolySubmodule {K n₀ : ℕ} (lam : Fin K → ℝ) {p₀ : ℝ[X]}
    (hp₀ : p₀ ∈ Polynomial.oddPolySubmodule n₀) :
    spectralExtPoly n₀ lam p₀ ∈ Polynomial.oddPolySubmodule (n₀ + K) ∧
      Polynomial.IsOddPoly (spectralExtPoly n₀ lam p₀) := by
  let c₀ : Fin n₀ → ℝ := (Polynomial.oddChebyshevEquiv n₀).symm ⟨p₀, hp₀⟩
  have hp₀_eq : p₀ = Polynomial.oddChebyshevExpand c₀ :=
    (Polynomial.oddChebyshevExpand_symm_oddChebyshevEquiv n₀ ⟨p₀, hp₀⟩).symm
  have hmem : spectralExtPoly n₀ lam p₀ ∈ Polynomial.oddPolySubmodule (n₀ + K) := by
    rw [hp₀_eq, spectralExtPoly_oddChebyshevExpand]
    exact Polynomial.oddChebyshevExpand_mem _
  exact ⟨hmem, (Polynomial.mem_oddPolySubmodule_iff.mp hmem).1⟩

/-- Exact preservation of the first `n₀` odd Chebyshev coordinates of `p₀` under spectral
extension. -/
theorem oddChebyshevEquiv_symm_spectralExtPoly_left {K n₀ : ℕ} (lam : Fin K → ℝ)
    (c₀ : Fin n₀ → ℝ) (j : Fin n₀) :
    let p₀ := Polynomial.oddChebyshevExpand c₀
    let hmem :=
      (spectralExtPoly_mem_oddPolySubmodule lam (Polynomial.oddChebyshevExpand_mem c₀)).1
    (Polynomial.oddChebyshevEquiv (n₀ + K)).symm ⟨spectralExtPoly n₀ lam p₀, hmem⟩
        (Fin.castAdd K j) = c₀ j := by
  intro p₀ hmem
  have happ :
      (Polynomial.oddChebyshevEquiv (n₀ + K)).symm ⟨spectralExtPoly n₀ lam p₀, hmem⟩ =
        Fin.append c₀ (spectralExtCoeff n₀ lam p₀) := by
    apply Polynomial.oddChebyshevExpand_injective (n₀ + K)
    rw [Polynomial.oddChebyshevExpand_symm_oddChebyshevEquiv,
      ← spectralExtPoly_oddChebyshevExpand]
  rw [happ, Fin.append_left]

/-- Degree bound for spectral extension: if `p₀ ∈ Polynomial.oddPolySubmodule n₀` with `1 ≤ n₀`,
then `spectralExtPoly n₀ lam p₀` has degree at most `(2 * n₀ - 1) + 2 * K`. -/
theorem natDegree_spectralExtPoly_le {K n₀ : ℕ} (lam : Fin K → ℝ) {p₀ : ℝ[X]}
    (hp₀ : p₀ ∈ Polynomial.oddPolySubmodule n₀) (hn₀ : 1 ≤ n₀) :
    (spectralExtPoly n₀ lam p₀).natDegree ≤ (2 * n₀ - 1) + 2 * K := by
  have hmem := (spectralExtPoly_mem_oddPolySubmodule lam hp₀).1
  rw [Polynomial.mem_oddPolySubmodule_iff_natDegree] at hmem
  rcases hmem.2 with ⟨h0, _⟩ | ⟨_, hdeg⟩
  · omega
  · omega

/-- Concrete nonsingularity and interpolation witness for spectral extension at `n₀ = 1`, `K = 1`,
`lam = ![1]`, and `p₀ = (4 / 5) T₁`: `spectralExtMatrix 1 ![1]` is invertible, the low-order
coefficient `4 / 5` is preserved, the extension coefficient is `1 / 5`, and exact interpolation
holds at `lam 0 = 1`. -/
theorem isUnit_spectralExtMatrix_one_one_witness :
    let lam : Fin 1 → ℝ := ![1]
    let c₀ : Fin 1 → ℝ := ![4 / 5]
    let p₀ : ℝ[X] := Polynomial.oddChebyshevExpand c₀
    IsUnit (spectralExtMatrix 1 lam) ∧
      spectralExtCoeff 1 lam p₀ 0 = 1 / 5 ∧
      lam 0 * (spectralExtPoly 1 lam p₀).eval (lam 0) = 1 ∧
      spectralExtPoly 1 lam p₀ = Polynomial.oddChebyshevExpand (![4 / 5, 1 / 5] : Fin 2 → ℝ) := by
  intro lam c₀ p₀
  have hT3_one : (Polynomial.Chebyshev.T ℝ 3).eval 1 = 1 := by
    have hT3 : Polynomial.Chebyshev.T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
      have h2 : Polynomial.Chebyshev.T ℝ 2 = 2 * Polynomial.X ^ 2 - 1 :=
        Polynomial.Chebyshev.T_two ℝ
      have h3 :
          Polynomial.Chebyshev.T ℝ 3 =
            2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 2 - Polynomial.Chebyshev.T ℝ 1 := by
        simpa using Polynomial.Chebyshev.T_add_two ℝ 1
      rw [h3, h2, Polynomial.Chebyshev.T_one]
      ring
    rw [hT3]
    simp
    norm_num
  have hM : spectralExtMatrix 1 lam = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, spectralExtMatrix_apply]
    have hidx : ((2 * (1 + (0 : Fin 1).1) + 1 : ℕ) : ℤ) = 3 := by norm_num
    rw [hidx]
    simp [lam, hT3_one]
  have hunit : IsUnit (spectralExtMatrix 1 lam) := by
    rw [hM]
    exact isUnit_one
  have hp₀_one : p₀.eval 1 = 4 / 5 := by
    simp [p₀, c₀, Polynomial.eval_oddChebyshevExpand, Polynomial.Chebyshev.T_one]
  have hcoeff : spectralExtCoeff 1 lam p₀ 0 = 1 / 5 := by
    rw [spectralExtCoeff_def, hM, inv_one, Matrix.one_mulVec, spectralResidual_apply]
    simp [lam, hp₀_one]
    norm_num
  refine ⟨hunit, hcoeff, mul_spectralExtPoly_eval hunit p₀ 0, ?_⟩
  rw [spectralExtPoly_oddChebyshevExpand]
  congr 1
  ext j
  fin_cases j
  · change Fin.append c₀ (spectralExtCoeff 1 lam p₀) (Fin.castAdd 1 0) = 4 / 5
    rw [Fin.append_left]
    simp [c₀]
  · change Fin.append c₀ (spectralExtCoeff 1 lam p₀) (Fin.natAdd 1 0) = 1 / 5
    rw [Fin.append_right, hcoeff]

end SpectralExtension

end Papers.arxiv_2603_03998

