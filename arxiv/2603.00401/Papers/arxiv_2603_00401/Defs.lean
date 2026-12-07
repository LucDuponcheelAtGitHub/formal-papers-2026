module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam P. McGuinness, "Genuine certifiable
   randomness from a black-box", arXiv:2603.00401 (v3), https://arxiv.org/abs/2603.00401.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.HilbertMeasurement
public import PaperLib.LinearAlgebra.QuantumInformation.BipartiteSeparability
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Born Rule, Non-Separable Quantum States, and Statistical Parameter Estimation

This module formalizes the foundational quantum-mechanical, statistical-estimation, and metric
definitions and theorems of `arXiv:2603.00401v3` under standard Lean axioms, building on the
canonical `PaperLib.LinearAlgebra.QuantumInformation` and
`PaperLib.Probability.MonteCarlo.Multilevel.Basic` libraries:

1. **Born rule, general quantum measurements, and non-eigenstate randomness**:
   - Quantum states (`IsQuantumState`), Born rule outcome probabilities (`bornProb`), general
     discrete completeness (`QuantumMeasurement`), Hermitian measurements
     (`IsHermitianMeasurement`), non-eigenstate randomness (`IsNonEigenstateMeasurement`),
     orthogonal projections (`IsOrthogonalProjection`), projective measurements
     (`IsProjectiveMeasurement`), and the projective equivalence
     `IsNonEigenstateMeasurement M ψ ↔ ∀ x, bornProb (M.op x) ψ < 1`.

2. **Separable and non-separable quantum states**:
   - Pure product vectors (`IsProductVector`), nontrivial bipartite Hilbert-space tensor
     decompositions (`IsBipartiteDecomposition`), separable and non-separable quantum states
     (`IsSeparableQuantumState`, `IsNonSeparableQuantumState`), and intrinsic non-separability
     (`IsIntrinsicallyNonSeparableState`).
   - Prime-dimension indivisibility across all candidate bipartite decompositions and
     non-separability, linear isomorphism, and cardinal dimension invariance under tensoring with a
     one-dimensional vacuum mode.

3. **Statistical parameter estimation (MSE, EMSE, Assumption 1, and Example 1)**:
   - Discrete and measure-theoretic mean squared error (`discreteMSE`, `measureMSE`, bridged to
     `ProbabilityTheory.meanSquaredError` via `measureMSE_real_eq_meanSquaredError`), expected mean
     squared error (`discreteEMSE`, `measureEMSE`), and no-measurement expected mean squared error
     (`discreteNoMeasEMSE`, `noMeasEMSE`).
   - Explicit formalization of Assumption 1 via parameter-independent estimators
     (`IsNoHiddenInfoEstimator`, `isNoHiddenInfoEstimator_const`,
     `measureEMSE_of_isNoHiddenInfoEstimator`) and quantum-outcome estimator kernels
     (`quantumOutcomeEstimatorKernel`, `measureMSE_quantumOutcomeEstimatorKernel`).
   - Uniform-prior Euclidean estimation on `[0, 2)` (`uniformEuclideanMSE`), proving the exact
     decomposition `1 / 3 + (θ_hat - 1) ^ 2`, the integrability equivalence
     `integrable_dist_sq_iff`, the unconditional `ℝ≥0∞` Lebesgue integral decomposition, Tonelli
     bridge, lower bounds, and Dirac uniqueness (`one_third_le_lintegral_uniformEuclideanMSE`,
     `lintegral_uniformEuclideanMSE_eq`, `lintegral_uniformEuclideanMSE_eq_one_third_iff`,
     `lintegral_uniformEuclideanMSE_eq_dirac_iff`, `lintegral_noMeasEMSE_uniformIco_eq`,
     `one_third_le_lintegral_noMeasEMSE_uniformIco`,
     `lintegral_noMeasEMSE_uniformIco_eq_dirac_iff`), the Bochner Fubini bridge
     `noMeasEMSE_uniformIco_eq_integral`, sharp lower bounds, uniqueness of the optimal Dirac
     estimator `Measure.dirac 1` (`noMeasEMSE_uniformIco_eq_dirac_iff`), and the finite discrete
     prior variance-bias decomposition (`finset_prior_mse_eq_var_add_bias_sq`).

4. **Circular arc-length phase metric space**:
   - Shortest circular arc-length distance (`circleArcDist`) and metric space structure on
     `PhaseCircleArc r` for positive scale `r > 0` (`metricSpacePhaseCircleArc`).

## Source correspondence

- `\label{eq:Born}` and Glossary Definition 7 (Born rule, lines 264, 666–672 of
  `arXiv:2603.00401v3`): `IsQuantumState`, `bornProb`, `bornProb_eq_inner_adjoint`,
  `QuantumMeasurement`, `IsHermitianMeasurement`, `tsum_bornProb_eq_one`, `sum_bornProb_eq_one`,
  `bornProb_le_one`.
- `\label{item:M1}`, and Remark 1 (lines 269–279 of `arXiv:2603.00401v3`):
  `IsNonEigenstateMeasurement`, `bornProb_eq_one_of_unit_eigenstate`,
  `bornProb_other_eq_zero_of_unit_eigenstate`, `IsOrthogonalProjection`,
  `IsProjectiveMeasurement`, `IsProjectiveMeasurement.isHermitian`,
  `IsProjectiveMeasurement.isNonEigenstateMeasurement_iff_bornProb_lt_one`.
- Glossary Definition 8 and Remark (Non-separable quantum states, lines 276–279, 452, 675–683 of
  `arXiv:2603.00401v3`): `IsProductVector`, `IsBipartiteDecomposition`, `IsSeparableQuantumState`,
  `IsNonSeparableQuantumState`, `IsIntrinsicallyNonSeparableState`,
  `not_isBipartiteDecomposition_of_prime_finrank`,
  `IsQuantumState.isNonSeparableQuantumState_of_prime_finrank`,
  `not_isBipartiteDecomposition_vacuum_right`, `not_isBipartiteDecomposition_vacuum_left`,
  `nonempty_linearEquiv_tensor_vacuum_right`, `nonempty_linearEquiv_tensor_vacuum_left`,
  `rank_tensor_vacuum_right`, `rank_tensor_vacuum_left`.
- `\label{def:mse}`, and
  `\label{ass:1}` (lines 319–345 of `arXiv:2603.00401v3`): `discreteMSE`, `discreteEMSE`,
  `discreteNoMeasEMSE`, `measureMSE`, `measureMSE_real_eq_meanSquaredError`, `measureEMSE`,
  `noMeasEMSE`, `IsNoHiddenInfoEstimator`, `isNoHiddenInfoEstimator_const`,
  `measureEMSE_of_isNoHiddenInfoEstimator`, `quantumOutcomeEstimatorKernel`,
  `measureMSE_quantumOutcomeEstimatorKernel`.
- `\label{ex:1}` (Example 1 and prior variance bound, lines 315–317, 330 of
  `arXiv:2603.00401v3`): `uniformEuclideanMSE`, `integrable_dist_sq_iff`,
  `one_third_le_lintegral_uniformEuclideanMSE`, `lintegral_uniformEuclideanMSE_eq`,
  `lintegral_uniformEuclideanMSE_eq_one_third_iff`, `lintegral_uniformEuclideanMSE_eq_dirac_iff`,
  `lintegral_noMeasEMSE_uniformIco_eq`, `one_third_le_lintegral_noMeasEMSE_uniformIco`,
  `lintegral_noMeasEMSE_uniformIco_eq_dirac_iff`, `noMeasEMSE_uniformIco_dirac`,
  `noMeasEMSE_uniformIco_eq_integral`, `one_third_le_noMeasEMSE_uniformIco`,
  `noMeasEMSE_uniformIco_eq_one_third_iff`, `noMeasEMSE_uniformIco_eq_dirac_iff`,
  `uniformEuclideanMSE_eq`, `one_third_le_uniformEuclideanMSE`,
  `uniformEuclideanMSE_eq_one_third_iff`, `finset_sum_uniformEuclideanMSE`,
  `one_third_le_finset_sum_uniformEuclideanMSE`, `finset_sum_uniformEuclideanMSE_eq_one_third_iff`,
  `integral_uniformEuclideanMSE`, `one_third_le_integral_uniformEuclideanMSE`,
  `integral_uniformEuclideanMSE_eq_one_third_iff`, `finset_prior_mse_eq_var_add_bias_sq`.
- Phase-circle geodesic arc-length geometry (Fig. 1c, lines 308, 353 of `arXiv:2603.00401v3`;
  see `Papers/arxiv_2603_00401/README.md` for formalization notes): `circleArcDist`,
  `PhaseCircleArc`, `instDistPhaseCircleArc`, `metricSpacePhaseCircleArc`.
-/

public section

open scoped InnerProductSpace TensorProduct

namespace Papers.arxiv_2603_00401

universe u

/-! ### 1. Born rule, quantum measurements, and non-eigenstate randomness -/

section BornRule

/-- A quantum state in a complex Hilbert space is a unit-norm vector `‖ψ‖ = 1`. -/
abbrev IsQuantumState := @QuantumInformation.IsNormalizedState

theorem isQuantumState_def {H : Type*} [SeminormedAddCommGroup H] (ψ : H) :
    IsQuantumState ψ = (‖ψ‖ = 1) := by rfl

theorem isQuantumState_iff {H : Type*} [SeminormedAddCommGroup H] (ψ : H) :
    IsQuantumState ψ ↔ ‖ψ‖ = 1 :=
  QuantumInformation.isNormalizedState_iff ψ

theorem IsQuantumState.norm_eq_one {H : Type*} [SeminormedAddCommGroup H] {ψ : H}
    (hψ : IsQuantumState ψ) : ‖ψ‖ = 1 :=
  (isQuantumState_iff ψ).mp hψ

theorem IsQuantumState.norm_sq_eq_one {H : Type*} [SeminormedAddCommGroup H] {ψ : H}
    (hψ : IsQuantumState ψ) : ‖ψ‖ ^ 2 = 1 := by
  rw [hψ.norm_eq_one, one_pow]

theorem IsQuantumState.ne_zero {H : Type*} [SeminormedAddCommGroup H] {ψ : H}
    (hψ : IsQuantumState ψ) : ψ ≠ 0 := by
  intro h
  have h1 : ‖ψ‖ = 1 := hψ.norm_eq_one
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- The Born rule probability `p_{|ψ⟩}(x) = ⟨ψ| X_x† X_x |ψ⟩ = ‖X_x ψ‖²` associated with a
continuous linear measurement operator `X` acting on a vector `ψ`. -/
abbrev bornProb := @QuantumInformation.bornProbOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem bornProb_def (X : H →L[ℂ] H) (ψ : H) : bornProb X ψ = ‖X ψ‖ ^ 2 :=
  QuantumInformation.bornProbOp_apply X ψ

theorem bornProb_apply (X : H →L[ℂ] H) (ψ : H) : bornProb X ψ = ‖X ψ‖ ^ 2 :=
  QuantumInformation.bornProbOp_apply X ψ

theorem bornProb_nonneg (X : H →L[ℂ] H) (ψ : H) : 0 ≤ bornProb X ψ :=
  QuantumInformation.bornProbOp_nonneg X ψ

/-- In a complete complex Hilbert space, the Born rule probability equals the inner product
`⟨ψ, X† (X ψ)⟩`. -/
theorem bornProb_eq_inner_adjoint [CompleteSpace H] (X : H →L[ℂ] H) (ψ : H) :
    (bornProb X ψ : ℂ) = ⟪ψ, (ContinuousLinearMap.adjoint X) (X ψ)⟫_ℂ :=
  QuantumInformation.bornProbOp_eq_inner_adjoint X ψ

/-- For a symmetric operator `X`, the Born rule probability equals `⟨ψ, X (X ψ)⟩`. -/
theorem bornProb_eq_inner_selfAdjoint (X : H →L[ℂ] H)
    (hX : ∀ u v : H, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ) (ψ : H) :
    (bornProb X ψ : ℂ) = ⟪ψ, X (X ψ)⟫_ℂ :=
  QuantumInformation.bornProbOp_eq_inner_selfAdjoint X hX ψ

end BornRule

/-- A discrete-outcome quantum measurement on `H` indexed by `ι`, consisting of continuous linear
measurement operators `op x` whose squared norms are summable and satisfy the completeness relation
`∑' x, ‖op x ψ‖² = ‖ψ‖²`. -/
abbrev QuantumMeasurement := @QuantumInformation.HilbertMeasurement

/-- Construct a `QuantumMeasurement` on a finite outcome type `ι` from finite sum completeness. -/
abbrev QuantumMeasurement.ofFintype := @QuantumInformation.HilbertMeasurement.ofFintype

/-- A quantum measurement is Hermitian if every measurement operator is symmetric with respect to
the complex inner product. -/
abbrev IsHermitianMeasurement := @QuantumInformation.HilbertMeasurement.IsHermitian

/-- Non-eigenstate randomness condition: for every outcome `x` and every nonzero scalar
`c ∈ ℂ \ {0}`, `M.op x ψ ≠ c • ψ`. -/
abbrev IsNonEigenstateMeasurement := @QuantumInformation.IsNonEigenstateMeasurement

/-- An orthogonal projection on `H` is a symmetric idempotent continuous linear operator. -/
abbrev IsOrthogonalProjection := @QuantumInformation.IsOrthogonalProjection

/-- A projective quantum measurement is a quantum measurement whose operators are all orthogonal
projections. -/
abbrev IsProjectiveMeasurement := @QuantumInformation.HilbertMeasurement.IsProjective

section MeasurementProperties

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem QuantumMeasurement.ofFintype_op [Fintype ι] (op : ι → (H →L[ℂ] H))
    (hcomplete : ∀ ψ : H, ∑ x : ι, ‖op x ψ‖ ^ 2 = ‖ψ‖ ^ 2) (x : ι) :
    (QuantumMeasurement.ofFintype op hcomplete).op x = op x :=
  QuantumInformation.HilbertMeasurement.ofFintype_op op hcomplete x

theorem isHermitianMeasurement_def (M : QuantumMeasurement ι H) :
    IsHermitianMeasurement M = (∀ (x : ι) (u v : H), ⟪M.op x u, v⟫_ℂ = ⟪u, M.op x v⟫_ℂ) :=
  QuantumInformation.HilbertMeasurement.isHermitian_def M

theorem isHermitianMeasurement_iff (M : QuantumMeasurement ι H) :
    IsHermitianMeasurement M ↔ ∀ (x : ι) (u v : H), ⟪M.op x u, v⟫_ℂ = ⟪u, M.op x v⟫_ℂ :=
  QuantumInformation.HilbertMeasurement.isHermitian_iff M

theorem summable_bornProb (M : QuantumMeasurement ι H) (ψ : H) :
    Summable (fun x : ι ↦ bornProb (M.op x) ψ) :=
  QuantumInformation.summable_bornProbOp M ψ

theorem tsum_bornProb_eq_norm_sq (M : QuantumMeasurement ι H) (ψ : H) :
    ∑' x : ι, bornProb (M.op x) ψ = ‖ψ‖ ^ 2 :=
  QuantumInformation.tsum_bornProbOp_eq_norm_sq M ψ

/-- For any unit quantum state `ψ`, the Born rule outcome probabilities sum to `1`. -/
theorem tsum_bornProb_eq_one (M : QuantumMeasurement ι H) {ψ : H} (hψ : IsQuantumState ψ) :
    ∑' x : ι, bornProb (M.op x) ψ = 1 :=
  QuantumInformation.tsum_bornProbOp_eq_one M hψ

theorem sum_bornProb_eq_norm_sq [Fintype ι] (M : QuantumMeasurement ι H) (ψ : H) :
    ∑ x : ι, bornProb (M.op x) ψ = ‖ψ‖ ^ 2 :=
  QuantumInformation.sum_bornProbOp_eq_norm_sq M ψ

/-- On a finite outcome space `ι`, the Born rule outcome probabilities on a unit state sum to
`1`. -/
theorem sum_bornProb_eq_one [Fintype ι] (M : QuantumMeasurement ι H) {ψ : H}
    (hψ : IsQuantumState ψ) :
    ∑ x : ι, bornProb (M.op x) ψ = 1 :=
  QuantumInformation.sum_bornProbOp_eq_one M hψ

/-- Each outcome probability of a quantum measurement on a unit quantum state is at most `1`. -/
theorem bornProb_le_one (M : QuantumMeasurement ι H) {ψ : H} (hψ : IsQuantumState ψ) (x : ι) :
    bornProb (M.op x) ψ ≤ 1 :=
  QuantumInformation.bornProbOp_le_one M hψ x

theorem isNonEigenstateMeasurement_def (M : QuantumMeasurement ι H) (ψ : H) :
    IsNonEigenstateMeasurement M ψ = (∀ x : ι, ∀ c : ℂ, c ≠ 0 → M.op x ψ ≠ c • ψ) :=
  QuantumInformation.isNonEigenstateMeasurement_def M ψ

theorem isNonEigenstateMeasurement_iff (M : QuantumMeasurement ι H) (ψ : H) :
    IsNonEigenstateMeasurement M ψ ↔ ∀ x : ι, ∀ c : ℂ, c ≠ 0 → M.op x ψ ≠ c • ψ :=
  QuantumInformation.isNonEigenstateMeasurement_iff M ψ

/-- If `ψ` is an eigenstate of `M.op x` with unit-modulus eigenvalue `c`, then outcome `x`
is observed with unit probability. -/
theorem bornProb_eq_one_of_unit_eigenstate (M : QuantumMeasurement ι H) {ψ : H}
    (hψ : IsQuantumState ψ) (x : ι) {c : ℂ} (hc : ‖c‖ = 1) (heig : M.op x ψ = c • ψ) :
    bornProb (M.op x) ψ = 1 :=
  QuantumInformation.bornProbOp_eq_one_of_unit_eigenstate M hψ x hc heig

/-- If outcome `x` has unit Born probability on a quantum state `ψ`, then every distinct outcome
`y ≠ x` has Born probability `0`. -/
theorem bornProb_other_eq_zero_of_bornProb_eq_one (M : QuantumMeasurement ι H) {ψ : H}
    (hψ : IsQuantumState ψ) {x : ι} (hx : bornProb (M.op x) ψ = 1) {y : ι} (hy : y ≠ x) :
    bornProb (M.op y) ψ = 0 :=
  QuantumInformation.bornProbOp_other_eq_zero_of_bornProbOp_eq_one M hψ hx hy

/-- If `ψ` is an eigenstate of `M.op x` with unit-modulus eigenvalue `c`, every other outcome
`y ≠ x` has zero Born probability. -/
theorem bornProb_other_eq_zero_of_unit_eigenstate (M : QuantumMeasurement ι H) {ψ : H}
    (hψ : IsQuantumState ψ) {x : ι} {c : ℂ} (hc : ‖c‖ = 1) (heig : M.op x ψ = c • ψ)
    {y : ι} (hy : y ≠ x) :
    bornProb (M.op y) ψ = 0 :=
  QuantumInformation.bornProbOp_other_eq_zero_of_unit_eigenstate M hψ hc heig hy

theorem isOrthogonalProjection_def (P : H →L[ℂ] H) :
    IsOrthogonalProjection P =
      ((∀ u v : H, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) ∧ ∀ u : H, P (P u) = P u) :=
  QuantumInformation.isOrthogonalProjection_def P

theorem isOrthogonalProjection_iff (P : H →L[ℂ] H) :
    IsOrthogonalProjection P ↔
      (∀ u v : H, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) ∧ ∀ u : H, P (P u) = P u :=
  QuantumInformation.isOrthogonalProjection_iff P

theorem isProjectiveMeasurement_def (M : QuantumMeasurement ι H) :
    IsProjectiveMeasurement M = (∀ x : ι, IsOrthogonalProjection (M.op x)) :=
  QuantumInformation.HilbertMeasurement.isProjective_def M

theorem isProjectiveMeasurement_iff (M : QuantumMeasurement ι H) :
    IsProjectiveMeasurement M ↔ ∀ x : ι, IsOrthogonalProjection (M.op x) :=
  QuantumInformation.HilbertMeasurement.isProjective_iff M

/-- Every projective quantum measurement is Hermitian. -/
theorem IsProjectiveMeasurement.isHermitian {M : QuantumMeasurement ι H}
    (hM : IsProjectiveMeasurement M) : IsHermitianMeasurement M :=
  QuantumInformation.HilbertMeasurement.IsProjective.isHermitian hM

theorem IsOrthogonalProjection.inner_sub_eq_zero {P : H →L[ℂ] H} (hP : IsOrthogonalProjection P)
    (ψ : H) : ⟪P ψ, ψ - P ψ⟫_ℂ = 0 :=
  QuantumInformation.IsOrthogonalProjection.inner_sub_eq_zero hP ψ

/-- Pythagorean decomposition `‖ψ‖² = ‖P ψ‖² + ‖ψ - P ψ‖²` for an orthogonal projection `P`. -/
theorem IsOrthogonalProjection.norm_sq_eq_add_norm_sq_sub {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) (ψ : H) :
    ‖ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2 :=
  QuantumInformation.IsOrthogonalProjection.norm_sq_eq_add_norm_sq_sub hP ψ

/-- For an orthogonal projection `P` and unit state `ψ`, `bornProb P ψ = 1` if and only if
`P ψ = ψ`. -/
theorem IsOrthogonalProjection.bornProb_eq_one_iff {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) {ψ : H} (hψ : IsQuantumState ψ) :
    bornProb P ψ = 1 ↔ P ψ = ψ :=
  QuantumInformation.IsOrthogonalProjection.bornProbOp_eq_one_iff hP hψ

/-- For an orthogonal projection `P` and unit state `ψ`, `ψ` is a nonzero-eigenvalue eigenvector
of `P` if and only if `P ψ = ψ`. -/
theorem IsOrthogonalProjection.exists_ne_zero_smul_iff {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) {ψ : H} (hψ : IsQuantumState ψ) :
    (∃ c : ℂ, c ≠ 0 ∧ P ψ = c • ψ) ↔ P ψ = ψ :=
  QuantumInformation.IsOrthogonalProjection.exists_ne_zero_smul_iff hP hψ

/-- For a projective quantum measurement `M` on a unit quantum state `ψ`, the non-eigenstate
randomness condition holds if and only if every outcome has Born probability strictly less than
`1`. -/
theorem IsProjectiveMeasurement.isNonEigenstateMeasurement_iff_bornProb_lt_one
    {M : QuantumMeasurement ι H} (hM : IsProjectiveMeasurement M) {ψ : H}
    (hψ : IsQuantumState ψ) :
    IsNonEigenstateMeasurement M ψ ↔ ∀ x : ι, bornProb (M.op x) ψ < 1 :=
  hM.isNonEigenstateMeasurement_iff_bornProbOp_lt_one hψ

end MeasurementProperties

/-! ### 2. Separable and non-separable quantum states -/

section Separability

/-- A vector in a tensor product space `H₁ ⊗[ℂ] H₂` is a pure product vector if it can be written
as `ψ₁ ⊗ₜ[ℂ] ψ₂`. -/
abbrev IsProductVector := @QuantumInformation.IsProductVector

/-- A linear equivalence `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H` between complex inner product spaces is a
nontrivial bipartite Hilbert-space tensor-product decomposition of `H` if both factor spaces have
complex dimension (`Module.rank ℂ`, finite or infinite) strictly greater than `1` and `e`
preserves the tensor-product inner product on pure tensors. -/
abbrev IsBipartiteDecomposition := @QuantumInformation.IsBipartiteDecomposition

/-- Relative to a fixed bipartite tensor-product decomposition `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H`, a vector
`ψ : H` is a separable quantum state if `ψ` is a unit quantum state, `e` is a nontrivial bipartite
Hilbert-space decomposition, and `ψ = e (ψ₁ ⊗ₜ[ℂ] ψ₂)` for unit quantum states `ψ₁ : H₁` and
`ψ₂ : H₂`. -/
abbrev IsSeparableQuantumState := @QuantumInformation.IsSeparableQuantumState

/-- Relative to a fixed bipartite tensor-product decomposition `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H`, a vector
`ψ : H` is a non-separable quantum state if it is a unit quantum state that is not separable with
respect to `e`. -/
abbrev IsNonSeparableQuantumState := @QuantumInformation.IsNonSeparableQuantumState

/-- A unit quantum state `ψ : H` is intrinsically non-separable if it fails to be separable with
respect to every nontrivial bipartite Hilbert-space tensor-product decomposition of `H`. -/
abbrev IsIntrinsicallyNonSeparableState := @QuantumInformation.IsIntrinsicallyNonSeparableState

theorem isProductVector_def {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] (Ψ : H₁ ⊗[ℂ] H₂) :
    IsProductVector Ψ = (∃ (ψ₁ : H₁) (ψ₂ : H₂), Ψ = ψ₁ ⊗ₜ[ℂ] ψ₂) :=
  QuantumInformation.isProductVector_def Ψ

theorem isProductVector_iff {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] (Ψ : H₁ ⊗[ℂ] H₂) :
    IsProductVector Ψ ↔ ∃ (ψ₁ : H₁) (ψ₂ : H₂), Ψ = ψ₁ ⊗ₜ[ℂ] ψ₂ :=
  QuantumInformation.isProductVector_iff Ψ

theorem isProductVector_tmul {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] (ψ₁ : H₁) (ψ₂ : H₂) :
    IsProductVector (ψ₁ ⊗ₜ[ℂ] ψ₂) :=
  QuantumInformation.isProductVector_tmul ψ₁ ψ₂

theorem isBipartiteDecomposition_def {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) :
    IsBipartiteDecomposition e =
      (1 < Module.rank ℂ H₁ ∧ 1 < Module.rank ℂ H₂ ∧
        ∀ (u₁ u₂ : H₁) (v₁ v₂ : H₂),
          ⟪e (u₁ ⊗ₜ[ℂ] v₁), e (u₂ ⊗ₜ[ℂ] v₂)⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ) :=
  QuantumInformation.isBipartiteDecomposition_def e

theorem isBipartiteDecomposition_iff {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) :
    IsBipartiteDecomposition e ↔
      1 < Module.rank ℂ H₁ ∧ 1 < Module.rank ℂ H₂ ∧
        ∀ (u₁ u₂ : H₁) (v₁ v₂ : H₂),
          ⟪e (u₁ ⊗ₜ[ℂ] v₁), e (u₂ ⊗ₜ[ℂ] v₂)⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ :=
  QuantumInformation.isBipartiteDecomposition_iff e

/-- A bipartite Hilbert-space tensor decomposition preserves norms of pure tensors:
`‖e (ψ₁ ⊗ₜ[ℂ] ψ₂)‖ = ‖ψ₁‖ * ‖ψ₂‖`. -/
theorem IsBipartiteDecomposition.norm_tmul {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) (ψ₁ : H₁) (ψ₂ : H₂) :
    ‖e (ψ₁ ⊗ₜ[ℂ] ψ₂)‖ = ‖ψ₁‖ * ‖ψ₂‖ :=
  QuantumInformation.IsBipartiteDecomposition.norm_tmul he ψ₁ ψ₂

/-- On any finite-dimensional complex inner product space `H`, every
`IsBipartiteDecomposition` `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H` satisfies `1 < finrank ℂ Hᵢ` and
`finrank ℂ Hᵢ < finrank ℂ H` for both factors `i = 1, 2`. -/
theorem IsBipartiteDecomposition.finrank_bounds {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Module.Finite ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) :
    1 < Module.finrank ℂ H₁ ∧ Module.finrank ℂ H₁ < Module.finrank ℂ H ∧
      1 < Module.finrank ℂ H₂ ∧ Module.finrank ℂ H₂ < Module.finrank ℂ H :=
  QuantumInformation.IsBipartiteDecomposition.finrank_bounds he

theorem isSeparableQuantumState_def {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsSeparableQuantumState e ψ =
      (IsQuantumState ψ ∧ IsBipartiteDecomposition e ∧
        ∃ (ψ₁ : H₁) (ψ₂ : H₂),
          IsQuantumState ψ₁ ∧ IsQuantumState ψ₂ ∧ e (ψ₁ ⊗ₜ[ℂ] ψ₂) = ψ) :=
  QuantumInformation.isSeparableQuantumState_def e ψ

theorem isSeparableQuantumState_iff {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsSeparableQuantumState e ψ ↔
      IsQuantumState ψ ∧ IsBipartiteDecomposition e ∧
        ∃ (ψ₁ : H₁) (ψ₂ : H₂),
          IsQuantumState ψ₁ ∧ IsQuantumState ψ₂ ∧ e (ψ₁ ⊗ₜ[ℂ] ψ₂) = ψ :=
  QuantumInformation.isSeparableQuantumState_iff e ψ

theorem IsSeparableQuantumState.isProductVector_symm {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} {ψ : H} (hsep : IsSeparableQuantumState e ψ) :
    IsProductVector (e.symm ψ) :=
  QuantumInformation.IsSeparableQuantumState.isProductVector_symm hsep

theorem isNonSeparableQuantumState_def {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsNonSeparableQuantumState e ψ = (IsQuantumState ψ ∧ ¬ IsSeparableQuantumState e ψ) :=
  QuantumInformation.isNonSeparableQuantumState_def e ψ

theorem isNonSeparableQuantumState_iff {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsNonSeparableQuantumState e ψ ↔ IsQuantumState ψ ∧ ¬ IsSeparableQuantumState e ψ :=
  QuantumInformation.isNonSeparableQuantumState_iff e ψ

theorem isIntrinsicallyNonSeparableState_def {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    IsIntrinsicallyNonSeparableState ψ =
      (IsQuantumState ψ ∧
        ∀ {H₁ H₂ : Type u}
          [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
          [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
          (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H),
          IsBipartiteDecomposition e → ¬ IsSeparableQuantumState e ψ) :=
  QuantumInformation.isIntrinsicallyNonSeparableState_def ψ

theorem isIntrinsicallyNonSeparableState_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    IsIntrinsicallyNonSeparableState ψ ↔
      IsQuantumState ψ ∧
        ∀ {H₁ H₂ : Type u}
          [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
          [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
          (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H),
          IsBipartiteDecomposition e → ¬ IsSeparableQuantumState e ψ :=
  QuantumInformation.isIntrinsicallyNonSeparableState_iff ψ

/-- No complex inner product space `H` of prime dimension `Module.finrank ℂ H` admits a nontrivial
bipartite Hilbert-space tensor-product decomposition `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H`. -/
theorem not_isBipartiteDecomposition_of_prime_finrank {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (hp : Nat.Prime (Module.finrank ℂ H))
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) :
    ¬ IsBipartiteDecomposition e :=
  QuantumInformation.not_isBipartiteDecomposition_of_prime_finrank hp e

/-- In any complex inner product space `H` whose dimension `Module.finrank ℂ H` is prime, every
unit quantum state is non-separable with respect to every candidate bipartite tensor decomposition
`e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H`. -/
theorem IsQuantumState.isNonSeparableQuantumState_of_prime_finrank {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp : Nat.Prime (Module.finrank ℂ H)) (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H)
    {ψ : H} (hψ : IsQuantumState ψ) :
    IsNonSeparableQuantumState e ψ :=
  QuantumInformation.IsNormalizedState.isNonSeparableQuantumState_of_prime_finrank hp e hψ

/-- In any complex inner product space `H` of prime complex dimension, every unit quantum state is
intrinsically non-separable across all candidate bipartite decompositions. -/
theorem IsQuantumState.isIntrinsicallyNonSeparableState_of_prime_finrank {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp : Nat.Prime (Module.finrank ℂ H)) {ψ : H} (hψ : IsQuantumState ψ) :
    IsIntrinsicallyNonSeparableState ψ :=
  QuantumInformation.IsNormalizedState.isIntrinsicallyNonSeparableState_of_prime_finrank hp hψ

/-- Tensoring on the right with a one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`)
is never a nontrivial bipartite decomposition (`1 < Module.rank ℂ V` fails). -/
theorem not_isBipartiteDecomposition_vacuum_right {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (hV : Module.rank ℂ V = 1)
    (e : H ⊗[ℂ] V ≃ₗ[ℂ] W) :
    ¬ IsBipartiteDecomposition e :=
  QuantumInformation.not_isBipartiteDecomposition_vacuum_right hV e

/-- Tensoring on the left with a one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`)
is never a nontrivial bipartite decomposition (`1 < Module.rank ℂ V` fails). -/
theorem not_isBipartiteDecomposition_vacuum_left {V H W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (hV : Module.rank ℂ V = 1)
    (e : V ⊗[ℂ] H ≃ₗ[ℂ] W) :
    ¬ IsBipartiteDecomposition e :=
  QuantumInformation.not_isBipartiteDecomposition_vacuum_left hV e

/-- Tensoring with a one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`) on the right
does not produce a separable quantum state vector. -/
theorem IsQuantumState.isNonSeparableQuantumState_vacuum_right {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (hV : Module.rank ℂ V = 1) (e : H ⊗[ℂ] V ≃ₗ[ℂ] W)
    {ψ : W} (hψ : IsQuantumState ψ) :
    IsNonSeparableQuantumState e ψ :=
  QuantumInformation.IsNormalizedState.isNonSeparableQuantumState_vacuum_right hV e hψ

/-- Tensoring with a one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`) on the left
does not produce a separable quantum state vector. -/
theorem IsQuantumState.isNonSeparableQuantumState_vacuum_left {V H W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (hV : Module.rank ℂ V = 1) (e : V ⊗[ℂ] H ≃ₗ[ℂ] W)
    {ψ : W} (hψ : IsQuantumState ψ) :
    IsNonSeparableQuantumState e ψ :=
  QuantumInformation.IsNormalizedState.isNonSeparableQuantumState_vacuum_left hV e hψ

/-- Tensoring any complex vector space `H` (finite- or infinite-dimensional) on the right with a
one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`) yields a space linearly isomorphic to
`H`, so the vacuum factor can be disregarded without loss of generality. -/
theorem nonempty_linearEquiv_tensor_vacuum_right (H V : Type*)
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (hV : Module.rank ℂ V = 1) :
    Nonempty ((H ⊗[ℂ] V) ≃ₗ[ℂ] H) :=
  QuantumInformation.nonempty_linearEquiv_tensor_vacuum_right H V hV

/-- Tensoring a one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`) on the left with any
complex vector space `H` (finite- or infinite-dimensional) yields a space linearly isomorphic to
`H`. -/
theorem nonempty_linearEquiv_tensor_vacuum_left (V H : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    (hV : Module.rank ℂ V = 1) :
    Nonempty ((V ⊗[ℂ] H) ≃ₗ[ℂ] H) :=
  QuantumInformation.nonempty_linearEquiv_tensor_vacuum_left V H hV

/-- Tensoring a complex vector space `H` on the right with a one-dimensional vacuum mode space `V`
(`Module.rank ℂ V = 1`) preserves the cardinal dimension `Module.rank ℂ` (finite or infinite). -/
theorem rank_tensor_vacuum_right (H V : Type u) [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (hV : Module.rank ℂ V = 1) :
    Module.rank ℂ (H ⊗[ℂ] V) = Module.rank ℂ H :=
  QuantumInformation.rank_tensor_vacuum_right H V hV

/-- Tensoring a one-dimensional vacuum mode space `V` (`Module.rank ℂ V = 1`) on the left with a
complex vector space `H` preserves the cardinal dimension `Module.rank ℂ` (finite or infinite). -/
theorem rank_tensor_vacuum_left (V H : Type u) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] (hV : Module.rank ℂ V = 1) :
    Module.rank ℂ (V ⊗[ℂ] H) = Module.rank ℂ H :=
  QuantumInformation.rank_tensor_vacuum_left V H hV

end Separability

/-! ### 3. Statistical parameter estimation: MSE, EMSE, Assumption 1, and Example 1 -/

section Estimation

/-- Discrete mean squared error `mse(θ, θ̂) = ∑_{θ̂} p(θ̂) d(θ, θ̂)²` of an estimator distribution
`p` at parameter value `θ` with distance function `d`. -/
def discreteMSE {Θ Θ' : Type*} [Fintype Θ'] (d : Θ → Θ' → ℝ) (p : Θ' → ℝ) (θ : Θ) : ℝ :=
  ∑ θ_hat : Θ', p θ_hat * d θ θ_hat ^ 2

theorem discreteMSE_def {Θ Θ' : Type*} [Fintype Θ'] (d : Θ → Θ' → ℝ) (p : Θ' → ℝ) (θ : Θ) :
    discreteMSE d p θ = ∑ θ_hat : Θ', p θ_hat * d θ θ_hat ^ 2 := by rfl

@[simp, grind =]
theorem discreteMSE_apply {Θ Θ' : Type*} [Fintype Θ'] (d : Θ → Θ' → ℝ) (p : Θ' → ℝ) (θ : Θ) :
    discreteMSE d p θ = ∑ θ_hat : Θ', p θ_hat * d θ θ_hat ^ 2 := by rfl

theorem discreteMSE_nonneg {Θ Θ' : Type*} [Fintype Θ'] (d : Θ → Θ' → ℝ) {p : Θ' → ℝ}
    (hp : ∀ θ_hat : Θ', 0 ≤ p θ_hat) (θ : Θ) :
    0 ≤ discreteMSE d p θ :=
  Finset.sum_nonneg fun θ_hat _ ↦ mul_nonneg (hp θ_hat) (sq_nonneg (d θ θ_hat))

/-- Discrete expected mean squared error `emse(θ, θ̂) = ∑_θ π(θ) ∑_{θ̂} p(θ, θ̂) d(θ, θ̂)²`
with prior `π` and parameter-dependent estimator distribution `p`. -/
def discreteEMSE {Θ Θ' : Type*} [Fintype Θ] [Fintype Θ'] (d : Θ → Θ' → ℝ) (π : Θ → ℝ)
    (p : Θ → Θ' → ℝ) : ℝ :=
  ∑ θ : Θ, π θ * discreteMSE d (p θ) θ

theorem discreteEMSE_def {Θ Θ' : Type*} [Fintype Θ] [Fintype Θ'] (d : Θ → Θ' → ℝ) (π : Θ → ℝ)
    (p : Θ → Θ' → ℝ) :
    discreteEMSE d π p = ∑ θ : Θ, π θ * discreteMSE d (p θ) θ := by rfl

theorem discreteEMSE_nonneg {Θ Θ' : Type*} [Fintype Θ] [Fintype Θ'] (d : Θ → Θ' → ℝ)
    {π : Θ → ℝ} (hπ : ∀ θ : Θ, 0 ≤ π θ) {p : Θ → Θ' → ℝ}
    (hp : ∀ θ θ_hat, 0 ≤ p θ θ_hat) :
    0 ≤ discreteEMSE d π p :=
  Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ θ) (discreteMSE_nonneg d (hp θ) θ)

/-- Discrete no-measurement expected mean squared error when the estimator distribution
`p : Θ' → ℝ` is independent of the unknown parameter `θ`. -/
def discreteNoMeasEMSE {Θ Θ' : Type*} [Fintype Θ] [Fintype Θ'] (d : Θ → Θ' → ℝ) (π : Θ → ℝ)
    (p : Θ' → ℝ) : ℝ :=
  discreteEMSE d π (fun _ ↦ p)

theorem discreteNoMeasEMSE_def {Θ Θ' : Type*} [Fintype Θ] [Fintype Θ'] (d : Θ → Θ' → ℝ)
    (π : Θ → ℝ) (p : Θ' → ℝ) :
    discreteNoMeasEMSE d π p = discreteEMSE d π (fun _ ↦ p) := by rfl

/-- Measure-theoretic mean squared error `∫ θ̂, d(θ, θ̂)² ∂p` of an estimator measure `p` at
parameter value `θ`. -/
noncomputable def measureMSE {Θ Θ' : Type*} [MeasurableSpace Θ'] (d : Θ → Θ' → ℝ)
    (p : MeasureTheory.Measure Θ') (θ : Θ) : ℝ :=
  ∫ θ_hat, d θ θ_hat ^ 2 ∂p

theorem measureMSE_def {Θ Θ' : Type*} [MeasurableSpace Θ'] (d : Θ → Θ' → ℝ)
    (p : MeasureTheory.Measure Θ') (θ : Θ) :
    measureMSE d p θ = ∫ θ_hat, d θ θ_hat ^ 2 ∂p := by rfl

@[simp, grind =]
theorem measureMSE_dirac {Θ Θ' : Type*} [MeasurableSpace Θ'] [MeasurableSingletonClass Θ']
    (d : Θ → Θ' → ℝ) (θ_hat : Θ') (θ : Θ) :
    measureMSE d (MeasureTheory.Measure.dirac θ_hat) θ = d θ θ_hat ^ 2 := by
  rw [measureMSE_def, MeasureTheory.integral_dirac]

theorem measureMSE_nonneg {Θ Θ' : Type*} [MeasurableSpace Θ'] (d : Θ → Θ' → ℝ)
    (p : MeasureTheory.Measure Θ') (θ : Θ) :
    0 ≤ measureMSE d p θ :=
  MeasureTheory.integral_nonneg fun θ_hat ↦ sq_nonneg (d θ θ_hat)

/-- Bridge connecting `measureMSE dist` on `ℝ` to `ProbabilityTheory.meanSquaredError id`. -/
theorem measureMSE_real_eq_meanSquaredError (p : MeasureTheory.Measure ℝ) (θ : ℝ) :
    measureMSE dist p θ = ProbabilityTheory.meanSquaredError id θ p := by
  rw [measureMSE_def, ProbabilityTheory.meanSquaredError_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.dist_eq, sq_abs, id_eq]
  ring

/-- Measure-theoretic expected mean squared error `∫ θ, measureMSE d (p θ) θ ∂π` with prior
measure `π` and estimator kernel `p`. -/
noncomputable def measureEMSE {Θ Θ' : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ']
    (d : Θ → Θ' → ℝ) (π : MeasureTheory.Measure Θ) (p : Θ → MeasureTheory.Measure Θ') : ℝ :=
  ∫ θ, measureMSE d (p θ) θ ∂π

theorem measureEMSE_def {Θ Θ' : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ']
    (d : Θ → Θ' → ℝ) (π : MeasureTheory.Measure Θ) (p : Θ → MeasureTheory.Measure Θ') :
    measureEMSE d π p = ∫ θ, measureMSE d (p θ) θ ∂π := by rfl

/-- Measure-theoretic no-measurement expected mean squared error when the estimator measure `p`
does not depend on `θ`. -/
noncomputable def noMeasEMSE {Θ Θ' : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ']
    (d : Θ → Θ' → ℝ) (π : MeasureTheory.Measure Θ) (p : MeasureTheory.Measure Θ') : ℝ :=
  measureEMSE d π (fun _ ↦ p)

theorem noMeasEMSE_def {Θ Θ' : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ']
    (d : Θ → Θ' → ℝ) (π : MeasureTheory.Measure Θ) (p : MeasureTheory.Measure Θ') :
    noMeasEMSE d π p = measureEMSE d π (fun _ ↦ p) := by rfl

/-- A parameter-independent (no-hidden-information) estimator kernel assigns the same estimate
distribution `p θ` to every parameter value `θ`. -/
def IsNoHiddenInfoEstimator {Θ Θ' : Type*} [MeasurableSpace Θ']
    (p : Θ → MeasureTheory.Measure Θ') : Prop :=
  ∀ θ₁ θ₂ : Θ, p θ₁ = p θ₂

theorem isNoHiddenInfoEstimator_def {Θ Θ' : Type*} [MeasurableSpace Θ']
    (p : Θ → MeasureTheory.Measure Θ') :
    IsNoHiddenInfoEstimator p = (∀ θ₁ θ₂ : Θ, p θ₁ = p θ₂) := by rfl

@[simp, grind =]
theorem isNoHiddenInfoEstimator_iff {Θ Θ' : Type*} [MeasurableSpace Θ']
    (p : Θ → MeasureTheory.Measure Θ') :
    IsNoHiddenInfoEstimator p ↔ ∀ θ₁ θ₂ : Θ, p θ₁ = p θ₂ := by rfl

/-- Any parameter-independent estimator kernel `p` has expected mean squared error equal to
`noMeasEMSE d π (p θ₀)` for any reference parameter `θ₀`. -/
theorem measureEMSE_of_isNoHiddenInfoEstimator {Θ Θ' : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Θ']
    (d : Θ → Θ' → ℝ) (π : MeasureTheory.Measure Θ) {p : Θ → MeasureTheory.Measure Θ'}
    (hp : IsNoHiddenInfoEstimator p) (θ₀ : Θ) :
    measureEMSE d π p = noMeasEMSE d π (p θ₀) := by
  rw [measureEMSE_def, noMeasEMSE_def, measureEMSE_def]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hp θ θ₀])

/-- Every constant estimator kernel `fun _ : Θ ↦ μ` is parameter-independent
(`IsNoHiddenInfoEstimator`). -/
theorem isNoHiddenInfoEstimator_const {Θ Θ' : Type*} [MeasurableSpace Θ']
    (μ : MeasureTheory.Measure Θ') :
    IsNoHiddenInfoEstimator (fun _ : Θ ↦ μ) :=
  fun _ _ ↦ rfl

/-- Estimator measure kernel induced by performing a quantum measurement `M` on the encoded state
`ψ θ` and post-processing the resulting outcome `x : ι` via a Markov kernel `K : ι → Measure Θ'`,
expressing the absence of hidden side-information beyond the quantum measurement outcome. -/
noncomputable def quantumOutcomeEstimatorKernel {ι H Θ' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace ι] [MeasurableSpace Θ']
    (M : QuantumMeasurement ι H) (ψ : ℝ → H) (hψ : ∀ θ, IsQuantumState (ψ θ))
    (K : ι → MeasureTheory.Measure Θ') (θ : ℝ) : MeasureTheory.Measure Θ' :=
  (M.bornPMF (hψ θ)).toMeasure.bind K

theorem quantumOutcomeEstimatorKernel_def {ι H Θ' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace ι] [MeasurableSpace Θ']
    (M : QuantumMeasurement ι H) (ψ : ℝ → H) (hψ : ∀ θ, IsQuantumState (ψ θ))
    (K : ι → MeasureTheory.Measure Θ') :
    quantumOutcomeEstimatorKernel M ψ hψ K = fun θ ↦ (M.bornPMF (hψ θ)).toMeasure.bind K := by
  rfl

@[simp, grind =]
theorem quantumOutcomeEstimatorKernel_apply {ι H Θ' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace ι] [MeasurableSpace Θ']
    (M : QuantumMeasurement ι H) (ψ : ℝ → H) (hψ : ∀ θ, IsQuantumState (ψ θ))
    (K : ι → MeasureTheory.Measure Θ') (θ : ℝ) :
    quantumOutcomeEstimatorKernel M ψ hψ K θ = (M.bornPMF (hψ θ)).toMeasure.bind K := by
  rfl

private theorem pmf_toMeasure_eq_sum_dirac {ι : Type*} [MeasurableSpace ι] (p : PMF ι) :
    p.toMeasure = MeasureTheory.Measure.sum (fun x : ι ↦ p x • MeasureTheory.Measure.dirac x) := by
  ext s hs
  rw [PMF.toMeasure_apply p hs, MeasureTheory.Measure.sum_apply _ hs]
  congr 1
  ext x
  rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- For a bounded measurable distance `d` and a measurable probability post-processing kernel `K`,
the mean squared error of `quantumOutcomeEstimatorKernel M ψ hψ K θ` expands as the Born-weighted
sum `∑' x, bornProb (M.op x) (ψ θ) * measureMSE d (K x) θ`. -/
theorem measureMSE_quantumOutcomeEstimatorKernel {ι H Θ' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace ι] [MeasurableSpace Θ']
    (M : QuantumMeasurement ι H) (ψ : ℝ → H) (hψ : ∀ θ, IsQuantumState (ψ θ))
    (K : ι → MeasureTheory.Measure Θ') [∀ x, MeasureTheory.IsProbabilityMeasure (K x)]
    (hK : Measurable K) (d : ℝ → Θ' → ℝ) {C : ℝ}
    (hd_bound : ∀ θ θ_hat, 0 ≤ d θ θ_hat ∧ d θ θ_hat ≤ C)
    (θ : ℝ) (hd_meas : Measurable (d θ)) :
    measureMSE d (quantumOutcomeEstimatorKernel M ψ hψ K θ) θ =
      ∑' x : ι, bornProb (M.op x) (ψ θ) * measureMSE d (K x) θ := by
  let f : Θ' → ℝ := fun θ_hat ↦ d θ θ_hat ^ 2
  have hf_meas : Measurable f := hd_meas.pow_const 2
  have hf_nonneg : ∀ θ_hat, 0 ≤ f θ_hat := fun θ_hat ↦ sq_nonneg (d θ θ_hat)
  have hf_le : ∀ θ_hat, f θ_hat ≤ C ^ 2 := fun θ_hat ↦
    pow_le_pow_left₀ (hd_bound θ θ_hat).1 (hd_bound θ θ_hat).2 2
  have hofReal_meas : Measurable (fun θ_hat ↦ ENNReal.ofReal (f θ_hat)) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hlint_K_le :
      ∀ x : ι, ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x) ≤ ENNReal.ofReal (C ^ 2) := by
    intro x
    calc
      ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x)
          ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂(K x) :=
            MeasureTheory.lintegral_mono fun θ_hat ↦ ENNReal.ofReal_le_ofReal (hf_le θ_hat)
      _ = ENNReal.ofReal (C ^ 2) := by
            rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  have hlint_K_ne_top : ∀ x : ι, ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x) ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlint_K_le x)
  have hlint_eq :
      ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂((M.bornPMF (hψ θ)).toMeasure.bind K) =
        ∑' x : ι, M.bornPMF (hψ θ) x * ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x) := by
    rw [MeasureTheory.Measure.lintegral_bind hK.aemeasurable hofReal_meas.aemeasurable,
      pmf_toMeasure_eq_sum_dirac, MeasureTheory.lintegral_sum_measure]
    have hg_meas : Measurable (fun x : ι ↦ ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x)) :=
      (MeasureTheory.Measure.measurable_lintegral hofReal_meas).comp hK
    refine tsum_congr fun x ↦ ?_
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac' x hg_meas, smul_eq_mul]
  have hterm_eq : ∀ x : ι,
      M.bornPMF (hψ θ) x * ∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x) =
        ENNReal.ofReal (bornProb (M.op x) (ψ θ) * measureMSE d (K x) θ) := by
    intro x
    have hmse_x : measureMSE d (K x) θ =
        (∫⁻ θ_hat, ENNReal.ofReal (f θ_hat) ∂(K x)).toReal := by
      rw [measureMSE_def]
      exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall hf_nonneg) hf_meas.aestronglyMeasurable
    rw [QuantumInformation.HilbertMeasurement.bornPMF_apply,
      ENNReal.ofReal_mul (bornProb_nonneg _ _), hmse_x,
      ENNReal.ofReal_toReal (hlint_K_ne_top x)]
  have hsumm : Summable (fun x : ι ↦ bornProb (M.op x) (ψ θ) * measureMSE d (K x) θ) := by
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (bornProb_nonneg _ _) (measureMSE_nonneg _ _ _)) (fun x ↦ ?_)
      ((summable_bornProb M (ψ θ)).mul_right (C ^ 2))
    have hmse_le : measureMSE d (K x) θ ≤ C ^ 2 := by
      rw [measureMSE_def,
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall hf_nonneg) hf_meas.aestronglyMeasurable]
      exact (ENNReal.toReal_le_toReal (hlint_K_ne_top x) ENNReal.ofReal_ne_top).mpr (hlint_K_le x)
        |>.trans_eq (ENNReal.toReal_ofReal (sq_nonneg C))
    exact mul_le_mul_of_nonneg_left hmse_le (bornProb_nonneg _ _)
  rw [measureMSE_def, quantumOutcomeEstimatorKernel_apply,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf_nonneg) hf_meas.aestronglyMeasurable,
    hlint_eq]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun x ↦ mul_nonneg (bornProb_nonneg _ _) (measureMSE_nonneg _ _ _)) hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
      mul_nonneg (bornProb_nonneg _ _) (measureMSE_nonneg _ _ _))]

/-- Expected Euclidean squared error `(1 / 2) * ∫ θ in 0..2, (θ - θ̂)²` of a fixed estimate `θ̂`
under the uniform prior on `[0, 2)`. -/
noncomputable def uniformEuclideanMSE (θ_hat : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..2, (θ - θ_hat) ^ 2

theorem uniformEuclideanMSE_def (θ_hat : ℝ) :
    uniformEuclideanMSE θ_hat = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..2, (θ - θ_hat) ^ 2 := by rfl

/-- Bridge connecting `noMeasEMSE dist` under the normalized uniform prior on `[0, 2)` and a
deterministic Dirac estimate `Measure.dirac θ_hat` with `uniformEuclideanMSE θ_hat`. -/
theorem noMeasEMSE_uniformIco_dirac (θ_hat : ℝ) :
    noMeasEMSE dist
        (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2))
        (MeasureTheory.Measure.dirac θ_hat) =
      uniformEuclideanMSE θ_hat := by
  rw [noMeasEMSE_def, measureEMSE_def]
  simp only [measureMSE_dirac, Real.dist_eq, sq_abs, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  rw [uniformEuclideanMSE_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    MeasureTheory.integral_Ico_eq_integral_Ioc]

/-- For the uniform prior on `[0, 2)` and Euclidean distance, the expected squared error of an
estimate `θ_hat` equals `1 / 3 + (θ_hat - 1)²`. -/
theorem uniformEuclideanMSE_eq (θ_hat : ℝ) :
    uniformEuclideanMSE θ_hat = 1 / 3 + (θ_hat - 1) ^ 2 := by
  rw [uniformEuclideanMSE_def]
  have hcomp :
      ∫ θ in (0 : ℝ)..2, (θ - θ_hat) ^ 2 =
        ((2 - θ_hat) ^ (2 + 1) - (0 - θ_hat) ^ (2 + 1)) / (2 + 1 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) θ_hat, integral_pow]
    norm_num
  rw [hcomp]
  ring

/-- Without measurement data, no constant estimate `θ_hat` achieves uniform-prior Euclidean
expected mean squared error strictly less than `1 / 3`. -/
theorem one_third_le_uniformEuclideanMSE (θ_hat : ℝ) :
    (1 / 3 : ℝ) ≤ uniformEuclideanMSE θ_hat := by
  rw [uniformEuclideanMSE_eq]
  linarith [sq_nonneg (θ_hat - 1)]

/-- A constant estimate `θ_hat` achieves the minimum uniform-prior Euclidean expected mean squared
error `1 / 3` if and only if `θ_hat = 1`. -/
theorem uniformEuclideanMSE_eq_one_third_iff (θ_hat : ℝ) :
    uniformEuclideanMSE θ_hat = 1 / 3 ↔ θ_hat = 1 := by
  rw [uniformEuclideanMSE_eq]
  constructor
  · intro h
    have hsq : (θ_hat - 1) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    ring

/-- For any finite discrete no-measurement estimator supported on `T` with weights `p` summing
to `1`, the uniform-prior Euclidean EMSE decomposes as `1 / 3 + ∑ x ∈ T, p x * (x - 1)²`. -/
theorem finset_sum_uniformEuclideanMSE (T : Finset ℝ) (p : ℝ → ℝ)
    (hp : ∑ x ∈ T, p x = 1) :
    ∑ x ∈ T, p x * uniformEuclideanMSE x = 1 / 3 + ∑ x ∈ T, p x * (x - 1) ^ 2 := by
  have h1 :
      ∑ x ∈ T, p x * uniformEuclideanMSE x =
        ∑ x ∈ T, (p x * (1 / 3 : ℝ) + p x * (x - 1) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [uniformEuclideanMSE_eq]
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

/-- Any finite discrete no-measurement estimator has uniform-prior Euclidean EMSE at least
`1 / 3`. -/
theorem one_third_le_finset_sum_uniformEuclideanMSE (T : Finset ℝ) (p : ℝ → ℝ)
    (hp_nonneg : ∀ x ∈ T, 0 ≤ p x) (hp : ∑ x ∈ T, p x = 1) :
    (1 / 3 : ℝ) ≤ ∑ x ∈ T, p x * uniformEuclideanMSE x := by
  rw [finset_sum_uniformEuclideanMSE T p hp]
  have hsum : 0 ≤ ∑ x ∈ T, p x * (x - 1) ^ 2 :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hp_nonneg x hx) (sq_nonneg (x - 1))
  linarith

/-- A finite discrete no-measurement estimator achieves the minimum uniform-prior Euclidean EMSE
`1 / 3` if and only if every point in its support with nonzero probability equals `1`. -/
theorem finset_sum_uniformEuclideanMSE_eq_one_third_iff (T : Finset ℝ) (p : ℝ → ℝ)
    (hp_nonneg : ∀ x ∈ T, 0 ≤ p x) (hp : ∑ x ∈ T, p x = 1) :
    ∑ x ∈ T, p x * uniformEuclideanMSE x = 1 / 3 ↔ ∀ x ∈ T, p x ≠ 0 → x = 1 := by
  rw [finset_sum_uniformEuclideanMSE T p hp]
  have h_term_nonneg : ∀ x ∈ T, 0 ≤ p x * (x - 1) ^ 2 :=
    fun x hx ↦ mul_nonneg (hp_nonneg x hx) (sq_nonneg (x - 1))
  constructor
  · intro h x hx hpx
    have hsum_zero : ∑ y ∈ T, p y * (y - 1) ^ 2 = 0 := by linarith
    have hterm_zero : p x * (x - 1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg h_term_nonneg).mp hsum_zero x hx
    have hsq : (x - 1) ^ 2 = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hpx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    have hsum_zero : ∑ y ∈ T, p y * (y - 1) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      by_cases hpy : p y = 0
      · simp [hpy]
      · rw [h y hy hpy]
        ring
    linarith

/-- For any probability measure `μ` on `ℝ` and any parameter `θ : ℝ`, integrability of the
squared Euclidean error `dist θ x ^ 2` is equivalent to integrability of `(x - 1) ^ 2`. -/
theorem integrable_dist_sq_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] (θ : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ dist θ x ^ 2) μ ↔
      MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ := by
  have hcont₁ : Continuous (fun x : ℝ ↦ dist θ x ^ 2) := by fun_prop
  have hcont₂ : Continuous (fun x : ℝ ↦ (x - 1) ^ 2) := by fun_prop
  constructor
  · intro h
    refine ((h.const_mul 2).add (MeasureTheory.integrable_const (2 * (θ - 1) ^ 2))).mono'
      hcont₂.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg ((θ - x) + (θ - 1))]
  · intro h
    refine ((h.const_mul 2).add (MeasureTheory.integrable_const (2 * (θ - 1) ^ 2))).mono'
      hcont₁.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg ((x - 1) + (θ - 1))]

/-- Unconditional `ℝ≥0∞` Lebesgue integral lower bound: for every probability measure `μ` on `ℝ`
(with no integrability or moment hypothesis), `∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ`
is at least `ENNReal.ofReal (1 / 3)`. -/
theorem one_third_le_lintegral_uniformEuclideanMSE (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 / 3 : ℝ) ≤ ∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ := by
  calc
    ENNReal.ofReal (1 / 3 : ℝ) = ∫⁻ _, ENNReal.ofReal (1 / 3 : ℝ) ∂μ := by
      rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ :=
      MeasureTheory.lintegral_mono fun x ↦
        ENNReal.ofReal_le_ofReal (one_third_le_uniformEuclideanMSE x)

/-- Unconditional `ℝ≥0∞` Lebesgue integral decomposition: for every probability measure `μ` on
`ℝ` (with no integrability or moment hypothesis), `∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ`
equals `ENNReal.ofReal (1 / 3) + ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂μ`. -/
theorem lintegral_uniformEuclideanMSE_eq (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ =
      ENNReal.ofReal (1 / 3 : ℝ) + ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂μ := by
  have hpoint : (fun x : ℝ ↦ ENNReal.ofReal (uniformEuclideanMSE x)) =
      fun x : ℝ ↦ ENNReal.ofReal (1 / 3 : ℝ) + ENNReal.ofReal ((x - 1) ^ 2) := by
    ext x
    rw [uniformEuclideanMSE_eq, ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
  rw [hpoint, MeasureTheory.lintegral_add_left measurable_const,
    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

/-- Unconditional `ℝ≥0∞` Lebesgue integral almost-everywhere uniqueness characterization: a
probability measure `μ` on `ℝ` achieves `∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ =
ENNReal.ofReal (1 / 3)` if and only if `x = 1` holds `μ`-almost everywhere. -/
theorem lintegral_uniformEuclideanMSE_eq_one_third_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ = ENNReal.ofReal (1 / 3 : ℝ) ↔
      ∀ᵐ x ∂μ, x = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((x - 1) ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ 2)).measurable
  rw [lintegral_uniformEuclideanMSE_eq μ,
    show ENNReal.ofReal (1 / 3 : ℝ) + ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂μ =
        ENNReal.ofReal (1 / 3 : ℝ) ↔ ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂μ = 0 by
      simpa only [add_zero] using
        (ENNReal.add_right_inj (a := ENNReal.ofReal (1 / 3 : ℝ))
          (b := ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂μ) (c := 0) ENNReal.ofReal_ne_top),
    MeasureTheory.lintegral_eq_zero_iff hmeas]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
  constructor
  · intro hle
    have hsq : (x - 1) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    norm_num

/-- Unconditional `ℝ≥0∞` Lebesgue integral Dirac-measure uniqueness characterization: a probability
measure `μ` on `ℝ` achieves `∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ =
ENNReal.ofReal (1 / 3)` if and only if `μ = Measure.dirac 1`. -/
theorem lintegral_uniformEuclideanMSE_eq_dirac_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ = ENNReal.ofReal (1 / 3 : ℝ) ↔
      μ = MeasureTheory.Measure.dirac 1 := by
  rw [lintegral_uniformEuclideanMSE_eq_one_third_iff μ]
  constructor
  · intro hae
    have hnull : μ {x : ℝ | x ≠ 1} = 0 := MeasureTheory.ae_iff.mp hae
    ext s hs
    rw [MeasureTheory.Measure.dirac_apply' 1 hs]
    by_cases h1 : (1 : ℝ) ∈ s
    · have hcompl_sub : sᶜ ⊆ {x : ℝ | x ≠ 1} := fun x hx hxeq ↦ hx (hxeq ▸ h1)
      have hcompl_zero : μ sᶜ = 0 := MeasureTheory.measure_mono_null hcompl_sub hnull
      have hs_eq : μ s = 1 := by
        have hsum := MeasureTheory.measure_add_measure_compl hs (μ := μ)
        rw [hcompl_zero, add_zero, MeasureTheory.measure_univ] at hsum
        exact hsum
      simp [h1, hs_eq]
    · have hsub : s ⊆ {x : ℝ | x ≠ 1} := fun x hx hxeq ↦ h1 (hxeq ▸ hx)
      have hs_zero : μ s = 0 := MeasureTheory.measure_mono_null hsub hnull
      simp [h1, hs_zero]
  · rintro rfl
    simp

/-- Unconditional `ℝ≥0∞` Tonelli bridge connecting the uniform-prior `[0, 2)` Lebesgue-integral
no-measurement EMSE of any probability measure `μ` on `ℝ` (with no integrability hypothesis) to
`∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ`. -/
theorem lintegral_noMeasEMSE_uniformIco_eq (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    (∫⁻ θ in Set.Ico (0 : ℝ) 2,
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x, ENNReal.ofReal (dist θ x ^ 2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (uniformEuclideanMSE x) ∂μ := by
  have hmeas_uncurry :
      AEMeasurable (Function.uncurry fun θ x : ℝ ↦ ENNReal.ofReal (dist θ x ^ 2))
        ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).prod μ) :=
    (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ dist q.1 q.2 ^ 2)).measurable.aemeasurable
  rw [MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (1 / 2 : ℝ)) _ ENNReal.ofReal_ne_top,
    MeasureTheory.lintegral_lintegral_swap hmeas_uncurry,
    ← MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (1 / 2 : ℝ)) _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.lintegral_congr fun x ↦ ?_
  have hint_x : MeasureTheory.Integrable (fun θ : ℝ ↦ (θ - x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (θ - x) ^ 2).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hdist : (fun θ : ℝ ↦ ENNReal.ofReal (dist θ x ^ 2)) =
      fun θ : ℝ ↦ ENNReal.ofReal ((θ - x) ^ 2) := by
    ext θ
    rw [Real.dist_eq, sq_abs]
  rw [uniformEuclideanMSE_def, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← MeasureTheory.integral_Ico_eq_integral_Ioc,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x
      (Filter.Eventually.of_forall fun θ ↦ sq_nonneg (θ - x)),
    hdist]

/-- Unconditional `ℝ≥0∞` Lebesgue integral lower bound for the uniform-prior `[0, 2)`
no-measurement EMSE: every probability measure `μ` on `ℝ` has `ℝ≥0∞` uniform-prior no-measurement
EMSE at least `ENNReal.ofReal (1 / 3)`. -/
theorem one_third_le_lintegral_noMeasEMSE_uniformIco (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 / 3 : ℝ) ≤
      ∫⁻ θ in Set.Ico (0 : ℝ) 2,
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x, ENNReal.ofReal (dist θ x ^ 2) ∂μ := by
  rw [lintegral_noMeasEMSE_uniformIco_eq μ]
  exact one_third_le_lintegral_uniformEuclideanMSE μ

/-- Unconditional `ℝ≥0∞` Lebesgue integral Dirac-measure uniqueness characterization for the
uniform-prior `[0, 2)` no-measurement EMSE: a probability measure `μ` on `ℝ` achieves `ℝ≥0∞`
uniform-prior no-measurement EMSE equal to `ENNReal.ofReal (1 / 3)` if and only if
`μ = Measure.dirac 1`. -/
theorem lintegral_noMeasEMSE_uniformIco_eq_dirac_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    (∫⁻ θ in Set.Ico (0 : ℝ) 2,
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x, ENNReal.ofReal (dist θ x ^ 2) ∂μ) =
      ENNReal.ofReal (1 / 3 : ℝ) ↔
      μ = MeasureTheory.Measure.dirac 1 := by
  rw [lintegral_noMeasEMSE_uniformIco_eq μ]
  exact lintegral_uniformEuclideanMSE_eq_dirac_iff μ

/-- For any probability measure `μ` on `ℝ` with integrable `(x - 1)²`, the measure-theoretic
no-measurement uniform-prior Euclidean EMSE decomposes as `1 / 3 + ∫ x, (x - 1)² ∂μ`. -/
theorem integral_uniformEuclideanMSE (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    ∫ x, uniformEuclideanMSE x ∂μ = 1 / 3 + ∫ x, (x - 1) ^ 2 ∂μ := by
  have hcongr : (fun x : ℝ ↦ uniformEuclideanMSE x) =
      fun x : ℝ ↦ (1 / 3 : ℝ) + (x - 1) ^ 2 := by
    ext x
    exact uniformEuclideanMSE_eq x
  rw [hcongr, MeasureTheory.integral_add (MeasureTheory.integrable_const (1 / 3 : ℝ)) hint,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Any probability measure `μ` on `ℝ` with integrable `(x - 1)²` has no-measurement uniform-prior
Euclidean EMSE at least `1 / 3`. -/
theorem one_third_le_integral_uniformEuclideanMSE (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    (1 / 3 : ℝ) ≤ ∫ x, uniformEuclideanMSE x ∂μ := by
  rw [integral_uniformEuclideanMSE μ hint]
  have hnonneg : 0 ≤ ∫ x, (x - 1) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (x - 1)
  linarith

/-- A probability measure `μ` on `ℝ` with integrable `(x - 1)²` achieves the minimum
uniform-prior Euclidean EMSE `1 / 3` if and only if `x = 1` holds `μ`-almost everywhere. -/
theorem integral_uniformEuclideanMSE_eq_one_third_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    ∫ x, uniformEuclideanMSE x ∂μ = 1 / 3 ↔ ∀ᵐ x ∂μ, x = 1 := by
  rw [integral_uniformEuclideanMSE μ hint]
  have hiff :=
    MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x : ℝ ↦ sq_nonneg (x - 1)) hint
  constructor
  · intro h
    have hzero : ∫ x, (x - 1) ^ 2 ∂μ = 0 := by linarith
    filter_upwards [hiff.mp hzero] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hae
    have hzero : ∫ x, (x - 1) ^ 2 ∂μ = 0 := by
      refine hiff.mpr ?_
      filter_upwards [hae] with x hx
      simp [hx]
    linarith

/-- General Fubini bridge connecting `noMeasEMSE dist` under the normalized uniform prior on
`[0, 2)` and any probability measure `μ` on `ℝ` with integrable `(x - 1)²` to
`∫ x, uniformEuclideanMSE x ∂μ`. -/
theorem noMeasEMSE_uniformIco_eq_integral (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    noMeasEMSE dist
        (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)) μ =
      ∫ x, uniformEuclideanMSE x ∂μ := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2)
  have hfin : MeasureTheory.IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀]
  have hcont : Continuous (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) := by fun_prop
  have hdom : MeasureTheory.Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * (2 + 2 * (q.2 - 1) ^ 2))
      (μ₀.prod μ) :=
    (MeasureTheory.integrable_const (1 : ℝ)).mul_prod
      ((MeasureTheory.integrable_const (2 : ℝ)).add (hint.const_mul 2))
  have hprod : MeasureTheory.Integrable (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) (μ₀.prod μ) := by
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    have hae₁ : ∀ᵐ θ ∂μ₀, θ ∈ Set.Ioc (0 : ℝ) 2 :=
      MeasureTheory.ae_restrict_mem measurableSet_Ioc
    have hae_prod : ∀ᵐ q ∂(μ₀.prod μ), q.1 ∈ Set.Ioc (0 : ℝ) 2 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hae₁
    filter_upwards [hae_prod] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    have h1 : (q.1 - 1) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
    nlinarith [sq_nonneg ((q.1 - 1) + (q.2 - 1))]
  rw [noMeasEMSE_def, measureEMSE_def, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    MeasureTheory.integral_Ico_eq_integral_Ioc]
  change (1 / 2 : ℝ) * ∫ θ, measureMSE dist μ θ ∂μ₀ = ∫ x, uniformEuclideanMSE x ∂μ
  have hmse : (fun θ : ℝ ↦ measureMSE dist μ θ) = fun θ : ℝ ↦ ∫ x, (θ - x) ^ 2 ∂μ := by
    ext θ
    simp [measureMSE_def, Real.dist_eq, sq_abs]
  rw [hmse, MeasureTheory.integral_integral_swap hprod, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [uniformEuclideanMSE_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]

/-- Direct `noMeasEMSE` lower bound: any probability measure `μ` on `ℝ` with integrable `(x - 1)²`
has uniform-prior `[0, 2)` Euclidean `noMeasEMSE` at least `1 / 3`. -/
theorem one_third_le_noMeasEMSE_uniformIco (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    (1 / 3 : ℝ) ≤
      noMeasEMSE dist
        (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)) μ := by
  rw [noMeasEMSE_uniformIco_eq_integral μ hint]
  exact one_third_le_integral_uniformEuclideanMSE μ hint

/-- Direct `noMeasEMSE` almost-everywhere uniqueness characterization: a probability measure `μ` on
`ℝ` with integrable `(x - 1)²` attains `noMeasEMSE = 1 / 3` under the uniform prior on `[0, 2)` if
and only if `x = 1` holds `μ`-almost everywhere. -/
theorem noMeasEMSE_uniformIco_eq_one_third_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    noMeasEMSE dist
        (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)) μ =
        1 / 3 ↔
      ∀ᵐ x ∂μ, x = 1 := by
  rw [noMeasEMSE_uniformIco_eq_integral μ hint]
  exact integral_uniformEuclideanMSE_eq_one_third_iff μ hint

/-- Direct `noMeasEMSE` Dirac-measure uniqueness characterization: a probability measure `μ` on
`ℝ` with integrable `(x - 1)²` attains `noMeasEMSE = 1 / 3` under the uniform prior on `[0, 2)` if
and only if `μ = Measure.dirac 1`. -/
theorem noMeasEMSE_uniformIco_eq_dirac_iff (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ (x - 1) ^ 2) μ) :
    noMeasEMSE dist
        (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)) μ =
        1 / 3 ↔
      μ = MeasureTheory.Measure.dirac 1 := by
  rw [noMeasEMSE_uniformIco_eq_one_third_iff μ hint]
  constructor
  · intro hae
    have hnull : μ {x : ℝ | x ≠ 1} = 0 := MeasureTheory.ae_iff.mp hae
    ext s hs
    rw [MeasureTheory.Measure.dirac_apply' 1 hs]
    by_cases h1 : (1 : ℝ) ∈ s
    · have hcompl_sub : sᶜ ⊆ {x : ℝ | x ≠ 1} := fun x hx hxeq ↦ hx (hxeq ▸ h1)
      have hcompl_zero : μ sᶜ = 0 := MeasureTheory.measure_mono_null hcompl_sub hnull
      have hprob := MeasureTheory.measure_compl hs (MeasureTheory.measure_ne_top μ s)
      rw [MeasureTheory.measure_univ] at hprob
      have hs_eq : μ s = 1 := by
        have hsum := MeasureTheory.measure_add_measure_compl hs (μ := μ)
        rw [hcompl_zero, add_zero, MeasureTheory.measure_univ] at hsum
        exact hsum
      simp [h1, hs_eq]
    · have hsub : s ⊆ {x : ℝ | x ≠ 1} := fun x hx hxeq ↦ h1 (hxeq ▸ hx)
      have hs_zero : μ s = 0 := MeasureTheory.measure_mono_null hsub hnull
      simp [h1, hs_zero]
  · rintro rfl
    simp

/-- General discrete prior mean-variance decomposition: for any finite prior supported on `S` with
weights `π` summing to `1` and prior mean `μ = ∑ s ∈ S, π s * s`, the expected Euclidean squared
error of a constant estimate `θ_hat` equals the prior variance plus `(θ_hat - μ)²`. -/
theorem finset_prior_mse_eq_var_add_bias_sq (S : Finset ℝ) (π : ℝ → ℝ)
    (hπ : ∑ θ ∈ S, π θ = 1) (θ_hat : ℝ) :
    ∑ θ ∈ S, π θ * (θ - θ_hat) ^ 2 =
      (∑ θ ∈ S, π θ * (θ - ∑ s ∈ S, π s * s) ^ 2) +
        (θ_hat - ∑ s ∈ S, π s * s) ^ 2 := by
  set μ := ∑ s ∈ S, π s * s
  have hpoint : ∀ θ : ℝ,
      π θ * (θ - θ_hat) ^ 2 =
        π θ * (θ - μ) ^ 2 + (π θ * θ * (2 * (μ - θ_hat)) + π θ * (θ_hat ^ 2 - μ ^ 2)) := by
    intro θ
    ring
  calc
    ∑ θ ∈ S, π θ * (θ - θ_hat) ^ 2
        = ∑ θ ∈ S, (π θ * (θ - μ) ^ 2 +
            (π θ * θ * (2 * (μ - θ_hat)) + π θ * (θ_hat ^ 2 - μ ^ 2))) := by
          refine Finset.sum_congr rfl fun θ _ ↦ hpoint θ
    _ = (∑ θ ∈ S, π θ * (θ - μ) ^ 2) +
          ((∑ θ ∈ S, π θ * θ) * (2 * (μ - θ_hat)) +
            (∑ θ ∈ S, π θ) * (θ_hat ^ 2 - μ ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = (∑ θ ∈ S, π θ * (θ - μ) ^ 2) + (θ_hat - μ) ^ 2 := by
          change (∑ θ ∈ S, π θ * (θ - μ) ^ 2) +
            (μ * (2 * (μ - θ_hat)) + (∑ θ ∈ S, π θ) * (θ_hat ^ 2 - μ ^ 2)) = _
          rw [hπ]
          ring

/-- The prior mean `μ = ∑ s ∈ S, π s * s` minimizes the expected Euclidean squared error over all
constant estimates `θ_hat`, achieving the prior variance. -/
theorem finset_prior_var_le_mse (S : Finset ℝ) (π : ℝ → ℝ)
    (hπ : ∑ θ ∈ S, π θ = 1) (θ_hat : ℝ) :
    ∑ θ ∈ S, π θ * (θ - ∑ s ∈ S, π s * s) ^ 2 ≤ ∑ θ ∈ S, π θ * (θ - θ_hat) ^ 2 := by
  rw [finset_prior_mse_eq_var_add_bias_sq S π hπ θ_hat]
  linarith [sq_nonneg (θ_hat - ∑ s ∈ S, π s * s)]

end Estimation

/-! ### 4. Circular arc-length phase metric space -/

section CircularArcMetric

/-- Shortest circular arc-length distance of scale `r` on `[0, 2)`:
`circleArcDist r θ₁ θ₂ = r * min |θ₁ - θ₂| (2 - |θ₁ - θ₂|)`. -/
noncomputable def circleArcDist (r θ₁ θ₂ : ℝ) : ℝ :=
  r * min |θ₁ - θ₂| (2 - |θ₁ - θ₂|)

theorem circleArcDist_def (r θ₁ θ₂ : ℝ) :
    circleArcDist r θ₁ θ₂ = r * min |θ₁ - θ₂| (2 - |θ₁ - θ₂|) := by rfl

/-- The phase circle `[0, 2)` equipped with the shortest circular arc-length metric of scale
`r > 0`. -/
@[ext]
structure PhaseCircleArc (r : ℝ) where
  /-- Underlying real coordinate in `[0, 2)`. -/
  val : ℝ
  /-- Proof that the coordinate lies in `[0, 2)`. -/
  val_mem_Ico : val ∈ Set.Ico (0 : ℝ) 2

noncomputable instance instDistPhaseCircleArc (r : ℝ) : Dist (PhaseCircleArc r) where
  dist x y := circleArcDist r x.val y.val

@[simp, grind =]
theorem PhaseCircleArc.dist_eq {r : ℝ} (x y : PhaseCircleArc r) :
    dist x y = circleArcDist r x.val y.val := by rfl

private theorem min_abs_sub_triangle {a b c : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 2)
    (hb : b ∈ Set.Ico (0 : ℝ) 2) (hc : c ∈ Set.Ico (0 : ℝ) 2) :
    min |a - c| (2 - |a - c|) ≤
      min |a - b| (2 - |a - b|) + min |b - c| (2 - |b - c|) := by
  have hac1 : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  have hac2 : |a - b| ≤ |a - c| + |b - c| := by
    simpa [abs_sub_comm] using abs_sub_le a c b
  have hac3 : |b - c| ≤ |a - c| + |a - b| := by
    linarith [abs_sub_le b a c, abs_sub_comm b a]
  have hsum4 : |a - c| + |a - b| + |b - c| ≤ 4 := by
    rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases (b - c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  rcases min_cases |a - b| (2 - |a - b|) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases |b - c| (2 - |b - c|) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2]
  · exact (min_le_left _ _).trans hac1
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- For every positive scale `r > 0`, `PhaseCircleArc r` with shortest circular arc-length
`circleArcDist r` is a genuine metric space. -/
@[instance_reducible]
noncomputable def metricSpacePhaseCircleArc {r : ℝ} (hr : 0 < r) :
    MetricSpace (PhaseCircleArc r) where
  dist_self x := by
    simp only [PhaseCircleArc.dist_eq, circleArcDist_def, sub_self, abs_zero]
    rw [min_eq_left (by norm_num), mul_zero]
  dist_comm x y := by
    simp only [PhaseCircleArc.dist_eq, circleArcDist_def, abs_sub_comm]
  dist_triangle x y z := by
    simp only [PhaseCircleArc.dist_eq, circleArcDist_def, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (min_abs_sub_triangle x.val_mem_Ico y.val_mem_Ico z.val_mem_Ico) hr.le
  eq_of_dist_eq_zero {x y} h := by
    simp only [PhaseCircleArc.dist_eq, circleArcDist_def] at h
    have hmin : min |x.val - y.val| (2 - |x.val - y.val|) = 0 :=
      (mul_eq_zero.mp h).resolve_left hr.ne'
    have hlt2 : |x.val - y.val| < 2 :=
      abs_lt.mpr ⟨by linarith [x.val_mem_Ico.1, y.val_mem_Ico.2],
        by linarith [x.val_mem_Ico.2, y.val_mem_Ico.1]⟩
    rcases min_eq_iff.mp hmin with ⟨h0, _⟩ | ⟨h2, _⟩
    · exact PhaseCircleArc.ext (sub_eq_zero.mp (abs_eq_zero.mp h0))
    · linarith

end CircularArcMetric

end Papers.arxiv_2603_00401
