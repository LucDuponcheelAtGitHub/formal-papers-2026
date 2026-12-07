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

public import Papers.arxiv_2603_00401.QubitPhase
public import Papers.arxiv_2603_00401.PostProcessingBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Quantum Measurement Risk Functionals and Equatorial Optimality

This module formalizes the general quantum measurement risk functionals and Theorem 2 Part (1)
(`\label{th:CRLB}`--(1)) from `arXiv:2603.00401v3` under standard Lean axioms:

1. **General POVM/Kraus quantum measurement expected mean squared error functionals**:
   - Arbitrary-Hilbert-space quantum measurement risk functionals (`krausContinuousRandEMSE`,
     `krausContinuousEMSE`, `krausDiscreteRandEMSE`, `krausDiscreteEMSE`) for any outcome type `ι`,
     any `M : QuantumMeasurement ι H`, any isometric qubit embedding `V : Qubit →ₗᵢ[ℂ] H`, and any
     randomized (`K : ι → Measure ℝ`) or deterministic (`g : ι → ℝ`) estimator, together with
     direct `Qubit` specializations (`qubitContinuousRandEMSE`, `qubitContinuousEMSE`,
     `qubitDiscreteRandEMSE`, `qubitDiscreteEMSE`) and two-outcome projective functionals
     (`continuousQuantumEMSE`, `uniformQuantumEMSE`, `discreteQuantumEMSE`, `gridQuantumEMSE`).

2. **Theorem 2 Part (1) (`\label{th:CRLB}`--(1))**:
   - Universal second-harmonic lower bound `(1 - √(A₂² + B₂²)) / 4` over all quantum measurements
     `M : QuantumMeasurement ι H` (`V : Qubit →ₗᵢ[ℂ] H`) and all randomized or deterministic
     post-processing estimators, and exact achievability of `(1 - √(A₂² + B₂²)) / 4` by the
     equatorial projective measurement `phiMeasurement (optReadoutPhase A₂ B₂)` and the
     matrix-defined NV readout measurement `nvReadoutMeasurement (optReadoutPhase A₂ B₂)` with
     `optPhaseEstimator`, under both continuous (`krausContinuousRandEMSE_ge_secondHarmonic`,
     `thm2_part1_continuous_randomized`, `thm2_part1_nvReadout_continuous_randomized`,
     `thm2_part1_qubit_continuous`) and discrete (`krausDiscreteRandEMSE_ge_secondHarmonic`,
     `thm2_part1_discrete_randomized`, `thm2_part1_nvReadout_discrete_randomized`,
     `thm2_part1_qubit_discrete`) antipodal priors, together with the measure-theoretic Assumption 1
     `(A2)` kernel bridge (`measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq`,
     `thm2_part1_quantumOutcomeEstimatorKernel_continuous`), the trine POVM witness
     (`thm2_part1_witness_trine`), and fixed-`φ` visibility monotonicity
     (`continuousQuantumEMSE_convex_decomp`, `discreteQuantumEMSE_convex_decomp`,
     `exists_optMeasProb_le_any_unit_qubit_continuous`,
     `exists_optMeasProb_le_any_unit_qubit_discrete`).

## Main declarations

- `Papers.arxiv_2603_00401.krausContinuousRandEMSE`,
  `Papers.arxiv_2603_00401.krausContinuousEMSE`,
  `Papers.arxiv_2603_00401.qubitContinuousEMSE`,
  `Papers.arxiv_2603_00401.krausDiscreteRandEMSE`,
  `Papers.arxiv_2603_00401.krausDiscreteEMSE`,
  `Papers.arxiv_2603_00401.qubitDiscreteEMSE`
- `Papers.arxiv_2603_00401.continuousQuantumEMSE`,
  `Papers.arxiv_2603_00401.uniformQuantumEMSE`,
  `Papers.arxiv_2603_00401.discreteQuantumEMSE`,
  `Papers.arxiv_2603_00401.gridQuantumEMSE`,
  `Papers.arxiv_2603_00401.qubitContinuousEMSE_nvReadoutMeasurement_eq`,
  `Papers.arxiv_2603_00401.qubitDiscreteEMSE_nvReadoutMeasurement_eq`
- `Papers.arxiv_2603_00401.krausContinuousRandEMSE_ge_secondHarmonic`,
  `Papers.arxiv_2603_00401.thm2_part1_continuous_randomized`,
  `Papers.arxiv_2603_00401.thm2_part1_nvReadout_continuous_randomized`,
  `Papers.arxiv_2603_00401.thm2_part1_qubit_continuous`,
  `Papers.arxiv_2603_00401.krausDiscreteRandEMSE_ge_secondHarmonic`,
  `Papers.arxiv_2603_00401.thm2_part1_discrete_randomized`,
  `Papers.arxiv_2603_00401.thm2_part1_nvReadout_discrete_randomized`,
  `Papers.arxiv_2603_00401.thm2_part1_qubit_discrete`
- `Papers.arxiv_2603_00401.continuousQuantumEMSE_convex_decomp`,
  `Papers.arxiv_2603_00401.discreteQuantumEMSE_convex_decomp`,
  `Papers.arxiv_2603_00401.exists_optMeasProb_le_any_unit_qubit_continuous`,
  `Papers.arxiv_2603_00401.exists_optMeasProb_le_any_unit_qubit_discrete`
- `Papers.arxiv_2603_00401.measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq`,
  `Papers.arxiv_2603_00401.thm2_part1_quantumOutcomeEstimatorKernel_continuous`,
  `Papers.arxiv_2603_00401.thm2_part1_witness_trine`

## Source correspondence

- `\label{ass:1}`, and Theorem 2
  Part (1) (`\label{th:CRLB}`--(1), lines 337–345, 393–397, 415, 529–537, 591, 598–614 of
  `arXiv:2603.00401v3`): general POVM/Kraus risk functionals, NV readout optimality
  (`thm2_part1_nvReadout_continuous_randomized`, `thm2_part1_nvReadout_discrete_randomized`),
  measure-theoretic `quantumOutcomeEstimatorKernel` risk bridge
  (`measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq`,
  `thm2_part1_quantumOutcomeEstimatorKernel_continuous`), and trine POVM witness
  (`thm2_part1_witness_trine`).
-/

public section

namespace Papers.arxiv_2603_00401

open scoped BigOperators InnerProductSpace
open MeasureTheory intervalIntegral

/-! ### 1. General Quantum Measurement EMSE Functionals and Projective Bridges -/

section EMSEDefs

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous-prior expected mean squared antipodal error for an arbitrary quantum measurement
`M : QuantumMeasurement ι H` along an isometric qubit embedding `V : Qubit →ₗᵢ[ℂ] H` with a
randomized post-processing Markov kernel `K : ι → Measure ℝ`. -/
noncomputable def krausContinuousRandEMSE (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2,
    π θ * ∑' x : ι, bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ

theorem krausContinuousRandEMSE_def (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ) :
    krausContinuousRandEMSE π M V K =
      ∫ θ in (0 : ℝ)..2,
        π θ * ∑' x : ι,
          bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ := by rfl

/-- Continuous-prior expected mean squared antipodal error for `M : QuantumMeasurement ι H` along
`V : Qubit →ₗᵢ[ℂ] H` with a deterministic post-processing estimator `g : ι → ℝ`. -/
noncomputable def krausContinuousEMSE (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2,
    π θ * ∑' x : ι, bornProb (M.op x) (V (phaseState θ)) * antipodalDist θ (g x) ^ 2

theorem krausContinuousEMSE_def (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) :
    krausContinuousEMSE π M V g =
      ∫ θ in (0 : ℝ)..2,
        π θ * ∑' x : ι, bornProb (M.op x) (V (phaseState θ)) * antipodalDist θ (g x) ^ 2 := by rfl

theorem krausContinuousEMSE_eq_rand (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) :
    krausContinuousEMSE π M V g =
      krausContinuousRandEMSE π M V (fun x ↦ Measure.dirac (g x)) := by
  simp [krausContinuousEMSE_def, krausContinuousRandEMSE_def]

/-- Continuous-prior expected mean squared antipodal error for a direct qubit quantum measurement
`M : QuantumMeasurement ι Qubit` on `phaseState θ` with randomized estimator `K : ι → Measure ℝ`. -/
noncomputable def qubitContinuousRandEMSE (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit)
    (K : ι → Measure ℝ) : ℝ :=
  krausContinuousRandEMSE π M LinearIsometry.id K

theorem qubitContinuousRandEMSE_def (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit)
    (K : ι → Measure ℝ) :
    qubitContinuousRandEMSE π M K =
      ∫ θ in (0 : ℝ)..2,
        π θ * ∑' x : ι, bornProb (M.op x) (phaseState θ) * measureMSE antipodalDist (K x) θ := by
  rfl

/-- Continuous-prior expected mean squared antipodal error for a direct qubit quantum measurement
`M : QuantumMeasurement ι Qubit` on `phaseState θ` with deterministic estimator `g : ι → ℝ`. -/
noncomputable def qubitContinuousEMSE (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit)
    (g : ι → ℝ) : ℝ :=
  krausContinuousEMSE π M LinearIsometry.id g

theorem qubitContinuousEMSE_def (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    qubitContinuousEMSE π M g =
      ∫ θ in (0 : ℝ)..2,
        π θ * ∑' x : ι, bornProb (M.op x) (phaseState θ) * antipodalDist θ (g x) ^ 2 := by rfl

theorem qubitContinuousEMSE_eq_kraus (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    qubitContinuousEMSE π M g = krausContinuousEMSE π M LinearIsometry.id g := by rfl

/-- Discrete-prior expected mean squared antipodal error for `M : QuantumMeasurement ι H` along
`V : Qubit →ₗᵢ[ℂ] H` with randomized post-processing `K : ι → Measure ℝ`. -/
noncomputable def krausDiscreteRandEMSE (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ) : ℝ :=
  ∑ θ ∈ S, π θ * ∑' x : ι, bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ

theorem krausDiscreteRandEMSE_def (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ) :
    krausDiscreteRandEMSE S π M V K =
      ∑ θ ∈ S, π θ * ∑' x : ι,
        bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ := by rfl

/-- Discrete-prior expected mean squared antipodal error for `M : QuantumMeasurement ι H` along
`V : Qubit →ₗᵢ[ℂ] H` with deterministic post-processing `g : ι → ℝ`. -/
noncomputable def krausDiscreteEMSE (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) : ℝ :=
  ∑ θ ∈ S, π θ * ∑' x : ι, bornProb (M.op x) (V (phaseState θ)) * antipodalDist θ (g x) ^ 2

theorem krausDiscreteEMSE_def (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) :
    krausDiscreteEMSE S π M V g =
      ∑ θ ∈ S, π θ * ∑' x : ι, bornProb (M.op x) (V (phaseState θ)) * antipodalDist θ (g x) ^ 2 :=
  by rfl

theorem krausDiscreteEMSE_eq_rand (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) :
    krausDiscreteEMSE S π M V g =
      krausDiscreteRandEMSE S π M V (fun x ↦ Measure.dirac (g x)) := by
  simp [krausDiscreteEMSE_def, krausDiscreteRandEMSE_def]

/-- Discrete-prior expected mean squared antipodal error for a direct qubit measurement
`M : QuantumMeasurement ι Qubit` with randomized post-processing `K : ι → Measure ℝ`. -/
noncomputable def qubitDiscreteRandEMSE (S : Finset ℝ) (π : ℝ → ℝ)
    (M : QuantumMeasurement ι Qubit) (K : ι → Measure ℝ) : ℝ :=
  krausDiscreteRandEMSE S π M LinearIsometry.id K

theorem qubitDiscreteRandEMSE_def (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit)
    (K : ι → Measure ℝ) :
    qubitDiscreteRandEMSE S π M K =
      ∑ θ ∈ S, π θ * ∑' x : ι,
        bornProb (M.op x) (phaseState θ) * measureMSE antipodalDist (K x) θ := by rfl

/-- Discrete-prior expected mean squared antipodal error for a direct qubit measurement
`M : QuantumMeasurement ι Qubit` with deterministic post-processing `g : ι → ℝ`. -/
noncomputable def qubitDiscreteEMSE (S : Finset ℝ) (π : ℝ → ℝ)
    (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) : ℝ :=
  krausDiscreteEMSE S π M LinearIsometry.id g

theorem qubitDiscreteEMSE_def (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit)
    (g : ι → ℝ) :
    qubitDiscreteEMSE S π M g =
      ∑ θ ∈ S, π θ * ∑' x : ι, bornProb (M.op x) (phaseState θ) * antipodalDist θ (g x) ^ 2 := by
  rfl

theorem qubitDiscreteEMSE_eq_kraus (S : Finset ℝ) (π : ℝ → ℝ) (M : QuantumMeasurement ι Qubit)
    (g : ι → ℝ) :
    qubitDiscreteEMSE S π M g = krausDiscreteEMSE S π M LinearIsometry.id g := by rfl

end EMSEDefs

/-- Expected mean squared antipodal error under a continuous prior density `π` on `[0, 2)` for a
two-outcome quantum measurement `genMeasProb Φ φ` and estimator `g : Fin 2 → ℝ`. -/
noncomputable def continuousQuantumEMSE (π : ℝ → ℝ) (Φ φ : ℝ) (g : Fin 2 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2, π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2)

theorem continuousQuantumEMSE_def (π : ℝ → ℝ) (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    continuousQuantumEMSE π Φ φ g =
      ∫ θ in (0 : ℝ)..2,
        π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) := by rfl

/-- Expected mean squared antipodal error under the uniform continuous prior density `1 / 2` on
`[0, 2)` for a two-outcome quantum measurement `genMeasProb Φ φ` and estimator `g : Fin 2 → ℝ`. -/
noncomputable def uniformQuantumEMSE (Φ φ : ℝ) (g : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..2, (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2)

theorem uniformQuantumEMSE_def (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    uniformQuantumEMSE Φ φ g =
      (1 / 2 : ℝ) *
        ∫ θ in (0 : ℝ)..2, (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) := by rfl

/-- Expected mean squared antipodal error under a discrete prior `(S, π)` for a two-outcome quantum
measurement `genMeasProb Φ φ` and estimator `g : Fin 2 → ℝ`. -/
noncomputable def discreteQuantumEMSE (S : Finset ℝ) (π : ℝ → ℝ) (Φ φ : ℝ)
    (g : Fin 2 → ℝ) : ℝ :=
  ∑ θ ∈ S, π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2)

theorem discreteQuantumEMSE_def (S : Finset ℝ) (π : ℝ → ℝ) (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    discreteQuantumEMSE S π Φ φ g =
      ∑ θ ∈ S, π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) := by rfl

/-- Expected mean squared antipodal error under the uniform discrete distribution over an `N`-point
phase family `θ : Fin N → ℝ` for `genMeasProb Φ φ` and estimator `g : Fin 2 → ℝ`. -/
noncomputable def gridQuantumEMSE {N : ℕ} (θ : Fin N → ℝ) (Φ φ : ℝ) (g : Fin 2 → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) *
    ∑ k : Fin N, (∑ x : Fin 2, genMeasProb Φ φ (θ k) x * antipodalDist (θ k) (g x) ^ 2)

theorem gridQuantumEMSE_def {N : ℕ} (θ : Fin N → ℝ) (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    gridQuantumEMSE θ Φ φ g =
      ((N : ℝ)⁻¹) *
        ∑ k : Fin N, (∑ x : Fin 2, genMeasProb Φ φ (θ k) x * antipodalDist (θ k) (g x) ^ 2) := by
  rfl

/-- Pointwise bridge equating the outcome-averaged squared antipodal error under `genMeasProb` with
`phaseLossIntegrand Φ φ (g 0) (g 1) θ`. -/
theorem sum_genMeasProb_mul_antipodalDist_sq (Φ φ θ : ℝ) (g : Fin 2 → ℝ) :
    (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) =
      phaseLossIntegrand Φ φ (g 0) (g 1) θ := by
  rw [Fin.sum_univ_two, genMeasProb_zero, genMeasProb_one, antipodalDist_sq, antipodalDist_sq,
    phaseLossIntegrand_def]
  ring

/-- Pointwise bridge at `Φ = 1 / 2` equating the outcome-averaged squared antipodal error under
`optMeasProb` with `phaseLossIntegrand (1 / 2) φ (g 0) (g 1) θ`. -/
theorem sum_optMeasProb_mul_antipodalDist_sq (φ θ : ℝ) (g : Fin 2 → ℝ) :
    (∑ x : Fin 2, optMeasProb θ φ x * antipodalDist θ (g x) ^ 2) =
      phaseLossIntegrand (1 / 2) φ (g 0) (g 1) θ := by
  have hcongr : (∑ x : Fin 2, optMeasProb θ φ x * antipodalDist θ (g x) ^ 2) =
      ∑ x : Fin 2, genMeasProb (1 / 2) φ θ x * antipodalDist θ (g x) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [genMeasProb_half_eq_optMeasProb]
  rw [hcongr, sum_genMeasProb_mul_antipodalDist_sq]

/-- Bridge connecting `qubitContinuousEMSE π (phiMeasurement φ) g` directly to
`continuousQuantumEMSE π (1 / 2) φ g`. -/
theorem qubitContinuousEMSE_phiMeasurement_eq (π : ℝ → ℝ) (φ : ℝ) (g : Fin 2 → ℝ) :
    qubitContinuousEMSE π (phiMeasurement φ) g = continuousQuantumEMSE π (1 / 2) φ g := by
  rw [qubitContinuousEMSE_def, continuousQuantumEMSE_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [bornProb_phiMeasurement_phaseState, genMeasProb_half_eq_optMeasProb]

/-- Bridge connecting `qubitDiscreteEMSE S π (phiMeasurement φ) g` directly to
`discreteQuantumEMSE S π (1 / 2) φ g`. -/
theorem qubitDiscreteEMSE_phiMeasurement_eq (S : Finset ℝ) (π : ℝ → ℝ) (φ : ℝ)
    (g : Fin 2 → ℝ) :
    qubitDiscreteEMSE S π (phiMeasurement φ) g = discreteQuantumEMSE S π (1 / 2) φ g := by
  rw [qubitDiscreteEMSE_def, discreteQuantumEMSE_def]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [bornProb_phiMeasurement_phaseState, genMeasProb_half_eq_optMeasProb]

/-- Bridge connecting `qubitContinuousEMSE π (nvReadoutMeasurement φ) g` directly to
`continuousQuantumEMSE π (1 / 2) φ g`. -/
theorem qubitContinuousEMSE_nvReadoutMeasurement_eq (π : ℝ → ℝ) (φ : ℝ) (g : Fin 2 → ℝ) :
    qubitContinuousEMSE π (nvReadoutMeasurement φ) g = continuousQuantumEMSE π (1 / 2) φ g := by
  rw [qubitContinuousEMSE_def, continuousQuantumEMSE_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [bornProb_nvReadoutMeasurement_phaseState, genMeasProb_half_eq_optMeasProb]

/-- Bridge connecting `qubitDiscreteEMSE S π (nvReadoutMeasurement φ) g` directly to
`discreteQuantumEMSE S π (1 / 2) φ g`. -/
theorem qubitDiscreteEMSE_nvReadoutMeasurement_eq (S : Finset ℝ) (π : ℝ → ℝ) (φ : ℝ)
    (g : Fin 2 → ℝ) :
    qubitDiscreteEMSE S π (nvReadoutMeasurement φ) g = discreteQuantumEMSE S π (1 / 2) φ g := by
  rw [qubitDiscreteEMSE_def, discreteQuantumEMSE_def]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [bornProb_nvReadoutMeasurement_phaseState, genMeasProb_half_eq_optMeasProb]

/-! ### 2. Theorem 2 Part (1): Equatorial Projective Optimality (`\label{th:CRLB}`--(1)) -/

private theorem measureMSE_antipodalDist_eq_harmonic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (θ : ℝ) :
    measureMSE antipodalDist μ θ =
      1 / 2 - (1 / 2) * Real.cos (Real.pi * θ) * (∫ r, Real.cos (Real.pi * r) ∂μ) -
        (1 / 2) * Real.sin (Real.pi * θ) * (∫ r, Real.sin (Real.pi * r) ∂μ) := by
  have hc : Integrable (fun r : ℝ ↦ Real.cos (Real.pi * r)) μ :=
    Integrable.of_bound ((by fun_prop : Continuous fun r ↦ Real.cos (Real.pi * r))
      |>.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hs : Integrable (fun r : ℝ ↦ Real.sin (Real.pi * r)) μ :=
    Integrable.of_bound ((by fun_prop : Continuous fun r ↦ Real.sin (Real.pi * r))
      |>.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hcs : Integrable (fun r : ℝ ↦
      (1 / 2 : ℝ) * Real.cos (Real.pi * θ) * Real.cos (Real.pi * r) +
        (1 / 2 : ℝ) * Real.sin (Real.pi * θ) * Real.sin (Real.pi * r)) μ :=
    (hc.const_mul _).add (hs.const_mul _)
  have hfn : (fun r : ℝ ↦ antipodalDist θ r ^ 2) = fun r ↦
      (1 / 2 : ℝ) -
        ((1 / 2 : ℝ) * Real.cos (Real.pi * θ) * Real.cos (Real.pi * r) +
          (1 / 2 : ℝ) * Real.sin (Real.pi * θ) * Real.sin (Real.pi * r)) := by
    ext r
    rw [antipodalDist_sq,
      show Real.sin (Real.pi * (θ - r) / 2) ^ 2 = (1 - Real.cos (Real.pi * (θ - r))) / 2 by
        have h := Real.cos_two_mul (Real.pi * (θ - r) / 2)
        rw [show 2 * (Real.pi * (θ - r) / 2) = Real.pi * (θ - r) by ring, Real.cos_sq'] at h
        linarith,
      show Real.pi * (θ - r) = Real.pi * θ - Real.pi * r by ring, Real.cos_sub]
    ring
  rw [measureMSE_def, hfn,
    MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hcs,
    MeasureTheory.integral_add (hc.const_mul _) (hs.const_mul _),
    MeasureTheory.integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring

private theorem measureMSE_antipodalDist_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ) :
    measureMSE antipodalDist μ θ ≤ 1 := by
  rw [measureMSE_def]
  have hint : Integrable (fun r : ℝ ↦ antipodalDist θ r ^ 2) μ :=
    Integrable.of_bound
      ((by simp only [antipodalDist_sq]; fun_prop : Continuous fun r ↦ antipodalDist θ r ^ 2)
        |>.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [antipodalDist_nonneg θ r, antipodalDist_le_one θ r])
  calc
    ∫ r, antipodalDist θ r ^ 2 ∂μ ≤ ∫ _r, (1 : ℝ) ∂μ :=
      MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) fun r ↦ by
        nlinarith [antipodalDist_nonneg θ r, antipodalDist_le_one θ r]
    _ = 1 := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]

private theorem bornProb_mul_measureMSE_eq_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H)
    (μ : Measure ℝ) (θ : ℝ) :
    bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ =
      ∫ g, krausLossIntegrand (krausPhaseCenter A V) (krausPhaseRadius A V)
        (krausPhaseShift A V) g θ ∂μ := by
  rw [measureMSE_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [bornProb_comp_phaseState_eq, ← krausLossIntegrand_eq_antipodalDist_sq]

private theorem bochner_integral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun g ↦ ∑ i ∈ s, f i g) μ ∧
      (∫ g, (∑ i ∈ s, f i g) ∂μ) = ∑ i ∈ s, ∫ g, f i g ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨ht_int, ht_eq⟩
    have hj_int := hf j (Finset.mem_insert_self j t)
    simp_rw [Finset.sum_insert hj]
    have hsum_int : Integrable (fun g ↦ f j g + ∑ i ∈ t, f i g) μ := hj_int.add ht_int
    exact ⟨hsum_int, by rw [MeasureTheory.integral_add hj_int ht_int, ht_eq]⟩

private theorem single_kraus_continuous_rand_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    krausPhaseCenter A V *
        ((1 - Real.sqrt ((∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)) ^ 2 +
          (∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ)) ^ 2)) / 4) ≤
      ∫ θ in (0 : ℝ)..2,
        π θ * (bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ) := by
  rcases (isContinuousAntipodalPrior_iff π).mp hπ with ⟨hπ_icc, _, hπ_one, hπ_symm⟩
  have hπ_int : IntervalIntegrable π volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hπ_icc
  let c := krausPhaseCenter A V
  let r := krausPhaseRadius A V
  let φ := krausPhaseShift A V
  let A₂ := ∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)
  let B₂ := ∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ)
  have hbd : ∀ f : ℝ → ℝ, Continuous f → (∀ g, |f g| ≤ 1) → Integrable f μ := fun f hf h1 ↦
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact h1 g)
  have hi_sub := hbd (fun g ↦ Real.cos (Real.pi * (g - φ))) (by fun_prop)
    (fun _ ↦ Real.abs_cos_le_one _)
  have hi_c1 := hbd (fun g ↦ Real.cos (Real.pi * g)) (by fun_prop)
    (fun _ ↦ Real.abs_cos_le_one _)
  have hi_s1 := hbd (fun g ↦ Real.sin (Real.pi * g)) (by fun_prop)
    (fun _ ↦ Real.abs_sin_le_one _)
  have hi_c2 := hbd (fun g ↦ Real.cos (Real.pi * (φ + g))) (by fun_prop)
    (fun _ ↦ Real.abs_cos_le_one _)
  have hi_s2 := hbd (fun g ↦ Real.sin (Real.pi * (φ + g))) (by fun_prop)
    (fun _ ↦ Real.abs_sin_le_one _)
  let I_sub := ∫ g, Real.cos (Real.pi * (g - φ)) ∂μ
  let I_c1 := ∫ g, Real.cos (Real.pi * g) ∂μ
  let I_s1 := ∫ g, Real.sin (Real.pi * g) ∂μ
  let I_c2 := ∫ g, Real.cos (Real.pi * (φ + g)) ∂μ
  let I_s2 := ∫ g, Real.sin (Real.pi * (φ + g)) ∂μ
  have hpoint : ∀ θ : ℝ, bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ =
      (c / 2 - (r / 4) * I_sub) -
        (c / 2) * (I_c1 * Real.cos (Real.pi * θ) + I_s1 * Real.sin (Real.pi * θ)) +
        (r / 2) * Real.cos (Real.pi * (θ - φ)) -
        (r / 4) * (I_c2 * Real.cos (2 * Real.pi * θ) + I_s2 * Real.sin (2 * Real.pi * θ)) :=
    fun θ ↦ by
      rw [bornProb_mul_measureMSE_eq_integral]
      have q67 : Integrable (fun g ↦
          (-(r / 4) * Real.cos (2 * Real.pi * θ)) * Real.cos (Real.pi * (φ + g)) +
            (-(r / 4) * Real.sin (2 * Real.pi * θ)) * Real.sin (Real.pi * (φ + g))) μ :=
        (hi_c2.const_mul _).add (hi_s2.const_mul _)
      have q567 : Integrable (fun g ↦ (r / 2) * Real.cos (Real.pi * (θ - φ)) +
          ((-(r / 4) * Real.cos (2 * Real.pi * θ)) * Real.cos (Real.pi * (φ + g)) +
            (-(r / 4) * Real.sin (2 * Real.pi * θ)) * Real.sin (Real.pi * (φ + g)))) μ :=
        (MeasureTheory.integrable_const _).add q67
      have q4567 : Integrable (fun g ↦
          (-(c / 2) * Real.sin (Real.pi * θ)) * Real.sin (Real.pi * g) +
            ((r / 2) * Real.cos (Real.pi * (θ - φ)) +
              ((-(r / 4) * Real.cos (2 * Real.pi * θ)) * Real.cos (Real.pi * (φ + g)) +
                (-(r / 4) * Real.sin (2 * Real.pi * θ)) * Real.sin (Real.pi * (φ + g))))) μ :=
        (hi_s1.const_mul _).add q567
      have q34567 : Integrable (fun g ↦
          (-(c / 2) * Real.cos (Real.pi * θ)) * Real.cos (Real.pi * g) +
            ((-(c / 2) * Real.sin (Real.pi * θ)) * Real.sin (Real.pi * g) +
              ((r / 2) * Real.cos (Real.pi * (θ - φ)) +
                ((-(r / 4) * Real.cos (2 * Real.pi * θ)) * Real.cos (Real.pi * (φ + g)) +
                  (-(r / 4) * Real.sin (2 * Real.pi * θ)) * Real.sin (Real.pi * (φ + g)))))) μ :=
        (hi_c1.const_mul _).add q4567
      have q234567 : Integrable (fun g ↦ -(r / 4) * Real.cos (Real.pi * (g - φ)) +
          ((-(c / 2) * Real.cos (Real.pi * θ)) * Real.cos (Real.pi * g) +
            ((-(c / 2) * Real.sin (Real.pi * θ)) * Real.sin (Real.pi * g) +
              ((r / 2) * Real.cos (Real.pi * (θ - φ)) +
                ((-(r / 4) * Real.cos (2 * Real.pi * θ)) * Real.cos (Real.pi * (φ + g)) +
                  (-(r / 4) * Real.sin (2 * Real.pi * θ)) * Real.sin (Real.pi * (φ + g))))))) μ :=
        (hi_sub.const_mul _).add q34567
      have hg_eq : (fun g ↦ krausLossIntegrand c r φ g θ) = fun g ↦
          (c / 2 : ℝ) + (-(r / 4) * Real.cos (Real.pi * (g - φ)) +
            ((-(c / 2) * Real.cos (Real.pi * θ)) * Real.cos (Real.pi * g) +
              ((-(c / 2) * Real.sin (Real.pi * θ)) * Real.sin (Real.pi * g) +
                ((r / 2) * Real.cos (Real.pi * (θ - φ)) +
                  ((-(r / 4) * Real.cos (2 * Real.pi * θ)) * Real.cos (Real.pi * (φ + g)) +
                    (-(r / 4) * Real.sin (2 * Real.pi * θ)) *
                      Real.sin (Real.pi * (φ + g))))))) := by
        ext g
        rw [krausLossIntegrand_eq_trig,
          show Real.pi * (θ - g) = Real.pi * θ - Real.pi * g by ring, Real.cos_sub, Real.cos_sub]
        ring
      change ∫ g, krausLossIntegrand c r φ g θ ∂μ = _
      rw [hg_eq,
        MeasureTheory.integral_add (MeasureTheory.integrable_const _) q234567,
        MeasureTheory.integral_add (hi_sub.const_mul _) q34567,
        MeasureTheory.integral_add (hi_c1.const_mul _) q4567,
        MeasureTheory.integral_add (hi_s1.const_mul _) q567,
        MeasureTheory.integral_add (MeasureTheory.integrable_const _) q67,
        MeasureTheory.integral_add (hi_c2.const_mul _) (hi_s2.const_mul _)]
      simp only [MeasureTheory.integral_const, probReal_univ, one_smul,
        MeasureTheory.integral_const_mul]
      dsimp [I_sub, I_c1, I_s1, I_c2, I_s2]
      ring
  have hc1_0 : (∫ θ in (0 : ℝ)..2, π θ * Real.cos (Real.pi * θ)) = 0 := by
    simpa [sub_zero] using antipodal_integral_cos_pi_sub_eq_zero hπ_int hπ_symm 0
  have hs1_0 : (∫ θ in (0 : ℝ)..2, π θ * Real.sin (Real.pi * θ)) = 0 := by
    have h := antipodal_integral_cos_pi_sub_eq_zero hπ_int hπ_symm (1 / 2)
    have harg : (fun θ ↦ π θ * Real.cos (Real.pi * (θ - 1 / 2))) =
        fun θ ↦ π θ * Real.sin (Real.pi * θ) := by
      ext θ
      rw [show Real.pi * (θ - 1 / 2) = Real.pi * θ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    rwa [harg] at h
  have hcφ_0 := antipodal_integral_cos_pi_sub_eq_zero hπ_int hπ_symm φ
  have j_c1 := hπ_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * θ)).continuousOn
  have j_s1 := hπ_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (Real.pi * θ)).continuousOn
  have j_cφ := hπ_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * (θ - φ))).continuousOn
  have j_c2 := hπ_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (2 * Real.pi * θ)).continuousOn
  have j_s2 := hπ_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (2 * Real.pi * θ)).continuousOn
  have hint_eval : (∫ θ in (0 : ℝ)..2,
      π θ * (bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ)) =
      (c / 2 - (r / 4) * I_sub) - (r / 4) * (I_c2 * A₂ + I_s2 * B₂) := by
    let k56 := (j_c2.const_mul (-(r / 4) * I_c2)).add (j_s2.const_mul (-(r / 4) * I_s2))
    let k456 := (j_cφ.const_mul (r / 2)).add k56
    let k3456 := (j_s1.const_mul (-(c / 2) * I_s1)).add k456
    let k23456 := (j_c1.const_mul (-(c / 2) * I_c1)).add k3456
    have hfn : (fun θ ↦ π θ * (bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ)) =
        fun θ ↦ (c / 2 - (r / 4) * I_sub) * π θ +
          ((-(c / 2) * I_c1) * (π θ * Real.cos (Real.pi * θ)) +
            ((-(c / 2) * I_s1) * (π θ * Real.sin (Real.pi * θ)) +
              ((r / 2) * (π θ * Real.cos (Real.pi * (θ - φ))) +
                ((-(r / 4) * I_c2) * (π θ * Real.cos (2 * Real.pi * θ)) +
                  (-(r / 4) * I_s2) * (π θ * Real.sin (2 * Real.pi * θ)))))) := by
      ext θ; rw [hpoint θ]; ring
    rw [hfn,
      integral_add (hπ_int.const_mul (c / 2 - (r / 4) * I_sub)) k23456,
      integral_add (j_c1.const_mul (-(c / 2) * I_c1)) k3456,
      integral_add (j_s1.const_mul (-(c / 2) * I_s1)) k456,
      integral_add (j_cφ.const_mul (r / 2)) k56,
      integral_add (j_c2.const_mul (-(r / 4) * I_c2)) (j_s2.const_mul (-(r / 4) * I_s2))]
    simp only [intervalIntegral.integral_const_mul, hπ_one, hc1_0, hs1_0, hcφ_0]
    dsimp [A₂, B₂]; ring
  rw [hint_eval]
  have m34 : Integrable (fun g ↦ (-(r / 4) * A₂) * Real.cos (Real.pi * (φ + g)) +
      (-(r / 4) * B₂) * Real.sin (Real.pi * (φ + g))) μ :=
    (hi_c2.const_mul _).add (hi_s2.const_mul _)
  have m234 : Integrable (fun g ↦ -(r / 4) * Real.cos (Real.pi * (g - φ)) +
      ((-(r / 4) * A₂) * Real.cos (Real.pi * (φ + g)) +
        (-(r / 4) * B₂) * Real.sin (Real.pi * (φ + g)))) μ :=
    (hi_sub.const_mul _).add m34
  have hlin : (fun g ↦ c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) -
      (r / 4) * (Real.cos (Real.pi * (φ + g)) * A₂ + Real.sin (Real.pi * (φ + g)) * B₂)) =
      fun g ↦ (c / 2 : ℝ) + (-(r / 4) * Real.cos (Real.pi * (g - φ)) +
        ((-(r / 4) * A₂) * Real.cos (Real.pi * (φ + g)) +
          (-(r / 4) * B₂) * Real.sin (Real.pi * (φ + g)))) := by ext g; ring
  have h_int_g : Integrable (fun g ↦ c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) -
      (r / 4) * (Real.cos (Real.pi * (φ + g)) * A₂ + Real.sin (Real.pi * (φ + g)) * B₂)) μ := by
    rw [hlin]; exact (MeasureTheory.integrable_const _).add m234
  have hrhs_int : (∫ g, (c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) -
      (r / 4) * (Real.cos (Real.pi * (φ + g)) * A₂ + Real.sin (Real.pi * (φ + g)) * B₂)) ∂μ) =
      (c / 2 - (r / 4) * I_sub) - (r / 4) * (I_c2 * A₂ + I_s2 * B₂) := by
    rw [hlin,
      MeasureTheory.integral_add (MeasureTheory.integrable_const _) m234,
      MeasureTheory.integral_add (hi_sub.const_mul _) m34,
      MeasureTheory.integral_add (hi_c2.const_mul _) (hi_s2.const_mul _)]
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const_mul]
    dsimp [I_sub, I_c2, I_s2]; ring
  rw [← hrhs_int]
  calc
    c * ((1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4) =
        ∫ _g, c * ((1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4) ∂μ := by
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    _ ≤ ∫ g, (c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) -
        (r / 4) * (Real.cos (Real.pi * (φ + g)) * A₂ +
          Real.sin (Real.pi * (φ + g)) * B₂)) ∂μ :=
      MeasureTheory.integral_mono (MeasureTheory.integrable_const _) h_int_g fun g ↦
        krausLoss_bound_of_secondHarmonic c r (krausPhaseRadius_nonneg A V)
          (krausPhaseRadius_le_center A V) φ g A₂ B₂

private theorem single_kraus_discrete_rand_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Finset ℝ} {π : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π)
    (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    krausPhaseCenter A V *
        ((1 - Real.sqrt ((∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)) ^ 2 +
          (∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ)) ^ 2)) / 4) ≤
      ∑ θ ∈ S, π θ * (bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ) := by
  rcases (isDiscreteAntipodalPrior_iff S π).mp hπ with ⟨h_ico, h_closed, _, h_sum, h_symm⟩
  let c := krausPhaseCenter A V
  let r := krausPhaseRadius A V
  let φ := krausPhaseShift A V
  let A₂ := ∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)
  let B₂ := ∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ)
  have hg_int : ∀ θ : ℝ, Integrable (fun g ↦ π θ * krausLossIntegrand c r φ g θ) μ := fun θ ↦
    Integrable.of_bound
      ((by simp only [krausLossIntegrand_def]; fun_prop :
        Continuous fun g ↦ π θ * krausLossIntegrand c r φ g θ).aestronglyMeasurable)
      (|π θ| * (|c| + |r|))
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, krausLossIntegrand_def, abs_mul, abs_mul]
        have h1 : |c + r * Real.cos (Real.pi * (θ - φ))| ≤ |c| + |r| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          linarith [mul_le_of_le_one_right (abs_nonneg r)
            (Real.abs_cos_le_one (Real.pi * (θ - φ)))]
        have h2 : |Real.sin (Real.pi * (θ - g) / 2) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [abs_nonneg (Real.sin (Real.pi * (θ - g) / 2)),
            Real.abs_sin_le_one (Real.pi * (θ - g) / 2)]
        calc
          |π θ| * (|c + r * Real.cos (Real.pi * (θ - φ))| *
              |Real.sin (Real.pi * (θ - g) / 2) ^ 2|) ≤
              |π θ| * ((|c| + |r|) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (abs_nonneg _)
          _ = |π θ| * (|c| + |r|) := by ring)
  have hsum_int := bochner_integral_finset_sum_aux S (μ := μ) fun θ _ ↦ hg_int θ
  have hswap : (∑ θ ∈ S, π θ * (bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ)) =
      ∫ g, (∑ θ ∈ S, π θ * krausLossIntegrand c r φ g θ) ∂μ := by
    have hterm : ∀ θ ∈ S, π θ * (bornProb A (V (phaseState θ)) * measureMSE antipodalDist μ θ) =
        ∫ g, π θ * krausLossIntegrand c r φ g θ ∂μ := fun θ _ ↦ by
      rw [bornProb_mul_measureMSE_eq_integral, ← MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← hsum_int.2]
  rw [hswap]
  calc
    c * ((1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4) =
        ∫ _g, c * ((1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4) ∂μ := by
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    _ ≤ ∫ g, (∑ θ ∈ S, π θ * krausLossIntegrand c r φ g θ) ∂μ :=
      MeasureTheory.integral_mono (MeasureTheory.integrable_const _) hsum_int.1 fun g ↦ by
        rw [antipodal_sum_krausLossIntegrand h_ico h_closed h_symm, h_sum, mul_one]
        exact krausLoss_bound_of_secondHarmonic c r (krausPhaseRadius_nonneg A V)
          (krausPhaseRadius_le_center A V) φ g A₂ B₂

private theorem intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b ∧
      (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨ht_int, ht_eq⟩
    have hj_int := hf j (Finset.mem_insert_self j t)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add ht_int, by rw [intervalIntegral.integral_add hj_int ht_int, ht_eq]⟩

/-- Exact evaluation of `continuousQuantumEMSE π (1 / 2)` at `optReadoutPhase A₂ B₂` and
`optPhaseEstimator`: achieves `(1 - √(A₂² + B₂²)) / 4`. -/
theorem continuousQuantumEMSE_optReadoutPhase {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π) :
    let A₂ := ∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)
    let B₂ := ∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ)
    let φ_opt := optReadoutPhase A₂ B₂
    continuousQuantumEMSE π (1 / 2) φ_opt (optPhaseEstimator φ_opt) =
      (1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4 := by
  intro A₂ B₂ φ_opt
  rcases (isContinuousAntipodalPrior_iff π).mp hπ with ⟨hπ_icc, _, hπ_one, _⟩
  have hπ_int : IntervalIntegrable π volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hπ_icc
  have hcongr : continuousQuantumEMSE π (1 / 2) φ_opt (optPhaseEstimator φ_opt) =
      ∫ θ in (0 : ℝ)..2, π θ *
        phaseLossIntegrand (1 / 2) φ_opt (optPhaseEstimator φ_opt 0)
          (optPhaseEstimator φ_opt 1) θ := by
    rw [continuousQuantumEMSE_def]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [sum_genMeasProb_mul_antipodalDist_sq]
  rw [hcongr, integral_phaseLossIntegrand_half_optPhaseEstimator hπ_int φ_opt, hπ_one]
  dsimp [φ_opt, A₂, B₂]
  rw [cos_mul_add_sin_mul_optReadoutPhase]
  ring

/-- Exact evaluation of `discreteQuantumEMSE S π (1 / 2)` at `optReadoutPhase A₂ B₂` and
`optPhaseEstimator`: achieves `(1 - √(A₂² + B₂²)) / 4`. -/
theorem discreteQuantumEMSE_optReadoutPhase {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) :
    let A₂ := ∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)
    let B₂ := ∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ)
    let φ_opt := optReadoutPhase A₂ B₂
    discreteQuantumEMSE S π (1 / 2) φ_opt (optPhaseEstimator φ_opt) =
      (1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4 := by
  intro A₂ B₂ φ_opt
  rcases (isDiscreteAntipodalPrior_iff S π).mp hπ with ⟨_, _, _, h_sum, _⟩
  have hcongr : discreteQuantumEMSE S π (1 / 2) φ_opt (optPhaseEstimator φ_opt) =
      ∑ θ ∈ S, π θ *
        phaseLossIntegrand (1 / 2) φ_opt (optPhaseEstimator φ_opt 0)
          (optPhaseEstimator φ_opt 1) θ := by
    rw [discreteQuantumEMSE_def]
    exact Finset.sum_congr rfl fun θ _ ↦ by rw [sum_genMeasProb_mul_antipodalDist_sq]
  rw [hcongr, sum_phaseLossIntegrand_half_optPhaseEstimator, h_sum]
  dsimp [φ_opt, A₂, B₂]
  rw [cos_mul_add_sin_mul_optReadoutPhase]
  ring

/-- Universal continuous second-harmonic lower bound over all Hilbert-space quantum measurements
`M : QuantumMeasurement ι H`, isometric qubit embeddings `V : Qubit →ₗᵢ[ℂ] H`, and randomized
post-processing Markov kernels `K : ι → Measure ℝ`. -/
theorem krausContinuousRandEMSE_ge_secondHarmonic {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ)
    [∀ x, IsProbabilityMeasure (K x)] :
    (1 - Real.sqrt ((∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)) ^ 2 +
        (∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ)) ^ 2)) / 4 ≤
      krausContinuousRandEMSE π M V K := by
  rcases (isContinuousAntipodalPrior_iff π).mp hπ with ⟨hπ_icc, hπ_nonneg, _, _⟩
  have hπ_int : IntervalIntegrable π volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hπ_icc
  let B := (1 - Real.sqrt ((∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)) ^ 2 +
      (∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ)) ^ 2)) / 4
  let f : ι → ℝ → ℝ := fun x θ ↦
    bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ
  have hf_cont : ∀ x : ι, Continuous (f x) := fun x ↦ by
    have hb : Continuous (fun θ : ℝ ↦ bornProb (M.op x) (V (phaseState θ))) := by
      rw [funext (bornProb_comp_phaseState_eq (M.op x) V)]; fun_prop
    have hm : Continuous (fun θ : ℝ ↦ measureMSE antipodalDist (K x) θ) := by
      rw [funext (measureMSE_antipodalDist_eq_harmonic (K x))]; fun_prop
    exact hb.mul hm
  have hf_nonneg : ∀ x : ι, ∀ θ : ℝ, 0 ≤ f x θ := fun x θ ↦
    mul_nonneg (bornProb_nonneg _ _) (measureMSE_nonneg _ _ _)
  have hf_le : ∀ x : ι, ∀ θ : ℝ, ‖f x θ‖ ≤ 2 * krausPhaseCenter (M.op x) V := fun x θ ↦ by
    rw [Real.norm_of_nonneg (hf_nonneg x θ)]
    have hb_le : bornProb (M.op x) (V (phaseState θ)) ≤ 2 * krausPhaseCenter (M.op x) V := by
      rw [bornProb_comp_phaseState_eq]
      have hrc := krausPhaseRadius_le_center (M.op x) V
      have hr0 := krausPhaseRadius_nonneg (M.op x) V
      nlinarith [Real.cos_le_one (Real.pi * (θ - krausPhaseShift (M.op x) V))]
    calc
      f x θ ≤ bornProb (M.op x) (V (phaseState θ)) * 1 :=
        mul_le_mul_of_nonneg_left (measureMSE_antipodalDist_le_one (K x) θ) (bornProb_nonneg _ _)
      _ ≤ 2 * krausPhaseCenter (M.op x) V := by linarith
  have hu : Summable (fun x : ι ↦ 2 * krausPhaseCenter (M.op x) V) :=
    (summable_krausPhaseCenter M V).mul_left 2
  have htsum_cont : ContinuousOn (fun θ : ℝ ↦ ∑' x : ι, f x θ) (Set.uIcc 0 2) :=
    continuousOn_tsum (fun x ↦ (hf_cont x).continuousOn) hu fun x θ _ ↦ hf_le x θ
  have hint_rhs : IntervalIntegrable (fun θ ↦ π θ * ∑' x : ι, f x θ) volume 0 2 :=
    hπ_int.mul_continuousOn htsum_cont
  have hcB_sum : HasSum (fun x : ι ↦ krausPhaseCenter (M.op x) V * B) B := by
    simpa [tsum_krausPhaseCenter_eq_one M V] using
      (summable_krausPhaseCenter M V).hasSum.mul_right B
  refine hasSum_le_of_sum_le hcB_sum fun F ↦ ?_
  have hF_le : ∑ x ∈ F, krausPhaseCenter (M.op x) V * B ≤
      ∑ x ∈ F, ∫ θ in (0 : ℝ)..2, π θ * f x θ :=
    Finset.sum_le_sum fun x _ ↦ single_kraus_continuous_rand_bound hπ (M.op x) V (K x)
  have hF_int : ∀ x ∈ F, IntervalIntegrable (fun θ ↦ π θ * f x θ) volume 0 2 :=
    fun x _ ↦ hπ_int.mul_continuousOn (hf_cont x).continuousOn
  rw [← (intervalIntegral_finset_sum_aux F hF_int).2] at hF_le
  refine hF_le.trans ?_
  rw [krausContinuousRandEMSE_def]
  refine intervalIntegral.integral_mono_ae_restrict (by norm_num)
    (intervalIntegral_finset_sum_aux F hF_int).1 hint_rhs ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have h_ne2 : ∀ᵐ θ ∂volume, θ ≠ (2 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [h_ne2] with θ hθ2 hθ_icc
  have hθ_ico : θ ∈ Set.Ico (0 : ℝ) 2 := ⟨hθ_icc.1, lt_of_le_of_ne hθ_icc.2 hθ2⟩
  rw [← Finset.mul_sum]
  have h_summ_θ : Summable (fun x : ι ↦ f x θ) :=
    Summable.of_nonneg_of_le (fun x ↦ hf_nonneg x θ)
      (fun x ↦ by simpa [Real.norm_of_nonneg (hf_nonneg x θ)] using hf_le x θ) hu
  exact mul_le_mul_of_nonneg_left
    (h_summ_θ.sum_le_tsum F fun x _ ↦ hf_nonneg x θ) (hπ_nonneg θ hθ_ico)

/-- **Theorem 2 Part (1) (continuous antipodal prior, arbitrary Hilbert-space POVM & randomized
estimator)**: for any continuous antipodal prior `π`, any `M : QuantumMeasurement ι H`, any
isometric qubit embedding `V : Qubit →ₗᵢ[ℂ] H`, and any randomized post-processing kernel
`K : ι → Measure ℝ`, there exists an equatorial readout phase `φ_opt ∈ [0, 2)` such that
`phiMeasurement φ_opt` with `optPhaseEstimator φ_opt` achieves lower or equal expected mean squared
error. -/
theorem thm2_part1_continuous_randomized {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ)
    [∀ x, IsProbabilityMeasure (K x)] :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitContinuousEMSE π (phiMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        krausContinuousRandEMSE π M V K := by
  let A₂ := ∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)
  let B₂ := ∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ)
  refine ⟨optReadoutPhase A₂ B₂, optReadoutPhase_mem_Ico A₂ B₂, ?_⟩
  rw [qubitContinuousEMSE_phiMeasurement_eq, continuousQuantumEMSE_optReadoutPhase hπ]
  exact krausContinuousRandEMSE_ge_secondHarmonic hπ M V K

/-- **Equatorial NV readout optimality (continuous antipodal prior, arbitrary Hilbert-space POVM &
randomized estimator)**: for any continuous antipodal prior `π`, any `M : QuantumMeasurement ι H`,
any isometric qubit embedding `V : Qubit →ₗᵢ[ℂ] H`, and any randomized post-processing kernel
`K : ι → Measure ℝ`, there exists an equatorial readout phase `φ_opt ∈ [0, 2)` such that
`nvReadoutMeasurement φ_opt` with `optPhaseEstimator φ_opt` achieves lower or equal expected mean
squared error. -/
theorem thm2_part1_nvReadout_continuous_randomized {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ)
    [∀ x, IsProbabilityMeasure (K x)] :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitContinuousEMSE π (nvReadoutMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        krausContinuousRandEMSE π M V K := by
  rcases thm2_part1_continuous_randomized hπ M V K with ⟨φ_opt, hφ, hle⟩
  refine ⟨φ_opt, hφ, ?_⟩
  rwa [qubitContinuousEMSE_nvReadoutMeasurement_eq, ← qubitContinuousEMSE_phiMeasurement_eq]

/-- **Theorem 2 Part (1) (continuous antipodal prior, direct qubit POVM & deterministic
estimator)**: for any continuous antipodal prior `π`, any `M : QuantumMeasurement ι Qubit`, and any
estimator `g : ι → ℝ`, there exists `φ_opt ∈ [0, 2)` such that `phiMeasurement φ_opt` with
`optPhaseEstimator φ_opt` achieves lower or equal expected mean squared error. -/
theorem thm2_part1_qubit_continuous {ι : Type*} {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitContinuousEMSE π (phiMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        qubitContinuousEMSE π M g := by
  rw [qubitContinuousEMSE_eq_kraus π M g, krausContinuousEMSE_eq_rand]
  exact thm2_part1_continuous_randomized hπ M LinearIsometry.id (fun x ↦ Measure.dirac (g x))

/-- Universal discrete second-harmonic lower bound over all Hilbert-space quantum measurements
`M : QuantumMeasurement ι H`, isometric qubit embeddings `V : Qubit →ₗᵢ[ℂ] H`, and randomized
post-processing kernels `K : ι → Measure ℝ`. -/
theorem krausDiscreteRandEMSE_ge_secondHarmonic {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Finset ℝ} {π : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ)
    [∀ x, IsProbabilityMeasure (K x)] :
    (1 - Real.sqrt ((∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)) ^ 2 +
        (∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ)) ^ 2)) / 4 ≤
      krausDiscreteRandEMSE S π M V K := by
  rcases (isDiscreteAntipodalPrior_iff S π).mp hπ with ⟨_, _, h_nonneg, _, _⟩
  let B := (1 - Real.sqrt ((∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)) ^ 2 +
      (∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ)) ^ 2)) / 4
  let f : ι → ℝ → ℝ := fun x θ ↦
    bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ
  have hcB_sum : HasSum (fun x : ι ↦ krausPhaseCenter (M.op x) V * B) B := by
    simpa [tsum_krausPhaseCenter_eq_one M V] using
      (summable_krausPhaseCenter M V).hasSum.mul_right B
  refine hasSum_le_of_sum_le hcB_sum fun F ↦ ?_
  have hF_le : ∑ x ∈ F, krausPhaseCenter (M.op x) V * B ≤ ∑ x ∈ F, ∑ θ ∈ S, π θ * f x θ :=
    Finset.sum_le_sum fun x _ ↦ single_kraus_discrete_rand_bound hπ (M.op x) V (K x)
  rw [Finset.sum_comm] at hF_le
  refine hF_le.trans ?_
  rw [krausDiscreteRandEMSE_def]
  refine Finset.sum_le_sum fun θ hθ ↦ ?_
  rw [← Finset.mul_sum]
  have h_summ_θ : Summable (fun x : ι ↦ f x θ) :=
    Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (bornProb_nonneg _ _) (measureMSE_nonneg _ _ _))
      (fun x ↦ by
        calc
          f x θ ≤ bornProb (M.op x) (V (phaseState θ)) * 1 :=
            mul_le_mul_of_nonneg_left (measureMSE_antipodalDist_le_one (K x) θ)
              (bornProb_nonneg _ _)
          _ = bornProb (M.op x) (V (phaseState θ)) := mul_one _)
      (summable_bornProb M (V (phaseState θ)))
  exact mul_le_mul_of_nonneg_left
    (h_summ_θ.sum_le_tsum F fun x _ ↦ mul_nonneg (bornProb_nonneg _ _) (measureMSE_nonneg _ _ _))
    (h_nonneg θ hθ)

/-- **Theorem 2 Part (1) (discrete antipodal prior, arbitrary Hilbert-space POVM & randomized
estimator)**: for any discrete antipodal prior `(S, π)`, any `M : QuantumMeasurement ι H`, any
`V : Qubit →ₗᵢ[ℂ] H`, and any randomized kernel `K : ι → Measure ℝ`, there exists
`φ_opt ∈ [0, 2)` such that `phiMeasurement φ_opt` with `optPhaseEstimator φ_opt` achieves lower or
equal expected mean squared error. -/
theorem thm2_part1_discrete_randomized {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Finset ℝ} {π : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ)
    [∀ x, IsProbabilityMeasure (K x)] :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitDiscreteEMSE S π (phiMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        krausDiscreteRandEMSE S π M V K := by
  let A₂ := ∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)
  let B₂ := ∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ)
  refine ⟨optReadoutPhase A₂ B₂, optReadoutPhase_mem_Ico A₂ B₂, ?_⟩
  rw [qubitDiscreteEMSE_phiMeasurement_eq, discreteQuantumEMSE_optReadoutPhase hπ]
  exact krausDiscreteRandEMSE_ge_secondHarmonic hπ M V K

/-- **Equatorial NV readout optimality (discrete antipodal prior, arbitrary Hilbert-space POVM &
randomized estimator)**: for any discrete antipodal prior `(S, π)`, any
`M : QuantumMeasurement ι H`, any `V : Qubit →ₗᵢ[ℂ] H`, and any randomized kernel
`K : ι → Measure ℝ`, there exists `φ_opt ∈ [0, 2)` such that `nvReadoutMeasurement φ_opt` with
`optPhaseEstimator φ_opt` achieves lower or equal expected mean squared error. -/
theorem thm2_part1_nvReadout_discrete_randomized {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Finset ℝ} {π : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ)
    [∀ x, IsProbabilityMeasure (K x)] :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitDiscreteEMSE S π (nvReadoutMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        krausDiscreteRandEMSE S π M V K := by
  rcases thm2_part1_discrete_randomized hπ M V K with ⟨φ_opt, hφ, hle⟩
  refine ⟨φ_opt, hφ, ?_⟩
  rwa [qubitDiscreteEMSE_nvReadoutMeasurement_eq, ← qubitDiscreteEMSE_phiMeasurement_eq]

/-- **Theorem 2 Part (1) (discrete antipodal prior, direct qubit POVM & deterministic estimator)**:
for any discrete antipodal prior `(S, π)`, any `M : QuantumMeasurement ι Qubit`, and any
`g : ι → ℝ`, there exists `φ_opt ∈ [0, 2)` such that `phiMeasurement φ_opt` with
`optPhaseEstimator φ_opt` achieves lower or equal expected mean squared error. -/
theorem thm2_part1_qubit_discrete {ι : Type*} {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitDiscreteEMSE S π (phiMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        qubitDiscreteEMSE S π M g := by
  rw [qubitDiscreteEMSE_eq_kraus S π M g, krausDiscreteEMSE_eq_rand]
  exact thm2_part1_discrete_randomized hπ M LinearIsometry.id (fun x ↦ Measure.dirac (g x))

private theorem sum_genMeasProb_convex_decomp_pointwise (Φ φ θ : ℝ) (g : Fin 2 → ℝ) :
    (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) =
      (2 * Φ) * (∑ x : Fin 2, genMeasProb (1 / 2) φ θ x * antipodalDist θ (g x) ^ 2) +
        (1 - 2 * Φ) *
          ((1 / 2 : ℝ) * antipodalDist θ (g 0) ^ 2 +
            (1 / 2 : ℝ) * antipodalDist θ (g 1) ^ 2) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, genMeasProb_zero, genMeasProb_one,
    genMeasProb_zero, genMeasProb_one]
  ring

/-- Convex decomposition of `continuousQuantumEMSE` into weight `2 * Φ` on the equatorial
measurement (`Φ = 1 / 2`) and weight `1 - 2 * Φ` on the no-measurement bound `1 / 2`. -/
theorem continuousQuantumEMSE_convex_decomp {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    continuousQuantumEMSE π Φ φ g =
      (2 * Φ) * continuousQuantumEMSE π (1 / 2) φ g + (1 - 2 * Φ) * (1 / 2) := by
  rw [continuousQuantumEMSE_def, continuousQuantumEMSE_def]
  have hπ_int : IntervalIntegrable π volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((isContinuousAntipodalPrior_iff π).mp hπ).1
  have hint_half : IntervalIntegrable
      (fun θ ↦ π θ * ∑ x : Fin 2, genMeasProb (1 / 2) φ θ x * antipodalDist θ (g x) ^ 2)
      volume 0 2 :=
    hπ_int.mul_continuousOn
      (by simp only [Fin.sum_univ_two, genMeasProb_zero, genMeasProb_one, antipodalDist_sq]
          fun_prop : Continuous _).continuousOn
  have hint_0 := hπ_int.mul_continuousOn
    ((by simp only [antipodalDist_sq]; fun_prop : Continuous fun θ ↦ antipodalDist θ (g 0) ^ 2)
      |>.continuousOn)
  have hint_1 := hπ_int.mul_continuousOn
    ((by simp only [antipodalDist_sq]; fun_prop : Continuous fun θ ↦ antipodalDist θ (g 1) ^ 2)
      |>.continuousOn)
  have hpoint :
      (fun θ ↦ π θ * ∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) =
        fun θ ↦
          (2 * Φ) * (π θ * ∑ x : Fin 2, genMeasProb (1 / 2) φ θ x * antipodalDist θ (g x) ^ 2) +
            ((1 - 2 * Φ) * (1 / 2 : ℝ) * (π θ * antipodalDist θ (g 0) ^ 2) +
              (1 - 2 * Φ) * (1 / 2 : ℝ) * (π θ * antipodalDist θ (g 1) ^ 2)) := by
    ext θ; rw [sum_genMeasProb_convex_decomp_pointwise]; ring
  rw [hpoint,
    intervalIntegral.integral_add (hint_half.const_mul (2 * Φ))
      ((hint_0.const_mul ((1 - 2 * Φ) * (1 / 2))).add
        (hint_1.const_mul ((1 - 2 * Φ) * (1 / 2)))),
    intervalIntegral.integral_add (hint_0.const_mul ((1 - 2 * Φ) * (1 / 2)))
      (hint_1.const_mul ((1 - 2 * Φ) * (1 / 2))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    continuous_antipodal_mse_eq_half hπ (g 0), continuous_antipodal_mse_eq_half hπ (g 1)]
  ring

/-- Convex decomposition of `discreteQuantumEMSE` into weight `2 * Φ` on `Φ = 1 / 2` and weight
`1 - 2 * Φ` on `1 / 2`. -/
theorem discreteQuantumEMSE_convex_decomp {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    discreteQuantumEMSE S π Φ φ g =
      (2 * Φ) * discreteQuantumEMSE S π (1 / 2) φ g + (1 - 2 * Φ) * (1 / 2) := by
  rw [discreteQuantumEMSE_def, discreteQuantumEMSE_def]
  have hpoint :
      ∑ θ ∈ S, π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) =
        ∑ θ ∈ S,
          ((2 * Φ) * (π θ * ∑ x : Fin 2, genMeasProb (1 / 2) φ θ x * antipodalDist θ (g x) ^ 2) +
            ((1 - 2 * Φ) * (1 / 2 : ℝ) * (π θ * antipodalDist θ (g 0) ^ 2) +
              (1 - 2 * Φ) * (1 / 2 : ℝ) * (π θ * antipodalDist θ (g 1) ^ 2))) :=
    Finset.sum_congr rfl fun θ _ ↦ by rw [sum_genMeasProb_convex_decomp_pointwise]; ring
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, discrete_antipodal_mse_eq_half hπ (g 0),
    discrete_antipodal_mse_eq_half hπ (g 1)]
  ring

/-- Visibility monotonicity for `continuousQuantumEMSE`: if `g` achieves error `≤ 1 / 2` at
`Φ = 1 / 2`, then any `Φ ∈ [0, 1 / 2]` has higher or equal error. -/
theorem continuousQuantumEMSE_half_le {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2)) (φ : ℝ) (g : Fin 2 → ℝ)
    (h_le : continuousQuantumEMSE π (1 / 2) φ g ≤ 1 / 2) :
    continuousQuantumEMSE π (1 / 2) φ g ≤ continuousQuantumEMSE π Φ φ g := by
  rw [continuousQuantumEMSE_convex_decomp hπ Φ φ g]
  nlinarith [hΦ.1, hΦ.2]

/-- Visibility monotonicity for `discreteQuantumEMSE`: if `g` achieves error `≤ 1 / 2` at
`Φ = 1 / 2`, then any `Φ ∈ [0, 1 / 2]` has higher or equal error. -/
theorem discreteQuantumEMSE_half_le {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (φ : ℝ) (g : Fin 2 → ℝ) (h_le : discreteQuantumEMSE S π (1 / 2) φ g ≤ 1 / 2) :
    discreteQuantumEMSE S π (1 / 2) φ g ≤ discreteQuantumEMSE S π Φ φ g := by
  rw [discreteQuantumEMSE_convex_decomp hπ Φ φ g]
  nlinarith [hΦ.1, hΦ.2]

theorem discreteQuantumEMSE_const {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) (Φ φ c : ℝ) :
    discreteQuantumEMSE S π Φ φ (fun _ ↦ c) = 1 / 2 := by
  rw [discreteQuantumEMSE_def]
  have hcongr : ∑ θ ∈ S, π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ c ^ 2) =
      ∑ θ ∈ S, π θ * antipodalDist θ c ^ 2 :=
    Finset.sum_congr rfl fun θ _ ↦ by rw [Fin.sum_univ_two, ← add_mul, genMeasProb_sum, one_mul]
  rw [hcongr, discrete_antipodal_mse_eq_half hπ c]

theorem continuousQuantumEMSE_const {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (Φ φ c : ℝ) :
    continuousQuantumEMSE π Φ φ (fun _ ↦ c) = 1 / 2 := by
  rw [continuousQuantumEMSE_def]
  have hcongr :
      (∫ θ in (0 : ℝ)..2, π θ * (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ c ^ 2)) =
        ∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ c ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Fin.sum_univ_two, ← add_mul, genMeasProb_sum, one_mul]
  rw [hcongr, continuous_antipodal_mse_eq_half hπ c]

/-- Optimality of `optMeasProb` over any rank-one two-outcome qubit projective measurement `ψ`
under a discrete antipodal prior `(S, π)`. -/
theorem exists_optMeasProb_le_any_unit_qubit_discrete {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) {ψ : Qubit} (hψ : IsQuantumState ψ)
    (g : Fin 2 → ℝ) :
    ∃ (φ : ℝ) (g_opt : Fin 2 → ℝ),
      (∑ θ ∈ S, π θ * (∑ x : Fin 2, optMeasProb θ φ x * antipodalDist θ (g_opt x) ^ 2)) ≤
        ∑ θ ∈ S, π θ *
          (‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 * antipodalDist θ (g 0) ^ 2 +
            (1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2) * antipodalDist θ (g 1) ^ 2) := by
  rcases exists_genMeasProb_of_unit_qubit ψ hψ.norm_eq_one with ⟨Φ, φ, hΦ0, hΦ1, hprob⟩
  have h_rhs :
      ∑ θ ∈ S, π θ *
          (‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 * antipodalDist θ (g 0) ^ 2 +
            (1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2) * antipodalDist θ (g 1) ^ 2) =
        discreteQuantumEMSE S π Φ φ g := by
    rw [discreteQuantumEMSE_def]
    exact Finset.sum_congr rfl fun θ _ ↦ by rw [Fin.sum_univ_two, (hprob θ).2, (hprob θ).1]
  have h_lhs : ∀ g_opt : Fin 2 → ℝ,
      (∑ θ ∈ S, π θ * (∑ x : Fin 2, optMeasProb θ φ x * antipodalDist θ (g_opt x) ^ 2)) =
        discreteQuantumEMSE S π (1 / 2) φ g_opt := fun g_opt ↦ by
    rw [discreteQuantumEMSE_def]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [genMeasProb_half_eq_optMeasProb]
  rw [h_rhs]
  by_cases h_le : discreteQuantumEMSE S π (1 / 2) φ g ≤ 1 / 2
  · exact ⟨φ, g, by rw [h_lhs g]; exact discreteQuantumEMSE_half_le hπ ⟨hΦ0, hΦ1⟩ φ g h_le⟩
  · refine ⟨φ, fun _ ↦ 0, ?_⟩
    rw [h_lhs (fun _ ↦ 0), discreteQuantumEMSE_const hπ (1 / 2) φ 0,
      discreteQuantumEMSE_convex_decomp hπ Φ φ g]
    nlinarith

/-- Optimality of `optMeasProb` over any rank-one two-outcome qubit projective measurement `ψ`
under a continuous antipodal prior `π`. -/
theorem exists_optMeasProb_le_any_unit_qubit_continuous {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) {ψ : Qubit} (hψ : IsQuantumState ψ)
    (g : Fin 2 → ℝ) :
    ∃ (φ : ℝ) (g_opt : Fin 2 → ℝ),
      (∫ θ in (0 : ℝ)..2, π θ * (∑ x : Fin 2, optMeasProb θ φ x * antipodalDist θ (g_opt x) ^ 2)) ≤
        ∫ θ in (0 : ℝ)..2, π θ *
          (‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 * antipodalDist θ (g 0) ^ 2 +
            (1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2) * antipodalDist θ (g 1) ^ 2) := by
  rcases exists_genMeasProb_of_unit_qubit ψ hψ.norm_eq_one with ⟨Φ, φ, hΦ0, hΦ1, hprob⟩
  have h_rhs :
      (∫ θ in (0 : ℝ)..2, π θ *
          (‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 * antipodalDist θ (g 0) ^ 2 +
            (1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2) * antipodalDist θ (g 1) ^ 2)) =
        continuousQuantumEMSE π Φ φ g := by
    rw [continuousQuantumEMSE_def]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Fin.sum_univ_two, (hprob θ).2, (hprob θ).1]
  have h_lhs : ∀ g_opt : Fin 2 → ℝ,
      (∫ θ in (0 : ℝ)..2,
          π θ * (∑ x : Fin 2, optMeasProb θ φ x * antipodalDist θ (g_opt x) ^ 2)) =
        continuousQuantumEMSE π (1 / 2) φ g_opt := fun g_opt ↦ by
    rw [continuousQuantumEMSE_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [genMeasProb_half_eq_optMeasProb]
  rw [h_rhs]
  by_cases h_le : continuousQuantumEMSE π (1 / 2) φ g ≤ 1 / 2
  · exact ⟨φ, g, by rw [h_lhs g]; exact continuousQuantumEMSE_half_le hπ ⟨hΦ0, hΦ1⟩ φ g h_le⟩
  · refine ⟨φ, fun _ ↦ 0, ?_⟩
    rw [h_lhs (fun _ ↦ 0), continuousQuantumEMSE_const hπ (1 / 2) φ 0,
      continuousQuantumEMSE_convex_decomp hπ Φ φ g]
    nlinarith

/-- Bridge identifying the measure-theoretic `measureEMSE` of the quantum-outcome estimator kernel
`quantumOutcomeEstimatorKernel` under a continuous antipodal prior density `π` on `[0, 2)` with
`krausContinuousRandEMSE π M V K`. -/
theorem measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace ι]
    {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H)
    (K : ι → Measure ℝ) [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
    measureEMSE antipodalDist
        ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
          (fun θ ↦ ENNReal.ofReal (π θ)))
        (quantumOutcomeEstimatorKernel M (fun θ ↦ V (phaseState θ))
          (fun θ ↦ (isQuantumState_iff _).mpr (by rw [V.norm_map, norm_phaseState])) K) =
      krausContinuousRandEMSE π M V K := by
  let μ_ico : Measure ℝ := MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)
  have hπ_ico : Integrable π μ_ico :=
    (((isContinuousAntipodalPrior_iff π).mp hπ).1.mono_set Set.Ico_subset_Icc_self).integrable
  have h_aem : AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (π θ)) μ_ico :=
    ENNReal.measurable_ofReal.comp_aemeasurable hπ_ico.aemeasurable
  have h_lt_top : ∀ᵐ θ ∂μ_ico, ENNReal.ofReal (π θ) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [measureEMSE_def, integral_withDensity_eq_integral_toReal_smul₀ h_aem h_lt_top]
  change ∫ θ in Set.Ico (0 : ℝ) 2,
      (ENNReal.ofReal (π θ)).toReal •
        measureMSE antipodalDist
          (quantumOutcomeEstimatorKernel M (fun θ ↦ V (phaseState θ))
            (fun θ ↦ (isQuantumState_iff _).mpr (by rw [V.norm_map, norm_phaseState])) K θ) θ =
    krausContinuousRandEMSE π M V K
  have h_congr :
      ∫ θ in Set.Ico (0 : ℝ) 2,
          (ENNReal.ofReal (π θ)).toReal •
            measureMSE antipodalDist
              (quantumOutcomeEstimatorKernel M (fun θ ↦ V (phaseState θ))
                (fun θ ↦ (isQuantumState_iff _).mpr (by rw [V.norm_map, norm_phaseState])) K θ) θ =
        ∫ θ in Set.Ico (0 : ℝ) 2,
          π θ * ∑' x : ι,
            bornProb (M.op x) (V (phaseState θ)) * measureMSE antipodalDist (K x) θ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ ?_
    rw [ENNReal.toReal_ofReal (((isContinuousAntipodalPrior_iff π).mp hπ).2.1 θ hθ), smul_eq_mul,
      measureMSE_quantumOutcomeEstimatorKernel M (fun θ ↦ V (phaseState θ))
        (fun θ ↦ (isQuantumState_iff _).mpr (by rw [V.norm_map, norm_phaseState])) K hK
        antipodalDist (C := 1)
        (fun θ₁ θ₂ ↦ ⟨antipodalDist_nonneg θ₁ θ₂, antipodalDist_le_one θ₁ θ₂⟩) θ
        (continuous_antipodalDist.comp (continuous_const.prodMk continuous_id)).measurable]
  rw [h_congr, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), krausContinuousRandEMSE_def]

/-- **Equatorial projective optimality for quantum-outcome estimator kernels**: for any continuous
antipodal prior `π`, any `M : QuantumMeasurement ι H`, any isometric qubit embedding
`V : Qubit →ₗᵢ[ℂ] H`, and any measurable randomized post-processing kernel `K : ι → Measure ℝ`,
there exists `φ_opt ∈ [0, 2)` such that `phiMeasurement φ_opt` with `optPhaseEstimator φ_opt`
achieves lower or equal expected mean squared error than the measure-theoretic `measureEMSE` of
`quantumOutcomeEstimatorKernel`. -/
theorem thm2_part1_quantumOutcomeEstimatorKernel_continuous {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace ι]
    {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H)
    (K : ι → Measure ℝ) [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitContinuousEMSE π (phiMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        measureEMSE antipodalDist
          ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
            (fun θ ↦ ENNReal.ofReal (π θ)))
          (quantumOutcomeEstimatorKernel M (fun θ ↦ V (phaseState θ))
            (fun θ ↦ (isQuantumState_iff _).mpr (by rw [V.norm_map, norm_phaseState])) K) := by
  rw [measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq hπ M V K hK]
  exact thm2_part1_continuous_randomized hπ M V K

/-- Non-vacuity witness instantiating `thm2_part1_nvReadout_continuous_randomized` on the
three-outcome symmetric trine POVM `trineMeasurement`, the uniform continuous antipodal prior
`fun _ ↦ 1 / 2`, the identity isometric embedding `LinearIsometry.id`, and the outcome-indexed
Dirac estimator `fun k : Fin 3 ↦ Measure.dirac (2 * (k.val : ℝ) / 3)`. -/
theorem thm2_part1_witness_trine :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      qubitContinuousEMSE (fun _ : ℝ ↦ (1 / 2 : ℝ))
          (nvReadoutMeasurement φ_opt) (optPhaseEstimator φ_opt) ≤
        krausContinuousRandEMSE (fun _ : ℝ ↦ (1 / 2 : ℝ))
          trineMeasurement LinearIsometry.id
          (fun k : Fin 3 ↦ Measure.dirac (2 * (k.val : ℝ) / 3)) :=
  thm2_part1_nvReadout_continuous_randomized isContinuousAntipodalPrior_const_half
    trineMeasurement LinearIsometry.id (fun k : Fin 3 ↦ Measure.dirac (2 * (k.val : ℝ) / 3))

end Papers.arxiv_2603_00401
