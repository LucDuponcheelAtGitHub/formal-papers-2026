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

public import Papers.arxiv_2603_00401.QuantumMeasurementRisk

/-!
# Quantum Phase Estimation Bounds, Radix-2 Rigidity, and Sequential ECR

This module formalizes Theorem 2 Parts (2) and (3) (`\label{th:CRLB}`--(2), (3)), its $N = 2$
second-harmonic sharpness, its experimental 6-phase set $\Theta_6$, its odd-$N$ remark, and its
deterministic $n$-round sequential selection corollary from `arXiv:2603.00401v3` under standard Lean
axioms:

1. **Theorem 2 Part (2) (`\label{th:CRLB}`--(2))**:
   - Under the uniform continuous prior on `[0, 2)`, the minimum expected mean squared antipodal
     error over all Hilbert-space quantum measurements `M : QuantumMeasurement ι H`
     (`V : Qubit →ₗᵢ[ℂ] H`) and all randomized (`K : ι → Measure ℝ`) or deterministic (`g : ι → ℝ`)
     estimators is `1 / 4` (`quarter_le_krausUniformRandEMSE`,
     `quarter_le_quantumOutcomeEstimatorKernel_uniform`, `quarter_le_krausUniformEMSE`,
     `quarter_le_qubitUniformEMSE`), achieved for every `φ ∈ ℝ` by `phiMeasurement φ` and
     `nvReadoutMeasurement φ` with `optPhaseEstimator φ`
     (`phiMeasurement_uniform_optPhaseEstimator_eq_quarter`,
     `nvReadoutMeasurement_uniform_optPhaseEstimator_eq_quarter`), with radix-2
     uniqueness (`φ ∈ {0, 1}`) both on `[0, 2)` projective measurements
     (`uniformQuantumEMSE_radixTwo_eq_quarter_iff`,
     `phiMeasurement_uniform_radixTwo_eq_quarter_iff`,
     `nvReadoutMeasurement_uniform_radixTwo_eq_quarter_iff`) and via active-outcome $X$-basis
     rigidity on general finite-outcome POVMs (`krausUniformEMSE_radixTwo_eq_quarter_iff`).

2. **Theorem 2 Part (3) (`\label{th:CRLB}`--(3)), $N = 2$ sharpness, $\Theta_6$, and sequential
   ECR**:
   - Under the uniform discrete antipodal prior `(S.card : ℝ)⁻¹` on any finite phase set
     `S : Finset ℝ` with vanishing second harmonic `∑ θ ∈ S, exp(2πi θ) = 0` (which automatically
     forces `Even S.card ∧ 2 < S.card` via `even_and_two_lt_card_of_antipodal_secondHarmonic` and
     `two_point_antipodal_secondHarmonic_ne_zero`), the minimum expected mean squared antipodal
     error over all quantum measurements and estimators is `1 / 4`
     (`quarter_le_krausDiscreteRandEMSE_of_secondHarmonic`,
     `quarter_le_qubitDiscreteEMSE_of_secondHarmonic`), achieved by `phiMeasurement φ` and
     `nvReadoutMeasurement φ` with `optPhaseEstimator φ`
     (`phiMeasurement_discrete_optPhaseEstimator_eq_quarter`,
     `nvReadoutMeasurement_discrete_optPhaseEstimator_eq_quarter`), with radix-2
     uniqueness (`phiMeasurement_discrete_radixTwo_eq_quarter_iff`,
     `nvReadoutMeasurement_discrete_radixTwo_eq_quarter_iff`), $N = 2$ zero-error witness
     (`two_point_antipodal_zero_emse`), regular even grid and 6-phase experimental set `Θ_6`
     (`thetaSixFinset`, `thetaSixGrid`) specializations, odd-$N$ achievability
     (`gridQuantumEMSE_optPhaseEstimator_of_secondHarmonic`), and deterministic $n$-round sequential
     selection (`sequential_quarter_le_qubitEMSE`, `sequential_phiMeasurement_opt_eq_quarter`,
     `sequential_nvReadoutMeasurement_opt_eq_quarter`, `sequential_thetaSixGrid_witness`).

## Main declarations

- `Papers.arxiv_2603_00401.quarter_le_krausUniformRandEMSE`,
  `Papers.arxiv_2603_00401.quarter_le_quantumOutcomeEstimatorKernel_uniform`,
  `Papers.arxiv_2603_00401.quarter_le_krausUniformEMSE`,
  `Papers.arxiv_2603_00401.quarter_le_qubitUniformEMSE`,
  `Papers.arxiv_2603_00401.phiMeasurement_uniform_optPhaseEstimator_eq_quarter`,
  `Papers.arxiv_2603_00401.nvReadoutMeasurement_uniform_optPhaseEstimator_eq_quarter`,
  `Papers.arxiv_2603_00401.uniformQuantumEMSE_radixTwo_eq_quarter_iff`,
  `Papers.arxiv_2603_00401.phiMeasurement_uniform_radixTwo_eq_quarter_iff`,
  `Papers.arxiv_2603_00401.nvReadoutMeasurement_uniform_radixTwo_eq_quarter_iff`,
  `Papers.arxiv_2603_00401.krausUniformEMSE_radixTwo_eq_quarter_iff`
- `Papers.arxiv_2603_00401.isDiscreteAntipodalPrior_uniform_finset_iff`,
  `Papers.arxiv_2603_00401.two_point_antipodal_secondHarmonic_ne_zero`,
  `Papers.arxiv_2603_00401.even_and_two_lt_card_of_antipodal_secondHarmonic`,
  `Papers.arxiv_2603_00401.quarter_le_krausDiscreteRandEMSE_of_secondHarmonic`,
  `Papers.arxiv_2603_00401.quarter_le_qubitDiscreteEMSE_of_secondHarmonic`,
  `Papers.arxiv_2603_00401.phiMeasurement_discrete_optPhaseEstimator_eq_quarter`,
  `Papers.arxiv_2603_00401.nvReadoutMeasurement_discrete_optPhaseEstimator_eq_quarter`,
  `Papers.arxiv_2603_00401.phiMeasurement_discrete_radixTwo_eq_quarter_iff`,
  `Papers.arxiv_2603_00401.nvReadoutMeasurement_discrete_radixTwo_eq_quarter_iff`
- `Papers.arxiv_2603_00401.quarter_le_qubitDiscreteEMSE_thetaSixFinset`,
  `Papers.arxiv_2603_00401.phiMeasurement_thetaSixFinset_opt_eq_quarter`,
  `Papers.arxiv_2603_00401.phiMeasurement_thetaSixFinset_radixTwo_zero_eq_quarter`,
  `Papers.arxiv_2603_00401.gridQuantumEMSE_regularPhaseGrid_optPhaseEstimator`,
  `Papers.arxiv_2603_00401.gridQuantumEMSE_thetaSixGrid_optPhaseEstimator`,
  `Papers.arxiv_2603_00401.gridQuantumEMSE_optPhaseEstimator_of_secondHarmonic`,
  `Papers.arxiv_2603_00401.sequential_quarter_le_qubitEMSE`,
  `Papers.arxiv_2603_00401.sequential_phiMeasurement_opt_eq_quarter`,
  `Papers.arxiv_2603_00401.sequential_nvReadoutMeasurement_opt_eq_quarter`,
  `Papers.arxiv_2603_00401.sequential_thetaSixGrid_witness`

## Source correspondence

- Theorem 2 Part (2), canonical `measureEMSE` uniform bound, and NV readout radix-2 uniqueness
  (`\label{th:CRLB}`--(2), lines 416, 593, 623–632 of `arXiv:2603.00401v3`).
- Theorem 2 Part (3), experimental grid $\Theta_6$, odd-$N$ remark, NV readout radix-2 uniqueness,
  and sequential ECR (`\label{th:CRLB}`--(3), lines 398, 406, 417–421, 424, 594–595, 634–645 of
  `arXiv:2603.00401v3`).

## Formalization notes

See `Papers/arxiv_2603_00401/README.md` (`## Formalization Notes`) for the odd-$N$ post-proof
remark counterexample (`odd_three_phase_const_emse_lt_quarter`, Appendix line 645 of
`arXiv:2603.00401v3`) and the first-harmonic balanced regular-grid repair
(`quarter_le_gridQuantumEMSE_regularPhaseGrid_of_three_le`).
-/

public section

namespace Papers.arxiv_2603_00401

open scoped BigOperators InnerProductSpace
open MeasureTheory intervalIntegral

/-! ### 1. Theorem 2 Part (2): Uniform Continuous Prior on `[0, 2)` (`\label{th:CRLB}`--(2)) -/

private theorem intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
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

/-- **Theorem 2 Part (2) universal lower bound (general POVM & randomized estimator)**: under the
uniform prior density `1 / 2` on `[0, 2)`, no quantum measurement `M : QuantumMeasurement ι H`
along `V : Qubit →ₗᵢ[ℂ] H` and no randomized estimator `K : ι → Measure ℝ` achieves expected mean
squared antipodal error strictly less than `1 / 4`. -/
theorem quarter_le_krausUniformRandEMSE {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H)
    (K : ι → Measure ℝ) [∀ x, IsProbabilityMeasure (K x)] :
    (1 / 4 : ℝ) ≤ krausContinuousRandEMSE (fun _ ↦ 1 / 2) M V K := by
  have h := krausContinuousRandEMSE_ge_secondHarmonic isContinuousAntipodalPrior_const_half M V K
  have hc2 : (∫ θ in (0 : ℝ)..2, (1 / 2 : ℝ) * Real.cos (2 * Real.pi * θ)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_cos_two_pi_sub 0
    simp only [sub_zero] at h0
    rw [h0, mul_zero]
  have hs2 : (∫ θ in (0 : ℝ)..2, (1 / 2 : ℝ) * Real.sin (2 * Real.pi * θ)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_cos_two_pi_sub (Real.pi / 2)
    simp only [Real.cos_sub_pi_div_two] at h0
    rw [h0, mul_zero]
  rw [hc2, hs2] at h
  norm_num at h
  exact h

/-- **Theorem 2 Part (2) universal lower bound in canonical `measureEMSE` form**: under the uniform
measure on `[0, 2)` and any quantum measurement `M : QuantumMeasurement ι H` composed with a
measurable randomized estimator `K : ι → Measure ℝ`, the measure-theoretic expected mean squared
antipodal error is at least `1 / 4`. -/
theorem quarter_le_quantumOutcomeEstimatorKernel_uniform {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace ι] (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) (K : ι → Measure ℝ) [∀ x, IsProbabilityMeasure (K x)]
    (hK : Measurable K) :
    (1 / 4 : ℝ) ≤
      measureEMSE antipodalDist
        ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
          (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)))
        (quantumOutcomeEstimatorKernel M (fun θ ↦ V (phaseState θ))
          (fun θ ↦ (isQuantumState_iff _).mpr (by rw [V.norm_map, norm_phaseState])) K) := by
  rw [measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq
    isContinuousAntipodalPrior_const_half M V K hK]
  exact quarter_le_krausUniformRandEMSE M V K

/-- **Theorem 2 Part (2) universal lower bound (general POVM & deterministic estimator)**. -/
theorem quarter_le_krausUniformEMSE {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) (g : ι → ℝ) :
    (1 / 4 : ℝ) ≤ krausContinuousEMSE (fun _ ↦ 1 / 2) M V g := by
  rw [krausContinuousEMSE_eq_rand]
  exact quarter_le_krausUniformRandEMSE M V (fun x ↦ Measure.dirac (g x))

/-- **Theorem 2 Part (2) universal lower bound (direct qubit POVM & deterministic estimator)**:
for any `M : QuantumMeasurement ι Qubit` and `g : ι → ℝ`, the uniform-prior expected mean squared
antipodal error on `[0, 2)` is at least `1 / 4`. -/
theorem quarter_le_qubitUniformEMSE {ι : Type*} (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    (1 / 4 : ℝ) ≤ qubitContinuousEMSE (fun _ ↦ 1 / 2) M g := by
  rw [qubitContinuousEMSE_eq_kraus]
  exact quarter_le_krausUniformEMSE M LinearIsometry.id g

/-- Closed-form evaluation of `uniformQuantumEMSE Φ φ g` under the uniform prior on `[0, 2)`. -/
theorem uniformQuantumEMSE_eq (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    uniformQuantumEMSE Φ φ g =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g 1 - φ)) - Real.cos (Real.pi * (g 0 - φ))) := by
  rw [uniformQuantumEMSE_def]
  have hcongr :
      (∫ θ in (0 : ℝ)..2, (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2)) =
        ∫ θ in (0 : ℝ)..2, phaseLossIntegrand Φ φ (g 0) (g 1) θ :=
    intervalIntegral.integral_congr fun θ _ ↦ sum_genMeasProb_mul_antipodalDist_sq Φ φ θ g
  rw [hcongr, uniform_phaseLoss_integral]

/-- Universal lower bound `1 / 4` on `uniformQuantumEMSE Φ φ g` for `Φ ∈ [0, 1 / 2]`. -/
theorem quarter_le_uniformQuantumEMSE {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (φ : ℝ) (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤ uniformQuantumEMSE Φ φ g := by
  rw [uniformQuantumEMSE_eq]
  exact quarter_le_phaseLossFormula hΦ φ (g 0) (g 1)

/-- Lower bound `1 / 4` for any unit qubit measurement vector `ψ : Qubit` under the uniform prior
on `[0, 2)`. -/
theorem quarter_le_unit_qubit_uniform_emse {ψ : Qubit} (hψ : IsQuantumState ψ)
    (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤
      (1 / 2 : ℝ) *
        ∫ θ in (0 : ℝ)..2,
          (‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 * antipodalDist θ (g 0) ^ 2 +
            (1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2) * antipodalDist θ (g 1) ^ 2) := by
  rcases exists_genMeasProb_of_unit_qubit ψ hψ.norm_eq_one with ⟨Φ, φ, hΦ0, hΦ1, hprob⟩
  have h_eq :
      (1 / 2 : ℝ) *
          (∫ θ in (0 : ℝ)..2,
            (‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 * antipodalDist θ (g 0) ^ 2 +
              (1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2) * antipodalDist θ (g 1) ^ 2)) =
        uniformQuantumEMSE Φ φ g := by
    rw [uniformQuantumEMSE_def]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Fin.sum_univ_two, (hprob θ).2, (hprob θ).1]
  rw [h_eq]
  exact quarter_le_uniformQuantumEMSE ⟨hΦ0, hΦ1⟩ φ g

/-- Achievability in Theorem 2 Part (2): `optPhaseEstimator φ` (`(φ + x) mod 2`) at `Φ = 1 / 2`
achieves expected mean squared error `1 / 4` for every `φ : ℝ`. -/
theorem uniformQuantumEMSE_optPhaseEstimator (φ : ℝ) :
    uniformQuantumEMSE (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 := by
  rw [uniformQuantumEMSE_eq]
  exact phaseLossFormula_optPhaseEstimator φ

/-- Direct Born-rule achievability in Theorem 2 Part (2): `phiMeasurement φ` with
`optPhaseEstimator φ` achieves uniform-prior expected mean squared error `1 / 4` for all `φ`. -/
theorem phiMeasurement_uniform_optPhaseEstimator_eq_quarter (φ : ℝ) :
    qubitContinuousEMSE (fun _ ↦ 1 / 2) (phiMeasurement φ) (optPhaseEstimator φ) = 1 / 4 := by
  rw [qubitContinuousEMSE_phiMeasurement_eq, continuousQuantumEMSE_def,
    intervalIntegral.integral_const_mul, ← uniformQuantumEMSE_def]
  exact uniformQuantumEMSE_optPhaseEstimator φ

/-- Direct Born-rule achievability in Theorem 2 Part (2) for the matrix-defined NV readout
measurement: `nvReadoutMeasurement φ` with `optPhaseEstimator φ` achieves uniform-prior expected
mean squared error `1 / 4` for all `φ`. -/
theorem nvReadoutMeasurement_uniform_optPhaseEstimator_eq_quarter (φ : ℝ) :
    qubitContinuousEMSE (fun _ ↦ 1 / 2) (nvReadoutMeasurement φ) (optPhaseEstimator φ) = 1 / 4 := by
  rw [qubitContinuousEMSE_nvReadoutMeasurement_eq, continuousQuantumEMSE_def,
    intervalIntegral.integral_const_mul, ← uniformQuantumEMSE_def]
  exact uniformQuantumEMSE_optPhaseEstimator φ

/-- Radix-2 uniqueness on `uniformQuantumEMSE`: for `Φ ∈ [0, 1 / 2]`, `φ ∈ [0, 2)`, and
`g 0, g 1 ∈ {0, 1}`, error `1 / 4` is achieved iff `Φ = 1 / 2` and either
`(φ = 0 ∧ g 0 = 0 ∧ g 1 = 1)` or `(φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)`. -/
theorem uniformQuantumEMSE_radixTwo_eq_quarter_iff {Φ φ : ℝ} {g : Fin 2 → ℝ}
    (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hφ : φ ∈ Set.Ico (0 : ℝ) 2)
    (hg₀ : g 0 = 0 ∨ g 0 = 1) (hg₁ : g 1 = 0 ∨ g 1 = 1) :
    uniformQuantumEMSE Φ φ g = 1 / 4 ↔
      Φ = 1 / 2 ∧ ((φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)) := by
  rw [uniformQuantumEMSE_eq]
  exact phaseLossFormula_radixTwo_eq_quarter_iff hΦ hφ hg₀ hg₁

/-- Direct Born-rule radix-2 uniqueness on `phiMeasurement φ` (`φ ∈ [0, 2)`): for radix-2
estimates `g 0, g 1 ∈ {0, 1}`, `qubitContinuousEMSE (fun _ ↦ 1 / 2) (phiMeasurement φ) g = 1 / 4`
iff `(φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)`. -/
theorem phiMeasurement_uniform_radixTwo_eq_quarter_iff {φ : ℝ} {g : Fin 2 → ℝ}
    (hφ : φ ∈ Set.Ico (0 : ℝ) 2) (hg₀ : g 0 = 0 ∨ g 0 = 1) (hg₁ : g 1 = 0 ∨ g 1 = 1) :
    qubitContinuousEMSE (fun _ ↦ 1 / 2) (phiMeasurement φ) g = 1 / 4 ↔
      (φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0) := by
  rw [qubitContinuousEMSE_phiMeasurement_eq, continuousQuantumEMSE_def,
    intervalIntegral.integral_const_mul, ← uniformQuantumEMSE_def,
    uniformQuantumEMSE_radixTwo_eq_quarter_iff ⟨by norm_num, le_rfl⟩ hφ hg₀ hg₁]
  simp

/-- Direct Born-rule radix-2 uniqueness on `nvReadoutMeasurement φ` (`φ ∈ [0, 2)`): for radix-2
estimates `g 0, g 1 ∈ {0, 1}`,
`qubitContinuousEMSE (fun _ ↦ 1 / 2) (nvReadoutMeasurement φ) g = 1 / 4` iff
`(φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)`. -/
theorem nvReadoutMeasurement_uniform_radixTwo_eq_quarter_iff {φ : ℝ} {g : Fin 2 → ℝ}
    (hφ : φ ∈ Set.Ico (0 : ℝ) 2) (hg₀ : g 0 = 0 ∨ g 0 = 1) (hg₁ : g 1 = 0 ∨ g 1 = 1) :
    qubitContinuousEMSE (fun _ ↦ 1 / 2) (nvReadoutMeasurement φ) g = 1 / 4 ↔
      (φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0) := by
  rw [qubitContinuousEMSE_nvReadoutMeasurement_eq, ← qubitContinuousEMSE_phiMeasurement_eq]
  exact phiMeasurement_uniform_radixTwo_eq_quarter_iff hφ hg₀ hg₁

/-- General finite-outcome POVM radix-2 rigidity under the uniform prior on `[0, 2)`: for any
`M : QuantumMeasurement ι H`, `V : Qubit →ₗᵢ[ℂ] H`, and radix-2 estimator `g : ι → ℝ`
(`∀ x, g x = 0 ∨ g x = 1`), `krausContinuousEMSE (fun _ ↦ 1 / 2) M V g = 1 / 4` holds if and only
if every active outcome (`krausPhaseCenter (M.op x) V ≠ 0`) has maximal visibility
`krausPhaseRadius (M.op x) V = krausPhaseCenter (M.op x) V` and $X$-basis phase shift
`modTwoPhase (krausPhaseShift (M.op x) V) = g x ∈ {0, 1}`. -/
theorem krausUniformEMSE_radixTwo_eq_quarter_iff {ι H : Type*} [Finite ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) {g : ι → ℝ}
    (hg : ∀ x : ι, g x = 0 ∨ g x = 1) :
    krausContinuousEMSE (fun _ ↦ 1 / 2) M V g = 1 / 4 ↔
      ∀ x : ι, krausPhaseCenter (M.op x) V ≠ 0 →
        krausPhaseRadius (M.op x) V = krausPhaseCenter (M.op x) V ∧
          modTwoPhase (krausPhaseShift (M.op x) V) = g x := by
  cases nonempty_fintype ι
  let c : ι → ℝ := fun x ↦ krausPhaseCenter (M.op x) V
  let r : ι → ℝ := fun x ↦ krausPhaseRadius (M.op x) V
  let φ : ι → ℝ := fun x ↦ krausPhaseShift (M.op x) V
  have heval : krausContinuousEMSE (fun _ ↦ 1 / 2) M V g =
      ∑ x : ι, (c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x))) := by
    rw [krausContinuousEMSE_def]
    have hfn : (fun θ ↦ (1 / 2 : ℝ) * ∑' x : ι,
        bornProb (M.op x) (V (phaseState θ)) * antipodalDist θ (g x) ^ 2) =
        fun θ ↦ ∑ x : ι, (1 / 2 : ℝ) * krausLossIntegrand (c x) (r x) (φ x) (g x) θ := by
      ext θ; rw [tsum_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [bornProb_comp_phaseState_eq, ← krausLossIntegrand_eq_antipodalDist_sq]
    have hint : ∀ x ∈ (Finset.univ : Finset ι), IntervalIntegrable
        (fun θ ↦ (1 / 2 : ℝ) * krausLossIntegrand (c x) (r x) (φ x) (g x) θ) volume 0 2 :=
      fun x _ ↦
        (by simp only [krausLossIntegrand_def]; fun_prop : Continuous _).intervalIntegrable 0 2
    rw [hfn, (intervalIntegral_finset_sum' Finset.univ hint).2]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, uniform_krausLoss_integral]
  have hquarter : (1 / 4 : ℝ) = ∑ x : ι, c x / 4 := by
    have h1 := sum_krausPhaseCenter_eq_one M V
    change ∑ x : ι, c x = 1 at h1
    rw [← Finset.sum_div, h1]
  have hterm_ge : ∀ x : ι,
      0 ≤ (c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x))) - c x / 4 :=
    fun x ↦ by
      have hr0 : 0 ≤ r x := krausPhaseRadius_nonneg (M.op x) V
      have hrc : r x ≤ c x := krausPhaseRadius_le_center (M.op x) V
      have hcos : Real.cos (Real.pi * (g x - φ x)) ≤ 1 := Real.cos_le_one _
      nlinarith
  rw [heval]
  constructor
  · intro heq
    have hdiff_zero : ∑ x : ι,
        ((c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x))) - c x / 4) = 0 := by
      rw [Finset.sum_sub_distrib, heq, hquarter, sub_self]
    intro x hx_ne
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_ge y).mp hdiff_zero x
      (Finset.mem_univ x)
    have hc_pos : 0 < c x := lt_of_le_of_ne (krausPhaseCenter_nonneg (M.op x) V) hx_ne.symm
    have hr0 : 0 ≤ r x := krausPhaseRadius_nonneg (M.op x) V
    have hrc : r x ≤ c x := krausPhaseRadius_le_center (M.op x) V
    have hcos_le : Real.cos (Real.pi * (g x - φ x)) ≤ 1 := Real.cos_le_one _
    have hr_mul : r x * (1 - Real.cos (Real.pi * (g x - φ x))) ≥ 0 :=
      mul_nonneg hr0 (by linarith)
    have hr_eq : r x = c x := by nlinarith
    have hcos_eq : Real.cos (Real.pi * (g x - φ x)) = 1 := by nlinarith
    have hcos_mod : Real.cos (Real.pi * (g x - modTwoPhase (φ x))) = 1 := by
      rw [← Real.cos_neg, show -(Real.pi * (g x - modTwoPhase (φ x))) =
        Real.pi * (modTwoPhase (φ x) - g x) by ring, cos_modTwoPhase_sub,
        ← Real.cos_neg, show -(Real.pi * (φ x - g x)) = Real.pi * (g x - φ x) by ring, hcos_eq]
    have hφ_mem := modTwoPhase_mem_Ico (φ x)
    have hg01 : 0 ≤ g x ∧ g x ≤ 1 := by
      rcases hg x with h0 | h1 <;> [rw [h0]; rw [h1]] <;> constructor <;> norm_num
    rcases mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
      (by nlinarith [hφ_mem.2, hg01.1, Real.pi_pos])
      (by nlinarith [hφ_mem.1, hg01.2, Real.pi_pos])).mp hcos_mod) with hpi | hsub
    · exact absurd hpi Real.pi_ne_zero
    · exact ⟨hr_eq, by linarith⟩
  · intro hall
    rw [hquarter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hc0 : c x = 0
    · have hr0 : r x = 0 :=
        le_antisymm ((krausPhaseRadius_le_center (M.op x) V).trans_eq hc0)
          (krausPhaseRadius_nonneg (M.op x) V)
      change c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x)) = c x / 4
      rw [hc0, hr0]; ring
    · rcases hall x hc0 with ⟨hr_eq, hmod_eq⟩
      change r x = c x at hr_eq
      have hcos_one : Real.cos (Real.pi * (g x - φ x)) = 1 := by
        rw [← Real.cos_neg, show -(Real.pi * (g x - φ x)) = Real.pi * (φ x - g x) by ring,
          ← cos_modTwoPhase_sub, hmod_eq, sub_self, mul_zero, Real.cos_zero]
      rw [hr_eq, hcos_one]; ring

/-! ### 2. Theorem 2 Part (3): Antipodal Finite Phase Sets, $N = 2$ Sharpness, and $\Theta_6$ -/

/-- For a nonempty finite subset `S ⊆ [0, 2)`, the uniform distribution `fun _ ↦ (S.card : ℝ)⁻¹`
is a discrete antipodal prior if and only if `S` is closed under `phaseAntipode`. -/
theorem isDiscreteAntipodalPrior_uniform_finset_iff {S : Finset ℝ}
    (h_ico : ∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2) (hne : S.Nonempty) :
    IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹) ↔ ∀ θ ∈ S, phaseAntipode θ ∈ S := by
  rw [isDiscreteAntipodalPrior_iff]
  constructor
  · exact fun h ↦ h.2.1
  · intro h_closed
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hne
    refine ⟨h_ico, h_closed, fun _ _ ↦ by positivity, ?_, fun _ _ ↦ rfl⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')]

/-- For any nonempty finite subset `S ⊆ [0, 2)` closed under `phaseAntipode`, the uniform
distribution `fun _ ↦ (S.card : ℝ)⁻¹` is a discrete antipodal prior. -/
theorem isDiscreteAntipodalPrior_uniform_finset {S : Finset ℝ}
    (h_ico : ∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2)
    (h_closed : ∀ θ ∈ S, phaseAntipode θ ∈ S) (hne : S.Nonempty) :
    IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹) :=
  (isDiscreteAntipodalPrior_uniform_finset_iff h_ico hne).mpr h_closed

/-- Sharpness of `2 < S.card` in Theorem 2 Part (3): no 2-point finite set `S` closed under
`phaseAntipode` can have a vanishing second harmonic `∑ θ ∈ S, exp(2πi θ) = 0`. -/
theorem two_point_antipodal_secondHarmonic_ne_zero {S : Finset ℝ}
    (h_closed : ∀ θ ∈ S, phaseAntipode θ ∈ S) (hcard : S.card = 2) :
    ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) ≠ 0 := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨θ₀, hθ₀⟩
  have hpair_sub : ({θ₀, phaseAntipode θ₀} : Finset ℝ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hθ₀
    · exact h_closed θ₀ hθ₀
  have hpair_card : ({θ₀, phaseAntipode θ₀} : Finset ℝ).card = 2 :=
    Finset.card_pair (phaseAntipode_ne_self θ₀).symm
  have hS_eq : S = {θ₀, phaseAntipode θ₀} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
  rw [hS_eq, Finset.sum_pair (phaseAntipode_ne_self θ₀).symm]
  have hexp_eq : Complex.exp (2 * Complex.I * ↑Real.pi * ↑(phaseAntipode θ₀)) =
      Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ₀) := by
    rw [phaseAntipode_def]; split_ifs with hlt
    · rw [show 2 * Complex.I * ↑Real.pi * ↑(θ₀ + 1) =
          2 * Complex.I * ↑Real.pi * ↑θ₀ + 2 * ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rw [show 2 * Complex.I * ↑Real.pi * ↑θ₀ =
          2 * Complex.I * ↑Real.pi * ↑(θ₀ - 1) + 2 * ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp_eq, ← two_mul]
  exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)

/-- Any finite support `S` of a discrete antipodal prior `(S, π)` with vanishing second harmonic
`∑ θ ∈ S, exp(2πi θ) = 0` automatically has even cardinality strictly greater than `2`. -/
theorem even_and_two_lt_card_of_antipodal_secondHarmonic {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π)
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0) :
    Even S.card ∧ 2 < S.card := by
  have heven : Even S.card := hπ.even_card
  rcases (isDiscreteAntipodalPrior_iff S π).mp hπ with ⟨_, h_closed, _, h_sum, _⟩
  have h0 : S.card ≠ 0 := fun hc ↦ by
    rw [Finset.card_eq_zero.mp hc, Finset.sum_empty] at h_sum
    norm_num at h_sum
  have h2 : S.card ≠ 2 := fun hc ↦
    two_point_antipodal_secondHarmonic_ne_zero h_closed hc h_harm2
  rcases heven with ⟨m, hm⟩
  exact ⟨⟨m, hm⟩, by omega⟩

/-- Sharpness witness at `N = 2`: on any 2-point antipodal pair `{θ₀, phaseAntipode θ₀}`,
`phiMeasurement θ₀` with `optPhaseEstimator θ₀` achieves zero expected mean squared error
(`0 < 1 / 4`). -/
theorem two_point_antipodal_zero_emse [DecidableEq ℝ] (θ₀ : ℝ) :
    qubitDiscreteEMSE ({θ₀, phaseAntipode θ₀} : Finset ℝ) (fun _ ↦ 1 / 2)
      (phiMeasurement θ₀) (optPhaseEstimator θ₀) = 0 := by
  have hne : θ₀ ≠ phaseAntipode θ₀ := (phaseAntipode_ne_self θ₀).symm
  rw [qubitDiscreteEMSE_phiMeasurement_eq, discreteQuantumEMSE_def, Finset.sum_pair hne,
    sum_genMeasProb_mul_antipodalDist_sq, sum_genMeasProb_mul_antipodalDist_sq,
    phaseLossIntegrand_half_optPhaseEstimator_eq, phaseLossIntegrand_half_optPhaseEstimator_eq,
    sub_self, Real.cos_zero]
  have hcos_anti : Real.cos (2 * Real.pi * phaseAntipode θ₀ - 2 * Real.pi * θ₀) = 1 := by
    rw [phaseAntipode_def]; split_ifs with hlt
    · rw [show 2 * Real.pi * (θ₀ + 1) - 2 * Real.pi * θ₀ = 2 * Real.pi by ring, Real.cos_two_pi]
    · rw [show 2 * Real.pi * (θ₀ - 1) - 2 * Real.pi * θ₀ = -(2 * Real.pi) by ring,
        Real.cos_neg, Real.cos_two_pi]
  rw [hcos_anti]
  ring

private theorem sum_cos_sin_two_pi_of_exp_eq_zero {S : Finset ℝ}
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0) :
    (∑ θ ∈ S, (S.card : ℝ)⁻¹ * Real.cos (2 * Real.pi * θ) = 0) ∧
      (∑ θ ∈ S, (S.card : ℝ)⁻¹ * Real.sin (2 * Real.pi * θ) = 0) := by
  have hrew : (∑ θ ∈ S, Complex.exp (↑(2 * Real.pi * θ) * Complex.I)) = 0 := by
    rw [← h_harm2]
    exact Finset.sum_congr rfl fun θ _ ↦ by congr 1; push_cast; ring
  have hre : ∑ θ ∈ S, Real.cos (2 * Real.pi * θ) = 0 := by
    simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using
      congrArg Complex.re hrew
  have him : ∑ θ ∈ S, Real.sin (2 * Real.pi * θ) = 0 := by
    simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using
      congrArg Complex.im hrew
  exact ⟨by rw [← Finset.mul_sum, hre, mul_zero], by rw [← Finset.mul_sum, him, mul_zero]⟩

/-- **Theorem 2 Part (3) universal lower bound (general POVM & randomized estimator)**: under the
uniform discrete antipodal prior `(S.card : ℝ)⁻¹` on any finite phase set `S` with
`∑ θ ∈ S, exp(2πi θ) = 0`, no quantum measurement `M : QuantumMeasurement ι H` along
`V : Qubit →ₗᵢ[ℂ] H` and no randomized estimator `K : ι → Measure ℝ` achieves expected mean squared
antipodal error strictly less than `1 / 4`. -/
theorem quarter_le_krausDiscreteRandEMSE_of_secondHarmonic {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H)
    (K : ι → Measure ℝ) [∀ x, IsProbabilityMeasure (K x)] :
    (1 / 4 : ℝ) ≤ krausDiscreteRandEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) M V K := by
  have h := krausDiscreteRandEMSE_ge_secondHarmonic hπ M V K
  rcases sum_cos_sin_two_pi_of_exp_eq_zero h_harm2 with ⟨hc, hs⟩
  rw [hc, hs] at h
  norm_num at h
  exact h

/-- **Theorem 2 Part (3) universal lower bound (direct qubit POVM & deterministic estimator)**:
under the uniform discrete antipodal prior `(S.card : ℝ)⁻¹` on any finite phase set `S` with
`∑ θ ∈ S, exp(2πi θ) = 0`, for any `M : QuantumMeasurement ι Qubit` and `g : ι → ℝ`, the expected
mean squared antipodal error is at least `1 / 4`. -/
theorem quarter_le_qubitDiscreteEMSE_of_secondHarmonic {ι : Type*} {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    (1 / 4 : ℝ) ≤ qubitDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) M g := by
  rw [qubitDiscreteEMSE_eq_kraus, krausDiscreteEMSE_eq_rand]
  exact quarter_le_krausDiscreteRandEMSE_of_secondHarmonic hπ h_harm2
    M LinearIsometry.id (fun x ↦ Measure.dirac (g x))

/-- Closed-form evaluation of `discreteQuantumEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) Φ φ g` under the
uniform discrete antipodal prior on `S` with vanishing second harmonic. -/
theorem discreteQuantumEMSE_uniform_eq_of_secondHarmonic {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    discreteQuantumEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) Φ φ g =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g 1 - φ)) - Real.cos (Real.pi * (g 0 - φ))) := by
  rcases (isDiscreteAntipodalPrior_iff S _).mp hπ with ⟨h_ico, h_closed, _, hsum1, h_symm⟩
  rcases sum_cos_sin_two_pi_of_exp_eq_zero h_harm2 with ⟨hc, hs⟩
  rw [discreteQuantumEMSE_def]
  have hsplit : ∑ θ ∈ S, (S.card : ℝ)⁻¹ *
      (∑ x : Fin 2, genMeasProb Φ φ θ x * antipodalDist θ (g x) ^ 2) =
      (∑ θ ∈ S, (S.card : ℝ)⁻¹ * krausLossIntegrand (1 / 2) (-Φ) φ (g 1) θ) +
        (∑ θ ∈ S, (S.card : ℝ)⁻¹ * krausLossIntegrand (1 / 2) Φ φ (g 0) θ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ ↦ by
      rw [sum_genMeasProb_mul_antipodalDist_sq, phaseLossIntegrand_eq_add_krausLossIntegrand,
        mul_add]
  rw [hsplit,
    antipodal_sum_krausLossIntegrand h_ico h_closed h_symm,
    antipodal_sum_krausLossIntegrand h_ico h_closed h_symm,
    hsum1, hc, hs]
  ring

/-- **Theorem 2 Part (3) achievability**: under the uniform discrete antipodal prior on `S` with
`∑ θ ∈ S, exp(2πi θ) = 0`, `phiMeasurement φ` and `optPhaseEstimator φ` achieve expected mean
squared error `1 / 4` for every readout phase `φ : ℝ`. -/
theorem phiMeasurement_discrete_optPhaseEstimator_eq_quarter {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0) (φ : ℝ) :
    qubitDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) (phiMeasurement φ) (optPhaseEstimator φ) =
      1 / 4 := by
  rw [qubitDiscreteEMSE_phiMeasurement_eq,
    discreteQuantumEMSE_uniform_eq_of_secondHarmonic hπ h_harm2]
  exact phaseLossFormula_optPhaseEstimator φ

/-- **Theorem 2 Part (3) achievability for the NV readout measurement**: under the uniform discrete
antipodal prior on `S` with `∑ θ ∈ S, exp(2πi θ) = 0`, `nvReadoutMeasurement φ` and
`optPhaseEstimator φ` achieve expected mean squared error `1 / 4` for every readout phase
`φ : ℝ`. -/
theorem nvReadoutMeasurement_discrete_optPhaseEstimator_eq_quarter {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Real.pi * Complex.I * θ) = 0) (φ : ℝ) :
    qubitDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) (nvReadoutMeasurement φ)
      (optPhaseEstimator φ) = 1 / 4 := by
  have h_harm2' : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0 := by
    rw [← h_harm2]
    exact Finset.sum_congr rfl fun θ _ ↦ by congr 1; ring
  rw [qubitDiscreteEMSE_nvReadoutMeasurement_eq,
    discreteQuantumEMSE_uniform_eq_of_secondHarmonic hπ h_harm2']
  exact phaseLossFormula_optPhaseEstimator φ

/-- **Theorem 2 Part (3) radix-2 uniqueness**: under the uniform discrete antipodal prior on `S`
with `∑ θ ∈ S, exp(2πi θ) = 0`, for `φ ∈ [0, 2)` and radix-2 estimates `g 0, g 1 ∈ {0, 1}`,
`phiMeasurement φ` achieves `1 / 4` iff `(φ = 0 ∧ g 0 = 0 ∧ g 1 = 1)` or
`(φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)`. -/
theorem phiMeasurement_discrete_radixTwo_eq_quarter_iff {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    {φ : ℝ} {g : Fin 2 → ℝ} (hφ : φ ∈ Set.Ico (0 : ℝ) 2)
    (hg₀ : g 0 = 0 ∨ g 0 = 1) (hg₁ : g 1 = 0 ∨ g 1 = 1) :
    qubitDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) (phiMeasurement φ) g = 1 / 4 ↔
      (φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0) := by
  rw [qubitDiscreteEMSE_phiMeasurement_eq,
    discreteQuantumEMSE_uniform_eq_of_secondHarmonic hπ h_harm2,
    phaseLossFormula_radixTwo_eq_quarter_iff ⟨by norm_num, le_rfl⟩ hφ hg₀ hg₁]
  simp

/-- **Theorem 2 Part (3) radix-2 uniqueness for the NV readout measurement**: under the uniform
discrete antipodal prior on `S` with `∑ θ ∈ S, exp(2πi θ) = 0`, for `φ ∈ [0, 2)` and radix-2
estimates `g 0, g 1 ∈ {0, 1}`, `nvReadoutMeasurement φ` achieves `1 / 4` iff
`(φ = 0 ∧ g 0 = 0 ∧ g 1 = 1)` or `(φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)`. -/
theorem nvReadoutMeasurement_discrete_radixTwo_eq_quarter_iff {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    {φ : ℝ} {g : Fin 2 → ℝ} (hφ : φ ∈ Set.Ico (0 : ℝ) 2)
    (hg₀ : g 0 = 0 ∨ g 0 = 1) (hg₁ : g 1 = 0 ∨ g 1 = 1) :
    qubitDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) (nvReadoutMeasurement φ) g = 1 / 4 ↔
      (φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0) := by
  rw [qubitDiscreteEMSE_nvReadoutMeasurement_eq, ← qubitDiscreteEMSE_phiMeasurement_eq]
  exact phiMeasurement_discrete_radixTwo_eq_quarter_iff hπ h_harm2 hφ hg₀ hg₁

/-- General finite-outcome POVM radix-2 rigidity for Theorem 2 Part (3): under the uniform discrete
antipodal prior `(S.card : ℝ)⁻¹` on `S` with `∑ θ ∈ S, exp(2πi θ) = 0`, for any
`M : QuantumMeasurement ι H`, `V : Qubit →ₗᵢ[ℂ] H`, and radix-2 estimator `g : ι → ℝ`
(`∀ x, g x = 0 ∨ g x = 1`), `krausDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) M V g = 1 / 4` holds if
and only if every active outcome (`krausPhaseCenter (M.op x) V ≠ 0`) has maximal visibility
`krausPhaseRadius (M.op x) V = krausPhaseCenter (M.op x) V` and $X$-basis phase shift
`modTwoPhase (krausPhaseShift (M.op x) V) = g x ∈ {0, 1}`. -/
theorem krausDiscreteEMSE_radixTwo_eq_quarter_iff {ι H : Type*} [Finite ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) {g : ι → ℝ}
    (hg : ∀ x : ι, g x = 0 ∨ g x = 1) :
    krausDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) M V g = 1 / 4 ↔
      ∀ x : ι, krausPhaseCenter (M.op x) V ≠ 0 →
        krausPhaseRadius (M.op x) V = krausPhaseCenter (M.op x) V ∧
          modTwoPhase (krausPhaseShift (M.op x) V) = g x := by
  cases nonempty_fintype ι
  rcases (isDiscreteAntipodalPrior_iff S _).mp hπ with ⟨h_ico, h_closed, _, hsum1, h_symm⟩
  rcases sum_cos_sin_two_pi_of_exp_eq_zero h_harm2 with ⟨hc, hs⟩
  let c : ι → ℝ := fun x ↦ krausPhaseCenter (M.op x) V
  let r : ι → ℝ := fun x ↦ krausPhaseRadius (M.op x) V
  let φ : ι → ℝ := fun x ↦ krausPhaseShift (M.op x) V
  have heval : krausDiscreteEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) M V g =
      ∑ x : ι, (c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x))) := by
    rw [krausDiscreteEMSE_def]
    have hrew : ∑ θ ∈ S, (S.card : ℝ)⁻¹ * ∑' x : ι,
        bornProb (M.op x) (V (phaseState θ)) * antipodalDist θ (g x) ^ 2 =
        ∑ θ ∈ S, ∑ x : ι, (S.card : ℝ)⁻¹ * krausLossIntegrand (c x) (r x) (φ x) (g x) θ := by
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [tsum_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [bornProb_comp_phaseState_eq, ← krausLossIntegrand_eq_antipodalDist_sq]
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [antipodal_sum_krausLossIntegrand h_ico h_closed h_symm, hsum1, hc, hs]
    ring
  have hquarter : (1 / 4 : ℝ) = ∑ x : ι, c x / 4 := by
    have h1 := sum_krausPhaseCenter_eq_one M V
    change ∑ x : ι, c x = 1 at h1
    rw [← Finset.sum_div, h1]
  have hterm_ge : ∀ x : ι,
      0 ≤ (c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x))) - c x / 4 :=
    fun x ↦ by
      have hr0 : 0 ≤ r x := krausPhaseRadius_nonneg (M.op x) V
      have hrc : r x ≤ c x := krausPhaseRadius_le_center (M.op x) V
      have hcos : Real.cos (Real.pi * (g x - φ x)) ≤ 1 := Real.cos_le_one _
      nlinarith
  rw [heval]
  constructor
  · intro heq
    have hdiff_zero : ∑ x : ι,
        ((c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x))) - c x / 4) = 0 := by
      rw [Finset.sum_sub_distrib, heq, hquarter, sub_self]
    intro x hx_ne
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_ge y).mp hdiff_zero x
      (Finset.mem_univ x)
    have hc_pos : 0 < c x := lt_of_le_of_ne (krausPhaseCenter_nonneg (M.op x) V) hx_ne.symm
    have hr0 : 0 ≤ r x := krausPhaseRadius_nonneg (M.op x) V
    have hrc : r x ≤ c x := krausPhaseRadius_le_center (M.op x) V
    have hcos_le : Real.cos (Real.pi * (g x - φ x)) ≤ 1 := Real.cos_le_one _
    have hr_mul : r x * (1 - Real.cos (Real.pi * (g x - φ x))) ≥ 0 :=
      mul_nonneg hr0 (by linarith)
    have hr_eq : r x = c x := by nlinarith
    have hcos_eq : Real.cos (Real.pi * (g x - φ x)) = 1 := by nlinarith
    have hcos_mod : Real.cos (Real.pi * (g x - modTwoPhase (φ x))) = 1 := by
      rw [← Real.cos_neg, show -(Real.pi * (g x - modTwoPhase (φ x))) =
        Real.pi * (modTwoPhase (φ x) - g x) by ring, cos_modTwoPhase_sub,
        ← Real.cos_neg, show -(Real.pi * (φ x - g x)) = Real.pi * (g x - φ x) by ring, hcos_eq]
    have hφ_mem := modTwoPhase_mem_Ico (φ x)
    have hg01 : 0 ≤ g x ∧ g x ≤ 1 := by
      rcases hg x with h0 | h1 <;> [rw [h0]; rw [h1]] <;> constructor <;> norm_num
    rcases mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
      (by nlinarith [hφ_mem.2, hg01.1, Real.pi_pos])
      (by nlinarith [hφ_mem.1, hg01.2, Real.pi_pos])).mp hcos_mod) with hpi | hsub
    · exact absurd hpi Real.pi_ne_zero
    · exact ⟨hr_eq, by linarith⟩
  · intro hall
    rw [hquarter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hc0 : c x = 0
    · have hr0 : r x = 0 :=
        le_antisymm ((krausPhaseRadius_le_center (M.op x) V).trans_eq hc0)
          (krausPhaseRadius_nonneg (M.op x) V)
      change c x / 2 - (r x / 4) * Real.cos (Real.pi * (g x - φ x)) = c x / 4
      rw [hc0, hr0]; ring
    · rcases hall x hc0 with ⟨hr_eq, hmod_eq⟩
      change r x = c x at hr_eq
      have hcos_one : Real.cos (Real.pi * (g x - φ x)) = 1 := by
        rw [← Real.cos_neg, show -(Real.pi * (g x - φ x)) = Real.pi * (φ x - g x) by ring,
          ← cos_modTwoPhase_sub, hmod_eq, sub_self, mul_zero, Real.cos_zero]
      rw [hr_eq, hcos_one]; ring

/-- The uniform prior `1 / 6` on the 6-phase experimental set `thetaSixFinset` (`Θ_6`) is a
genuine `IsDiscreteAntipodalPrior`. -/
theorem isDiscreteAntipodalPrior_thetaSixFinset :
    IsDiscreteAntipodalPrior thetaSixFinset (fun _ ↦ (thetaSixFinset.card : ℝ)⁻¹) :=
  isDiscreteAntipodalPrior_uniform_finset thetaSixFinset_mem_Ico thetaSixFinset_phaseAntipode_mem
    (Finset.card_pos.mp (by rw [card_thetaSixFinset]; decide))

/-- Joint intended-domain non-vacuity and universal `1 / 4` lower bound on the 6-phase experimental
set `Θ_6` (`thetaSixFinset`) over all qubit quantum measurements `M : QuantumMeasurement ι Qubit`
and estimators `g : ι → ℝ`. -/
theorem quarter_le_qubitDiscreteEMSE_thetaSixFinset {ι : Type*}
    (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    (1 / 4 : ℝ) ≤ qubitDiscreteEMSE thetaSixFinset (fun _ ↦ (1 / 6 : ℝ)) M g := by
  have h := quarter_le_qubitDiscreteEMSE_of_secondHarmonic
    isDiscreteAntipodalPrior_thetaSixFinset sum_exp_two_pi_thetaSixFinset M g
  simpa [card_thetaSixFinset, one_div] using h

/-- Achievability of `1 / 4` on `thetaSixFinset` (`Θ_6`) by `phiMeasurement φ` and
`optPhaseEstimator φ`. -/
theorem phiMeasurement_thetaSixFinset_opt_eq_quarter (φ : ℝ) :
    qubitDiscreteEMSE thetaSixFinset (fun _ ↦ (1 / 6 : ℝ))
      (phiMeasurement φ) (optPhaseEstimator φ) = 1 / 4 := by
  have h := phiMeasurement_discrete_optPhaseEstimator_eq_quarter
    isDiscreteAntipodalPrior_thetaSixFinset sum_exp_two_pi_thetaSixFinset φ
  simpa [card_thetaSixFinset, one_div] using h

/-- Experimental $X$-basis radix-2 strategy (`φ = 0`, `g x = x`) on `thetaSixFinset` (`Θ_6`, Fig. 3
purple curve) achieves `1 / 4 < 1 / 2`. -/
theorem phiMeasurement_thetaSixFinset_radixTwo_zero_eq_quarter :
    qubitDiscreteEMSE thetaSixFinset (fun _ ↦ (1 / 6 : ℝ))
      (phiMeasurement 0) (fun x : Fin 2 ↦ (x.val : ℝ)) = 1 / 4 := by
  have hiff := phiMeasurement_discrete_radixTwo_eq_quarter_iff
    isDiscreteAntipodalPrior_thetaSixFinset sum_exp_two_pi_thetaSixFinset
    (φ := 0) (g := fun x : Fin 2 ↦ (x.val : ℝ))
    ⟨le_rfl, by norm_num⟩ (Or.inl (by simp)) (Or.inr (by simp))
  have h14 := hiff.mpr (Or.inl ⟨rfl, by simp, by simp⟩)
  simpa [card_thetaSixFinset, one_div] using h14

/-! ### 3. Indexed Phase Grids (`Fin N → ℝ`), Odd-$N$ Remark, and Sequential $n$-Round ECR -/

/-- Closed-form evaluation of `gridQuantumEMSE θ Φ φ g` for any balanced `N`-point phase family. -/
theorem gridQuantumEMSE_eq {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ) (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    gridQuantumEMSE θ Φ φ g =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g 1 - φ)) - Real.cos (Real.pi * (g 0 - φ))) := by
  rw [gridQuantumEMSE_def]
  have hcongr :
      (∑ k : Fin N, (∑ x : Fin 2, genMeasProb Φ φ (θ k) x * antipodalDist (θ k) (g x) ^ 2)) =
        ∑ k : Fin N, phaseLossIntegrand Φ φ (g 0) (g 1) (θ k) :=
    Finset.sum_congr rfl fun k _ ↦ sum_genMeasProb_mul_antipodalDist_sq Φ φ (θ k) g
  rw [hcongr, discrete_phaseLoss_average hN h1 h2]

/-- Universal lower bound `1 / 4` on `gridQuantumEMSE θ Φ φ g` for balanced `N`-point families. -/
theorem quarter_le_gridQuantumEMSE {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ)
    {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2)) (φ : ℝ) (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤ gridQuantumEMSE θ Φ φ g := by
  rw [gridQuantumEMSE_eq hN h1 h2]
  exact quarter_le_phaseLossFormula hΦ φ (g 0) (g 1)

/-- Lower bound `1 / 4` for any unit qubit measurement vector `ψ : Qubit` on a balanced `N`-point
phase family. -/
theorem quarter_le_unit_qubit_grid_emse {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ)
    {ψ : Qubit} (hψ : IsQuantumState ψ) (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤
      ((N : ℝ)⁻¹) *
        ∑ k : Fin N,
          (‖⟪ψ, phaseState (θ k)⟫_ℂ‖ ^ 2 * antipodalDist (θ k) (g 0) ^ 2 +
            (1 - ‖⟪ψ, phaseState (θ k)⟫_ℂ‖ ^ 2) * antipodalDist (θ k) (g 1) ^ 2) := by
  rcases exists_genMeasProb_of_unit_qubit ψ hψ.norm_eq_one with ⟨Φ, φ, hΦ0, hΦ1, hprob⟩
  have h_eq :
      ((N : ℝ)⁻¹) *
          (∑ k : Fin N,
            (‖⟪ψ, phaseState (θ k)⟫_ℂ‖ ^ 2 * antipodalDist (θ k) (g 0) ^ 2 +
              (1 - ‖⟪ψ, phaseState (θ k)⟫_ℂ‖ ^ 2) * antipodalDist (θ k) (g 1) ^ 2)) =
        gridQuantumEMSE θ Φ φ g := by
    rw [gridQuantumEMSE_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.sum_univ_two, (hprob (θ k)).2, (hprob (θ k)).1]
  rw [h_eq]
  exact quarter_le_gridQuantumEMSE hN h1 h2 ⟨hΦ0, hΦ1⟩ φ g

theorem gridQuantumEMSE_optPhaseEstimator {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ) (φ : ℝ) :
    gridQuantumEMSE θ (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 := by
  rw [gridQuantumEMSE_eq hN h1 h2]
  exact phaseLossFormula_optPhaseEstimator φ

theorem gridQuantumEMSE_radixTwo_eq_quarter_iff {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ)
    {Φ φ : ℝ} {g : Fin 2 → ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hφ : φ ∈ Set.Ico (0 : ℝ) 2) (hg₀ : g 0 = 0 ∨ g 0 = 1) (hg₁ : g 1 = 0 ∨ g 1 = 1) :
    gridQuantumEMSE θ Φ φ g = 1 / 4 ↔
      Φ = 1 / 2 ∧ ((φ = 0 ∧ g 0 = 0 ∧ g 1 = 1) ∨ (φ = 1 ∧ g 0 = 1 ∧ g 1 = 0)) := by
  rw [gridQuantumEMSE_eq hN h1 h2]
  exact phaseLossFormula_radixTwo_eq_quarter_iff hΦ hφ hg₀ hg₁

theorem gridQuantumEMSE_regularPhaseGrid_eq {M : ℕ} (hM : 1 < M) (ε Φ φ : ℝ)
    (g : Fin 2 → ℝ) :
    gridQuantumEMSE (regularPhaseGrid (2 * M) ε) Φ φ g =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g 1 - φ)) - Real.cos (Real.pi * (g 0 - φ))) :=
  gridQuantumEMSE_eq (by omega)
    (isFirstHarmonicBalanced_regularPhaseGrid (by omega) ε)
    (isSecondHarmonicBalanced_regularPhaseGrid hM ε) Φ φ g

theorem quarter_le_gridQuantumEMSE_regularPhaseGrid {M : ℕ} (hM : 1 < M) (ε : ℝ)
    {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2)) (φ : ℝ) (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤ gridQuantumEMSE (regularPhaseGrid (2 * M) ε) Φ φ g :=
  quarter_le_gridQuantumEMSE (by omega)
    (isFirstHarmonicBalanced_regularPhaseGrid (by omega) ε)
    (isSecondHarmonicBalanced_regularPhaseGrid hM ε) hΦ φ g

theorem gridQuantumEMSE_regularPhaseGrid_optPhaseEstimator {M : ℕ} (hM : 1 < M) (ε φ : ℝ) :
    gridQuantumEMSE (regularPhaseGrid (2 * M) ε) (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 :=
  gridQuantumEMSE_optPhaseEstimator (by omega)
    (isFirstHarmonicBalanced_regularPhaseGrid (by omega) ε)
    (isSecondHarmonicBalanced_regularPhaseGrid hM ε) φ

theorem gridQuantumEMSE_thetaSixGrid_eq (Φ φ : ℝ) (g : Fin 2 → ℝ) :
    gridQuantumEMSE thetaSixGrid Φ φ g =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g 1 - φ)) - Real.cos (Real.pi * (g 0 - φ))) :=
  gridQuantumEMSE_eq (by decide)
    isFirstHarmonicBalanced_thetaSixGrid isSecondHarmonicBalanced_thetaSixGrid Φ φ g

theorem quarter_le_gridQuantumEMSE_thetaSixGrid {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (φ : ℝ) (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤ gridQuantumEMSE thetaSixGrid Φ φ g :=
  quarter_le_gridQuantumEMSE (by decide)
    isFirstHarmonicBalanced_thetaSixGrid isSecondHarmonicBalanced_thetaSixGrid hΦ φ g

theorem gridQuantumEMSE_thetaSixGrid_optPhaseEstimator (φ : ℝ) :
    gridQuantumEMSE thetaSixGrid (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 :=
  gridQuantumEMSE_optPhaseEstimator (by decide)
    isFirstHarmonicBalanced_thetaSixGrid isSecondHarmonicBalanced_thetaSixGrid φ

theorem gridQuantumEMSE_thetaSixGrid_radixTwo_zero :
    gridQuantumEMSE thetaSixGrid (1 / 2) 0 (fun x : Fin 2 ↦ (x.val : ℝ)) = 1 / 4 := by
  rw [gridQuantumEMSE_thetaSixGrid_eq]
  simp only [Fin.val_one, Nat.cast_one, sub_zero, mul_one, Real.cos_pi, Fin.val_zero,
    Nat.cast_zero, mul_zero, Real.cos_zero]
  ring

theorem gridQuantumEMSE_thetaSixGrid_radixTwo_zero_lt_half :
    gridQuantumEMSE thetaSixGrid (1 / 2) 0 (fun x : Fin 2 ↦ (x.val : ℝ)) < 1 / 2 := by
  rw [gridQuantumEMSE_thetaSixGrid_radixTwo_zero]
  norm_num

/-- Universal `1 / 4` lower bound on any regular `N`-point phase grid with `N ≥ 3` (including odd
`N`, such as `N = 3`), where both the first and second harmonics vanish. -/
theorem quarter_le_gridQuantumEMSE_regularPhaseGrid_of_three_le {N : ℕ} (hN : 3 ≤ N) (ε : ℝ)
    {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2)) (φ : ℝ) (g : Fin 2 → ℝ) :
    (1 / 4 : ℝ) ≤ gridQuantumEMSE (regularPhaseGrid N ε) Φ φ g :=
  quarter_le_gridQuantumEMSE (by omega)
    (isFirstHarmonicBalanced_regularPhaseGrid (by omega) ε)
    (isSecondHarmonicBalanced_regularPhaseGrid_of_three_le hN ε) hΦ φ g

/-- Post-proof odd-`N` remark (Appendix line 645): for any `N`-point phase family (`0 < N`,
including odd `N > 2`) with vanishing second harmonic, `optPhaseEstimator φ` under `optMeasProb`
(`Φ = 1 / 2`) achieves expected mean squared error `1 / 4` for every readout phase `φ`. -/
theorem gridQuantumEMSE_optPhaseEstimator_of_secondHarmonic {N : ℕ} (hN : 0 < N)
    {θ : Fin N → ℝ} (h2 : IsSecondHarmonicBalanced θ) (φ : ℝ) :
    gridQuantumEMSE θ (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 := by
  rw [gridQuantumEMSE_def]
  have hcongr :
      (∑ k : Fin N,
          (∑ x : Fin 2,
            genMeasProb (1 / 2) φ (θ k) x *
              antipodalDist (θ k) (optPhaseEstimator φ x) ^ 2)) =
        ∑ k : Fin N, phaseLossIntegrand (1 / 2) φ φ (φ + 1) (θ k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [sum_genMeasProb_mul_antipodalDist_sq, phaseLossIntegrand_optPhaseEstimator_eq]
  rw [hcongr, discrete_phaseLoss_average_half_opt_of_secondHarmonic hN h2 φ]

/-- Counterexample to the odd-`N` post-proof remark (Appendix line 645 of `arXiv:2603.00401v3`):
the 3-phase set `θ = ![0, 1 / 3, 2 / 3] ⊂ [0, 2)` is injective and satisfies vanishing second
harmonic `IsSecondHarmonicBalanced θ` (so `optPhaseEstimator φ` achieves `1 / 4`), yet the
constant (no-measurement) estimator `g ≡ 1 / 3` achieves expected mean squared error `1 / 6 < 1 / 4`
for every `(Φ, φ)`. Thus vanishing second harmonic alone does not enforce the `1 / 4` lower bound
for odd `N > 2`; first-harmonic balance (`IsFirstHarmonicBalanced θ`, as in
`quarter_le_gridQuantumEMSE_regularPhaseGrid_of_three_le`) is necessary. -/
theorem odd_three_phase_const_emse_lt_quarter (Φ φ : ℝ) :
    let θ : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
    (∀ k : Fin 3, θ k ∈ Set.Ico (0 : ℝ) 2) ∧
      Function.Injective θ ∧
      IsSecondHarmonicBalanced θ ∧
      gridQuantumEMSE θ (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 ∧
      gridQuantumEMSE θ Φ φ (fun _ ↦ 1 / 3) = 1 / 6 ∧
      gridQuantumEMSE θ Φ φ (fun _ ↦ 1 / 3) < 1 / 4 := by
  intro θ
  have hico : ∀ k : Fin 3, θ k ∈ Set.Ico (0 : ℝ) 2 := by
    intro k; fin_cases k <;> simp [θ] <;> norm_num
  have hinj : Function.Injective θ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢ <;> norm_num at hij
  have hθ0 : θ 0 = 0 := rfl
  have hθ1 : θ 1 = 1 / 3 := rfl
  have hθ2 : θ 2 = 2 / 3 := rfl
  have h2 : IsSecondHarmonicBalanced θ := by
    rw [isSecondHarmonicBalanced_iff, Fin.sum_univ_three, hθ0, hθ1, hθ2]
    have hre_im : ∀ z : ℂ, z.re = 0 → z.im = 0 → z = 0 := fun z hr hi ↦
      Complex.ext hr hi
    apply hre_im
    · simp only [Complex.add_re]
      have h0 : (Complex.exp (2 * Complex.I * ↑Real.pi * (0 : ℂ))).re = 1 := by simp
      have h1 : (Complex.exp (2 * Complex.I * ↑Real.pi * ↑((1 : ℝ) / 3))).re = -(1 / 2) := by
        rw [show 2 * Complex.I * ↑Real.pi * ↑((1 : ℝ) / 3) =
            ↑(2 * Real.pi / 3) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re,
          show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      have h2' : (Complex.exp (2 * Complex.I * ↑Real.pi * ↑((2 : ℝ) / 3))).re = -(1 / 2) := by
        rw [show 2 * Complex.I * ↑Real.pi * ↑((2 : ℝ) / 3) =
            ↑(4 * Real.pi / 3) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re,
          show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three]
      push_cast at h1 h2' ⊢
      rw [h0, h1, h2']; ring
    · simp only [Complex.add_im]
      have h0 : (Complex.exp (2 * Complex.I * ↑Real.pi * (0 : ℂ))).im = 0 := by simp
      have h1 : (Complex.exp (2 * Complex.I * ↑Real.pi * ↑((1 : ℝ) / 3))).im =
          Real.sqrt 3 / 2 := by
        rw [show 2 * Complex.I * ↑Real.pi * ↑((1 : ℝ) / 3) =
            ↑(2 * Real.pi / 3) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im,
          show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      have h2' : (Complex.exp (2 * Complex.I * ↑Real.pi * ↑((2 : ℝ) / 3))).im =
          -(Real.sqrt 3 / 2) := by
        rw [show 2 * Complex.I * ↑Real.pi * ↑((2 : ℝ) / 3) =
            ↑(4 * Real.pi / 3) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im,
          show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_three]
      push_cast at h1 h2' ⊢
      rw [h0, h1, h2']; ring
  have hopt : gridQuantumEMSE θ (1 / 2) φ (optPhaseEstimator φ) = 1 / 4 :=
    gridQuantumEMSE_optPhaseEstimator_of_secondHarmonic (by decide) h2 φ
  have hconst : gridQuantumEMSE θ Φ φ (fun _ ↦ 1 / 3) = 1 / 6 := by
    rw [gridQuantumEMSE_def, Fin.sum_univ_three, hθ0, hθ1, hθ2]
    have hinner : ∀ t : ℝ, ∑ x : Fin 2, genMeasProb Φ φ t x * antipodalDist t (1 / 3) ^ 2 =
        antipodalDist t (1 / 3) ^ 2 := fun t ↦ by
      rw [Fin.sum_univ_two, ← add_mul, genMeasProb_sum, one_mul]
    rw [hinner, hinner, hinner, antipodalDist_sq, antipodalDist_sq, antipodalDist_sq]
    have hs0 : Real.sin (Real.pi * (0 - 1 / 3) / 2) ^ 2 = 1 / 4 := by
      rw [show Real.pi * (0 - 1 / 3) / 2 = -(Real.pi / 6) by ring, Real.sin_neg, neg_sq,
        Real.sin_pi_div_six]; norm_num
    have hs1 : Real.sin (Real.pi * (1 / 3 - 1 / 3) / 2) ^ 2 = 0 := by simp
    have hs2 : Real.sin (Real.pi * (2 / 3 - 1 / 3) / 2) ^ 2 = 1 / 4 := by
      rw [show Real.pi * (2 / 3 - 1 / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      norm_num
    rw [hs0, hs1, hs2]; norm_num
  exact ⟨hico, hinj, h2, hopt, hconst, by linarith⟩

/-- Deterministic `n`-round sequential ECR lower bound (Discussion line 424): if `θ_seq : Fin n → ℝ`
(`0 < n`) selects each phase in the support `S` of a uniform discrete antipodal prior with
vanishing second harmonic at empirical frequency `(S.card : ℝ)⁻¹`, then for any qubit measurement
`M : QuantumMeasurement ι Qubit` and estimator `g : ι → ℝ`, the `n`-round average quantum expected
mean squared error is at least `1 / 4`. -/
theorem sequential_quarter_le_qubitEMSE {ι : Type*} {n : ℕ} (hn : 0 < n) {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    {θ_seq : Fin n → ℝ} (h_mem : ∀ i : Fin n, θ_seq i ∈ S)
    (h_freq : ∀ θ ∈ S,
      ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) / (n : ℝ) = (S.card : ℝ)⁻¹)
    (M : QuantumMeasurement ι Qubit) (g : ι → ℝ) :
    (1 / 4 : ℝ) ≤
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        ∑' x : ι, bornProb (M.op x) (phaseState (θ_seq i)) * antipodalDist (θ_seq i) (g x) ^ 2 := by
  rw [sequential_selection_average_eq hn h_mem h_freq
    (fun θ ↦ ∑' x : ι, bornProb (M.op x) (phaseState θ) * antipodalDist θ (g x) ^ 2),
    ← qubitDiscreteEMSE_def]
  exact quarter_le_qubitDiscreteEMSE_of_secondHarmonic hπ h_harm2 M g

/-- Deterministic `n`-round sequential ECR achievability (Discussion line 424): under any uniform
empirical-frequency sequence `θ_seq : Fin n → ℝ` on `S`, `phiMeasurement φ` with
`optPhaseEstimator φ` achieves `n`-round average expected mean squared error `1 / 4`. -/
theorem sequential_phiMeasurement_opt_eq_quarter {n : ℕ} (hn : 0 < n) {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    {θ_seq : Fin n → ℝ} (h_mem : ∀ i : Fin n, θ_seq i ∈ S)
    (h_freq : ∀ θ ∈ S,
      ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) / (n : ℝ) = (S.card : ℝ)⁻¹)
    (φ : ℝ) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n,
      (∑' x : Fin 2, bornProb ((phiMeasurement φ).op x) (phaseState (θ_seq i)) *
        antipodalDist (θ_seq i) (optPhaseEstimator φ x) ^ 2) = 1 / 4 := by
  rw [sequential_selection_average_eq hn h_mem h_freq
    (fun θ ↦ ∑' x : Fin 2, bornProb ((phiMeasurement φ).op x) (phaseState θ) *
      antipodalDist θ (optPhaseEstimator φ x) ^ 2),
    ← qubitDiscreteEMSE_def]
  exact phiMeasurement_discrete_optPhaseEstimator_eq_quarter hπ h_harm2 φ

/-- Deterministic `n`-round sequential ECR achievability for the NV readout measurement: under any
uniform empirical-frequency sequence `θ_seq : Fin n → ℝ` on `S`, `nvReadoutMeasurement φ` with
`optPhaseEstimator φ` achieves `n`-round average expected mean squared error `1 / 4`. -/
theorem sequential_nvReadoutMeasurement_opt_eq_quarter {n : ℕ} (hn : 0 < n) {S : Finset ℝ}
    (hπ : IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹))
    (h_harm2 : ∑ θ ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0)
    {θ_seq : Fin n → ℝ} (h_mem : ∀ i : Fin n, θ_seq i ∈ S)
    (h_freq : ∀ θ ∈ S,
      ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) / (n : ℝ) = (S.card : ℝ)⁻¹)
    (φ : ℝ) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n,
      (∑' x : Fin 2, bornProb ((nvReadoutMeasurement φ).op x) (phaseState (θ_seq i)) *
        antipodalDist (θ_seq i) (optPhaseEstimator φ x) ^ 2) = 1 / 4 := by
  have h_harm2' : ∑ θ ∈ S, Complex.exp (2 * Real.pi * Complex.I * θ) = 0 := by
    rw [← h_harm2]
    exact Finset.sum_congr rfl fun θ _ ↦ by congr 1; ring
  rw [sequential_selection_average_eq hn h_mem h_freq
    (fun θ ↦ ∑' x : Fin 2, bornProb ((nvReadoutMeasurement φ).op x) (phaseState θ) *
      antipodalDist θ (optPhaseEstimator φ x) ^ 2),
    ← qubitDiscreteEMSE_def]
  exact nvReadoutMeasurement_discrete_optPhaseEstimator_eq_quarter hπ h_harm2' φ

/-- Non-vacuity witness for deterministic sequential ECR on `Θ_6`: `n = 6`, `S = thetaSixFinset`,
and `θ_seq = thetaSixGrid` satisfy all hypotheses of `sequential_quarter_le_qubitEMSE`, enforce the
universal `1 / 4` lower bound over all qubit quantum measurements and estimators, and achieve
`1 / 4` under the experimental `X`-basis NV readout `nvReadoutMeasurement 0` with radix-2 estimator
`x ↦ (x.val : ℝ)`. -/
theorem sequential_thetaSixGrid_witness.{u} :
    0 < (6 : ℕ) ∧
      IsDiscreteAntipodalPrior thetaSixFinset (fun _ ↦ (thetaSixFinset.card : ℝ)⁻¹) ∧
      (∑ θ ∈ thetaSixFinset, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0) ∧
      (∀ i : Fin 6, thetaSixGrid i ∈ thetaSixFinset) ∧
      (∀ θ ∈ thetaSixFinset,
        ((Finset.univ.filter (fun i : Fin 6 ↦ thetaSixGrid i = θ)).card : ℝ) / (6 : ℝ) =
          (thetaSixFinset.card : ℝ)⁻¹) ∧
      (∀ {ι : Type u} (M : QuantumMeasurement ι Qubit) (g : ι → ℝ),
        (1 / 4 : ℝ) ≤
          ((6 : ℝ)⁻¹) * ∑ i : Fin 6,
            ∑' x : ι,
              bornProb (M.op x) (phaseState (thetaSixGrid i)) *
                antipodalDist (thetaSixGrid i) (g x) ^ 2) ∧
      ((6 : ℝ)⁻¹) * ∑ i : Fin 6,
        ∑' x : Fin 2,
          bornProb ((nvReadoutMeasurement 0).op x) (phaseState (thetaSixGrid i)) *
            antipodalDist (thetaSixGrid i) (x.val : ℝ) ^ 2 = 1 / 4 := by
  have h_mem : ∀ i : Fin 6, thetaSixGrid i ∈ thetaSixFinset := fun i ↦ by
    rw [thetaSixFinset_def]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have h_freq : ∀ θ ∈ thetaSixFinset,
      ((Finset.univ.filter (fun i : Fin 6 ↦ thetaSixGrid i = θ)).card : ℝ) / (6 : ℝ) =
        (thetaSixFinset.card : ℝ)⁻¹ := by
    intro θ hθ
    rw [thetaSixFinset_def] at hθ
    rcases Finset.mem_map.mp hθ with ⟨i, -, hi⟩
    dsimp only [Function.Embedding.coeFn_mk] at hi
    subst hi
    have hcard :
        (Finset.univ.filter (fun j : Fin 6 ↦ thetaSixGrid j = thetaSixGrid i)).card = 1 :=
      Finset.card_eq_one.mpr ⟨i, by
        ext j
        simp [injective_thetaSixGrid.eq_iff]⟩
    rw [hcard, card_thetaSixFinset]
    norm_num
  have h_lb : ∀ {ι : Type u} (M : QuantumMeasurement ι Qubit) (g : ι → ℝ),
      (1 / 4 : ℝ) ≤
        ((6 : ℝ)⁻¹) * ∑ i : Fin 6,
          ∑' x : ι,
            bornProb (M.op x) (phaseState (thetaSixGrid i)) *
              antipodalDist (thetaSixGrid i) (g x) ^ 2 :=
    fun M g ↦
      sequential_quarter_le_qubitEMSE (by decide) isDiscreteAntipodalPrior_thetaSixFinset
        sum_exp_two_pi_thetaSixFinset h_mem h_freq M g
  have h_ach : ((6 : ℝ)⁻¹) * ∑ i : Fin 6,
      ∑' x : Fin 2,
        bornProb ((nvReadoutMeasurement 0).op x) (phaseState (thetaSixGrid i)) *
          antipodalDist (thetaSixGrid i) (x.val : ℝ) ^ 2 = 1 / 4 := by
    have havg := sequential_selection_average_eq (by decide) h_mem h_freq
      (fun θ ↦ ∑' x : Fin 2, bornProb ((nvReadoutMeasurement 0).op x) (phaseState θ) *
        antipodalDist θ (x.val : ℝ) ^ 2)
    push_cast at havg
    rw [havg, ← qubitDiscreteEMSE_def]
    exact (nvReadoutMeasurement_discrete_radixTwo_eq_quarter_iff
      isDiscreteAntipodalPrior_thetaSixFinset sum_exp_two_pi_thetaSixFinset
      (φ := 0) (g := fun x : Fin 2 ↦ (x.val : ℝ))
      ⟨le_rfl, by norm_num⟩ (Or.inl (by simp)) (Or.inr (by simp))).mpr
      (Or.inl ⟨rfl, by simp, by simp⟩)
  exact ⟨by decide, isDiscreteAntipodalPrior_thetaSixFinset, sum_exp_two_pi_thetaSixFinset,
    h_mem, h_freq, h_lb, h_ach⟩

/-! ### 4. Non-Eigenstate Measurement `(M2)` and Antipodal-Closure Sharpness -/

/-- For any readout phase `φ` and signal phase `θ` not antipodally equivalent to `φ` or `φ + 1`,
the equatorial projective measurement `phiMeasurement φ` satisfies the non-eigenstate randomness
condition `(M2)` on `phaseState θ`. -/
theorem isNonEigenstateMeasurement_phiMeasurement_phaseState {φ θ : ℝ}
    (h0 : antipodalDist θ φ ≠ 0) (h1 : antipodalDist θ (φ + 1) ≠ 0) :
    IsNonEigenstateMeasurement (phiMeasurement φ) (phaseState θ) := by
  rw [(isProjectiveMeasurement_phiMeasurement φ).isNonEigenstateMeasurement_iff_bornProb_lt_one
    (isQuantumState_phaseState θ)]
  intro x
  rw [bornProb_phiMeasurement_phaseState]
  fin_cases x
  · rw [Fin.zero_eta, optMeasProb_zero]
    have hsq : Real.cos (Real.pi * (θ - φ) / 2) ^ 2 = 1 - antipodalDist θ φ ^ 2 := by
      rw [antipodalDist_sq]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (θ - φ) / 2)]
    rw [hsq]
    linarith [sq_pos_iff.mpr h0]
  · rw [Fin.mk_one, optMeasProb_one]
    have hcos : antipodalDist θ (φ + 1) ^ 2 = Real.cos (Real.pi * (θ - φ) / 2) ^ 2 := by
      rw [antipodalDist_sq,
        show Real.pi * (θ - (φ + 1)) / 2 = Real.pi * (θ - φ) / 2 - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two, neg_sq]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (θ - φ) / 2), sq_pos_iff.mpr h1]

/-- Under the continuous uniform prior on `[0, 2)`, `phiMeasurement φ` satisfies the non-eigenstate
randomness condition `(M2)` on `phaseState θ` for Lebesgue almost every `θ ∈ [0, 2)` (line 332 of
`arXiv:2603.00401v3`), failing only on the measure-zero pair `{modTwoPhase φ, modTwoPhase (φ + 1)}`.
-/
theorem ae_isNonEigenstateMeasurement_phiMeasurement_phaseState (φ : ℝ) :
    ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)),
      IsNonEigenstateMeasurement (phiMeasurement φ) (phaseState θ) := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ico, MeasureTheory.ae_iff]
  have hsub :
      {θ : ℝ | ¬ (θ ∈ Set.Ico (0 : ℝ) 2 →
          IsNonEigenstateMeasurement (phiMeasurement φ) (phaseState θ))} ⊆
        ({modTwoPhase φ, modTwoPhase (φ + 1)} : Set ℝ) := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq, not_imp] at hθ
    rcases hθ with ⟨hθ_ico, hnot⟩
    have hzero : antipodalDist θ φ = 0 ∨ antipodalDist θ (φ + 1) = 0 := by
      by_contra hne
      push Not at hne
      exact hnot (isNonEigenstateMeasurement_phiMeasurement_phaseState hne.1 hne.2)
    have hmod_eq : ∀ α : ℝ, antipodalDist θ α = 0 → θ = modTwoPhase α := fun α hα ↦ by
      have hsq : antipodalDist θ (modTwoPhase α) ^ 2 = 0 := by
        rw [antipodalDist_sq, sin_sq_modTwoPhase, ← antipodalDist_sq, hα, sq, mul_zero]
      exact (antipodalDist_eq_zero_iff_of_mem_Ico hθ_ico (modTwoPhase_mem_Ico α)).mp
        (sq_eq_zero_iff.mp hsq)
    rcases hzero with h0 | h1
    · exact Or.inl (hmod_eq φ h0)
    · exact Or.inr (hmod_eq (φ + 1) h1)
  exact MeasureTheory.measure_mono_null hsub
    ((Set.toFinite _).measure_zero MeasureTheory.volume)

/-- Sharpness of `IsDiscreteAntipodalPrior` in Theorem 2 Part (3) (`\label{th:CRLB}`--(3)): the
4-phase set `S = {0, 1/4, 1/2, 3/4} ⊂ [0, 2)` has even cardinality `4 > 2` and vanishing second
harmonic `∑ t ∈ S, exp(2πi t) = 0`, yet fails antipodal closure (`¬ IsDiscreteAntipodalPrior`) and
allows the constant estimator `g ≡ 1 / 2` to achieve expected mean squared antipodal error
`(3 - √2) / 8 < 1 / 4` for every `(Φ, φ)`. -/
theorem even_four_phase_nonantipodal_lt_quarter (Φ φ : ℝ) :
    let θ : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    let inj : Function.Injective θ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢ <;> norm_num at hij
    let S : Finset ℝ := Finset.univ.map ⟨θ, inj⟩
    Even S.card ∧
      2 < S.card ∧
      (∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 2) ∧
      (∑ t ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑t) = 0) ∧
      ¬ IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹) ∧
      discreteQuantumEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) Φ φ (fun _ ↦ 1 / 2) =
        (3 - Real.sqrt 2) / 8 ∧
      discreteQuantumEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) Φ φ (fun _ ↦ 1 / 2) < 1 / 4 := by
  intro θ inj S
  have hcard : S.card = 4 := by
    dsimp [S]; rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hico : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 2 := by
    intro t ht; dsimp [S] at ht
    rcases Finset.mem_map.mp ht with ⟨k, -, rfl⟩
    fin_cases k <;> simp [θ, Set.mem_Ico] <;> norm_num
  have h0 : θ 0 = 0 := rfl
  have h1 : θ 1 = 1 / 4 := rfl
  have h2 : θ 2 = 1 / 2 := rfl
  have h3 : θ 3 = 3 / 4 := rfl
  have hharm2 : ∑ t ∈ S, Complex.exp (2 * Complex.I * ↑Real.pi * ↑t) = 0 := by
    dsimp [S]
    rw [Finset.sum_map, Fin.sum_univ_four]
    simp only [Function.Embedding.coeFn_mk]
    rw [h0, h1, h2, h3]
    have e0 : Complex.exp (2 * Complex.I * ↑Real.pi * ↑(0 : ℝ)) = 1 := by simp
    have e1 : Complex.exp (2 * Complex.I * ↑Real.pi * ↑(1 / 4 : ℝ)) = Complex.I := by
      rw [show 2 * Complex.I * ↑Real.pi * ↑(1 / 4 : ℝ) = (↑Real.pi / 2) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    have e2 : Complex.exp (2 * Complex.I * ↑Real.pi * ↑(1 / 2 : ℝ)) = -1 := by
      rw [show 2 * Complex.I * ↑Real.pi * ↑(1 / 2 : ℝ) = ↑Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    have e3 : Complex.exp (2 * Complex.I * ↑Real.pi * ↑(3 / 4 : ℝ)) = -Complex.I := by
      rw [show 2 * Complex.I * ↑Real.pi * ↑(3 / 4 : ℝ) =
        ↑Real.pi * Complex.I + (↑Real.pi / 2) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
      ring
    rw [e0, e1, e2, e3]; ring
  have hnot_prior : ¬ IsDiscreteAntipodalPrior S (fun _ ↦ (S.card : ℝ)⁻¹) := by
    intro hπ
    have hmem1 := ((isDiscreteAntipodalPrior_iff S _).mp hπ).2.1 0
      (by dsimp [S]; exact Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
    rw [phaseAntipode_of_lt_one (by norm_num), zero_add] at hmem1
    dsimp [S] at hmem1
    rcases Finset.mem_map.mp hmem1 with ⟨k, -, hk⟩
    fin_cases k <;> simp [θ] at hk
    norm_num at hk
  have hemse :
      discreteQuantumEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) Φ φ (fun _ ↦ 1 / 2) =
        (3 - Real.sqrt 2) / 8 := by
    rw [discreteQuantumEMSE_def, hcard]
    dsimp [S]
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, ← Finset.mul_sum]
    have hinner : ∀ k : Fin 4,
        (∑ x : Fin 2, genMeasProb Φ φ (θ k) x * antipodalDist (θ k) (1 / 2) ^ 2) =
          Real.sin (Real.pi * (θ k - 1 / 2) / 2) ^ 2 := fun k ↦ by
      rw [Fin.sum_univ_two, ← add_mul, genMeasProb_sum, one_mul, antipodalDist_sq]
    simp_rw [hinner]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    have hs0 : Real.sin (Real.pi * (0 - 1 / 2) / 2) ^ 2 = 1 / 2 := by
      rw [show Real.pi * (0 - 1 / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg, neg_sq,
        Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hs2 : Real.sin (Real.pi * (1 / 2 - 1 / 2) / 2) ^ 2 = 0 := by simp
    have hpi8 : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
      have h := Real.cos_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four,
        Real.cos_sq'] at h
      linarith
    have hs1 : Real.sin (Real.pi * (1 / 4 - 1 / 2) / 2) ^ 2 = (2 - Real.sqrt 2) / 4 := by
      rw [show Real.pi * (1 / 4 - 1 / 2) / 2 = -(Real.pi / 8) by ring, Real.sin_neg, neg_sq, hpi8]
    have hs3 : Real.sin (Real.pi * (3 / 4 - 1 / 2) / 2) ^ 2 = (2 - Real.sqrt 2) / 4 := by
      rw [show Real.pi * (3 / 4 - 1 / 2) / 2 = Real.pi / 8 by ring, hpi8]
    rw [hs0, hs1, hs2, hs3]; norm_num; ring
  have hlt : discreteQuantumEMSE S (fun _ ↦ (S.card : ℝ)⁻¹) Φ φ (fun _ ↦ 1 / 2) < 1 / 4 := by
    rw [hemse]
    linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)]
  exact ⟨hcard ▸ ⟨2, rfl⟩, hcard ▸ by decide, hico, hharm2, hnot_prior, hemse, hlt⟩

end Papers.arxiv_2603_00401
