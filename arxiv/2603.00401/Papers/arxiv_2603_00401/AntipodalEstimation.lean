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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2603_00401.AntipodalMetric
public import Papers.arxiv_2603_00401.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Antipodal Probability Distributions and the No-Measurement Estimation Bound

This module formalizes antipodal prior probability distributions and the universal no-measurement
expected mean squared error bound from `arXiv:2603.00401v3` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_00401.IsDiscreteAntipodalPrior`,
  `Papers.arxiv_2603_00401.IsCountableAntipodalPrior`,
  `Papers.arxiv_2603_00401.IsContinuousAntipodalPrior`,
  `Papers.arxiv_2603_00401.IsGeneralAntipodalPrior`,
  `Papers.arxiv_2603_00401.IsAntipodalMeasure`: finite discrete, countable discrete, continuous,
  general finite-support, and measure-theoretic antipodal probability distributions, together with
  `IsDiscreteAntipodalPrior.even_card` and non-vacuity witnesses.
- `Papers.arxiv_2603_00401.no_measurement_antipodal_emse_discrete`,
  `Papers.arxiv_2603_00401.discreteNoMeasEMSE_antipodal_eq_half`,
  `Papers.arxiv_2603_00401.countable_antipodal_mse_eq_half`,
  `Papers.arxiv_2603_00401.no_measurement_antipodal_emse_countable`,
  `Papers.arxiv_2603_00401.no_measurement_antipodal_emse_continuous`,
  `Papers.arxiv_2603_00401.no_measurement_antipodal_emse_measure`,
  `Papers.arxiv_2603_00401.continuous_antipodal_outer_measureMSE_eq_half`,
  `Papers.arxiv_2603_00401.noMeasEMSE_withDensity_antipodalDist_eq_half`,
  `Papers.arxiv_2603_00401.noMeasEMSE_withDensity_volume_antipodalDist_eq_half`: finite discrete,
  countable discrete, continuous, full-line density, and measure-theoretic unit antipodal phase
  no-measurement bounds equal to `1 / 2`.
- `Papers.arxiv_2603_00401.integral_dist_sq_of_isAntipodalMeasure_pseudo`,
  `Papers.arxiv_2603_00401.measureMSE_add_antipode_eq_pseudo`,
  `Papers.arxiv_2603_00401.noMeasEMSE_of_isAntipodalMeasure_pseudo`,
  `Papers.arxiv_2603_00401.noMeasEMSE_of_isAntipodalMeasure_pseudo_diam`,
  `Papers.arxiv_2603_00401.pseudoMetricSpaceAntipodalReal`,
  `Papers.arxiv_2603_00401.noMeasEMSE_antipodalReal_eq_half`,
  `Papers.arxiv_2603_00401.integral_dist_sq_of_isAntipodalMeasure`,
  `Papers.arxiv_2603_00401.integral_dist_sq_of_isAntipodalMeasure_diam`,
  `Papers.arxiv_2603_00401.noMeasEMSE_of_isAntipodalMeasure`,
  `Papers.arxiv_2603_00401.noMeasEMSE_of_isAntipodalMeasure_diam`,
  `Papers.arxiv_2603_00401.noMeasEMSE_phaseCircle_eq_half`,
  `Papers.arxiv_2603_00401.measureEMSE_of_isNoHiddenInfoEstimator_withDensity_eq_half`,
  `Papers.arxiv_2603_00401.measureEMSE_of_isNoHiddenInfoEstimator_phaseCircle_eq_half`,
  `Papers.arxiv_2603_00401.measureEMSE_of_isNoHiddenInfoEstimator_diam_eq`,
  `Papers.arxiv_2603_00401.no_measurement_general_antipodal_emse`: general diameter-`d` and
  automatic `Metric.diam Set.univ` no-measurement bounds on Borel antipodal pseudo-metric and
  metric spaces and finite priors, specialized to `(ℝ, antipodalDist)` and `PhaseCircle`, together
  with `IsNoHiddenInfoEstimator` parameter-independent kernel bridges.
- `Papers.arxiv_2603_00401.no_measurement_arbitrary_estimator_map`,
  `Papers.arxiv_2603_00401.no_measurement_arbitrary_estimator_map_discrete`,
  `Papers.arxiv_2603_00401.no_measurement_arbitrary_estimator_map_measure_pseudo`,
  `Papers.arxiv_2603_00401.no_measurement_arbitrary_estimator_map_measure_diam`,
  `Papers.arxiv_2603_00401.sequential_selection_average_eq`,
  `Papers.arxiv_2603_00401.sequential_no_measurement_antipodal_emse`: invariance of the
  no-measurement bound for arbitrary (not necessarily measurable) estimator maps and deterministic
  `n`-round (`0 < n`) sequential phase selection.

## Source correspondence

- Definition 3 (lines 355–365 of `arXiv:2603.00401v3`), Footnote 6 (countable discrete
  distributions), and Glossary Definition 12 (lines 730–732): `IsDiscreteAntipodalPrior`,
  `IsCountableAntipodalPrior`, `IsContinuousAntipodalPrior`, `IsGeneralAntipodalPrior`,
  `IsAntipodalMeasure`, `IsDiscreteAntipodalPrior.to_general`,
  `IsDiscreteAntipodalPrior.even_card`, `isDiscreteAntipodalPrior_zero_one`,
  `isCountableAntipodalPrior_geometric`, `isContinuousAntipodalPrior_const_half`,
  `isAntipodalMeasure_twoPoint`, `isAntipodalMeasure_phaseCircle_zero_one`.
- Theorem 1 (`\label{th:anti}`, lines 367–372, Footnote 6, and Appendix lines
  500–520 of `arXiv:2603.00401v3`): `general_antipodal_mse_eq`,
  `no_measurement_general_antipodal_emse`, `discrete_antipodal_mse_eq_half`,
  `discrete_antipodal_half_sum`, `no_measurement_antipodal_emse_discrete`,
  `discreteNoMeasEMSE_antipodal_eq_half`, `discreteNoMeasEMSE_finset_eq_half`,
  `countable_antipodal_mse_eq_half`, `no_measurement_antipodal_emse_countable`,
  `continuous_antipodal_half_integral`, `continuous_antipodal_mse_eq_half`,
  `no_measurement_antipodal_emse_continuous`, `no_measurement_antipodal_emse_measure`,
  `continuous_antipodal_outer_measureMSE_eq_half`, `noMeasEMSE_withDensity_antipodalDist_eq_half`,
  `withDensity_volume_ite_Ico_eq`, `noMeasEMSE_withDensity_volume_antipodalDist_eq_half`,
  `integral_dist_sq_of_isAntipodalMeasure_pseudo`, `measureMSE_add_antipode_eq_pseudo`,
  `noMeasEMSE_of_isAntipodalMeasure_pseudo`, `noMeasEMSE_of_isAntipodalMeasure_pseudo_diam`,
  `pseudoMetricSpaceAntipodalReal`, `noMeasEMSE_antipodalReal_eq_half`,
  `integral_dist_sq_of_isAntipodalMeasure`, `integral_dist_sq_of_isAntipodalMeasure_diam`,
  `noMeasEMSE_of_isAntipodalMeasure`, `noMeasEMSE_of_isAntipodalMeasure_diam`,
  `noMeasEMSE_phaseCircle_eq_half`,
  `measureEMSE_of_isNoHiddenInfoEstimator_withDensity_eq_half`,
  `measureEMSE_of_isNoHiddenInfoEstimator_phaseCircle_eq_half`,
  `measureEMSE_of_isNoHiddenInfoEstimator_diam_eq`.
- Arbitrary non-measurable estimator remark and Footnote 9 (line 374 of `arXiv:2603.00401v3`):
  `no_measurement_arbitrary_estimator_map`, `no_measurement_arbitrary_estimator_map_discrete`,
  `no_measurement_arbitrary_estimator_map_measure_pseudo`,
  `no_measurement_arbitrary_estimator_map_measure`,
  `no_measurement_arbitrary_estimator_map_measure_diam`.
- Discussion deterministic `n`-round sequential phase selection remark (line 424 of
  `arXiv:2603.00401v3`): `sequential_selection_average_eq`,
  `sequential_no_measurement_antipodal_emse`.
-/

public section

namespace Papers.arxiv_2603_00401

/-! ### 1. Antipodal Probability Distributions and Non-Vacuity Witnesses -/

/-- A discrete prior `(S, π)` on `[0, 2)` is an antipodal probability distribution if `S ⊆ [0, 2)`
is closed under `phaseAntipode`, `π` is non-negative on `S` and sums to `1` over `S`, and
`π (phaseAntipode θ) = π θ` for all `θ ∈ S`. -/
def IsDiscreteAntipodalPrior (S : Finset ℝ) (π : ℝ → ℝ) : Prop :=
  (∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2) ∧ (∀ θ ∈ S, phaseAntipode θ ∈ S) ∧
    (∀ θ ∈ S, 0 ≤ π θ) ∧ (∑ θ ∈ S, π θ = 1) ∧ (∀ θ ∈ S, π (phaseAntipode θ) = π θ)

theorem isDiscreteAntipodalPrior_def (S : Finset ℝ) (π : ℝ → ℝ) :
    IsDiscreteAntipodalPrior S π =
      ((∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2) ∧ (∀ θ ∈ S, phaseAntipode θ ∈ S) ∧
        (∀ θ ∈ S, 0 ≤ π θ) ∧ (∑ θ ∈ S, π θ = 1) ∧
        (∀ θ ∈ S, π (phaseAntipode θ) = π θ)) := by rfl

@[simp, grind =]
theorem isDiscreteAntipodalPrior_iff (S : Finset ℝ) (π : ℝ → ℝ) :
    IsDiscreteAntipodalPrior S π ↔
      (∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2) ∧ (∀ θ ∈ S, phaseAntipode θ ∈ S) ∧
        (∀ θ ∈ S, 0 ≤ π θ) ∧ (∑ θ ∈ S, π θ = 1) ∧
        (∀ θ ∈ S, π (phaseAntipode θ) = π θ) := by rfl

/-- A countable discrete prior `(θ, π)` on `[0, 2)` indexed by `ι` is an antipodal probability
distribution if `θ` is injective into `[0, 2)`, there is a permutation `σ : Equiv.Perm ι` pairing
each index with its antipode (`θ (σ i) = phaseAntipode (θ i)` and `π (σ i) = π i`), and `π` is a
non-negative summable distribution with total mass `∑' i, π i = 1`. -/
def IsCountableAntipodalPrior {ι : Type*} (θ : ι → ℝ) (π : ι → ℝ) : Prop :=
  Function.Injective θ ∧ (∀ i : ι, θ i ∈ Set.Ico (0 : ℝ) 2) ∧
    (∃ σ : Equiv.Perm ι, (∀ i : ι, θ (σ i) = phaseAntipode (θ i)) ∧
      (∀ i : ι, π (σ i) = π i)) ∧
    (∀ i : ι, 0 ≤ π i) ∧ Summable π ∧ ∑' i : ι, π i = 1

theorem isCountableAntipodalPrior_def {ι : Type*} (θ : ι → ℝ) (π : ι → ℝ) :
    IsCountableAntipodalPrior θ π =
      (Function.Injective θ ∧ (∀ i : ι, θ i ∈ Set.Ico (0 : ℝ) 2) ∧
        (∃ σ : Equiv.Perm ι, (∀ i : ι, θ (σ i) = phaseAntipode (θ i)) ∧
          (∀ i : ι, π (σ i) = π i)) ∧
        (∀ i : ι, 0 ≤ π i) ∧ Summable π ∧ ∑' i : ι, π i = 1) := by rfl

@[simp, grind =]
theorem isCountableAntipodalPrior_iff {ι : Type*} (θ : ι → ℝ) (π : ι → ℝ) :
    IsCountableAntipodalPrior θ π ↔
      Function.Injective θ ∧ (∀ i : ι, θ i ∈ Set.Ico (0 : ℝ) 2) ∧
        (∃ σ : Equiv.Perm ι, (∀ i : ι, θ (σ i) = phaseAntipode (θ i)) ∧
          (∀ i : ι, π (σ i) = π i)) ∧
        (∀ i : ι, 0 ≤ π i) ∧ Summable π ∧ ∑' i : ι, π i = 1 := by rfl

/-- A continuous prior density `π : ℝ → ℝ` on `[0, 2)` is an antipodal probability distribution if
`π` is integrable on `[0, 2]`, non-negative on `[0, 2)`, integrates to `1` over `[0, 2]`, and
satisfies `π (phaseAntipode θ) = π θ` for all `θ ∈ [0, 2)`. -/
def IsContinuousAntipodalPrior (π : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn π (Set.Icc (0 : ℝ) 2) MeasureTheory.volume ∧
    (∀ θ ∈ Set.Ico (0 : ℝ) 2, 0 ≤ π θ) ∧
    (∫ θ in (0 : ℝ)..2, π θ = 1) ∧
    (∀ θ ∈ Set.Ico (0 : ℝ) 2, π (phaseAntipode θ) = π θ)

theorem isContinuousAntipodalPrior_def (π : ℝ → ℝ) :
    IsContinuousAntipodalPrior π =
      (MeasureTheory.IntegrableOn π (Set.Icc (0 : ℝ) 2) MeasureTheory.volume ∧
        (∀ θ ∈ Set.Ico (0 : ℝ) 2, 0 ≤ π θ) ∧ (∫ θ in (0 : ℝ)..2, π θ = 1) ∧
        (∀ θ ∈ Set.Ico (0 : ℝ) 2, π (phaseAntipode θ) = π θ)) := by rfl

@[simp, grind =]
theorem isContinuousAntipodalPrior_iff (π : ℝ → ℝ) :
    IsContinuousAntipodalPrior π ↔
      MeasureTheory.IntegrableOn π (Set.Icc (0 : ℝ) 2) MeasureTheory.volume ∧
        (∀ θ ∈ Set.Ico (0 : ℝ) 2, 0 ≤ π θ) ∧ (∫ θ in (0 : ℝ)..2, π θ = 1) ∧
        (∀ θ ∈ Set.Ico (0 : ℝ) 2, π (phaseAntipode θ) = π θ) := by rfl

/-- A discrete prior `(S, π)` on a general space `M` equipped with a distance function and an
antipodal involution `τ : M → M` of constant antipodal distance `d`. -/
def IsGeneralAntipodalPrior {M : Type*} [Dist M] (d : ℝ) (τ : M → M)
    (S : Finset M) (π : M → ℝ) : Prop :=
  (∀ x ∈ S, τ x ∈ S) ∧ (∀ x ∈ S, τ (τ x) = x) ∧
    (∀ x ∈ S, ∀ z : M, dist x z ^ 2 + dist (τ x) z ^ 2 = d ^ 2) ∧
    (∑ x ∈ S, π x = 1) ∧ (∀ x ∈ S, π (τ x) = π x)

theorem isGeneralAntipodalPrior_def {M : Type*} [Dist M] (d : ℝ) (τ : M → M)
    (S : Finset M) (π : M → ℝ) :
    IsGeneralAntipodalPrior d τ S π =
      ((∀ x ∈ S, τ x ∈ S) ∧ (∀ x ∈ S, τ (τ x) = x) ∧
        (∀ x ∈ S, ∀ z : M, dist x z ^ 2 + dist (τ x) z ^ 2 = d ^ 2) ∧
        (∑ x ∈ S, π x = 1) ∧ (∀ x ∈ S, π (τ x) = π x)) := by rfl

@[simp, grind =]
theorem isGeneralAntipodalPrior_iff {M : Type*} [Dist M] (d : ℝ) (τ : M → M)
    (S : Finset M) (π : M → ℝ) :
    IsGeneralAntipodalPrior d τ S π ↔
      (∀ x ∈ S, τ x ∈ S) ∧ (∀ x ∈ S, τ (τ x) = x) ∧
        (∀ x ∈ S, ∀ z : M, dist x z ^ 2 + dist (τ x) z ^ 2 = d ^ 2) ∧
        (∑ x ∈ S, π x = 1) ∧ (∀ x ∈ S, π (τ x) = π x) := by rfl

/-- A probability measure `π` on a measurable space `M` is invariant under an antipode map
`τ : M → M` if `π` is a probability measure satisfying `Measure.map τ π = π`. -/
def IsAntipodalMeasure {M : Type*} [MeasurableSpace M] (τ : M → M)
    (π : MeasureTheory.Measure M) : Prop :=
  MeasureTheory.IsProbabilityMeasure π ∧ MeasureTheory.Measure.map τ π = π

theorem isAntipodalMeasure_def {M : Type*} [MeasurableSpace M] (τ : M → M)
    (π : MeasureTheory.Measure M) :
    IsAntipodalMeasure τ π =
      (MeasureTheory.IsProbabilityMeasure π ∧ MeasureTheory.Measure.map τ π = π) := by rfl

@[simp, grind =]
theorem isAntipodalMeasure_iff {M : Type*} [MeasurableSpace M] (τ : M → M)
    (π : MeasureTheory.Measure M) :
    IsAntipodalMeasure τ π ↔
      MeasureTheory.IsProbabilityMeasure π ∧ MeasureTheory.Measure.map τ π = π := by rfl

/-- Every discrete antipodal prior on `[0, 2)` induces a general antipodal prior with diameter `1`
and antipodal involution `phaseAntipode` on `(ℝ, antipodalDist)`. -/
theorem IsDiscreteAntipodalPrior.to_general {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) :
    @IsGeneralAntipodalPrior ℝ ⟨antipodalDist⟩ 1 phaseAntipode S π := by
  rcases hπ with ⟨h_ico, h_closed, _, h_sum, h_symm⟩
  refine ⟨h_closed, fun θ hθ ↦ phaseAntipode_involutive (h_ico θ hθ),
    fun θ _ z ↦ ?_, h_sum, h_symm⟩
  change antipodalDist θ z ^ 2 + antipodalDist (phaseAntipode θ) z ^ 2 = 1 ^ 2
  rw [antipodalDist_sq_add_phaseAntipode_sq, one_pow]

/-- Every discrete antipodal prior `(S, π)` on `[0, 2)` has an even-cardinality support `S`, since
`phaseAntipode` maps `S.filter (· < 1)` bijectively onto `S.filter (¬ · < 1)`. -/
theorem IsDiscreteAntipodalPrior.even_card {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) : Even S.card := by
  rcases hπ with ⟨h_ico, h_closed, _, _, _⟩
  have h_part :
      (S.filter (fun x ↦ x < 1)).card + (S.filter (fun x ↦ ¬ x < 1)).card = S.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not S (fun x ↦ x < 1) (fun _ ↦ (1 : ℕ))
  have h_bij : (S.filter (fun x ↦ ¬ x < 1)).card = (S.filter (fun x ↦ x < 1)).card := by
    refine Finset.card_bij (fun θ _ ↦ phaseAntipode θ) ?_ ?_ ?_
    · intro θ hθ
      rw [Finset.mem_filter] at hθ ⊢
      exact ⟨h_closed θ hθ.1, (phaseAntipode_lt_one_iff (h_ico θ hθ.1)).mpr (not_lt.mp hθ.2)⟩
    · intro θ₁ hθ₁ θ₂ hθ₂ h_eq
      rw [Finset.mem_filter] at hθ₁ hθ₂
      have h_app := congrArg phaseAntipode h_eq
      rwa [phaseAntipode_involutive (h_ico θ₁ hθ₁.1),
        phaseAntipode_involutive (h_ico θ₂ hθ₂.1)] at h_app
    · intro θ hθ
      rw [Finset.mem_filter] at hθ
      refine ⟨phaseAntipode θ, ?_, phaseAntipode_involutive (h_ico θ hθ.1)⟩
      rw [Finset.mem_filter]
      exact ⟨h_closed θ hθ.1,
        by rw [phaseAntipode_lt_one_iff (h_ico θ hθ.1)]; exact not_le.mpr hθ.2⟩
  exact ⟨(S.filter (fun x ↦ x < 1)).card, by omega⟩

/-- The two-point uniform distribution on `{0, 1} ⊂ [0, 2)` is a discrete antipodal prior. -/
theorem isDiscreteAntipodalPrior_zero_one :
    IsDiscreteAntipodalPrior ({0, 1} : Finset ℝ) (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, fun _ _ ↦ by norm_num, ?_, fun _ _ ↦ rfl⟩
  · intro θ hθ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl <;> constructor <;> norm_num
  · intro θ hθ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ ⊢
    rcases hθ with rfl | rfl
    · rw [phaseAntipode_of_lt_one (by norm_num : (0 : ℝ) < 1)]; norm_num
    · rw [phaseAntipode_of_one_le (le_rfl : (1 : ℝ) ≤ 1)]; norm_num
  · rw [Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]; norm_num

/-- A countably infinite geometric antipodal prior on `ℕ × Bool`, supported on the antipodal pairs
`{1 / (k + 2), 1 + 1 / (k + 2)} ⊂ [0, 2)` with weights `(1 / 2) ^ (k + 2)`. -/
theorem isCountableAntipodalPrior_geometric :
    IsCountableAntipodalPrior
      (fun p : ℕ × Bool ↦ if p.2 then 1 / ((p.1 : ℝ) + 2) + 1 else 1 / ((p.1 : ℝ) + 2))
      (fun p : ℕ × Bool ↦ (1 / 2 : ℝ) ^ (p.1 + 2)) := by
  have h_inv_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 2) := fun k ↦ by positivity
  have h_inv_le : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ≤ 1 / 2 := fun k ↦ by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h_nat_has : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) (1 / 2) := by
    have h1 : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ((1 / 4 : ℝ) * 2) :=
      hasSum_geometric_two.mul_left (1 / 4 : ℝ)
    convert h1 using 1
    · ext k; ring
    · norm_num
  have h_sum_prod : Summable (fun p : ℕ × Bool ↦ (1 / 2 : ℝ) ^ (p.1 + 2)) := by
    have h_mul := Summable.mul_of_nonneg h_nat_has.summable
      (hasSum_fintype (fun _ : Bool ↦ (1 : ℝ))).summable
      (fun _ ↦ by positivity) (fun _ ↦ by norm_num)
    simpa only [mul_one] using h_mul
  refine ⟨?_, ?_, ?_, fun _ ↦ by positivity, h_sum_prod, ?_⟩
  · rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h_eq
    have h1 := h_inv_pos k₁
    have h2 := h_inv_pos k₂
    have h1' := h_inv_le k₁
    have h2' := h_inv_le k₂
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h_eq
    · have hk : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
        simpa only [one_div, inv_inj] using h_eq
      exact Prod.ext (Nat.cast_injective (add_right_cancel hk)) rfl
    · linarith
    · linarith
    · have hk : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
        have h_div : (1 : ℝ) / ((k₁ : ℝ) + 2) = 1 / ((k₂ : ℝ) + 2) := by linarith
        simpa only [one_div, inv_inj] using h_div
      exact Prod.ext (Nat.cast_injective (add_right_cancel hk)) rfl
  · rintro ⟨k, b⟩
    have hp := h_inv_pos k
    have hl := h_inv_le k
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  · refine ⟨{
      toFun := fun p ↦ (p.1, !p.2)
      invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }, ?_, fun _ ↦ rfl⟩
    rintro ⟨k, b⟩
    have hp := h_inv_pos k
    have hl := h_inv_le k
    cases b
    · simp only [Equiv.coe_fn_mk, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [phaseAntipode_of_lt_one (by linarith)]
    · simp only [Equiv.coe_fn_mk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [phaseAntipode_of_one_le (by linarith)]
      ring
  · rw [h_sum_prod.tsum_prod]
    simp_rw [tsum_fintype, Fintype.sum_bool, ← two_mul]
    rw [tsum_mul_left, h_nat_has.tsum_eq]
    norm_num

/-- The uniform density `π(θ) = 1 / 2` on `[0, 2)` is a valid continuous antipodal prior. -/
theorem isContinuousAntipodalPrior_const_half :
    IsContinuousAntipodalPrior (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
  refine ⟨by simp, fun _ _ ↦ by norm_num, ?_, fun _ _ ↦ rfl⟩
  simp [intervalIntegral.integral_const]

/-- Canonical Borel measurable space structure on `PhaseCircle` induced by its metric. -/
noncomputable scoped instance instMeasurableSpacePhaseCircle : MeasurableSpace PhaseCircle :=
  borel PhaseCircle

/-- `PhaseCircle` is a Borel measurable space with respect to its antipodal metric topology. -/
scoped instance instBorelSpacePhaseCircle : BorelSpace PhaseCircle :=
  ⟨rfl⟩

/-- Equal-weight two-point Dirac mixture `(1 / 2) • δ_x + (1 / 2) • δ_{τ x}` for a measurable
involution `τ : M → M` is an antipodal probability measure. -/
theorem isAntipodalMeasure_twoPoint {M : Type*} [MeasurableSpace M]
    {τ : M → M} (hτ_meas : Measurable τ) (hτ_inv : Function.Involutive τ) (x : M) :
    IsAntipodalMeasure τ
      (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x +
        ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac (τ x)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [add_apply, smul_apply, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · rw [MeasureTheory.Measure.map_add _ _ hτ_meas, MeasureTheory.Measure.map_smul,
      MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_dirac' hτ_meas,
      MeasureTheory.Measure.map_dirac' hτ_meas, hτ_inv x, add_comm]
    all_goals exact hτ_meas.aemeasurable

/-- Concrete two-point antipodal probability measure on `PhaseCircle` supported on `0` and `1`. -/
theorem isAntipodalMeasure_phaseCircle_zero_one :
    let x₀ : PhaseCircle := PhaseCircle.mk 0 ⟨le_rfl, by norm_num⟩
    IsAntipodalMeasure PhaseCircle.antipode
      (ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x₀ +
        ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x₀.antipode) := by
  have h_meas : Measurable PhaseCircle.antipode := by
    rw [← funext isAntipodalSpace_phaseCircle_antipode_eq]
    exact isAntipodalSpace_phaseCircle.isometry_antipode.continuous.measurable
  exact isAntipodalMeasure_twoPoint h_meas PhaseCircle.antipode_antipode
    (PhaseCircle.mk 0 ⟨le_rfl, by norm_num⟩)

/-! ### 2. Discrete and Continuous No-Measurement Antipodal Phase Estimation Bounds -/

/-- Pointwise fixed-estimate no-measurement bound on a general space `M` with antipodal involution
`τ` of diameter `d`: for any `θ_hat : M`, the prior-averaged squared error is `d ^ 2 / 2`. -/
theorem general_antipodal_mse_eq {M : Type*} [Dist M] {d : ℝ} {τ : M → M}
    {S : Finset M} {π : M → ℝ} (hπ : IsGeneralAntipodalPrior d τ S π) (θ_hat : M) :
    ∑ θ ∈ S, π θ * dist θ θ_hat ^ 2 = d ^ 2 / 2 := by
  rcases hπ with ⟨h_closed, h_inv, h_pyth, h_sum, h_symm⟩
  have h_bij : ∑ θ ∈ S, π θ * dist θ θ_hat ^ 2 = ∑ θ ∈ S, π θ * dist (τ θ) θ_hat ^ 2 := by
    symm
    refine Finset.sum_bij (fun θ _ ↦ τ θ) (fun θ hθ ↦ h_closed θ hθ) ?_ ?_ fun θ hθ ↦ ?_
    · intro θ₁ hθ₁ θ₂ hθ₂ h_eq
      have h_app := congrArg τ h_eq
      rwa [h_inv θ₁ hθ₁, h_inv θ₂ hθ₂] at h_app
    · exact fun θ hθ ↦ ⟨τ θ, h_closed θ hθ, h_inv θ hθ⟩
    · rw [h_symm θ hθ]
  have h_add :
      (∑ θ ∈ S, π θ * dist θ θ_hat ^ 2) + ∑ θ ∈ S, π θ * dist (τ θ) θ_hat ^ 2 = d ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have h_congr :
        ∑ θ ∈ S, (π θ * dist θ θ_hat ^ 2 + π θ * dist (τ θ) θ_hat ^ 2) = ∑ θ ∈ S, π θ * d ^ 2 :=
      Finset.sum_congr rfl fun θ hθ ↦ by rw [← mul_add, h_pyth θ hθ θ_hat]
    rw [h_congr, ← Finset.sum_mul, h_sum, one_mul]
  linarith

/-- General diameter-`d` finite no-measurement bound: for any general antipodal prior `(S, π)` of
diameter `d` on `M` and any `θ`-independent randomized estimator `(T, p)` with
`∑ θ_hat ∈ T, p θ_hat = 1`, the expected mean squared error is `d ^ 2 / 2`. -/
theorem no_measurement_general_antipodal_emse {M : Type*} [Dist M] {d : ℝ} {τ : M → M}
    {S T : Finset M} {π p : M → ℝ} (hπ : IsGeneralAntipodalPrior d τ S π)
    (hp : ∑ θ_hat ∈ T, p θ_hat = 1) :
    ∑ θ ∈ S, π θ * (∑ θ_hat ∈ T, p θ_hat * dist θ θ_hat ^ 2) = d ^ 2 / 2 := by
  calc
    ∑ θ ∈ S, π θ * (∑ θ_hat ∈ T, p θ_hat * dist θ θ_hat ^ 2) =
        ∑ θ_hat ∈ T, p θ_hat * (∑ θ ∈ S, π θ * dist θ θ_hat ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ θ_hat ∈ T, p θ_hat) * (d ^ 2 / 2) := by
      simp_rw [general_antipodal_mse_eq hπ, ← Finset.sum_mul]
    _ = d ^ 2 / 2 := by rw [hp, one_mul]

/-- For any discrete antipodal prior `(S, π)` and any fixed estimate `θ_hat : ℝ`, the
prior-averaged squared antipodal error is identically `1 / 2`. -/
theorem discrete_antipodal_mse_eq_half {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) (θ_hat : ℝ) :
    ∑ θ ∈ S, π θ * antipodalDist θ θ_hat ^ 2 = 1 / 2 := by
  have h := @general_antipodal_mse_eq ℝ ⟨antipodalDist⟩ 1 phaseAntipode S π hπ.to_general θ_hat
  norm_num at h
  exact h

/-- For any discrete antipodal prior `(S, π)`, the total prior probability mass on `[0, 1)` is
`1 / 2`. -/
theorem discrete_antipodal_half_sum {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) :
    ∑ θ ∈ S.filter (fun x ↦ x < 1), π θ = 1 / 2 := by
  rcases hπ with ⟨h_ico, h_closed, _, h_sum, h_symm⟩
  have h_split := Finset.sum_filter_add_sum_filter_not S (fun x ↦ x < 1) π
  have h_bij : ∑ θ ∈ S.filter (fun x ↦ ¬ x < 1), π θ = ∑ θ ∈ S.filter (fun x ↦ x < 1), π θ := by
    refine Finset.sum_bij (fun θ _ ↦ phaseAntipode θ) ?_ ?_ ?_ ?_
    · intro θ hθ
      rw [Finset.mem_filter] at hθ ⊢
      exact ⟨h_closed θ hθ.1, (phaseAntipode_lt_one_iff (h_ico θ hθ.1)).mpr (not_lt.mp hθ.2)⟩
    · intro θ₁ hθ₁ θ₂ hθ₂ h_eq
      rw [Finset.mem_filter] at hθ₁ hθ₂
      have h_app := congrArg phaseAntipode h_eq
      rwa [phaseAntipode_involutive (h_ico θ₁ hθ₁.1),
        phaseAntipode_involutive (h_ico θ₂ hθ₂.1)] at h_app
    · intro θ hθ
      rw [Finset.mem_filter] at hθ
      refine ⟨phaseAntipode θ, ?_, phaseAntipode_involutive (h_ico θ hθ.1)⟩
      rw [Finset.mem_filter]
      exact ⟨h_closed θ hθ.1,
        by rw [phaseAntipode_lt_one_iff (h_ico θ hθ.1)]; exact not_le.mpr hθ.2⟩
    · intro θ hθ
      rw [Finset.mem_filter] at hθ
      exact (h_symm θ hθ.1).symm
  linarith

/-- Discrete no-measurement bound for unit antipodal phase estimation: for any discrete antipodal
prior `(S, π)` and any `θ`-independent estimator distribution `(T, p)` with
`∑ θ_hat ∈ T, p θ_hat = 1`, the expected mean squared antipodal error is `1 / 2`. -/
theorem no_measurement_antipodal_emse_discrete {S T : Finset ℝ} {π p : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) (hp : ∑ θ_hat ∈ T, p θ_hat = 1) :
    ∑ θ ∈ S, π θ * (∑ θ_hat ∈ T, p θ_hat * antipodalDist θ θ_hat ^ 2) = 1 / 2 := by
  have h :=
    @no_measurement_general_antipodal_emse ℝ ⟨antipodalDist⟩ 1 phaseAntipode S T π p
      hπ.to_general hp
  norm_num at h
  exact h

/-- Bridge to `discreteNoMeasEMSE`: for any discrete antipodal prior `(S, π)`, finite estimator
outcome space `Θ'`, estimate map `g : Θ' → ℝ`, and `θ`-independent weights `p : Θ' → ℝ` summing to
`1`, `discreteNoMeasEMSE` equals `1 / 2`. -/
theorem discreteNoMeasEMSE_antipodal_eq_half {Θ' : Type*} [Fintype Θ']
    {S : Finset ℝ} {π : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π)
    (g : Θ' → ℝ) {p : Θ' → ℝ} (hp : ∑ θ_hat : Θ', p θ_hat = 1) :
    discreteNoMeasEMSE (fun (θ : S) (θ_hat : Θ') ↦ antipodalDist θ.1 (g θ_hat))
      (fun θ : S ↦ π θ.1) p = 1 / 2 := by
  rw [discreteNoMeasEMSE_def, discreteEMSE_def]
  simp only [discreteMSE_apply]
  calc
    ∑ θ : S, π θ.1 * ∑ θ_hat : Θ', p θ_hat * antipodalDist θ.1 (g θ_hat) ^ 2 =
        ∑ θ_hat : Θ', p θ_hat * ∑ θ : S, π θ.1 * antipodalDist θ.1 (g θ_hat) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ θ_hat : Θ', p θ_hat * (1 / 2) := by
      refine Finset.sum_congr rfl fun θ_hat _ ↦ ?_
      rw [Finset.sum_coe_sort S (fun θ ↦ π θ * antipodalDist θ (g θ_hat) ^ 2),
        discrete_antipodal_mse_eq_half hπ (g θ_hat)]
    _ = 1 / 2 := by rw [← Finset.sum_mul, hp, one_mul]

/-- Subtype specialization of `discreteNoMeasEMSE_antipodal_eq_half` for finite subsets
`S, T : Finset ℝ`. -/
theorem discreteNoMeasEMSE_finset_eq_half {S T : Finset ℝ} {π p : ℝ → ℝ}
    (hπ : IsDiscreteAntipodalPrior S π) (hp : ∑ θ_hat ∈ T, p θ_hat = 1) :
    discreteNoMeasEMSE (fun (θ : S) (θ_hat : T) ↦ antipodalDist θ.1 θ_hat.1)
      (fun θ : S ↦ π θ.1) (fun θ_hat : T ↦ p θ_hat.1) = 1 / 2 := by
  refine discreteNoMeasEMSE_antipodal_eq_half hπ Subtype.val ?_
  rwa [Finset.sum_coe_sort T p]

/-- For any countable discrete antipodal prior `(θ, π)` and any fixed estimate `θ_hat : ℝ`, the
prior-averaged squared antipodal error is identically `1 / 2`. -/
theorem countable_antipodal_mse_eq_half {ι : Type*} {θ π : ι → ℝ}
    (hπ : IsCountableAntipodalPrior θ π) (θ_hat : ℝ) :
    ∑' i : ι, π i * antipodalDist (θ i) θ_hat ^ 2 = 1 / 2 := by
  rcases (isCountableAntipodalPrior_iff θ π).mp hπ with
    ⟨_, _, ⟨σ, hθσ, hπσ⟩, hπ_nn, hπ_sum, hπ_tsum⟩
  have h_sum₁ : Summable (fun i : ι ↦ π i * antipodalDist (θ i) θ_hat ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hπ_nn i) (sq_nonneg _))
      (fun i ↦ mul_le_of_le_one_right (hπ_nn i)
        (by nlinarith [antipodalDist_nonneg (θ i) θ_hat, antipodalDist_le_one (θ i) θ_hat]))
      hπ_sum
  have h_sum₂ : Summable (fun i : ι ↦ π i * antipodalDist (phaseAntipode (θ i)) θ_hat ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hπ_nn i) (sq_nonneg _))
      (fun i ↦ mul_le_of_le_one_right (hπ_nn i)
        (by nlinarith [antipodalDist_nonneg (phaseAntipode (θ i)) θ_hat,
          antipodalDist_le_one (phaseAntipode (θ i)) θ_hat]))
      hπ_sum
  have h_perm :
      ∑' i : ι, π i * antipodalDist (θ i) θ_hat ^ 2 =
        ∑' i : ι, π i * antipodalDist (phaseAntipode (θ i)) θ_hat ^ 2 := by
    rw [← σ.tsum_eq (fun i ↦ π i * antipodalDist (θ i) θ_hat ^ 2)]
    exact tsum_congr fun i ↦ by rw [hπσ i, hθσ i]
  have h_add :
      (∑' i : ι, π i * antipodalDist (θ i) θ_hat ^ 2) +
        ∑' i : ι, π i * antipodalDist (phaseAntipode (θ i)) θ_hat ^ 2 = 1 := by
    rw [← h_sum₁.tsum_add h_sum₂]
    have h_eq :
        (fun i : ι ↦ π i * antipodalDist (θ i) θ_hat ^ 2 +
          π i * antipodalDist (phaseAntipode (θ i)) θ_hat ^ 2) = π := by
      ext i
      rw [← mul_add, antipodalDist_sq_add_phaseAntipode_sq, mul_one]
    rw [h_eq, hπ_tsum]
  linarith

/-- Countable discrete no-measurement bound (`\label{eq:anti}`, Footnote 6): for any countable
antipodal prior `(θ, π)`, any `θ`-independent summable estimator distribution `p : κ → ℝ` with
`∑' j, p j = 1`, and any estimate map `g : κ → ℝ`, the expected mean squared antipodal error
equals `1 / 2`. -/
theorem no_measurement_antipodal_emse_countable {ι κ : Type*} {θ π : ι → ℝ} {g : κ → ℝ}
    {p : κ → ℝ} (hπ : IsCountableAntipodalPrior θ π)
    (hp_sum : Summable p) (hp_tsum : ∑' j : κ, p j = 1) :
    ∑' i : ι, π i * (∑' j : κ, p j * antipodalDist (θ i) (g j) ^ 2) = 1 / 2 := by
  rcases (isCountableAntipodalPrior_iff θ π).mp hπ with ⟨_, _, _, hπ_nn, hπ_sum, _⟩
  have h_prod_dom : Summable (fun q : ι × κ ↦ π q.1 * ‖p q.2‖) :=
    Summable.mul_of_nonneg hπ_sum hp_sum.norm hπ_nn (fun _ ↦ norm_nonneg _)
  have h_prod_sum :
      Summable (fun q : ι × κ ↦ π q.1 * (p q.2 * antipodalDist (θ q.1) (g q.2) ^ 2)) := by
    refine Summable.of_norm_bounded h_prod_dom fun q ↦ ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hπ_nn q.1), Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (hπ_nn q.1)
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by nlinarith [antipodalDist_nonneg (θ q.1) (g q.2), antipodalDist_le_one (θ q.1) (g q.2)])
  calc
    ∑' i : ι, π i * (∑' j : κ, p j * antipodalDist (θ i) (g j) ^ 2) =
        ∑' i : ι, ∑' j : κ, π i * (p j * antipodalDist (θ i) (g j) ^ 2) := by
      exact tsum_congr fun i ↦ tsum_mul_left.symm
    _ = ∑' j : κ, ∑' i : ι, π i * (p j * antipodalDist (θ i) (g j) ^ 2) :=
      (Summable.tsum_comm (f := fun i j ↦ π i * (p j * antipodalDist (θ i) (g j) ^ 2))
        h_prod_sum).symm
    _ = ∑' j : κ, p j * (∑' i : ι, π i * antipodalDist (θ i) (g j) ^ 2) := by
      refine tsum_congr fun j ↦ ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun i ↦ by ring
    _ = ∑' j : κ, p j * (1 / 2) :=
      tsum_congr fun j ↦ by rw [countable_antipodal_mse_eq_half hπ (g j)]
    _ = 1 / 2 := by rw [tsum_mul_right, hp_tsum, one_mul]

private theorem intervalIntegrable_antipodal {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π) :
    IntervalIntegrable π MeasureTheory.volume 0 1 ∧
      IntervalIntegrable π MeasureTheory.volume 1 2 := by
  have h02 : IntervalIntegrable π MeasureTheory.volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hπ.1
  refine ⟨h02.mono_set ?_, h02.mono_set ?_⟩
  · rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_right (by norm_num)
  · rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_left (by norm_num)

private theorem shift_integral_one_two {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π)
    (f : ℝ → ℝ) :
    (∫ θ in (1 : ℝ)..2, π θ * f θ) = ∫ θ in (0 : ℝ)..1, π θ * f (θ + 1) := by
  have h12 :
      (∫ θ in (1 : ℝ)..2, π θ * f θ) = ∫ θ in (0 : ℝ) + 1..(1 : ℝ) + 1, π θ * f θ := by norm_num
  rw [h12, ← intervalIntegral.integral_comp_add_right (fun θ ↦ π θ * f θ) 1]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun θ hθ ↦ ?_
  have h_ico : θ ∈ Set.Ico (0 : ℝ) 2 := ⟨le_of_lt hθ.1, by linarith [hθ.2]⟩
  rw [← phaseAntipode_of_lt_one hθ.2, hπ.2.2.2 θ h_ico]

/-- For any continuous antipodal prior `π`, the integral of `π` over `[0, 1]` equals `1 / 2`. -/
theorem continuous_antipodal_half_integral {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) : ∫ θ in (0 : ℝ)..1, π θ = 1 / 2 := by
  rcases intervalIntegrable_antipodal hπ with ⟨h01, h12⟩
  have h_split := intervalIntegral.integral_add_adjacent_intervals h01 h12
  have h_shift : (∫ θ in (1 : ℝ)..2, π θ) = ∫ θ in (0 : ℝ)..1, π θ := by
    simpa only [mul_one] using shift_integral_one_two hπ (fun _ ↦ 1)
  have h_total := hπ.2.2.1
  linarith

/-- For any continuous antipodal prior `π` and any fixed estimate `θ_hat : ℝ`, the continuous
prior-averaged squared antipodal error is identically `1 / 2`. -/
theorem continuous_antipodal_mse_eq_half {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (θ_hat : ℝ) :
    ∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ θ_hat ^ 2 = 1 / 2 := by
  rcases intervalIntegrable_antipodal hπ with ⟨h01, h12⟩
  have hc0 : Continuous (fun θ : ℝ ↦ antipodalDist θ θ_hat ^ 2) := by
    simp only [antipodalDist_sq]; fun_prop
  have hc1 : Continuous (fun θ : ℝ ↦ antipodalDist (θ + 1) θ_hat ^ 2) := by
    simp only [antipodalDist_sq]; fun_prop
  have hf01 := h01.mul_continuousOn hc0.continuousOn
  have hf12 := h12.mul_continuousOn hc0.continuousOn
  have hf01_s := h01.mul_continuousOn hc1.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hf01 hf12,
    shift_integral_one_two hπ (fun θ ↦ antipodalDist θ θ_hat ^ 2),
    ← intervalIntegral.integral_add hf01 hf01_s]
  have h_congr :
      (∫ θ in (0 : ℝ)..1,
          (π θ * antipodalDist θ θ_hat ^ 2 + π θ * antipodalDist (θ + 1) θ_hat ^ 2)) =
        ∫ θ in (0 : ℝ)..1, π θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [← mul_add, antipodalDist_sq_add_add_one_sq, mul_one]
  rw [h_congr, continuous_antipodal_half_integral hπ]

/-- Continuous-prior no-measurement bound for a finite randomized estimator `(T, p)` with
`∑ θ_hat ∈ T, p θ_hat = 1`. -/
theorem no_measurement_antipodal_emse_continuous {π : ℝ → ℝ} {T : Finset ℝ} {p : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (hp : ∑ θ_hat ∈ T, p θ_hat = 1) :
    ∑ θ_hat ∈ T, p θ_hat * (∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ θ_hat ^ 2) = 1 / 2 := by
  simp_rw [continuous_antipodal_mse_eq_half hπ, ← Finset.sum_mul, hp, one_mul]

/-- Continuous-prior no-measurement bound for an arbitrary probability measure `p` over estimates
`θ_hat : ℝ` independent of `θ` (outer-`p` inner-`π` integration order). -/
theorem no_measurement_antipodal_emse_measure {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (p : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure p] :
    ∫ θ_hat, (∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ θ_hat ^ 2) ∂p = 1 / 2 := by
  simp_rw [continuous_antipodal_mse_eq_half hπ]; simp

/-- Continuous-prior no-measurement bound in the canonical outer-`θ` inner-`θ_hat` (`measureMSE`)
order for any probability measure `p` on `ℝ`. -/
theorem continuous_antipodal_outer_measureMSE_eq_half {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (p : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure p] :
    ∫ θ in (0 : ℝ)..2, π θ * measureMSE antipodalDist p θ = 1 / 2 := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2)
  have hπ_ioc : MeasureTheory.Integrable π μ₀ :=
    (hπ.1.mono_set Set.Ioc_subset_Icc_self).integrable
  have h_dom : MeasureTheory.Integrable (fun q : ℝ × ℝ ↦ ‖π q.1‖ * 1) (μ₀.prod p) :=
    hπ_ioc.norm.mul_prod (MeasureTheory.integrable_const (1 : ℝ))
  have h_π_meas : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ ↦ π q.1) (μ₀.prod p) := by
    simpa only [mul_one] using
      (hπ_ioc.mul_prod (MeasureTheory.integrable_const (1 : ℝ))).aestronglyMeasurable
  have h_meas := h_π_meas.mul (continuous_antipodalDist.pow 2).aestronglyMeasurable
  have h_prod_int :
      MeasureTheory.Integrable
        (fun q : ℝ × ℝ ↦ π q.1 * antipodalDist q.1 q.2 ^ 2) (μ₀.prod p) := by
    refine h_dom.mono' h_meas (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by nlinarith [antipodalDist_nonneg q.1 q.2, antipodalDist_le_one q.1 q.2])
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  change ∫ θ, π θ * measureMSE antipodalDist p θ ∂μ₀ = 1 / 2
  have h_pull :
      (fun θ : ℝ ↦ π θ * measureMSE antipodalDist p θ) =
        fun θ : ℝ ↦ ∫ θ_hat, π θ * antipodalDist θ θ_hat ^ 2 ∂p := by
    ext θ; rw [measureMSE_def, ← MeasureTheory.integral_const_mul]
  rw [h_pull, MeasureTheory.integral_integral_swap h_prod_int]
  have h_back :
      (fun θ_hat : ℝ ↦ ∫ θ, π θ * antipodalDist θ θ_hat ^ 2 ∂μ₀) =
        fun θ_hat : ℝ ↦ ∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ θ_hat ^ 2 := by
    ext θ_hat; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h_back]
  exact no_measurement_antipodal_emse_measure hπ p

/-- Bridge to `noMeasEMSE antipodalDist` on `ℝ`: for any continuous antipodal density `π` on
`[0, 2)` and any probability measure `p` on `ℝ`, `noMeasEMSE antipodalDist` with respect to
`(volume.restrict (Set.Ico 0 2)).withDensity (ENNReal.ofReal ∘ π)` equals `1 / 2`. -/
theorem noMeasEMSE_withDensity_antipodalDist_eq_half {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (p : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE antipodalDist
      ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
        (fun θ ↦ ENNReal.ofReal (π θ))) p = 1 / 2 := by
  let μ_ico : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)
  have hπ_ico : MeasureTheory.Integrable π μ_ico :=
    (hπ.1.mono_set Set.Ico_subset_Icc_self).integrable
  have h_aem : AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (π θ)) μ_ico :=
    ENNReal.measurable_ofReal.comp_aemeasurable hπ_ico.aemeasurable
  have h_lt_top : ∀ᵐ θ ∂μ_ico, ENNReal.ofReal (π θ) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [noMeasEMSE_def, measureEMSE_def,
    integral_withDensity_eq_integral_toReal_smul₀ h_aem h_lt_top]
  change ∫ θ in Set.Ico (0 : ℝ) 2,
      (ENNReal.ofReal (π θ)).toReal • measureMSE antipodalDist p θ = 1 / 2
  have h_congr :
      ∫ θ in Set.Ico (0 : ℝ) 2,
          (ENNReal.ofReal (π θ)).toReal • measureMSE antipodalDist p θ =
        ∫ θ in Set.Ico (0 : ℝ) 2, π θ * measureMSE antipodalDist p θ :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ by
      rw [ENNReal.toReal_ofReal (hπ.2.1 θ hθ), smul_eq_mul]
  rw [h_congr, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  exact continuous_antipodal_outer_measureMSE_eq_half hπ p

/-- Restricting Lebesgue measure to `[0, 2)` and taking the density `ENNReal.ofReal ∘ π` coincides
with taking the full-line density `θ ↦ ENNReal.ofReal (if θ ∈ [0, 2) then π θ else 0)` with
respect to `MeasureTheory.volume`. -/
theorem withDensity_volume_ite_Ico_eq (π : ℝ → ℝ) :
    MeasureTheory.volume.withDensity
        (fun θ : ℝ ↦ ENNReal.ofReal (if θ ∈ Set.Ico (0 : ℝ) 2 then π θ else 0)) =
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
        (fun θ : ℝ ↦ ENNReal.ofReal (π θ)) := by
  ext s hs
  rw [MeasureTheory.withDensity_apply _ hs, MeasureTheory.withDensity_apply _ hs]
  have h_ind :
      (fun θ : ℝ ↦ ENNReal.ofReal (if θ ∈ Set.Ico (0 : ℝ) 2 then π θ else 0)) =
        Set.indicator (Set.Ico (0 : ℝ) 2) (fun θ : ℝ ↦ ENNReal.ofReal (π θ)) := by
    ext θ
    by_cases hθ : θ ∈ Set.Ico (0 : ℝ) 2
    · simp [hθ]
    · simp [hθ]
  rw [h_ind, MeasureTheory.lintegral_indicator measurableSet_Ico,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ico,
    MeasureTheory.Measure.restrict_restrict hs, Set.inter_comm]

/-- Full-line `ℝ` density bridge to `noMeasEMSE antipodalDist`: for any continuous antipodal
density `π` on `[0, 2)` extended by `0` outside `[0, 2)` and any probability measure `p` on `ℝ`,
`noMeasEMSE antipodalDist` with respect to the full-line `volume.withDensity` measure equals
`1 / 2`. -/
theorem noMeasEMSE_withDensity_volume_antipodalDist_eq_half {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (p : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE antipodalDist
      (MeasureTheory.volume.withDensity
        (fun θ : ℝ ↦ ENNReal.ofReal (if θ ∈ Set.Ico (0 : ℝ) 2 then π θ else 0))) p = 1 / 2 := by
  rw [withDensity_volume_ite_Ico_eq]
  exact noMeasEMSE_withDensity_antipodalDist_eq_half hπ p

/-! ### 3. Measure-Theoretic Bounds on General Borel Antipodal Pseudo-Metric Spaces -/

private theorem integral_eq_half_of_add_comp_eq {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {τ : M → M} (hτ : Measurable τ)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure τ π) {g : M → ℝ}
    (hg_cont : Continuous g) {C : ℝ} (hg_bound : ∀ x : M, ‖g x‖ ≤ C) {c : ℝ}
    (hg_add : ∀ x : M, g x + g (τ x) = c) :
    ∫ x, g x ∂π = c / 2 := by
  let _ : MeasureTheory.IsProbabilityMeasure π := hπ.1
  have hg_int : MeasureTheory.Integrable g π :=
    MeasureTheory.Integrable.of_bound hg_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall hg_bound)
  have hgτ_int : MeasureTheory.Integrable (fun x ↦ g (τ x)) π :=
    MeasureTheory.Integrable.of_bound (hg_cont.aestronglyMeasurable.comp_measurable hτ) C
      (Filter.Eventually.of_forall fun x ↦ hg_bound (τ x))
  have h_map_int : ∫ x, g x ∂π = ∫ x, g (τ x) ∂π := by
    conv_lhs => rw [← hπ.2]
    exact MeasureTheory.integral_map hτ.aemeasurable hg_cont.aestronglyMeasurable
  have h_sum : (∫ x, g x ∂π) + ∫ x, g (τ x) ∂π = c := by
    rw [← MeasureTheory.integral_add hg_int hgτ_int, funext hg_add, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  linarith

private theorem dist_le_of_antipode_pseudo {M : Type*} [PseudoMetricSpace M] {τ : M → M}
    (hpair : ∀ x : M, IsAntipodalPair x (τ x)) {d : ℝ} (hd : ∀ x : M, dist x (τ x) = d)
    (x y : M) : dist x y ≤ d := by
  rw [← hd x]
  exact (hpair x).dist_le y

private theorem integrable_dist_sq_of_antipode_pseudo {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {τ : M → M} (hpair : ∀ x : M, IsAntipodalPair x (τ x))
    {d : ℝ} (hd : ∀ x : M, dist x (τ x) = d) (p : MeasureTheory.Measure M)
    [MeasureTheory.IsProbabilityMeasure p] (x : M) :
    MeasureTheory.Integrable (fun θ_hat : M ↦ dist x θ_hat ^ 2) p :=
  MeasureTheory.Integrable.of_bound
    (((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable) (d ^ 2)
    (Filter.Eventually.of_forall fun θ_hat ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (dist_le_of_antipode_pseudo hpair hd x θ_hat) 2)

/-- On any Borel antipodal pseudo-metric space `M` with measurable antipode map `τ` at distance
`d`, the expected squared distance `∫ θ, dist θ θ_hat ^ 2 ∂π` under any `τ`-invariant probability
measure `π` equals `d ^ 2 / 2` for every fixed estimate `θ_hat : M`. -/
theorem integral_dist_sq_of_isAntipodalMeasure_pseudo {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {τ : M → M} (hτ : Measurable τ)
    (hpair : ∀ x : M, IsAntipodalPair x (τ x)) {d : ℝ} (hd : ∀ x : M, dist x (τ x) = d)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure τ π) (θ_hat : M) :
    ∫ θ, dist θ θ_hat ^ 2 ∂π = d ^ 2 / 2 := by
  have hg_cont : Continuous (fun θ : M ↦ dist θ θ_hat ^ 2) :=
    (continuous_id.dist continuous_const).pow 2
  refine integral_eq_half_of_add_comp_eq hτ hπ hg_cont (C := d ^ 2) (fun θ ↦ ?_) (fun θ ↦ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg (dist_le_of_antipode_pseudo hpair hd θ θ_hat) 2
  · have hθ := isAntipodalPair_iff.mp (hpair θ) θ_hat
    rw [hd θ] at hθ; exact hθ.symm

/-- On a Borel antipodal pseudo-metric space `M` with antipode map `τ` at distance `d`, for any
probability measure `p` on `M` and any parameter `θ : M`, the sum of `measureMSE dist p` at `θ`
and at `τ θ` equals `d ^ 2`. -/
theorem measureMSE_add_antipode_eq_pseudo {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {τ : M → M} (hpair : ∀ x : M, IsAntipodalPair x (τ x)) {d : ℝ}
    (hd : ∀ x : M, dist x (τ x) = d) (p : MeasureTheory.Measure M)
    [MeasureTheory.IsProbabilityMeasure p] (θ : M) :
    measureMSE dist p θ + measureMSE dist p (τ θ) = d ^ 2 := by
  rw [measureMSE_def, measureMSE_def, ← MeasureTheory.integral_add
    (integrable_dist_sq_of_antipode_pseudo hpair hd p θ)
    (integrable_dist_sq_of_antipode_pseudo hpair hd p (τ θ))]
  have h_fn : (fun θ_hat : M ↦ dist θ θ_hat ^ 2 + dist (τ θ) θ_hat ^ 2) =
      fun _ : M ↦ d ^ 2 := by
    ext θ_hat
    have hθ := isAntipodalPair_iff.mp (hpair θ) θ_hat
    rw [hd θ] at hθ; exact hθ.symm
  rw [h_fn, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Measure-theoretic outer-`π` inner-`p` no-measurement bound on a general Borel antipodal
pseudo-metric space `M` with measurable antipode map `τ` at distance `d`: for any `τ`-invariant
probability measure `π` and any probability measure `p` on `M`,
`noMeasEMSE dist π p = d ^ 2 / 2`. -/
theorem noMeasEMSE_of_isAntipodalMeasure_pseudo {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {τ : M → M} (hτ : Measurable τ)
    (hpair : ∀ x : M, IsAntipodalPair x (τ x)) {d : ℝ} (hd : ∀ x : M, dist x (τ x) = d)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure τ π) (p : MeasureTheory.Measure M)
    [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE dist π p = d ^ 2 / 2 := by
  have hd_nonneg : 0 ≤ d := by
    have hne : (Set.univ : Set M).Nonempty := by
      by_contra hempty
      have h1 : p Set.univ = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, MeasureTheory.measure_empty] at h1
      exact zero_ne_one h1
    rcases hne with ⟨x₀, _⟩
    exact hd x₀ ▸ dist_nonneg
  have hg_cont : Continuous (measureMSE dist p) := by
    rw [Metric.continuous_iff]
    intro θ₁ ε hε
    have hden_pos : 0 < 2 * d + 1 := by linarith
    refine ⟨ε / (2 * d + 1), div_pos hε hden_pos, fun θ₂ hθ₂ ↦ ?_⟩
    have hi₁ := integrable_dist_sq_of_antipode_pseudo hpair hd p θ₁
    have hi₂ := integrable_dist_sq_of_antipode_pseudo hpair hd p θ₂
    rw [Real.dist_eq, measureMSE_def, measureMSE_def, ← MeasureTheory.integral_sub hi₂ hi₁]
    have h_norm_le :
        ‖∫ θ_hat, (dist θ₂ θ_hat ^ 2 - dist θ₁ θ_hat ^ 2) ∂p‖ ≤
          ∫ _θ_hat, (dist θ₂ θ₁ * (2 * d + 1)) ∂p := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono (hi₂.sub hi₁).norm
        (MeasureTheory.integrable_const _) fun θ_hat ↦ ?_
      rw [Real.norm_eq_abs,
        show dist θ₂ θ_hat ^ 2 - dist θ₁ θ_hat ^ 2 =
          (dist θ₂ θ_hat - dist θ₁ θ_hat) * (dist θ₂ θ_hat + dist θ₁ θ_hat) by ring, abs_mul]
      have h2 : |dist θ₂ θ_hat + dist θ₁ θ_hat| ≤ 2 * d + 1 := by
        rw [abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        linarith [dist_le_of_antipode_pseudo hpair hd θ₂ θ_hat,
          dist_le_of_antipode_pseudo hpair hd θ₁ θ_hat]
      exact mul_le_mul (abs_dist_sub_le θ₂ θ₁ θ_hat) h2 (abs_nonneg _) dist_nonneg
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at h_norm_le
    rw [← Real.norm_eq_abs]
    linarith [(lt_div_iff₀ hden_pos).mp hθ₂]
  have hg_bound : ∀ θ : M, ‖measureMSE dist p θ‖ ≤ d ^ 2 := fun θ ↦ by
    rw [Real.norm_of_nonneg (measureMSE_nonneg dist p θ), measureMSE_def]
    calc
      ∫ θ_hat, dist θ θ_hat ^ 2 ∂p ≤ ∫ _θ_hat, d ^ 2 ∂p :=
        MeasureTheory.integral_mono (integrable_dist_sq_of_antipode_pseudo hpair hd p θ)
          (MeasureTheory.integrable_const _) fun θ_hat ↦
          pow_le_pow_left₀ dist_nonneg (dist_le_of_antipode_pseudo hpair hd θ θ_hat) 2
      _ = d ^ 2 := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [noMeasEMSE_def, measureEMSE_def]
  exact integral_eq_half_of_add_comp_eq hτ hπ hg_cont hg_bound
    (measureMSE_add_antipode_eq_pseudo hpair hd p)

/-- Diameter-form pseudo-metric Theorem 1: on any Borel antipodal
pseudo-metric space `M` with measurable antipode map `τ`, `noMeasEMSE dist π p` equals
`Metric.diam Set.univ ^ 2 / 2`. -/
theorem noMeasEMSE_of_isAntipodalMeasure_pseudo_diam {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {τ : M → M} (hτ : Measurable τ)
    (hpair : ∀ x : M, IsAntipodalPair x (τ x)) {π : MeasureTheory.Measure M}
    (hπ : IsAntipodalMeasure τ π) (p : MeasureTheory.Measure M)
    [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE dist π p = Metric.diam (Set.univ : Set M) ^ 2 / 2 :=
  noMeasEMSE_of_isAntipodalMeasure_pseudo hτ hpair
    (fun x ↦ ((hpair x).diam_univ_eq
      ((isAntipodalSpace_iff (M := M)).mpr fun y ↦
        isAntipodePoint_iff.mpr ⟨τ y, hpair y⟩)).symm)
    hπ p

/-- The real line `ℝ` equipped with the unit antipodal phase pseudo-metric `antipodalDist`. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceAntipodalReal : PseudoMetricSpace ℝ where
  dist := antipodalDist
  dist_self := antipodalDist_self
  dist_comm := antipodalDist_comm
  dist_triangle := antipodalDist_triangle

theorem pseudoMetricSpaceAntipodalReal_dist (θ₁ θ₂ : ℝ) :
    @dist ℝ pseudoMetricSpaceAntipodalReal.toDist θ₁ θ₂ = antipodalDist θ₁ θ₂ := by rfl

/-- The Borel measurable space on `ℝ` induced by `pseudoMetricSpaceAntipodalReal`. -/
@[instance_reducible]
noncomputable def measurableSpaceAntipodalReal : MeasurableSpace ℝ :=
  @borel ℝ pseudoMetricSpaceAntipodalReal.toUniformSpace.toTopologicalSpace

/-- `phaseAntipode` is an isometry of `(ℝ, pseudoMetricSpaceAntipodalReal)`. -/
theorem isometry_phaseAntipode_antipodalReal :
    @Isometry ℝ ℝ pseudoMetricSpaceAntipodalReal.toPseudoEMetricSpace
      pseudoMetricSpaceAntipodalReal.toPseudoEMetricSpace phaseAntipode := by
  refine @Isometry.of_dist_eq ℝ ℝ pseudoMetricSpaceAntipodalReal
    pseudoMetricSpaceAntipodalReal phaseAntipode fun θ₁ θ₂ ↦ ?_
  change antipodalDist (phaseAntipode θ₁) (phaseAntipode θ₂) = antipodalDist θ₁ θ₂
  rw [phaseAntipode_def, phaseAntipode_def]
  split_ifs
  · simp only [antipodalDist_def]
    congr 2; ring
  · have h : θ₁ + 1 - (θ₂ - 1) = (θ₁ - θ₂) + 2 := by ring
    simp only [antipodalDist_def, h]
    have hpi : Real.pi * (θ₁ - θ₂ + 2) / 2 = Real.pi * (θ₁ - θ₂) / 2 + Real.pi := by ring
    rw [hpi, Real.sin_add_pi, abs_neg]
  · have h : θ₁ - 1 - (θ₂ + 1) = (θ₁ - θ₂) - 2 := by ring
    simp only [antipodalDist_def, h]
    have hpi : Real.pi * (θ₁ - θ₂ - 2) / 2 = Real.pi * (θ₁ - θ₂) / 2 - Real.pi := by ring
    rw [hpi, Real.sin_sub_pi, abs_neg]
  · simp only [antipodalDist_def]
    congr 2; ring

/-- Direct instantiation of `noMeasEMSE_of_isAntipodalMeasure_pseudo` on the antipodal
pseudo-metric space `(ℝ, pseudoMetricSpaceAntipodalReal)` with `phaseAntipode` (Appendix
line 517). -/
theorem noMeasEMSE_antipodalReal_eq_half
    {π : @MeasureTheory.Measure ℝ measurableSpaceAntipodalReal}
    (hπ : @IsAntipodalMeasure ℝ measurableSpaceAntipodalReal phaseAntipode π)
    (p : @MeasureTheory.Measure ℝ measurableSpaceAntipodalReal)
    [@MeasureTheory.IsProbabilityMeasure ℝ measurableSpaceAntipodalReal p] :
    @noMeasEMSE ℝ ℝ measurableSpaceAntipodalReal measurableSpaceAntipodalReal
      antipodalDist π p = 1 / 2 := by
  have hτ : @Measurable ℝ ℝ measurableSpaceAntipodalReal measurableSpaceAntipodalReal
      phaseAntipode :=
    @Continuous.measurable ℝ ℝ pseudoMetricSpaceAntipodalReal.toUniformSpace.toTopologicalSpace
      measurableSpaceAntipodalReal
      (@OpensMeasurableSpace.mk ℝ pseudoMetricSpaceAntipodalReal.toUniformSpace.toTopologicalSpace
        measurableSpaceAntipodalReal le_rfl)
      pseudoMetricSpaceAntipodalReal.toUniformSpace.toTopologicalSpace
      measurableSpaceAntipodalReal
      (@BorelSpace.mk ℝ pseudoMetricSpaceAntipodalReal.toUniformSpace.toTopologicalSpace
        measurableSpaceAntipodalReal rfl)
      phaseAntipode
      (@Isometry.continuous ℝ ℝ pseudoMetricSpaceAntipodalReal.toPseudoEMetricSpace
        pseudoMetricSpaceAntipodalReal.toPseudoEMetricSpace phaseAntipode
        isometry_phaseAntipode_antipodalReal)
  have hpair : ∀ θ : ℝ,
      @IsAntipodalPair ℝ pseudoMetricSpaceAntipodalReal.toDist θ (phaseAntipode θ) := fun θ ↦
    (@isAntipodalPair_iff ℝ pseudoMetricSpaceAntipodalReal.toDist θ (phaseAntipode θ)).mpr
      fun z ↦ by
        change antipodalDist θ (phaseAntipode θ) ^ 2 =
          antipodalDist θ z ^ 2 + antipodalDist (phaseAntipode θ) z ^ 2
        rw [antipodalDist_phaseAntipode, one_pow, antipodalDist_sq_add_phaseAntipode_sq]
  have h_res :=
    @noMeasEMSE_of_isAntipodalMeasure_pseudo ℝ pseudoMetricSpaceAntipodalReal
      measurableSpaceAntipodalReal
      (@BorelSpace.mk ℝ pseudoMetricSpaceAntipodalReal.toUniformSpace.toTopologicalSpace
        measurableSpaceAntipodalReal rfl)
      phaseAntipode hτ hpair 1
      antipodalDist_phaseAntipode π hπ p ‹_›
  have hdist : @dist ℝ pseudoMetricSpaceAntipodalReal.toDist = antipodalDist := rfl
  rw [hdist, one_pow] at h_res
  exact h_res

/-- On any Borel antipodal metric space `M` with antipodal distance `d`, the expected squared
distance `∫ θ, dist θ θ_hat ^ 2 ∂π` under any antipodal probability measure `π` equals
`d ^ 2 / 2` for every fixed estimate `θ_hat : M`. -/
theorem integral_dist_sq_of_isAntipodalMeasure {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M) {d : ℝ}
    (hd : ∀ x : M, dist x (hM.antipode x) = d) {π : MeasureTheory.Measure M}
    (hπ : IsAntipodalMeasure hM.antipode π) (θ_hat : M) :
    ∫ θ, dist θ θ_hat ^ 2 ∂π = d ^ 2 / 2 :=
  integral_dist_sq_of_isAntipodalMeasure_pseudo hM.isometry_antipode.continuous.measurable
    hM.isAntipodalPair_antipode hd hπ θ_hat

/-- On a Borel antipodal metric space `M` of diameter `d`, for any probability measure `p` on `M`
and any parameter `θ : M`, the sum of `measureMSE dist p` at `θ` and at `hM.antipode θ` equals
`d ^ 2`. -/
theorem measureMSE_add_antipode_eq {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hM : IsAntipodalSpace M) {d : ℝ}
    (hd : ∀ x : M, dist x (hM.antipode x) = d) (p : MeasureTheory.Measure M)
    [MeasureTheory.IsProbabilityMeasure p] (θ : M) :
    measureMSE dist p θ + measureMSE dist p (hM.antipode θ) = d ^ 2 :=
  measureMSE_add_antipode_eq_pseudo hM.isAntipodalPair_antipode hd p θ

/-- Measure-theoretic outer-`π` inner-`p` no-measurement bound on a Borel antipodal metric space
`M` of diameter `d`: for any antipodal probability measure `π` and any probability measure `p` on
`M`, `noMeasEMSE dist π p = d ^ 2 / 2`. -/
theorem noMeasEMSE_of_isAntipodalMeasure {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M) {d : ℝ}
    (hd : ∀ x : M, dist x (hM.antipode x) = d) {π : MeasureTheory.Measure M}
    (hπ : IsAntipodalMeasure hM.antipode π) (p : MeasureTheory.Measure M)
    [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE dist π p = d ^ 2 / 2 :=
  noMeasEMSE_of_isAntipodalMeasure_pseudo hM.isometry_antipode.continuous.measurable
    hM.isAntipodalPair_antipode hd hπ p

/-- Diameter-form counterpart of `integral_dist_sq_of_isAntipodalMeasure`: on any Borel antipodal
metric space `M`, the antipodal distance is automatically `Metric.diam Set.univ`, so no external
diameter parameter `d` is needed. -/
theorem integral_dist_sq_of_isAntipodalMeasure_diam {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure hM.antipode π) (θ_hat : M) :
    ∫ θ, dist θ θ_hat ^ 2 ∂π = Metric.diam (Set.univ : Set M) ^ 2 / 2 :=
  integral_dist_sq_of_isAntipodalMeasure hM
    (fun x ↦ ((hM.isAntipodalPair_antipode x).diam_univ_eq hM).symm) hπ θ_hat

/-- Diameter-form Theorem 1: on any Borel antipodal metric space `M`, for any
antipodal probability measure `π` and any `θ`-independent probability measure `p` on `M`,
`noMeasEMSE dist π p = Metric.diam Set.univ ^ 2 / 2`. -/
theorem noMeasEMSE_of_isAntipodalMeasure_diam {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure hM.antipode π)
    (p : MeasureTheory.Measure M) [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE dist π p = Metric.diam (Set.univ : Set M) ^ 2 / 2 :=
  noMeasEMSE_of_isAntipodalMeasure hM
    (fun x ↦ ((hM.isAntipodalPair_antipode x).diam_univ_eq hM).symm) hπ p

/-- Specialization of `noMeasEMSE_of_isAntipodalMeasure_diam` to `PhaseCircle` (`d = 1`). -/
theorem noMeasEMSE_phaseCircle_eq_half {π : MeasureTheory.Measure PhaseCircle}
    (hπ : IsAntipodalMeasure PhaseCircle.antipode π) (p : MeasureTheory.Measure PhaseCircle)
    [MeasureTheory.IsProbabilityMeasure p] :
    noMeasEMSE dist π p = 1 / 2 := by
  have hπ' : IsAntipodalMeasure isAntipodalSpace_phaseCircle.antipode π := by
    rwa [funext isAntipodalSpace_phaseCircle_antipode_eq]
  rw [noMeasEMSE_of_isAntipodalMeasure_diam isAntipodalSpace_phaseCircle hπ' p, diam_phaseCircle]
  norm_num

/-- Parameter-independent kernel bridge for continuous antipodal densities on `[0, 2)`: any
`IsNoHiddenInfoEstimator` probability kernel `p` on `ℝ` achieves expected mean squared antipodal
error `1 / 2`. -/
theorem measureEMSE_of_isNoHiddenInfoEstimator_withDensity_eq_half {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) {p : ℝ → MeasureTheory.Measure ℝ}
    (hp : IsNoHiddenInfoEstimator p) [∀ θ, MeasureTheory.IsProbabilityMeasure (p θ)] :
    measureEMSE antipodalDist
      ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
        (fun θ ↦ ENNReal.ofReal (π θ))) p = 1 / 2 := by
  rw [measureEMSE_of_isNoHiddenInfoEstimator antipodalDist _ hp 0]
  exact noMeasEMSE_withDensity_antipodalDist_eq_half hπ (p 0)

/-- Parameter-independent kernel bridge on `PhaseCircle`: for any antipodal probability measure
`π` and any `IsNoHiddenInfoEstimator` probability kernel `p`, `measureEMSE dist π p = 1 / 2`. -/
theorem measureEMSE_of_isNoHiddenInfoEstimator_phaseCircle_eq_half
    {π : MeasureTheory.Measure PhaseCircle}
    (hπ : IsAntipodalMeasure PhaseCircle.antipode π)
    {p : PhaseCircle → MeasureTheory.Measure PhaseCircle}
    (hp : IsNoHiddenInfoEstimator p) [∀ θ, MeasureTheory.IsProbabilityMeasure (p θ)] :
    measureEMSE dist π p = 1 / 2 := by
  have hne : (Set.univ : Set PhaseCircle).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      have h1 : π Set.univ = 1 := hπ.1.measure_univ
      rw [h, MeasureTheory.measure_empty] at h1
      exact zero_ne_one h1
  rcases hne with ⟨θ₀, -⟩
  rw [measureEMSE_of_isNoHiddenInfoEstimator dist π hp θ₀]
  exact noMeasEMSE_phaseCircle_eq_half hπ (p θ₀)

/-- Parameter-independent kernel bridge on any Borel antipodal metric space `M`: for any antipodal
probability measure `π` and any `IsNoHiddenInfoEstimator` probability kernel `p`,
`measureEMSE dist π p = Metric.diam Set.univ ^ 2 / 2`. -/
theorem measureEMSE_of_isNoHiddenInfoEstimator_diam_eq {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure hM.antipode π)
    {p : M → MeasureTheory.Measure M} (hp : IsNoHiddenInfoEstimator p)
    [∀ θ, MeasureTheory.IsProbabilityMeasure (p θ)] :
    measureEMSE dist π p = Metric.diam (Set.univ : Set M) ^ 2 / 2 := by
  have hne : (Set.univ : Set M).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      have h1 : π Set.univ = 1 := hπ.1.measure_univ
      rw [h, MeasureTheory.measure_empty] at h1
      exact zero_ne_one h1
  rcases hne with ⟨θ₀, -⟩
  rw [measureEMSE_of_isNoHiddenInfoEstimator dist π hp θ₀]
  exact noMeasEMSE_of_isAntipodalMeasure_diam hM hπ (p θ₀)

/-- Unconditional non-degenerate joint-hypothesis witness instantiating both
`measureEMSE_of_isNoHiddenInfoEstimator_withDensity_eq_half` (with continuous uniform prior
`π_real = 1 / 2` and non-atomic uniform estimator kernel `p_real` on `[0, 2)`) and
`measureEMSE_of_isNoHiddenInfoEstimator_phaseCircle_eq_half` (with the two-point uniform antipodal
Dirac mixture `π_pc` and estimator kernel `p_pc` on `PhaseCircle`). -/
theorem isNoHiddenInfoEstimator_antipodal_witness :
    let π_real : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let p_real : ℝ → MeasureTheory.Measure ℝ :=
      fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)
    let x₀ : PhaseCircle := PhaseCircle.mk 0 ⟨le_rfl, by norm_num⟩
    let π_pc : MeasureTheory.Measure PhaseCircle :=
      ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x₀ +
        ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x₀.antipode
    let p_pc : PhaseCircle → MeasureTheory.Measure PhaseCircle := fun _ ↦ π_pc
    IsContinuousAntipodalPrior π_real ∧
      IsNoHiddenInfoEstimator p_real ∧
      (∀ θ : ℝ, MeasureTheory.IsProbabilityMeasure (p_real θ)) ∧
      measureEMSE antipodalDist
        ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
          (fun θ ↦ ENNReal.ofReal (π_real θ))) p_real = 1 / 2 ∧
      IsAntipodalMeasure PhaseCircle.antipode π_pc ∧
      IsNoHiddenInfoEstimator p_pc ∧
      (∀ θ : PhaseCircle, MeasureTheory.IsProbabilityMeasure (p_pc θ)) ∧
      measureEMSE dist π_pc p_pc = 1 / 2 := by
  dsimp only
  let π_real : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let p_real : ℝ → MeasureTheory.Measure ℝ :=
    fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)
  let x₀ : PhaseCircle := PhaseCircle.mk 0 ⟨le_rfl, by norm_num⟩
  let π_pc : MeasureTheory.Measure PhaseCircle :=
    ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x₀ +
      ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac x₀.antipode
  let p_pc : PhaseCircle → MeasureTheory.Measure PhaseCircle := fun _ ↦ π_pc
  have hπ_real : IsContinuousAntipodalPrior π_real := isContinuousAntipodalPrior_const_half
  have hp_real : IsNoHiddenInfoEstimator p_real := (isNoHiddenInfoEstimator_iff _).mpr fun _ _ ↦ rfl
  have hp_real_prob0 : MeasureTheory.IsProbabilityMeasure (p_real 0) := by
    refine ⟨?_⟩
    change (ENNReal.ofReal (1 / 2 : ℝ) •
      MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)) Set.univ = 1
    rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ico, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hp_real_prob : ∀ θ : ℝ, MeasureTheory.IsProbabilityMeasure (p_real θ) :=
    fun _ ↦ hp_real_prob0
  have h_emse_real :
      measureEMSE antipodalDist
        ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity
          (fun θ ↦ ENNReal.ofReal (π_real θ))) p_real = 1 / 2 :=
    @measureEMSE_of_isNoHiddenInfoEstimator_withDensity_eq_half π_real hπ_real p_real hp_real
      hp_real_prob
  have hπ_pc : IsAntipodalMeasure PhaseCircle.antipode π_pc :=
    isAntipodalMeasure_phaseCircle_zero_one
  have hp_pc : IsNoHiddenInfoEstimator p_pc := (isNoHiddenInfoEstimator_iff _).mpr fun _ _ ↦ rfl
  have hp_pc_prob0 : MeasureTheory.IsProbabilityMeasure (p_pc x₀) := hπ_pc.1
  have hp_pc_prob : ∀ θ : PhaseCircle, MeasureTheory.IsProbabilityMeasure (p_pc θ) :=
    fun _ ↦ hp_pc_prob0
  have h_emse_pc : measureEMSE dist π_pc p_pc = 1 / 2 :=
    @measureEMSE_of_isNoHiddenInfoEstimator_phaseCircle_eq_half π_pc hπ_pc p_pc hp_pc hp_pc_prob
  exact ⟨hπ_real, hp_real, hp_real_prob, h_emse_real, hπ_pc, hp_pc, hp_pc_prob, h_emse_pc⟩

/-! ### 4. Arbitrary Non-Measurable Estimators and Deterministic Sequential Selection -/

/-- For any probability space `(Ω, μ)`, any continuous antipodal prior `π`, and any (not
necessarily measurable) estimator function `g : Ω → ℝ`, the expected prior-averaged squared
antipodal error over `ω` equals `1 / 2` since the inner expectation is identically `1 / 2`. -/
theorem no_measurement_arbitrary_estimator_map {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {π : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π) (g : Ω → ℝ) :
    ∫ ω, (∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ (g ω) ^ 2) ∂μ = 1 / 2 := by
  simp_rw [continuous_antipodal_mse_eq_half hπ]; simp

/-- Discrete-prior counterpart of `no_measurement_arbitrary_estimator_map` for any (not
necessarily measurable) estimator map `g : Ω → ℝ`. -/
theorem no_measurement_arbitrary_estimator_map_discrete {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {S : Finset ℝ} {π : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π) (g : Ω → ℝ) :
    ∫ ω, (∑ θ ∈ S, π θ * antipodalDist θ (g ω) ^ 2) ∂μ = 1 / 2 := by
  simp_rw [discrete_antipodal_mse_eq_half hπ]; simp

/-- General Borel antipodal pseudo-metric space counterpart of
`no_measurement_arbitrary_estimator_map` for any (not necessarily measurable) estimator map
`g : Ω → M`. -/
theorem no_measurement_arbitrary_estimator_map_measure_pseudo {Ω M : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M] {τ : M → M} (hτ : Measurable τ)
    (hpair : ∀ x : M, IsAntipodalPair x (τ x)) {d : ℝ} (hd : ∀ x : M, dist x (τ x) = d)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure τ π) (g : Ω → M) :
    ∫ ω, (∫ θ, dist θ (g ω) ^ 2 ∂π) ∂μ = d ^ 2 / 2 := by
  simp_rw [integral_dist_sq_of_isAntipodalMeasure_pseudo hτ hpair hd hπ]; simp

/-- General Borel antipodal metric space counterpart of `no_measurement_arbitrary_estimator_map`
for any (not necessarily measurable) estimator map `g : Ω → M`. -/
theorem no_measurement_arbitrary_estimator_map_measure {Ω M : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M)
    {d : ℝ} (hd : ∀ x : M, dist x (hM.antipode x) = d) {π : MeasureTheory.Measure M}
    (hπ : IsAntipodalMeasure hM.antipode π) (g : Ω → M) :
    ∫ ω, (∫ θ, dist θ (g ω) ^ 2 ∂π) ∂μ = d ^ 2 / 2 :=
  no_measurement_arbitrary_estimator_map_measure_pseudo μ
    hM.isometry_antipode.continuous.measurable hM.isAntipodalPair_antipode hd hπ g

/-- Diameter-form counterpart of `no_measurement_arbitrary_estimator_map_measure` for any (not
necessarily measurable) estimator map `g : Ω → M`. -/
theorem no_measurement_arbitrary_estimator_map_measure_diam {Ω M : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsAntipodalSpace M)
    {π : MeasureTheory.Measure M} (hπ : IsAntipodalMeasure hM.antipode π) (g : Ω → M) :
    ∫ ω, (∫ θ, dist θ (g ω) ^ 2 ∂π) ∂μ = Metric.diam (Set.univ : Set M) ^ 2 / 2 := by
  simp_rw [integral_dist_sq_of_isAntipodalMeasure_diam hM hπ]; simp

/-- If a deterministic `n`-round (`0 < n`) phase selection sequence `θ_seq : Fin n → ℝ` takes
values in `S` and selects each `θ ∈ S` with empirical frequency `π θ`, then the `n`-round
average of any function `f : ℝ → ℝ` equals its prior expectation `∑ θ ∈ S, π θ * f θ`. -/
theorem sequential_selection_average_eq {n : ℕ} (hn : 0 < n) {S : Finset ℝ} {π : ℝ → ℝ}
    {θ_seq : Fin n → ℝ} (h_mem : ∀ i : Fin n, θ_seq i ∈ S)
    (h_freq : ∀ θ ∈ S,
      ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) / (n : ℝ) = π θ)
    (f : ℝ → ℝ) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, f (θ_seq i) = ∑ θ ∈ S, π θ * f θ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [inv_mul_eq_iff_eq_mul₀ hn_ne,
    (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ h_mem i) _).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  have h_card : ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) = π θ * (n : ℝ) :=
    (div_eq_iff hn_ne).mp (h_freq θ hθ)
  calc
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ), f (θ_seq i) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ), f θ :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) * f θ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n : ℝ) * (π θ * f θ) := by rw [h_card]; ring

/-- Any deterministic `n`-round (`0 < n`) phase selection sequence `θ_seq : Fin n → ℝ` whose
empirical frequencies match a discrete antipodal prior `(S, π)` yields an `n`-round average mean
squared antipodal error of `1 / 2` for every `θ`-independent estimator `(T, p)`. -/
theorem sequential_no_measurement_antipodal_emse {n : ℕ} (hn : 0 < n) {S T : Finset ℝ}
    {π p : ℝ → ℝ} {θ_seq : Fin n → ℝ} (hπ : IsDiscreteAntipodalPrior S π)
    (hp : ∑ θ_hat ∈ T, p θ_hat = 1) (h_mem : ∀ i : Fin n, θ_seq i ∈ S)
    (h_freq : ∀ θ ∈ S,
      ((Finset.univ.filter (fun i : Fin n ↦ θ_seq i = θ)).card : ℝ) / (n : ℝ) = π θ) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, (∑ θ_hat ∈ T, p θ_hat * antipodalDist (θ_seq i) θ_hat ^ 2) =
      1 / 2 := by
  rw [sequential_selection_average_eq hn h_mem h_freq
    (fun θ ↦ ∑ θ_hat ∈ T, p θ_hat * antipodalDist θ θ_hat ^ 2)]
  exact no_measurement_antipodal_emse_discrete hπ hp

end Papers.arxiv_2603_00401
