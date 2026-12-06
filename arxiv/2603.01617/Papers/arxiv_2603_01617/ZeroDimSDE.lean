module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmarco Del Sarto, Franco Flandoli, Marta
   Lenzi, "A Multiplicative-Noise Mechanism for Variability Amplification under Radiative
   Forcing in an Arctic Energy-Balance Model", arXiv:2603.01617 (v1),
   https://arxiv.org/abs/2603.01617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ControlledSDE
public import Papers.arxiv_2603_01617.ZeroDimEBM

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

/-!
# Global Strong `L²` Well-Posedness and Stationary Variance for the 0D Anomaly SDE

This module completes the strong `L²` Itô SDE well-posedness and stationary-variance analysis for
Section 1 (`\label{sec: one}`) of Del Sarto, Flandoli, and Lenzi (`arXiv:2603.01617v1`) under
standard Lean axioms:

1. **Global strong `L²` existence and pathwise uniqueness (`\label{eq: linear EBM}`)**:
   verifies the global Lipschitz condition `IsLipschitzBrownianSDECoeff` for the linearised 0D
   energy-balance anomaly drift `-b x` and multiplicative diffusion `√τ (σ₀ + σ₁ x)` for
   arbitrary real parameters `τ b σ₀ σ₁ y₀ : ℝ` (including `σ₁ ≠ 0`), defines the canonical
   strongly predictable solution `zeroDimAnomalySolution`, and establishes existence
   (`exists_isZeroDimAnomalySolution`) and pathwise uniqueness up to indistinguishability
   (`isZeroDimAnomalySolution_indist`, `existsUnique_isZeroDimAnomalySolution`).
2. **Unconditional moment evolution, stationary variance (`\label{prop: stationary variance}`),
   and radiative forcing sensitivity (`\label{prop: variance derivative}`)**:
   discharges all unconstructed solution hypotheses from `Papers.arxiv_2603_01617.ZeroDimEBM`
   for `zeroDimAnomalySolution`, couples the asymptotic second moment directly to
   `zeroDimStationaryVar` at `T^{*,λ} = iceSensitiveEquilibriumTemp ...` together with
   `Var_∞'(λ) > 0`, and constructs an explicit `[Nontrivial]` witness on `SingleWienerSpace`
   in the Arctic Sellers parameter regime with `σ₁ > 0`.

## Main declarations

* `Papers.arxiv_2603_01617.zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.zeroDimAnomalySolution_def`,
  `Papers.arxiv_2603_01617.isStronglyPredictable_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.stronglyAdapted_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.ae_continuous_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.zeroDimAnomalySolution_zero_ae_eq`,
  `Papers.arxiv_2603_01617.memLp_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.isZeroDimAnomalySolution_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.exists_isZeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.isZeroDimAnomalySolution_indist`,
  `Papers.arxiv_2603_01617.indist_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.existsUnique_isZeroDimAnomalySolution`
* `Papers.arxiv_2603_01617.integral_zeroDimAnomalySolution_eq`,
  `Papers.arxiv_2603_01617.integral_zeroDimAnomalySolution_eq_zero`,
  `Papers.arxiv_2603_01617.tendsto_integral_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.integral_sq_zeroDimAnomalySolution_eq`,
  `Papers.arxiv_2603_01617.tendsto_integral_sq_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.tendsto_integral_and_sq_zeroDimAnomalySolution`,
  `Papers.arxiv_2603_01617.tendsto_integral_sq_zeroDimAnomalySolution_equilibrium`,
  `Papers.arxiv_2603_01617.zeroDimStationaryVar_eq_lim_and_deriv_pos`,
  `Papers.arxiv_2603_01617.exists_nontrivial_zeroDimAnomaly_witness`

## Source correspondence

* `main8.tex` (`arXiv:2603.01617v1`, Section 1):
  `\label{eq: linear EBM}`, `\label{eq: ODE mean temperature anomaly}`,
  `\label{prop: stationary variance}`, `\label{prop: variance derivative}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_01617

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Global Strong `L²` Well-Posedness of the Linearised 0D Anomaly SDE -/

section WellPosedness

private lemma isLipschitzBrownianSDECoeff_zeroDim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (τ b σ₀ σ₁ : ℝ) :
    IsLipschitzBrownianSDECoeff ℱ P (fun _ _ x ↦ -b * x)
      (fun _ _ x ↦ Real.sqrt τ * (σ₀ + σ₁ * x)) := by
  rw [isLipschitzBrownianSDECoeff_iff]
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    brownianIntegrable_of_bound stronglyMeasurable_const (K := 0) (fun _ _ ↦ by simp),
    brownianIntegrable_of_bound stronglyMeasurable_const
      (K := |Real.sqrt τ * σ₀|) (fun _ _ ↦ by simp),
    fun _ ↦ ⟨max |b| |Real.sqrt τ * σ₁|,
      le_trans (abs_nonneg b) (le_max_left _ _), fun _ _ _ x y ↦ ⟨?_, ?_⟩⟩⟩
  · have hdiff : -b * x - -b * y = (-b) * (x - y) := by ring
    rw [hdiff, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have hdiff : Real.sqrt τ * (σ₀ + σ₁ * x) - Real.sqrt τ * (σ₀ + σ₁ * y) =
        (Real.sqrt τ * σ₁) * (x - y) := by ring
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Canonical strong `L²` solution `Y` of the linearised 0D energy-balance anomaly SDE
`dY_t = -b Y_t dt + √τ (σ₀ + σ₁ Y_t) dW_t` with deterministic initial value `Y_0 = y₀`
(`main8.tex:1020`, `\label{eq: linear EBM}`). -/
def zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ b σ₀ σ₁ y₀ : ℝ) : ℝ≥0 → Ω → ℝ :=
  strongBrownianSDESolution hW (fun _ ↦ y₀) (fun _ _ x ↦ -b * x)
    (fun _ _ x ↦ Real.sqrt τ * (σ₀ + σ₁ * x))

private theorem zeroDimAnomalySolution_eq_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ b σ₀ σ₁ y₀ : ℝ) :
    zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ =
      strongBrownianSDESolution hW (fun _ ↦ y₀) (fun _ _ x ↦ -b * x)
        (fun _ _ x ↦ Real.sqrt τ * (σ₀ + σ₁ * x)) :=
  rfl

/-- Definitional unfolding for `zeroDimAnomalySolution`. -/
theorem zeroDimAnomalySolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ b σ₀ σ₁ y₀ : ℝ) :
    zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ =
      strongBrownianSDESolution hW (fun _ ↦ y₀) (fun _ _ x ↦ -b * x)
        (fun _ _ x ↦ Real.sqrt τ * (σ₀ + σ₁ * x)) :=
  zeroDimAnomalySolution_eq_aux hW τ b σ₀ σ₁ y₀

private lemma toStrongSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {τ b σ₀ σ₁ y₀ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (h : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y) :
    IsStrongBrownianSDESolution hW (fun _ ↦ y₀) (fun _ _ x ↦ -b * x)
      (fun _ _ x ↦ Real.sqrt τ * (σ₀ + σ₁ * x)) Y :=
  isStrongBrownianSDESolution_iff.mpr (isZeroDimAnomalySolution_iff.mp h)

private lemma ofStrongSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {τ b σ₀ σ₁ y₀ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (h : IsStrongBrownianSDESolution hW (fun _ ↦ y₀) (fun _ _ x ↦ -b * x)
      (fun _ _ x ↦ Real.sqrt τ * (σ₀ + σ₁ * x)) Y) :
    IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y :=
  isZeroDimAnomalySolution_iff.mpr (isStrongBrownianSDESolution_iff.mp h)

/-- `zeroDimAnomalySolution` is unconditionally strongly `ℱ`-predictable. -/
theorem isStronglyPredictable_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ b σ₀ σ₁ y₀ : ℝ) :
    IsStronglyPredictable ℱ (zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀) := by
  rw [zeroDimAnomalySolution_def]
  exact isStronglyPredictable_strongBrownianSDESolution hW _ _ _

/-- `zeroDimAnomalySolution` is unconditionally strongly `ℱ`-adapted. -/
theorem stronglyAdapted_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ b σ₀ σ₁ y₀ : ℝ) :
    StronglyAdapted ℱ (zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀) :=
  (isStronglyPredictable_zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀).stronglyAdapted

/-- Global strong `L²` existence (`main8.tex:1020`, `\label{eq: linear EBM}`): for arbitrary real
parameters `τ b σ₀ σ₁ y₀ : ℝ`, `zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀` is a strong `L²`
solution of the linearised 0D EBM anomaly SDE. -/
theorem isZeroDimAnomalySolution_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) :
    IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀
      (zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [zeroDimAnomalySolution_def]
  exact ofStrongSDESolution (isStrongBrownianSDESolution_strongBrownianSDESolution hW hc
    stronglyMeasurable_const (memLp_const y₀)
    (isLipschitzBrownianSDECoeff_zeroDim ℱ P τ b σ₀ σ₁))

/-- Almost-sure sample-path continuity of `zeroDimAnomalySolution`. -/
theorem ae_continuous_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ t ω) :=
  (toStrongSDESolution
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀)).ae_continuous

/-- At time `0`, `zeroDimAnomalySolution` agrees `P`-almost everywhere with `y₀`. -/
theorem zeroDimAnomalySolution_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) :
    zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ 0 =ᵐ[P] fun _ ↦ y₀ :=
  (toStrongSDESolution
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀)).zero_ae_eq hc

/-- Each time marginal of `zeroDimAnomalySolution` belongs to `L²(P)`. -/
theorem memLp_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) (t : ℝ≥0) :
    MemLp (zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ t) 2 P :=
  (toStrongSDESolution
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀)).memLp hc t

/-- Global existence of a strongly `ℱ`-predictable strong `L²` solution to the linearised 0D
EBM anomaly SDE for arbitrary real parameters `τ b σ₀ σ₁ y₀ : ℝ`. -/
theorem exists_isZeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Y ∧
      IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y :=
  ⟨zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀,
    isStronglyPredictable_zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀,
    isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀⟩

/-- Pathwise uniqueness up to indistinguishability for `IsZeroDimAnomalySolution` across
arbitrary real parameters `τ b σ₀ σ₁ y₀ : ℝ`. -/
theorem isZeroDimAnomalySolution_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ y₀ : ℝ} {Y₁ Y₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y₁)
    (h₂ : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y₂) :
    Y₁ ≡ᵐ[P] Y₂ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (toStrongSDESolution h₁).indist_of_coeff hc
    (isLipschitzBrownianSDECoeff_zeroDim ℱ P τ b σ₀ σ₁) (toStrongSDESolution h₂)

/-- Every strong `L²` solution `Y` of the linearised 0D EBM anomaly SDE is
`P`-indistinguishable from the canonical solution `zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀`. -/
theorem indist_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ b σ₀ σ₁ y₀ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y) :
    Y ≡ᵐ[P] zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ :=
  isZeroDimAnomalySolution_indist hc hY
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀)

/-- Pathwise well-posedness (global existence and uniqueness up to `P`-indistinguishability)
for the linearised 0D EBM anomaly SDE. -/
theorem existsUnique_isZeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y ∧
      ∀ Y' : ℝ≥0 → Ω → ℝ, IsZeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ Y' → Y' ≡ᵐ[P] Y :=
  ⟨zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀,
    isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀,
    fun _ hY' ↦ indist_zeroDimAnomalySolution hc hY'⟩

end WellPosedness

/-! ### 2. Unconditional Moment Evolution, Stationary Variance, and Radiative Forcing -/

section MomentsAndStationaryVariance

/-- Unconditional mean temperature anomaly evolution `E[Y_t] = exp(-b t) y₀` for
`zeroDimAnomalySolution` (`main8.tex:1052`). -/
theorem integral_zeroDimAnomalySolution_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ t ω ∂P = Real.exp (-b * (t : ℝ)) * y₀ :=
  integral_zeroDimAnomaly_eq hc
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀) t

/-- Unconditional zero-mean property `E[Y_t] = 0` when `y₀ = 0` (`main8.tex:1058`). -/
theorem integral_zeroDimAnomalySolution_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ : ℝ) (t : ℝ≥0) :
    ∫ ω, zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t ω ∂P = 0 :=
  integral_zeroDimAnomaly_eq_zero_of_init_zero hc
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ 0) t

/-- Unconditional asymptotic decay `lim_{t → ∞} E[Y_t] = 0` for `b > 0` (`main8.tex:1056`). -/
theorem tendsto_integral_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ y₀ : ℝ) (hb : 0 < b) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ ω, zeroDimAnomalySolution hW τ b σ₀ σ₁ y₀ t.toNNReal ω ∂P)
      Filter.atTop (nhds 0) :=
  tendsto_integral_zeroDimAnomaly hc
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ y₀) hb

/-- Unconditional exact second-moment evolution `E[Y_t²] = (τ σ₀² / α)(1 - exp(-α t))` for
`y₀ = 0`, `0 ≤ τ`, and `α = 2 b - τ σ₁² ≠ 0` (`main8.tex:1084`). -/
theorem integral_sq_zeroDimAnomalySolution_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ : ℝ) (hτ : 0 ≤ τ) (hα : 2 * b - τ * σ₁ ^ 2 ≠ 0) (t : ℝ≥0) :
    ∫ ω, (zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t ω) ^ 2 ∂P =
      (τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2)) *
        (1 - Real.exp (-(2 * b - τ * σ₁ ^ 2) * (t : ℝ))) :=
  integral_sq_zeroDimAnomaly_eq_of_init_zero hc
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ 0) hτ hα t

/-- **Proposition 1.3 (`main8.tex:1060`, `\label{prop: stationary variance}`, unconditional):**
When `0 ≤ τ` and `0 < 2 * b - τ * σ₁ ^ 2`, the second moment of the canonical zero-initial-value
linearised 0D EBM temperature anomaly `zeroDimAnomalySolution hW τ b σ₀ σ₁ 0` converges as
`t → ∞` to `τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2)`. -/
theorem tendsto_integral_sq_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ : ℝ) (hτ : 0 ≤ τ) (hα : 0 < 2 * b - τ * σ₁ ^ 2) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ ω, (zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t.toNNReal ω) ^ 2 ∂P)
      Filter.atTop (nhds (τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2))) :=
  tendsto_integral_sq_zeroDimAnomaly hc
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ 0) hτ hα

/-- Joint asymptotic mean-zero and stationary-variance convergence for the canonical
zero-initial-value solution `zeroDimAnomalySolution hW τ b σ₀ σ₁ 0` (`main8.tex:1056,1067`)
under `0 ≤ τ`, `0 < b`, and `0 < 2 * b - τ * σ₁ ^ 2`. -/
theorem tendsto_integral_and_sq_zeroDimAnomalySolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ b σ₀ σ₁ : ℝ) (hτ : 0 ≤ τ) (hb : 0 < b) (hα : 0 < 2 * b - τ * σ₁ ^ 2) :
    Filter.Tendsto
        (fun t : ℝ ↦ ∫ ω, zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t.toNNReal ω ∂P)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ ∫ ω, (zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t.toNNReal ω) ^ 2 ∂P)
        Filter.atTop (nhds (τ * σ₀ ^ 2 / (2 * b - τ * σ₁ ^ 2))) :=
  tendsto_integral_and_sq_zeroDimAnomaly hc
    (isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ 0) hτ hb hα

/-- Asymptotic stationary variance at the ice-sensitive equilibrium temperature
`T^{*,λ} = iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam`: the second moment of
`zeroDimAnomalySolution` with linearised coefficients `(b^λ, σ_0^λ, σ_1^λ)` converges as
`t → ∞` to `zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu T^{*,λ}` (`main8.tex:1060,1100`). -/
theorem tendsto_integral_sq_zeroDimAnomalySolution_equilibrium
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ Q r₀ r₁ βmin βmax Tl Tu lam : ℝ)
    (hτ : 0 ≤ τ)
    (hα : 0 < 2 * linearDriftRate Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam) -
      τ * (linearNoiseSlope βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam)) ^ 2) :
    let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
    let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
    let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
    let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ ω, (zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t.toNNReal ω) ^ 2 ∂P)
      Filter.atTop (nhds (zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu Tstar)) :=
  tendsto_integral_sq_zeroDimAnomalySolution hW hc τ _ _ _ hτ hα

/-- **Proposition 1.4 (`main8.tex:1093`, `\label{prop: variance derivative}`, coupled to
`zeroDimAnomalySolution`):** In the ice-sensitive regime `T^{*,λ} ∈ (T_l, T_u)` with
`0 < τ`, `0 < βmin < βmax`, `Tl < Tu`, `0 < b^λ`, and `0 < 2 b^λ - τ (σ_1^λ)²`, the second
moment of `zeroDimAnomalySolution` converges to `Var_∞(λ)` and `Var_∞'(λ) > 0`. -/
theorem zeroDimStationaryVar_eq_lim_and_deriv_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (τ Q r₀ r₁ βmin βmax Tl Tu lam : ℝ)
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hmem : iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam ∈ Set.Ioo Tl Tu)
    (hb : 0 < linearDriftRate Q r₁ βmin βmax Tl Tu
      (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam))
    (hα : 0 < 2 * linearDriftRate Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam) -
      τ * (linearNoiseSlope βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam)) ^ 2) :
    let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
    let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
    let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
    let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
    Filter.Tendsto
        (fun t : ℝ ↦ ∫ ω, (zeroDimAnomalySolution hW τ b σ₀ σ₁ 0 t.toNNReal ω) ^ 2 ∂P)
        Filter.atTop (nhds (zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu Tstar)) ∧
      0 < deriv (fun lam' ↦ zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu
          (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')) lam :=
  ⟨tendsto_integral_sq_zeroDimAnomalySolution_equilibrium hW hc τ Q r₀ r₁ βmin βmax Tl Tu lam
      hτ.le hα,
    zeroDimStationaryVar_deriv_pos hτ hβ₀ hβ hT hmem hb hα⟩

/-- Explicit `[Nontrivial]` witness on `SingleWienerSpace` (`stdWienerInfinitePi`,
`singleWienerFiltration`, `gluedWienerProcess`) in the Arctic Sellers parameter regime
(`Tl = 263`, `Tu = 300`, `βmin = 0.38`, `βmax = 0.70`, `r₁ = 2`, `Q = 100`, `τ = 1 / 365`,
`r₀ = -340`, `λ = 165`), jointly inhabiting `σ₁ > 0` (`σ₁ ≠ 0`),
`IsZeroDimAnomalySolution hW τ b σ₀ σ₁ 0 Y`, stationary variance convergence
`lim_{t → ∞} E[Y_t²] = Var_∞(λ)`, and strict variability amplification `Var_∞'(λ) > 0`. -/
theorem exists_nontrivial_zeroDimAnomaly_witness :
    let τ : ℝ := 1 / 365
    let Q : ℝ := 100
    let r₁ : ℝ := 2
    let βmin : ℝ := 0.38
    let βmax : ℝ := 0.70
    let Tl : ℝ := 263
    let Tu : ℝ := 300
    let r₀ : ℝ := -340
    let lam : ℝ := 165
    let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
    let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
    let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
    let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P) (Y : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      Tstar ∈ Set.Ioo Tl Tu ∧
      IsEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam Tstar ∧
      0 < b ∧
      0 < σ₁ ∧
      σ₁ ≠ 0 ∧
      0 < 2 * b - τ * σ₁ ^ 2 ∧
      IsStronglyPredictable ℱ Y ∧
      IsZeroDimAnomalySolution hW τ b σ₀ σ₁ 0 Y ∧
      Filter.Tendsto (fun t : ℝ ↦ ∫ ω, (Y t.toNNReal ω) ^ 2 ∂P)
        Filter.atTop (nhds (zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu Tstar)) ∧
      0 < deriv (fun lam' ↦ zeroDimStationaryVar τ Q r₁ βmin βmax Tl Tu
        (iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam')) lam := by
  let τ : ℝ := 1 / 365
  let Q : ℝ := 100
  let r₁ : ℝ := 2
  let βmin : ℝ := 0.38
  let βmax : ℝ := 0.70
  let Tl : ℝ := 263
  let Tu : ℝ := 300
  let r₀ : ℝ := -340
  let lam : ℝ := 165
  let Tstar := iceSensitiveEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam
  let b := linearDriftRate Q r₁ βmin βmax Tl Tu Tstar
  let σ₀ := linearNoiseConst βmin βmax Tl Tu Tstar
  let σ₁ := linearNoiseSlope βmin βmax Tl Tu Tstar
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  let Y := zeroDimAnomalySolution hW τ b σ₀ σ₁ 0
  have hnt : Nontrivial SingleWienerSpace :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩
  have hmem : Tstar ∈ Set.Ioo Tl Tu := by
    simp only [Tstar, iceSensitiveEquilibriumTemp_def, coAlbedoSlope_def, Set.mem_Ioo,
      Q, r₀, r₁, βmin, βmax, Tl, Tu, lam]
    constructor <;> norm_num
  have heq : IsEquilibriumTemp Q r₀ r₁ βmin βmax Tl Tu lam Tstar := by
    refine isEquilibriumTemp_iceSensitiveEquilibriumTemp ?_ hmem
    simp only [coAlbedoSlope_def, Q, r₁, βmin, βmax, Tl, Tu]; norm_num
  have hb : 0 < b := by
    dsimp only [b]
    rw [linearDriftRate_def, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2, coAlbedoSlope_def]
    dsimp only [Q, r₁, βmin, βmax, Tl, Tu]; norm_num
  have hσ₁ : 0 < σ₁ := by
    dsimp only [σ₁]
    rw [linearNoiseSlope_def, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2, coAlbedoSlope_def]
    dsimp only [βmin, βmax, Tl, Tu]; norm_num
  have hα : 0 < 2 * b - τ * σ₁ ^ 2 := by
    dsimp only [b, σ₁]
    rw [linearDriftRate_def, linearNoiseSlope_def, coAlbedoDeriv_of_mem_Ioo hmem.1 hmem.2,
      coAlbedoSlope_def]
    dsimp only [τ, Q, r₁, βmin, βmax, Tl, Tu]; norm_num
  have hcouple := zeroDimStationaryVar_eq_lim_and_deriv_pos hW hc τ Q r₀ r₁ βmin βmax Tl Tu lam
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem hb hα
  exact ⟨SingleWienerSpace, inferInstance, stdWienerInfinitePi, inferInstance,
    singleWienerFiltration, gluedWienerProcess, hW, Y, hnt, continuous_gluedWienerProcess,
    hmem, heq, hb, hσ₁, hσ₁.ne', hα,
    isStronglyPredictable_zeroDimAnomalySolution hW τ b σ₀ σ₁ 0,
    isZeroDimAnomalySolution_zeroDimAnomalySolution hW hc τ b σ₀ σ₁ 0,
    hcouple.1, hcouple.2⟩

end MomentsAndStationaryVariance

end Papers.arxiv_2603_01617

end
end
