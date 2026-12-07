module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25494.StochasticFramework
public import Papers.arxiv_2607_25494.GemmSafeguard

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Significant-Digit Perturbation Bias and Composition-Level Perturbation Gap

This module formalizes the local significant-digit estimator bias theorem, the composition-level
perturbation gap theorem over computational graphs, and a joint non-vacuity instantiation on a
two-layer ReLU MLP for Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning
Operators* (`arXiv:2607.25494v4`, Section 3.4):

1. **Effect on the significant-digit estimator**: `gemm_digit_bias` and `gemm_digit_bias_of_le`
   directly on `NFloat s`, together with active `s = 3` non-vacuity and hypothesis-sharpness
   witnesses (`gemm_digit_bias_witness_nfloat3`, `not_gemm_digit_bias_of_stdDev_eq_zero`,
   `not_gemm_digit_bias_of_repValue_eq_zero`).
2. **Composition-level perturbation gap**: `compIdealOutput`, `compSurrogateOutput`,
   `compGapError`, `compGapSampleBound`, `compGapAlpha`, `compGapGamma`, samplewise telescoping
   discrepancy bound `abs_compGapError_sample_le`, representative-mean gap bound
   `abs_compSurrogateOutput_repValue_sub_le`, error standard-deviation RMS bound
   `compGapError_stdDev_le`, and the composition significant-digit gap theorem
   `composition_perturbation_gap` on `CompGraph n` (along with its global `LipschitzWith`
   specialization `composition_perturbation_gap_of_lipschitzWith`).
3. **Joint non-vacuity instantiation on `twoLayerMlpGraph`**:
   `twoLayerMlpGraph_composition_gap_witness` instantiating the composition perturbation theorem
   directly on a concrete `s = 3` family of two-layer ReLU MLP executions (`d₀ = d₁ = 2`,
   `d₂ = 1`, `P = {1, 3}`, `‖L₂.weight‖ = 5`) with nonzero ideal spread, nonzero GEMM
   perturbations, and strictly shifted significant digits.

## Main declarations

- `Papers.arxiv_2607_25494.gemm_digit_bias`,
  `Papers.arxiv_2607_25494.gemm_digit_bias_of_le`,
  `Papers.arxiv_2607_25494.gemm_digit_bias_witness_nfloat3`,
  `Papers.arxiv_2607_25494.not_gemm_digit_bias_of_stdDev_eq_zero`,
  `Papers.arxiv_2607_25494.not_gemm_digit_bias_of_repValue_eq_zero`.
- `Papers.arxiv_2607_25494.compIdealOutput`, `Papers.arxiv_2607_25494.compSurrogateOutput`,
  `Papers.arxiv_2607_25494.compGapError`, `Papers.arxiv_2607_25494.compGapSampleBound`,
  `Papers.arxiv_2607_25494.compGapAlpha`, `Papers.arxiv_2607_25494.compGapGamma`,
  `Papers.arxiv_2607_25494.abs_compGapError_sample_le`,
  `Papers.arxiv_2607_25494.abs_compSurrogateOutput_repValue_sub_le`,
  `Papers.arxiv_2607_25494.compGapError_stdDev_le`,
  `Papers.arxiv_2607_25494.composition_perturbation_gap`,
  `Papers.arxiv_2607_25494.composition_perturbation_gap_of_lipschitzWith`,
  `Papers.arxiv_2607_25494.twoLayerMlpGraph_composition_gap_witness`.

## Source correspondence

- `main.tex` (`arXiv:2607.25494v4`, Section 3.4):
  - Theorem 2:
    `gemm_digit_bias`, `gemm_digit_bias_of_le`, `gemm_digit_bias_witness_nfloat3`,
    `not_gemm_digit_bias_of_stdDev_eq_zero`, and `not_gemm_digit_bias_of_repValue_eq_zero`.
  - Theorem 3:
    `compIdealOutput`, `compSurrogateOutput`, `compGapError`, `compGapSampleBound`,
    `compGapAlpha`, `compGapGamma`, `abs_compGapError_sample_le`,
    `abs_compSurrogateOutput_repValue_sub_le`, `compGapError_stdDev_le`,
    `composition_perturbation_gap`, `composition_perturbation_gap_of_lipschitzWith`, and
    `twoLayerMlpGraph_composition_gap_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint
open scoped NNReal

/-! ### 1. Effect on the Significant-Digit Estimator -/

section DigitBias

/-- **Effect on the significant-digit estimator**: for a stochastic scalar `Z : NFloat s` and
additive perturbation `E : NFloat s`, whenever `0 < τ`, `|E.repValue| < |Z.repValue|`, and
`E.stdDev < Z.stdDev`, the absolute shift in CESTAC significant digits is bounded by
`log₁₀((|Z.repValue| + |E.repValue|) / (|Z.repValue| - |E.repValue|)) +
log₁₀((Z.stdDev + E.stdDev) / (Z.stdDev - E.stdDev))`. -/
theorem gemm_digit_bias {s : ℕ} {τ : ℝ} (hτ : 0 < τ) (Z E : NFloat s)
    (hmean : |E.repValue| < |Z.repValue|) (hstd : E.stdDev < Z.stdDev) :
    |(⟨Z.samples + E.samples⟩ : NFloat s).digits τ - Z.digits τ| ≤
      Real.logb 10 ((|Z.repValue| + |E.repValue|) / (|Z.repValue| - |E.repValue|)) +
        Real.logb 10 ((Z.stdDev + E.stdDev) / (Z.stdDev - E.stdDev)) := by
  rw [NFloat.digits_def, NFloat.digits_def, NFloat.repValue_def, NFloat.repValue_def,
    NFloat.stdDev_def, NFloat.stdDev_def]
  rw [NFloat.repValue_def, NFloat.repValue_def] at hmean
  rw [NFloat.stdDev_def, NFloat.stdDev_def] at hstd
  exact abs_cestacDigits_sub_le Finset.univ hτ Z.samples E.samples hmean hstd

/-- **Majorized significant-digit bias bound on `NFloat s`**: if `0 < τ`,
`|E.repValue| ≤ α < |Z.repValue|`, and `E.stdDev ≤ γ < Z.stdDev`, then
`|(⟨Z.samples + E.samples⟩ : NFloat s).digits τ - Z.digits τ| ≤
log₁₀((|Z.repValue| + α) / (|Z.repValue| - α)) + log₁₀((Z.stdDev + γ) / (Z.stdDev - γ))`. -/
theorem gemm_digit_bias_of_le {s : ℕ} {τ : ℝ} (hτ : 0 < τ) (Z E : NFloat s)
    {α γ : ℝ} (hmean_le : |E.repValue| ≤ α) (hmean_lt : α < |Z.repValue|)
    (hstd_le : E.stdDev ≤ γ) (hstd_lt : γ < Z.stdDev) :
    |(⟨Z.samples + E.samples⟩ : NFloat s).digits τ - Z.digits τ| ≤
      Real.logb 10 ((|Z.repValue| + α) / (|Z.repValue| - α)) +
        Real.logb 10 ((Z.stdDev + γ) / (Z.stdDev - γ)) := by
  rw [NFloat.digits_def, NFloat.digits_def, NFloat.repValue_def, NFloat.stdDev_def]
  rw [NFloat.repValue_def] at hmean_le hmean_lt
  rw [NFloat.stdDev_def] at hstd_le hstd_lt
  exact abs_cestacDigits_sub_le_of_le Finset.univ hτ Z.samples E.samples hmean_le hmean_lt
    hstd_le hstd_lt

/-- Concrete `s = 3` non-vacuity witness for `gemm_digit_bias` on `NFloat 3` (`Z = ⟨![9, 10, 11]⟩`,
`E = ⟨![0, 1 / 10, -1 / 10]⟩`, `τ = 1`). -/
theorem gemm_digit_bias_witness_nfloat3 :
    let Z : NFloat 3 := ⟨![9, 10, 11]⟩
    let E : NFloat 3 := ⟨![0, 1 / 10, -1 / 10]⟩
    Z.repValue = 10 ∧ Z.stdDev = 1 ∧ E.repValue = 0 ∧ E.stdDev = 1 / 10 ∧
      |E.repValue| < |Z.repValue| ∧ E.stdDev < Z.stdDev ∧
      0 < Z.digits 1 ∧ 0 < (⟨Z.samples + E.samples⟩ : NFloat 3).digits 1 ∧
      0 < |(⟨Z.samples + E.samples⟩ : NFloat 3).digits 1 - Z.digits 1| ∧
      |(⟨Z.samples + E.samples⟩ : NFloat 3).digits 1 - Z.digits 1| =
        Real.logb 10 (10 / Real.sqrt 91) ∧
      |(⟨Z.samples + E.samples⟩ : NFloat 3).digits 1 - Z.digits 1| ≤ Real.logb 10 (11 / 9) := by
  intro Z E
  have hw := cestacDigits_perturbation_witness_fin_three
  simpa only [Z, E, NFloat.repValue_def, NFloat.stdDev_def, NFloat.digits_def] using hw

/-- Sharpness witness for `E.stdDev < Z.stdDev` in `gemm_digit_bias`: when `Z = NFloat.ofReal 3 10`
(`Z.stdDev = 0`) and `E = ⟨![0, 1 / 10, -1 / 10]⟩`, `|E.repValue| < |Z.repValue|` holds while
`E.stdDev < Z.stdDev` and the digit-bias bound both fail. -/
theorem not_gemm_digit_bias_of_stdDev_eq_zero :
    let Z : NFloat 3 := NFloat.ofReal 3 10
    let E : NFloat 3 := ⟨![0, 1 / 10, -1 / 10]⟩
    Z.stdDev = 0 ∧ E.stdDev = 1 / 10 ∧ |E.repValue| < |Z.repValue| ∧
      ¬ E.stdDev < Z.stdDev ∧
      ¬ (|(⟨Z.samples + E.samples⟩ : NFloat 3).digits 1 - Z.digits 1| ≤
        Real.logb 10 ((|Z.repValue| + |E.repValue|) / (|Z.repValue| - |E.repValue|)) +
          Real.logb 10 ((Z.stdDev + E.stdDev) / (Z.stdDev - E.stdDev))) := by
  intro Z E
  have hw := not_abs_cestacDigits_sub_le_of_sampleStdDev_eq_zero
  simpa [Z, E, NFloat.ofReal_def, NFloat.repValue_def, NFloat.stdDev_def, NFloat.digits_def]
    using hw

/-- Sharpness witness for `|E.repValue| < |Z.repValue|` in `gemm_digit_bias`: when
`Z = ⟨![-1, 0, 1]⟩` (`Z.repValue = 0`) and `E = NFloat.ofReal 3 (1 / 10)`, `E.stdDev < Z.stdDev`
holds while `|E.repValue| < |Z.repValue|` and the digit-bias bound both fail. -/
theorem not_gemm_digit_bias_of_repValue_eq_zero :
    let Z : NFloat 3 := ⟨![-1, 0, 1]⟩
    let E : NFloat 3 := NFloat.ofReal 3 (1 / 10)
    Z.repValue = 0 ∧ Z.stdDev = 1 ∧ E.stdDev = 0 ∧ E.stdDev < Z.stdDev ∧
      ¬ |E.repValue| < |Z.repValue| ∧
      ¬ (|(⟨Z.samples + E.samples⟩ : NFloat 3).digits 1 - Z.digits 1| ≤
        Real.logb 10 ((|Z.repValue| + |E.repValue|) / (|Z.repValue| - |E.repValue|)) +
          Real.logb 10 ((Z.stdDev + E.stdDev) / (Z.stdDev - E.stdDev))) := by
  intro Z E
  have hw := not_abs_cestacDigits_sub_le_of_finsetSampleMean_eq_zero
  simpa [Z, E, NFloat.ofReal_def, NFloat.repValue_def, NFloat.stdDev_def, NFloat.digits_def]
    using hw

end DigitBias

/-! ### 2. Composition-Level Perturbation Gap -/

section CompositionGap

/-- Scalar ideal stochastic output `Y = (y^{(1)}, ..., y^{(s)})` extracted via `coord` at node `q`
from a sample-indexed family `G : Fin s → CompGraph n`. -/
def compIdealOutput {s n : ℕ} (G : Fin s → CompGraph n) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) : NFloat s where
  samples := fun i ↦ coord i ((G i).eval q)

/-- Definitional expansion of `compIdealOutput`. -/
theorem compIdealOutput_def {s n : ℕ} (G : Fin s → CompGraph n) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) :
    (compIdealOutput G q coord).samples = fun i ↦ coord i ((G i).eval q) := by rfl

@[simp, grind =]
theorem compIdealOutput_samples {s n : ℕ} (G : Fin s → CompGraph n) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) (i : Fin s) :
    (compIdealOutput G q coord).samples i = coord i ((G i).eval q) := by rfl

/-- Scalar surrogate stochastic output `Ỹ = (ỹ^{(1)}, ..., ỹ^{(s)})` extracted via `coord` at
node `q` after replacing operators on `P` by `opTilde`. -/
def compSurrogateOutput {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) : NFloat s where
  samples := fun i ↦ coord i ((G i).perturbedEval (opTilde i) P q)

/-- Definitional expansion of `compSurrogateOutput`. -/
theorem compSurrogateOutput_def {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) :
    (compSurrogateOutput G opTilde P q coord).samples =
      fun i ↦ coord i ((G i).perturbedEval (opTilde i) P q) := by rfl

@[simp, grind =]
theorem compSurrogateOutput_samples {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) (i : Fin s) :
    (compSurrogateOutput G opTilde P q coord).samples i =
      coord i ((G i).perturbedEval (opTilde i) P q) := by rfl

/-- Scalar samplewise discrepancy `E = Ỹ - Y` between surrogate and ideal composition outputs. -/
def compGapError {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) : NFloat s where
  samples := fun i ↦ coord i ((G i).perturbedEval (opTilde i) P q) - coord i ((G i).eval q)

/-- Definitional expansion of `compGapError`. -/
theorem compGapError_def {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) :
    (compGapError G opTilde P q coord).samples =
      fun i ↦ coord i ((G i).perturbedEval (opTilde i) P q) - coord i ((G i).eval q) := by rfl

@[simp, grind =]
theorem compGapError_samples {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) (i : Fin s) :
    (compGapError G opTilde P q coord).samples i =
      coord i ((G i).perturbedEval (opTilde i) P q) - coord i ((G i).eval q) := by rfl

private lemma compIdealOutput_add_compGapError {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) :
    (⟨(compIdealOutput G q coord).samples + (compGapError G opTilde P q coord).samples⟩ :
        NFloat s) =
      compSurrogateOutput G opTilde P q coord := by
  ext i; simp

private lemma compGapError_repValue_eq {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n)
    (coord : (i : Fin s) → (G i).Space q → ℝ) :
    (compGapError G opTilde P q coord).repValue =
      (compSurrogateOutput G opTilde P q coord).repValue -
        (compIdealOutput G q coord).repValue := by
  simp only [NFloat.repValue_def, ProbabilityTheory.finsetSampleMean_apply,
    compGapError_samples, compSurrogateOutput_samples, compIdealOutput_samples,
    Finset.sum_sub_distrib, sub_div]

/-- Per-sample telescoping perturbation bound `b_i = ∑ p ∈ P, L_p * ‖Δ_p^{(i)}‖`. -/
noncomputable def compGapSampleBound {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (L : Fin n → ℝ≥0) (i : Fin s) : ℝ :=
  ∑ p ∈ P, (L p : ℝ) * ‖(G i).stepJump (opTilde i) P p‖

/-- Definitional expansion of `compGapSampleBound`. -/
theorem compGapSampleBound_def {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (L : Fin n → ℝ≥0) (i : Fin s) :
    compGapSampleBound G opTilde P L i =
      ∑ p ∈ P, (L p : ℝ) * ‖(G i).stepJump (opTilde i) P p‖ := by rfl

/-- Representative-gap bound `α = (1 / s) ∑_{i=1}^s b_i`. -/
noncomputable def compGapAlpha {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (L : Fin n → ℝ≥0) : ℝ :=
  ProbabilityTheory.finsetSampleMean Finset.univ (compGapSampleBound G opTilde P L)

/-- Definitional expansion of `compGapAlpha`. -/
theorem compGapAlpha_def {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (L : Fin n → ℝ≥0) :
    compGapAlpha G opTilde P L =
      ProbabilityTheory.finsetSampleMean Finset.univ (compGapSampleBound G opTilde P L) := by rfl

/-- Bessel-normalized RMS bound `γ = √((1 / (s - 1)) ∑_{i=1}^s b_i^2)` on the composition gap
error standard deviation. -/
noncomputable def compGapGamma {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (L : Fin n → ℝ≥0) : ℝ :=
  Real.sqrt ((∑ i : Fin s, compGapSampleBound G opTilde P L i ^ 2) / ((s : ℝ) - 1))

/-- Definitional expansion of `compGapGamma`. -/
theorem compGapGamma_def {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (L : Fin n → ℝ≥0) :
    compGapGamma G opTilde P L =
      Real.sqrt ((∑ i : Fin s, compGapSampleBound G opTilde P L i ^ 2) / ((s : ℝ) - 1)) := by rfl

/-- Pointwise sample discrepancy bound `|(compGapError ...).samples i| ≤ compGapSampleBound ... i`
when for every `p ∈ P`, the composite downstream map at sample `i` to the selected scalar output
coordinate is locally `L p`-Lipschitz on `U p`. -/
theorem abs_compGapError_sample_le {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n) (coord : (i : Fin s) → (G i).Space q → ℝ)
    (L : Fin n → ℝ≥0) (i : Fin s) (U : (p : Fin n) → Set ((G i).Space p))
    (hmem₀ : ∀ p ∈ P, (G i).hybridEval (opTilde i) P p.1 p ∈ U p)
    (hmem₁ : ∀ p ∈ P, (G i).hybridEval (opTilde i) P (p.1 + 1) p ∈ U p)
    (hLip : ∀ p ∈ P,
      LipschitzOnWith (L p)
        (fun z ↦ coord i ((G i).downstreamEval (opTilde i) P p z q)) (U p)) :
    |(compGapError G opTilde P q coord).samples i| ≤ compGapSampleBound G opTilde P L i := by
  rw [compGapError_samples, compGapSampleBound_def, ← Real.norm_eq_abs]
  exact (G i).norm_map_perturbedEval_sub_eval_le (opTilde i) P q (coord i) L U hmem₀ hmem₁ hLip

/-- Representative-value perturbation gap bound: `|Ỹ.repValue - Y.repValue| ≤ α`. -/
theorem abs_compSurrogateOutput_repValue_sub_le {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n) (coord : (i : Fin s) → (G i).Space q → ℝ)
    (L : Fin n → ℝ≥0) (U : (i : Fin s) → (p : Fin n) → Set ((G i).Space p))
    (hmem₀ : ∀ i, ∀ p ∈ P, (G i).hybridEval (opTilde i) P p.1 p ∈ U i p)
    (hmem₁ : ∀ i, ∀ p ∈ P, (G i).hybridEval (opTilde i) P (p.1 + 1) p ∈ U i p)
    (hLip : ∀ i, ∀ p ∈ P,
      LipschitzOnWith (L p)
        (fun z ↦ coord i ((G i).downstreamEval (opTilde i) P p z q)) (U i p)) :
    |(compSurrogateOutput G opTilde P q coord).repValue -
        (compIdealOutput G q coord).repValue| ≤
      compGapAlpha G opTilde P L := by
  rw [← compGapError_repValue_eq, NFloat.repValue_def, compGapAlpha_def]
  exact abs_finsetSampleMean_le_of_abs_le fun i _ ↦
    abs_compGapError_sample_le G opTilde P q coord L i (U i) (hmem₀ i) (hmem₁ i) (hLip i)

/-- Bessel-normalized RMS bound on the composition gap error standard deviation: `E.stdDev ≤ γ`
for any sample count `s`. -/
theorem compGapError_stdDev_le {s n : ℕ} (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n) (coord : (i : Fin s) → (G i).Space q → ℝ)
    (L : Fin n → ℝ≥0) (U : (i : Fin s) → (p : Fin n) → Set ((G i).Space p))
    (hmem₀ : ∀ i, ∀ p ∈ P, (G i).hybridEval (opTilde i) P p.1 p ∈ U i p)
    (hmem₁ : ∀ i, ∀ p ∈ P, (G i).hybridEval (opTilde i) P (p.1 + 1) p ∈ U i p)
    (hLip : ∀ i, ∀ p ∈ P,
      LipschitzOnWith (L p)
        (fun z ↦ coord i ((G i).downstreamEval (opTilde i) P p z q)) (U i p)) :
    (compGapError G opTilde P q coord).stdDev ≤ compGapGamma G opTilde P L := by
  by_cases hs : 2 ≤ s
  · rw [NFloat.stdDev_def, compGapGamma_def]
    have hcard : 2 ≤ (Finset.univ : Finset (Fin s)).card := by simpa using hs
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sampleStdDev_le_rms_of_abs_le hcard fun i _ ↦
        abs_compGapError_sample_le G opTilde P q coord L i (U i) (hmem₀ i) (hmem₁ i) (hLip i)
  · have hs1 : s ≤ 1 := by omega
    rw [NFloat.stdDev_def, sampleStdDev_eq_zero_of_card_le_one (by simpa using hs1),
      compGapGamma_def]
    exact Real.sqrt_nonneg _

/-- **Composition-level perturbation gap**: on a sample-indexed family `G : Fin s → CompGraph n`
with perturbed operator subset `P`, output node `q`, scalar coordinate readout `coord`, and local
downstream `L p`-Lipschitz continuations `z ↦ coord i ((G i).downstreamEval (opTilde i) P p z q)`
on `U i p` containing both hybrid endpoints at every `p ∈ P`:
- the representative mean discrepancy is bounded by `α = compGapAlpha G opTilde P L`;
- the discrepancy standard deviation is bounded by `γ = compGapGamma G opTilde P L`;
- whenever `0 < τ`, `α < |Y.repValue|`, and `γ < Y.stdDev`, the CESTAC significant-digit gap
  satisfies
  `|Ỹ.digits τ - Y.digits τ| ≤ log₁₀((|Ȳ| + α)/(|Ȳ| - α)) + log₁₀((σ_Y + γ)/(σ_Y - γ))`. -/
theorem composition_perturbation_gap {s n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n) (coord : (i : Fin s) → (G i).Space q → ℝ)
    (L : Fin n → ℝ≥0) (U : (i : Fin s) → (p : Fin n) → Set ((G i).Space p))
    (hmem₀ : ∀ i, ∀ p ∈ P, (G i).hybridEval (opTilde i) P p.1 p ∈ U i p)
    (hmem₁ : ∀ i, ∀ p ∈ P, (G i).hybridEval (opTilde i) P (p.1 + 1) p ∈ U i p)
    (hLip : ∀ i, ∀ p ∈ P,
      LipschitzOnWith (L p)
        (fun z ↦ coord i ((G i).downstreamEval (opTilde i) P p z q)) (U i p))
    (hα : compGapAlpha G opTilde P L < |(compIdealOutput G q coord).repValue|)
    (hγ : compGapGamma G opTilde P L < (compIdealOutput G q coord).stdDev) :
    let Y := compIdealOutput G q coord
    let Ytilde := compSurrogateOutput G opTilde P q coord
    let E := compGapError G opTilde P q coord
    let α := compGapAlpha G opTilde P L
    let γ := compGapGamma G opTilde P L
    |Ytilde.repValue - Y.repValue| ≤ α ∧
      E.stdDev ≤ γ ∧
      |Ytilde.digits τ - Y.digits τ| ≤
        Real.logb 10 ((|Y.repValue| + α) / (|Y.repValue| - α)) +
          Real.logb 10 ((Y.stdDev + γ) / (Y.stdDev - γ)) := by
  intro Y Ytilde E α γ
  have hrep : |Ytilde.repValue - Y.repValue| ≤ α :=
    abs_compSurrogateOutput_repValue_sub_le G opTilde P q coord L U hmem₀ hmem₁ hLip
  have hEmean : |E.repValue| ≤ α := by rwa [compGapError_repValue_eq]
  have hEstd : E.stdDev ≤ γ :=
    compGapError_stdDev_le G opTilde P q coord L U hmem₀ hmem₁ hLip
  have hdig := gemm_digit_bias_of_le hτ Y E hEmean hα hEstd hγ
  rw [compIdealOutput_add_compGapError] at hdig
  exact ⟨hrep, hEstd, hdig⟩

/-- Global `LipschitzWith` specialization of `composition_perturbation_gap` over `Set.univ`. -/
theorem composition_perturbation_gap_of_lipschitzWith {s n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (G : Fin s → CompGraph n)
    (opTilde : (i : Fin s) → (v : Fin n) →
      ((u : {u : Fin n // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v)
    (P : Finset (Fin n)) (q : Fin n) (coord : (i : Fin s) → (G i).Space q → ℝ)
    (L : Fin n → ℝ≥0)
    (hLip : ∀ i, ∀ p ∈ P,
      LipschitzWith (L p) (fun z ↦ coord i ((G i).downstreamEval (opTilde i) P p z q)))
    (hα : compGapAlpha G opTilde P L < |(compIdealOutput G q coord).repValue|)
    (hγ : compGapGamma G opTilde P L < (compIdealOutput G q coord).stdDev) :
    let Y := compIdealOutput G q coord
    let Ytilde := compSurrogateOutput G opTilde P q coord
    let E := compGapError G opTilde P q coord
    let α := compGapAlpha G opTilde P L
    let γ := compGapGamma G opTilde P L
    |Ytilde.repValue - Y.repValue| ≤ α ∧
      E.stdDev ≤ γ ∧
      |Ytilde.digits τ - Y.digits τ| ≤
        Real.logb 10 ((|Y.repValue| + α) / (|Y.repValue| - α)) +
          Real.logb 10 ((Y.stdDev + γ) / (Y.stdDev - γ)) :=
  composition_perturbation_gap hτ G opTilde P q coord L (fun _ _ ↦ Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _)
    (fun i p hp ↦ (hLip i p hp).lipschitzOnWith) hα hγ

end CompositionGap

/-! ### 3. Joint Non-Vacuity Instantiation on `twoLayerMlpGraph` -/

section TwoLayerMlpWitness

open scoped Matrix.Norms.L2Operator

private lemma twoLayerMlpGraph_op_one' {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂)
    (u) (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 1) :
    (twoLayerMlpGraph x₀ L₁ L₂).op 1 u θ =
      WithLp.toLp 2 (θ.eval (u ⟨0, Nat.zero_lt_succ 0⟩).ofLp) := rfl

private lemma twoLayerMlpGraph_op_two' {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂)
    (u) (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 2) :
    (twoLayerMlpGraph x₀ L₁ L₂).op 2 u θ =
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
        (u ⟨1, Nat.lt_succ_self 1⟩).ofLp) := rfl

private lemma twoLayerMlpGraph_op_three' {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂)
    (u) (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 3) :
    (twoLayerMlpGraph x₀ L₁ L₂).op 3 u θ =
      WithLp.toLp 2 (θ.eval (u ⟨2, Nat.lt_succ_self 2⟩).ofLp) := rfl

private lemma norm_toLp2_first (a : ℝ) (v : Fin 2 → ℝ) (hv0 : v 0 = a) (hv1 : v 1 = 0) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [hv0, hv1, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]

private lemma norm_toLp1_first (a : ℝ) (v : Fin 1 → ℝ) (hv0 : v 0 = a) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [hv0, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma twoLayerMlp_perturbed_coord_eq (a s₁ s₃ : ℝ) (ha : 0 ≤ a + s₁)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx0 : x₀.ofLp 0 = a) (hx1 : x₀.ofLp 1 = 0)
    (shift₁ : EuclideanSpace ℝ (Fin 2)) (hs10 : shift₁.ofLp 0 = s₁) (hs11 : shift₁.ofLp 1 = 0)
    (shift₃ : EuclideanSpace ℝ (Fin 1)) (hs30 : shift₃.ofLp 0 = s₃) :
    let L₁ : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
    let L₂ : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of ![![5, 0]], 0⟩
    (WithLp.toLp 2 (L₂.eval (WithLp.toLp 2
      (NeuralNetwork.multidimAct NeuralNetwork.relu
        (L₁.eval x₀.ofLp + shift₁.ofLp))).ofLp) + shift₃).ofLp 0 =
      5 * (a + s₁) + s₃ := by
  intro L₁ L₂
  simp only [L₁, L₂, PiLp.add_apply, NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply, Pi.add_apply,
    add_zero, NeuralNetwork.multidimAct_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    one_mul, zero_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1, hs10, hs11, hs30]
  rw [NeuralNetwork.relu_eq_self_of_nonneg ha]

/-- **Joint non-vacuity instantiation on `twoLayerMlpGraph`**: instantiates
`composition_perturbation_gap_of_lipschitzWith` directly on a concrete `s = 3` family of two-layer
ReLU MLP graphs (`d₀ = d₁ = 2`, `d₂ = 1`, `P = {1, 3}`, `‖L₂.weight‖ = 5`) with input samples
`![9, 0]`, `![10, 0]`, `![11, 0]` (`Y.repValue = 50`, `Y.stdDev = 5`) and nontrivial GEMM
perturbations (`shift₁ = ![1/10, 0], ![-1/10, 0], ![2/10, 0]`; `shift₃ = ![1/10], ![-1/10],
![2/10]`), verifying all hypotheses (`0 < τ`, `α < |Y.repValue|`, `γ < Y.stdDev`, coordinate
downstream Lipschitzness) and strict nontriviality of every conclusion
(`0 < |Ỹ.repValue - Y.repValue|`, `0 < E.stdDev`, `0 < |Ỹ.digits 1 - Y.digits 1|`, and the
composition digit-gap bound). -/
theorem twoLayerMlpGraph_composition_gap_witness :
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![9, 0], WithLp.toLp 2 ![10, 0], WithLp.toLp 2 ![11, 0]]
    let L₁ : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
    let L₂ : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of ![![5, 0]], 0⟩
    let G : Fin 3 → CompGraph 4 := fun i ↦ twoLayerMlpGraph (x₀ i) L₁ L₂
    let shift₁ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 10, 0], WithLp.toLp 2 ![-1 / 10, 0], WithLp.toLp 2 ![2 / 10, 0]]
    let shift₃ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1 / 10], WithLp.toLp 2 ![-1 / 10], WithLp.toLp 2 ![2 / 10]]
    let opTilde : (i : Fin 3) → (v : Fin 4) →
        ((u : {u : Fin 4 // u < v}) → (G i).Space u.1) → (G i).State v → (G i).Space v :=
      fun i v ↦ match v with
        | ⟨0, _⟩ => (G i).op 0
        | ⟨1, _⟩ => fun u θ ↦ (G i).op 1 u θ + (show (G i).Space 1 from shift₁ i)
        | ⟨2, _⟩ => (G i).op 2
        | ⟨3, _⟩ => fun u θ ↦ (G i).op 3 u θ + (show (G i).Space 3 from shift₃ i)
    let P : Finset (Fin 4) := {1, 3}
    let coord : (i : Fin 3) → (G i).Space 3 → ℝ := fun _ v ↦ v.ofLp 0
    let L : Fin 4 → ℝ≥0 := twoLayerMlpLip L₁ L₂
    let Y := compIdealOutput G 3 coord
    let Ytilde := compSurrogateOutput G opTilde P 3 coord
    let E := compGapError G opTilde P 3 coord
    let α := compGapAlpha G opTilde P L
    let γ := compGapGamma G opTilde P L
    ‖L₂.weight‖ = 5 ∧
      Y.repValue = 50 ∧ Y.stdDev = 5 ∧
      α = 4 / 5 ∧ γ = Real.sqrt (27 / 25) ∧
      α < |Y.repValue| ∧ γ < Y.stdDev ∧
      E.repValue = 2 / 5 ∧ E.stdDev = Real.sqrt 21 / 5 ∧
      0 < |Ytilde.repValue - Y.repValue| ∧ |Ytilde.repValue - Y.repValue| ≤ α ∧
      0 < E.stdDev ∧ E.stdDev ≤ γ ∧
      0 < |Ytilde.digits 1 - Y.digits 1| ∧
      |Ytilde.digits 1 - Y.digits 1| ≤
        Real.logb 10 ((|Y.repValue| + α) / (|Y.repValue| - α)) +
          Real.logb 10 ((Y.stdDev + γ) / (Y.stdDev - γ)) := by
  intro x₀ L₁ L₂ G shift₁ shift₃ opTilde P coord L Y Ytilde E α γ
  have hW2_norm : ‖L₂.weight‖ = 5 := twoLayerMlpGraph_witness.1
  have hLip : ∀ i, ∀ p ∈ P,
      LipschitzWith (L p) (fun z ↦ coord i ((G i).downstreamEval (opTilde i) P p z 3)) :=
    fun i p _ ↦ lipschitzWith_coord_twoLayerMlpGraph_downstream (x₀ i) L₁ L₂ (opTilde i) P p 0
  have hy_samples : ∀ i : Fin 3, Y.samples i = 5 * ((x₀ i).ofLp 0) := by
    intro i
    rw [compIdealOutput_samples]
    change (((twoLayerMlpGraph (x₀ i) L₁ L₂).eval 3).ofLp 0) = _
    rw [(twoLayerMlpGraph_eval (x₀ i) L₁ L₂).2.2.2.1]
    simp only [L₁, L₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, Function.comp_apply, add_zero, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, one_mul, zero_mul]
    fin_cases i <;>
      (dsimp only [x₀]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero];
        rw [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)])
  have hy0 : Y.samples 0 = 45 := by rw [hy_samples 0]; simp [x₀]; norm_num
  have hy1 : Y.samples 1 = 50 := by rw [hy_samples 1]; simp [x₀]; norm_num
  have hy2 : Y.samples 2 = 55 := by rw [hy_samples 2]; simp [x₀]; norm_num
  have hYmean : Y.repValue = 50 := by
    rw [NFloat.repValue_def, ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three,
      hy0, hy1, hy2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hYstd : Y.stdDev = 5 := by
    rw [NFloat.stdDev_def, sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def,
      ← NFloat.repValue_def, hYmean, Fin.sum_univ_three, hy0, hy1, hy2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hj1 : ∀ i : Fin 3, ‖(G i).stepJump (opTilde i) P 1‖ = ‖shift₁ i‖ := by
    intro i; rw [CompGraph.stepJump_def]
    have hsub :
        opTilde i 1 (fun u ↦ (G i).hybridEval (opTilde i) P (1 : Fin 4).1 u.1) ((G i).theta 1) -
          (G i).op 1 (fun u ↦ (G i).hybridEval (opTilde i) P (1 : Fin 4).1 u.1) ((G i).theta 1) =
          (show (G i).Space 1 from shift₁ i) := by
      change ((G i).op 1 _ _ + (show (G i).Space 1 from shift₁ i)) - (G i).op 1 _ _ = _; abel
    rw [hsub]; rfl
  have hj3 : ∀ i : Fin 3, ‖(G i).stepJump (opTilde i) P 3‖ = ‖shift₃ i‖ := by
    intro i; rw [CompGraph.stepJump_def]
    have hsub :
        opTilde i 3 (fun u ↦ (G i).hybridEval (opTilde i) P (3 : Fin 4).1 u.1) ((G i).theta 3) -
          (G i).op 3 (fun u ↦ (G i).hybridEval (opTilde i) P (3 : Fin 4).1 u.1) ((G i).theta 3) =
          (show (G i).Space 3 from shift₃ i) := by
      change ((G i).op 3 _ _ + (show (G i).Space 3 from shift₃ i)) - (G i).op 3 _ _ = _; abel
    rw [hsub]; rfl
  have hs1_0 : ‖shift₁ 0‖ = 1 / 10 := by
    rw [show shift₁ 0 = WithLp.toLp 2 ![1 / 10, 0] from rfl,
      norm_toLp2_first (1 / 10) ![1 / 10, 0] rfl rfl]; norm_num
  have hs1_1 : ‖shift₁ 1‖ = 1 / 10 := by
    rw [show shift₁ 1 = WithLp.toLp 2 ![-1 / 10, 0] from rfl,
      norm_toLp2_first (-1 / 10) ![-1 / 10, 0] rfl rfl]; norm_num
  have hs1_2 : ‖shift₁ 2‖ = 2 / 10 := by
    rw [show shift₁ 2 = WithLp.toLp 2 ![2 / 10, 0] from rfl,
      norm_toLp2_first (2 / 10) ![2 / 10, 0] rfl rfl]; norm_num
  have hs3_0 : ‖shift₃ 0‖ = 1 / 10 := by
    rw [show shift₃ 0 = WithLp.toLp 2 ![1 / 10] from rfl,
      norm_toLp1_first (1 / 10) ![1 / 10] rfl]; norm_num
  have hs3_1 : ‖shift₃ 1‖ = 1 / 10 := by
    rw [show shift₃ 1 = WithLp.toLp 2 ![-1 / 10] from rfl,
      norm_toLp1_first (-1 / 10) ![-1 / 10] rfl]; norm_num
  have hs3_2 : ‖shift₃ 2‖ = 2 / 10 := by
    rw [show shift₃ 2 = WithLp.toLp 2 ![2 / 10] from rfl,
      norm_toLp1_first (2 / 10) ![2 / 10] rfl]; norm_num
  have hL1 : (L 1 : ℝ) = ‖L₂.weight‖ := by
    dsimp only [L]; rw [twoLayerMlpLip_def]; simp
  have hL3 : (L 3 : ℝ) = 1 := by
    dsimp only [L]; rw [twoLayerMlpLip_def]; simp
  have hb_eq : ∀ i : Fin 3,
      compGapSampleBound G opTilde P L i = 5 * ‖shift₁ i‖ + ‖shift₃ i‖ := by
    intro i; rw [compGapSampleBound_def]
    have hpair : ∑ p ∈ P, (L p : ℝ) * ‖(G i).stepJump (opTilde i) P p‖ =
        (L 1 : ℝ) * ‖(G i).stepJump (opTilde i) P 1‖ +
          (L 3 : ℝ) * ‖(G i).stepJump (opTilde i) P 3‖ := Finset.sum_pair (by decide)
    rw [hpair, hj1 i, hj3 i, hL1, hL3, hW2_norm, one_mul]
  have hb0 : compGapSampleBound G opTilde P L 0 = 3 / 5 := by rw [hb_eq 0, hs1_0, hs3_0]; norm_num
  have hb1 : compGapSampleBound G opTilde P L 1 = 3 / 5 := by rw [hb_eq 1, hs1_1, hs3_1]; norm_num
  have hb2 : compGapSampleBound G opTilde P L 2 = 6 / 5 := by rw [hb_eq 2, hs1_2, hs3_2]; norm_num
  have hα_eq : α = 4 / 5 := by
    rw [show α = compGapAlpha G opTilde P L from rfl, compGapAlpha_def,
      ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three, hb0, hb1, hb2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hγ_eq : γ = Real.sqrt (27 / 25) := by
    rw [show γ = compGapGamma G opTilde P L from rfl, compGapGamma_def, Fin.sum_univ_three,
      hb0, hb1, hb2]; norm_num
  have hα_lt : α < |Y.repValue| := by rw [hα_eq, hYmean]; norm_num
  have hγ_lt : γ < Y.stdDev := by
    rw [hγ_eq, hYstd, show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmain := composition_perturbation_gap_of_lipschitzWith zero_lt_one G opTilde P 3 coord L
    hLip hα_lt hγ_lt
  have hpert_val : ∀ i : Fin 3,
      (G i).perturbedEval (opTilde i) P 3 =
        WithLp.toLp 2 (L₂.eval (WithLp.toLp 2
          (NeuralNetwork.multidimAct NeuralNetwork.relu
            (L₁.eval (x₀ i).ofLp + (shift₁ i).ofLp))).ofLp) + shift₃ i := by
    intro i
    have hp0 : (G i).perturbedEval (opTilde i) P 0 = x₀ i := by
      rw [(G i).perturbedEval_of_not_mem (opTilde i) (by decide : (0 : Fin 4) ∉ P)]; rfl
    have hp1 : (G i).perturbedEval (opTilde i) P 1 =
        (show (G i).Space 1 from WithLp.toLp 2 (L₁.eval (x₀ i).ofLp) + shift₁ i) := by
      rw [(G i).perturbedEval_of_mem (opTilde i) (by decide : (1 : Fin 4) ∈ P)]
      change (G i).op 1 _ _ + (show (G i).Space 1 from shift₁ i) = _
      rw [twoLayerMlpGraph_op_one', show (G i).perturbedEval (opTilde i) P
        (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 4 // u < 1}).1 = x₀ i from hp0]
      rfl
    have hp2 : (G i).perturbedEval (opTilde i) P 2 =
        WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
          (L₁.eval (x₀ i).ofLp + (shift₁ i).ofLp)) := by
      rw [(G i).perturbedEval_of_not_mem (opTilde i) (by decide : (2 : Fin 4) ∉ P),
        twoLayerMlpGraph_op_two', show (G i).perturbedEval (opTilde i) P
          (⟨1, Nat.lt_succ_self 1⟩ : {u : Fin 4 // u < 2}).1 =
          (show (G i).Space 1 from WithLp.toLp 2 (L₁.eval (x₀ i).ofLp) + shift₁ i) from hp1]
      rfl
    rw [(G i).perturbedEval_of_mem (opTilde i) (by decide : (3 : Fin 4) ∈ P)]
    change (G i).op 3 _ _ + (show (G i).Space 3 from shift₃ i) = _
    rw [twoLayerMlpGraph_op_three', show (G i).perturbedEval (opTilde i) P
      (⟨2, Nat.lt_succ_self 2⟩ : {u : Fin 4 // u < 3}).1 =
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
        (L₁.eval (x₀ i).ofLp + (shift₁ i).ofLp)) from hp2]
    rfl
  have hyt0 : Ytilde.samples 0 = 45 + 3 / 5 := by
    rw [compSurrogateOutput_samples, hpert_val 0]
    change (WithLp.toLp 2 (L₂.eval (WithLp.toLp 2
      (NeuralNetwork.multidimAct NeuralNetwork.relu
        (L₁.eval (x₀ 0).ofLp + (shift₁ 0).ofLp))).ofLp) + shift₃ 0).ofLp 0 = _
    rw [twoLayerMlp_perturbed_coord_eq 9 (1 / 10) (1 / 10) (by norm_num)
      (x₀ 0) rfl rfl (shift₁ 0) rfl rfl (shift₃ 0) rfl]; norm_num
  have hyt1 : Ytilde.samples 1 = 50 - 3 / 5 := by
    rw [compSurrogateOutput_samples, hpert_val 1]
    change (WithLp.toLp 2 (L₂.eval (WithLp.toLp 2
      (NeuralNetwork.multidimAct NeuralNetwork.relu
        (L₁.eval (x₀ 1).ofLp + (shift₁ 1).ofLp))).ofLp) + shift₃ 1).ofLp 0 = _
    rw [twoLayerMlp_perturbed_coord_eq 10 (-1 / 10) (-1 / 10) (by norm_num)
      (x₀ 1) rfl rfl (shift₁ 1) rfl rfl (shift₃ 1) rfl]; norm_num
  have hyt2 : Ytilde.samples 2 = 55 + 6 / 5 := by
    rw [compSurrogateOutput_samples, hpert_val 2]
    change (WithLp.toLp 2 (L₂.eval (WithLp.toLp 2
      (NeuralNetwork.multidimAct NeuralNetwork.relu
        (L₁.eval (x₀ 2).ofLp + (shift₁ 2).ofLp))).ofLp) + shift₃ 2).ofLp 0 = _
    rw [twoLayerMlp_perturbed_coord_eq 11 (2 / 10) (2 / 10) (by norm_num)
      (x₀ 2) rfl rfl (shift₁ 2) rfl rfl (shift₃ 2) rfl]; norm_num
  have he0 : E.samples 0 = 3 / 5 := by
    rw [compGapError_samples]; change Ytilde.samples 0 - Y.samples 0 = _; rw [hyt0, hy0]; norm_num
  have he1 : E.samples 1 = -3 / 5 := by
    rw [compGapError_samples]; change Ytilde.samples 1 - Y.samples 1 = _; rw [hyt1, hy1]; norm_num
  have he2 : E.samples 2 = 6 / 5 := by
    rw [compGapError_samples]; change Ytilde.samples 2 - Y.samples 2 = _; rw [hyt2, hy2]; norm_num
  have hEmean : E.repValue = 2 / 5 := by
    rw [NFloat.repValue_def, ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three,
      he0, he1, he2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hEstd : E.stdDev = Real.sqrt 21 / 5 := by
    rw [NFloat.stdDev_def, sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def,
      ← NFloat.repValue_def, hEmean, Fin.sum_univ_three, he0, he1, he2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    have hvar : ((3 / 5 - 2 / 5 : ℝ) ^ 2 + (-3 / 5 - 2 / 5 : ℝ) ^ 2 +
        (6 / 5 - 2 / 5 : ℝ) ^ 2) / (3 - 1) = 21 / 25 := by norm_num
    rw [hvar, Real.sqrt_div (by norm_num),
      show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrep_pos : 0 < |Ytilde.repValue - Y.repValue| := by
    rw [← compGapError_repValue_eq, hEmean, abs_of_pos (by norm_num)]; norm_num
  have hEstd_pos : 0 < E.stdDev := by rw [hEstd]; positivity
  have hYt_mean : Ytilde.repValue = 252 / 5 := by
    rw [NFloat.repValue_def, ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three,
      hyt0, hyt1, hyt2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hYt_std : Ytilde.stdDev = Real.sqrt (721 / 25) := by
    rw [NFloat.stdDev_def, sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def,
      ← NFloat.repValue_def, hYt_mean, Fin.sum_univ_three, hyt0, hyt1, hyt2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hdig_lt : Ytilde.digits 1 < Y.digits 1 := by
    rw [NFloat.digits_def, cestacDigits_def, NFloat.digits_def, cestacDigits_def,
      ← NFloat.repValue_def, ← NFloat.stdDev_def, ← NFloat.repValue_def, ← NFloat.stdDev_def,
      hYt_mean, hYt_std, hYmean, hYstd]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul]
    have hsqrt_pos : 0 < Real.sqrt (721 / 25) := Real.sqrt_pos.mpr (by norm_num)
    refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    have hratio : (252 / 5 : ℝ) / Real.sqrt (721 / 25) < 50 / 5 := by
      rw [div_lt_iff₀ hsqrt_pos]
      refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    calc Real.sqrt 3 * (252 / 5) / Real.sqrt (721 / 25)
        = Real.sqrt 3 * ((252 / 5) / Real.sqrt (721 / 25)) := by ring
      _ < Real.sqrt 3 * (50 / 5) := mul_lt_mul_of_pos_left hratio hsqrt3_pos
      _ = Real.sqrt 3 * 50 / 5 := by ring
  have hdig_pos : 0 < |Ytilde.digits 1 - Y.digits 1| := abs_pos.mpr (sub_neg.mpr hdig_lt).ne
  exact ⟨hW2_norm, hYmean, hYstd, hα_eq, hγ_eq, hα_lt, hγ_lt, hEmean, hEstd,
    hrep_pos, hmain.1, hEstd_pos, hmain.2.1, hdig_pos, hmain.2.2⟩

end TwoLayerMlpWitness

end Papers.arxiv_2607_25494
