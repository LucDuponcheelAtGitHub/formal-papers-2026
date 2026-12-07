module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Forest Ensemble Prediction and Conditional Variance Decay

This module formalizes the Random Forest ensemble predictor and its conditional variance decay from
Section 1.1 of Porvatov, Dukhovny, and Lange, *How Many Trees in a Random Forest? A Revisited
Approach With Plateau Search and Optuna Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».rfPrediction`: Random Forest ensemble predictor
  `y_hat_RF(x) = (1 / T) * ∑ t, h_t(x)`.
- `Papers.«arxiv-2606.03549».variance_rfPrediction`: exact finite-ensemble conditional variance
  identity `Var[y_hat_RF(x) | D] = σ² / T` for `T ≥ 1` pairwise uncorrelated `L²` base trees with
  common conditional variance `σ²`.
- `Papers.«arxiv-2606.03549».variance_rfPrediction_of_indepFun`: conditional variance identity for
  pairwise conditionally independent `L²` base trees.
- `Papers.«arxiv-2606.03549».isBigO_variance_rfPrediction`,
  `Papers.«arxiv-2606.03549».isBigO_std_rfPrediction`,
  `Papers.«arxiv-2606.03549».tendsto_variance_rfPrediction`: asymptotic `O(1 / T)` variance decay,
  `O(T^(-1/2))` standard deviation decay, and convergence to `0` as `T → ∞`.
- `Papers.«arxiv-2606.03549».gaussianEnsemble_variance_eq`: concrete product-Gaussian ensemble
  witness exhibiting exact `v / T` variance scaling.

## Source correspondence

- `main.tex`:
  - Section 1.1 (`\eqref{eq:rf_def}`, `\eqref{eq:var}`, lines 152–186).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2606_03549

/-- Random Forest ensemble prediction `y_hat_RF(x) = (1 / T) * ∑ t, h_t(x)` averaging `T`
decision tree predictors. -/
def rfPrediction {𝒳 : Type*} (T : ℕ) (h : Fin T → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (∑ t : Fin T, h t x) / (T : ℝ)

/-- Unfolding formula for `rfPrediction`. -/
theorem rfPrediction_def {𝒳 : Type*} (T : ℕ) (h : Fin T → 𝒳 → ℝ) (x : 𝒳) :
    rfPrediction T h x = (∑ t : Fin T, h t x) / (T : ℝ) :=
  rfl

/-- An empty ensemble (`T = 0`) evaluates to `0` under real division by `0`. -/
@[simp, grind =]
theorem rfPrediction_zero {𝒳 : Type*} (h : Fin 0 → 𝒳 → ℝ) (x : 𝒳) :
    rfPrediction 0 h x = 0 := by
  simp [rfPrediction_def]

/-- Averaging `T ≥ 1` identical predictors returns that predictor's value. -/
theorem rfPrediction_const {𝒳 : Type*} {T : ℕ} (hT : 0 < T) (f : 𝒳 → ℝ) (x : 𝒳) :
    rfPrediction T (fun _ ↦ f) x = f x := by
  rw [rfPrediction_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp [hT_ne]

/-- Exact finite-ensemble conditional variance identity `Var[y_hat_RF(x) | D] = σ² / T` for `T ≥ 1`
pairwise uncorrelated square-integrable base trees with common variance `σ²`. -/
theorem variance_rfPrediction {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {T : ℕ} (hT : 0 < T) (h : Fin T → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ t : Fin T, MemLp (fun ω ↦ h t ω x) 2 P)
    (hUncorr : Pairwise (fun s t : Fin T ↦ cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P] = 0))
    (hVar : ∀ t : Fin T, Var[fun ω ↦ h t ω x; P] = σSq) :
    Var[fun ω ↦ rfPrediction T (fun t ↦ h t ω) x; P] = σSq / (T : ℝ) := by
  have h_eq : (fun ω ↦ rfPrediction T (fun t ↦ h t ω) x) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, h t ω x := by
    ext ω
    rw [rfPrediction_def, div_eq_inv_mul]
  rw [h_eq, variance_const_mul, variance_fun_sum hL2]
  have hsum : (∑ s : Fin T, ∑ t : Fin T, cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P]) =
      (T : ℝ) * σSq := by
    calc
      (∑ s : Fin T, ∑ t : Fin T, cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P])
        = ∑ s : Fin T, cov[fun ω ↦ h s ω x, fun ω ↦ h s ω x; P] := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun t _ hts ↦
            hUncorr hts.symm
      _ = ∑ s : Fin T, σSq := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [covariance_self (hL2 s).aemeasurable, hVar s]
      _ = (T : ℝ) * σSq := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp [hT_ne]

/-- Exact finite-ensemble conditional variance identity `Var[y_hat_RF(x) | D] = σ² / T` for `T ≥ 1`
pairwise conditionally independent square-integrable base trees with common variance `σ²`. -/
theorem variance_rfPrediction_of_indepFun {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {T : ℕ} (hT : 0 < T) (h : Fin T → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ t : Fin T, MemLp (fun ω ↦ h t ω x) 2 P)
    (hIndep : Pairwise (fun s t : Fin T ↦ IndepFun (fun ω ↦ h s ω x) (fun ω ↦ h t ω x) P))
    (hVar : ∀ t : Fin T, Var[fun ω ↦ h t ω x; P] = σSq) :
    Var[fun ω ↦ rfPrediction T (fun t ↦ h t ω) x; P] = σSq / (T : ℝ) :=
  variance_rfPrediction P hT h x σSq hL2
    (fun s t hst ↦ (hIndep hst).covariance_eq_zero (hL2 s) (hL2 t)) hVar

/-- Asymptotic `O(1 / T)` decay of the Random Forest conditional variance as `T → ∞`. -/
theorem isBigO_variance_rfPrediction {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (h : (T : ℕ) → Fin T → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ (T : ℕ) (t : Fin T), MemLp (fun ω ↦ h T t ω x) 2 P)
    (hUncorr : ∀ T : ℕ,
      Pairwise (fun s t : Fin T ↦ cov[fun ω ↦ h T s ω x, fun ω ↦ h T t ω x; P] = 0))
    (hVar : ∀ (T : ℕ) (t : Fin T), Var[fun ω ↦ h T t ω x; P] = σSq) :
    (fun T : ℕ ↦ Var[fun ω ↦ rfPrediction T (fun t ↦ h T t ω) x; P]) =O[atTop]
      (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) := by
  have hev : (fun T : ℕ ↦ Var[fun ω ↦ rfPrediction T (fun t ↦ h T t ω) x; P]) =ᶠ[atTop]
      fun T : ℕ ↦ σSq * ((1 : ℝ) / (T : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [variance_rfPrediction P hT (h T) x σSq (hL2 T) (hUncorr T) (hVar T)]
    ring
  exact hev.trans_isBigO (isBigO_const_mul_self σSq (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop)

/-- Asymptotic `O(T^(-1/2))` decay of the Random Forest conditional standard deviation as
`T → ∞`. -/
theorem isBigO_std_rfPrediction {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (h : (T : ℕ) → Fin T → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ (T : ℕ) (t : Fin T), MemLp (fun ω ↦ h T t ω x) 2 P)
    (hUncorr : ∀ T : ℕ,
      Pairwise (fun s t : Fin T ↦ cov[fun ω ↦ h T s ω x, fun ω ↦ h T t ω x; P] = 0))
    (hVar : ∀ (T : ℕ) (t : Fin T), Var[fun ω ↦ h T t ω x; P] = σSq) :
    (fun T : ℕ ↦ √(Var[fun ω ↦ rfPrediction T (fun t ↦ h T t ω) x; P])) =O[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hev : (fun T : ℕ ↦ √(Var[fun ω ↦ rfPrediction T (fun t ↦ h T t ω) x; P])) =ᶠ[atTop]
      fun T : ℕ ↦ √σSq * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [variance_rfPrediction P hT (h T) x σSq (hL2 T) (hUncorr T) (hVar T),
      Real.sqrt_div' _ (Nat.cast_nonneg T), div_eq_mul_inv, Real.sqrt_eq_rpow (T : ℝ),
      ← Real.rpow_neg (Nat.cast_nonneg T)]
  exact hev.trans_isBigO
    (isBigO_const_mul_self (√σSq) (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop)

/-- Convergence of the Random Forest conditional variance to `0` as `T → ∞`. -/
theorem tendsto_variance_rfPrediction {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (h : (T : ℕ) → Fin T → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ (T : ℕ) (t : Fin T), MemLp (fun ω ↦ h T t ω x) 2 P)
    (hUncorr : ∀ T : ℕ,
      Pairwise (fun s t : Fin T ↦ cov[fun ω ↦ h T s ω x, fun ω ↦ h T t ω x; P] = 0))
    (hVar : ∀ (T : ℕ) (t : Fin T), Var[fun ω ↦ h T t ω x; P] = σSq) :
    Tendsto (fun T : ℕ ↦ Var[fun ω ↦ rfPrediction T (fun t ↦ h T t ω) x; P]) atTop (nhds 0) := by
  have hO := isBigO_variance_rfPrediction P h x σSq hL2 hUncorr hVar
  have hlim : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  exact hO.trans_tendsto hlim

/-- Concrete non-vacuity witness on an i.i.d. Gaussian product ensemble of `T ≥ 1` trees with
mean `μ` and variance `v`, showing exact `v / T` conditional variance scaling. -/
theorem gaussianEnsemble_variance_eq (μ : ℝ) (v : ℝ≥0) {T : ℕ} (hT : 0 < T) :
    Var[fun ω : Fin T → ℝ ↦ rfPrediction T (fun t (_ : Unit) ↦ ω t) ();
      Measure.pi (fun _ : Fin T ↦ gaussianReal μ v)] = (v : ℝ) / (T : ℝ) := by
  let P : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T ↦ gaussianReal μ v)
  have hL2 : ∀ t : Fin T, MemLp (fun ω : Fin T → ℝ ↦ ω t) 2 P := fun t ↦
    (memLp_id_gaussianReal (μ := μ) (v := v) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin T ↦ gaussianReal μ v) t)
  have hIndep : Pairwise (fun s t : Fin T ↦
      IndepFun (fun ω : Fin T → ℝ ↦ ω s) (fun ω : Fin T → ℝ ↦ ω t) P) :=
    fun s t hst ↦ (iIndepFun_pi (μ := fun _ : Fin T ↦ gaussianReal μ v)
      fun _ ↦ aemeasurable_id).indepFun hst
  have hVar : ∀ t : Fin T, Var[fun ω : Fin T → ℝ ↦ ω t; P] = (v : ℝ) := fun t ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin T ↦ gaussianReal μ v) t).variance_fun_comp
      (f := id) aemeasurable_id
    simpa [P] using hmp.trans (variance_id_gaussianReal (μ := μ) (v := v))
  simpa [P] using variance_rfPrediction_of_indepFun P hT
    (fun t (ω : Fin T → ℝ) (_ : Unit) ↦ ω t) () (v : ℝ) hL2 hIndep hVar

end Papers.arxiv_2606_03549
