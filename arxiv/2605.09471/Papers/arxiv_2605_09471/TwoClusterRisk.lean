module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.TwoClusterAdaptation

import PaperLib.Probability.Moments.SubgaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Adaptive Two-Cluster Risk Bound and Logarithmic Adaptation when `m = O(d)`

Formalizes Theorem 18 (`adaptable-config.tex:491-506`,
`supp-sec-4.tex:192-443`) and Corollary 19
(`adaptable-config.tex:512-521`) from `arXiv:2605.09471v1` under standard Lean axioms, building on
`Papers.arxiv_2605_09471.TwoClusterAdaptation`, `TwoClusterRecovery`, and `TwoClusterOracle`:

1. **Clustering overhead rate and explicit constants**:
   `twoClusterTildeDelta`, `twoClusterTildeDelta_nonneg`, `twoClusterTildeDelta_ge_one`,
   `twoClusterRiskConst`, `twoClusterRiskConst_pos`, `twoClusterLogConst`,
   `twoClusterLogConst_pos`.
2. **MSE bound for Algorithm 1**:
   `twoClusterAdaptiveEstimator_mse_le` (general scale `σ > 0`),
   `twoClusterAdaptiveEstimator_mse_le_of_sampleSize` (`σ = τ / √n_dom`), and
   `twoClusterAdaptiveEstimator_mse_le_benchmark` (consequence for `twoClusterOracleBenchmark`).
3. **Logarithmic adaptation when `m ≤ C_m * d`**:
   `twoClusterAdaptiveEstimator_log_adaptation_le` (with a concrete 5-component product
   Gaussian non-vacuity witness in `TwoClusterWitness.lean`).

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Theorem 18 (lines 491–506): `twoClusterTildeDelta`,
    `twoClusterRiskConst`, `twoClusterAdaptiveEstimator_mse_le`,
    `twoClusterAdaptiveEstimator_mse_le_of_sampleSize`,
    `twoClusterAdaptiveEstimator_mse_le_benchmark`.
  - Corollary 19 (lines 512–521): `twoClusterLogConst`,
    `twoClusterAdaptiveEstimator_log_adaptation_le`.
- `JMLR-supp/supp-sec-4.tex`:
  - Appendix C.3 (proof of Theorem 18) (lines 192–443): large-separation and small-separation
    regime proof of `twoClusterAdaptiveEstimator_mse_le`.

## Formalization notes

Consistent with the notes formalized in `TwoClusterOracle.lean`
and `TwoClusterAdaptation.lean`,
Theorem 18 holds with the sharp two-cluster oracle rate `twoClusterOracleRateMin`
(having `min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2)` rather than `max`), which immediately
implies the verbatim `twoClusterOracleBenchmark` upper bound via
`twoClusterOracleRateMin_le_twoClusterOracleBenchmark`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Clustering Overhead Rate and Universal Risk Constants -/

section OverheadAndConstants

/-- Clustering recovery overhead functional `\widetilde{\Delta}_{m, d}` from
Theorem 18 (`adaptable-config.tex:497-504`). -/
def twoClusterTildeDelta (m d : ℕ) : ℝ :=
  ((d : ℝ) + Real.log ((m : ℝ) * (d : ℝ))) / (m : ℝ) +
    Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * (d : ℝ)))) / (m : ℝ) +
    Real.log ((m : ℝ) * (d : ℝ))

lemma twoClusterTildeDelta_def (m d : ℕ) :
    twoClusterTildeDelta m d =
      ((d : ℝ) + Real.log ((m : ℝ) * (d : ℝ))) / (m : ℝ) +
        Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * (d : ℝ)))) / (m : ℝ) +
        Real.log ((m : ℝ) * (d : ℝ)) := by rfl

/-- Nonnegativity of `twoClusterTildeDelta m d` whenever `1 ≤ m` and `1 ≤ d`. -/
theorem twoClusterTildeDelta_nonneg {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    0 ≤ twoClusterTildeDelta m d := by
  rw [twoClusterTildeDelta_def]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log ((m : ℝ) * (d : ℝ)) := Real.log_nonneg (by nlinarith)
  positivity

/-- Lower bound `1 ≤ twoClusterTildeDelta m d` whenever `1 ≤ m` and `1 ≤ d`. -/
theorem twoClusterTildeDelta_ge_one {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    1 ≤ twoClusterTildeDelta m d := by
  rw [twoClusterTildeDelta_def]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log ((m : ℝ) * (d : ℝ)) := Real.log_nonneg (by nlinarith)
  by_cases hmd : 3 ≤ m * d
  · have h3 : (3 : ℝ) ≤ (m : ℝ) * (d : ℝ) := by exact_mod_cast hmd
    have hexp : Real.exp 1 < (m : ℝ) * (d : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three h3
    have hlog1 : 1 ≤ Real.log ((m : ℝ) * (d : ℝ)) :=
      (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hexp.le)
    have h1 : 0 ≤ ((d : ℝ) + Real.log ((m : ℝ) * (d : ℝ))) / (m : ℝ) := by positivity
    have h2 : 0 ≤ Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * (d : ℝ)))) / (m : ℝ) := by
      positivity
    linarith
  · have hlt : m * d < 3 := Nat.lt_of_not_ge hmd
    have hm_le2 : m ≤ 2 := by nlinarith
    have hd_le2 : d ≤ 2 := by nlinarith
    interval_cases m
    · simp only [Nat.cast_one, one_mul, div_one] at hlog ⊢
      have hsqrt_nn : 0 ≤ Real.sqrt ((d : ℝ) + Real.log (d : ℝ)) := by positivity
      linarith
    · interval_cases d
      · have hlog2 : 0 ≤ Real.log ((2 : ℕ) * ((1 : ℕ) : ℝ)) := by simpa using hlog
        have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hsqrt_le : Real.sqrt 2 ≤
            Real.sqrt (((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + Real.log (((2 : ℕ) : ℝ) *
              ((1 : ℕ) : ℝ)))) := by
          apply Real.sqrt_le_sqrt
          simp only [Nat.cast_ofNat, Nat.cast_one, mul_one] at hlog2 ⊢
          linarith
        simp only [Nat.cast_ofNat, Nat.cast_one, mul_one] at hlog2 hsqrt_le ⊢
        linarith
      · exfalso; omega

/-- Explicit universal constant `C(C_τ, c_bal)` in `twoClusterAdaptiveEstimator_mse_le`. -/
def twoClusterRiskConst (Cτ c_bal : ℝ) : ℝ :=
  2 * ((8 * Cτ / c_bal + 4) * (1 + 10 * twoClusterRecoveryConst Cτ c_bal / c_bal) +
    (32 * Cτ + 1)) + 96 * (msCalibConst Cτ) ^ 2

lemma twoClusterRiskConst_def (Cτ c_bal : ℝ) :
    twoClusterRiskConst Cτ c_bal =
      2 * ((8 * Cτ / c_bal + 4) * (1 + 10 * twoClusterRecoveryConst Cτ c_bal / c_bal) +
        (32 * Cτ + 1)) + 96 * (msCalibConst Cτ) ^ 2 := by rfl

/-- Strict positivity of `twoClusterRiskConst Cτ c_bal` for `0 < Cτ` and `0 < c_bal`. -/
theorem twoClusterRiskConst_pos {Cτ c_bal : ℝ} (hCτ : 0 < Cτ) (hc_bal : 0 < c_bal) :
    0 < twoClusterRiskConst Cτ c_bal := by
  rw [twoClusterRiskConst_def]
  have hrec := twoClusterRecoveryConst_pos hCτ hc_bal
  have hms := msCalibConst_pos Cτ
  positivity

/-- Explicit universal constant `C(C_τ, c_bal, C_m)` in
`twoClusterAdaptiveEstimator_log_adaptation_le`. -/
def twoClusterLogConst (Cτ c_bal C_m : ℝ) : ℝ :=
  twoClusterRiskConst Cτ c_bal * (18 * C_m + 12)

lemma twoClusterLogConst_def (Cτ c_bal C_m : ℝ) :
    twoClusterLogConst Cτ c_bal C_m = twoClusterRiskConst Cτ c_bal * (18 * C_m + 12) := by rfl

/-- Strict positivity of `twoClusterLogConst Cτ c_bal C_m` for `0 < Cτ`, `0 < c_bal`, and
`0 ≤ C_m`. -/
theorem twoClusterLogConst_pos {Cτ c_bal C_m : ℝ} (hCτ : 0 < Cτ) (hc_bal : 0 < c_bal)
    (hC_m : 0 ≤ C_m) :
    0 < twoClusterLogConst Cτ c_bal C_m := by
  rw [twoClusterLogConst_def]
  have hrisk := twoClusterRiskConst_pos hCτ hc_bal
  positivity

end OverheadAndConstants

/-! ### 2. Private Helpers: Pooled Cluster Risk, Cauchy-Schwarz, and Two-Regime Bounds -/

section PrivateHelpers

private lemma log_three_lt_two_risk : Real.log 3 < 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (3 : ℝ) < Real.exp 2 := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
  exact (Real.log_lt_log (by norm_num) h2).trans_eq (Real.log_exp 2)

private lemma half_le_log_two_risk : (1 / 2 : ℝ) ≤ Real.log 2 :=
  (Real.log_exp (1 / 2 : ℝ)).symm.le.trans (Real.log_le_log (Real.exp_pos _) <| by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_three.le.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)])

private lemma setIntegral_le_sqrt_measureReal_mul_sqrt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    (hE : MeasurableSet E) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg2_int : Integrable (fun ω ↦ g ω ^ 2) P) :
    ∫ ω in E, g ω ∂P ≤ Real.sqrt (P.real E) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  rw [← integral_indicator hE]
  set p : ℝ := P.real E
  set M : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hP0 : P E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P E)).mp hp0.symm).resolve_right (measure_ne_top P E)
    rw [integral_congr_ae ((ae_iff.mpr (by simpa)).mono fun _ hω ↦ Set.indicator_of_notMem hω g)]
    simp [← hp0]
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have h_ae : (fun ω ↦ E.indicator g ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (g ω)) hg2_int).mp hM0.symm).mono
        fun ω hω ↦ by by_cases hmem : ω ∈ E <;> simp [hmem, sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae h_ae, integral_zero]; simp [← hM0]
  let A : ℝ := Real.sqrt (M / p)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos hM_pos hp_pos)
  have hpt : ∀ ω, E.indicator g ω ≤ E.indicator (fun _ ↦ A / 2) ω + (1 / (2 * A)) * g ω ^ 2 :=
    fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω]
        have hdiv := div_le_div_of_nonneg_right (by linarith [sq_nonneg (A - g ω)] :
          2 * A * g ω ≤ A ^ 2 + g ω ^ 2) (by positivity : 0 ≤ 2 * A)
        rwa [show 2 * A * g ω / (2 * A) = g ω by field_simp [hA_pos.ne'],
          show (A ^ 2 + g ω ^ 2) / (2 * A) = A / 2 + 1 / (2 * A) * g ω ^ 2 by
            field_simp [hA_pos.ne']] at hdiv
      · simp only [Set.indicator_of_notMem hω, zero_add]; positivity
  have hmono : ∫ ω, E.indicator g ω ∂P ≤ p * (A / 2) + (1 / (2 * A)) * M :=
    (integral_mono (hg_int.indicator hE) (((integrable_const (A / 2)).indicator hE).add
      (hg2_int.const_mul _)) hpt).trans_eq (by
      simp only [Pi.add_apply]
      rw [integral_add ((integrable_const (A / 2)).indicator hE) (hg2_int.const_mul _)
        (f := E.indicator fun _ ↦ A / 2) (g := fun ω ↦ 1 / (2 * A) * g ω ^ 2),
        integral_indicator hE, setIntegral_const, smul_eq_mul, integral_const_mul])
  have hA_eq : p * (A / 2) + (1 / (2 * A)) * M = Real.sqrt p * Real.sqrt M := by
    dsimp only [A]; rw [Real.sqrt_div hM_nn p]
    have := Real.sqrt_pos.mpr hM_pos
    have := Real.sqrt_pos.mpr hp_pos
    field_simp; nlinarith [Real.sq_sqrt hM_nn, Real.sq_sqrt hp_nn]
  simpa only [integral_indicator hE] using hmono.trans_eq hA_eq

private lemma clusterSubset_pooled_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {μ_c θ₀Star : EuclideanSpace ℝ (Fin d)}
    {θ : Fin m → EuclideanSpace ℝ (Fin d)} (S : Finset (Fin m))
    (hθ_c : ∀ k ∈ S, θ k = μ_c) (hθ₀₁ : Measurable θ₀₁) (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P) :
    Integrable (fun ω ↦ ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P ≤
        8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) + 2 * ‖θ₀Star - μ_c‖ ^ 2 := by
  let W : Fin (m + 1) → Ω → EuclideanSpace ℝ (Fin d) :=
    Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)
  let T : Finset (Fin (m + 1)) := insert 0 (S.image Fin.succ)
  have h0T : (0 : Fin (m + 1)) ∉ S.image Fin.succ := by simp [Fin.succ_ne_zero]
  have hT_card : T.card = 1 + S.card := by
    rw [Finset.card_insert_of_notMem h0T, Finset.card_image_of_injective S (Fin.succ_injective m),
      add_comm]
  let s1 : ℝ := 1 + (S.card : ℝ)
  have hs1_pos : 0 < s1 := by positivity
  let noise : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ s1⁻¹ • ∑ i ∈ T, W i ω
  let bias : EuclideanSpace ℝ (Fin d) := s1⁻¹ • ∑ k ∈ S, (θ k - θ₀Star)
  have hsplit : ∀ ω, twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star =
      noise ω + bias := fun ω ↦ by
    have hθ_sum : s1 • θ₀Star = θ₀Star + ∑ _k ∈ S, θ₀Star := by
      dsimp only [s1]
      rw [add_smul, one_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum_W : ∑ i ∈ T, W i ω = (θ₀₁ ω - θ₀Star) + ∑ k ∈ S, (θ₃ k ω - θ k) := by
      dsimp only [T]
      rw [Finset.sum_insert h0T, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      rfl
    have hcancel : s1⁻¹ • (s1 • θ₀Star) = θ₀Star := by
      rw [smul_smul, inv_mul_cancel₀ hs1_pos.ne', one_smul]
    calc twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star
        = s1⁻¹ • (θ₀₁ ω + ∑ k ∈ S, θ₃ k ω) - s1⁻¹ • (s1 • θ₀Star) := by
            rw [twoClusterPoolSubset_def, hcancel]
      _ = s1⁻¹ • ((θ₀₁ ω - θ₀Star) + ∑ k ∈ S, (θ₃ k ω - θ₀Star)) := by
            rw [← smul_sub, hθ_sum, add_sub_add_comm, Finset.sum_sub_distrib]
      _ = s1⁻¹ • (((θ₀₁ ω - θ₀Star) + ∑ k ∈ S, (θ₃ k ω - θ k)) + ∑ k ∈ S, (θ k - θ₀Star)) := by
            congr 1; rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by abel
      _ = noise ω + bias := by rw [smul_add]; simp only [noise, bias, hsum_W, s1]
  have hW_meas : ∀ i : Fin (m + 1), Measurable (W i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hθ₀₁.sub measurable_const
    | succ k => exact (hθ₃ k).sub measurable_const
  have hW_tail : ∀ i : Fin (m + 1), ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, W i ω⟫_ℝ) Cτ σ P := fun i a ha ↦ by
    cases i using Fin.cases with
    | zero => exact hsubg₀ a ha
    | succ k => exact hsubg₃ k a ha
  have hW_dir : ∀ i : Fin (m + 1), ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, W i ω⟫_ℝ ∂P = 0) ∧
        ∀ t > 0, P.real {ω | t < ⟪a, W i ω⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun i a ha ↦ ⟨(hW_tail i a ha).integral_eq_zero,
      fun t ht ↦ (hW_tail i a ha).measureReal_gt_le ht⟩
  have hW_sq_le : ∀ i : Fin (m + 1), ∫ ω, ‖W i ω‖ ^ 2 ∂P ≤ 4 * Cτ * (d : ℝ) * σ ^ 2 := fun i ↦
    integral_norm_sq_le_of_directional_tail (hW_meas i).aestronglyMeasurable hCτ hσ (hW_dir i)
  have hcoord_tail : ∀ (i : Fin (m + 1)) (r : Fin d),
      HasCenteredSubgaussianTail (fun ω ↦ (W i ω).ofLp r) Cτ σ P := fun i r ↦ by
    have hnorm : ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := by simp
    refine (hW_tail i _ hnorm).congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [EuclideanSpace.inner_single_left]
  have hcoord_prod_int : ∀ (i j : Fin (m + 1)) (r : Fin d),
      Integrable (fun ω ↦ (W j ω).ofLp r * (W i ω).ofLp r) P := fun i j r ↦ by
    refine ((hcoord_tail j r).integrable_sq.add (hcoord_tail i r).integrable_sq).mono' ?_
      (ae_of_all _ fun ω ↦ ?_)
    · exact ((((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hW_meas j))
        |>.mul (((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
          (hW_meas i))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|(W j ω).ofLp r| - |(W i ω).ofLp r|),
        sq_abs ((W j ω).ofLp r), sq_abs ((W i ω).ofLp r)]
  have hcross_int : ∀ i j : Fin (m + 1), Integrable (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) P := fun i j ↦ by
    have hsum : (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) =
        fun ω ↦ ∑ r : Fin d, (W j ω).ofLp r * (W i ω).ofLp r := by
      ext ω; simp [PiLp.inner_apply]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun r _ ↦ hcoord_prod_int i j r
  have hcross_zero : ∀ i j : Fin (m + 1), i ≠ j → ∫ ω, ⟪W i ω, W j ω⟫_ℝ ∂P = 0 :=
    fun i j hij ↦ by
      have hind_ij : IndepFun (W i) (W j) P := hindep.indepFun hij
      have hsum : (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) =
          fun ω ↦ ∑ r : Fin d, (W j ω).ofLp r * (W i ω).ofLp r := by
        ext ω; simp [PiLp.inner_apply]
      rw [hsum, integral_finsetSum Finset.univ fun r _ ↦ hcoord_prod_int i j r]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp r) :=
        ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable
      have hind_r : IndepFun (fun ω ↦ (W j ω).ofLp r) (fun ω ↦ (W i ω).ofLp r) P :=
        hind_ij.symm.comp hcoord_meas hcoord_meas
      rw [hind_r.integral_fun_mul_eq_mul_integral
        (hcoord_meas.comp (hW_meas j)).aestronglyMeasurable
        (hcoord_meas.comp (hW_meas i)).aestronglyMeasurable,
        (hcoord_tail j r).integral_eq_zero, zero_mul]
  have hexpand : (fun ω ↦ ‖∑ i ∈ T, W i ω‖ ^ 2) =
      fun ω ↦ ∑ i ∈ T, ∑ j ∈ T, ⟪W i ω, W j ω⟫_ℝ := by
    ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hint_sum : Integrable (fun ω ↦ ‖∑ i ∈ T, W i ω‖ ^ 2) P := by
    rw [hexpand]
    exact integrable_finsetSum T fun i _ ↦ integrable_finsetSum T fun j _ ↦ hcross_int i j
  have hsum_le : ∫ ω, ‖∑ i ∈ T, W i ω‖ ^ 2 ∂P ≤ s1 * (4 * Cτ * (d : ℝ) * σ ^ 2) := by
    rw [hexpand, integral_finsetSum T fun i _ ↦ integrable_finsetSum T fun j _ ↦ hcross_int i j]
    have hdiag : ∀ i ∈ T,
        ∫ ω, ∑ j ∈ T, ⟪W i ω, W j ω⟫_ℝ ∂P = ∫ ω, ‖W i ω‖ ^ 2 ∂P := fun i hi ↦ by
      rw [integral_finsetSum T fun j _ ↦ hcross_int i j]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ hcross_zero i j hji.symm)
        (fun hni ↦ absurd hi hni)).trans ?_
      exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq _)
    rw [Finset.sum_congr rfl hdiag]
    calc ∑ i ∈ T, ∫ ω, ‖W i ω‖ ^ 2 ∂P
        ≤ ∑ _i ∈ T, 4 * Cτ * (d : ℝ) * σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hW_sq_le i
      _ = s1 * (4 * Cτ * (d : ℝ) * σ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hT_card]; dsimp only [s1]; push_cast; ring
  have hnoise_eq : (fun ω ↦ ‖noise ω‖ ^ 2) = fun ω ↦ s1⁻¹ ^ 2 * ‖∑ i ∈ T, W i ω‖ ^ 2 := by
    ext ω; dsimp only [noise]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs1_pos.le), mul_pow]
  have hint_noise : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) P := by
    rw [hnoise_eq]; exact hint_sum.const_mul (s1⁻¹ ^ 2)
  have hnoise_le : ∫ ω, ‖noise ω‖ ^ 2 ∂P ≤ 4 * Cτ * (d : ℝ) * σ ^ 2 / s1 := by
    rw [hnoise_eq, integral_const_mul]
    calc s1⁻¹ ^ 2 * ∫ ω, ‖∑ i ∈ T, W i ω‖ ^ 2 ∂P
        ≤ s1⁻¹ ^ 2 * (s1 * (4 * Cτ * (d : ℝ) * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 4 * Cτ * (d : ℝ) * σ ^ 2 / s1 := by field_simp [hs1_pos.ne']
  have hpt : ∀ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ≤
      2 * ‖noise ω‖ ^ 2 + 2 * ‖bias‖ ^ 2 := fun ω ↦ by
    rw [hsplit ω]
    have htri : ‖noise ω + bias‖ ≤ ‖noise ω‖ + ‖bias‖ := norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖noise ω‖ - ‖bias‖)]
  have hmeas_lhs : Measurable (fun ω ↦
      ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) :=
    (((measurable_twoClusterPoolSubset S).comp (hθ₀₁.prodMk (measurable_pi_iff.mpr hθ₃))).sub
      measurable_const).norm.pow_const 2
  have hint_lhs : Integrable (fun ω ↦
      ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P :=
    ((hint_noise.const_mul 2).add (integrable_const (2 * ‖bias‖ ^ 2))).mono'
      hmeas_lhs.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hbias_le : ‖bias‖ ≤ ‖θ₀Star - μ_c‖ := by
    have hsum : ∑ k ∈ S, (θ k - θ₀Star) = (S.card : ℝ) • (μ_c - θ₀Star) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hθ_c k hk], Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [bias]
    rw [hsum, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [← div_eq_inv_mul, div_le_one hs1_pos]
    dsimp only [s1]; linarith
  have hbias_sq : ‖bias‖ ^ 2 ≤ ‖θ₀Star - μ_c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbias_le 2
  refine ⟨hint_lhs, (integral_mono hint_lhs ((hint_noise.const_mul 2).add
    (integrable_const (2 * ‖bias‖ ^ 2))) hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hint_noise.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    show 8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) =
      2 * (4 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ))) by ring]
  dsimp only [s1] at hnoise_le
  linarith

private lemma balance_implications {m : ℕ} (hm : 1 ≤ m) (G₁ : Finset (Fin m))
    {c_bal : ℝ} (hc_bal : 0 < c_bal) (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ)) :
    2 ≤ m ∧ 1 ≤ G₁.card ∧ 1 ≤ m - G₁.card ∧ 1 ≤ G₁ᶜ.card ∧ c_bal ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmin_pos : 0 < twoClusterMinSize m G₁ := by
    by_contra h0
    have heq0 : twoClusterMinSize m G₁ = 0 := by omega
    rw [heq0, Nat.cast_zero] at hbal
    nlinarith
  have hm₁ : 1 ≤ G₁.card := by
    rw [twoClusterMinSize_def] at hmin_pos; exact lt_of_lt_of_le hmin_pos (Nat.min_le_left _ _)
  have hm₂ : 1 ≤ m - G₁.card := by
    rw [twoClusterMinSize_def] at hmin_pos; exact lt_of_lt_of_le hmin_pos (Nat.min_le_right _ _)
  have hGc : 1 ≤ G₁ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; exact hm₂
  have hm2 : 2 ≤ m := by omega
  have hc_half : c_bal ≤ 1 / 2 := by
    have h2 : (2 : ℝ) * (twoClusterMinSize m G₁ : ℝ) ≤ m := by
      exact_mod_cast twoClusterMinSize_le_half m G₁
    nlinarith
  exact ⟨hm2, hm₁, hm₂, hGc, hc_half⟩

private lemma sepRate_le_mul_tildeDelta {m d : ℕ} (hm2 : 2 ≤ m) (hd : 1 ≤ d)
    (G₁ : Finset (Fin m)) {c_bal : ℝ} (hc_bal : 0 < c_bal) (hc_half : c_bal ≤ 1 / 2)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ)) :
    let δ : ℝ := ((m : ℝ) * (d : ℝ)) ^ (-10 : ℤ)
    0 < δ ∧ δ < 1 / 2 ∧
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤
        (10 / c_bal) * twoClusterTildeDelta m d := by
  intro δ
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmd_ge2 : (2 : ℝ) ≤ (m : ℝ) * d := by nlinarith
  have hmd_pos : (0 : ℝ) < (m : ℝ) * d := by positivity
  have hδ_eq : δ = 1 / ((m : ℝ) * d) ^ 10 := by
    dsimp only [δ]
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
  have hpow10 : (2 : ℝ) < ((m : ℝ) * d) ^ 10 :=
    (by norm_num : (2 : ℝ) < 2 ^ 10).trans_le (pow_le_pow_left₀ zero_le_two hmd_ge2 10)
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_half : δ < 1 / 2 := by rw [hδ_eq]; exact one_div_lt_one_div_of_lt zero_lt_two hpow10
  have hlog_md_nn : 0 ≤ Real.log ((m : ℝ) * d) := Real.log_nonneg (by linarith)
  have hlog_inv : Real.log (1 / δ) = 10 * Real.log ((m : ℝ) * d) := by
    rw [hδ_eq, one_div_one_div, Real.log_pow]; norm_num
  have hlog_m : Real.log ((m : ℝ) / δ) ≤ 11 * Real.log ((m : ℝ) * d) := by
    have heq : (m : ℝ) / δ = (m : ℝ) * ((m : ℝ) * d) ^ 10 := by rw [hδ_eq]; field_simp
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlm : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) * d) :=
      Real.log_le_log (by positivity) (by nlinarith)
    norm_num; linarith
  have hm_min_pos : 0 < (twoClusterMinSize m G₁ : ℝ) := lt_of_lt_of_le (by positivity) hbal
  have hsum_le : (d : ℝ) + Real.log (1 / δ) ≤ 10 * ((d : ℝ) + Real.log ((m : ℝ) * d)) := by
    rw [hlog_inv]; linarith
  have ht1 : ((d : ℝ) + Real.log (1 / δ)) / (twoClusterMinSize m G₁ : ℝ) ≤
      (10 / c_bal) * (((d : ℝ) + Real.log ((m : ℝ) * d)) / (m : ℝ)) := by
    calc ((d : ℝ) + Real.log (1 / δ)) / (twoClusterMinSize m G₁ : ℝ)
        ≤ (10 * ((d : ℝ) + Real.log ((m : ℝ) * d))) / (c_bal * (m : ℝ)) :=
          div_le_div₀ (by positivity) hsum_le (by positivity) hbal
      _ = (10 / c_bal) * (((d : ℝ) + Real.log ((m : ℝ) * d)) / (m : ℝ)) := by ring
  have hsqrt_10 : Real.sqrt 10 ≤ 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by norm_num)
  have ht2 : Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) / (twoClusterMinSize m G₁ : ℝ) ≤
      (10 / c_bal) * (Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * d))) / (m : ℝ)) := by
    have hmul : (m : ℝ) * ((d : ℝ) + Real.log (1 / δ)) ≤
        10 * ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * d))) := by nlinarith
    have hsqrt_le : Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) ≤
        10 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * d))) :=
      (Real.sqrt_le_sqrt hmul).trans ((Real.sqrt_mul (by norm_num) _).le.trans
        (mul_le_mul_of_nonneg_right hsqrt_10 (Real.sqrt_nonneg _)))
    calc Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) / (twoClusterMinSize m G₁ : ℝ)
        ≤ (10 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * d)))) / (c_bal * (m : ℝ)) :=
          div_le_div₀ (by positivity) hsqrt_le (by positivity) hbal
      _ = (10 / c_bal) * (Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log ((m : ℝ) * d))) / (m : ℝ)) := by
          ring
  have h11_le : (11 : ℝ) ≤ 10 / c_bal := by
    have h2 : (2 : ℝ) ≤ 1 / c_bal := (le_div_iff₀ hc_bal).mpr (by linarith)
    linarith [show (10 / c_bal : ℝ) = 10 * (1 / c_bal) by ring]
  have ht3 : Real.log ((m : ℝ) / δ) ≤ (10 / c_bal) * Real.log ((m : ℝ) * d) :=
    hlog_m.trans (mul_le_mul_of_nonneg_right h11_le hlog_md_nn)
  refine ⟨hδ0, hδ_half, ?_⟩
  rw [twoClusterSeparationRate_def, twoClusterTildeDelta_def]
  linarith

private lemma infCand_meas_and_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) {θ₀Star : EuclideanSpace ℝ (Fin d)}
    {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₁_meas : ∀ k, Measurable (θ₁ k))
    (hθ₂_meas : ∀ k, Measurable (θ₂ k)) (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P) :
    let infCand : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
      ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω)
        (fun k ↦ θ₃ k ω) j - θ₀Star‖ ^ 2
    Integrable (fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 2) P ∧
      (∀ ω, infCand ω ≤ ‖θ₀₁ ω - θ₀Star‖ ^ 2) ∧
      Integrable infCand P := by
  intro infCand
  have hdir₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ ∂P = 0) ∧
        ∀ t > 0, P.real {ω | t < ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun a ha ↦ ⟨(hsubg₀₁ a ha).integral_eq_zero, fun t ht ↦ (hsubg₀₁ a ha).measureReal_gt_le ht⟩
  have hR₀_int : Integrable (fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 2) P :=
    integrable_norm_sq_of_directional_tail (hθ₀₁.sub measurable_const).aestronglyMeasurable
      hCτ hσ hdir₀₁
  have hcand_meas : Measurable (fun ω ↦
      twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω)) :=
    measurable_twoClusterCandidates_comp hd hθ₀₁ (measurable_pi_iff.mpr hθ₁_meas)
      (measurable_pi_iff.mpr hθ₂_meas) (measurable_pi_iff.mpr hθ₃_meas)
  have hinf_meas : Measurable infCand := by
    have hf : ∀ j : Fin 3, Measurable (fun ω ↦ ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω)
        (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j - θ₀Star‖ ^ 2) := fun j ↦
      (((measurable_pi_apply j).comp hcand_meas).sub measurable_const).norm.pow_const 2
    have heq : infCand = fun ω ↦ min
        (‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω)
          (fun k ↦ θ₃ k ω) 0 - θ₀Star‖ ^ 2)
        (min (‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω)
            (fun k ↦ θ₃ k ω) 1 - θ₀Star‖ ^ 2)
          (‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω)
            (fun k ↦ θ₃ k ω) 2 - θ₀Star‖ ^ 2)) := by
      ext ω; simp only [infCand]
      apply le_antisymm
      · refine le_min (Finset.inf'_le _ (Finset.mem_univ 0))
          (le_min (Finset.inf'_le _ (Finset.mem_univ 1)) (Finset.inf'_le _ (Finset.mem_univ 2)))
      · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
        fin_cases j
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
    rw [heq]; exact (hf 0).min ((hf 1).min (hf 2))
  have hinf_le : ∀ ω, infCand ω ≤ ‖θ₀₁ ω - θ₀Star‖ ^ 2 := fun ω ↦
    (Finset.inf'_le (fun j : Fin 3 ↦ ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω)
      (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j - θ₀Star‖ ^ 2) (Finset.mem_univ 0)).trans_eq (by
        simp [twoClusterCandidates_apply])
  have hinf_int : Integrable infCand P :=
    hR₀_int.mono' hinf_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr
        fun _ _ ↦ sq_nonneg _)]
      exact hinf_le ω)
  exact ⟨hR₀_int, hinf_le, hinf_int⟩

private lemma twoClusterAdaptiveEstimator_infCand_case1_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G₁ : Finset (Fin m)) {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₁_meas : ∀ k, Measurable (θ₁ k))
    (hθ₂_meas : ∀ k, Measurable (θ₂ k)) (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P)
    (hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsep_large : (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
      twoClusterTildeDelta m d ≤ ‖μ₁ - μ₂‖ ^ 2) :
    ∫ ω, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
      ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
        θ₀Star‖ ^ 2) ∂P ≤
      (8 * Cτ / c_bal + 2) * twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
        (32 * Cτ + 1) * σ ^ 2 * twoClusterTildeDelta m d := by
  obtain ⟨hm2, hm₁, hm₂, _, hc_half⟩ := balance_implications hm G₁ hc_bal hbal
  let δ : ℝ := ((m : ℝ) * (d : ℝ)) ^ (-10 : ℤ)
  obtain ⟨hδ0, hδ_half, hsep_rate⟩ := sepRate_le_mul_tildeDelta hm2 hd G₁ hc_bal hc_half hbal
  have hCrec_pos := twoClusterRecoveryConst_pos hCτ hc_bal
  have hsep_rec : twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ ‖μ₁ - μ₂‖ ^ 2 := by
    calc twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
          twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ
        ≤ twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
            ((10 / c_bal) * twoClusterTildeDelta m d) :=
          mul_le_mul_of_nonneg_left hsep_rate (by positivity)
      _ = (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
            twoClusterTildeDelta m d := by ring
      _ ≤ ‖μ₁ - μ₂‖ ^ 2 := hsep_large
  have hprob := sampleSplitCluster_exact_recovery_of_scale hd G₁ hm₁ hm₂ hc_bal hbal hθ₁ hθ₂
    hθ₁_meas hθ₂_meas hindep12 hindep₁ hCτ hσ hsubg₁ hsubg₂ hδ0 hδ_half hsep_rec
  let E_rec : Set Ω :=
    {ω | sampleSplitClusterPair hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) = {G₁, G₁ᶜ}}
  have hE_rec_eq : E_rec =
      ((fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) ⁻¹'
        {p | sampleSplitClusterFirst hd p.1 p.2 = G₁}) ∪
      ((fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) ⁻¹'
        {p | sampleSplitClusterFirst hd p.1 p.2 = G₁ᶜ}) := by
    ext ω
    simp only [E_rec, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage]
    exact sampleSplitClusterPair_eq_iff hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) G₁
  have hpair_meas : Measurable (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) :=
    (measurable_pi_iff.mpr hθ₁_meas).prodMk (measurable_pi_iff.mpr hθ₂_meas)
  have hE_rec_meas : MeasurableSet E_rec := by
    rw [hE_rec_eq]
    exact (hpair_meas (measurableSet_sampleSplitClusterFirst_eq hd G₁)).union
      (hpair_meas (measurableSet_sampleSplitClusterFirst_eq hd G₁ᶜ))
  have hE_rec_compl : P.real E_recᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hE_rec_meas]; linarith
  let pool : Finset (Fin m) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun S ω ↦ twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S
  let R₀ : Ω → ℝ := fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 2
  let R₁ : Ω → ℝ := fun ω ↦ ‖pool G₁ ω - θ₀Star‖ ^ 2
  let R₂ : Ω → ℝ := fun ω ↦ ‖pool G₁ᶜ ω - θ₀Star‖ ^ 2
  let infCand : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
    ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
      θ₀Star‖ ^ 2)
  let oracleMin : Ω → ℝ := fun ω ↦ min (R₀ ω) (min (R₁ ω) (R₂ ω))
  obtain ⟨hR₀_int, hinf_le_R₀, hinf_int⟩ := infCand_meas_and_integrable hd hθ₀₁ hθ₁_meas
    hθ₂_meas hθ₃_meas hCτ hσ hsubg₀₁
  have hdir₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ ∂P = 0) ∧
        ∀ t > 0, P.real {ω | t < ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun a ha ↦ ⟨(hsubg₀₁ a ha).integral_eq_zero, fun t ht ↦ (hsubg₀₁ a ha).measureReal_gt_le ht⟩
  have hR₀_sq_int : Integrable (fun ω ↦ R₀ ω ^ 2) P := by
    have heq : (fun ω ↦ R₀ ω ^ 2) = fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 4 := by
      ext ω; dsimp only [R₀]; ring
    rw [heq]
    exact integrable_norm_pow_four_of_directional_tail
      (hθ₀₁.sub measurable_const).aestronglyMeasurable hCτ hσ hdir₀
  have hR₀_sq_le : ∫ ω, R₀ ω ^ 2 ∂P ≤ 32 * Cτ * (d : ℝ) ^ 2 * σ ^ 4 := by
    have heq : (fun ω ↦ R₀ ω ^ 2) = fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 4 := by
      ext ω; dsimp only [R₀]; ring
    rw [heq]
    exact integral_norm_pow_four_le_of_directional_tail
      (hθ₀₁.sub measurable_const).aestronglyMeasurable hCτ hσ hdir₀
  obtain ⟨hR₁_int, hR₁_le⟩ := clusterSubset_pooled_risk_le G₁ hθ₁ hθ₀₁ hθ₃_meas hindep₃ hCτ hσ
    hsubg₀₁ hsubg₃
  obtain ⟨hR₂_int, hR₂_le⟩ := clusterSubset_pooled_risk_le G₁ᶜ
    (fun k hk ↦ hθ₂ k (Finset.mem_compl.mp hk)) hθ₀₁ hθ₃_meas hindep₃ hCτ hσ hsubg₀₁ hsubg₃
  have horacle_int : Integrable oracleMin P :=
    hR₀_int.mono' (hR₀_int.aestronglyMeasurable.inf (hR₁_int.aestronglyMeasurable.inf
      hR₂_int.aestronglyMeasurable)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (le_min (sq_nonneg _) (sq_nonneg _)))]
        exact min_le_left _ _)
  have hpt_decomp : ∀ ω, infCand ω ≤ oracleMin ω + E_recᶜ.indicator R₀ ω := fun ω ↦ by
    by_cases hω : ω ∈ E_rec
    · have hnot : ω ∉ E_recᶜ := Set.notMem_compl_iff.mpr hω
      rw [Set.indicator_of_notMem hnot, add_zero]
      have hpair : sampleSplitClusterFirst hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) = G₁ ∨
          sampleSplitClusterFirst hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) = G₁ᶜ :=
        (sampleSplitClusterPair_eq_iff hd _ _ G₁).mp hω
      have hle0 : infCand ω ≤ R₀ ω := hinf_le_R₀ ω
      have hle1 : infCand ω ≤ ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω)
          (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) 1 - θ₀Star‖ ^ 2 :=
        Finset.inf'_le _ (Finset.mem_univ 1)
      have hle2 : infCand ω ≤ ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω)
          (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) 2 - θ₀Star‖ ^ 2 :=
        Finset.inf'_le _ (Finset.mem_univ 2)
      simp only [twoClusterCandidates_apply, Matrix.cons_val_one, Matrix.cons_val] at hle1 hle2
      rcases hpair with hG1 | hG2
      · have hS2 : sampleSplitClusterSecond hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) = G₁ᶜ := by
          rw [sampleSplitClusterSecond_def, hG1]
        rw [hG1] at hle1; rw [hS2] at hle2
        exact le_min hle0 (le_min hle1 hle2)
      · have hS2 : sampleSplitClusterSecond hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) = G₁ := by
          rw [sampleSplitClusterSecond_def, hG2, compl_compl]
        rw [hG2] at hle1; rw [hS2] at hle2
        exact le_min hle0 (le_min hle2 hle1)
    · rw [Set.indicator_of_mem hω]
      have hor_nn : 0 ≤ oracleMin ω := le_min (sq_nonneg _) (le_min (sq_nonneg _) (sq_nonneg _))
      linarith [hinf_le_R₀ ω]
  have hint_mono : ∫ ω, infCand ω ∂P ≤
      ∫ ω, oracleMin ω ∂P + ∫ ω in E_recᶜ, R₀ ω ∂P := by
    have hadd := integral_mono hinf_int (horacle_int.add (hR₀_int.indicator hE_rec_meas.compl))
      hpt_decomp
    simpa only [Pi.add_apply, integral_add horacle_int (hR₀_int.indicator hE_rec_meas.compl),
      integral_indicator hE_rec_meas.compl] using hadd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have horacle_bound : ∫ ω, oracleMin ω ∂P ≤
      (8 * Cτ / c_bal + 2) * twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ := by
    have hm1_ge : c_bal * (m : ℝ) ≤ 1 + (G₁.card : ℝ) := by
      have h1 : (twoClusterMinSize m G₁ : ℝ) ≤ G₁.card := by
        rw [twoClusterMinSize_def]; exact_mod_cast Nat.min_le_left _ _
      linarith
    have hm2_ge : c_bal * (m : ℝ) ≤ 1 + (G₁ᶜ.card : ℝ) := by
      have h1 : (twoClusterMinSize m G₁ : ℝ) ≤ G₁ᶜ.card := by
        rw [twoClusterMinSize_eq_min_card_compl]; exact_mod_cast Nat.min_le_right _ _
      linarith
    have hdiv1 : 8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (G₁.card : ℝ)) ≤
        (8 * Cτ / c_bal) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) := by
      rw [show (8 * Cτ / c_bal) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) =
          8 * Cτ * (d : ℝ) * σ ^ 2 / (c_bal * (m : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm1_ge
    have hdiv2 : 8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (G₁ᶜ.card : ℝ)) ≤
        (8 * Cτ / c_bal) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) := by
      rw [show (8 * Cτ / c_bal) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) =
          8 * Cτ * (d : ℝ) * σ ^ 2 / (c_bal * (m : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm2_ge
    have h0_le : ∫ ω, R₀ ω ∂P ≤ (8 * Cτ / c_bal + 2) * ((d : ℝ) * σ ^ 2) := by
      have hdir := integral_norm_sq_le_of_directional_tail
        (hθ₀₁.sub measurable_const).aestronglyMeasurable hCτ hσ hdir₀
      change ∫ ω, R₀ ω ∂P ≤ 4 * Cτ * (d : ℝ) * σ ^ 2 at hdir
      have h1 : 2 ≤ 1 / c_bal := (le_div_iff₀ hc_bal).mpr (by linarith)
      have h4C : 4 * Cτ ≤ 8 * Cτ / c_bal + 2 := by
        rw [show 8 * Cτ / c_bal = 8 * Cτ * (1 / c_bal) by ring]; nlinarith
      have hmul := mul_le_mul_of_nonneg_right h4C (by positivity : 0 ≤ (d : ℝ) * σ ^ 2)
      linarith
    have h1_le : ∫ ω, R₁ ω ∂P ≤
        (8 * Cτ / c_bal + 2) * ((d : ℝ) * σ ^ 2 / (m : ℝ) + ‖θ₀Star - μ₁‖ ^ 2) := by
      have hnn1 : 0 ≤ 2 * ((d : ℝ) * σ ^ 2 / (m : ℝ)) := by positivity
      have hnn2 : 0 ≤ (8 * Cτ / c_bal) * ‖θ₀Star - μ₁‖ ^ 2 := by positivity
      linarith
    have h2_le : ∫ ω, R₂ ω ∂P ≤
        (8 * Cτ / c_bal + 2) * ((d : ℝ) * σ ^ 2 / (m : ℝ) + ‖θ₀Star - μ₂‖ ^ 2) := by
      have hnn1 : 0 ≤ 2 * ((d : ℝ) * σ ^ 2 / (m : ℝ)) := by positivity
      have hnn2 : 0 ≤ (8 * Cτ / c_bal) * ‖θ₀Star - μ₂‖ ^ 2 := by positivity
      linarith
    have hint_0 : ∫ ω, oracleMin ω ∂P ≤ ∫ ω, R₀ ω ∂P :=
      integral_mono horacle_int hR₀_int fun ω ↦ min_le_left _ _
    have hint_1 : ∫ ω, oracleMin ω ∂P ≤ ∫ ω, R₁ ω ∂P :=
      integral_mono horacle_int hR₁_int fun ω ↦ (min_le_right _ _).trans (min_le_left _ _)
    have hint_2 : ∫ ω, oracleMin ω ∂P ≤ ∫ ω, R₂ ω ∂P :=
      integral_mono horacle_int hR₂_int fun ω ↦ (min_le_right _ _).trans (min_le_right _ _)
    rw [twoClusterOracleRateMin_def, Nat.cast_one, div_one, mul_one,
      mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (hint_0.trans h0_le) ?_
    rcases le_total (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) with h12 | h21
    · rw [min_eq_left h12]; exact hint_1.trans h1_le
    · rw [min_eq_right h21]; exact hint_2.trans h2_le
  have hcs_bound : ∫ ω in E_recᶜ, R₀ ω ∂P ≤ (32 * Cτ + 1) * σ ^ 2 * twoClusterTildeDelta m d := by
    have hcs := setIntegral_le_sqrt_measureReal_mul_sqrt_integral_sq hE_rec_meas.compl
      hR₀_int hR₀_sq_int
    have hsqrt_P : Real.sqrt (P.real E_recᶜ) ≤ Real.sqrt δ := Real.sqrt_le_sqrt hE_rec_compl
    have hsqrt_sq : Real.sqrt (∫ ω, R₀ ω ^ 2 ∂P) ≤ Real.sqrt (32 * Cτ * (d : ℝ) ^ 2 * σ ^ 4) :=
      Real.sqrt_le_sqrt hR₀_sq_le
    have hsqrt_eq : Real.sqrt (32 * Cτ * (d : ℝ) ^ 2 * σ ^ 4) =
        Real.sqrt (32 * Cτ) * (d : ℝ) * σ ^ 2 := by
      rw [mul_assoc (32 * Cτ), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq (Nat.cast_nonneg d),
        show σ ^ 4 = (σ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg σ), mul_assoc]
    have hsqrt_δ : Real.sqrt δ = 1 / ((m : ℝ) ^ 5 * (d : ℝ) ^ 5) := by
      have hδ_sq : δ = (1 / ((m : ℝ) ^ 5 * (d : ℝ) ^ 5)) ^ 2 := by
        dsimp only [δ]
        rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]; ring
      rw [hδ_sq, Real.sqrt_sq (by positivity)]
    have hd_mul_δ : (d : ℝ) * Real.sqrt δ ≤ 1 := by
      rw [hsqrt_δ]
      have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hm5 : (1 : ℝ) ≤ (m : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd_ge1
      have hden : (d : ℝ) ≤ (m : ℝ) ^ 5 * (d : ℝ) ^ 5 := by
        calc (d : ℝ) = 1 * 1 * (d : ℝ) := by ring
          _ ≤ (m : ℝ) ^ 5 * (d : ℝ) ^ 4 * (d : ℝ) := by gcongr
          _ = (m : ℝ) ^ 5 * (d : ℝ) ^ 5 := by ring
      rw [mul_one_div, div_le_one (by positivity)]
      exact hden
    have hsqrt_Cτ : Real.sqrt (32 * Cτ) ≤ 32 * Cτ + 1 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * Cτ + 1)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (32 * Cτ)])
    have h1_tilde := twoClusterTildeDelta_ge_one (hm2.trans' (by omega)) hd
    calc ∫ ω in E_recᶜ, R₀ ω ∂P
        ≤ Real.sqrt (P.real E_recᶜ) * Real.sqrt (∫ ω, R₀ ω ^ 2 ∂P) := hcs
      _ ≤ Real.sqrt δ * (Real.sqrt (32 * Cτ) * (d : ℝ) * σ ^ 2) :=
          mul_le_mul hsqrt_P (hsqrt_sq.trans_eq hsqrt_eq) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (32 * Cτ) * ((d : ℝ) * Real.sqrt δ) * σ ^ 2 := by ring
      _ ≤ (32 * Cτ + 1) * 1 * σ ^ 2 := by gcongr
      _ = (32 * Cτ + 1) * σ ^ 2 := by ring
      _ ≤ (32 * Cτ + 1) * σ ^ 2 * twoClusterTildeDelta m d := by
          nlinarith [show 0 ≤ (32 * Cτ + 1) * σ ^ 2 by positivity]
  linarith

private def maxCluster {m : ℕ} (G : Finset (Fin m)) : Finset (Fin m) :=
  if Gᶜ.card ≤ G.card then G else Gᶜ

private lemma maxCluster_card_ge {m : ℕ} (G : Finset (Fin m)) :
    m ≤ 2 * (maxCluster G).card := by
  have hsum : G.card + Gᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.add_sub_cancel' ((Finset.card_le_univ G).trans_eq (Fintype.card_fin m))
  dsimp only [maxCluster]
  split_ifs <;> omega

private lemma twoClusterAdaptiveEstimator_infCand_case2_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G₁ : Finset (Fin m)) {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₁_meas : ∀ k, Measurable (θ₁ k))
    (hθ₂_meas : ∀ k, Measurable (θ₂ k)) (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsep_small : ‖μ₁ - μ₂‖ ^ 2 <
      (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 * twoClusterTildeDelta m d) :
    ∫ ω, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
      ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
        θ₀Star‖ ^ 2) ∂P ≤
      (8 * Cτ / c_bal + 4) * (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
        (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 * twoClusterTildeDelta m d) := by
  obtain ⟨_, _, _, _, hc_half⟩ := balance_implications hm G₁ hc_bal hbal
  let S_fin : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S : Finset (Fin m) ↦ m ≤ 2 * S.card
  let Ghat : Ω → Finset (Fin m) := fun ω ↦
    sampleSplitClusterFirst hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω)
  let eventS : Finset (Fin m) → Set Ω := fun S ↦ {ω | maxCluster (Ghat ω) = S}
  let predS : Finset (Fin m) →
      Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) :=
    fun S ↦ {p | maxCluster (sampleSplitClusterFirst hd p.1 p.2) = S}
  have hpredS_meas : ∀ S : Finset (Fin m), MeasurableSet (predS S) := fun S ↦ by
    let Fs : Finset (Finset (Fin m)) := Finset.univ.filter fun G ↦ maxCluster G = S
    have heq : predS S = ⋃ G ∈ (Fs : Set (Finset (Fin m))),
        {p | sampleSplitClusterFirst hd p.1 p.2 = G} := by
      ext p
      simp only [predS, Fs, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨sampleSplitClusterFirst hd p.1 p.2, h, rfl⟩,
        fun ⟨G, hG, hEq⟩ ↦ hEq ▸ hG⟩
    rw [heq]
    exact MeasurableSet.biUnion Fs.countable_toSet fun G _ ↦
      measurableSet_sampleSplitClusterFirst_eq hd G
  have hpair_meas : Measurable (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) :=
    (measurable_pi_iff.mpr hθ₁_meas).prodMk (measurable_pi_iff.mpr hθ₂_meas)
  have hevent_meas : ∀ S : Finset (Fin m), MeasurableSet (eventS S) := fun S ↦
    hpair_meas (hpredS_meas S)
  let infCand : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
    ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
      θ₀Star‖ ^ 2)
  obtain ⟨hR₀_int, hinf_le_R₀, hinf_int⟩ := infCand_meas_and_integrable hd hθ₀₁ hθ₁_meas
    hθ₂_meas hθ₃_meas hCτ hσ hsubg₀₁
  have hsum_ind : ∀ {f : Ω → ℝ}, (∀ ω, ∑ S ∈ S_fin, (eventS S).indicator f ω = f ω) := by
    intro f ω
    have hmem : maxCluster (Ghat ω) ∈ S_fin :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, maxCluster_card_ge _⟩
    have hself : ω ∈ eventS (maxCluster (Ghat ω)) := rfl
    refine (Finset.sum_eq_single (maxCluster (Ghat ω))
      (fun S _ hSne ↦ Set.indicator_of_notMem (fun (hω : ω ∈ eventS S) ↦ hSne hω.symm) f)
      (fun hnot ↦ absurd hmem hnot)).trans (Set.indicator_of_mem hself f)
  have hsum_inf : ∫ ω, infCand ω ∂P = ∑ S ∈ S_fin, ∫ ω in eventS S, infCand ω ∂P := by
    have hfun : infCand = fun ω ↦ ∑ S ∈ S_fin, (eventS S).indicator infCand ω :=
      funext fun ω ↦ (hsum_ind (f := infCand) ω).symm
    conv_lhs => rw [hfun]
    rw [integral_finsetSum S_fin fun S _ ↦ hinf_int.indicator (hevent_meas S)]
    exact Finset.sum_congr rfl fun S _ ↦ integral_indicator (hevent_meas S)
  have hsum_prob : ∑ S ∈ S_fin, P.real (eventS S) = 1 := by
    have hfun : (fun _ : Ω ↦ (1 : ℝ)) = fun ω ↦ ∑ S ∈ S_fin, (eventS S).indicator (fun _ ↦ 1) ω :=
      funext fun ω ↦ (hsum_ind (f := fun _ ↦ (1 : ℝ)) ω).symm
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    rw [← h1]
    conv_rhs => rw [hfun]
    rw [integral_finsetSum S_fin fun S _ ↦ (integrable_const (1 : ℝ)).indicator (hevent_meas S)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_indicator (hevent_meas S), setIntegral_const, smul_eq_mul, mul_one]
  have hfactor : ∀ (S : Finset (Fin m))
      {g : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ},
      Measurable g → Integrable (fun ω ↦ g (θ₀₁ ω, fun k ↦ θ₃ k ω)) P →
      ∫ ω in eventS S, g (θ₀₁ ω, fun k ↦ θ₃ k ω) ∂P =
        P.real (eventS S) * ∫ ω, g (θ₀₁ ω, fun k ↦ θ₃ k ω) ∂P := by
    intro S g hg_meas hg_int
    let ind : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
      (predS S).indicator (fun _ ↦ 1)
    have hind_meas : Measurable ind := measurable_one.indicator (hpredS_meas S)
    have hind_comp : IndepFun (fun ω ↦ ind (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω))
        (fun ω ↦ g (θ₀₁ ω, fun k ↦ θ₃ k ω)) P :=
      hindep01_3.symm.comp hind_meas hg_meas
    have hind_int_eq : ∫ ω, ind (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω) ∂P = P.real (eventS S) := by
      have heq : (fun ω ↦ ind (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) =
          (eventS S).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [ind, eventS, predS, Ghat, Set.indicator]
      rw [heq, integral_indicator (hevent_meas S), setIntegral_const, smul_eq_mul, mul_one]
    have hmul_eq : (fun ω ↦ ind (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω) * g (θ₀₁ ω, fun k ↦ θ₃ k ω)) =
        (eventS S).indicator (fun ω ↦ g (θ₀₁ ω, fun k ↦ θ₃ k ω)) := by
      ext ω
      by_cases hω : ω ∈ eventS S
      · have hp : (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω) ∈ predS S := hω
        simp only [ind, Set.indicator_of_mem hω, Set.indicator_of_mem hp, one_mul]
      · have hp : (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω) ∉ predS S := hω
        simp only [ind, Set.indicator_of_notMem hω, Set.indicator_of_notMem hp, zero_mul]
    rw [← integral_indicator (hevent_meas S), ← hmul_eq,
      hind_comp.integral_fun_mul_eq_mul_integral
        (hind_meas.comp hpair_meas).aestronglyMeasurable hg_int.aestronglyMeasurable,
      hind_int_eq]
  have hS_bound : ∀ S ∈ S_fin, ∫ ω in eventS S, infCand ω ∂P ≤ P.real (eventS S) *
      ((8 * Cτ / c_bal + 4) * (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
        (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 * twoClusterTildeDelta m d)) := by
    intro S hS
    have hS_card : (1 / 2 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
      have hmS : m ≤ 2 * S.card := (Finset.mem_filter.mp hS).2
      have hmS_r : (m : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hmS
      linarith
    obtain ⟨_, hintS, hmin_le⟩ := min_targetOnly_arbitrarySubset_risk_le hm G₁ hθ₁ hθ₂ hθ₀₁
      hθ₃_meas hindep₃ hCτ hσ hsubg₀₁ hsubg₃ S (by norm_num) hS_card hc_bal hbal
    have hle_0 : ∫ ω in eventS S, infCand ω ∂P ≤ ∫ ω in eventS S, ‖θ₀₁ ω - θ₀Star‖ ^ 2 ∂P :=
      setIntegral_mono_on hinf_int.integrableOn hR₀_int.integrableOn (hevent_meas S)
        fun ω _ ↦ hinf_le_R₀ ω
    have hle_S : ∫ ω in eventS S, infCand ω ∂P ≤
        ∫ ω in eventS S, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P := by
      refine setIntegral_mono_on hinf_int.integrableOn hintS.integrableOn (hevent_meas S) ?_
      intro ω hω
      have hmax : maxCluster (Ghat ω) = S := hω
      have hcases : S = sampleSplitClusterFirst hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) ∨
          S = sampleSplitClusterSecond hd (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) := by
        rw [← hmax, sampleSplitClusterSecond_def]
        dsimp only [Ghat, maxCluster]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcases with h1 | h2
      · have hle := Finset.inf'_le (fun j : Fin 3 ↦ ‖twoClusterCandidates hd (θ₀₁ ω)
            (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j - θ₀Star‖ ^ 2)
          (Finset.mem_univ 1)
        refine hle.trans_eq ?_
        rw [twoClusterCandidates_apply, Matrix.cons_val_one, Matrix.cons_val_zero, h1]
      · have hle := Finset.inf'_le (fun j : Fin 3 ↦ ‖twoClusterCandidates hd (θ₀₁ ω)
            (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j - θ₀Star‖ ^ 2)
          (Finset.mem_univ 2)
        refine hle.trans_eq ?_
        rw [twoClusterCandidates_apply, h2]; simp
    have hf₀ : ∫ ω in eventS S, ‖θ₀₁ ω - θ₀Star‖ ^ 2 ∂P =
        P.real (eventS S) * ∫ ω, ‖θ₀₁ ω - θ₀Star‖ ^ 2 ∂P :=
      hfactor S (g := fun p ↦ ‖p.1 - θ₀Star‖ ^ 2)
        ((measurable_fst.sub measurable_const).norm.pow_const 2) hR₀_int
    have hfS :
        ∫ ω in eventS S, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P =
          P.real (eventS S) *
            ∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P :=
      hfactor S (g := fun p ↦ ‖twoClusterPoolSubset p.1 p.2 S - θ₀Star‖ ^ 2)
        (((measurable_twoClusterPoolSubset S).sub measurable_const).norm.pow_const 2) hintS
    have hmin_fac : ∫ ω in eventS S, infCand ω ∂P ≤
        P.real (eventS S) * min (∫ ω, ‖θ₀₁ ω - θ₀Star‖ ^ 2 ∂P)
          (∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P) := by
      rw [mul_min_of_nonneg _ _ measureReal_nonneg]
      exact le_min (hle_0.trans_eq hf₀) (hle_S.trans_eq hfS)
    rw [min_eq_right hc_half] at hmin_le
    refine hmin_fac.trans (mul_le_mul_of_nonneg_left (hmin_le.trans ?_) measureReal_nonneg)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsep_small.le) (by positivity)
  rw [hsum_inf]
  calc ∑ S ∈ S_fin, ∫ ω in eventS S, infCand ω ∂P
      ≤ ∑ S ∈ S_fin, P.real (eventS S) *
          ((8 * Cτ / c_bal + 4) * (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 * twoClusterTildeDelta m d)) :=
        Finset.sum_le_sum hS_bound
    _ = (∑ S ∈ S_fin, P.real (eventS S)) *
          ((8 * Cτ / c_bal + 4) * (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
              twoClusterTildeDelta m d)) := by
        rw [Finset.sum_mul]
    _ = (8 * Cτ / c_bal + 4) * (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
          (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 * twoClusterTildeDelta m d) := by
        rw [hsum_prob, one_mul]

end PrivateHelpers

/-! ### 3. Adaptive Two-Cluster Risk Theorems (`thm:two-cluster-mse`,
`cor:two-cluster-log-adaptation`) -/

section RiskTheorems

/-- **Adaptive Two-Cluster MSE Bound (Theorem 18, general scale `σ` form)**:
under balanced two-cluster source structure (`c_bal * m ≤ m_min`), independent splits
`θ₀₂ ⟂ (θ₀₁, θ₁, θ₂, θ₃)`, `(θ₀₁, θ₃) ⟂ (θ₁, θ₂)`, `θ₁ ⟂ θ₂`, independent split-1 and split-3
coordinate errors, and directional centered sub-Gaussian tails `(Cτ, σ)`, Algorithm 1 satisfies
`E[‖θ̂₀ - θ₀⋆‖²] ≤ twoClusterRiskConst Cτ c_bal * (M_cl^∧ + σ² Δ̃_{m, d} + σ²)`. -/
theorem twoClusterAdaptiveEstimator_mse_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (G₁ : Finset (Fin m))
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₀₂ : Measurable θ₀₂)
    (hθ₁_meas : ∀ k, Measurable (θ₁ k)) (hθ₂_meas : ∀ k, Measurable (θ₂ k))
    (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep02 : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P)
    (hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P)
    (hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P)
    (hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₀₂ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P) :
    Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterRiskConst Cτ c_bal *
          (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            σ ^ 2 * twoClusterTildeDelta m d + σ ^ 2) := by
  let infCand : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
    ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
      θ₀Star‖ ^ 2)
  obtain ⟨_, _, hinf_int⟩ := infCand_meas_and_integrable hd hθ₀₁ hθ₁_meas hθ₂_meas hθ₃_meas
    hCτ hσ hsubg₀₁
  obtain ⟨hint_ad, hsel_le⟩ := threeWayValidationSelector_mse_le hd hθ₀₁ hθ₀₂ hθ₁_meas hθ₂_meas
    hθ₃_meas hindep02 hCτ hσ (fun a ha t ht ↦ (hsubg₀₂ a ha).measureReal_gt_le ht) hinf_int
  refine ⟨hint_ad, hsel_le.trans ?_⟩
  let M_cl := twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖
  let K_inf : ℝ := (8 * Cτ / c_bal + 4) * (1 + 10 * twoClusterRecoveryConst Cτ c_bal / c_bal) +
    (32 * Cτ + 1)
  have hM_nn : 0 ≤ M_cl := twoClusterOracleRateMin_nonneg d m 1 σ _ _
  have hΔ_nn : 0 ≤ twoClusterTildeDelta m d := twoClusterTildeDelta_nonneg hm hd
  have hrec_pos := twoClusterRecoveryConst_pos hCτ hc_bal
  have hinf_bound : ∫ ω, infCand ω ∂P ≤ K_inf * (M_cl + σ ^ 2 * twoClusterTildeDelta m d) := by
    by_cases hsep : (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
        twoClusterTildeDelta m d ≤ ‖μ₁ - μ₂‖ ^ 2
    · have hc1 := twoClusterAdaptiveEstimator_infCand_case1_le hd hm G₁ hc_bal hbal hθ₁ hθ₂
        hθ₀₁ hθ₁_meas hθ₂_meas hθ₃_meas hindep12 hindep₁ hindep₃ hCτ hσ hsubg₀₁ hsubg₁ hsubg₂
        hsubg₃ hsep
      have hc_M : 8 * Cτ / c_bal + 2 ≤ K_inf := by
        dsimp only [K_inf]
        have h1 : 0 ≤ (8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) := by
          positivity
        nlinarith
      have hc_Δ : 32 * Cτ + 1 ≤ K_inf := by
        dsimp only [K_inf]
        have h1 : 0 ≤ (8 * Cτ / c_bal + 4) *
            (1 + 10 * twoClusterRecoveryConst Cτ c_bal / c_bal) := by positivity
        linarith
      have h1 : (8 * Cτ / c_bal + 2) * M_cl ≤ K_inf * M_cl :=
        mul_le_mul_of_nonneg_right hc_M hM_nn
      have h2 : (32 * Cτ + 1) * σ ^ 2 * twoClusterTildeDelta m d ≤
          K_inf * (σ ^ 2 * twoClusterTildeDelta m d) := by
        rw [mul_assoc (32 * Cτ + 1)]
        exact mul_le_mul_of_nonneg_right hc_Δ (by positivity)
      linarith
    · push Not at hsep
      have hc2 := twoClusterAdaptiveEstimator_infCand_case2_le hd hm G₁ hc_bal hbal hθ₁ hθ₂
        hθ₀₁ hθ₁_meas hθ₂_meas hθ₃_meas hindep01_3 hindep₃ hCτ hσ hsubg₀₁ hsubg₃ hsep
      have hsub : (8 * Cτ / c_bal + 4) *
          (M_cl + (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
            twoClusterTildeDelta m d) ≤
          K_inf * (M_cl + σ ^ 2 * twoClusterTildeDelta m d) := by
        have hA_nn : 0 ≤ 10 * twoClusterRecoveryConst Cτ c_bal / c_bal := by positivity
        have hK_ge : 8 * Cτ / c_bal + 4 ≤ K_inf := by
          dsimp only [K_inf]
          have h1 : 0 ≤ (8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) := by
            positivity
          have h2 : 0 ≤ 32 * Cτ + 1 := by positivity
          nlinarith
        have hK_ge2 : (8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) ≤
            K_inf := by
          dsimp only [K_inf]
          have h1 : 0 ≤ (8 * Cτ / c_bal + 4) := by positivity
          have h2 : 0 ≤ 32 * Cτ + 1 := by positivity
          nlinarith
        rw [mul_add, mul_add]
        have hm1 : (8 * Cτ / c_bal + 4) * M_cl ≤ K_inf * M_cl :=
          mul_le_mul_of_nonneg_right hK_ge hM_nn
        have hm2 : (8 * Cτ / c_bal + 4) * ((10 * twoClusterRecoveryConst Cτ c_bal / c_bal) *
            σ ^ 2 * twoClusterTildeDelta m d) ≤ K_inf * (σ ^ 2 * twoClusterTildeDelta m d) := by
          rw [show (8 * Cτ / c_bal + 4) * ((10 * twoClusterRecoveryConst Cτ c_bal / c_bal) *
              σ ^ 2 * twoClusterTildeDelta m d) =
              ((8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal)) *
                (σ ^ 2 * twoClusterTildeDelta m d) by ring]
          exact mul_le_mul_of_nonneg_right hK_ge2 (by positivity)
        linarith
      exact hc2.trans hsub
  have hlog3 : Real.log 3 + 1 ≤ 3 := by linarith [log_three_lt_two_risk]
  have hpen_le : 32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (Real.log 3 + 1) ≤
      96 * (msCalibConst Cτ) ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hlog3 (by positivity)).trans_eq (by ring)
  have hrisk_eq : twoClusterRiskConst Cτ c_bal = 2 * K_inf + 96 * (msCalibConst Cτ) ^ 2 := by
    rw [twoClusterRiskConst_def]
  have hK_nn : 0 ≤ K_inf := by dsimp only [K_inf]; positivity
  rw [hrisk_eq]
  have h1 : 0 ≤ (2 * K_inf) * σ ^ 2 := by positivity
  have h2 : 0 ≤ (96 * (msCalibConst Cτ) ^ 2) * (M_cl + σ ^ 2 * twoClusterTildeDelta m d) := by
    positivity
  change 2 * (∫ ω, infCand ω ∂P) + 32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (Real.log 3 + 1) ≤ _
  linarith

/-- **Adaptive Two-Cluster MSE Bound (Theorem 18, `σ = τ / √n_dom` form)**:
specialization of `twoClusterAdaptiveEstimator_mse_le` to split sample size `n_dom ≥ 1` and
sub-Gaussian scale `τ > 0`. -/
theorem twoClusterAdaptiveEstimator_mse_le_of_sampleSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G₁ : Finset (Fin m)) {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₀₂ : Measurable θ₀₂)
    (hθ₁_meas : ∀ k, Measurable (θ₁ k)) (hθ₂_meas : ∀ k, Measurable (θ₂ k))
    (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep02 : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P)
    (hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P)
    (hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P)
    (hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ τ : ℝ} {n_dom : ℕ} (hCτ : 0 < Cτ) (hτ : 0 < τ) (hn_dom : 1 ≤ n_dom)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₀₂ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P) :
    Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterRiskConst Cτ c_bal *
          (twoClusterOracleRateMin d m n_dom τ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            (τ ^ 2 / (n_dom : ℝ)) * twoClusterTildeDelta m d + τ ^ 2 / (n_dom : ℝ)) := by
  have hn_pos : (0 : ℝ) < n_dom := Nat.cast_pos.mpr hn_dom
  have hσ_pos : 0 < τ / Real.sqrt (n_dom : ℝ) := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  have hσ_sq : (τ / Real.sqrt (n_dom : ℝ)) ^ 2 = τ ^ 2 / (n_dom : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
  have hrate_eq : twoClusterOracleRateMin d m 1 (τ / Real.sqrt (n_dom : ℝ))
        ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ =
      twoClusterOracleRateMin d m n_dom τ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ := by
    rw [twoClusterOracleRateMin_def, twoClusterOracleRateMin_def, hσ_sq]
    congr 1
    · rw [Nat.cast_one, div_one]; ring
    · rw [Nat.cast_one, mul_one]; congr 1; ring
  obtain ⟨hint, hle⟩ := twoClusterAdaptiveEstimator_mse_le hd hm G₁ hc_bal hbal hθ₁ hθ₂
    hθ₀₁ hθ₀₂ hθ₁_meas hθ₂_meas hθ₃_meas hindep02 hindep01_3 hindep12 hindep₁ hindep₃
    hCτ hσ_pos hsubg₀₁ hsubg₀₂ hsubg₁ hsubg₂ hsubg₃
  refine ⟨hint, hle.trans_eq ?_⟩
  rw [hrate_eq, hσ_sq]

/-- Verbatim `twoClusterOracleBenchmark` consequence of `twoClusterAdaptiveEstimator_mse_le`
via `twoClusterOracleRateMin_le_twoClusterOracleBenchmark`. -/
theorem twoClusterAdaptiveEstimator_mse_le_benchmark {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G₁ : Finset (Fin m)) {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₀₂ : Measurable θ₀₂)
    (hθ₁_meas : ∀ k, Measurable (θ₁ k)) (hθ₂_meas : ∀ k, Measurable (θ₂ k))
    (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep02 : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P)
    (hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P)
    (hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P)
    (hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ τ : ℝ} {n_dom : ℕ} (hCτ : 0 < Cτ) (hτ : 0 < τ) (hn_dom : 1 ≤ n_dom)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₀₂ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P) :
    Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterRiskConst Cτ c_bal *
          (twoClusterOracleBenchmark d m n_dom τ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            (τ ^ 2 / (n_dom : ℝ)) * twoClusterTildeDelta m d + τ ^ 2 / (n_dom : ℝ)) := by
  obtain ⟨hint, hle⟩ := twoClusterAdaptiveEstimator_mse_le_of_sampleSize hd hm G₁ hc_bal hbal
    hθ₁ hθ₂ hθ₀₁ hθ₀₂ hθ₁_meas hθ₂_meas hθ₃_meas hindep02 hindep01_3 hindep12 hindep₁ hindep₃
    hCτ hτ hn_dom hsubg₀₁ hsubg₀₂ hsubg₁ hsubg₂ hsubg₃
  refine ⟨hint, hle.trans ?_⟩
  have hbm := twoClusterOracleRateMin_le_twoClusterOracleBenchmark d m n_dom τ
    ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖
  have hC_pos := twoClusterRiskConst_pos hCτ hc_bal
  gcongr

/-- **Logarithmic Adaptation Corollary**:
in the setting of `twoClusterAdaptiveEstimator_mse_le_of_sampleSize`, whenever `m ≤ C_m * d`
(`0 < C_m`), the adaptive two-cluster estimator achieves MSE bounded by
`twoClusterLogConst Cτ c_bal C_m * Real.log (m * d) * oracleRate d m h^cl (fun _ ↦ n_dom) τ`. -/
theorem twoClusterAdaptiveEstimator_log_adaptation_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G₁ : Finset (Fin m)) {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₀₂ : Measurable θ₀₂)
    (hθ₁_meas : ∀ k, Measurable (θ₁ k)) (hθ₂_meas : ∀ k, Measurable (θ₂ k))
    (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep02 : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P)
    (hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P)
    (hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P)
    (hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ τ : ℝ} {n_dom : ℕ} (hCτ : 0 < Cτ) (hτ : 0 < τ) (hn_dom : 1 ≤ n_dom)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₀₂ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_dom : ℝ)) P)
    {C_m : ℝ} (hC_m : 0 < C_m) (hm_le : (m : ℝ) ≤ C_m * (d : ℝ)) :
    Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterLogConst Cτ c_bal C_m * Real.log ((m : ℝ) * (d : ℝ)) *
          oracleRate d m (twoClusterBiasVec G₁ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖)
            (fun _ ↦ n_dom) τ := by
  obtain ⟨hm2, _, _, _, _⟩ := balance_implications hm G₁ hc_bal hbal
  obtain ⟨hint, hmse⟩ := twoClusterAdaptiveEstimator_mse_le_of_sampleSize hd hm G₁ hc_bal hbal
    hθ₁ hθ₂ hθ₀₁ hθ₀₂ hθ₁_meas hθ₂_meas hθ₃_meas hindep02 hindep01_3 hindep12 hindep₁ hindep₃
    hCτ hτ hn_dom hsubg₀₁ hsubg₀₂ hsubg₁ hsubg₂ hsubg₃
  refine ⟨hint, hmse.trans ?_⟩
  let σ2 : ℝ := τ ^ 2 / (n_dom : ℝ)
  let L : ℝ := Real.log ((m : ℝ) * (d : ℝ))
  let R_cl : ℝ := oracleRate d m (twoClusterBiasVec G₁ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖)
    (fun _ ↦ n_dom) τ
  let M_min : ℝ := twoClusterOracleRateMin d m n_dom τ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n_dom := Nat.cast_pos.mpr hn_dom
  have hL_ge : (1 / 2 : ℝ) ≤ L :=
    half_le_log_two_risk.trans (Real.log_le_log zero_lt_two (by nlinarith))
  have h1_le_2L : 1 ≤ 2 * L := by linarith
  have hequiv := oracleRate_twoClusterBiasVec_equiv d m hm G₁ hc_bal hbal
    (norm_nonneg (θ₀Star - μ₁)) (norm_nonneg (θ₀Star - μ₂)) hn_dom (fun _ ↦ rfl) τ
  have hM_le : M_min ≤ 2 * R_cl := by linarith [hequiv.1]
  have hbase_le_M : (d : ℝ) * σ2 / (m : ℝ) ≤ M_min := by
    rw [show M_min = min ((d : ℝ) * τ ^ 2 / (n_dom : ℝ))
        ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) +
          min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2)) from twoClusterOracleRateMin_def _ _ _ _ _ _]
    have hmin_nn : 0 ≤ min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) :=
      le_min (sq_nonneg _) (sq_nonneg _)
    have hleft : (d : ℝ) * σ2 / (m : ℝ) ≤ (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := by
      rw [show (d : ℝ) * σ2 / (m : ℝ) = ((d : ℝ) * τ ^ 2 / (n_dom : ℝ)) / (m : ℝ) by
        dsimp only [σ2]; ring]
      exact div_le_self (by positivity) (by linarith)
    have hright : (d : ℝ) * σ2 / (m : ℝ) ≤ (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) +
        min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) := by
      rw [show (d : ℝ) * σ2 / (m : ℝ) = (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) by
        dsimp only [σ2]; ring]
      linarith
    exact le_min hleft hright
  have hbase_le_R : (d : ℝ) * σ2 / (m : ℝ) ≤ 2 * R_cl := hbase_le_M.trans hM_le
  have hR_nn : 0 ≤ R_cl := oracleRate_nonneg d m _ _ _
  have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; positivity
  have hM_4L : M_min ≤ 4 * L * R_cl := by nlinarith
  have ht1 : σ2 * (((d : ℝ) + L) / (m : ℝ)) ≤ 3 * L * ((d : ℝ) * σ2 / (m : ℝ)) := by
    have h1 : σ2 * ((d : ℝ) / (m : ℝ)) ≤ 2 * L * ((d : ℝ) * σ2 / (m : ℝ)) := by
      rw [show σ2 * ((d : ℝ) / (m : ℝ)) = 1 * ((d : ℝ) * σ2 / (m : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right h1_le_2L (by positivity)
    have h2 : σ2 * (L / (m : ℝ)) ≤ L * ((d : ℝ) * σ2 / (m : ℝ)) := by
      rw [show σ2 * (L / (m : ℝ)) = L * (1 * σ2 / (m : ℝ)) by ring]
      gcongr
    linarith [show σ2 * (((d : ℝ) + L) / (m : ℝ)) =
      σ2 * ((d : ℝ) / (m : ℝ)) + σ2 * (L / (m : ℝ)) by ring]
  have ht2 : σ2 * (Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) / (m : ℝ)) ≤
      (6 * C_m + 1) * L * ((d : ℝ) * σ2 / (m : ℝ)) := by
    have hsum_le : (d : ℝ) + L ≤ 6 * L ^ 2 * (d : ℝ) := by
      have hL_nn : 0 ≤ L := by linarith
      have h4L2 : 1 ≤ 4 * L ^ 2 := by nlinarith
      have h1 : (d : ℝ) ≤ 4 * L ^ 2 * (d : ℝ) := by nlinarith
      have h2 : L ≤ 2 * L ^ 2 * (d : ℝ) := by nlinarith
      linarith
    have hmul_le : (m : ℝ) * ((d : ℝ) + L) ≤ 6 * C_m * (L * (d : ℝ)) ^ 2 := by
      calc (m : ℝ) * ((d : ℝ) + L)
          ≤ (C_m * (d : ℝ)) * (6 * L ^ 2 * (d : ℝ)) :=
            mul_le_mul hm_le hsum_le (by linarith) (by positivity)
        _ = 6 * C_m * (L * (d : ℝ)) ^ 2 := by ring
    have hC_sq : Real.sqrt (6 * C_m) ≤ 6 * C_m + 1 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * C_m + 1)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (6 * C_m)])
    have hsqrt_le : Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) ≤ (6 * C_m + 1) * (L * (d : ℝ)) :=
      (Real.sqrt_le_sqrt hmul_le).trans (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        exact mul_le_mul_of_nonneg_right hC_sq (by positivity))
    have hdiv_le : Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) / (m : ℝ) ≤
        (6 * C_m + 1) * L * ((d : ℝ) / (m : ℝ)) := by
      rw [show (6 * C_m + 1) * L * ((d : ℝ) / (m : ℝ)) =
        ((6 * C_m + 1) * (L * (d : ℝ))) / (m : ℝ) by ring]
      exact div_le_div_of_nonneg_right hsqrt_le hm_pos.le
    calc σ2 * (Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) / (m : ℝ))
        ≤ σ2 * ((6 * C_m + 1) * L * ((d : ℝ) / (m : ℝ))) := mul_le_mul_of_nonneg_left hdiv_le hσ2_nn
      _ = (6 * C_m + 1) * L * ((d : ℝ) * σ2 / (m : ℝ)) := by ring
  have h1_le_Cmdm : 1 ≤ C_m * ((d : ℝ) / (m : ℝ)) := by
    rw [show C_m * ((d : ℝ) / (m : ℝ)) = (C_m * (d : ℝ)) / (m : ℝ) by ring, one_le_div hm_pos]
    exact hm_le
  have ht3 : σ2 * L ≤ C_m * L * ((d : ℝ) * σ2 / (m : ℝ)) := by
    calc σ2 * L = (L * σ2) * 1 := by ring
      _ ≤ (L * σ2) * (C_m * ((d : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le_Cmdm (by positivity)
      _ = C_m * L * ((d : ℝ) * σ2 / (m : ℝ)) := by ring
  have ht4 : σ2 ≤ 2 * C_m * L * ((d : ℝ) * σ2 / (m : ℝ)) := by
    calc σ2 = σ2 * 1 * 1 := by ring
      _ ≤ σ2 * (2 * L) * (C_m * ((d : ℝ) / (m : ℝ))) := by gcongr
      _ = 2 * C_m * L * ((d : ℝ) * σ2 / (m : ℝ)) := by ring
  have hdelta_sum : σ2 * twoClusterTildeDelta m d + σ2 ≤
      (9 * C_m + 4) * L * ((d : ℝ) * σ2 / (m : ℝ)) := by
    rw [twoClusterTildeDelta_def]
    change σ2 * (((d : ℝ) + L) / (m : ℝ) + Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) / (m : ℝ) + L) +
      σ2 ≤ _
    linarith [show σ2 * (((d : ℝ) + L) / (m : ℝ) +
        Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) / (m : ℝ) + L) + σ2 =
      σ2 * (((d : ℝ) + L) / (m : ℝ)) +
        σ2 * (Real.sqrt ((m : ℝ) * ((d : ℝ) + L)) / (m : ℝ)) + σ2 * L + σ2 by ring]
  have hdelta_R : σ2 * twoClusterTildeDelta m d + σ2 ≤ (18 * C_m + 8) * L * R_cl := by
    calc σ2 * twoClusterTildeDelta m d + σ2
        ≤ ((9 * C_m + 4) * L) * ((d : ℝ) * σ2 / (m : ℝ)) := by
          simpa only [mul_assoc] using hdelta_sum
      _ ≤ ((9 * C_m + 4) * L) * (2 * R_cl) := mul_le_mul_of_nonneg_left hbase_le_R (by positivity)
      _ = (18 * C_m + 8) * L * R_cl := by ring
  have hinner : M_min + σ2 * twoClusterTildeDelta m d + σ2 ≤ (18 * C_m + 12) * L * R_cl := by
    linarith
  have hC_pos := twoClusterRiskConst_pos hCτ hc_bal
  rw [twoClusterLogConst_def]
  exact (mul_le_mul_of_nonneg_left hinner hC_pos.le).trans_eq (by ring)

end RiskTheorems

end Papers.arxiv_2605_09471

end
