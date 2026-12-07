module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2602_18184.Amplification
public import Papers.arxiv_2602_18184.BernsteinErrata
public import Papers.arxiv_2602_18184.Defs
public import Papers.arxiv_2602_18184.IndependentBounds
public import Papers.arxiv_2602_18184.PoissonGammaBernstein
public import Papers.arxiv_2602_18184.PoissonGammaMoments
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Moment-Matched Numerical Comparisons, COVID-19 Surveillance, and Non-Vacuity Witnesses

Formalizes the concrete parameterizations and control-limit instantiations in Sections 5.1 and 6
of Doumas and Spektor (`arXiv:2602.18184v2`), together with joint non-vacuity witnesses on canonical
product and Poisson-Gamma mixture spaces for every main theorem of the formalization.

## Main declarations

* `compR`, `compP`, `compMeanSum_eq`, `compVarSum_eq`, `compMeanKappa_eq`,
  `compControlLimitIndep_sq_eq`, `compControlLimitIndep_bounds`,
  `compControlLimitDep_sq_eq`, `compControlLimitDep_bounds`, `compDepKolmogorov_le`: exact
  identities and bounds for the `n = 20` moment-matched design (Section 5.1, Table 2).
* `covidMu`, `covidKappa`, `covidTotalCumMean_eq`, `covidTweedieVariance_eq`,
  `covidControlLimit05_bounds`, `covidControlLimit01_bounds`, `covidSurveillance_control05`,
  `covidSurveillance_control01`: exact Tweedie-NB2 variance, control limits, and finite-sample
  coverage guarantees for the 5-region, 12-week COVID-19 surveillance data (Section 6).
* `independentNBJointMeasure`, `hasJointWitness_all_theorems`: canonical product-measure and
  Poisson-Gamma joint non-vacuity witnesses simultaneously inhabiting the hypotheses of
  `markov_deviation_nb_sampleMean`, `kolmogorov_nb_indep`, `kolmogorov_tweedie_control_limit`,
  `kolmogorov_poisson_gamma_dep`, `bernstein_poisson_gamma_dep`, and
  `amplification_under_gamma_mixing_strict_of_pos`.

## Source correspondence

* `paper_corrected_final_version.tex` §§5.1, 6 (`L569–611`, `L695–736`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2602_18184

/-! ### Section 1: Canonical Product Measure for Independent Negative Binomial Vectors -/

/-- Canonical product probability measure on `Fin n → ℕ` with coordinate laws
`negativeBinomialMeasure (r i) (p i)`. -/
def independentNBJointMeasure {n : ℕ} (r p : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun i ↦ negativeBinomialMeasure (r i) (p i)

theorem independentNBJointMeasure_def {n : ℕ} (r p : Fin n → ℝ) :
    independentNBJointMeasure r p = Measure.pi fun i ↦ negativeBinomialMeasure (r i) (p i) := by
  unfold independentNBJointMeasure; rfl

theorem isProbabilityMeasure_independentNBJointMeasure {n : ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbabilityMeasure (independentNBJointMeasure r p) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (negativeBinomialMeasure (r i) (p i)) :=
    fun i ↦ isProbabilityMeasure_negativeBinomialMeasure (hr i) (hp0 i) (hp1 i)
  rw [independentNBJointMeasure_def]
  infer_instance

theorem hasLaw_coord_independentNBJointMeasure {n : ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) (i : Fin n) :
    HasLaw (fun y : Fin n → ℕ ↦ y i) (negativeBinomialMeasure (r i) (p i))
      (independentNBJointMeasure r p) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (negativeBinomialMeasure (r j) (p j)) :=
    fun j ↦ isProbabilityMeasure_negativeBinomialMeasure (hr j) (hp0 j) (hp1 j)
  rw [independentNBJointMeasure_def]
  exact (measurePreserving_eval (fun j ↦ negativeBinomialMeasure (r j) (p j)) i).hasLaw

theorem iIndepFun_coord_independentNBJointMeasure {n : ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    iIndepFun (fun i (y : Fin n → ℕ) ↦ y i) (independentNBJointMeasure r p) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (negativeBinomialMeasure (r j) (p j)) :=
    fun j ↦ isProbabilityMeasure_negativeBinomialMeasure (hr j) (hp0 j) (hp1 j)
  rw [independentNBJointMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin n) (m : ℕ) ↦ m) fun _ ↦ measurable_id.aemeasurable

/-! ### Section 2: Section 5.1 Moment-Matched Comparison Parameters (`n = 20`) -/

/-- Shape parameters `r_i` cycling over `(3, 5, 8)` for `i : Fin 20` (Section 5.1). -/
def compR (i : Fin 20) : ℝ :=
  if i.1 % 3 = 0 then 3 else if i.1 % 3 = 1 then 5 else 8

/-- Success probabilities `p_i` cycling over `(0.3, 0.5, 0.7)` for `i : Fin 20` (Section 5.1). -/
def compP (i : Fin 20) : ℝ :=
  if i.1 % 3 = 0 then 3 / 10 else if i.1 % 3 = 1 then 1 / 2 else 7 / 10

theorem compR_pos (i : Fin 20) : 0 < compR i := by
  fin_cases i <;> norm_num [compR]

theorem compP_pos (i : Fin 20) : 0 < compP i := by
  fin_cases i <;> norm_num [compP]

theorem compP_lt_one (i : Fin 20) : compP i < 1 := by
  fin_cases i <;> norm_num [compP]

/-- Exact total mean `∑ i, E[X_i] = 732 / 7` (`≈ 104.57`) for the Section 5.1 parameters. -/
theorem compMeanSum_eq : ∑ i : Fin 20, nbMean (compR i) (compP i) = 732 / 7 := by
  have hsum : (∑ i : Fin 20, nbMean (compR i) (compP i)) =
      ∑ k ∈ Finset.range 20,
        nbMean (if k % 3 = 0 then 3 else if k % 3 = 1 then 5 else 8)
          (if k % 3 = 0 then 3 / 10 else if k % 3 = 1 then 1 / 2 else 7 / 10) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nbMean_def]
  norm_num

/-- Exact total variance `∑ i, Var(X_i) = 38620 / 147` (`≈ 262.72`) for Section 5.1. -/
theorem compVarSum_eq : ∑ i : Fin 20, nbVariance (compR i) (compP i) = 38620 / 147 := by
  have hsum : (∑ i : Fin 20, nbVariance (compR i) (compP i)) =
      ∑ k ∈ Finset.range 20,
        nbVariance (if k % 3 = 0 then 3 else if k % 3 = 1 then 5 else 8)
          (if k % 3 = 0 then 3 / 10 else if k % 3 = 1 then 1 / 2 else 7 / 10) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nbVariance_def]
  norm_num

/-- Average dispersion `mean (1 / r_i) = 269 / 1200` (`1 / mean_kappa ≈ 4.46`, rounded to `α_d = 4`)
for Section 5.1. -/
theorem compMeanKappa_eq :
    (∑ i : Fin 20, tweedieDispersion (compR i)) / 20 = 269 / 1200 := by
  have hsum : (∑ i : Fin 20, tweedieDispersion (compR i)) =
      ∑ k ∈ Finset.range 20,
        tweedieDispersion (if k % 3 = 0 then 3 else if k % 3 = 1 then 5 else 8) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tweedieDispersion_def]
  norm_num

/-- Exact square of the 5% independent control limit `λ_{0.05} = √(V_20 / 0.05) = √(772400 / 147)`
(`≈ 72.49`) in Section 5.1 / Table 2. -/
theorem compControlLimitIndep_sq_eq :
    tweedieControlLimit
        (tweedieVariance (fun i ↦ nbMean (compR i) (compP i))
          (fun i ↦ tweedieDispersion (compR i))) (1 / 20) ^ 2 =
      772400 / 147 := by
  have hV : tweedieVariance (fun i ↦ nbMean (compR i) (compP i))
      (fun i ↦ tweedieDispersion (compR i)) = 38620 / 147 := by
    rw [tweedieVariance_def]
    simp_rw [← nb_tweedie_variance_eq (compR_pos _).ne' (compP_pos _).ne']
    exact compVarSum_eq
  rw [tweedieControlLimit_def, hV, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Numerical enclosure `72.48 < λ_{0.05} < 72.49` matching Table 2 (`72.49`) in Section 5.1. -/
theorem compControlLimitIndep_bounds :
    (7248 / 100 : ℝ) <
        tweedieControlLimit
          (tweedieVariance (fun i ↦ nbMean (compR i) (compP i))
            (fun i ↦ tweedieDispersion (compR i))) (1 / 20) ∧
      tweedieControlLimit
          (tweedieVariance (fun i ↦ nbMean (compR i) (compP i))
            (fun i ↦ tweedieDispersion (compR i))) (1 / 20) <
        7249 / 100 := by
  have hsq := compControlLimitIndep_sq_eq
  set L := tweedieControlLimit
    (tweedieVariance (fun i ↦ nbMean (compR i) (compP i))
      (fun i ↦ tweedieDispersion (compR i))) (1 / 20)
  have hL_nn : 0 ≤ L := by rw [show L = Real.sqrt _ from tweedieControlLimit_def _ _]; positivity
  refine ⟨?_, ?_⟩
  · nlinarith [show (7248 / 100 : ℝ) ^ 2 < L ^ 2 by rw [hsq]; norm_num]
  · nlinarith [show L ^ 2 < (7249 / 100 : ℝ) ^ 2 by rw [hsq]; norm_num]

/-- Moment-matched Poisson-Gamma weights `θ_i = nbMean (compR i) (compP i)` for Section 5.1. -/
def compDepTheta (i : Fin 20) : ℝ≥0 :=
  ⟨nbMean (compR i) (compP i),
    (nbMean_pos (compR_pos i) (compP_pos i) (compP_lt_one i)).le⟩

theorem compDepTheta_coe (i : Fin 20) :
    (compDepTheta i : ℝ) = nbMean (compR i) (compP i) := by
  unfold compDepTheta; rfl

theorem compDepTheta_pos (i : Fin 20) : 0 < compDepTheta i :=
  NNReal.coe_pos.mp (compDepTheta_coe i ▸ nbMean_pos (compR_pos i) (compP_pos i) (compP_lt_one i))

theorem compDepTotalWeight_eq : totalWeightSum compDepTheta = 732 / 7 := by
  rw [totalWeightSum_def]
  simp_rw [compDepTheta_coe]
  exact compMeanSum_eq

/-- Exact 5% dependent Kolmogorov limit `λ_dep = √(11126400 / 49)` (`≈ 476.52`) for `α_d = β_d = 4`
and `θ_i = μ_i^(indep)` in Section 5.1 / Table 2. -/
def compControlLimitDep : ℝ :=
  Real.sqrt (11126400 / 49)

theorem compControlLimitDep_def : compControlLimitDep = Real.sqrt (11126400 / 49) := by
  unfold compControlLimitDep; rfl

theorem compControlLimitDep_bounds :
    (47651 / 100 : ℝ) < compControlLimitDep ∧ compControlLimitDep < 47652 / 100 := by
  have hnn : 0 ≤ compControlLimitDep := by
    rw [compControlLimitDep_def]; exact Real.sqrt_nonneg _
  have hsq : compControlLimitDep ^ 2 = 11126400 / 49 := by
    rw [compControlLimitDep_def, Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_⟩
  · nlinarith [show (47651 / 100 : ℝ) ^ 2 < compControlLimitDep ^ 2 by rw [hsq]; norm_num]
  · nlinarith [show compControlLimitDep ^ 2 < (47652 / 100 : ℝ) ^ 2 by rw [hsq]; norm_num]

/-- Instantiation of the dependent Poisson-Gamma Kolmogorov bound (`kolmogorov_poisson_gamma_dep`,
`thm:kolmogorov_dep`) for the Section 5.1 model (`α_d = β_d = 4`) at the 5% threshold
`λ_dep ≈ 476.52`. -/
theorem compDepKolmogorov_le :
    (poissonGammaJointMeasure 4 4 compDepTheta).real
        {p : ℝ × (Fin 20 → ℕ) | compControlLimitDep ≤
          maxAbsPartialSum (fun i q ↦ q.2 i) (fun i ↦ 4 * (compDepTheta i : ℝ) / 4) p} ≤
      1 / 20 := by
  have hpos : 0 < compControlLimitDep := by
    linarith [compControlLimitDep_bounds.1]
  have hLaw := hasPoissonGammaLaw_canonical (n := 20) (α := 4) (β := 4)
    (by norm_num) (by norm_num) compDepTheta
  have hbound := kolmogorov_poisson_gamma_dep (by norm_num) (by norm_num) hLaw hpos
  have hsq : compControlLimitDep ^ 2 = 11126400 / 49 := by
    rw [compControlLimitDep_def, Real.sq_sqrt (by norm_num)]
  refine hbound.trans_eq ?_
  rw [maxPrefixWeightSum_eq_totalWeightSum, compDepTotalWeight_eq, hsq]
  norm_num

/-! ### Section 3: Section 6 Multi-Regional COVID-19 Epidemiological Surveillance (`5 × 12`) -/

/-- Weekly expected COVID-19 case counts across the 5 regions (Section 6). -/
def covidMu (j : Fin 5) : ℝ :=
  ![210, 340, 290, 480, 380] j

/-- Region-specific NB2 overdispersion parameters across the 5 regions (Section 6). -/
def covidKappa (j : Fin 5) : ℝ :=
  ![7 / 20, 1 / 4, 2 / 5, 1 / 5, 3 / 10] j

/-- Flattened 60 weekly regional means `(week, region) ↦ covidMu region` (`12 × 5 = 60`). -/
def covidWeeklyMu (k : Fin 60) : ℝ :=
  covidMu ⟨k.1 % 5, Nat.mod_lt _ (by norm_num)⟩

/-- Flattened 60 weekly regional dispersions `(week, region) ↦ covidKappa region`. -/
def covidWeeklyKappa (k : Fin 60) : ℝ :=
  covidKappa ⟨k.1 % 5, Nat.mod_lt _ (by norm_num)⟩

theorem covidWeeklyMu_pos (k : Fin 60) : 0 < covidWeeklyMu k := by
  fin_cases k <;> norm_num [covidWeeklyMu, covidMu]

theorem covidWeeklyKappa_pos (k : Fin 60) : 0 < covidWeeklyKappa k := by
  fin_cases k <;> norm_num [covidWeeklyKappa, covidKappa]

private lemma sum_fin60_region (f : Fin 5 → ℝ) :
    (∑ k : Fin 60, f ⟨k.1 % 5, Nat.mod_lt _ (by norm_num)⟩) = 12 * ∑ j : Fin 5, f j := by
  have heq : (∑ k : Fin 60, f ⟨k.1 % 5, Nat.mod_lt _ (by norm_num)⟩) =
      ∑ p : Fin 12 × Fin 5, f p.2 := by
    rw [← (finProdFinEquiv : Fin 12 × Fin 5 ≃ Fin 60).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; ext
    change (p.2.1 + 5 * p.1.1) % 5 = p.2.1
    omega
  rw [heq, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Total 12-week expected count `12 * ∑_j μ_j = 20400` in Section 6. -/
theorem covidTotalCumMean_eq : ∑ k : Fin 60, covidWeeklyMu k = 20400 := by
  rw [show (∑ k : Fin 60, covidWeeklyMu k) =
      ∑ k : Fin 60, covidMu ⟨k.1 % 5, Nat.mod_lt _ (by norm_num)⟩ from rfl, sum_fin60_region]
  simp only [Fin.sum_univ_five, covidMu]
  norm_num

/-- Total 12-week Tweedie-NB2 variance `V_n = 12 * ∑_j (μ_j + κ_j μ_j^2) = 2028900`
(`≈ 2.03 × 10^6`) in Section 6. -/
theorem covidTweedieVariance_eq :
    tweedieVariance covidWeeklyMu covidWeeklyKappa = 2028900 := by
  rw [tweedieVariance_def]
  have hsum : ∑ k : Fin 60, (covidWeeklyMu k + covidWeeklyKappa k * covidWeeklyMu k ^ 2) =
      12 * ∑ j : Fin 5, (covidMu j + covidKappa j * covidMu j ^ 2) :=
    sum_fin60_region fun j ↦ covidMu j + covidKappa j * covidMu j ^ 2
  rw [hsum]
  simp only [Fin.sum_univ_five, covidMu, covidKappa]
  norm_num

/-- Numerical bounds `6370 < λ_{0.05} < 6371` (`≈ 6,370`) and relative width
`0.31 < λ_{0.05} / 20400 < 0.32` (`±31%`) for the Section 6 COVID-19 surveillance threshold. -/
theorem covidControlLimit05_bounds :
    (6370 : ℝ) < tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 20) ∧
      tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 20) < 6371 ∧
      (31 / 100 : ℝ) <
        tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 20) /
          (∑ k : Fin 60, covidWeeklyMu k) ∧
      tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 20) /
          (∑ k : Fin 60, covidWeeklyMu k) < 32 / 100 := by
  set L := tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 20)
  have hL_nn : 0 ≤ L := by rw [show L = Real.sqrt _ from tweedieControlLimit_def _ _]; positivity
  have hsq : L ^ 2 = 40578000 := by
    rw [show L = Real.sqrt _ from tweedieControlLimit_def _ _, covidTweedieVariance_eq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : (6370 : ℝ) < L := by nlinarith [show (6370 : ℝ) ^ 2 < L ^ 2 by rw [hsq]; norm_num]
  have h2 : L < 6371 := by nlinarith [show L ^ 2 < (6371 : ℝ) ^ 2 by rw [hsq]; norm_num]
  rw [covidTotalCumMean_eq]
  refine ⟨h1, h2, by linarith, by linarith⟩

/-- Numerical bounds `14243 < λ_{0.01} < 14244` (`≈ 14,244`) for the 99% surveillance limit. -/
theorem covidControlLimit01_bounds :
    (14243 : ℝ) < tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 100) ∧
      tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 100) < 14244 := by
  set L := tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 100)
  have hL_nn : 0 ≤ L := by rw [show L = Real.sqrt _ from tweedieControlLimit_def _ _]; positivity
  have hsq : L ^ 2 = 202890000 := by
    rw [show L = Real.sqrt _ from tweedieControlLimit_def _ _, covidTweedieVariance_eq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · nlinarith [show (14243 : ℝ) ^ 2 < L ^ 2 by rw [hsq]; norm_num]
  · nlinarith [show L ^ 2 < (14244 : ℝ) ^ 2 by rw [hsq]; norm_num]

/-- Canonical product measure realizing the 60 independent weekly regional COVID-19 NB2 counts. -/
def covidSurveillanceMeasure : Measure (Fin 60 → ℕ) :=
  independentNBJointMeasure (fun k ↦ (covidWeeklyKappa k)⁻¹)
    (fun k ↦ 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k))

theorem covidSurveillanceMeasure_def :
    covidSurveillanceMeasure =
      independentNBJointMeasure (fun k ↦ (covidWeeklyKappa k)⁻¹)
        (fun k ↦ 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k)) := by
  unfold covidSurveillanceMeasure; rfl

theorem isProbabilityMeasure_covidSurveillanceMeasure :
    IsProbabilityMeasure covidSurveillanceMeasure := by
  have hr : ∀ k, 0 ≤ (covidWeeklyKappa k)⁻¹ := fun k ↦
    (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).1.le
  have hp0 : ∀ k, 0 < 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k) := fun k ↦ by
    simpa only [one_div] using
      (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).2.1
  have hp1 : ∀ k, 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k) ≤ 1 := fun k ↦ by
    simpa only [one_div] using
      (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).2.2.le
  rw [covidSurveillanceMeasure_def]
  exact isProbabilityMeasure_independentNBJointMeasure hr hp0 hp1

/-- Instantiation of the Tweedie-NB2 control limit bound (`kolmogorov_tweedie_control_limit_nb2`,
`cor:kolmogorov_tweedie`) for the COVID-19 surveillance model at `α = 0.05` (`λ_{0.05} ≈ 6,370`).
-/
theorem covidSurveillance_control05 :
    covidSurveillanceMeasure.real
        {y : Fin 60 → ℕ |
          tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 20) ≤
            maxAbsPartialSum (fun k (z : Fin 60 → ℕ) ↦ z k) covidWeeklyMu y} ≤ 1 / 20 := by
  have : IsProbabilityMeasure
      (independentNBJointMeasure (fun k ↦ (covidWeeklyKappa k)⁻¹)
        (fun k ↦ 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k))) := by
    rw [← covidSurveillanceMeasure_def]
    exact isProbabilityMeasure_covidSurveillanceMeasure
  let r : Fin 60 → ℝ := fun k ↦ (covidWeeklyKappa k)⁻¹
  let p : Fin 60 → ℝ := fun k ↦ 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k)
  have hr : ∀ k, 0 ≤ r k := fun k ↦
    (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).1.le
  have hp0 : ∀ k, 0 < p k := fun k ↦ by
    simpa only [p, one_div] using
      (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).2.1
  have hp1 : ∀ k, p k ≤ 1 := fun k ↦ by
    simpa only [p, one_div] using
      (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).2.2.le
  rw [covidSurveillanceMeasure_def]
  exact kolmogorov_tweedie_control_limit_nb2 covidWeeklyMu_pos covidWeeklyKappa_pos
    (fun k ↦ hasLaw_coord_independentNBJointMeasure hr hp0 hp1 k)
    (iIndepFun_coord_independentNBJointMeasure hr hp0 hp1)
    (by norm_num)

/-- Instantiation of the Tweedie-NB2 control limit bound (`kolmogorov_tweedie_control_limit_nb2`,
`cor:kolmogorov_tweedie`) for the COVID-19 surveillance model at `α = 0.01`
(`λ_{0.01} ≈ 14,244`). -/
theorem covidSurveillance_control01 :
    covidSurveillanceMeasure.real
        {y : Fin 60 → ℕ |
          tweedieControlLimit (tweedieVariance covidWeeklyMu covidWeeklyKappa) (1 / 100) ≤
            maxAbsPartialSum (fun k (z : Fin 60 → ℕ) ↦ z k) covidWeeklyMu y} ≤ 1 / 100 := by
  have : IsProbabilityMeasure
      (independentNBJointMeasure (fun k ↦ (covidWeeklyKappa k)⁻¹)
        (fun k ↦ 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k))) := by
    rw [← covidSurveillanceMeasure_def]
    exact isProbabilityMeasure_covidSurveillanceMeasure
  let r : Fin 60 → ℝ := fun k ↦ (covidWeeklyKappa k)⁻¹
  let p : Fin 60 → ℝ := fun k ↦ 1 / (1 + covidWeeklyKappa k * covidWeeklyMu k)
  have hr : ∀ k, 0 ≤ r k := fun k ↦
    (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).1.le
  have hp0 : ∀ k, 0 < p k := fun k ↦ by
    simpa only [p, one_div] using
      (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).2.1
  have hp1 : ∀ k, p k ≤ 1 := fun k ↦ by
    simpa only [p, one_div] using
      (nb_param_pos_of_tweedie (covidWeeklyMu_pos k) (covidWeeklyKappa_pos k)).2.2.le
  rw [covidSurveillanceMeasure_def]
  exact kolmogorov_tweedie_control_limit_nb2 covidWeeklyMu_pos covidWeeklyKappa_pos
    (fun k ↦ hasLaw_coord_independentNBJointMeasure hr hp0 hp1 k)
    (iIndepFun_coord_independentNBJointMeasure hr hp0 hp1)
    (by norm_num)

/-! ### Section 4: Joint Non-Vacuity Witnesses & Amplification Boundary Counterexample -/

/-- Joint non-vacuity witness showing that on the Section 5.1 `n = 20` setup (`α_d = β_d = 4`,
`θ_i = nbMean (compR i) (compP i)`), both the independent product space and the moment-matched
Poisson-Gamma mixture space simultaneously satisfy the full hypotheses and conclusions of
`markov_deviation_nb_sampleMean`, `kolmogorov_nb_indep`, `kolmogorov_tweedie_control_limit`,
`kolmogorov_poisson_gamma_dep`, `bernstein_poisson_gamma_dep`, and
`amplification_under_gamma_mixing_strict_of_pos`. -/
theorem hasJointWitness_all_theorems :
    ∃ (P_ind : Measure (Fin 20 → ℕ)) (_ : IsProbabilityMeasure P_ind)
      (P_dep : Measure (ℝ × (Fin 20 → ℕ))) (_ : IsProbabilityMeasure P_dep),
      let r := compR
      let p := compP
      let θ := compDepTheta
      let Xind : Fin 20 → (Fin 20 → ℕ) → ℕ := fun i y ↦ y i
      let Λ : ℝ × (Fin 20 → ℕ) → ℝ := Prod.fst
      let Xdep : Fin 20 → (ℝ × (Fin 20 → ℕ)) → ℕ := fun i q ↦ q.2 i
      let r_eq : Fin 20 → ℝ := fun _ ↦ 4
      let p_eq : Fin 20 → ℝ := fun i ↦ 4 / (4 + (θ i : ℝ))
      let P_ind_eq : Measure (Fin 20 → ℕ) := independentNBJointMeasure r_eq p_eq
      (∀ i, HasLaw (Xind i) (negativeBinomialMeasure (r i) (p i)) P_ind) ∧
        iIndepFun Xind P_ind ∧
        HasPoissonGammaLaw Λ Xdep 4 4 θ P_dep ∧
        (P_ind.real {ω | 5 ≤ sampleMean Xind ω - ∫ ω', sampleMean Xind ω' ∂P_ind} ≤
          sInf {v : ℝ | ∃ t ∈ Set.Ioo 0
              (-Real.log (1 - Finset.univ.inf' Finset.univ_nonempty p)),
            v = Real.exp (-t * 20 * 5 - t * ∑ i : Fin 20, nbMean (r i) (p i)) *
              ∏ i : Fin 20, Real.rpow (p i / (1 - (1 - p i) * Real.exp t)) (r i)}) ∧
        (P_ind.real {ω | 10 ≤ maxAbsPartialSum Xind (fun i ↦ nbMean (r i) (p i)) ω} ≤
          (1 / 10 ^ 2) * ∑ i : Fin 20, nbVariance (r i) (p i)) ∧
        (P_ind.real {ω | tweedieControlLimit
            (tweedieVariance (fun i ↦ nbMean (r i) (p i)) (fun i ↦ tweedieDispersion (r i)))
            (1 / 20) ≤ maxAbsPartialSum Xind (fun i ↦ nbMean (r i) (p i)) ω} ≤ 1 / 20) ∧
        (P_dep.real {ω | 100 ≤ maxAbsPartialSum Xdep (fun i ↦ 4 * (θ i : ℝ) / 4) ω} ≤
          (4 * 4 / 4) * (totalWeightSum θ / 100 ^ 2) +
            4 * maxPrefixWeightSum θ ^ 2 * 4 / (4 ^ 2 * 100 ^ 2)) ∧
        (P_dep.real {ω | 100 ≤ maxAbsPartialSum Xdep (fun i ↦ 4 * (θ i : ℝ) / 4) ω} ≤
          2 * Real.exp (-((100 ^ 2 / 16) / (4 * totalWeightSum θ / 4 + 100 / 6))) +
            2 * Real.exp (-min (100 ^ 2 * 4 ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * 4))
              (100 * 4 / (4 * maxPrefixWeightSum θ)))) ∧
        (P_ind_eq[maxAbsPartialSum Xind (fun i ↦ 4 * (θ i : ℝ) / 4)] <
          P_dep[maxAbsPartialSum Xdep (fun i ↦ 4 * (θ i : ℝ) / 4)]) := by
  let P_ind := independentNBJointMeasure compR compP
  have hPind : IsProbabilityMeasure P_ind := isProbabilityMeasure_independentNBJointMeasure
    (fun i ↦ (compR_pos i).le) compP_pos (fun i ↦ (compP_lt_one i).le)
  let P_dep := poissonGammaJointMeasure 4 4 compDepTheta
  have hPdep : IsProbabilityMeasure P_dep :=
    isProbabilityMeasure_poissonGammaJointMeasure (by norm_num) (by norm_num) compDepTheta
  let r_eq : Fin 20 → ℝ := fun _ ↦ 4
  let p_eq : Fin 20 → ℝ := fun i ↦ 4 / (4 + (compDepTheta i : ℝ))
  have hr_eq : ∀ i, 0 ≤ r_eq i := fun _ ↦ by norm_num
  have hp0_eq : ∀ i, 0 < p_eq i := fun i ↦ div_pos (by norm_num) (by positivity)
  have hp1_eq : ∀ i, p_eq i ≤ 1 := fun i ↦
    (div_le_one (by positivity)).mpr (by linarith [(compDepTheta i).coe_nonneg])
  have hPind_eq : IsProbabilityMeasure (independentNBJointMeasure r_eq p_eq) :=
    isProbabilityMeasure_independentNBJointMeasure hr_eq hp0_eq hp1_eq
  have hXind : ∀ i, HasLaw (fun y : Fin 20 → ℕ ↦ y i)
      (negativeBinomialMeasure (compR i) (compP i)) P_ind := fun i ↦
    hasLaw_coord_independentNBJointMeasure (fun j ↦ (compR_pos j).le) compP_pos
      (fun j ↦ (compP_lt_one j).le) i
  have hind : iIndepFun (fun i (y : Fin 20 → ℕ) ↦ y i) P_ind :=
    iIndepFun_coord_independentNBJointMeasure (fun j ↦ (compR_pos j).le) compP_pos
      (fun j ↦ (compP_lt_one j).le)
  have hLaw : HasPoissonGammaLaw (Prod.fst : ℝ × (Fin 20 → ℕ) → ℝ)
      (fun i q ↦ q.2 i) 4 4 compDepTheta P_dep :=
    hasPoissonGammaLaw_canonical (by norm_num) (by norm_num) compDepTheta
  refine ⟨P_ind, hPind, P_dep, hPdep, hXind, hind, hLaw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using markov_deviation_nb_sampleMean compR_pos compP_pos compP_lt_one hXind hind
      (by norm_num : (0 : ℝ) < 5)
  · exact kolmogorov_nb_indep (fun i ↦ (compR_pos i).le) compP_pos
      (fun i ↦ (compP_lt_one i).le) hXind hind (by norm_num : (0 : ℝ) < 10)
  · exact kolmogorov_tweedie_control_limit compR_pos compP_pos compP_lt_one hXind hind
      (by norm_num)
  · exact kolmogorov_poisson_gamma_dep (by norm_num) (by norm_num) hLaw (by norm_num)
  · exact bernstein_poisson_gamma_dep (by norm_num) (by norm_num) hLaw (by norm_num)
  · exact amplification_under_gamma_mixing_strict_of_pos (by norm_num) (by norm_num)
      (by norm_num : 2 ≤ 20) compDepTheta_pos hLaw
      (fun i ↦ hasLaw_coord_independentNBJointMeasure hr_eq hp0_eq hp1_eq i)
      (iIndepFun_coord_independentNBJointMeasure hr_eq hp0_eq hp1_eq)

/-- Concrete inhabitation witness showing that `n = 2` with unequal weights `θ = ![1, 0]` fails
strict amplification (`prop:amplification`), realizing exact equality on canonical product and
Poisson-Gamma mixture probability spaces. -/
theorem not_amplification_strict_of_ne_weights :
    ∃ (P_dep : Measure (ℝ × (Fin 2 → ℕ))) (_ : IsProbabilityMeasure P_dep)
      (P_ind : Measure (Fin 2 → ℕ)) (_ : IsProbabilityMeasure P_ind),
      let θ : Fin 2 → ℝ≥0 := ![1, 0]
      let Xdep : Fin 2 → (ℝ × (Fin 2 → ℕ)) → ℕ := fun i q ↦ q.2 i
      let Xind : Fin 2 → (Fin 2 → ℕ) → ℕ := fun i y ↦ y i
      θ 0 ≠ θ 1 ∧
        HasPoissonGammaLaw (Prod.fst : ℝ × (Fin 2 → ℕ) → ℝ) Xdep 1 1 θ P_dep ∧
        (∀ i, HasLaw (Xind i) (negativeBinomialMeasure 1 (1 / (1 + θ i))) P_ind) ∧
        iIndepFun Xind P_ind ∧
        ¬ (P_ind[maxAbsPartialSum Xind (fun i ↦ 1 * (θ i : ℝ) / 1)] <
          P_dep[maxAbsPartialSum Xdep (fun i ↦ 1 * (θ i : ℝ) / 1)]) := by
  let θ : Fin 2 → ℝ≥0 := ![1, 0]
  let P_dep := poissonGammaJointMeasure 1 1 θ
  have hPdep : IsProbabilityMeasure P_dep :=
    isProbabilityMeasure_poissonGammaJointMeasure one_pos one_pos θ
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := fun i ↦ 1 / (1 + (θ i : ℝ))
  have hr : ∀ i, 0 ≤ r i := fun _ ↦ zero_le_one
  have hp0 : ∀ i, 0 < p i := fun i ↦ div_pos one_pos (by positivity)
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦
    (div_le_one (by positivity)).mpr (by linarith [(θ i).coe_nonneg])
  let P_ind := independentNBJointMeasure r p
  have hPind : IsProbabilityMeasure P_ind :=
    isProbabilityMeasure_independentNBJointMeasure hr hp0 hp1
  have hLaw : HasPoissonGammaLaw (Prod.fst : ℝ × (Fin 2 → ℕ) → ℝ)
      (fun i q ↦ q.2 i) 1 1 θ P_dep :=
    hasPoissonGammaLaw_canonical one_pos one_pos θ
  have hXind : ∀ i, HasLaw (fun y : Fin 2 → ℕ ↦ y i)
      (negativeBinomialMeasure 1 (1 / (1 + (θ i : ℝ)))) P_ind := fun i ↦
    hasLaw_coord_independentNBJointMeasure hr hp0 hp1 i
  have hind : iIndepFun (fun i (y : Fin 2 → ℕ) ↦ y i) P_ind :=
    iIndepFun_coord_independentNBJointMeasure hr hp0 hp1
  have heq := amplification_eq_at_theta_one_zero one_pos one_pos hLaw hXind
  refine ⟨P_dep, hPdep, P_ind, hPind, by norm_num [θ], hLaw, hXind, hind, ?_⟩
  exact heq.not_lt

end Papers.arxiv_2602_18184
