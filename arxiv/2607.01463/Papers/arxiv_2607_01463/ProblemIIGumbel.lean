module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CDF
public import Papers.arxiv_2607_01463.CdConstant
public import Papers.arxiv_2607_01463.GumbelLimit
public import Papers.arxiv_2607_01463.ProblemIIModel
public import TauCeti.Probability.Distributions.Gumbel.Basic

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Problem II Gumbel Weak Limit and Quantitative Kolmogorov Rate

Formalization of the Problem II limiting Gumbel distribution (`\label{thm:gumbel}`, `\label{L2}`)
and quantitative $O(\log N / N)$ characteristic-function and Kolmogorov convergence rates
(`\label{rem:rate}`) from Doumas and Spektor (*Two Multi--Draw Coupon Collector models with
different retention rules*, `arXiv:2607.01463`, Section 4):

1. **Characteristic-function error bound (`\label{rem:rate}`)**: uniform estimate
   $\|\varphi_{\widetilde{T}_{N,1}}(t) - \Gamma(1 - it)\| \le C_d (1 + |t|) \log N / N$ via
   complex phase-product perturbation, Stirling's formula, and digamma asymptotics.
2. **Gumbel weak limit (`\label{thm:gumbel}`, `\label{L2}`)**: pointwise characteristic-function
   convergence and Lévy continuity weak convergence in `ProbabilityMeasure ℝ` and
   `MeasureTheory.TendstoInDistribution`.
3. **Quantitative Kolmogorov rate (`\label{rem:rate}`)**: uniform $O(\log N / N)$ Kolmogorov
   distance bound via Esseen smoothing (`abs_cdf_sub_cdf_le_of_integrableOn_Ioc`).

## Main declarations

- **Normalized law and characteristic-function rate**:
  `Papers.«arxiv-2607.01463».leastCollectedNormalizedLaw`,
  `Papers.«arxiv-2607.01463».leastCollectedNormalizedLaw_def`,
  `Papers.«arxiv-2607.01463».isProbabilityMeasure_leastCollectedNormalizedLaw`,
  `Papers.«arxiv-2607.01463».norm_charFun_leastCollectedNormalizedLaw_sub_gamma_le`.
- **Gumbel weak limit and Kolmogorov rate**:
  `Papers.«arxiv-2607.01463».tendsto_charFun_leastCollectedNormalizedLaw`,
  `Papers.«arxiv-2607.01463».tendsto_probabilityMeasure_leastCollectedNormalizedLaw`,
  `Papers.«arxiv-2607.01463».tendstoInDistribution_leastCollectedNormalized`,
  `Papers.«arxiv-2607.01463».kolmogorov_dist_leastCollectedNormalizedLaw_isBigO`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 4 (`\label{thm:gumbel}`, `\label{L2}`, `\label{rem:rate}`, lines 1311–1680): Gumbel
    limit theorem and $O(\log N / N)$ Kolmogorov distance rate for Problem II.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2607_01463

private lemma one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < N))]
  have h3 : (3 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN); linarith [Real.exp_one_lt_d9]

private lemma norm_cexp_I_mul_real_eq_one (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_mul_real_eq_one (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = (((-r : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_I_mul_ofReal (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I u := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I

private lemma max_three_two_mul_sq_facts {N d : ℕ} (hd : 1 ≤ d) (hN : max 3 (2 * d ^ 2) ≤ N) :
    3 ≤ N ∧ 2 * d ^ 2 ≤ N ∧ d ≤ d ^ 2 ∧ d ≤ N ∧
      (0 : ℝ) < N ∧ (0 : ℝ) < d ∧ (1 : ℝ) ≤ d ∧ 1 ≤ Real.log (N : ℝ) := by
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNd2 : 2 * d ^ 2 ≤ N := (le_max_right _ _).trans hN
  exact ⟨hN3, hNd2, by nlinarith, by nlinarith, (by exact_mod_cast (by omega : 0 < N)),
    (by exact_mod_cast hd), (by exact_mod_cast hd), one_le_log_of_three_le hN3⟩

/-! ### 1. Problem II Normalized Law and Phase-Product Estimates -/

/-- Law of the normalized Problem II completion time
$\frac{T_{N,1} - \frac{N}{d}\log N - N C_d}{N/d}$ under `drawProcessMeasure N d`. -/
@[expose] def leastCollectedNormalizedLaw (N d : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) : Measure ℝ :=
  (drawProcessMeasure N d).map
    (fun ω ↦ ((leastCollectedTime N pick ω : ℝ) - (N : ℝ) / d * Real.log N -
      (N : ℝ) * cdConst d) / ((N : ℝ) / d))

/-- Definitional unfolding of `leastCollectedNormalizedLaw`. -/
theorem leastCollectedNormalizedLaw_def (N d : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    leastCollectedNormalizedLaw N d pick =
      (drawProcessMeasure N d).map
        (fun ω ↦ ((leastCollectedTime N pick ω : ℝ) - (N : ℝ) / d * Real.log N -
          (N : ℝ) * cdConst d) / ((N : ℝ) / d)) :=
  rfl

/-- For `d ≤ N`, `leastCollectedNormalizedLaw N d pick` is a probability measure. -/
theorem isProbabilityMeasure_leastCollectedNormalizedLaw {N d : ℕ} (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    IsProbabilityMeasure (leastCollectedNormalizedLaw N d pick) := by
  have := isProbabilityMeasure_drawProcessMeasure hdN
  have : Measurable (fun ω ↦ ((leastCollectedTime N pick ω : ℝ) - (N : ℝ) / d * Real.log N -
      (N : ℝ) * cdConst d) / ((N : ℝ) / d)) := by fun_prop
  rw [leastCollectedNormalizedLaw_def]; infer_instance

private lemma charFun_leastCollectedNormalizedLaw_eq {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (t : ℝ) :
    MeasureTheory.charFun (leastCollectedNormalizedLaw N d pick) t =
      Complex.exp (-Complex.I * t * (Real.log N + d * cdConst d)) *
        ∏ j ∈ Finset.Icc 1 N,
          ((phaseSuccessProb N d j : ℂ) * Complex.exp (Complex.I * t * d / N)) /
            (1 - (1 - (phaseSuccessProb N d j : ℂ)) * Complex.exp (Complex.I * t * d / N)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [leastCollectedNormalizedLaw_def, show
      (fun ω ↦ ((leastCollectedTime N pick ω : ℝ) - (N : ℝ) / d * Real.log N -
        (N : ℝ) * cdConst d) / ((N : ℝ) / d)) =
      (fun ω ↦ (d : ℝ) / (N : ℝ) * (leastCollectedTime N pick ω : ℝ) -
        Real.log N - (d : ℝ) * cdConst d) by ext ω; field_simp [hd_ne, hN_ne]]
  exact charFun_normalized_leastCollectedTime hd hdN pick t

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  simpa only [Real.norm_eq_abs, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ ((hasDerivAt_I_mul_ofReal u).cexp.congr_deriv (mul_comm _ _)).hasDerivWithinAt)
      (fun u _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_mul_real_eq_one u])
      convex_univ (Set.mem_univ 0) (Set.mem_univ θ)).trans_eq (one_mul _)

private lemma norm_cexp_I_mul_sub_one_sub_I_mul_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  have hb : ∀ u ∈ Set.Icc (min 0 θ) (max 0 θ),
      ‖Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)‖ ≤ |θ| := fun u hu ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_cexp_I_mul_sub_one_le u).trans (abs_le.mpr ?_); rcases le_total 0 θ with hθ | hθ
    · simp only [min_eq_left hθ, max_eq_right hθ, Set.mem_Icc] at hu
      rw [abs_of_nonneg hθ]; exact ⟨by linarith [hu.1], hu.2⟩
    · simp only [min_eq_right hθ, max_eq_left hθ, Set.mem_Icc] at hu
      rw [abs_of_nonpos hθ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simpa [Real.norm_eq_abs, sq, abs_mul_abs_self] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ ((((hasDerivAt_I_mul_ofReal u).cexp.sub_const 1).sub
        (hasDerivAt_I_mul_ofReal u)).congr_deriv (by ring)).hasDerivWithinAt) hb
      (convex_Icc _ _) ⟨min_le_left 0 θ, le_max_left 0 θ⟩ ⟨min_le_right 0 θ, le_max_right 0 θ⟩

private lemma norm_finset_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) (B : ι → ℝ) (hB : ∀ i ∈ s, 0 ≤ B i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, B j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
    have hp : ‖∏ j ∈ s, a j‖ ≤ ∏ j ∈ s, B j := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [show a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      (mul_le_mul (hb i (Finset.mem_insert_self i s))
        (ih (fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)))
        (norm_nonneg _) (hB i (Finset.mem_insert_self i s)))).trans_eq ?_
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.erase_insert_of_ne (fun (h : i = j) ↦ hi (h ▸ hj)),
      Finset.prod_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]; ring

private lemma one_sub_pow_le_one_sub_mul_add_sq {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    (1 - x) ^ d ≤ 1 - (d : ℝ) * x + (d : ℝ) ^ 2 * x ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd_le : (d : ℝ) ^ 2 + (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    refine ((pow_succ (1 - x) d).le.trans
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1))).trans ?_
    rw [show (1 - (d : ℝ) * x + (d : ℝ) ^ 2 * x ^ 2) * (1 - x) =
      1 - ((d + 1 : ℕ) : ℝ) * x + ((d : ℝ) ^ 2 + (d : ℝ)) * x ^ 2 - (d : ℝ) ^ 2 * x ^ 3 by
        push_cast; ring]
    nlinarith [sq_nonneg x, show 0 ≤ (d : ℝ) ^ 2 * x ^ 3 by positivity]

private lemma one_sub_finset_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have ha0' : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha1' : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
    nlinarith [ih ha0' ha1', ha0 i (Finset.mem_insert_self i s),
      ha1 i (Finset.mem_insert_self i s), sub_nonneg.mpr (Finset.prod_le_one₀ ha0' ha1')]

private lemma finset_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha0' : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have hab' : ∀ j ∈ s, a j ≤ b j := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hb1' : ∀ j ∈ s, b j ≤ 1 := fun j hj ↦ hb1 j (Finset.mem_insert_of_mem hj)
    nlinarith [ih ha0' hab' hb1', Finset.prod_le_prod₀ ha0' hab',
      Finset.prod_le_one₀ (fun j hj ↦ (ha0' j hj).trans (hab' j hj)) hb1',
      ha0 i (Finset.mem_insert_self i s), hab i (Finset.mem_insert_self i s),
      hb1 i (Finset.mem_insert_self i s)]

private lemma phaseSuccessProb_bounds {N d j : ℕ} (hd : 1 ≤ d) (hN : 2 * d ^ 2 ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N) :
    phaseSuccessProb N d j ≤ 2 * (d : ℝ) * (j : ℝ) / (N : ℝ) ∧
      |(N : ℝ) * phaseSuccessProb N d j - (d : ℝ) * (j : ℝ)| ≤
        2 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) ∧
      (j ≤ N - d →
        0 ≤ phaseSuccessProb N d j - (1 - (1 - (j : ℝ) / (N : ℝ)) ^ d) ∧
        phaseSuccessProb N d j - (1 - (1 - (j : ℝ) / (N : ℝ)) ^ d) ≤
          2 * (d : ℝ) ^ 2 * (j : ℝ) / (N : ℝ) ^ 2) := by
  have hd_le_d2 : d ≤ d ^ 2 := (by nlinarith); have hdN : d ≤ N := (by omega)
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  have h2d_le_N : 2 * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ N)
  have hdiff_le : ∀ (hNr : d ≤ N - j),
      0 ≤ phaseSuccessProb N d j - (1 - (1 - (j : ℝ) / (N : ℝ)) ^ d) ∧
      phaseSuccessProb N d j - (1 - (1 - (j : ℝ) / (N : ℝ)) ^ d) ≤
        2 * (d : ℝ) ^ 2 * (j : ℝ) / (N : ℝ) ^ 2 := fun hNr ↦ by
    rw [phaseSuccessProb_def, choose_sub_div_choose_eq_prod hjN hdN hNr,
      show (1 - (j : ℝ) / (N : ℝ)) ^ d = ∏ _r ∈ Finset.range d, (1 - (j : ℝ) / (N : ℝ)) by
        rw [Finset.prod_const, Finset.card_range], sub_sub_sub_cancel_left]
    have hden_ge : ∀ r < d, (N : ℝ) / 2 ≤ (N : ℝ) - (r : ℝ) := fun r hr ↦ by
      linarith [h2d_le_N, (by exact_mod_cast hr.le : (r : ℝ) ≤ d)]
    have ha0 : ∀ r ∈ Finset.range d, 0 ≤ 1 - (j : ℝ) / ((N : ℝ) - (r : ℝ)) := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      rw [sub_nonneg, div_le_one (lt_of_lt_of_le (by positivity) (hden_ge r hr')),
        ← Nat.cast_sub (by omega : r ≤ N)]
      exact_mod_cast (by omega : j ≤ N - r)
    have hab : ∀ r ∈ Finset.range d,
        1 - (j : ℝ) / ((N : ℝ) - (r : ℝ)) ≤ 1 - (j : ℝ) / (N : ℝ) := fun r hr ↦ by
      linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)
        (lt_of_lt_of_le (by positivity) (hden_ge r (Finset.mem_range.mp hr)))
        (show (N : ℝ) - (r : ℝ) ≤ (N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) r])]
    refine ⟨sub_nonneg.mpr (Finset.prod_le_prod₀ ha0 hab),
      ((finset_prod_sub_prod_le_sum (Finset.range d)
        (fun r ↦ 1 - (j : ℝ) / ((N : ℝ) - (r : ℝ))) (fun _ ↦ 1 - (j : ℝ) / (N : ℝ)) ha0 hab
        (fun _ _ ↦ sub_le_self _ (by positivity))).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * (d : ℝ) * (j : ℝ) / (N : ℝ) ^ 2)
          fun r hr ↦ ?_).trans ?_))⟩
    · have hr_lt := Finset.mem_range.mp hr
      have hden : 0 < (N : ℝ) - (r : ℝ) := lt_of_lt_of_le (by positivity) (hden_ge r hr_lt)
      rw [show (1 - (j : ℝ) / (N : ℝ)) - (1 - (j : ℝ) / ((N : ℝ) - (r : ℝ))) =
          (r : ℝ) * (j : ℝ) / ((N : ℝ) * ((N : ℝ) - (r : ℝ))) by
        field_simp [hN_pos.ne', hden.ne']; ring]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le : (r : ℝ) ≤ (d : ℝ))
          (Nat.cast_nonneg _)) (by positivity)
        (mul_le_mul_of_nonneg_left (hden_ge r hr_lt) hN_pos.le)).trans_eq
        (by field_simp [hN_pos.ne'])
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j,
        (by exact_mod_cast hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2)]) (sq_nonneg _)
  have habs_Np : |(N : ℝ) * phaseSuccessProb N d j - (d : ℝ) * (j : ℝ)| ≤
      2 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) := by
    by_cases hNr : d ≤ N - j
    · obtain ⟨hlow, hup⟩ := hdiff_le hNr
      have hbern1 : 1 - (1 - (j : ℝ) / (N : ℝ)) ^ d ≤ (d : ℝ) * ((j : ℝ) / (N : ℝ)) := by
        simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using
          one_sub_finset_prod_le_sum (Finset.range d) (fun _ ↦ 1 - (j : ℝ) / (N : ℝ))
            (fun _ _ ↦ sub_nonneg.mpr ((div_le_one hN_pos).mpr (by exact_mod_cast hjN)))
            (fun _ _ ↦ sub_le_self _ (by positivity))
      have hbern2 := one_sub_pow_le_one_sub_mul_add_sq (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr (by exact_mod_cast hjN)) d
      have hj1 : (1 : ℝ) ≤ j := (by exact_mod_cast hj); rw [abs_le]; refine ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (by linarith : (d : ℝ) * ((j : ℝ) / (N : ℝ)) -
          (d : ℝ) ^ 2 * ((j : ℝ) / (N : ℝ)) ^ 2 ≤ phaseSuccessProb N d j) hN_pos.le
        rw [show (N : ℝ) * ((d : ℝ) * ((j : ℝ) / (N : ℝ)) -
            (d : ℝ) ^ 2 * ((j : ℝ) / (N : ℝ)) ^ 2) =
            (d : ℝ) * (j : ℝ) - (d : ℝ) ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) by
          field_simp [hN_pos.ne']] at h1
        have h2 := div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (d : ℝ), sq_nonneg (j : ℝ)] :
            (d : ℝ) ^ 2 * (j : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2) hN_pos.le
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (by linarith : phaseSuccessProb N d j ≤
          (d : ℝ) * ((j : ℝ) / (N : ℝ)) + 2 * (d : ℝ) ^ 2 * (j : ℝ) / (N : ℝ) ^ 2) hN_pos.le
        rw [show (N : ℝ) * ((d : ℝ) * ((j : ℝ) / (N : ℝ)) +
            2 * (d : ℝ) ^ 2 * (j : ℝ) / (N : ℝ) ^ 2) =
            (d : ℝ) * (j : ℝ) + 2 * (d : ℝ) ^ 2 * (j : ℝ) / (N : ℝ) by
          field_simp [hN_pos.ne']] at h1
        have h2 := div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (d : ℝ), show (j : ℝ) ≤ (j : ℝ) ^ 2 by nlinarith] :
            2 * (d : ℝ) ^ 2 * (j : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2) hN_pos.le
        linarith
    · push Not at hNr
      have hj_ge : (N : ℝ) / 2 ≤ (j : ℝ) := by
        linarith [h2d_le_N, (by exact_mod_cast (by omega : N < j + d) : (N : ℝ) < (j : ℝ) + d)]
      have hN_le_dj : (N : ℝ) ≤ (d : ℝ) * (j : ℝ) := by
        rcases eq_or_lt_of_le hd with rfl | hd2
        · obtain rfl : j = N := (by omega); simp
        · have h2 : (N : ℝ) ≤ 2 * (j : ℝ) := by linarith
          have h3 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hd2 : (2 : ℝ) ≤ (d : ℝ)) (Nat.cast_nonneg (α := ℝ) j)
          linarith
      have hdj_le : (d : ℝ) * (j : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        nlinarith [sq_nonneg (j : ℝ), (by exact_mod_cast hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2)]
      have hNp_nn : 0 ≤ (N : ℝ) * phaseSuccessProb N d j :=
        mul_nonneg hN_pos.le (phaseSuccessProb_pos hd hdN hj hjN).le
      have hNp_le : (N : ℝ) * phaseSuccessProb N d j ≤ (N : ℝ) := by
        nlinarith [(div_le_phaseSuccessProb hd hdN hj hjN).2]
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨?_, habs_Np, fun hjd ↦ hdiff_le (by omega)⟩
  by_cases h2dj : 2 * (d : ℝ) * (j : ℝ) ≤ (N : ℝ)
  · have h2 : 2 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) ≤ (d : ℝ) * (j : ℝ) := by
      rw [div_le_iff₀ hN_pos]; nlinarith [show 0 ≤ (d : ℝ) * (j : ℝ) by positivity]
    rw [le_div_iff₀ hN_pos, mul_comm _ (N : ℝ)]; linarith [(abs_le.mp habs_Np).2]
  · push Not at h2dj; refine (div_le_phaseSuccessProb hd hdN hj hjN).2.trans ?_
    rw [le_div_iff₀ hN_pos]; linarith

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) (m : ℕ) : |a ^ m - b ^ m| ≤ (m : ℝ) * |a - b| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 m), abs_of_nonneg _hb0]
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) ha0 ha1) (abs_nonneg (a - b))
    have h2 := (mul_le_mul_of_nonneg_left ih _hb0).trans
      (mul_le_mul_of_nonneg_right hb1 (by positivity))
    push_cast; linarith

private lemma abs_cdIntegrand_sub_le {d : ℕ} (hd : 1 ≤ d) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |cdIntegrand d x - cdIntegrand d y| ≤ 2 * (d : ℝ) ^ 4 * |x - y| := by
  have hd_pos : (0 : ℝ) < d := (by exact_mod_cast hd)
  set A : ℝ → ℝ :=
    fun z ↦ ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - z) ^ m
  set B : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range d, (1 - z) ^ k
  have hB_ge : ∀ z ≤ 1, 1 ≤ B z := fun z hz ↦ one_le_sum_one_sub_pow hd hz
  have hB_le : ∀ z, 0 ≤ z → z ≤ 1 → B z ≤ (d : ℝ) := fun z _ hz1 ↦
    (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ (sub_nonneg.mpr hz1) (by linarith)).trans_eq (by simp)
  have hA_le : ∀ z, 0 ≤ z → z ≤ 1 → A z ≤ (d : ℝ) ^ 2 := fun z _ hz1 ↦
    (Finset.sum_le_sum fun m _ ↦
      (mul_le_mul (by exact_mod_cast (by omega : d - 1 - m ≤ d))
        (pow_le_one₀ (sub_nonneg.mpr hz1) (by linarith)) (pow_nonneg (sub_nonneg.mpr hz1) m)
        hd_pos.le).trans_eq (mul_one _)).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith
        [(by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ d)])
  have hdiff_pow : ∀ m : ℕ, |(1 - x) ^ m - (1 - y) ^ m| ≤ (m : ℝ) * |x - y| := fun m ↦ by
    simpa [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg, abs_sub_comm] using
      abs_pow_sub_pow_le (sub_nonneg.mpr hx1) (by linarith) (sub_nonneg.mpr hy1) (by linarith) m
  have hA_diff : |A x - A y| ≤ (d : ℝ) ^ 3 * |x - y| := by
    rw [show A x - A y = ∑ m ∈ Finset.range (d - 1),
        ((d - 1 - m : ℕ) : ℝ) * ((1 - x) ^ m - (1 - y) ^ m) by
      simp only [A, ← Finset.sum_sub_distrib, mul_sub]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) ^ 2 * |x - y|) fun m hm ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul (by exact_mod_cast (by omega : d - 1 - m ≤ d))
        ((hdiff_pow m).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by have := Finset.mem_range.mp hm; omega : m ≤ d) : (m : ℝ) ≤ d)
          (abs_nonneg _))) (abs_nonneg _) hd_pos.le).trans_eq (by ring)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      nlinarith [show 0 ≤ (d : ℝ) ^ 2 * |x - y| by positivity,
        (by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ d)]
  have hB_diff : |B x - B y| ≤ (d : ℝ) ^ 2 * |x - y| := by
    rw [show B x - B y = ∑ k ∈ Finset.range d, ((1 - x) ^ k - (1 - y) ^ k) by
      simp only [B, ← Finset.sum_sub_distrib]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦
      (hdiff_pow k).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hk).le : (k : ℝ) ≤ d)
        (abs_nonneg _))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hBx_pos : 0 < B x := lt_of_lt_of_le zero_lt_one (hB_ge x hx1)
  have hBy_pos : 0 < B y := lt_of_lt_of_le zero_lt_one (hB_ge y hy1)
  have hden_ge : 1 ≤ (d : ℝ) * B x * B y := by
    have := one_le_mul_of_one_le_of_one_le (hB_ge x hx1) (hB_ge y hy1)
    nlinarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d)]
  rw [show cdIntegrand d x - cdIntegrand d y =
      ((A x - A y) * B y + A y * (B y - B x)) / ((d : ℝ) * B x * B y) by
    change A x / ((d : ℝ) * B x) - A y / ((d : ℝ) * B y) = _
    field_simp [hd_pos.ne', hBx_pos.ne', hBy_pos.ne']; ring,
    abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
  refine (div_le_self (abs_nonneg _) hden_ge).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos hBy_pos, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hy1) m))]
  have h1 := mul_le_mul hA_diff (hB_le y hy0 hy1) hBy_pos.le (by positivity)
  have h2 : A y * |B y - B x| ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * |x - y|) := by
    rw [abs_sub_comm]; exact mul_le_mul (hA_le y hy0 hy1) hB_diff (abs_nonneg _) (by positivity)
  linarith [show ((d : ℝ) ^ 3 * |x - y|) * (d : ℝ) +
      (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * |x - y|) = 2 * (d : ℝ) ^ 4 * |x - y| by ring]

private lemma sum_inv_Icc_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (1 / (j : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
  have hlog3 : 1 ≤ Real.log (3 : ℝ) := one_le_log_of_three_le le_rfl
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]; push_cast; linarith
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := (by exact_mod_cast (by omega : 0 < k))
    have hsub := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < k + 1))
    rw [Real.log_div hk_pos.ne' (by positivity : ((k : ℝ) + 1) ≠ 0),
      show (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) by
        field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]; ring] at hsub
    push_cast at hsub ⊢
    linarith [ih, Real.log_le_log hk_pos (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]

private lemma one_sub_pow_le_one_sub {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    (1 - y) ^ d ≤ 1 - y := by
  rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hy1) (pow_le_one₀ (sub_nonneg.mpr hy1) (by linarith))

private lemma abs_sum_delta_sub_cdConst_le {N d : ℕ} (hd : 1 ≤ d) (hN : max 3 (2 * d ^ 2) ≤ N) :
    |∑ j ∈ Finset.Icc 1 N,
        ((d : ℝ) / ((N : ℝ) * phaseSuccessProb N d j) - 1 / (j : ℝ)) -
      (d : ℝ) * cdConst d| ≤ 12 * (d : ℝ) ^ 5 * Real.log (N : ℝ) / (N : ℝ) := by
  obtain ⟨hN3, hNd2, _, hdN, hN_pos, hd_pos, hd1, hlog_ge1⟩ := max_three_two_mul_sq_facts hd hN
  have h2d_le_N : 2 * (d : ℝ) ≤ (N : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (by omega : 2 * d ≤ N); push_cast at h; exact h
  have hf_le_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cdIntegrand d x ∧ cdIntegrand d x ≤ (d : ℝ) := by
    intro x hx; rw [cdIntegrand_def]
    have hB_ge : 1 ≤ ∑ k ∈ Finset.range d, (1 - x) ^ k := one_le_sum_one_sub_pow hd hx.2
    have hA_nn : 0 ≤ ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hx.2) m)
    have hA_le :
        ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m ≤ (d : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum fun m _ ↦
        (mul_le_mul (by exact_mod_cast (by omega : d - 1 - m ≤ d))
          (pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
          (pow_nonneg (sub_nonneg.mpr hx.2) m) hd_pos.le).trans_eq (mul_one _)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      nlinarith [(by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ d)]
    refine ⟨div_nonneg hA_nn (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (d : ℝ)]
  set δ : ℕ → ℝ := fun j ↦ (d : ℝ) / ((N : ℝ) * phaseSuccessProb N d j) - 1 / (j : ℝ)
  set rsum : ℝ := (d : ℝ) / (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, cdIntegrand d ((j : ℝ) / (N : ℝ))
  have hpart1 : |∑ j ∈ Finset.Icc 1 N, δ j - rsum| ≤
      8 * (d : ℝ) ^ 3 * Real.log (N : ℝ) / (N : ℝ) := by
    rw [show ∑ j ∈ Finset.Icc 1 N, δ j - rsum =
        ∑ j ∈ Finset.Icc 1 N, (δ j - (d : ℝ) / (N : ℝ) * cdIntegrand d ((j : ℝ) / (N : ℝ))) by
      simp only [rsum, Finset.mul_sum, ← Finset.sum_sub_distrib]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s := (Finset.Icc 1 N : Finset ℕ))
        (g := fun j : ℕ ↦ 2 * (d : ℝ) ^ 3 / (N : ℝ) * (1 / (j : ℝ)) +
          if N - d < j then 3 * (d : ℝ) ^ 2 / (N : ℝ) else 0) fun j hj ↦ ?_).trans ?_)
    · obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < j := (by exact_mod_cast hj1)
      have hp_pos : 0 < phaseSuccessProb N d j := phaseSuccessProb_pos hd hdN hj1 hjN
      have hp_ge : (j : ℝ) / (N : ℝ) ≤ phaseSuccessProb N d j :=
        (div_le_phaseSuccessProb hd hdN hj1 hjN).1
      obtain ⟨hp_up, _, hdiff⟩ := phaseSuccessProb_bounds hd hNd2 hj1 hjN
      have hx_mem : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hj_pos.le hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
      by_cases hj_bulk : j ≤ N - d
      · simp only [not_lt.mpr hj_bulk, ↓reduceIte, add_zero]
        have hq_ge : (j : ℝ) / (N : ℝ) ≤ 1 - (1 - (j : ℝ) / (N : ℝ)) ^ d := by
          linarith [one_sub_pow_le_one_sub hx_mem.1 hx_mem.2 hd]
        have hq_pos : 0 < 1 - (1 - (j : ℝ) / (N : ℝ)) ^ d := lt_of_lt_of_le (by positivity) hq_ge
        rw [cdIntegrand_eq_inv_sub_inv hd (div_ne_zero hj_pos.ne' hN_pos.ne') hq_pos.ne']
        set q : ℝ := 1 - (1 - (j : ℝ) / (N : ℝ)) ^ d
        rw [show δ j - (d : ℝ) / (N : ℝ) * (q⁻¹ - ((d : ℝ) * ((j : ℝ) / (N : ℝ)))⁻¹) =
            (d : ℝ) * (q - phaseSuccessProb N d j) / ((N : ℝ) * phaseSuccessProb N d j * q) by
          simp only [δ]; field_simp [hd_pos.ne', hN_pos.ne', hj_pos.ne', hp_pos.ne', hq_pos.ne']
          ring, abs_div, abs_of_pos (mul_pos (mul_pos hN_pos hp_pos) hq_pos),
          show q - phaseSuccessProb N d j = -(phaseSuccessProb N d j - q) by ring,
          abs_mul, abs_neg, abs_of_pos hd_pos, abs_of_nonneg (hdiff hj_bulk).1]
        have hden : (j : ℝ) ^ 2 / (N : ℝ) ≤ (N : ℝ) * phaseSuccessProb N d j * q := by
          rw [show (j : ℝ) ^ 2 / (N : ℝ) = (N : ℝ) * ((j : ℝ) / (N : ℝ)) * ((j : ℝ) / (N : ℝ)) by
            field_simp [hN_pos.ne']]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_ge hN_pos.le)
            hq_ge (by positivity) (by positivity)
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hdiff hj_bulk).2 hd_pos.le)
          (by positivity) hden).trans_eq (by field_simp [hN_pos.ne', hj_pos.ne'])
      · push Not at hj_bulk; simp only [hj_bulk, ↓reduceIte]
        have hj_ge : (N : ℝ) / 2 ≤ (j : ℝ) := by
          linarith [h2d_le_N, (by exact_mod_cast (by omega : N < j + d) : (N : ℝ) < (j : ℝ) + d)]
        have hδ_le : |δ j| ≤ 2 * (d : ℝ) / (N : ℝ) := by
          simp only [δ]; rw [abs_le]; refine ⟨?_, ?_⟩
          · have h1 : 1 / (2 * (j : ℝ)) ≤ (d : ℝ) / ((N : ℝ) * phaseSuccessProb N d j) := by
              rw [div_le_div_iff₀ (by positivity) (mul_pos hN_pos hp_pos)]
              have := mul_le_mul_of_nonneg_left hp_up hN_pos.le
              rw [show (N : ℝ) * (2 * (d : ℝ) * (j : ℝ) / (N : ℝ)) = 2 * (d : ℝ) * (j : ℝ) by
                field_simp [hN_pos.ne']] at this; nlinarith
            have h2 : 1 / (2 * (j : ℝ)) ≤ 2 * (d : ℝ) / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
            have h3 : 1 / (2 * (j : ℝ)) ≤ 1 / (j : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hj_pos]; linarith
            linarith [show 1 / (2 * (j : ℝ)) - 1 / (j : ℝ) = -(1 / (2 * (j : ℝ))) by ring]
          · have h1 : (d : ℝ) / ((N : ℝ) * phaseSuccessProb N d j) ≤ (d : ℝ) / (j : ℝ) := by
              rw [div_le_div_iff₀ (mul_pos hN_pos hp_pos) hj_pos]
              have := mul_le_mul_of_nonneg_left hp_ge hN_pos.le
              rw [show (N : ℝ) * ((j : ℝ) / (N : ℝ)) = (j : ℝ) by field_simp [hN_pos.ne']] at this
              nlinarith
            have h2 : (d : ℝ) / (j : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
              rw [div_le_div_iff₀ hj_pos hN_pos]; nlinarith
            linarith [show (0 : ℝ) ≤ 1 / (j : ℝ) by positivity]
        have hf_le :
            |(d : ℝ) / (N : ℝ) * cdIntegrand d ((j : ℝ) / (N : ℝ))| ≤ (d : ℝ) ^ 2 / (N : ℝ) := by
          rw [abs_mul, abs_of_pos (div_pos hd_pos hN_pos), abs_of_nonneg (hf_le_d _ hx_mem).1]
          exact (mul_le_mul_of_nonneg_left (hf_le_d _ hx_mem).2 (by positivity)).trans_eq (by ring)
        refine (abs_sub _ _).trans ?_
        have hsum3 :
            2 * (d : ℝ) / (N : ℝ) + (d : ℝ) ^ 2 / (N : ℝ) ≤ 3 * (d : ℝ) ^ 2 / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hN_pos.le
        linarith [show 0 ≤ 2 * (d : ℝ) ^ 3 / (N : ℝ) * (1 / (j : ℝ)) by positivity]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 1 N).filter (fun j ↦ N - d < j)).card ≤ d :=
        (Finset.card_le_card (t := Finset.Icc (N - d + 1) N) fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega).trans_eq
          (by simp only [Nat.card_Icc]; omega)
      have h2 : (((Finset.Icc 1 N).filter (fun j ↦ N - d < j)).card : ℝ) *
          (3 * (d : ℝ) ^ 2 / (N : ℝ)) ≤ 4 * (d : ℝ) ^ 3 * Real.log (N : ℝ) / (N : ℝ) := by
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans ?_
        rw [show (d : ℝ) * (3 * (d : ℝ) ^ 2 / (N : ℝ)) = 3 * (d : ℝ) ^ 3 / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hd_pos.le 3]) hN_pos.le
      refine (add_le_add (mul_le_mul_of_nonneg_left (sum_inv_Icc_le N hN3)
        (by positivity : 0 ≤ 2 * (d : ℝ) ^ 3 / (N : ℝ))) h2).trans_eq (by ring)
  have hpart2 : |rsum - (d : ℝ) * cdConst d| ≤ 2 * (d : ℝ) ^ 5 / (N : ℝ) := by
    have hcont : IntervalIntegrable (cdIntegrand d) volume 0 1 :=
      (continuousOn_cdIntegrand hd).intervalIntegrable_of_Icc zero_le_one
    have hsub_int : ∀ j ∈ Finset.Icc 1 N, IntervalIntegrable (cdIntegrand d) volume
        (((j - 1 : ℕ) : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) := fun j hj ↦ hcont.mono_set (by
      rw [Set.uIcc_of_le
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hN_pos.le),
        Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by positivity)
        ((div_le_one hN_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hj).2)))
    have hsplit_int : cdConst d = ∑ j ∈ Finset.Icc 1 N,
        ∫ x in (((j - 1 : ℕ) : ℝ) / (N : ℝ))..((j : ℝ) / (N : ℝ)), cdIntegrand d x := by
      rw [cdConst_def]
      have hind : ∀ k ≤ N, ∫ x in (0 : ℝ)..((k : ℝ) / (N : ℝ)), cdIntegrand d x =
          ∑ j ∈ Finset.Icc 1 k,
            ∫ x in (((j - 1 : ℕ) : ℝ) / (N : ℝ))..((j : ℝ) / (N : ℝ)), cdIntegrand d x := by
        intro k hkN; induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ← ih (by omega),
            Nat.add_sub_cancel, add_comm]
          have hstep : IntervalIntegrable (cdIntegrand d) volume
              ((m : ℝ) / (N : ℝ)) (((1 + m : ℕ) : ℝ) / (N : ℝ)) := by
            convert hsub_int (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) using 2 <;>
              (push_cast; ring)
          exact (intervalIntegral.integral_add_adjacent_intervals (hcont.mono_set (by
            rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc le_rfl
              ((div_le_one hN_pos).mpr (by exact_mod_cast (by omega : m ≤ N))))) hstep).symm
      simpa [div_self hN_pos.ne'] using hind N le_rfl
    have hdiff_eq : rsum - (d : ℝ) * cdConst d = (d : ℝ) * ∑ j ∈ Finset.Icc 1 N,
        ∫ x in (((j - 1 : ℕ) : ℝ) / (N : ℝ))..((j : ℝ) / (N : ℝ)),
          (cdIntegrand d ((j : ℝ) / (N : ℝ)) - cdIntegrand d x) := by
      rw [hsplit_int, Finset.mul_sum]; simp only [rsum]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hsub_int j hj),
        intervalIntegral.integral_const, smul_eq_mul,
        show (j : ℝ) / (N : ℝ) - ((j - 1 : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) by
          rw [Nat.cast_sub hj1]; push_cast; field_simp [hN_pos.ne']; ring]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hd_pos]
    refine ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hd_pos.le).trans
      (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * (d : ℝ) ^ 4 / (N : ℝ) ^ 2)
        fun j hj ↦ ?_).trans_eq (by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
        hd_pos.le)).trans_eq (by field_simp [hN_pos.ne'])
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    have ha_le_b : (((j - 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (j : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hN_pos.le
    rw [← Real.norm_eq_abs]; refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * (d : ℝ) ^ 4 / (N : ℝ)) fun x hx ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le ha_le_b] at hx
      have hy1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hjN)
      rw [Real.norm_eq_abs]; refine (abs_cdIntegrand_sub_le hd (by positivity) hy1
        (le_trans (by positivity) hx.1.le) (hx.2.trans hy1)).trans ?_
      have hx1_sub : ((j : ℝ) - 1) / (N : ℝ) < x := by
        have h1 := hx.1; rw [Nat.cast_sub hj1] at h1; push_cast at h1; exact h1
      have habs_x : |(j : ℝ) / (N : ℝ) - x| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
        have : ((j : ℝ) - 1) / (N : ℝ) = (j : ℝ) / (N : ℝ) - 1 / (N : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      exact (mul_le_mul_of_nonneg_left habs_x (by positivity)).trans_eq (by ring)
    · rw [show (j : ℝ) / (N : ℝ) - ((j - 1 : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) by
        rw [Nat.cast_sub hj1]; push_cast; field_simp [hN_pos.ne']; ring,
        abs_of_pos (by positivity)]; ring
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := (by nlinarith [hd1])
  have hd_pow : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 5 := (by nlinarith [pow_nonneg hd_pos.le 3, hd2])
  refine (abs_sub_le _ _ _).trans ((add_le_add hpart1 hpart2).trans ?_)
  rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hd_pos.le 3]) hN_pos.le

private lemma prod_inv_sub_I_mul_eq_gamma_div (N : ℕ) (t : ℝ) :
    ∏ j ∈ Finset.Icc 1 N, ((j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ))) =
      Complex.Gamma (1 - Complex.I * (t : ℂ)) * Complex.Gamma ((N : ℂ) + 1) /
        Complex.Gamma ((N : ℂ) + 1 - Complex.I * (t : ℂ)) := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.prod_empty, Nat.cast_zero, zero_add,
      Complex.Gamma_one, mul_one]
    exact (div_self (Complex.Gamma_ne_zero_of_re_pos (by simp))).symm
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    have hN1_ne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : ((N + 1 : ℕ) : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hG1 : Complex.Gamma (((N + 1 : ℕ) : ℂ) + 1) =
        ((N + 1 : ℕ) : ℂ) * Complex.Gamma ((N : ℂ) + 1) := by
      have := Complex.Gamma_add_one ((N : ℂ) + 1) fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]
      push_cast at this ⊢; simpa [add_assoc] using this
    have hG2 : Complex.Gamma (((N + 1 : ℕ) : ℂ) + 1 - Complex.I * (t : ℂ)) =
        (((N + 1 : ℕ) : ℂ) - Complex.I * (t : ℂ)) *
          Complex.Gamma ((N : ℂ) + 1 - Complex.I * (t : ℂ)) := by
      rw [show ((N + 1 : ℕ) : ℂ) + 1 - Complex.I * (t : ℂ) =
          ((N : ℂ) + 1 - Complex.I * (t : ℂ)) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ fun h ↦ by
          have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]]
      push_cast; ring
    rw [hG1, hG2]; field_simp [hN1_ne, hden_ne]

private lemma norm_gamma_one_sub_I_mul_le (t : ℝ) :
    ‖Complex.Gamma (1 - Complex.I * (t : ℂ))‖ ≤ Real.exp 5 * Real.exp (-|t| / 4) := by
  by_cases ht2 : |t| < 2
  · have hle : ‖Complex.Gamma (1 - Complex.I * (t : ℂ))‖ ≤ 1 := by
      simpa [Real.Gamma_one] using
        Complex.norm_Gamma_le_Gamma_re (s := 1 - Complex.I * (t : ℂ)) (by simp)
    refine hle.trans ?_; rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
  · push Not at ht2; set s : ℂ := 1 - Complex.I * (t : ℂ)
    have hs_re : s.re = 1 := (by simp [s]); have hs_im : s.im = -t := (by simp [s])
    have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
    have hs_arg_half : |s.arg| ≤ Real.pi / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by simp [s] : 0 ≤ s.re)
    have hnorm_ge : 2 ≤ ‖s‖ := by
      have h1 : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
      linarith
    have hnorm_le : ‖s‖ ≤ 2 * |t| := by
      have h1 := norm_sub_le (1 : ℂ) (Complex.I * (t : ℂ))
      simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at h1; linarith
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith) hs_ne
    have hcos_b : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖s‖) ≤ 1 := by
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, div_le_one (by positivity)]; linarith
    have hcos_arg : Real.cos s.arg ≤ 1 / 2 := by
      rw [Complex.cos_arg hs_ne, hs_re, div_le_iff₀ (by positivity)]; linarith
    have harg_ge : 2 / 3 ≤ |s.arg| := by
      have hpi3 : Real.pi / 3 ≤ |s.arg| := by
        by_contra hlt; push Not at hlt
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s.arg)
          (by linarith [Real.pi_pos]) hlt
        rw [Real.cos_abs, Real.cos_pi_div_three] at h1; linarith
      linarith [Real.two_le_pi]
    have harg_term : -s.im * s.arg ≤ -|t| / 2 := by
      have hsin := Complex.sin_arg s; rw [hs_im] at hsin
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht2 ⊢
        have harg_neg : s.arg ≤ 0 := by
          by_contra hpos; push Not at hpos
          have := div_nonpos_of_nonpos_of_nonneg (by linarith : -t ≤ 0) (norm_nonneg s)
          linarith [Real.sin_pos_of_pos_of_lt_pi hpos
            (by linarith [abs_le.mp hs_arg_half, Real.pi_pos])]
        rw [abs_of_nonpos harg_neg] at harg_ge; nlinarith
      · rw [abs_of_nonpos ht0] at ht2 ⊢
        have harg_pos : 0 ≤ s.arg := by
          by_contra hneg; push Not at hneg
          have h3 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -s.arg)
            (by linarith [abs_le.mp hs_arg_half, Real.pi_pos])
          rw [Real.sin_neg] at h3
          have := div_nonneg (by linarith : 0 ≤ -t) (norm_nonneg s); linarith
        rw [abs_of_nonneg harg_pos] at harg_ge; nlinarith
    have hlog_norm : Real.log ‖s‖ ≤ |t| / 2 + 2 := by
      refine (Real.log_le_log (by positivity) hnorm_le).trans ?_
      rw [show 2 * |t| = 4 * (|t| / 2) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |t| / 2),
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.pi_le_four]
    rw [← Real.exp_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [s]))),
      ← Real.exp_add, Real.exp_le_exp]
    have habs := (abs_le.mp (hst.trans hcos_b)).2; rw [hs_re] at habs; norm_num at habs; linarith

private lemma norm_cexp_sub_one_le_of_norm_le_one {W : ℂ} (hW : ‖W‖ ≤ 1) :
    ‖Complex.exp W - 1‖ ≤ 3 * ‖W‖ := by
  have hd : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * W))
      (W * Complex.exp ((u : ℂ) * W)) u := fun u ↦ by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const W).cexp.congr_deriv
      (by simp; ring)
  have hb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖W * Complex.exp ((u : ℂ) * W)‖ ≤ 3 * ‖W‖ := fun u hu ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hre : ((u : ℂ) * W).re ≤ 1 := (Complex.re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩) hW (norm_nonneg _) zero_le_one)
    exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hre).trans
      (by linarith [Real.exp_one_lt_d9])) (norm_nonneg _)).trans_eq (mul_comm _ _)
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hd u).hasDerivWithinAt) hb (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩

private lemma norm_natCast_div_sub_I_mul_le {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    ‖(j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ))‖ ≤ 1 ∧
      (j ≤ ⌊|t|⌋₊ →
        ‖(j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ))‖ ≤ Real.exp (-(1 / 4 : ℝ))) := by
  have hj_pos : (0 : ℝ) < j := (by exact_mod_cast hj)
  have hre : (j : ℝ) ≤ ‖(j : ℂ) - Complex.I * (t : ℂ)‖ := by
    simpa using Complex.re_le_norm ((j : ℂ) - Complex.I * (t : ℂ))
  have hden_pos : 0 < ‖(j : ℂ) - Complex.I * (t : ℂ)‖ := lt_of_lt_of_le hj_pos hre
  refine ⟨by rw [norm_div, Complex.norm_natCast, div_le_one hden_pos]; exact hre, fun hj_fl ↦ ?_⟩
  have hj_le_t : (j : ℝ) ≤ |t| := (Nat.cast_le.mpr hj_fl).trans (Nat.floor_le (abs_nonneg t))
  have hnorm_sq : 2 * (j : ℝ) ^ 2 ≤ ‖(j : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith [abs_nonneg t, sq_abs t]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hden_pos]
  have hsq1 : (j : ℝ) ^ 2 ≤ (‖(j : ℂ) - Complex.I * (t : ℂ)‖ * Real.exp (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.exp_neg]
    have hinv : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp_half
    nlinarith [sq_nonneg ‖(j : ℂ) - Complex.I * (t : ℂ)‖]
  nlinarith [hj_pos.le, mul_nonneg hden_pos.le (Real.exp_nonneg (-(1 / 4 : ℝ))),
    mul_comm ‖(j : ℂ) - Complex.I * (t : ℂ)‖ (Real.exp (-(1 / 4 : ℝ)))]

private lemma norm_gamma_term_sub_gamma_le {N : ℕ} (hN : 3 ≤ N)
    {t : ℝ} (ht : |t| ≤ (N : ℝ) / 4) :
    ‖Complex.Gamma (1 - Complex.I * (t : ℂ)) *
        (Complex.exp (-Complex.I * (t : ℂ) * Real.log N) *
          Complex.Gamma ((N : ℂ) + 1) /
            Complex.Gamma ((N : ℂ) + 1 - Complex.I * (t : ℂ)) - 1)‖ ≤
      1048576 * Real.exp 5 * (|t| * Real.exp (-|t| / 8) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast (by omega : 1 ≤ N))
  have hG_bound := norm_gamma_one_sub_I_mul_le t
  by_cases ht_small : |t| ≤ Real.sqrt (N : ℝ) / 16
  · set s1 : ℂ := (N : ℂ) + 1; set s2 : ℂ := (N : ℂ) + 1 - Complex.I * (t : ℂ)
    have hs1_slit : s1 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [s1]; linarith))
    have hs2_slit : s2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [s2]; linarith))
    set W : ℂ := TauCeti.logGamma s1 - TauCeti.logGamma s2 - Complex.I * (t : ℂ) * Real.log N
    have hexpW : Complex.exp (-Complex.I * (t : ℂ) * Real.log N) *
        Complex.Gamma s1 / Complex.Gamma s2 = Complex.exp W := by
      rw [← TauCeti.exp_logGamma hs1_slit, ← TauCeti.exp_logGamma hs2_slit,
        ← Complex.exp_add, ← Complex.exp_sub]; congr 1; simp only [W]; ring
    have hlog_N1 : ‖Complex.log s1 - Real.log N‖ ≤ 1 / (N : ℝ) := by
      rw [show Complex.log s1 = (Real.log ((N : ℝ) + 1) : ℂ) by
            simpa [s1] using (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).symm,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          ← Real.log_div (by positivity) hN_pos.ne',
          abs_of_nonneg (Real.log_nonneg ((one_le_div hN_pos).mpr (by linarith)))]
      exact (Real.log_le_sub_one_of_pos
        (div_pos (by positivity : (0 : ℝ) < N + 1) hN_pos)).trans_eq
        (by field_simp [hN_pos.ne']; ring)
    have hd_W : ∀ u : ℝ,
        HasDerivAt (fun y : ℝ ↦ TauCeti.logGamma s1 -
            TauCeti.logGamma ((N : ℂ) + 1 - Complex.I * (y : ℂ)) -
              Complex.I * (y : ℂ) * Real.log N)
          (Complex.I * (digamma ((N : ℂ) + 1 - Complex.I * (u : ℂ)) - Real.log N)) u := fun u ↦ by
      have hslit : (N : ℂ) + 1 - Complex.I * (u : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hlin : HasDerivAt (fun y : ℝ ↦ (N : ℂ) + 1 - Complex.I * (y : ℂ)) (-Complex.I) u :=
        ((hasDerivAt_const u ((N : ℂ) + 1)).sub (hasDerivAt_I_mul_ofReal u)).congr_deriv (by ring)
      have hL : HasDerivAt TauCeti.logGamma (digamma ((N : ℂ) + 1 - Complex.I * (u : ℂ)))
          ((N : ℂ) + 1 - Complex.I * (u : ℂ)) := by
        rw [← TauCeti.deriv_logGamma hslit]
        exact (TauCeti.differentiableOn_logGamma.differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
      exact (((hasDerivAt_const u (TauCeti.logGamma s1)).sub (hL.comp u hlin)).sub
        ((hasDerivAt_I_mul_ofReal u).mul_const (Real.log N : ℂ))).congr_deriv (by ring)
    have hb_W : ∀ u ∈ Set.Icc (min 0 t) (max 0 t),
        ‖Complex.I * (digamma ((N : ℂ) + 1 - Complex.I * (u : ℂ)) - Real.log N)‖ ≤
          4 * (1 + |t|) / (N : ℝ) := fun u hu ↦ by
      rw [norm_mul, Complex.norm_I, one_mul]; set z : ℂ := (N : ℂ) + 1 - Complex.I * (u : ℂ)
      have hz_norm : (N : ℝ) ≤ ‖z‖ := by
        have hre : (N : ℝ) + 1 ≤ ‖z‖ := by simpa [z] using Complex.re_le_norm z
        linarith
      have hdig :=
        norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (s := z) (δ := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Complex.abs_arg_le_pi_div_two_iff.mpr (by simp [z]; linarith : 0 ≤ z.re),
          Real.pi_pos])
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hdig
      have h1 : ‖digamma z - Complex.log z + (2 * z)⁻¹‖ ≤ 2 / (N : ℝ) := by
        refine hdig.trans ?_
        rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hN_pos hz_norm) 2) hN_pos]
        nlinarith [show (N : ℝ) ≤ ‖z‖ ^ 2 by nlinarith [hN_ge1]]
      have h2 : ‖(2 * z)⁻¹‖ ≤ 1 / (N : ℝ) := by
        rw [norm_inv, norm_mul, Complex.norm_ofNat, one_div]; exact inv_anti₀ hN_pos (by linarith)
      have hu_abs : |u| ≤ |t| := by
        rw [abs_le]; rcases le_total 0 t with hθ | hθ
        · simp only [min_eq_left hθ, max_eq_right hθ, Set.mem_Icc] at hu
          rw [abs_of_nonneg hθ]; exact ⟨by linarith [hu.1], hu.2⟩
        · simp only [min_eq_right hθ, max_eq_left hθ, Set.mem_Icc] at hu
          rw [abs_of_nonpos hθ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hlog_diff : ‖Complex.log z - Complex.log s1‖ ≤ |u| / (N : ℝ) := by
        have hd_l : ∀ y : ℝ,
            HasDerivAt (fun w : ℝ ↦ Complex.log ((N : ℂ) + 1 - Complex.I * (w : ℂ)))
              (-Complex.I / ((N : ℂ) + 1 - Complex.I * (y : ℂ))) y := fun y ↦ by
          have hslit : (N : ℂ) + 1 - Complex.I * (y : ℂ) ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
          have hlin : HasDerivAt (fun w : ℝ ↦ (N : ℂ) + 1 - Complex.I * (w : ℂ)) (-Complex.I) y :=
            ((hasDerivAt_const y ((N : ℂ) + 1)).sub (hasDerivAt_I_mul_ofReal y)).congr_deriv
              (by ring)
          exact ((Complex.hasDerivAt_log hslit).comp y hlin).congr_deriv (div_eq_inv_mul _ _).symm
        have hmv_l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun y _ ↦ (hd_l y).hasDerivWithinAt) (fun y _ ↦ by
            rw [norm_div, norm_neg, Complex.norm_I, one_div]
            have hre := Complex.re_le_norm ((N : ℂ) + 1 - Complex.I * (y : ℂ))
            simp at hre; exact inv_anti₀ hN_pos (by linarith))
          (convex_Icc _ _) ⟨min_le_left 0 u, le_max_left 0 u⟩ ⟨min_le_right 0 u, le_max_right 0 u⟩
        simp only [Complex.ofReal_zero, mul_zero, sub_zero, Real.norm_eq_abs] at hmv_l
        simpa only [z, s1, norm_sub_rev, div_eq_inv_mul] using hmv_l
      have h3 : ‖Complex.log z - Real.log N‖ ≤ (1 + |t|) / (N : ℝ) := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.log s1) _).trans ?_
        have : |u| / (N : ℝ) + 1 / (N : ℝ) ≤ (1 + |t|) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        linarith
      rw [show digamma z - Real.log N =
          (digamma z - Complex.log z + (2 * z)⁻¹) - (2 * z)⁻¹ + (Complex.log z - Real.log N) by
        ring]
      have hsum : 2 / (N : ℝ) + 1 / (N : ℝ) + (1 + |t|) / (N : ℝ) ≤
          4 * (1 + |t|) / (N : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith [abs_nonneg t]) hN_pos.le
      linarith [norm_add_le ((digamma z - Complex.log z + (2 * z)⁻¹) - (2 * z)⁻¹)
        (Complex.log z - Real.log N), norm_sub_le (digamma z - Complex.log z + (2 * z)⁻¹) (2 * z)⁻¹]
    have hW_bound : ‖W‖ ≤ 4 * |t| * (1 + |t|) / (N : ℝ) := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hd_W u).hasDerivWithinAt) hb_W (convex_Icc _ _)
        ⟨min_le_left 0 t, le_max_left 0 t⟩ ⟨min_le_right 0 t, le_max_right 0 t⟩
      simp only [s1, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, sub_self,
        Real.norm_eq_abs] at hmv
      rw [div_mul_eq_mul_div] at hmv; exact hmv.trans_eq (by congr 1; ring)
    have hW_le1 : ‖W‖ ≤ 1 := by
      have hsq : |t| ^ 2 ≤ (N : ℝ) / 256 := by
        have h1 : |t| ^ 2 ≤ (Real.sqrt (N : ℝ) / 16) ^ 2 := (by nlinarith [abs_nonneg t])
        rw [div_pow, Real.sq_sqrt hN_pos.le] at h1; linarith
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]⟩
      refine hW_bound.trans ((div_le_div_of_nonneg_right (by nlinarith [abs_nonneg t] :
        4 * |t| * (1 + |t|) ≤ 4 * (Real.sqrt (N : ℝ) / 16 + (N : ℝ) / 256)) hN_pos.le).trans ?_)
      rw [div_le_one hN_pos]; linarith
    have hexp_sub := (norm_cexp_sub_one_le_of_norm_le_one hW_le1).trans
      (mul_le_mul_of_nonneg_left hW_bound zero_le_three)
    have hdecay : (1 + |t|) * Real.exp (-|t| / 4) ≤ 8 * Real.exp (-|t| / 8) :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (|t| / 8)] :
        1 + |t| ≤ 8 * Real.exp (|t| / 8)) (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    rw [hexpW, norm_mul]
    refine (mul_le_mul hG_bound hexp_sub (norm_nonneg _) (by positivity)).trans ?_
    calc Real.exp 5 * Real.exp (-|t| / 4) * (3 * (4 * |t| * (1 + |t|) / (N : ℝ)))
        = 12 * Real.exp 5 * (|t| * ((1 + |t|) * Real.exp (-|t| / 4)) / (N : ℝ)) := by ring
      _ ≤ 12 * Real.exp 5 * (|t| * (8 * Real.exp (-|t| / 8)) / (N : ℝ)) := by gcongr
      _ = 96 * Real.exp 5 * (|t| * Real.exp (-|t| / 8) / (N : ℝ)) := by ring
      _ ≤ 1048576 * Real.exp 5 * (|t| * Real.exp (-|t| / 8) / (N : ℝ)) := by gcongr; norm_num
  · push Not at ht_small
    have ht_ge : 1 ≤ 16 * |t| := by
      have : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hN_pos.le]; exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hprod_norm : ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log N) *
        ∏ j ∈ Finset.Icc 1 N, ((j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        Real.exp 5 * Real.exp (-|t| / 4) := by
      have hsub_Icc : Finset.Icc 1 ⌊|t|⌋₊ ⊆ Finset.Icc 1 N := fun j hj ↦ by
        obtain ⟨hj1, hj_fl⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨hj1, hj_fl.trans (Nat.floor_le_of_le (by linarith))⟩
      rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, norm_cexp_neg_I_mul_real_eq_one,
        one_mul, Complex.norm_prod, ← Finset.prod_sdiff hsub_Icc]
      refine (mul_le_mul
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
          (norm_natCast_div_sub_I_mul_le
            (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1 t).1)
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
          (norm_natCast_div_sub_I_mul_le
            (Finset.mem_Icc.mp hj).1 t).2 (Finset.mem_Icc.mp hj).2)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
        ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; linarith [Nat.sub_one_lt_floor |t|]
    have hexp_tail : 1 ≤ 32768 * Real.exp (|t| / 8) / (N : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := Real.sqrt (N : ℝ) / 128) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hsq : (Real.sqrt (N : ℝ) / 128) ^ 2 / 2 = (N : ℝ) / 32768 := by
        rw [div_pow, Real.sq_sqrt hN_pos.le]; ring
      rw [le_div_iff₀ hN_pos]
      linarith [Real.exp_le_exp.mpr (by linarith : Real.sqrt (N : ℝ) / 128 ≤ |t| / 8),
        show (0 : ℝ) ≤ Real.sqrt (N : ℝ) / 128 by positivity]
    rw [mul_sub_one, show Complex.Gamma (1 - Complex.I * (t : ℂ)) *
        (Complex.exp (-Complex.I * (t : ℂ) * Real.log N) *
          Complex.Gamma ((N : ℂ) + 1) / Complex.Gamma ((N : ℂ) + 1 - Complex.I * (t : ℂ))) =
        Complex.exp (-Complex.I * (t : ℂ) * Real.log N) *
          ∏ j ∈ Finset.Icc 1 N, ((j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ))) by
      rw [prod_inv_sub_I_mul_eq_gamma_div]; ring]
    refine ((norm_sub_le _ _).trans ((add_le_add hprod_norm hG_bound).trans
      ((le_mul_of_one_le_right (by positivity) ht_ge).trans
        (le_mul_of_one_le_right (by positivity) hexp_tail)))).trans_eq ?_
    rw [show (Real.exp 5 * Real.exp (-|t| / 4) + Real.exp 5 * Real.exp (-|t| / 4)) *
        (16 * |t|) * (32768 * Real.exp (|t| / 8) / (N : ℝ)) =
      1048576 * Real.exp 5 * (|t| * (Real.exp (-|t| / 4) * Real.exp (|t| / 8)) / (N : ℝ)) by ring,
      ← Real.exp_add]; congr 4; ring

private lemma norm_one_sub_mul_cexp_I_sq {q θ : ℝ} (_hq0 : 0 ≤ q) (hθ : |θ| ≤ 1) :
    (1 - q) ^ 2 + 2 / 3 * q * θ ^ 2 ≤
      ‖1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
  have hcos : Real.cos θ ≤ 1 - θ ^ 2 / 3 := by
    have h2 : |θ| ^ 4 ≤ |θ| ^ 2 := pow_le_pow_of_le_one (abs_nonneg θ) hθ (by norm_num : 2 ≤ 4)
    rw [sq_abs] at h2; linarith [(abs_le.mp (Real.cos_bound hθ)).2, sq_nonneg θ]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_comm Complex.I, Complex.exp_mul_I]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add, add_zero, sub_im, one_im,
    mul_im, add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im, zero_mul, sub_zero, zero_sub]
  rw [show (1 - q * Real.cos θ) * (1 - q * Real.cos θ) + -(q * Real.sin θ) * -(q * Real.sin θ) =
    (1 - q) ^ 2 + 2 * q * (1 - Real.cos θ) by nlinarith [Real.sin_sq_add_cos_sq θ]]
  nlinarith [sq_nonneg θ]

private lemma div_le_exp_neg_of_sq_le {pj denA : ℝ} (hden : 0 < denA)
    (hsq : 13 / 12 * pj ^ 2 ≤ denA ^ 2) : pj / denA ≤ Real.exp (-(1 / 32 : ℝ)) := by
  have hexp_neg16 : 12 / 13 ≤ Real.exp (-(1 / 16 : ℝ)) :=
    (by linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))])
  rw [div_le_iff₀ hden]; have hsq2 : pj ^ 2 ≤ (denA * Real.exp (-(1 / 32 : ℝ))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -(1 / 32 : ℝ) = -(1 / 16 : ℝ) by norm_num]
    nlinarith [sq_nonneg denA]
  nlinarith [mul_nonneg hden.le (Real.exp_nonneg (-(1 / 32 : ℝ))),
    mul_comm denA (Real.exp (-(1 / 32 : ℝ)))]

private lemma norm_aTilde_sub_b_le {N d j : ℕ} (hd : 1 ≤ d) (hN : 2 * d ^ 2 ≤ N)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) {t : ℝ} (ht : |t| ≤ (N : ℝ) / (4 * (d : ℝ) ^ 2)) :
    let p := phaseSuccessProb N d j; let δ := (d : ℝ) / ((N : ℝ) * p) - 1 / (j : ℝ)
    let θ := t * (d : ℝ) / (N : ℝ)
    let aTilde : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (δ : ℂ)) *
      (((p : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
        (1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))))
    let b : ℂ := (j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ))
    ‖aTilde‖ ≤ (if j ≤ ⌊|t|⌋₊ then Real.exp (-(1 / 32 : ℝ)) else 1) ∧
      ‖aTilde - b‖ ≤
        (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) +
          4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2 := by
  intro p δ θ aTilde b
  have hd_le_d2 : d ≤ d ^ 2 := (by nlinarith); have hdN : d ≤ N := (by omega)
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  have hd_pos : (0 : ℝ) < d := (by exact_mod_cast hd)
  have hj_pos : (0 : ℝ) < j := (by exact_mod_cast hj1)
  have hj_ge1 : (1 : ℝ) ≤ j := (by exact_mod_cast hj1)
  have hp_pos : 0 < p := phaseSuccessProb_pos hd hdN hj1 hjN
  have hp_ge : (j : ℝ) / (N : ℝ) ≤ p := (div_le_phaseSuccessProb hd hdN hj1 hjN).1
  have hp_le1 : p ≤ 1 := (div_le_phaseSuccessProb hd hdN hj1 hjN).2
  obtain ⟨hp_up, habs_Np, _⟩ := phaseSuccessProb_bounds hd hN hj1 hjN
  have hexp_θ : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := norm_cexp_I_mul_real_eq_one θ
  have hden_a : p ≤ ‖1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (((1 - p : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    rw [norm_one, norm_mul, hexp_θ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), Complex.ofReal_sub, Complex.ofReal_one] at htri; linarith
  have hexp_δ : ‖Complex.exp (-Complex.I * (t : ℂ) * (δ : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]; exact norm_cexp_neg_I_mul_real_eq_one (t * δ)
  have haT_norm : ‖aTilde‖ = p / ‖1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    simp only [aTilde, norm_mul, hexp_δ, one_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp_pos, hexp_θ, mul_one]
  have haT_le1 : ‖aTilde‖ ≤ 1 := by
    rw [haT_norm]; exact (div_le_one (lt_of_lt_of_le hp_pos hden_a)).mpr hden_a
  refine ⟨?_, ?_⟩
  · split_ifs with hj_fl
    · rw [haT_norm]
      have hj_le_t : (j : ℝ) ≤ |t| := (Nat.cast_le.mpr hj_fl).trans (Nat.floor_le (abs_nonneg t))
      have hθ_abs : |θ| ≤ 1 := by
        simp only [θ, abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos hN_pos, div_le_one hN_pos]
        have h1 : |t| * (d : ℝ) ≤ ((N : ℝ) / (4 * (d : ℝ) ^ 2)) * (d : ℝ) := by gcongr
        have h2 : ((N : ℝ) / (4 * (d : ℝ) ^ 2)) * (d : ℝ) ≤ (N : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d)]) hN_pos.le
        linarith
      have hp_le_half : p ≤ 1 / 2 := by
        have h1 : (j : ℝ) ≤ (N : ℝ) / (4 * (d : ℝ) ^ 2) := hj_le_t.trans ht
        rw [le_div_iff₀ (by positivity)] at h1
        have : (d : ℝ) ≤ (d : ℝ) ^ 2 := (by exact_mod_cast hd_le_d2)
        have h2 : 2 * (d : ℝ) * (j : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN_pos zero_lt_two]; nlinarith [hj_pos.le]
        linarith
      have hp_sq_le : p ^ 2 ≤ 4 * θ ^ 2 := by
        have h1 : (d : ℝ) * (j : ℝ) / (N : ℝ) ≤ |θ| := by
          simp only [θ, abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos hN_pos]
          exact div_le_div_of_nonneg_right (by nlinarith [hj_le_t, hd_pos.le]) hN_pos.le
        have h2 : p ≤ 2 * |θ| := by
          linarith [show 2 * (d : ℝ) * (j : ℝ) / (N : ℝ) =
            2 * ((d : ℝ) * (j : ℝ) / (N : ℝ)) by ring]
        nlinarith [hp_pos.le, abs_nonneg θ, sq_abs θ]
      have hden_sq : 13 / 12 * p ^ 2 ≤
          ‖1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
        have hbase := norm_one_sub_mul_cexp_I_sq (q := 1 - p) (by linarith) hθ_abs
        rw [show ((1 - p : ℝ) : ℂ) = 1 - (p : ℂ) by simp, show 1 - (1 - p) = p by ring] at hbase
        nlinarith [sq_nonneg θ, show 1 / 2 ≤ 1 - p by linarith]
      exact div_le_exp_neg_of_sq_le (lt_of_lt_of_le hp_pos hden_a) hden_sq
    · exact haT_le1
  · set Da : ℂ := Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) *
      (Complex.exp (-Complex.I * (θ : ℂ)) - (1 - (p : ℂ))) / (p : ℂ)
    set Db : ℂ := 1 - Complex.I * (t : ℂ) / (j : ℂ)
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : 1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hden_a; linarith
    have ha_Da : aTilde * Da = 1 := by
      simp only [aTilde, Da]
      rw [mul_assoc, div_mul_div_comm, mul_div_assoc',
        show Complex.exp (-Complex.I * (t : ℂ) * (δ : ℂ)) *
              (((p : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                (Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) *
                  (Complex.exp (-Complex.I * (θ : ℂ)) - (1 - (p : ℂ))))) =
            (Complex.exp (-Complex.I * (t : ℂ) * (δ : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ))) * (p : ℂ) *
              (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) -
                (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) by ring,
        ← Complex.exp_add, ← Complex.exp_add,
        show -Complex.I * (t : ℂ) * (δ : ℂ) + Complex.I * (t : ℂ) * (δ : ℂ) = 0 by ring,
        show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero, one_mul,
        mul_comm (1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) (p : ℂ)]
      exact div_self (mul_ne_zero hp_ne hden_ne)
    have hb_Db : b * Db = 1 := by
      simp only [b, Db]; have hden_ne : (j : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      rw [show 1 - Complex.I * (t : ℂ) / (j : ℂ) = ((j : ℂ) - Complex.I * (t : ℂ)) / (j : ℂ) by
        field_simp [hj_ne]]; field_simp [hj_ne, hden_ne]
    have hdiff_le_D : ‖aTilde - b‖ ≤ ‖Da - Db‖ := by
      rw [show aTilde - b = aTilde * (Db - Da) * b by
        calc aTilde - b = aTilde * (b * Db) - (aTilde * Da) * b := by rw [hb_Db, ha_Da]; ring
          _ = aTilde * (Db - Da) * b := by ring, norm_mul, norm_mul, norm_sub_rev]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right haT_le1 (norm_nonneg _))
        (norm_natCast_div_sub_I_mul_le hj1 t).1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hδ_abs : |δ| ≤ 2 * (d : ℝ) ^ 2 / (N : ℝ) := by
      rw [show δ = -((N : ℝ) * p - (d : ℝ) * (j : ℝ)) / ((N : ℝ) * p * (j : ℝ)) by
        simp only [δ]; field_simp [hN_pos.ne', hp_pos.ne', hj_pos.ne']; ring,
        abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hN_pos hp_pos) hj_pos)]
      have hden : (j : ℝ) ^ 2 ≤ (N : ℝ) * p * (j : ℝ) := by
        rw [show (j : ℝ) ^ 2 = (N : ℝ) * ((j : ℝ) / (N : ℝ)) * (j : ℝ) by field_simp [hN_pos.ne']]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_ge hN_pos.le) hj_pos.le
      exact (div_le_div₀ (by positivity) habs_Np (by positivity) hden).trans_eq
        (by field_simp [hN_pos.ne', hj_pos.ne'])
    have hdp_le : (d : ℝ) / ((N : ℝ) * p) ≤ (d : ℝ) / (j : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hN_pos hp_pos) hj_pos]
      have := mul_le_mul_of_nonneg_left hp_ge hN_pos.le
      have : (N : ℝ) * ((j : ℝ) / (N : ℝ)) = (j : ℝ) := by field_simp [hN_pos.ne']
      nlinarith
    set R1 : ℂ := Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) - 1 - Complex.I * (t : ℂ) * (δ : ℂ)
    set R2 : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) - 1 + Complex.I * (θ : ℂ)
    have hR1 : ‖R1‖ ≤ 4 * (d : ℝ) ^ 4 * |t| ^ 2 / (N : ℝ) ^ 2 := by
      rw [show R1 = Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ)) - 1 -
          Complex.I * ((t * δ : ℝ) : ℂ) by simp only [R1, Complex.ofReal_mul, mul_assoc]]
      refine (norm_cexp_I_mul_sub_one_sub_I_mul_le (t * δ)).trans ?_
      rw [show (t * δ) ^ 2 = |t| ^ 2 * δ ^ 2 by rw [mul_pow, ← sq_abs t]]
      have hδ_sq : δ ^ 2 ≤ (2 * (d : ℝ) ^ 2 / (N : ℝ)) ^ 2 := by
        rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
      exact (mul_le_mul_of_nonneg_left hδ_sq (sq_nonneg |t|)).trans_eq (by ring)
    have hR2 : ‖R2‖ ≤ (d : ℝ) ^ 2 * |t| ^ 2 / (N : ℝ) ^ 2 := by
      rw [show R2 = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) - 1 -
          Complex.I * ((-θ : ℝ) : ℂ) by simp only [R2, Complex.ofReal_neg, mul_neg, neg_mul]; ring]
      refine (norm_cexp_I_mul_sub_one_sub_I_mul_le (-θ)).trans ?_
      simp only [θ]; rw [neg_sq, div_pow, mul_pow, ← sq_abs t]; ring_nf; exact le_rfl
    have hθ_p : (θ : ℂ) / (p : ℂ) = (t : ℂ) / (j : ℂ) + (t : ℂ) * (δ : ℂ) := by
      exact_mod_cast (show θ / p = t / (j : ℝ) + t * δ by
        simp only [θ, δ]; field_simp [hN_pos.ne', hp_pos.ne', hj_pos.ne']; ring)
    have hDa_Db :
        Da - Db = -(Complex.I * (t : ℂ) * (δ : ℂ)) * (Complex.I * ((θ : ℂ) / (p : ℂ))) +
          R1 * (1 - Complex.I * ((θ : ℂ) / (p : ℂ))) +
          Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) * (R2 / (p : ℂ)) := by
      have hexp1 : Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) =
          1 + Complex.I * (t : ℂ) * (δ : ℂ) + R1 := (by simp only [R1]; ring)
      have hexp2 : (Complex.exp (-Complex.I * (θ : ℂ)) - (1 - (p : ℂ))) / (p : ℂ) =
          1 - Complex.I * ((θ : ℂ) / (p : ℂ)) + R2 / (p : ℂ) := by
        simp only [R2]; field_simp [hp_ne]; ring
      simp only [Da, Db]; rw [mul_div_assoc, hexp2, hexp1, hθ_p]; ring
    have hθp_norm : ‖(θ : ℂ) / (p : ℂ)‖ ≤ |t| * ((d : ℝ) / (j : ℝ)) := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hp_pos, show |θ| / p = |t| * ((d : ℝ) / ((N : ℝ) * p)) by
          simp only [θ, abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos hN_pos]; ring]
      exact mul_le_mul_of_nonneg_left hdp_le (abs_nonneg t)
    have htermA : ‖-(Complex.I * (t : ℂ) * (δ : ℂ)) * (Complex.I * ((θ : ℂ) / (p : ℂ)))‖ ≤
        2 * (d : ℝ) ^ 3 * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) := by
      rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg t)) hθp_norm
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have htermB : ‖R1 * (1 - Complex.I * ((θ : ℂ) / (p : ℂ)))‖ ≤
        4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2 := by
      rw [norm_mul]; have hfac : ‖1 - Complex.I * ((θ : ℂ) / (p : ℂ))‖ ≤ (d : ℝ) * (1 + |t|) := by
        have h1 : ‖1 - Complex.I * ((θ : ℂ) / (p : ℂ))‖ ≤ 1 + ‖(θ : ℂ) / (p : ℂ)‖ := by
          simpa using norm_sub_le (1 : ℂ) (Complex.I * ((θ : ℂ) / (p : ℂ)))
        have h2 : ‖(θ : ℂ) / (p : ℂ)‖ ≤ |t| * (d : ℝ) := hθp_norm.trans
          (mul_le_mul_of_nonneg_left (div_le_self hd_pos.le hj_ge1) (abs_nonneg t))
        nlinarith [abs_nonneg t, (by exact_mod_cast hd : (1 : ℝ) ≤ d)]
      exact (mul_le_mul hR1 hfac (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have htermC : ‖Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) * (R2 / (p : ℂ))‖ ≤
        (d : ℝ) ^ 2 * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) := by
      have hexp_pos_δ : ‖Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ))‖ = 1 := by
        rw [mul_assoc, ← Complex.ofReal_mul]; exact norm_cexp_I_mul_real_eq_one (t * δ)
      rw [norm_mul, hexp_pos_δ, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp_pos]
      exact (div_le_div₀ (by positivity) hR2 (div_pos hj_pos hN_pos) hp_ge).trans_eq
        (by field_simp [hN_pos.ne', hj_pos.ne'])
    refine hdiff_le_D.trans ?_; rw [hDa_Db]
    have htri := (norm_add_le
      (-(Complex.I * (t : ℂ) * (δ : ℂ)) * (Complex.I * ((θ : ℂ) / (p : ℂ))) +
        R1 * (1 - Complex.I * ((θ : ℂ) / (p : ℂ))))
      (Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) * (R2 / (p : ℂ)))).trans
      (add_le_add_left (norm_add_le _ _) _)
    linarith [show 2 * (d : ℝ) ^ 3 * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) +
        4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2 +
        (d : ℝ) ^ 2 * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) =
      (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) +
        4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2 by ring]

private lemma norm_charFun_leastCollectedNormalizedLaw_sub_gamma_le_exp {N d : ℕ} (hd : 1 ≤ d)
    (hN : max 3 (2 * d ^ 2) ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] {t : ℝ} (ht : |t| ≤ (N : ℝ) / (4 * (d : ℝ) ^ 2)) :
    ‖MeasureTheory.charFun (leastCollectedNormalizedLaw N d pick) t -
        Complex.Gamma (1 - Complex.I * (t : ℂ))‖ ≤
      (24 * (d : ℝ) ^ 5 + 16640 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) +
        1048576 * Real.exp 5) *
        (|t| * Real.exp (-|t| / 64) * Real.log (N : ℝ) / (N : ℝ)) := by
  obtain ⟨hN3, hNd2, _, hdN, hN_pos, _, hd1, hlog_ge1⟩ := max_three_two_mul_sq_facts hd hN
  have ht_quarter : |t| ≤ (N : ℝ) / 4 := ht.trans (div_le_div_of_nonneg_left hN_pos.le
    zero_lt_four (by linarith [show (1 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith [hd1]]))
  set p : ℕ → ℝ := fun j ↦ phaseSuccessProb N d j
  set δ : ℕ → ℝ := fun j ↦ (d : ℝ) / ((N : ℝ) * p j) - 1 / (j : ℝ)
  set θ : ℝ := t * (d : ℝ) / (N : ℝ)
  set E0 : ℂ := Complex.exp (-Complex.I * (t : ℂ) * Real.log (N : ℝ))
  set E1 : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (Real.log (N : ℝ) + (d : ℝ) * cdConst d))
  set Emid : ℂ := E0 * Complex.exp (-Complex.I * (t : ℂ) * ∑ j ∈ Finset.Icc 1 N, (δ j : ℂ))
  set a : ℕ → ℂ := fun j ↦ ((p j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
    (1 - (1 - (p j : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)))
  set aTilde : ℕ → ℂ := fun j ↦ Complex.exp (-Complex.I * (t : ℂ) * (δ j : ℂ)) * a j
  set b : ℕ → ℂ := fun j ↦ (j : ℂ) / ((j : ℂ) - Complex.I * (t : ℂ))
  set B : ℕ → ℝ := fun j ↦ if j ≤ ⌊|t|⌋₊ then Real.exp (-(1 / 32 : ℝ)) else 1
  have hchar_eq : MeasureTheory.charFun (leastCollectedNormalizedLaw N d pick) t =
      E1 * ∏ j ∈ Finset.Icc 1 N, a j := by
    rw [charFun_leastCollectedNormalizedLaw_eq hd hdN pick t]
    simp only [E1, a, θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp only [p, mul_div_assoc]
  have hEmid_prod : Emid * ∏ j ∈ Finset.Icc 1 N, a j = E0 * ∏ j ∈ Finset.Icc 1 N, aTilde j := by
    simp only [Emid, aTilde]
    rw [Finset.mul_sum, Complex.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  have hE0_norm : ‖E0‖ = 1 := by
    simp only [E0]; rw [mul_assoc, ← Complex.ofReal_mul]
    exact norm_cexp_neg_I_mul_real_eq_one (t * Real.log (N : ℝ))
  have hB_nn : ∀ k : ℕ, 0 ≤ B k := fun k ↦ by simp only [B]; split_ifs <;> positivity
  have hB_le1 : ∀ k : ℕ, B k ≤ 1 := fun k ↦ by
    simp only [B]; split_ifs <;> [exact Real.exp_le_one_iff.mpr (by norm_num); exact le_rfl]
  have hb_bound : ∀ j ∈ Finset.Icc 1 N, ‖b j‖ ≤ B j := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := norm_natCast_div_sub_I_mul_le (Finset.mem_Icc.mp hj).1 t
    simp only [B, b]; split_ifs with hj_fl
    · exact (h2 hj_fl).trans (Real.exp_le_exp.mpr (by norm_num))
    · exact h1
  have ha_and_diff : ∀ j ∈ Finset.Icc 1 N,
      ‖aTilde j‖ ≤ B j ∧
        ‖aTilde j - b j‖ ≤
          (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) +
            4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2 := fun j hj ↦
    norm_aTilde_sub_b_le hd hNd2 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 ht
  have hB_erase : ∀ j ∈ Finset.Icc 1 N,
      ∏ k ∈ (Finset.Icc 1 N).erase j, B k ≤ 2 * Real.exp (-|t| / 32) := fun j _ ↦ by
    set m : ℕ := ⌊|t|⌋₊; have hm_le_N : m ≤ N := Nat.cast_le.mp
      ((Nat.floor_le (abs_nonneg t)).trans (ht_quarter.trans (by linarith)))
    have hprod_le :
        ∏ k ∈ (Finset.Icc 1 N).erase j, B k ≤ ∏ k ∈ (Finset.Icc 1 m).erase j, B k := by
      rw [← Finset.prod_sdiff (Finset.erase_subset_erase j (Finset.Icc_subset_Icc_right hm_le_N))]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ hB_nn k)
        (Finset.prod_le_one₀ (fun k _ ↦ hB_nn k) (fun k _ ↦ hB_le1 k))
    have hcard_ge : |t| - 2 ≤ (((Finset.Icc 1 m).erase j).card : ℝ) := by
      have h1 : m - 1 ≤ ((Finset.Icc 1 m).erase j).card := by
        by_cases hj : j ∈ Finset.Icc 1 m
        · rw [Finset.card_erase_of_mem hj, Nat.card_Icc, Nat.add_sub_cancel]
        · rw [Finset.erase_eq_of_notMem hj, Nat.card_Icc, Nat.add_sub_cancel]; omega
      have h3 : (m : ℝ) - 1 ≤ ((m - 1 : ℕ) : ℝ) := by rcases m with _ | m <;> simp
      linarith [Nat.sub_one_lt_floor |t|, (Nat.cast_le.mpr h1 : ((m - 1 : ℕ) : ℝ) ≤ _)]
    have hexp_16_le2 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 12 / 13)
        (show (12 / 13 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) by
          linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))])
      rw [Real.exp_neg, inv_inv] at hinv; linarith
    have hcongr : ∏ k ∈ (Finset.Icc 1 m).erase j, B k =
        Real.exp (-(((Finset.Icc 1 m).erase j).card : ℝ) / 32) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ Real.exp (-(1 / 32 : ℝ))) fun k hk ↦ by
            simp only [B, m, (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).2, ↓reduceIte],
        Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    refine hprod_le.trans (hcongr.trans_le ?_); refine (Real.exp_le_exp.mpr (by linarith :
      -(((Finset.Icc 1 m).erase j).card : ℝ) / 32 ≤ 1 / 16 + -|t| / 32)).trans ?_
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hexp_16_le2 (Real.exp_nonneg _)
  have hB_all : ∏ k ∈ Finset.Icc 1 N, B k ≤ 2 * Real.exp (-|t| / 32) := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase (Finset.Icc 1 N) B h1]
    exact (mul_le_mul (hB_le1 1) (hB_erase 1 h1)
      (Finset.prod_nonneg fun k _ ↦ hB_nn k) zero_le_one).trans_eq (one_mul _)
  have hpiece1 : ‖(E1 - Emid) * ∏ j ∈ Finset.Icc 1 N, a j‖ ≤
      24 * (d : ℝ) ^ 5 * (|t| * Real.exp (-|t| / 64) * Real.log (N : ℝ) / (N : ℝ)) := by
    have hdiff_E : E1 - Emid = (Complex.exp (-Complex.I * (t : ℂ) *
        ((d : ℝ) * cdConst d - ∑ j ∈ Finset.Icc 1 N, (δ j : ℂ))) - 1) * Emid := by
      simp only [E1, Emid, E0]; rw [sub_mul, one_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    have hEmid_prod_norm : ‖Emid * ∏ j ∈ Finset.Icc 1 N, a j‖ ≤ 2 * Real.exp (-|t| / 64) := by
      rw [hEmid_prod, norm_mul, hE0_norm, one_mul, Complex.norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun j hj ↦ (ha_and_diff j hj).1)).trans
        (hB_all.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [abs_nonneg t])) zero_le_two))
    have hE_sub : ‖Complex.exp (-Complex.I * (t : ℂ) *
        ((d : ℝ) * cdConst d - ∑ j ∈ Finset.Icc 1 N, (δ j : ℂ))) - 1‖ ≤
        12 * (d : ℝ) ^ 5 * |t| * Real.log (N : ℝ) / (N : ℝ) := by
      set Δ : ℝ := ∑ j ∈ Finset.Icc 1 N, δ j - (d : ℝ) * cdConst d
      rw [show -Complex.I * (t : ℂ) * ((d : ℝ) * cdConst d - ∑ j ∈ Finset.Icc 1 N, (δ j : ℂ)) =
          Complex.I * ((t * Δ : ℝ) : ℂ) by simp only [Δ]; push_cast; ring]
      refine (norm_cexp_I_mul_sub_one_le (t * Δ)).trans ?_; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_sum_delta_sub_cdConst_le hd hN)
        (abs_nonneg t)).trans_eq (by ring)
    rw [hdiff_E, mul_assoc, norm_mul]
    exact (mul_le_mul hE_sub hEmid_prod_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hpiece2 : ‖E0 * (∏ j ∈ Finset.Icc 1 N, aTilde j - ∏ j ∈ Finset.Icc 1 N, b j)‖ ≤
      16640 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) *
        (|t| * Real.exp (-|t| / 64) * Real.log (N : ℝ) / (N : ℝ)) := by
    rw [norm_mul, hE0_norm, one_mul]
    have hsum_diff : ∑ j ∈ Finset.Icc 1 N, ‖aTilde j - b j‖ ≤
        (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) *
          |t| ^ 2 * (1 + |t|) * Real.log (N : ℝ) / (N : ℝ) := by
      refine (Finset.sum_le_sum fun j hj ↦ (ha_and_diff j hj).2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, show ∑ j ∈ Finset.Icc 1 N,
            (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 * (1 / (j : ℝ)) / (N : ℝ) =
            (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 / (N : ℝ) *
              ∑ j ∈ Finset.Icc 1 N, (1 / (j : ℝ)) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
      have h1 : (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 / (N : ℝ) *
            ∑ j ∈ Finset.Icc 1 N, (1 / (j : ℝ)) ≤
          (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2) * |t| ^ 2 * (1 + |t|) *
            Real.log (N : ℝ) / (N : ℝ) := by
        refine (mul_le_mul_of_nonneg_left (sum_inv_Icc_le N hN3) (by positivity)).trans ?_
        rw [show (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * |t| ^ 2 / (N : ℝ) * (2 * Real.log (N : ℝ)) =
            (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2) * |t| ^ 2 * Real.log (N : ℝ) / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right (by positivity)
          (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)).trans_eq (by ring)) hN_pos.le
      have h2 : (N : ℝ) * (4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2) ≤
          4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) * Real.log (N : ℝ) / (N : ℝ) := by
        rw [show (N : ℝ) * (4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) ^ 2) =
            4 * (d : ℝ) ^ 5 * |t| ^ 2 * (1 + |t|) / (N : ℝ) by field_simp [hN_pos.ne']]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog_ge1) hN_pos.le
      exact (add_le_add h1 h2).trans_eq (by rw [← add_div]; ring)
    have hpoly_exp : |t| * (1 + |t|) * Real.exp (-|t| / 64) ≤ 8320 := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ |t| / 64) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
        Nat.cast_ofNat] at hsum
      have hpoly : |t| * (1 + |t|) ≤ 8320 * Real.exp (|t| / 64) := by
        nlinarith [abs_nonneg t, sq_nonneg (|t| / 64), Real.exp_pos (|t| / 64),
          show |t| = (|t| / 64) * 64 by ring, show |t| ^ 2 = (|t| / 64) ^ 2 * 4096 by ring]
      refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
    have hstep1 : ‖∏ j ∈ Finset.Icc 1 N, aTilde j - ∏ j ∈ Finset.Icc 1 N, b j‖ ≤
        (∑ j ∈ Finset.Icc 1 N, ‖aTilde j - b j‖) * (2 * Real.exp (-|t| / 32)) := by
      refine (norm_finset_prod_sub_prod_le (Finset.Icc 1 N) aTilde b B
        (fun k _ ↦ hB_nn k) (fun j hj ↦ (ha_and_diff j hj).1) hb_bound).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hB_erase j hj) (norm_nonneg _)
    refine hstep1.trans ((mul_le_mul_of_nonneg_right hsum_diff (by positivity)).trans ?_)
    rw [show Real.exp (-|t| / 32) = Real.exp (-|t| / 64) * Real.exp (-|t| / 64) by
          rw [← Real.exp_add]; congr 1; ring,
        show (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) *
            |t| ^ 2 * (1 + |t|) * Real.log (N : ℝ) / (N : ℝ) *
            (2 * (Real.exp (-|t| / 64) * Real.exp (-|t| / 64))) =
          2 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) *
            (|t| * (1 + |t|) * Real.exp (-|t| / 64)) *
            (|t| * Real.exp (-|t| / 64) * Real.log (N : ℝ) / (N : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly_exp (by positivity)) (by positivity)).trans_eq (by ring)
  have hpiece3 : ‖E0 * ∏ j ∈ Finset.Icc 1 N, b j - Complex.Gamma (1 - Complex.I * (t : ℂ))‖ ≤
      1048576 * Real.exp 5 * (|t| * Real.exp (-|t| / 64) * Real.log (N : ℝ) / (N : ℝ)) := by
    rw [show E0 * ∏ j ∈ Finset.Icc 1 N, b j - Complex.Gamma (1 - Complex.I * (t : ℂ)) =
        Complex.Gamma (1 - Complex.I * (t : ℂ)) *
          (Complex.exp (-Complex.I * (t : ℂ) * Real.log N) *
            Complex.Gamma ((N : ℂ) + 1) /
              Complex.Gamma ((N : ℂ) + 1 - Complex.I * (t : ℂ)) - 1) by
      simp only [E0, b]; rw [prod_inv_sub_I_mul_eq_gamma_div]; ring]
    refine (norm_gamma_term_sub_gamma_le hN3 ht_quarter).trans ?_
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hN_pos.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg t])) (abs_nonneg t)).trans
      (le_mul_of_one_le_right (by positivity) hlog_ge1)
  rw [hchar_eq, show E1 * ∏ j ∈ Finset.Icc 1 N, a j - Complex.Gamma (1 - Complex.I * (t : ℂ)) =
      (E1 - Emid) * ∏ j ∈ Finset.Icc 1 N, a j +
        (Emid * ∏ j ∈ Finset.Icc 1 N, a j - E0 * ∏ j ∈ Finset.Icc 1 N, b j) +
        (E0 * ∏ j ∈ Finset.Icc 1 N, b j - Complex.Gamma (1 - Complex.I * (t : ℂ))) by ring,
    hEmid_prod, ← mul_sub]
  have htri := (norm_add_le ((E1 - Emid) * ∏ j ∈ Finset.Icc 1 N, a j +
      E0 * (∏ j ∈ Finset.Icc 1 N, aTilde j - ∏ j ∈ Finset.Icc 1 N, b j))
    (E0 * ∏ j ∈ Finset.Icc 1 N, b j - Complex.Gamma (1 - Complex.I * (t : ℂ)))).trans
    (add_le_add_left (norm_add_le _ _) _)
  linarith

/-! ### 2. Characteristic-Function Rate, Gumbel Limit (`\label{L2}`), and Esseen Bound -/

/-- **Quantitative characteristic-function error bound for Problem II (`\label{rem:rate}`)**:
for fixed `1 ≤ d`, `max 3 (2 * d ^ 2) ≤ N`, and every `t : ℝ`,
$$\|\varphi_{\widetilde{T}_{N,1}}(t) - \Gamma(1 - it)\|
  \le C_d \frac{(1 + |t|) \log N}{N}.$$ -/
theorem norm_charFun_leastCollectedNormalizedLaw_sub_gamma_le {N d : ℕ} (hd : 1 ≤ d)
    (hN : max 3 (2 * d ^ 2) ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (t : ℝ) :
    ‖MeasureTheory.charFun (leastCollectedNormalizedLaw N d pick) t -
        Complex.Gamma (1 - Complex.I * (t : ℂ))‖ ≤
      (24 * (d : ℝ) ^ 5 + 16640 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) +
        1048576 * Real.exp 5 + 8 * (d : ℝ) ^ 2) *
        ((1 + |t|) * Real.log (N : ℝ) / (N : ℝ)) := by
  obtain ⟨_, _, _, hdN, hN_pos, _, _, hlog_ge1⟩ := max_three_two_mul_sq_facts hd hN
  set C0 : ℝ := 24 * (d : ℝ) ^ 5 + 16640 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) +
    1048576 * Real.exp 5
  by_cases ht : |t| ≤ (N : ℝ) / (4 * (d : ℝ) ^ 2)
  · refine (norm_charFun_leastCollectedNormalizedLaw_sub_gamma_le_exp hd hN pick ht).trans ?_
    have hexp_le1 : Real.exp (-|t| / 64) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
    have h1 : |t| * Real.exp (-|t| / 64) * Real.log (N : ℝ) / (N : ℝ) ≤
        (1 + |t|) * Real.log (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t]) (by linarith)) hN_pos.le
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (d : ℝ)]) (by positivity))
  · push Not at ht
    have := isProbabilityMeasure_leastCollectedNormalizedLaw hdN pick
    have := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
    have hG_le1 : ‖Complex.Gamma (1 - Complex.I * (t : ℂ))‖ ≤ 1 := by
      rw [← charFun_gumbelMeasure_zero_one]; exact norm_charFun_le_one _
    have h1_le : 1 ≤ 4 * (d : ℝ) ^ 2 * ((1 + |t|) * Real.log (N : ℝ) / (N : ℝ)) := by
      have h1 : (N : ℝ) ≤ 4 * (d : ℝ) ^ 2 * |t| := by
        linarith [((div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ) ^ 2)).mp ht).le]
      rw [← mul_div_assoc, le_div_iff₀ hN_pos, one_mul, ← mul_assoc]
      exact h1.trans ((by nlinarith [sq_nonneg (d : ℝ)] :
        4 * (d : ℝ) ^ 2 * |t| ≤ 4 * (d : ℝ) ^ 2 * (1 + |t|)).trans
        (le_mul_of_one_le_right (by positivity) hlog_ge1))
    refine (norm_sub_le _ _).trans ?_
    have h2 : (2 : ℝ) ≤ (C0 + 8 * (d : ℝ) ^ 2) * ((1 + |t|) * Real.log (N : ℝ) / (N : ℝ)) :=
      (by linarith : (2 : ℝ) ≤ 8 * (d : ℝ) ^ 2 * ((1 + |t|) * Real.log (N : ℝ) / (N : ℝ))).trans
        (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C0 by positivity]) (by positivity))
    linarith [norm_charFun_le_one (μ := leastCollectedNormalizedLaw N d pick) t]

/-- **Pointwise characteristic-function convergence for Problem II (`\label{thm:gumbel}`)**:
for fixed `1 ≤ d` and every `t : ℝ`, the characteristic functions of the normalized Problem II
completion times converge to $\Gamma(1 - it)$. -/
theorem tendsto_charFun_leastCollectedNormalizedLaw {d : ℕ} (hd : 1 ≤ d)
    (pick : ∀ N : ℕ, (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] (t : ℝ) :
    Tendsto (fun N : ℕ ↦ MeasureTheory.charFun (leastCollectedNormalizedLaw N d (pick N)) t)
      atTop (𝓝 (Complex.Gamma (1 - Complex.I * (t : ℂ)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := (24 * (d : ℝ) ^ 5 + 16640 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) +
    1048576 * Real.exp 5 + 8 * (d : ℝ) ^ 2) * (1 + |t|)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [Function.comp_def, mul_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul C)
  filter_upwards [eventually_ge_atTop (max 3 (2 * d ^ 2))] with N hN
  exact (norm_charFun_leastCollectedNormalizedLaw_sub_gamma_le hd hN (pick N) t).trans_eq
    (by simp only [C]; ring)

/-- **Weak convergence for Problem II (`\label{thm:gumbel}`, `\label{L2}`)**: for fixed `1 ≤ d`
and any least-collected tie-breaking rule, the normalized Problem II laws converge weakly in
`ProbabilityMeasure ℝ` to `TauCeti.Probability.gumbelMeasure 0 1`. -/
theorem tendsto_probabilityMeasure_leastCollectedNormalizedLaw {d : ℕ} (hd : 1 ≤ d)
    (pick : ∀ N : ℕ, (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    Tendsto (fun k : ℕ ↦ @Measure.toProbabilityMeasure ℝ _
        (leastCollectedNormalizedLaw (k + d) d (pick (k + d)))
        (isProbabilityMeasure_leastCollectedNormalizedLaw
          (Nat.le_add_left d k) (pick (k + d))))
      atTop (𝓝 (@Measure.toProbabilityMeasure ℝ _ (TauCeti.Probability.gumbelMeasure 0 1)
        (TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0))) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simpa [Measure.toProbabilityMeasure, Function.comp_def, charFun_gumbelMeasure_zero_one] using
    (tendsto_charFun_leastCollectedNormalizedLaw hd pick t).comp (tendsto_add_atTop_nat d)

/-- **Convergence in distribution for Problem II (`\label{thm:gumbel}`, `\label{L2}`)**:
for fixed `1 ≤ d` and any standard Gumbel random variable `G`, the normalized Problem II completion
times converge in distribution to `G`. -/
theorem tendstoInDistribution_leastCollectedNormalized {d : ℕ} (hd : 1 ≤ d)
    (pick : ∀ N : ℕ, (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (TauCeti.Probability.gumbelMeasure 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) (ω : ℕ → Finset (Fin (k + d))) ↦
        ((leastCollectedTime (k + d) (pick (k + d)) ω : ℝ) -
            ((k + d : ℕ) : ℝ) / d * Real.log (k + d : ℕ) -
            ((k + d : ℕ) : ℝ) * cdConst d) /
          (((k + d : ℕ) : ℝ) / d))
      atTop G (fun k : ℕ ↦ drawProcessMeasure (k + d) d) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun k ↦ by fun_prop) hG.aemeasurable fun t ↦ ?_
  simpa [leastCollectedNormalizedLaw_def, hG.map_eq, Function.comp_def,
    charFun_gumbelMeasure_zero_one] using
    (tendsto_charFun_leastCollectedNormalizedLaw hd pick t).comp (tendsto_add_atTop_nat d)

/-- **Quantitative Kolmogorov rate for Problem II (`\label{rem:rate}`)**: for fixed `1 ≤ d`,
$$\sup_{x \in \mathbb{R}} \bigl|F_{\widetilde{T}_{N,1}}(x) - e^{-e^{-x}}\bigr|
  = O\Bigl(\frac{\log N}{N}\Bigr) \qquad (N \to \infty).$$ -/
theorem kolmogorov_dist_leastCollectedNormalizedLaw_isBigO {d : ℕ} (hd : 1 ≤ d)
    (pick : ∀ N : ℕ, (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    (fun N : ℕ ↦ ⨆ x : ℝ,
      |ProbabilityTheory.cdf (leastCollectedNormalizedLaw N d (pick N)) x -
        ProbabilityTheory.cdf (TauCeti.Probability.gumbelMeasure 0 1) x|) =O[atTop]
      fun N : ℕ ↦ Real.log N / (N : ℝ) := by
  set C0 : ℝ := 24 * (d : ℝ) ^ 5 + 16640 * (4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 5) +
    1048576 * Real.exp 5
  set CK : ℝ := 2 / Real.pi * (64 * C0) + 96 * (d : ℝ) ^ 2 / Real.pi
  rw [Asymptotics.isBigO_iff]; refine ⟨CK, ?_⟩
  filter_upwards [eventually_ge_atTop (max 3 (2 * d ^ 2))] with N hN
  obtain ⟨_, _, _, hdN, hN_pos, hd_pos, _, hlog_ge1⟩ := max_three_two_mul_sq_facts hd hN
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _),
    Real.norm_of_nonneg (div_nonneg (by linarith) hN_pos.le)]
  refine ciSup_le fun x ↦ ?_
  let μ := leastCollectedNormalizedLaw N d (pick N); let ν := TauCeti.Probability.gumbelMeasure 0 1
  have := isProbabilityMeasure_leastCollectedNormalizedLaw hdN (pick N)
  have := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  set T : ℝ := (N : ℝ) / (4 * (d : ℝ) ^ 2); have hT_pos : 0 < T := (by positivity)
  have hpoint : ∀ t ∈ Set.Ioc 0 T,
      ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ / t ≤
        (C0 * Real.log (N : ℝ) / (N : ℝ)) * Real.exp (-t / 64) := fun t ht ↦ by
    have hcf := norm_charFun_leastCollectedNormalizedLaw_sub_gamma_le_exp hd hN (pick N)
      (by rw [abs_of_pos ht.1]; exact ht.2)
    rw [abs_of_pos ht.1] at hcf; rw [charFun_gumbelMeasure_zero_one t]
    exact (div_le_div_of_nonneg_right hcf ht.1.le).trans_eq
      (by field_simp [ht.1.ne']; simp only [C0]; ring)
  have hint_ioc : IntegrableOn
      (fun t : ℝ ↦ ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ / t) (Set.Ioc 0 T) := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := C0 * Real.log (N : ℝ) / (N : ℝ))).mono'
      (((by fun_prop : Measurable fun t : ℝ ↦
        MeasureTheory.charFun μ t - MeasureTheory.charFun ν t).norm).div
        measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact (hpoint t ht).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [ht.1])))
  have hint_le : ∫ t in Set.Ioc 0 T,
      ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ / t ≤
      64 * (C0 * Real.log (N : ℝ) / (N : ℝ)) := by
    refine (integral_mono_of_nonneg
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ div_nonneg (norm_nonneg _) ht.1.le)
      (((by fun_prop : Continuous fun t : ℝ ↦
          (C0 * Real.log (N : ℝ) / (N : ℝ)) * Real.exp (-t / 64)).intervalIntegrable 0 T |>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp))
      (ae_restrict_of_forall_mem measurableSet_Ioc hpoint)).trans ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hT_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        (((hasDerivAt_neg u).div_const (64 : ℝ)).exp.const_mul (-64 : ℝ)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-y / 64)).intervalIntegrable 0 T)]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, sub_neg_eq_add]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-T / 64)])
      (by positivity)).trans_eq (mul_comm _ _)
  have htail_le : 24 * 1 / (Real.pi * T) ≤
      96 * (d : ℝ) ^ 2 / Real.pi * (Real.log (N : ℝ) / (N : ℝ)) := by
    rw [show 24 * 1 / (Real.pi * T) = 96 * (d : ℝ) ^ 2 / Real.pi * (1 / (N : ℝ)) by
      simp only [T]; field_simp [Real.pi_ne_zero, hN_pos.ne', hd_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ge1 hN_pos.le) (by positivity)
  refine (abs_cdf_sub_cdf_le_of_integrableOn_Ioc μ ν zero_le_one
    (fun u v ↦ by simpa [ν] using abs_cdf_gumbelMeasure_sub_le u v) hT_pos hint_ioc x).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hint_le (by positivity)) htail_le).trans_eq ?_)
  simp only [CK]; ring

end Papers.arxiv_2607_01463
