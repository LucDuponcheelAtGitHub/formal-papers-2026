module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2610_30382.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Appendix A: Three Probability Lemmas

This module formalizes Appendix A of Borga and Dubach, *The longest increasing subsequences of
Luce permutations and permutons* (`arXiv:2610.30382`):

* **Lemma A.1** (`sqrt_binomial_expectation_asymp`, `exists_const_sqrt_binomial_bounds`,
  `integral_sqrt_sum_indicators_asymp`): uniform two-sided order-of-magnitude equivalence
  $\mathbb{E}[\sqrt{N}] \asymp \min(np, \sqrt{np})$ for $N \sim \mathrm{Bin}(n, p)$.
* **Lemma A.2** (`expCouplingMeasure`, `expCouplingMajorant`, `expCouplingCondDensity`,
  `expCouplingCondDensitySnd`, `expCouplingR`, `lemma_exponential_coupling`): explicit
  almost-maximal coupling of $\mathrm{Exp}(\theta)$ and $\mathrm{Exp}(\theta')$ with controlled
  disagreement probability and conditional densities dominated by a $(\delta, \eta)$-dependent
  majorant.
* **Theorem A.3** (`dkw_inequality`): the Dvoretzky–Kiefer–Wolfowitz–Massart inequality.
* **Corollary A.4** (`dkw_uniform_order_statistics`, `dkw_uniform_order_statistics_pi`): uniform
  order-statistic deviation bound from the DKW inequality.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory unitInterval

/-! ### Section A.1: Expectation of the Square Root of a Binomial Random Variable -/

private noncomputable def binomW (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)

private lemma binomW_nonneg (n : ℕ) (p : unitInterval) (k : ℕ) : 0 ≤ binomW n p k :=
  binomial_nonneg

private lemma binomW_sum_eq_one (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, binomW n p k = 1 := by
  have h := add_pow (p : ℝ) (1 - (p : ℝ)) n
  rw [add_sub_cancel, one_pow, Nat.range_succ_eq_Iic] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [binomW]; ring

private lemma integral_sqrt_binomial_eq_sum (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) =
      ∑ k ∈ Finset.Iic n, binomW n p k * Real.sqrt (k : ℝ) := by
  rw [integral_binomial]
  exact Finset.sum_congr rfl fun k _ ↦ smul_eq_mul _ _

private lemma binomW_mean_eq (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, binomW n p k * (k : ℝ) = (n : ℝ) * (p : ℝ) := by
  have h := integral_of_hasLaw_binomial (HasLaw.id (μ := (binomial n p).map (Nat.cast : ℕ → ℝ)))
  rw [integral_map_cast_binomial] at h
  simp only [id_eq] at h
  have hsum : ∑ k ∈ Finset.Iic n, binomW n p k * (k : ℝ) =
      ∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) • (k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ (smul_eq_mul _ _).symm
  linarith

/-- Upper bound for Lemma A.1: $\mathbb{E}[\sqrt{N}] \le \min(np, \sqrt{np})$ for every
$n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem integral_sqrt_binomial_le (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) ≤
      min ((n : ℝ) * (p : ℝ)) (Real.sqrt ((n : ℝ) * (p : ℝ))) := by
  rw [le_min_iff, integral_sqrt_binomial_eq_sum]
  constructor
  · rw [← binomW_mean_eq n p]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (binomW_nonneg n p k)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iic n)
      (fun k ↦ Real.sqrt (binomW n p k)) (fun k ↦ Real.sqrt (binomW n p k) * Real.sqrt (k : ℝ))
    have hL : (∑ k ∈ Finset.Iic n,
        Real.sqrt (binomW n p k) * (Real.sqrt (binomW n p k) * Real.sqrt (k : ℝ))) =
        ∑ k ∈ Finset.Iic n, binomW n p k * Real.sqrt (k : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (binomW_nonneg n p k)]
    have hR1 : (∑ k ∈ Finset.Iic n, (Real.sqrt (binomW n p k)) ^ 2) = 1 :=
      (Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (binomW_nonneg n p k)).trans
        (binomW_sum_eq_one n p)
    have hR2 : (∑ k ∈ Finset.Iic n,
        (Real.sqrt (binomW n p k) * Real.sqrt (k : ℝ)) ^ 2) = (n : ℝ) * (p : ℝ) := by
      calc
        _ = ∑ k ∈ Finset.Iic n, binomW n p k * (k : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_pow, Real.sq_sqrt (binomW_nonneg n p k), Real.sq_sqrt (Nat.cast_nonneg k)]
        _ = (n : ℝ) * (p : ℝ) := binomW_mean_eq n p
    rw [hL, hR1, hR2, one_mul] at hcs
    have hnn : 0 ≤ ∑ k ∈ Finset.Iic n, binomW n p k * Real.sqrt (k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (binomW_nonneg n p k) (Real.sqrt_nonneg _)
    exact (Real.le_sqrt hnn (mul_nonneg (Nat.cast_nonneg n) p.2.1)).mpr hcs

private lemma four_thousand_le_exp_twelve : (4096 : ℝ) ≤ Real.exp 12 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (12 : ℕ) := pow_le_pow_left₀ zero_le_two he2 12
    _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
    _ = Real.exp 12 := by norm_num

/-- Explicit lower bound for Lemma A.1: for all $n \in \mathbb{N}$ and $p \in [0, 1]$,
$e^{-12} \min(np, \sqrt{np}) \le \mathbb{E}[\sqrt{N}]$. -/
theorem exp_neg_twelve_mul_min_le_integral_sqrt_binomial (n : ℕ) (p : unitInterval) :
    Real.exp (-12) * min ((n : ℝ) * (p : ℝ)) (Real.sqrt ((n : ℝ) * (p : ℝ))) ≤
      ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  by_cases hn3 : n ≤ 3
  · rw [integral_sqrt_binomial_eq_sum]
    have hinv : Real.exp (-12) ≤ (Real.sqrt 3)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
        ((Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 3 ≤ 4096).trans
          four_thousand_le_exp_twelve)
    have hlow : (Real.sqrt 3)⁻¹ * ((n : ℝ) * (p : ℝ)) ≤
        ∑ k ∈ Finset.Iic n, binomW n p k * Real.sqrt (k : ℝ) := by
      rw [← binomW_mean_eq n p, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_Iic.mp hk).trans hn3
      have hsq : (Real.sqrt 3)⁻¹ * (k : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsq' : (k : ℝ) ^ 2 ≤ (Real.sqrt 3 * Real.sqrt (k : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg k)]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      calc
        (Real.sqrt 3)⁻¹ * (binomW n p k * (k : ℝ)) = binomW n p k * ((Real.sqrt 3)⁻¹ * (k : ℝ)) :=
          by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (binomW_nonneg n p k)
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlow)
  · have hn4 : 4 ≤ n := by omega
    by_cases hnp : (n : ℝ) * (p : ℝ) ≤ 3
    · rw [integral_sqrt_binomial_eq_sum]
      have hsingle := Finset.single_le_sum (f := fun k ↦ binomW n p k * Real.sqrt (k : ℝ))
        (fun k _ ↦ mul_nonneg (binomW_nonneg n p k) (Real.sqrt_nonneg _))
        (Finset.mem_Iic.mpr (by omega : 1 ≤ n))
      simp only [binomW, Nat.choose_one_right, pow_one, Nat.cast_one, Real.sqrt_one, mul_one]
        at hsingle
      have hp34 : (p : ℝ) ≤ 3 / 4 := by
        have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        nlinarith
      have h1mp_pos : 0 < 1 - (p : ℝ) := by linarith
      have hexp_inv : (1 - (p : ℝ))⁻¹ ≤ Real.exp (4 * (p : ℝ)) := by
        have hstep : (1 - (p : ℝ))⁻¹ ≤ 1 + 4 * (p : ℝ) := by
          rw [inv_le_iff_one_le_mul₀ h1mp_pos]; nlinarith
        exact hstep.trans (by linarith [Real.add_one_le_exp (4 * (p : ℝ))])
      have hexp_le : Real.exp (-4 * (p : ℝ)) ≤ 1 - (p : ℝ) := by
        rw [show -4 * (p : ℝ) = -(4 * (p : ℝ)) by ring, Real.exp_neg]
        exact (inv_le_comm₀ h1mp_pos (Real.exp_pos _)).mp hexp_inv
      have hpow : Real.exp (-12) ≤ (1 - (p : ℝ)) ^ (n - 1) := by
        calc
          Real.exp (-12) ≤ Real.exp ((n : ℝ) * (-4 * (p : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-4 * (p : ℝ))) ^ n := Real.exp_nat_mul (-4 * (p : ℝ)) n
          _ ≤ (1 - (p : ℝ)) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n
          _ ≤ (1 - (p : ℝ)) ^ (n - 1) :=
            pow_le_pow_of_le_one h1mp_pos.le (by linarith) (Nat.sub_le n 1)
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans
          (by rw [mul_comm]; exact hsingle))
    · push Not at hnp
      set μ : ℝ := (n : ℝ) * (p : ℝ)
      have hμ_pos : 0 < μ := by linarith
      have hvar_sum : ∑ k ∈ Finset.Iic n, binomW n p k * ((k : ℝ) - μ) ^ 2 =
          (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) := by
        have hv := TauCeti.Probability.variance_id_map_cast_binomial n p
        rw [variance_eq_integral aemeasurable_id, integral_map_cast_binomial] at hv
        simp only [id_eq] at hv
        have hme : ∫ x : ℝ, x ∂((binomial n p).map (Nat.cast : ℕ → ℝ)) = μ := by
          have h := integral_of_hasLaw_binomial
            (HasLaw.id (μ := (binomial n p).map (Nat.cast : ℕ → ℝ)))
          simp only [id_eq] at h
          linarith
        rw [hme] at hv
        rw [← hv]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [binomW, smul_eq_mul]
      let S : Finset ℕ := (Finset.Iic n).filter fun k ↦ μ - Real.sqrt (2 * μ) ≤ (k : ℝ)
      let Sc : Finset ℕ := (Finset.Iic n).filter fun k ↦ ¬ (μ - Real.sqrt (2 * μ) ≤ (k : ℝ))
      have hmarkov : (2 * μ) * ∑ k ∈ Sc, binomW n p k ≤ (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) := by
        rw [← hvar_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ ↦ mul_nonneg (binomW_nonneg n p k) (sq_nonneg _)))
        have hk' : (k : ℝ) < μ - Real.sqrt (2 * μ) := not_le.mp (Finset.mem_filter.mp hk).2
        have hsq : 2 * μ ≤ ((k : ℝ) - μ) ^ 2 := by
          calc
            2 * μ = (Real.sqrt (2 * μ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ (μ - (k : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
            _ = ((k : ℝ) - μ) ^ 2 := by ring
        rw [mul_comm (2 * μ)]
        exact mul_le_mul_of_nonneg_left hsq (binomW_nonneg n p k)
      have hbad_le : ∑ k ∈ Sc, binomW n p k ≤ 1 / 2 := by
        have hvp : (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) ≤ μ := by
          have : (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) = μ * (1 - (p : ℝ)) := by ring
          rw [this]; nlinarith
        nlinarith
      have hgood_ge : (1 / 2 : ℝ) ≤ ∑ k ∈ S, binomW n p k := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Iic n)
          (fun k ↦ μ - Real.sqrt (2 * μ) ≤ (k : ℝ)) (binomW n p)
        rw [binomW_sum_eq_one n p] at hsplit; linarith
      have hshift : (1 - Real.sqrt (2 / 3)) * μ ≤ μ - Real.sqrt (2 * μ) := by
        have hrat : Real.sqrt (2 * μ) ≤ Real.sqrt (2 / 3) * μ := by
          have hsq : (Real.sqrt (2 * μ)) ^ 2 ≤ (Real.sqrt (2 / 3) * μ) ^ 2 := by
            rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hμ_pos.le)
        linarith
      have hcut_nn : 0 ≤ 1 - Real.sqrt (2 / 3) := by
        have : Real.sqrt (2 / 3 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        linarith
      have hconst : Real.exp (-12) ≤ (1 / 2 : ℝ) * Real.sqrt (1 - Real.sqrt (2 / 3)) := by
        have h1 : Real.sqrt (2 / 3 : ℝ) ≤ 5 / 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have h2 : (1 / 3 : ℝ) ≤ Real.sqrt (1 - Real.sqrt (2 / 3)) :=
          (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        have h3 : Real.exp (-12) ≤ 1 / 4096 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) four_thousand_le_exp_twelve
        linarith
      rw [integral_sqrt_binomial_eq_sum]
      calc
        Real.exp (-12) * min μ (Real.sqrt μ) ≤ Real.exp (-12) * Real.sqrt μ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ ≤ ((1 / 2 : ℝ) * Real.sqrt (1 - Real.sqrt (2 / 3))) * Real.sqrt μ :=
          mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
        _ = Real.sqrt ((1 - Real.sqrt (2 / 3)) * μ) * (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul hcut_nn]; ring
        _ ≤ Real.sqrt ((1 - Real.sqrt (2 / 3)) * μ) * ∑ k ∈ S, binomW n p k :=
          mul_le_mul_of_nonneg_left hgood_ge (Real.sqrt_nonneg _)
        _ = ∑ k ∈ S, binomW n p k * Real.sqrt ((1 - Real.sqrt (2 / 3)) * μ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ k ∈ S, binomW n p k * Real.sqrt (k : ℝ) := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hshift.trans (Finset.mem_filter.mp hk).2)) (binomW_nonneg n p k)
        _ ≤ ∑ k ∈ Finset.Iic n, binomW n p k * Real.sqrt (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ ↦ mul_nonneg (binomW_nonneg n p k) (Real.sqrt_nonneg _))

/-- **Lemma A.1 (`lem: sqrt of binomial`) — explicit universal constants**: there exist universal
constants $c_1, c_2 > 0$ such that for all $n \in \mathbb{N}$ and $p \in [0, 1]$,
$c_1 \min(np, \sqrt{np}) \le \mathbb{E}[\sqrt{N}] \le c_2 \min(np, \sqrt{np})$ for
$N \sim \mathrm{Bin}(n, p)$. -/
theorem exists_const_sqrt_binomial_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ) (p : unitInterval),
      c₁ * min ((n : ℝ) * (p : ℝ)) (Real.sqrt ((n : ℝ) * (p : ℝ))) ≤
        ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) ∧
      ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) ≤
        c₂ * min ((n : ℝ) * (p : ℝ)) (Real.sqrt ((n : ℝ) * (p : ℝ))) :=
  ⟨Real.exp (-12), 1, Real.exp_pos _, zero_lt_one, fun n p ↦
    ⟨exp_neg_twelve_mul_min_le_integral_sqrt_binomial n p,
      by rw [one_mul]; exact integral_sqrt_binomial_le n p⟩⟩

/-- **Lemma A.1 (`lem: sqrt of binomial`)**: uniformly over $n \ge 1$ and $p \in [0, 1]$,
$\mathbb{E}[\sqrt{N}] \asymp \min(np, \sqrt{np})$ for $N \sim \mathrm{Bin}(n, p)$. -/
theorem sqrt_binomial_expectation_asymp :
    AsympEq
      (fun np : {n : ℕ // 1 ≤ n} × unitInterval ↦
        ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial np.1.1 np.2))
      (fun np : {n : ℕ // 1 ≤ n} × unitInterval ↦
        min ((np.1.1 : ℝ) * (np.2 : ℝ)) (Real.sqrt ((np.1.1 : ℝ) * (np.2 : ℝ)))) := by
  rw [asympEq_def]
  refine ⟨Real.exp 12, Real.exp_pos 12, fun ⟨⟨n, _⟩, p⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← Real.exp_neg]; exact exp_neg_twelve_mul_min_le_integral_sqrt_binomial n p
  · exact (integral_sqrt_binomial_le n p).trans
      (le_mul_of_one_le_left (le_min (mul_nonneg (Nat.cast_nonneg n) p.2.1) (Real.sqrt_nonneg _))
        (Real.one_le_exp (by norm_num)))

private lemma hasLaw_indicator_bernoulli {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : Measurable X)
    {A : Set α} (hA : MeasurableSet A) (p : unitInterval)
    (hp : P.real {ω | X ω ∈ A} = (p : ℝ)) :
    HasLaw (fun ω ↦ by classical exact if X ω ∈ A then (1 : ℕ) else 0)
      (bernoulliMeasure (1 : ℕ) 0 p) P := by
  classical
  have hmeas : Measurable (fun ω ↦ if X ω ∈ A then (1 : ℕ) else 0) :=
    Measurable.ite (hX hA) measurable_const measurable_const
  refine ⟨hmeas.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton k)]
  have hAp : P (X ⁻¹' A) = (unitInterval.toNNReal p : ℝ≥0∞) := by
    have h1 : P (X ⁻¹' A) = ENNReal.ofReal (p : ℝ) := by
      rw [← hp, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]; rfl
    rw [h1, ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
  have hcompl : P (X ⁻¹' A)ᶜ = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub (hX hA), hAp]
    have hsum : (unitInterval.toNNReal p : ℝ≥0∞) +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add]
      have : unitInterval.toNNReal p + unitInterval.toNNReal (unitInterval.symm p) = 1 := by
        ext; simp [unitInterval.symm]
      rw [this, ENNReal.coe_one]
    exact ENNReal.sub_eq_of_eq_add ENNReal.coe_ne_top (by rw [add_comm]; exact hsum.symm)
  match k with
  | 0 =>
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) (by simp)]
    have hpre : (fun ω ↦ if X ω ∈ A then (1 : ℕ) else 0) ⁻¹' {0} = (X ⁻¹' A)ᶜ := by
      ext ω; by_cases h : X ω ∈ A <;> simp [h]
    rw [hpre, hcompl]
  | 1 =>
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) (by simp) (by simp)]
    have hpre : (fun ω ↦ if X ω ∈ A then (1 : ℕ) else 0) ⁻¹' {1} = X ⁻¹' A := by
      ext ω; by_cases h : X ω ∈ A <;> simp [h]
    rw [hpre, hAp]
  | k + 2 =>
    rw [bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
      (by simp) (by simp)]
    have hpre : (fun ω ↦ if X ω ∈ A then (1 : ℕ) else 0) ⁻¹' {k + 2} = ∅ := by
      ext ω; by_cases h : X ω ∈ A <;> simp [h]
    rw [hpre, measure_empty]

/-- **Lemma A.1 for sums of i.i.d. indicators**: for any $n$ i.i.d. measurable random variables
$X_0, \dots, X_{n-1}$ and measurable event $A$ with $\mathbb{P}(X_i \in A) = p$, the sum of
indicators $N = \sum_{i=0}^{n-1} \mathbf{1}_{X_i \in A}$ has law $\mathrm{Bin}(n, p)$ and
satisfies $e^{-12} \min(np, \sqrt{np}) \le \mathbb{E}[\sqrt{N}] \le \min(np, \sqrt{np})$. -/
theorem integral_sqrt_sum_indicators_asymp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    {A : Set α} (hA : MeasurableSet A) (p : unitInterval)
    (hp : ∀ i, P.real {ω | X i ω ∈ A} = (p : ℝ)) :
    Real.exp (-12) * min ((n : ℝ) * (p : ℝ)) (Real.sqrt ((n : ℝ) * (p : ℝ))) ≤
      (∫ ω, Real.sqrt (((∑ i : Fin n, by classical exact if X i ω ∈ A then (1 : ℕ) else 0 : ℕ) :
        ℝ)) ∂P) ∧
    (∫ ω, Real.sqrt (((∑ i : Fin n, by classical exact if X i ω ∈ A then (1 : ℕ) else 0 : ℕ) :
        ℝ)) ∂P) ≤
      min ((n : ℝ) * (p : ℝ)) (Real.sqrt ((n : ℝ) * (p : ℝ))) := by
  classical
  let Y : Fin n → Ω → ℕ := fun i ω ↦ if X i ω ∈ A then (1 : ℕ) else 0
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun _ a ↦ if a ∈ A then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.ite hA measurable_const measurable_const)
  have hsumLaw : HasLaw (fun ω ↦ ∑ i : Fin n, Y i ω) (binomial n p) P := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindepY
      (fun i ↦ hasLaw_indicator_bernoulli (hX i) hA p (hp i))
  have hint : ∫ ω, Real.sqrt ((∑ i : Fin n, Y i ω : ℕ) : ℝ) ∂P =
      ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) := by
    rw [← hsumLaw.map_eq, integral_map hsumLaw.aemeasurable
      (Measurable.of_discrete (f := fun k : ℕ ↦ Real.sqrt (k : ℝ))).aestronglyMeasurable]
  rw [hint]
  exact ⟨exp_neg_twelve_mul_min_le_integral_sqrt_binomial n p, integral_sqrt_binomial_le n p⟩

/-! ### Section A.2: Exponential Coupling Lemma -/

private noncomputable def expDens (θ x : ℝ) : ℝ :=
  if 0 ≤ x then θ * Real.exp (-θ * x) else 0

private noncomputable def expCut (θ δ x : ℝ) : ℝ :=
  max 0 (expDens θ x - 2 * δ)

private lemma measurable_expDens (θ : ℝ) : Measurable (expDens θ) :=
  Measurable.ite measurableSet_Ici
    (measurable_const.mul (measurable_const.mul measurable_id).exp) measurable_const

private lemma measurable_expCut (θ δ : ℝ) : Measurable (expCut θ δ) :=
  measurable_const.max ((measurable_expDens θ).sub measurable_const)

private lemma abs_exp_density_sub_le {θ θ' x : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (hx : 0 ≤ x) :
    |θ * Real.exp (-θ * x) - θ' * Real.exp (-θ' * x)| ≤ |θ - θ'| := by
  let F : ℝ → ℝ := fun r ↦ r * Real.exp (-r * x)
  have hderiv : ∀ r ∈ Set.Icc (min θ θ') (max θ θ'),
      HasDerivAt F ((1 - r * x) * Real.exp (-r * x)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s * x) (-x) r := by
      simpa using ((hasDerivAt_id r).neg).mul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x)) (Real.exp (-r * x) * (-x)) r := h1.exp
    have hmul : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s * x))
        (1 * Real.exp (-r * x) + r * (Real.exp (-r * x) * (-x))) r :=
      (hasDerivAt_id r).mul h2
    have heq : 1 * Real.exp (-r * x) + r * (Real.exp (-r * x) * (-x)) =
        (1 - r * x) * Real.exp (-r * x) := by ring
    exact heq ▸ hmul
  have hbound : ∀ r ∈ Set.Icc (min θ θ') (max θ θ'),
      ‖(1 - r * x) * Real.exp (-r * x)‖ ≤ (1 : ℝ) := fun r hr ↦ by
    have hr_pos : 0 < r := (lt_min hθ hθ').trans_le hr.1
    have hu : 0 ≤ r * x := mul_nonneg hr_pos.le hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases h1 : r * x ≤ 1
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [Real.exp_pos (-r * x), Real.exp_le_one_iff.mpr (by linarith : -r * x ≤ 0)]
    · rw [abs_of_neg (by linarith)]
      have hru : r * x ≤ Real.exp (r * x) := by linarith [Real.add_one_le_exp (r * x)]
      have hprod : r * x * Real.exp (-r * x) ≤ 1 := by
        rw [show -r * x = -(r * x) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr hru
      linarith [Real.exp_pos (-r * x)]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (min θ θ') (max θ θ'))
    (f := F) (f' := fun r ↦ (1 - r * x) * Real.exp (-r * x)) (C := 1)
    (fun r hr ↦ (hderiv r hr).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
    (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa [F, Real.norm_eq_abs] using hmv

private lemma lintegral_ofReal_exp_neg_Ioi {c a : ℝ} (hc : 0 < c) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (Real.exp (-c * x)) =
      ENNReal.ofReal (c⁻¹ * Real.exp (-c * a)) := by
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) (Real.exp (-c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    convert (h1.exp.const_mul c⁻¹).neg using 1
    field_simp [hc.ne']
  have htend : Tendsto (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul c⁻¹).neg
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (exp_neg_integrableOn_Ioi a hc) htend
  rw [← ofReal_integral_eq_lintegral_ofReal (exp_neg_integrableOn_Ioi a hc)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  congr 1; linarith

private lemma prod_diag_eq_zero {μ ν : Measure ℝ} [SFinite ν]
    [NullSingletonClass ν] :
    (μ.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have hzero : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hpre, measure_singleton]
  simp_rw [hzero, lintegral_zero]

/-- Auxiliary parameter $\delta_\theta = \frac{2\delta}{\theta}(1 + \log\frac{\theta}{2\delta})$
from Lemma A.2. -/
noncomputable def expCouplingDelta (θ δ : ℝ) : ℝ :=
  (2 * δ / θ) * (1 + Real.log (θ / (2 * δ)))

/-- Auxiliary constant $R = \frac{1}{\eta} \frac{1 - \log(2\delta)}{1 - \log(2\delta) + \log\eta}$
from Lemma A.2. -/
noncomputable def expCouplingR (δ η : ℝ) : ℝ :=
  (1 / η) * ((1 - Real.log (2 * δ)) / (1 - Real.log (2 * δ) + Real.log η))

lemma expCouplingR_def (δ η : ℝ) :
    expCouplingR δ η = (1 / η) * ((1 - Real.log (2 * δ)) / (1 - Real.log (2 * δ) + Real.log η)) :=
  by rfl

/-- Explicit almost-maximal coupling measure on $\mathbb{R} \times \mathbb{R}$ between
$\mathrm{Exp}(\theta)$ and $\mathrm{Exp}(\theta')$ constructed in the proof of Lemma A.2. -/
noncomputable def expCouplingMeasure (θ θ' δ : ℝ) : Measure (ℝ × ℝ) :=
  let f₁ : ℝ → ℝ := fun x ↦ if 0 ≤ x then θ * Real.exp (-θ * x) else 0
  let f₂ : ℝ → ℝ := fun x ↦ if 0 ≤ x then θ' * Real.exp (-θ' * x) else 0
  let h : ℝ → ℝ := fun x ↦ max 0 (f₁ x - 2 * δ)
  let δθ : ℝ := expCouplingDelta θ δ
  ((volume.withDensity (fun x ↦ ENNReal.ofReal (h x))).map (fun x ↦ (x, x))) +
    ENNReal.ofReal (δθ⁻¹) •
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x - h x))).prod
        (volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x - h x))))

lemma expCouplingMeasure_def (θ θ' δ : ℝ) :
    expCouplingMeasure θ θ' δ =
      ((volume.withDensity fun x ↦
          ENNReal.ofReal (max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ))).map
        (fun x ↦ (x, x))) +
      ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
        ((volume.withDensity fun x ↦ ENNReal.ofReal
            ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) -
              max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ))).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal
            ((if 0 ≤ x then θ' * Real.exp (-θ' * x) else 0) -
              max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ)))) := by rfl

/-- Normalized probability density $g = \tilde g / \varepsilon$ depending only on $(\delta, \eta)$
that dominates the conditional densities in Lemma A.2. -/
noncomputable def expCouplingMajorant (δ η : ℝ) (x : ℝ) : ℝ :=
  let ξ : ℝ := (1 / η) * Real.log (1 / (2 * δ))
  let ε : ℝ := (2 * δ / η) * (1 + Real.log (1 / (2 * δ)))
  let gtilde : ℝ := if x < 0 then 0 else if x < ξ then 2 * δ else Real.exp (-η * x)
  ε⁻¹ * gtilde

/-- Conditional density $r_\theta = (f_1 - h) / \delta_\theta$ of the first coordinate given
$\{E \ne T\}$ in Lemma A.2. -/
noncomputable def expCouplingCondDensity (θ δ : ℝ) (x : ℝ) : ℝ :=
  let f₁ : ℝ := if 0 ≤ x then θ * Real.exp (-θ * x) else 0
  let h : ℝ := max 0 (f₁ - 2 * δ)
  (f₁ - h) / expCouplingDelta θ δ

lemma expCouplingCondDensity_def (θ δ x : ℝ) :
    expCouplingCondDensity θ δ x =
      ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) -
        max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ)) /
      expCouplingDelta θ δ := by rfl

/-- Conditional density $(f_2 - h) / \delta_\theta$ of the second coordinate given $\{E \ne T\}$
in Lemma A.2. -/
noncomputable def expCouplingCondDensitySnd (θ θ' δ : ℝ) (x : ℝ) : ℝ :=
  let f₁ : ℝ := if 0 ≤ x then θ * Real.exp (-θ * x) else 0
  let f₂ : ℝ := if 0 ≤ x then θ' * Real.exp (-θ' * x) else 0
  let h : ℝ := max 0 (f₁ - 2 * δ)
  (f₂ - h) / expCouplingDelta θ δ

lemma expCouplingCondDensitySnd_def (θ θ' δ x : ℝ) :
    expCouplingCondDensitySnd θ θ' δ x =
      ((if 0 ≤ x then θ' * Real.exp (-θ' * x) else 0) -
        max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ)) /
      expCouplingDelta θ δ := by rfl

private lemma expCouplingDelta_pos {θ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < θ) :
    0 < expCouplingDelta θ δ := by
  have hθ : 0 < θ := by linarith
  have hlog : 0 < Real.log (θ / (2 * δ)) := Real.log_pos ((one_lt_div (by positivity)).mpr h2δ)
  unfold expCouplingDelta; positivity

private lemma expCouplingDelta_lt_one {θ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < θ) :
    expCouplingDelta θ δ < 1 := by
  have hθ : 0 < θ := by linarith
  have hratio : 1 < θ / (2 * δ) := (one_lt_div (by positivity)).mpr h2δ
  have hlog : Real.log (θ / (2 * δ)) < θ / (2 * δ) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) hratio.ne'
  unfold expCouplingDelta
  have hmul : (2 * δ / θ) * (1 + Real.log (θ / (2 * δ))) < (2 * δ / θ) * (θ / (2 * δ)) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hcancel : (2 * δ / θ) * (θ / (2 * δ)) = 1 := by field_simp [hθ.ne', hδ.ne']
  linarith

private lemma expDens_eq_pdf (θ : ℝ) :
    (fun x : ℝ ↦ ENNReal.ofReal (expDens θ x)) = exponentialPDF θ := by
  funext x; rw [exponentialPDF_eq, expDens]; congr 1; split_ifs <;> simp [neg_mul]

private lemma expCut_nonneg (θ δ x : ℝ) : 0 ≤ expCut θ δ x := le_max_left _ _

private lemma expDens_sub_expCut_nonneg {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ expDens θ x - expCut θ δ x := by
  unfold expCut expDens
  split_ifs with hx
  · rcases le_total (θ * Real.exp (-θ * x) - 2 * δ) 0 with h | h
    · rw [max_eq_left h, sub_zero]; positivity
    · rw [max_eq_right h]; linarith
  · rw [max_eq_left (by linarith : (0 : ℝ) - 2 * δ ≤ 0)]; norm_num

private lemma expDens_snd_sub_expCut_nonneg {θ θ' δ : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ')
    (hδ : 0 < δ) (hdiff : |θ - θ'| ≤ δ) (x : ℝ) :
    0 ≤ expDens θ' x - expCut θ δ x := by
  unfold expCut expDens
  split_ifs with hx
  · have habs := (abs_exp_density_sub_le hθ hθ' hx).trans hdiff
    rcases le_total (θ * Real.exp (-θ * x) - 2 * δ) 0 with h | h
    · rw [max_eq_left h, sub_zero]; positivity
    · rw [max_eq_right h]; linarith [(abs_le.mp habs).2]
  · rw [max_eq_left (by linarith : (0 : ℝ) - 2 * δ ≤ 0)]; norm_num

private lemma lintegral_split_three {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, F x = (∫⁻ x in Iio (0 : ℝ), F x) + (∫⁻ x in Icc 0 a, F x) +
      (∫⁻ x in Ioi a, F x) := by
  have huniv : (Set.univ : Set ℝ) = Iio 0 ∪ (Icc 0 a ∪ Ioi a) := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge x 0 with h | h
    · exact Or.inl h
    · rcases le_or_gt x a with h1 | h1
      · exact Or.inr (Or.inl ⟨h, h1⟩)
      · exact Or.inr (Or.inr h1)
  have hd1 : Disjoint (Iio (0 : ℝ)) (Icc 0 a ∪ Ioi a) :=
    Set.disjoint_left.mpr fun x hx h2 ↦ by
      simp only [mem_Iio, mem_union, mem_Icc, mem_Ioi] at hx h2
      rcases h2 with ⟨h2, _⟩ | h2 <;> linarith
  have hd2 : Disjoint (Icc 0 a) (Ioi a) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [mem_Icc, mem_Ioi] at h1 h2; linarith
  rw [← setLIntegral_univ, huniv, lintegral_union (measurableSet_Icc.union measurableSet_Ioi) hd1,
    lintegral_union measurableSet_Ioi hd2, add_assoc]

private lemma expCoupling_lintegral_f1_sub_h {θ δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < θ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (expDens θ x - expCut θ δ x) =
      ENNReal.ofReal (expCouplingDelta θ δ) := by
  have hθ : 0 < θ := by linarith
  let xθ : ℝ := θ⁻¹ * Real.log (θ / (2 * δ))
  have hxθ_pos : 0 < xθ :=
    mul_pos (inv_pos.mpr hθ) (Real.log_pos ((one_lt_div (by positivity)).mpr h2δ))
  have htx : θ * xθ = Real.log (θ / (2 * δ)) := by dsimp only [xθ]; field_simp [hθ.ne']
  rw [lintegral_split_three hxθ_pos.le]
  have hIio : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (expDens θ x - expCut θ δ x) = 0 :=
    setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ by
      have hx' : ¬ (0 ≤ x) := not_le.mpr (mem_Iio.mp hx)
      simp [expDens, expCut, hx']
  have hIcc : ∫⁻ x in Icc 0 xθ, ENNReal.ofReal (expDens θ x - expCut θ δ x) =
      ENNReal.ofReal (2 * δ * xθ) := by
    have hcongr : ∀ x ∈ Icc 0 xθ,
        ENNReal.ofReal (expDens θ x - expCut θ δ x) = ENNReal.ofReal (2 * δ) := fun x hx ↦ by
      have hge : 2 * δ ≤ θ * Real.exp (-θ * x) := by
        have h1 : -Real.log (θ / (2 * δ)) ≤ -θ * x := by
          have : θ * x ≤ θ * xθ := mul_le_mul_of_nonneg_left hx.2 hθ.le
          linarith
        have h2 : 2 * δ / θ ≤ Real.exp (-θ * x) := by
          rw [← inv_div (θ) (2 * δ), ← Real.exp_log (div_pos hθ (by positivity)), ← Real.exp_neg]
          exact Real.exp_le_exp.mpr h1
        calc
          2 * δ = θ * (2 * δ / θ) := by field_simp [hθ.ne']
          _ ≤ θ * Real.exp (-θ * x) := mul_le_mul_of_nonneg_left h2 hθ.le
      have hsub : expDens θ x - expCut θ δ x = 2 * δ := by
        simp only [expDens, expCut, hx.1, ↓reduceIte, max_eq_right (sub_nonneg.mpr hge)]; ring
      rw [hsub]
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_const, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hIoi : ∫⁻ x in Ioi xθ, ENNReal.ofReal (expDens θ x - expCut θ δ x) =
      ENNReal.ofReal (2 * δ / θ) := by
    have hcongr : ∀ x ∈ Ioi xθ,
        ENNReal.ofReal (expDens θ x - expCut θ δ x) =
          ENNReal.ofReal θ * ENNReal.ofReal (Real.exp (-θ * x)) := fun x hx ↦ by
      have hx0 : 0 ≤ x := hxθ_pos.le.trans (le_of_lt (mem_Ioi.mp hx))
      have hle : θ * Real.exp (-θ * x) ≤ 2 * δ := by
        have h1 : -θ * x ≤ -Real.log (θ / (2 * δ)) := by
          have : θ * xθ ≤ θ * x := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hθ.le
          linarith
        have h2 : Real.exp (-θ * x) ≤ 2 * δ / θ := by
          rw [← inv_div θ (2 * δ), ← Real.exp_log (div_pos hθ (by positivity)), ← Real.exp_neg]
          exact Real.exp_le_exp.mpr h1
        calc
          θ * Real.exp (-θ * x) ≤ θ * (2 * δ / θ) := mul_le_mul_of_nonneg_left h2 hθ.le
          _ = 2 * δ := by field_simp [hθ.ne']
      simp only [expDens, expCut, hx0, ↓reduceIte, max_eq_left (sub_nonpos.mpr hle), sub_zero]
      rw [ENNReal.ofReal_mul hθ.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ (by fun_prop),
      lintegral_ofReal_exp_neg_Ioi hθ, ← ENNReal.ofReal_mul hθ.le]
    congr 1
    have hexp : Real.exp (-θ * xθ) = 2 * δ / θ := by
      rw [show -θ * xθ = -Real.log (θ / (2 * δ)) by linarith, Real.exp_neg,
        Real.exp_log (div_pos hθ (by positivity)), inv_div]
    rw [hexp]; field_simp [hθ.ne']
  rw [hIio, zero_add, hIcc, hIoi, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; dsimp only [expCouplingDelta, xθ]; field_simp [hθ.ne']; ring

private lemma expCoupling_lintegrals {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    (0 < expCouplingDelta θ δ ∧ expCouplingDelta θ δ < 1) ∧
    (∫⁻ x : ℝ, ENNReal.ofReal (expCut θ δ x) = ENNReal.ofReal (1 - expCouplingDelta θ δ)) ∧
    (∫⁻ x : ℝ, ENNReal.ofReal (expDens θ x - expCut θ δ x) =
      ENNReal.ofReal (expCouplingDelta θ δ)) ∧
    (∫⁻ x : ℝ, ENNReal.ofReal (expDens θ' x - expCut θ δ x) =
      ENNReal.ofReal (expCouplingDelta θ δ)) ∧
    IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)) ∧
    IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x)) := by
  have hθ_pos : 0 < θ := hη.1.trans_le hθ.1
  have hθ'_pos : 0 < θ' := hη.1.trans_le hθ'.1
  have h2δ : 2 * δ < θ := by linarith [hδ.2, hθ.1]
  have hpos := expCouplingDelta_pos hδ.1 h2δ
  have hlt1 := expCouplingDelta_lt_one hδ.1 h2δ
  have h1 := expCoupling_lintegral_f1_sub_h hδ.1 h2δ
  have hsum1 : ENNReal.ofReal (1 - expCouplingDelta θ δ) +
      ENNReal.ofReal (expCouplingDelta θ δ) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hpos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hh : ∫⁻ x : ℝ, ENNReal.ofReal (expCut θ δ x) =
      ENNReal.ofReal (1 - expCouplingDelta θ δ) := by
    have hadd : (∫⁻ x, ENNReal.ofReal (expCut θ δ x)) +
        (∫⁻ x, ENNReal.ofReal (expDens θ x - expCut θ δ x)) = 1 := by
      rw [← lintegral_add_left (measurable_expCut θ δ).ennreal_ofReal]
      have hpt : ∀ x, ENNReal.ofReal (expCut θ δ x) + ENNReal.ofReal (expDens θ x - expCut θ δ x) =
          exponentialPDF θ x := fun x ↦ by
        rw [← ENNReal.ofReal_add (expCut_nonneg θ δ x)
          (expDens_sub_expCut_nonneg hθ_pos hδ.1 x), add_sub_cancel, ← expDens_eq_pdf θ]
      simp_rw [hpt]; exact lintegral_exponentialPDF_eq_one hθ_pos
    rw [h1] at hadd
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans hsum1.symm)
  have h2 : ∫⁻ x : ℝ, ENNReal.ofReal (expDens θ' x - expCut θ δ x) =
      ENNReal.ofReal (expCouplingDelta θ δ) := by
    have hadd : (∫⁻ x, ENNReal.ofReal (expCut θ δ x)) +
        (∫⁻ x, ENNReal.ofReal (expDens θ' x - expCut θ δ x)) = 1 := by
      rw [← lintegral_add_left (measurable_expCut θ δ).ennreal_ofReal]
      have hpt : ∀ x, ENNReal.ofReal (expCut θ δ x) + ENNReal.ofReal (expDens θ' x - expCut θ δ x) =
          exponentialPDF θ' x := fun x ↦ by
        rw [← ENNReal.ofReal_add (expCut_nonneg θ δ x)
          (expDens_snd_sub_expCut_nonneg hθ_pos hθ'_pos hδ.1 hdiff x),
          add_sub_cancel, ← expDens_eq_pdf θ']
      simp_rw [hpt]; exact lintegral_exponentialPDF_eq_one hθ'_pos
    rw [hh] at hadd
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans hsum1.symm)
  refine ⟨⟨hpos, hlt1⟩, hh, h1, h2, ⟨?_⟩, ⟨?_⟩⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
    exact ENNReal.ofReal_lt_top
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h2]
    exact ENNReal.ofReal_lt_top

/-- `expCouplingMeasure θ θ' δ` is a probability measure under the hypotheses of Lemma A.2. -/
theorem isProbabilityMeasure_expCouplingMeasure {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    IsProbabilityMeasure (expCouplingMeasure θ θ' δ) := by
  obtain ⟨⟨hpos, hlt1⟩, hh, h1, h2, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  refine ⟨?_⟩
  change (((volume.withDensity fun x ↦ ENNReal.ofReal (expCut θ δ x)).map (fun x ↦ (x, x))) +
    ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
      ((volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x)))) univ = 1
  have hdiag_m : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [add_apply, smul_apply, smul_eq_mul, Measure.map_apply hdiag_m MeasurableSet.univ,
    preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hh, h1, h2,
    ← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  have hcalc : (expCouplingDelta θ δ)⁻¹ * (expCouplingDelta θ δ * expCouplingDelta θ δ) =
      expCouplingDelta θ δ := by field_simp [hpos.ne']
  rw [hcalc, ← ENNReal.ofReal_add (by linarith) hpos.le, sub_add_cancel, ENNReal.ofReal_one]

/-- The first marginal of `expCouplingMeasure θ θ' δ` is `expMeasure θ`. -/
theorem expCouplingMeasure_map_fst {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    (expCouplingMeasure θ θ' δ).map Prod.fst = expMeasure θ := by
  obtain ⟨⟨hpos, _⟩, _, _, h2, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  change (((volume.withDensity fun x ↦ ENNReal.ofReal (expCut θ δ x)).map (fun x ↦ (x, x))) +
    ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
      ((volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x)))).map Prod.fst =
    expMeasure θ
  have hdiag_m : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul (hf := measurable_fst.aemeasurable),
    Measure.map_map measurable_fst hdiag_m]
  have hcomp : Prod.fst ∘ (fun x : ℝ ↦ (x, x)) = id := rfl
  rw [hcomp, Measure.map_id, Measure.map_fst_prod, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, h2, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul,
    ← withDensity_add_left (measurable_expCut θ δ).ennreal_ofReal,
    TauCeti.Probability.expMeasure_eq_withDensity]
  congr 1; funext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (expCut_nonneg θ δ x)
    (expDens_sub_expCut_nonneg (hη.1.trans_le hθ.1) hδ.1 x), add_sub_cancel, ← expDens_eq_pdf θ]

/-- The second marginal of `expCouplingMeasure θ θ' δ` is `expMeasure θ'`. -/
theorem expCouplingMeasure_map_snd {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    (expCouplingMeasure θ θ' δ).map Prod.snd = expMeasure θ' := by
  obtain ⟨⟨hpos, _⟩, _, h1, _, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  change (((volume.withDensity fun x ↦ ENNReal.ofReal (expCut θ δ x)).map (fun x ↦ (x, x))) +
    ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
      ((volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x)))).map Prod.snd =
    expMeasure θ'
  have hdiag_m : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [Measure.map_add _ _ measurable_snd, Measure.map_smul (hf := measurable_snd.aemeasurable),
    Measure.map_map measurable_snd hdiag_m]
  have hcomp : Prod.snd ∘ (fun x : ℝ ↦ (x, x)) = id := rfl
  rw [hcomp, Measure.map_id, Measure.map_snd_prod, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, h1, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul,
    ← withDensity_add_left (measurable_expCut θ δ).ennreal_ofReal,
    TauCeti.Probability.expMeasure_eq_withDensity]
  congr 1; funext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (expCut_nonneg θ δ x)
    (expDens_snd_sub_expCut_nonneg (hη.1.trans_le hθ.1) (hη.1.trans_le hθ'.1) hδ.1 hdiff x),
    add_sub_cancel, ← expDens_eq_pdf θ']

private lemma expCouplingMeasure_restrict_ne {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    (expCouplingMeasure θ θ' δ).restrict {p : ℝ × ℝ | p.1 ≠ p.2} =
      ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
        ((volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x))) := by
  obtain ⟨_, _, _, _, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  have hne_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  change (((volume.withDensity fun x ↦ ENNReal.ofReal (expCut θ δ x)).map (fun x ↦ (x, x))) +
    ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
      ((volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x)))).restrict
    {p : ℝ × ℝ | p.1 ≠ p.2} = _
  rw [Measure.restrict_add, Measure.restrict_smul]
  have hdiag_m : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hdiag : ((volume.withDensity fun x ↦ ENNReal.ofReal (expCut θ δ x)).map
      (fun x ↦ (x, x))).restrict {p : ℝ × ℝ | p.1 ≠ p.2} = 0 := by
    rw [Measure.restrict_eq_zero, Measure.map_apply hdiag_m hne_meas]
    have hpre : (fun x : ℝ ↦ (x, x)) ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2} = ∅ := by ext x; simp
    rw [hpre, measure_empty]
  have hprod : ((volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
      (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x))).restrict
      {p : ℝ × ℝ | p.1 ≠ p.2} =
      (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ x - expCut θ δ x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (expDens θ' x - expCut θ δ x)) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have hcompl : {a : ℝ × ℝ | a ∉ {p : ℝ × ℝ | p.1 ≠ p.2}} = {p : ℝ × ℝ | p.1 = p.2} := by
      ext p; simp
    rw [hcompl]; exact prod_diag_eq_zero
  rw [hdiag, zero_add, hprod]

/-- Exact disagreement probability $\mathbb{P}(E \ne T) = \delta_\theta$ under
`expCouplingMeasure θ θ' δ`. -/
theorem expCouplingMeasure_ne_eq {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    (expCouplingMeasure θ θ' δ).real {p : ℝ × ℝ | p.1 ≠ p.2} = expCouplingDelta θ δ := by
  obtain ⟨⟨hpos, _⟩, _, h1, h2, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  have hmeas_eq : (expCouplingMeasure θ θ' δ) {p : ℝ × ℝ | p.1 ≠ p.2} =
      ENNReal.ofReal (expCouplingDelta θ δ) := by
    rw [← Measure.restrict_apply_univ, expCouplingMeasure_restrict_ne hη hδ hθ hθ' hdiff,
      smul_apply, smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod,
      withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, h1, h2, ← ENNReal.ofReal_mul hpos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
    congr 1; field_simp [hpos.ne']
  rw [Measure.real, hmeas_eq, ENNReal.toReal_ofReal hpos.le]

/-- Lemma A.2(i): $\mathbb{P}(E \ne T) \le \frac{2\delta}{\eta}(1 + \log\frac{1}{2\delta})$. -/
theorem expCouplingMeasure_ne_le {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    (expCouplingMeasure θ θ' δ).real {p : ℝ × ℝ | p.1 ≠ p.2} ≤
      (2 * δ / η) * (1 + Real.log (1 / (2 * δ))) := by
  rw [expCouplingMeasure_ne_eq hη hδ hθ hθ' hdiff, expCouplingDelta]
  have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
  have h1 : 2 * δ / θ ≤ 2 * δ / η := div_le_div_of_nonneg_left h2δ_pos.le hη.1 hθ.1
  have h2 : 1 + Real.log (θ / (2 * δ)) ≤ 1 + Real.log (1 / (2 * δ)) := by
    linarith [Real.log_le_log (div_pos (hη.1.trans_le hθ.1) h2δ_pos)
      (div_le_div_of_nonneg_right hθ.2 h2δ_pos.le)]
  have hlog_pos : 0 < 1 + Real.log (θ / (2 * δ)) := by
    have : 1 < θ / (2 * δ) := (one_lt_div h2δ_pos).mpr (by linarith [hδ.2, hθ.1])
    linarith [Real.log_pos this]
  exact mul_le_mul h1 h2 hlog_pos.le (div_nonneg h2δ_pos.le hη.1.le)

/-- `expCouplingMajorant δ η` is a probability density on $\mathbb{R}$: nonnegative everywhere,
measurable, and integrating to $1$. -/
theorem expCouplingMajorant_is_density {η δ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2)) :
    (∀ x, 0 ≤ expCouplingMajorant δ η x) ∧
      Measurable (expCouplingMajorant δ η) ∧
      ∫ x : ℝ, expCouplingMajorant δ η x = 1 := by
  have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
  have hlog_pos : 0 < Real.log (1 / (2 * δ)) :=
    Real.log_pos ((one_lt_div h2δ_pos).mpr (by linarith [hδ.2, hη.2]))
  let ξ : ℝ := (1 / η) * Real.log (1 / (2 * δ))
  let ε : ℝ := (2 * δ / η) * (1 + Real.log (1 / (2 * δ)))
  have hξ_pos : 0 < ξ := mul_pos (one_div_pos.mpr hη.1) hlog_pos
  have hε_pos : 0 < ε := mul_pos (div_pos h2δ_pos hη.1) (by linarith)
  let gtilde : ℝ → ℝ := fun x ↦ if x < 0 then 0 else if x < ξ then 2 * δ else Real.exp (-η * x)
  have hgt_nn : ∀ x, 0 ≤ gtilde x := fun x ↦ by dsimp only [gtilde]; split_ifs <;> positivity
  have hgt_meas : Measurable gtilde :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const
        (measurable_const.mul measurable_id).exp)
  refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hε_pos.le) (hgt_nn x),
    measurable_const.mul hgt_meas, ?_⟩
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (gtilde x) = ENNReal.ofReal ε := by
    rw [lintegral_split_three hξ_pos.le]
    have hIio : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (gtilde x) = 0 :=
      setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ by simp [gtilde, mem_Iio.mp hx]
    have hIcc : ∫⁻ x in Icc 0 ξ, ENNReal.ofReal (gtilde x) = ENNReal.ofReal (2 * δ * ξ) := by
      have hcongr : ∫⁻ x in Icc 0 ξ, ENNReal.ofReal (gtilde x) =
          ∫⁻ x in Ico 0 ξ, ENNReal.ofReal (gtilde x) :=
        setLIntegral_congr Ico_ae_eq_Icc.symm
      have hval : ∀ x ∈ Ico 0 ξ, ENNReal.ofReal (gtilde x) = ENNReal.ofReal (2 * δ) :=
        fun x hx ↦ by simp [gtilde, not_lt.mpr hx.1, hx.2]
      rw [hcongr, setLIntegral_congr_fun measurableSet_Ico hval,
        setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul h2δ_pos.le]
    have hIoi : ∫⁻ x in Ioi ξ, ENNReal.ofReal (gtilde x) = ENNReal.ofReal (2 * δ / η) := by
      have hval : ∀ x ∈ Ioi ξ, ENNReal.ofReal (gtilde x) = ENNReal.ofReal (Real.exp (-η * x)) :=
        fun x hx ↦ by
          have hx' : ξ < x := mem_Ioi.mp hx
          simp [gtilde, not_lt.mpr (hξ_pos.le.trans hx'.le), not_lt.mpr hx'.le]
      rw [setLIntegral_congr_fun measurableSet_Ioi hval, lintegral_ofReal_exp_neg_Ioi hη.1]
      congr 1
      have hexp : Real.exp (-η * ξ) = 2 * δ := by
        have h1' : -η * ξ = -Real.log (1 / (2 * δ)) := by dsimp only [ξ]; field_simp [hη.1.ne']
        rw [h1', Real.exp_neg, Real.exp_log (one_div_pos.mpr h2δ_pos), one_div, inv_inv]
      rw [hexp, inv_mul_eq_div]
    rw [hIio, zero_add, hIcc, hIoi, ← ENNReal.ofReal_add (mul_nonneg h2δ_pos.le hξ_pos.le)
      (div_nonneg h2δ_pos.le hη.1.le)]
    congr 1; dsimp only [ε, ξ]; field_simp [hη.1.ne']; ring
  have hint_gt : ∫ x : ℝ, gtilde x = ε := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgt_nn)
      hgt_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal hε_pos.le]
  calc
    ∫ x : ℝ, expCouplingMajorant δ η x = ∫ x : ℝ, ε⁻¹ * gtilde x := rfl
    _ = ε⁻¹ * ∫ x : ℝ, gtilde x := integral_const_mul _ _
    _ = 1 := by rw [hint_gt, inv_mul_cancel₀ hε_pos.ne']

/-- Conditional law of the first coordinate given $\{E \ne T\}$ has density
`expCouplingCondDensity θ δ`. -/
theorem expCouplingMeasure_cond_fst_eq {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    ((expCouplingMeasure θ θ' δ)[| {p : ℝ × ℝ | p.1 ≠ p.2}]).map Prod.fst =
      volume.withDensity (fun x ↦ ENNReal.ofReal (expCouplingCondDensity θ δ x)) := by
  obtain ⟨⟨hpos, _⟩, _, _, h2, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  have _ : IsProbabilityMeasure (expCouplingMeasure θ θ' δ) :=
    isProbabilityMeasure_expCouplingMeasure hη hδ hθ hθ' hdiff
  have hne : (expCouplingMeasure θ θ' δ) {p : ℝ × ℝ | p.1 ≠ p.2} =
      ENNReal.ofReal (expCouplingDelta θ δ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
      expCouplingMeasure_ne_eq hη hδ hθ hθ' hdiff]
  rw [ProbabilityTheory.cond, hne, expCouplingMeasure_restrict_ne hη hδ hθ hθ' hdiff,
    Measure.map_smul (hf := measurable_fst.aemeasurable),
    Measure.map_smul (hf := measurable_fst.aemeasurable), Measure.map_fst_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h2, smul_smul, smul_smul,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr hpos.le))]
  have hcalc : (expCouplingDelta θ δ)⁻¹ * (expCouplingDelta θ δ)⁻¹ * expCouplingDelta θ δ =
      (expCouplingDelta θ δ)⁻¹ := by field_simp [hpos.ne']
  rw [hcalc]
  refine Measure.ext fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), expCouplingCondDensity, div_eq_inv_mul]; rfl

/-- Conditional law of the second coordinate given $\{E \ne T\}$ has density
`expCouplingCondDensitySnd θ θ' δ`. -/
theorem expCouplingMeasure_cond_snd_eq {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) :
    ((expCouplingMeasure θ θ' δ)[| {p : ℝ × ℝ | p.1 ≠ p.2}]).map Prod.snd =
      volume.withDensity (fun x ↦ ENNReal.ofReal (expCouplingCondDensitySnd θ θ' δ x)) := by
  obtain ⟨⟨hpos, _⟩, _, h1, _, hfin1, hfin2⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
  have _ : IsProbabilityMeasure (expCouplingMeasure θ θ' δ) :=
    isProbabilityMeasure_expCouplingMeasure hη hδ hθ hθ' hdiff
  have hne : (expCouplingMeasure θ θ' δ) {p : ℝ × ℝ | p.1 ≠ p.2} =
      ENNReal.ofReal (expCouplingDelta θ δ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
      expCouplingMeasure_ne_eq hη hδ hθ hθ' hdiff]
  rw [ProbabilityTheory.cond, hne, expCouplingMeasure_restrict_ne hη hδ hθ hθ' hdiff,
    Measure.map_smul (hf := measurable_snd.aemeasurable),
    Measure.map_smul (hf := measurable_snd.aemeasurable), Measure.map_snd_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1, smul_smul, smul_smul,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr hpos.le))]
  have hcalc : (expCouplingDelta θ δ)⁻¹ * (expCouplingDelta θ δ)⁻¹ * expCouplingDelta θ δ =
      (expCouplingDelta θ δ)⁻¹ := by field_simp [hpos.ne']
  rw [hcalc]
  refine Measure.ext fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), expCouplingCondDensitySnd, div_eq_inv_mul]
  rfl

private lemma expCoupling_eps_div_delta_le_R {η δ θ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2)) (hθ : θ ∈ Icc η 1) :
    ((2 * δ / η) * (1 + Real.log (1 / (2 * δ)))) / expCouplingDelta θ δ ≤ expCouplingR δ η := by
  have hθ_pos : 0 < θ := hη.1.trans_le hθ.1
  have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
  have hlog1 : Real.log (1 / (2 * δ)) = -Real.log (2 * δ) := by rw [one_div, Real.log_inv]
  have hlogθ : Real.log (θ / (2 * δ)) = Real.log θ - Real.log (2 * δ) :=
    Real.log_div hθ_pos.ne' h2δ_pos.ne'
  have hnum_pos : 0 < 1 - Real.log (2 * δ) := by
    have : 0 < Real.log (1 / (2 * δ)) :=
      Real.log_pos ((one_lt_div h2δ_pos).mpr (by linarith [hδ.2, hη.2]))
    linarith [hlog1]
  have hdenη_pos : 0 < 1 - Real.log (2 * δ) + Real.log η := by
    have : 0 < Real.log (η / (2 * δ)) :=
      Real.log_pos ((one_lt_div h2δ_pos).mpr (by linarith [hδ.2]))
    rw [Real.log_div hη.1.ne' h2δ_pos.ne'] at this; linarith
  have hden_le : 1 - Real.log (2 * δ) + Real.log η ≤ 1 - Real.log (2 * δ) + Real.log θ := by
    linarith [Real.log_le_log hη.1 hθ.1]
  have hdenθ_pos : 0 < 1 - Real.log (2 * δ) + Real.log θ := hdenη_pos.trans_le hden_le
  have hlhs : ((2 * δ / η) * (1 + Real.log (1 / (2 * δ)))) / expCouplingDelta θ δ =
      (θ / η) * ((1 - Real.log (2 * δ)) / (1 - Real.log (2 * δ) + Real.log θ)) := by
    rw [expCouplingDelta, hlog1, hlogθ]
    have : 1 + (Real.log θ - Real.log (2 * δ)) = 1 - Real.log (2 * δ) + Real.log θ := by ring
    rw [this]; field_simp [hη.1.ne', hθ_pos.ne', hδ.1.ne', h2δ_pos.ne', hdenθ_pos.ne']; ring
  rw [hlhs, expCouplingR]
  exact mul_le_mul (div_le_div_of_nonneg_right hθ.2 hη.1.le)
    (div_le_div_of_nonneg_left hnum_pos.le hdenη_pos hden_le)
    (div_nonneg hnum_pos.le hdenθ_pos.le) (one_div_nonneg.mpr hη.1.le)

/-- Lemma A.2(ii) for the first coordinate:
$r_\theta(x) \le R \cdot g(x)$ for all $x \in \mathbb{R}$. -/
theorem expCouplingCondDensity_le {η δ θ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (x : ℝ) :
    expCouplingCondDensity θ δ x ≤ expCouplingR δ η * expCouplingMajorant δ η x := by
  have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
  have hδθ_pos := expCouplingDelta_pos (θ := θ) hδ.1 (by linarith [hδ.2, hθ.1])
  let ξ : ℝ := (1 / η) * Real.log (1 / (2 * δ))
  let ε : ℝ := (2 * δ / η) * (1 + Real.log (1 / (2 * δ)))
  have h2δ_lt1 : 2 * δ < 1 := by linarith [hδ.2, hη.2]
  have hε_pos : 0 < ε :=
    mul_pos (div_pos h2δ_pos hη.1) (by linarith [Real.log_pos ((one_lt_div h2δ_pos).mpr h2δ_lt1)])
  let gtilde : ℝ := if x < 0 then 0 else if x < ξ then 2 * δ else Real.exp (-η * x)
  have hgt_nn : 0 ≤ gtilde := by dsimp only [gtilde]; split_ifs <;> positivity
  have hpt : expDens θ x - expCut θ δ x ≤ gtilde := by
    dsimp only [gtilde, expDens, expCut]
    by_cases hx0 : x < 0
    · simp [hx0, not_le.mpr hx0]
    · have hx0' : 0 ≤ x := not_lt.mp hx0
      simp only [hx0, hx0', ↓reduceIte]
      by_cases hxξ : x < ξ
      · simp only [hxξ, ↓reduceIte]
        linarith [le_max_right (0 : ℝ) (θ * Real.exp (-θ * x) - 2 * δ)]
      · simp only [hxξ, ↓reduceIte]
        have hexp : θ * Real.exp (-θ * x) ≤ Real.exp (-η * x) :=
          (mul_le_mul_of_nonneg_right hθ.2 (Real.exp_pos _).le).trans
            (by rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith [hθ.1]))
        linarith [le_max_left (0 : ℝ) (θ * Real.exp (-θ * x) - 2 * δ)]
  calc
    expCouplingCondDensity θ δ x ≤ gtilde / expCouplingDelta θ δ :=
      div_le_div_of_nonneg_right hpt hδθ_pos.le
    _ = (ε / expCouplingDelta θ δ) * (ε⁻¹ * gtilde) := by field_simp [hε_pos.ne', hδθ_pos.ne']
    _ ≤ expCouplingR δ η * expCouplingMajorant δ η x :=
      mul_le_mul_of_nonneg_right (expCoupling_eps_div_delta_le_R hη hδ hθ)
        (mul_nonneg (inv_nonneg.mpr hε_pos.le) hgt_nn)

/-- Symmetric Lemma A.2(ii) bound for the second coordinate:
`expCouplingCondDensitySnd θ θ' δ x ≤ (2 * expCouplingR δ η) * expCouplingMajorant δ η x`. -/
theorem expCouplingCondDensitySnd_le {η δ θ θ' : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hθ : θ ∈ Icc η 1) (hθ' : θ' ∈ Icc η 1) (hdiff : |θ - θ'| ≤ δ) (x : ℝ) :
    expCouplingCondDensitySnd θ θ' δ x ≤
      (2 * expCouplingR δ η) * expCouplingMajorant δ η x := by
  have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
  have hδθ_pos := expCouplingDelta_pos (θ := θ) hδ.1 (by linarith [hδ.2, hθ.1])
  let ξ : ℝ := (1 / η) * Real.log (1 / (2 * δ))
  let ε : ℝ := (2 * δ / η) * (1 + Real.log (1 / (2 * δ)))
  have h2δ_lt1 : 2 * δ < 1 := by linarith [hδ.2, hη.2]
  have hε_pos : 0 < ε :=
    mul_pos (div_pos h2δ_pos hη.1) (by linarith [Real.log_pos ((one_lt_div h2δ_pos).mpr h2δ_lt1)])
  let gtilde : ℝ := if x < 0 then 0 else if x < ξ then 2 * δ else Real.exp (-η * x)
  have hgt_nn : 0 ≤ gtilde := by dsimp only [gtilde]; split_ifs <;> positivity
  have hpt : expDens θ' x - expCut θ δ x ≤ 2 * gtilde := by
    dsimp only [gtilde, expDens, expCut]
    by_cases hx0 : x < 0
    · simp [hx0, not_le.mpr hx0]
    · have hx0' : 0 ≤ x := not_lt.mp hx0
      simp only [hx0, hx0', ↓reduceIte]
      by_cases hxξ : x < ξ
      · simp only [hxξ, ↓reduceIte]
        have habs :=
          (abs_exp_density_sub_le (hη.1.trans_le hθ.1) (hη.1.trans_le hθ'.1) hx0').trans hdiff
        linarith [(abs_le.mp habs).1, le_max_right (0 : ℝ) (θ * Real.exp (-θ * x) - 2 * δ), hδ.1]
      · simp only [hxξ, ↓reduceIte]
        have hexp : θ' * Real.exp (-θ' * x) ≤ Real.exp (-η * x) :=
          (mul_le_mul_of_nonneg_right hθ'.2 (Real.exp_pos _).le).trans
            (by rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith [hθ'.1]))
        linarith [le_max_left (0 : ℝ) (θ * Real.exp (-θ * x) - 2 * δ), Real.exp_pos (-η * x)]
  calc
    expCouplingCondDensitySnd θ θ' δ x ≤ (2 * gtilde) / expCouplingDelta θ δ :=
      div_le_div_of_nonneg_right hpt hδθ_pos.le
    _ = 2 * (ε / expCouplingDelta θ δ) * (ε⁻¹ * gtilde) := by field_simp [hε_pos.ne', hδθ_pos.ne']
    _ ≤ (2 * expCouplingR δ η) * expCouplingMajorant δ η x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (expCoupling_eps_div_delta_le_R hη hδ hθ) zero_le_two)
        (mul_nonneg (inv_nonneg.mpr hε_pos.le) hgt_nn)

/-- **Lemma A.2 (`lem: exponential coupling`)**: for fixed $\eta \in (0, 1/2)$ and
$\delta \in (0, \eta/2)$, there exists a probability density $g$ on $\mathbb{R}$ depending only on
$(\delta, \eta)$ such that for all $\theta, \theta' \in [\eta, 1]$ with
$|\theta - \theta'| \le \delta$, there is a coupling $\mu$ of $\mathrm{Exp}(\theta)$ and
$\mathrm{Exp}(\theta')$ satisfying
$\mu(E \ne T) \le \frac{2\delta}{\eta}(1 + \log\frac{1}{2\delta})$ and whose first-coordinate
conditional law given $\{E \ne T\}$ has density $r_\theta \le R g$. -/
theorem lemma_exponential_coupling {η δ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2)) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ (∫ x : ℝ, g x = 1) ∧
      ∀ θ ∈ Icc η 1, ∀ θ' ∈ Icc η 1, |θ - θ'| ≤ δ →
        ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = expMeasure θ ∧ μ.map Prod.snd = expMeasure θ' ∧
          0 < μ {p : ℝ × ℝ | p.1 ≠ p.2} ∧
          μ.real {p : ℝ × ℝ | p.1 ≠ p.2} ≤ (2 * δ / η) * (1 + Real.log (1 / (2 * δ))) ∧
          ∃ r : ℝ → ℝ, (∀ x, 0 ≤ r x) ∧ Measurable r ∧ (∫ x : ℝ, r x = 1) ∧
            (μ[| {p : ℝ × ℝ | p.1 ≠ p.2}]).map Prod.fst =
              volume.withDensity (fun x ↦ ENNReal.ofReal (r x)) ∧
            ∀ x, r x ≤ expCouplingR δ η * g x := by
  obtain ⟨hg_nn, hg_meas, hg_int⟩ := expCouplingMajorant_is_density hη hδ
  refine ⟨expCouplingMajorant δ η, hg_nn, hg_meas, hg_int, fun θ hθ θ' hθ' hdiff ↦ ?_⟩
  have hδθ_pos := expCouplingDelta_pos (θ := θ) hδ.1 (by linarith [hδ.2, hθ.1])
  have hne_pos : 0 < (expCouplingMeasure θ θ' δ) {p : ℝ × ℝ | p.1 ≠ p.2} := by
    by_contra h
    have hzero : (expCouplingMeasure θ θ' δ) {p : ℝ × ℝ | p.1 ≠ p.2} = 0 :=
      le_antisymm (not_lt.mp h) zero_le
    have hreal := expCouplingMeasure_ne_eq hη hδ hθ hθ' hdiff
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hreal
    linarith
  have hr_int : ∫ x : ℝ, expCouplingCondDensity θ δ x = 1 := by
    obtain ⟨⟨hpos, _⟩, _, h1, _, _, _⟩ := expCoupling_lintegrals hη hδ hθ hθ' hdiff
    have hnn : ∀ x, 0 ≤ expDens θ x - expCut θ δ x :=
      expDens_sub_expCut_nonneg (hη.1.trans_le hθ.1) hδ.1
    have hmeas : Measurable (fun x ↦ expDens θ x - expCut θ δ x) :=
      (measurable_expDens θ).sub (measurable_expCut θ δ)
    have hint : ∫ x : ℝ, (expDens θ x - expCut θ δ x) = expCouplingDelta θ δ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
        hmeas.aestronglyMeasurable, h1, ENNReal.toReal_ofReal hpos.le]
    change ∫ x : ℝ, (expDens θ x - expCut θ δ x) / expCouplingDelta θ δ = 1
    rw [integral_div, hint, div_self hpos.ne']
  refine ⟨expCouplingMeasure θ θ' δ,
    isProbabilityMeasure_expCouplingMeasure hη hδ hθ hθ' hdiff,
    expCouplingMeasure_map_fst hη hδ hθ hθ' hdiff,
    expCouplingMeasure_map_snd hη hδ hθ hθ' hdiff,
    hne_pos,
    expCouplingMeasure_ne_le hη hδ hθ hθ' hdiff,
    expCouplingCondDensity θ δ,
    fun x ↦ div_nonneg (expDens_sub_expCut_nonneg (hη.1.trans_le hθ.1) hδ.1 x) hδθ_pos.le,
    ((measurable_expDens θ).sub (measurable_expCut θ δ)).div_const _,
    hr_int,
    expCouplingMeasure_cond_fst_eq hη hδ hθ hθ' hdiff,
    fun x ↦ expCouplingCondDensity_le hη hδ hθ x⟩

/-! ### Section A.3: Dvoretzky–Kiefer–Wolfowitz Inequality -/

/-- **Theorem A.3 (`th: DKW inequality`)**: for $n \ge 1$ i.i.d. real random variables
$X_0, \dots, X_{n-1}$ with common law $Q$ and every $t \ge 0$,
$\mathbb{P}(\sup_{x \in \mathbb{R}} |F_n(x) - F(x)| > t) \le 2 e^{-2 n t^2}$. -/
theorem dkw_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    (hindep : iIndepFun X P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  simpa only [Fintype.card_fin] using
    ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_le hX hmap hindep ht

/-! ### Section A.4: Uniform Order Statistics Deviation Bound -/

private lemma abs_order_stat_sub_le_ks {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu_inj : Function.Injective u) (hu_Ioo : ∀ j, u j ∈ Ioo (0 : ℝ) 1) (i : Fin n) :
    |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)| ≤
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        unitUniformMeasure := by
  let v : Fin n → ℝ := u ∘ Tuple.sort u
  have hv_sm : StrictMono v :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu_inj.comp (Tuple.sort u).injective)
  let a : ℝ := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  have ha_nn : 0 ≤ a := by
    dsimp only [a]; split_ifs with h
    · exact (hu_Ioo (Tuple.sort u ⟨i.1 - 1, by omega⟩)).1.le
    · exact le_rfl
  have ha_lt : a < v i := by
    dsimp only [a]; split_ifs with h
    · exact hv_sm (Fin.mk_lt_mk.mpr (by omega))
    · exact (hu_Ioo (Tuple.sort u i)).1
  have hv_lt1 : v i < 1 := (hu_Ioo (Tuple.sort u i)).2
  have hbound : ∀ x ∈ Ioo a (v i), |(i : ℝ) / (n : ℝ) - x| ≤
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        unitUniformMeasure := fun x hx ↦ by
    have hks := abs_cdf_sub_le_kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) unitUniformMeasure x
    have hcdf_u : cdf unitUniformMeasure x = x := by
      rw [cdf_unitUniformMeasure, min_eq_left (hx.2.le.trans hv_lt1.le),
        max_eq_right (ha_nn.trans hx.1.le)]
    have hcdf_emp : cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) x =
        (i : ℝ) / (n : ℝ) := by
      rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin,
        inv_mul_eq_div]
      congr 1
      rw [(Equiv.sum_comp (Tuple.sort u) fun j ↦
        (Set.Iic x).indicator (1 : ℝ → ℝ) (u j)).symm]
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ v k ≤ x) =
          Finset.univ.filter fun k : Fin n ↦ k < i := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hvk; by_contra hki
          exact absurd (hx.2.trans_le (hv_sm.monotone (not_lt.mp hki))) (not_lt.mpr hvk)
        · intro hki
          have hi_pos : 0 < i.1 := by omega
          have hka : k ≤ ⟨i.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
          have ha_eq : a = v ⟨i.1 - 1, by omega⟩ := dite_eq_left hi_pos
          exact (hv_sm.monotone hka).trans (ha_eq ▸ hx.1.le)
      have hsum : ∑ k : Fin n, (Set.Iic x).indicator (1 : ℝ → ℝ) (v k) =
          ((Finset.univ.filter fun k : Fin n ↦ v k ≤ x).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : v k ≤ x <;> simp [hk]
      have hcard : (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.1 := by
        have hbi : Finset.univ.filter (fun k : Fin n ↦ k < i) =
            (Finset.range i.1).attach.map
              ⟨fun m ↦ ⟨m.1, (Finset.mem_range.mp m.2).trans i.isLt⟩,
                fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hk ↦ ⟨k.1, hk, Fin.eta k _⟩, fun ⟨m, hm, hmk⟩ ↦ by subst hmk; exact hm⟩
        rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
      change ∑ k : Fin n, (Set.Iic x).indicator (1 : ℝ → ℝ) (v k) = (i : ℝ)
      rw [hsum, hfilt, hcard]
    rwa [hcdf_emp, hcdf_u] at hks
  let seq : ℕ → ℝ := fun m ↦ v i - (v i - a) / ((m : ℝ) + 2)
  have hseq_mem : ∀ m : ℕ, seq m ∈ Ioo a (v i) := fun m ↦ by
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv_pos : 0 < (v i - a) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr ha_lt) (by linarith)
    have hdiv_lt : (v i - a) / ((m : ℝ) + 2) < v i - a :=
      div_lt_self (sub_pos.mpr ha_lt) (by linarith)
    exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
  have hseq_tend : Tendsto seq atTop (𝓝 (v i)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (v i - a) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  rw [abs_sub_comm]
  exact le_of_tendsto (tendsto_const_nhds.sub hseq_tend).abs
    (Eventually.of_forall fun m ↦ hbound (seq m) (hseq_mem m))

/-- **Corollary A.4 (`cor: DKW inequality for uniform variables`)**: for $n \ge 1$ i.i.d. uniform
random variables $U_0, \dots, U_{n-1}$ on $[0, 1]$ and every $t \ge 0$,
$\mathbb{P}(\exists i,\ |U_{(i)} - i / n| > t) \le 2 e^{-2 n t^2}$. -/
theorem dkw_uniform_order_statistics {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {U : Fin n → Ω → ℝ}
    (hU : ∀ i, HasLaw (U i) unitUniformMeasure P) (hUm : ∀ i, Measurable (U i))
    (hindep : iIndepFun U P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ i : Fin n,
      t < |U (Tuple.sort (fun j ↦ U j ω) i) ω - (i : ℝ) / (n : ℝ)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hne : NeZero n := ⟨by omega⟩
  have hae_Ioo : ∀ᵐ ω ∂P, ∀ j : Fin n, U j ω ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro j
    exact ((hU j).ae_iff measurableSet_Ioo.mem).mpr ae_mem_Ioo_unitUniformMeasure
  have hae_inj : ∀ᵐ ω ∂P, Function.Injective (fun j : Fin n ↦ U j ω) := by
    have hpair : ∀ j k : Fin n, j ≠ k → ∀ᵐ ω ∂P, U j ω ≠ U k ω := fun j k hjk ↦ by
      rw [ae_iff]
      have hsub : {ω | ¬ U j ω ≠ U k ω} =
          (fun ω ↦ (U j ω, U k ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by ext ω; simp
      have hdiag_m : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [hsub, ← Measure.map_apply ((hUm j).prodMk (hUm k)) hdiag_m]
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map (hUm j).aemeasurable
        (hUm k).aemeasurable).mp (hindep.indepFun hjk)
      rw [hprod, (hU j).map_eq, (hU k).map_eq]
      exact prod_diag_eq_zero
    have hall : ∀ᵐ ω ∂P, ∀ j k : Fin n, j ≠ k → U j ω ≠ U k ω := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
      by_cases hjk : j = k
      · exact Eventually.of_forall fun _ h ↦ absurd hjk h
      · exact (hpair j k hjk).mono fun _ h _ ↦ h
    exact hall.mono fun ω hω j k hjk ↦ by_contra fun hne' ↦ hω j k hne' hjk
  have hmono : P.real {ω | ∃ i : Fin n,
      t < |U (Tuple.sort (fun j ↦ U j ω) i) ω - (i : ℝ) / (n : ℝ)|} ≤
      P.real {ω | t < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ U i ω) : Measure ℝ)
        unitUniformMeasure} := by
    rw [Measure.real, Measure.real]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hae_inj, hae_Ioo] with ω hinj hioo hω
    rcases hω with ⟨i, hi⟩
    exact hi.trans_le (abs_order_stat_sub_le_ks hinj hioo i)
  exact hmono.trans (dkw_inequality hUm (fun i ↦ (hU i).map_eq) hindep ht)

/-- **Corollary A.4 on the canonical product space**
`Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)`. -/
theorem dkw_uniform_order_statistics_pi {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).real
      {u : Fin n → ℝ | ∃ i : Fin n, t < |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  let μ : Fin n → Measure ℝ := fun _ ↦ unitUniformMeasure
  exact dkw_uniform_order_statistics hn
    (fun i ↦ (measurePreserving_eval μ i).hasLaw)
    (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)) ht

end Papers.arxiv_2610_30382
