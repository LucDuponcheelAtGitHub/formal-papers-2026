module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Analytical continuation of
   prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)", arXiv:2603.25076v2,
   https://arxiv.org/abs/2603.25076v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.PrimeZeta.ExponentialIntegralContinuation
public import Papers.arxiv_2603_25076.ExpIntegralAndCounting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation

/-!
# Stieltjes Integration and Eq (12) Remainder Identity (`arXiv:2603.25076v2`)

This module formalizes finite-interval Abel/Stieltjes summation and Eq (12) on the classical
convergence half-plane $\mathrm{Re}(s) > 1$ from Section 2 of Artur Kawalec, *Analytical
continuation of prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)* (`arXiv:2603.25076v2`):

- **Finite-interval Abel summation**: `finite_interval_abel_pvLogIntegral_eq` holds for all
  $s \ne 1$ and $2 \le x \le y$ without relying on an improper integral over $(x, \infty)$.
- **Almost-everywhere coincidence**: `integral_Ioc_cpow_neg_sub_one_mul_avg_eq` shows that
  `primeCountingAvg` and `primeCountingStd` yield identical remainder integrals.
- **Eq (12) on $\mathrm{Re}(s) > 1$**: `integrableOn_Ioi_cpow_neg_sub_one_mul_remainder` and
  `primeZeta_eq_partial_add_expIntegralE1_sub_boundary_add_integral` derive the unconditional
  remainder representation of `PaperLib.Complex.primeZeta s` for $1 < \mathrm{Re}(s)$ and $x \ge 2$.

## Main declarations

- `Papers.arxiv_2603_25076.hasDerivAt_cpow_neg_real`,
  `Papers.arxiv_2603_25076.integrableOn_cpow_neg_sub_one_mul_remainder`,
  `Papers.arxiv_2603_25076.finite_interval_abel_pvLogIntegral_eq`,
  `Papers.arxiv_2603_25076.integral_Ioc_cpow_neg_sub_one_mul_avg_eq`,
  `Papers.arxiv_2603_25076.integrableOn_Ioi_cpow_neg_sub_one_mul_remainder`,
  `Papers.arxiv_2603_25076.tendsto_partialPrimeSum_of_one_lt_re`,
  `Papers.arxiv_2603_25076.primeZeta_eq_partial_add_expIntegralE1_sub_boundary_add_integral`

## Source correspondence

- `prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`:
  - Eq (12) (L111–120): `finite_interval_abel_pvLogIntegral_eq`,
    `integral_Ioc_cpow_neg_sub_one_mul_avg_eq`,
    `integrableOn_Ioi_cpow_neg_sub_one_mul_remainder`,
    `primeZeta_eq_partial_add_expIntegralE1_sub_boundary_add_integral`.

## Formalization notes

- Lines 111–120 apply improper integrals on $(x, \infty)$ prior to verifying conditional convergence
  on $\mathrm{Re}(s) \in (1/2, 1]$. Here we establish the finite-interval Abel identity
  `finite_interval_abel_pvLogIntegral_eq` unconditionally for all $s \ne 1$ first.
-/

public section

namespace Papers.arxiv_2603_25076

open Complex Filter Finset MeasureTheory Real Set
open scoped Topology

private lemma integrableOn_cpow_neg_sub_one_mul_pvLogIntegral {s : ℂ} {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Real.pvLogIntegral t : ℂ)) (Ioc x y) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hxy]
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun t (ht : t ∈ Icc x y) ↦ ?_
    have ht_re : 0 < (t : ℂ).re := by simp; linarith [ht.1]
    exact (continuousAt_cpow_const (Or.inl ht_re)).comp Complex.continuous_ofReal.continuousAt
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    intro t ht
    exact (Real.hasDerivAt_pvLogIntegral (by linarith [ht.1])
      (by linarith [ht.1])).continuousAt.continuousWithinAt

private lemma integrableOn_cpow_neg_sub_one_mul_counting {s : ℂ} {x y : ℝ}
    (hx : 2 ≤ x) (_hxy : x ≤ y) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (primeCountingStd t : ℂ)) (Ioc x y) := by
  have hc : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) (Icc x y) := by
    refine continuousOn_of_forall_continuousAt fun u (hu : u ∈ Icc x y) ↦ ?_
    have hu_re : 0 < (u : ℂ).re := by simp; linarith [hu.1]
    exact (continuousAt_cpow_const (Or.inl hu_re)).comp Complex.continuous_ofReal.continuousAt
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ∑ k ∈ Icc 0 ⌊t⌋₊, if k.Prime then (1 : ℂ) else 0)
      (Icc x y) :=
    integrableOn_mul_sum_Icc (fun k ↦ if k.Prime then (1 : ℂ) else 0) (by linarith)
      hc.integrableOn_Icc
  refine (hsum_int.mono_set Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  dsimp only
  congr 1
  simp only [Finset.sum_boole]
  rw [← Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_card_eq_primeCounting,
    primeCountingStd_apply]
  norm_cast

/-- Integrability of the Abel-summation remainder integrand on finite intervals $(x, y]$ for all
$s \in \mathbb{C}$ and $2 \le x \le y$. -/
theorem integrableOn_cpow_neg_sub_one_mul_remainder {s : ℂ} {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (Ioc x y) := by
  have h1 := integrableOn_cpow_neg_sub_one_mul_counting (s := s) hx hxy
  have h2 := integrableOn_cpow_neg_sub_one_mul_pvLogIntegral (s := s) hx hxy
  refine (h1.sub h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  dsimp only [Pi.sub_apply]
  push_cast
  ring

/-- Derivative of the real-argument complex power $u \mapsto u^{-s}$ for $t > 0$. -/
lemma hasDerivAt_cpow_neg_real {s : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
  have ht_re : 0 < (t : ℂ).re := by rw [Complex.ofReal_re]; exact ht
  have hc := (Complex.hasStrictDerivAt_cpow_const (c := -s) (Or.inl ht_re)).hasDerivAt
  exact hc.comp_ofReal

private lemma finite_interval_abel_primes {s : ℂ} {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) -
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) =
      (y : ℂ) ^ (-s) * (primeCountingStd y : ℂ) - (x : ℂ) ^ (-s) * (primeCountingStd x : ℂ) +
        s * ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) * (primeCountingStd t : ℂ) := by
  let c : ℕ → ℂ := fun k ↦ if k.Prime then 1 else 0
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  have hf_diff : ∀ t ∈ Icc x y, DifferentiableAt ℝ f t := fun t ht ↦
    (hasDerivAt_cpow_neg_real (s := s) (by linarith [ht.1])).differentiableAt
  have hf_deriv : EqOn (deriv f) (fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) (Icc x y) :=
    fun t ht ↦ (hasDerivAt_cpow_neg_real (s := s) (by linarith [ht.1])).deriv
  have hf_cont : ContinuousOn (fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) (Icc x y) := by
    refine ContinuousOn.mul continuousOn_const
      (continuousOn_of_forall_continuousAt fun u (hu : u ∈ Icc x y) ↦ ?_)
    have hu_re : 0 < (u : ℂ).re := by simp; linarith [hu.1]
    exact (continuousAt_cpow_const (Or.inl hu_re)).comp Complex.continuous_ofReal.continuousAt
  have hf_int : IntegrableOn (deriv f) (Icc x y) :=
    (hf_cont.integrableOn_Icc).congr_fun hf_deriv.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith) hxy hf_diff hf_int
  have hsum_count : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = (primeCountingStd t : ℂ) := by
    intro t
    dsimp only [c]
    rw [Finset.sum_boole, ← Nat.primesLE_eq_filter_Icc_zero,
      Nat.primesLE_card_eq_primeCounting, primeCountingStd_apply]
    norm_cast
  have hlhs : ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, f k * c k =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s) := by
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ :=
      Nat.primesLE_mono (Nat.floor_mono hxy)
    rw [← Finset.sum_sdiff_eq_sub hsub]
    have hset : Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ =
        (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hle, hp⟩, hnot⟩
        exact ⟨⟨lt_of_not_ge fun hxle ↦ hnot ⟨hxle, hp⟩, hle⟩, hp⟩
      · rintro ⟨⟨hgt, hle⟩, hp⟩
        exact ⟨⟨hle, hp⟩, fun h ↦ hgt.not_ge h.1⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f, c]
    split_ifs <;> simp
  have hint : ∫ t in Ioc x y, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -s * ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) * (primeCountingStd t : ℂ) := by
    have hcongr : EqOn (fun t : ℝ ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        (fun t : ℝ ↦ -s * ((t : ℂ) ^ (-s - 1) * (primeCountingStd t : ℂ))) (Ioc x y) := by
      intro t ht
      dsimp only
      rw [hf_deriv (Ioc_subset_Icc_self ht), hsum_count t]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
  rw [hlhs, hsum_count y, hsum_count x, hint] at habel
  rw [habel]
  ring

private lemma finite_interval_ibp_pvLogIntegral {s : ℂ} (hs : s ≠ 1) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    (y : ℂ) ^ (-s) * (Real.pvLogIntegral y : ℂ) - (x : ℂ) ^ (-s) * (Real.pvLogIntegral x : ℂ) =
      -s * (∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) * (Real.pvLogIntegral t : ℂ)) +
        (Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
          Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ))) := by
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ -s * ((t : ℂ) ^ (-s - 1) * (Real.pvLogIntegral t : ℂ))) volume x y :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      (integrableOn_cpow_neg_sub_one_mul_pvLogIntegral (s := s) hx hxy)).const_mul (-s)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s) / (Real.log t : ℂ)) volume x y :=
    intervalIntegrable_cpow_neg_div_log hx hxy
  have hderiv : ∀ t ∈ uIcc x y,
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (-s) * (Real.pvLogIntegral u : ℂ))
        (-s * ((t : ℂ) ^ (-s - 1) * (Real.pvLogIntegral t : ℂ)) +
          (t : ℂ) ^ (-s) / (Real.log t : ℂ)) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hd1 := hasDerivAt_cpow_neg_real (s := s) ht0
    have hd2 : HasDerivAt (fun u : ℝ ↦ (Real.pvLogIntegral u : ℂ)) ((Real.log t : ℂ)⁻¹) t := by
      simpa using (Real.hasDerivAt_pvLogIntegral ht0 ht1.ne').ofReal_comp
    refine (hd1.mul hd2).congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hxy,
    integral_cpow_neg_div_log_eq_sub_expIntegralE1 hs hx hxy] at hftc
  exact hftc.symm

/-- **Finite-interval Abel/Stieltjes remainder identity** for all $s \in \mathbb{C} \setminus \{1\}$
and $2 \le x \le y$:
$$\left(\sum_{p \le y} p^{-s} + E_1((s - 1)\log y) - \frac{\pi(y) - \mathrm{li}(y)}{y^s}\right)
- \left(\sum_{p \le x} p^{-s} + E_1((s - 1)\log x) - \frac{\pi(x) - \mathrm{li}(x)}{x^s}\right)
= s \int_x^y t^{-s-1}(\pi(t) - \mathrm{li}(t))\,dt.$$ -/
theorem finite_interval_abel_pvLogIntegral_eq {s : ℂ} (hs : s ≠ 1) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ)) -
        ((primeCountingStd y - Real.pvLogIntegral y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) -
      ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) =
      s * ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
  have h1 := finite_interval_abel_primes (s := s) hx hxy
  have h2 := finite_interval_ibp_pvLogIntegral hs hx hxy
  have hint_c := integrableOn_cpow_neg_sub_one_mul_counting (s := s) hx hxy
  have hint_l := integrableOn_cpow_neg_sub_one_mul_pvLogIntegral (s := s) hx hxy
  have hsub_int :
      (∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) * (primeCountingStd t : ℂ)) -
        (∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) * (Real.pvLogIntegral t : ℂ)) =
        ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
    rw [← integral_sub hint_c hint_l]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    push_cast
    ring
  rw [← hsub_int]
  have hid :
      ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) +
          Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ)) -
          ((primeCountingStd y - Real.pvLogIntegral y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) -
        ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
          Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
          ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) =
        ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) -
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) -
          ((y : ℂ) ^ (-s) * (primeCountingStd y : ℂ) - (x : ℂ) ^ (-s) * (primeCountingStd x : ℂ)) +
          ((y : ℂ) ^ (-s) * (Real.pvLogIntegral y : ℂ) -
            (x : ℂ) ^ (-s) * (Real.pvLogIntegral x : ℂ)) -
          (Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
            Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ))) := by
    push_cast
    ring
  rw [hid, h1, h2]
  ring

/-- Almost-everywhere coincidence of `primeCountingAvg` and `primeCountingStd`, so they induce the
exact same Bochner integral against $t^{-s-1}$. -/
theorem integral_Ioc_cpow_neg_sub_one_mul_avg_eq {s : ℂ} {x y : ℝ} :
    ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) * ((primeCountingAvg t - Real.pvLogIntegral t : ℝ) : ℂ) =
      ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hcount : (Set.range (Nat.cast : ℕ → ℝ)).Countable := Set.countable_range _
  have hzero : volume (Set.range (Nat.cast : ℕ → ℝ)) = 0 := hcount.measure_zero volume
  have hae : ∀ᵐ t : ℝ, t ∉ Set.range (Nat.cast : ℕ → ℝ) :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hzero)
  filter_upwards [hae] with t ht _
  by_cases ht_nn : 0 ≤ t
  · have hnp : ∀ p : ℕ, p.Prime → t ≠ (p : ℝ) := fun p _ htp ↦ ht ⟨p, htp.symm⟩
    rw [primeCountingAvg_eq_primeCountingStd_of_not_prime ht_nn hnp]
  · push Not at ht_nn
    have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hcl : ⌈t⌉₊ = 0 := Nat.ceil_eq_zero.mpr ht_nn.le
    simp [primeCountingAvg_apply, primeCountingStd_apply, hfl, hcl]

private lemma exists_abs_primeCountingStd_sub_pvLogIntegral_le_mul_self :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      |primeCountingStd t - Real.pvLogIntegral t| ≤ C * t := by
  have heq : Real.pvLogIntegral =O[atTop] (fun t : ℝ ↦ t / Real.log t) :=
    Real.pvLogIntegral_isEquivalent_div_log.isBigO
  obtain ⟨C₁, hC₁_pos, hbd⟩ := heq.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hbd
  obtain ⟨M₀, hM₀⟩ := hbd
  set X₀ : ℝ := max (Real.exp 1) M₀
  have hcont : ContinuousOn (fun t : ℝ ↦ |Real.pvLogIntegral t|) (Icc 2 X₀) := by
    refine ContinuousOn.abs ?_
    intro t ht
    exact (Real.hasDerivAt_pvLogIntegral (by linarith [ht.1])
      (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := X₀)).exists_bound_of_continuousOn hcont
  set C : ℝ := 2 + max C₁ (|K₀| / 2)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hstd : |primeCountingStd t| ≤ 2 * t := by
    rw [primeCountingStd_apply, abs_of_nonneg (Nat.cast_nonneg _)]
    have hcnt : ⌊t⌋₊.primeCounting ≤ ⌊t⌋₊ + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hcast : (⌊t⌋₊.primeCounting : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast hcnt
    linarith
  have hli : |Real.pvLogIntegral t| ≤ max C₁ (|K₀| / 2) * t := by
    rcases le_or_gt X₀ t with ht_big | ht_small
    · have ht_M : M₀ ≤ t := (le_max_right _ _).trans ht_big
      have ht_e : Real.exp 1 ≤ t := (le_max_left _ _).trans ht_big
      have ht_pos : 0 < t := by linarith
      have hlog_ge1 : 1 ≤ Real.log t := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht_e
      have hdiv_le : t / Real.log t ≤ t := div_le_self ht_pos.le hlog_ge1
      have h1 := hM₀ t ht_M
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg ht_pos.le (by linarith))] at h1
      calc |Real.pvLogIntegral t| ≤ C₁ * (t / Real.log t) := h1
        _ ≤ C₁ * t := mul_le_mul_of_nonneg_left hdiv_le hC₁_pos.le
        _ ≤ max C₁ (|K₀| / 2) * t := by gcongr; exact le_max_left _ _
    · have hmem : t ∈ Icc 2 X₀ := ⟨ht, ht_small.le⟩
      have h1 : |Real.pvLogIntegral t| ≤ K₀ := by simpa using hK₀ t hmem
      have h2 : K₀ ≤ (|K₀| / 2) * t := by
        have hk : K₀ ≤ |K₀| := le_abs_self _
        have hhalf : |K₀| ≤ (|K₀| / 2) * t := by nlinarith [abs_nonneg K₀]
        exact hk.trans hhalf
      calc |Real.pvLogIntegral t| ≤ (|K₀| / 2) * t := h1.trans h2
        _ ≤ max C₁ (|K₀| / 2) * t := by gcongr; exact le_max_right _ _
  calc |primeCountingStd t - Real.pvLogIntegral t|
      ≤ |primeCountingStd t| + |Real.pvLogIntegral t| := abs_sub _ _
    _ ≤ 2 * t + max C₁ (|K₀| / 2) * t := add_le_add hstd hli
    _ = C * t := by dsimp only [C]; ring

/-- Integrability of the Abel-summation remainder integrand $t^{-s-1}(\pi(t) - \mathrm{li}(t))$
on $(x, \infty)$ for $\mathrm{Re}(s) > 1$ and $x \ge 2$. -/
theorem integrableOn_Ioi_cpow_neg_sub_one_mul_remainder {s : ℂ} (hs : 1 < s.re) {x : ℝ}
    (hx : 2 ≤ x) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (Ioi x) := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_abs_primeCountingStd_sub_pvLogIntegral_le_mul_self
  have hx_pos : 0 < x := by linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (-s.re)) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) hx_pos).const_mul C
  have hunion : Ioi x = ⋃ n : ℕ, Ioc x (x + (n : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - x)
      exact ⟨n, ht, by linarith⟩
    · rintro ⟨_, ht, _⟩
      exact ht
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (volume.restrict (Ioi x)) := by
    rw [hunion, aestronglyMeasurable_iUnion_iff]
    intro n
    exact (integrableOn_cpow_neg_sub_one_mul_remainder (s := s) hx
      (by linarith)).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht_pos : 0 < t := hx_pos.trans ht
  have ht2 : 2 ≤ t := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, neg_re, one_re,
    Complex.norm_real, Real.norm_eq_abs]
  calc t ^ (-s.re - 1) * |primeCountingStd t - Real.pvLogIntegral t|
      ≤ t ^ (-s.re - 1) * (C * t) :=
        mul_le_mul_of_nonneg_left (hbd t ht2) (Real.rpow_nonneg ht_pos.le _)
    _ = C * (t ^ (-s.re - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = C * t ^ (-s.re) := by
        rw [← Real.rpow_add ht_pos, show (-s.re - 1) + 1 = -s.re by ring]

/-- Convergence of the partial prime sum $\sum_{p \le y} p^{-s}$ to `PaperLib.Complex.primeZeta s`
as $y \to \infty$ when $1 < \mathrm{Re}(s)$. -/
lemma tendsto_partialPrimeSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun y : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) atTop
      (𝓝 (PaperLib.Complex.primeZeta s)) := by
  rw [PaperLib.Complex.primeZeta_eq_tsum_ite]
  have hsum_ite : Summable (fun n : ℕ ↦ if n.Prime then (n : ℂ) ^ (-s) else 0) := by
    have hsub : Summable (fun p : {n : ℕ // n.Prime} ↦ (p : ℂ) ^ (-s)) :=
      PaperLib.Complex.summable_prime_cpow_neg_iff.mpr hs
    have hind : Summable ({n : ℕ | n.Prime}.indicator (fun n : ℕ ↦ (n : ℂ) ^ (-s))) :=
      summable_subtype_iff_indicator.mp hsub
    have heq : ({n : ℕ | n.Prime}.indicator (fun n : ℕ ↦ (n : ℂ) ^ (-s))) =
        fun n : ℕ ↦ if n.Prime then (n : ℂ) ^ (-s) else 0 := by
      ext n
      simp [Set.indicator_apply]
    rwa [heq] at hind
  have hlim_nat : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      if n.Prime then (n : ℂ) ^ (-s) else 0) atTop
      (𝓝 (∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0)) :=
    (hsum_ite.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hfloor : Tendsto (fun y : ℝ ↦ ⌊y⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ), fun _ hy ↦ Nat.le_floor hy⟩
  have heq : (fun y : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) =
      fun y : ℝ ↦ ∑ n ∈ Finset.range (⌊y⌋₊ + 1), if n.Prime then (n : ℂ) ^ (-s) else 0 := by
    ext y
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  rw [heq]
  exact hlim_nat.comp hfloor

private lemma tendsto_boundary_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun y : ℝ ↦ ((primeCountingStd y - Real.pvLogIntegral y : ℝ) : ℂ) * (y : ℂ) ^ (-s))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_primeCountingStd_sub_pvLogIntegral_le_mul_self
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun y : ℝ ↦ C * y ^ (1 - s.re)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, neg_re]
    calc |primeCountingStd y - Real.pvLogIntegral y| * y ^ (-s.re)
        ≤ (C * y) * y ^ (-s.re) := mul_le_mul_of_nonneg_right (hbd y hy) (by positivity)
      _ = C * (y ^ (1 : ℝ) * y ^ (-s.re)) := by rw [Real.rpow_one]; ring
      _ = C * y ^ (1 - s.re) := by rw [← Real.rpow_add hy_pos, sub_eq_add_neg]
  · have hlim : Tendsto (fun y : ℝ ↦ y ^ (1 - s.re)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hs)
    simpa using hlim.const_mul C

/-- **Eq (12) on the classical convergence half-plane $\mathrm{Re}(s) > 1$** (standard $\pi(x)$):
$$P(s) = \sum_{p \le x} p^{-s} + E_1((s - 1)\log x) - \frac{\pi(x) - \mathrm{li}(x)}{x^s}
  + s \int_x^\infty t^{-s-1}(\pi(t) - \mathrm{li}(t))\,dt \qquad (x \ge 2).$$ -/
theorem primeZeta_eq_partial_add_expIntegralE1_sub_boundary_add_integral {s : ℂ} (hs : 1 < s.re)
    {x : ℝ} (hx : 2 ≤ x) :
    PaperLib.Complex.primeZeta s =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hint := integrableOn_Ioi_cpow_neg_sub_one_mul_remainder hs hx
  have h_lhs_lim :
      Tendsto (fun y : ℝ ↦
          ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) +
            Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ)) -
            ((primeCountingStd y - Real.pvLogIntegral y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) -
          ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
            Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
            ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)))
        atTop
        (𝓝 (PaperLib.Complex.primeZeta s -
          ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
            Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
            ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)))) := by
    have h1 := ((tendsto_partialPrimeSum_of_one_lt_re hs).add
      (tendsto_expIntegralE1_sub_one_mul_log hs)).sub
      (tendsto_boundary_zero_of_one_lt_re hs)
    rw [add_zero, sub_zero] at h1
    exact h1.sub tendsto_const_nhds
  have h_rhs_lim :
      Tendsto (fun y : ℝ ↦ s * ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
        atTop
        (𝓝 (s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))) := by
    have h_int :
        Tendsto (fun y : ℝ ↦ ∫ t in x..y, (t : ℂ) ^ (-s - 1) *
            ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
          atTop
          (𝓝 (∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
            ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hint tendsto_id
    have h_ev_int :
        (fun y : ℝ ↦ ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) *
            ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) =ᶠ[atTop]
          fun y : ℝ ↦ ∫ t in x..y, (t : ℂ) ^ (-s - 1) *
            ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
      filter_upwards [eventually_ge_atTop x] with y hy
      rw [intervalIntegral.integral_of_le hy]
    exact (h_int.congr' h_ev_int.symm).const_mul s
  have h_ev :
      (fun y : ℝ ↦
        ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℂ) ^ (-s)) +
            Complex.expIntegralE1 ((s - 1) * (Real.log y : ℂ)) -
            ((primeCountingStd y - Real.pvLogIntegral y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) -
          ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
            Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
            ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s))) =ᶠ[atTop]
        fun y : ℝ ↦ s * ∫ t in Ioc x y, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact finite_interval_abel_pvLogIntegral_eq hs1 hx hy
  have heq := tendsto_nhds_unique (h_lhs_lim.congr' h_ev) h_rhs_lim
  exact sub_eq_iff_eq_add'.mp heq

end Papers.arxiv_2603_25076
