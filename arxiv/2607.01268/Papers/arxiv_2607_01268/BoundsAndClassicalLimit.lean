module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray,
   "Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential
   Functions", arXiv:2607.01268 (v1), https://arxiv.org/abs/2607.01268v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01268.IntegralRep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Error Bounds and Classical Exponential Limit

Formalization of Sections 7 and 8 of Artatrana Suna and Prasanta Kumar Ray,
*"Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions"*
(`arXiv:2607.01268v1`), under standard Lean axioms:

1. **Two-sided bounds on the normalized remainder**: exact threshold identity
   $T_{n, 1/(n+1)}[e_{1/(n+1)}](u) = 1$ (`degNormRemainder_eq_one_of_inv_nat`), four-regime
   two-sided bounds comparing $T_{n, \lambda}[e_\lambda](u)$ with $1$ and
   $(1 + \lambda u)^{1/\lambda - n - 1}$ (`degNormRemainder_bounds_of_pos_of_lt`,
   `degNormRemainder_bounds_of_pos_of_gt`, `degNormRemainder_bounds_of_neg_of_lt`,
   `degNormRemainder_bounds_of_neg_of_gt`), and pointwise sharpness at the origin
   (`degNormRemainder_bounds_sharp_at_zero`).
2. **Truncation error bounds for the degenerate exponential**: two-sided bounds for
   $R_{n, \lambda}[e_\lambda](u)$ in the regime $\lambda \in (0, 1/(n+1))$ across $u > 0$,
   $u \in (-1/\lambda, 0)$ with $n$ odd, and $u \in (-1/\lambda, 0)$ with $n$ even
   (`degExpRemainder_bounds_of_pos`, `degExpRemainder_bounds_of_neg_of_odd`,
   `degExpRemainder_bounds_of_neg_of_even`).
3. **Classical exponential limit and strict monotonicity**: definition and origin normalization of
   the classical normalized remainder $T_n[e^u]$ (`classicalNormRemainder`), dominated-convergence
   proof of $\lim_{\lambda \to 0^+} T_{n, \lambda}[e_\lambda](u) = T_n[e^u]$
   (`tendsto_degNormRemainder_nhdsGT_zero`), strict monotonicity on $(-1/\lambda, \infty)$ for
   $\lambda \in (0, 1/(n+1))$ (`strictMonoOn_degNormRemainder_of_mem_Ioo`), and the bundled theorem
   (`classical_limit_and_strictMono`).
4. **Concrete benchmark evaluations**: explicit affine evaluation at $n = 0, \lambda = 1/2$
   (`degNormRemainder_zero_half_eq`) and exceptional-set positivity witness at $n = 1, \lambda = 1$
   (`degNormRemainder_exceptional_one_one_pos`).

## Main declarations

* `degNormRemainder_eq_one_of_inv_nat`, `degNormRemainder_bounds_of_pos_of_lt`,
  `degNormRemainder_bounds_of_pos_of_gt`, `degNormRemainder_bounds_of_neg_of_lt`,
  `degNormRemainder_bounds_of_neg_of_gt`, `degNormRemainder_bounds_sharp_at_zero`.
* `degExpRemainder_bounds_of_pos`, `degExpRemainder_bounds_of_neg_of_odd`,
  `degExpRemainder_bounds_of_neg_of_even`.
* `classicalNormRemainder`, `classicalNormRemainder_def`, `classicalNormRemainder_zero`.
* `tendsto_degNormRemainder_nhdsGT_zero`, `strictMonoOn_degNormRemainder_of_mem_Ioo`,
  `classical_limit_and_strictMono`.
* `degNormRemainder_zero_half_eq`, `degNormRemainder_exceptional_one_one_pos`.

## Source correspondence

* `normalized_remainder_of_degenerate_exponential.tex`
  (`arXiv:2607.01268v1`, Sections 7–8):
  - Section 7, `\label{thm:bounds}`: `degNormRemainder_eq_one_of_inv_nat`,
    `degNormRemainder_bounds_of_pos_of_lt`, `degNormRemainder_bounds_of_pos_of_gt`,
    `degNormRemainder_bounds_of_neg_of_lt`, `degNormRemainder_bounds_of_neg_of_gt`,
    `degNormRemainder_bounds_sharp_at_zero`.
  - Section 7, `\label{cor:truncation-error}`: `degExpRemainder_bounds_of_pos`,
    `degExpRemainder_bounds_of_neg_of_odd`, `degExpRemainder_bounds_of_neg_of_even`.
  - Section 8, `\label{thm:classical-limit}`: `classicalNormRemainder`,
    `tendsto_degNormRemainder_nhdsGT_zero`, `strictMonoOn_degNormRemainder_of_mem_Ioo`,
    `classical_limit_and_strictMono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01268

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat Topology

/-! ### Section 7: Sharp Error Bounds for Normalized and Truncation Remainders -/

private lemma integral_one_sub_pow (n : ℕ) :
    ∫ v in (0 : ℝ)..1, (1 - v) ^ n = 1 / (n + 1 : ℝ) := by
  have h := integral_pow_mul_one_sub_pow 0 n
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add] at h
  rw [h, Nat.factorial_succ]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp [hn, hfn]

private lemma exp_pos_of_lt {n : ℕ} {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < 1 / (n + 1 : ℝ)) : 0 < 1 / lam - n - 1 := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  rw [lt_div_iff₀ hn_pos] at hlam_lt
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, zero_add, lt_div_iff₀ hlam_pos]
  linarith

private lemma exp_neg_of_gt {n : ℕ} {lam : ℝ} (hlam_gt : 1 / (n + 1 : ℝ) < lam) :
    1 / lam - n - 1 < 0 := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr hn_pos) hlam_gt
  rw [div_lt_iff₀ hn_pos] at hlam_gt
  rw [sub_lt_zero, sub_lt_iff_lt_add, div_lt_iff₀ hlam_pos]
  linarith

private lemma degNormRemainder_bounds_of_integrand_bounds {n : ℕ} {lam u L U : ℝ}
    (hlam : 0 < lam) (hu : -1 / lam < u)
    (hbound : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      L ≤ (1 + lam * u * v) ^ (1 / lam - n - 1) ∧
        (1 + lam * u * v) ^ (1 / lam - n - 1) ≤ U) :
    L ≤ degNormRemainder n lam u ∧ degNormRemainder n lam u ≤ U := by
  have hint_cont :
      ContinuousOn (fun v ↦ (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1))
        (Set.Icc 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact ContinuousOn.rpow_const (by fun_prop) fun v hv ↦
      Or.inl (Real.one_add_mul_pos_of_mem_Ioi hlam hu hv).ne'
  have hint_int :
      IntervalIntegrable (fun v ↦ (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1))
        volume 0 1 :=
    hint_cont.intervalIntegrable_of_Icc zero_le_one
  have hL_int : IntervalIntegrable (fun v : ℝ ↦ L * (1 - v) ^ n) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  have hU_int : IntervalIntegrable (fun v : ℝ ↦ U * (1 - v) ^ n) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  have hlow := intervalIntegral.integral_mono_on zero_le_one hL_int hint_int fun v hv ↦ by
    have h1v : 0 ≤ (1 - v) ^ n := pow_nonneg (sub_nonneg.mpr hv.2) n
    calc
      L * (1 - v) ^ n = (1 - v) ^ n * L := mul_comm _ _
      _ ≤ (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1) :=
        mul_le_mul_of_nonneg_left (hbound v hv).1 h1v
  have hhigh := intervalIntegral.integral_mono_on zero_le_one hint_int hU_int fun v hv ↦ by
    have h1v : 0 ≤ (1 - v) ^ n := pow_nonneg (sub_nonneg.mpr hv.2) n
    calc
      (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)
          ≤ (1 - v) ^ n * U := mul_le_mul_of_nonneg_left (hbound v hv).2 h1v
      _ = U * (1 - v) ^ n := mul_comm _ _
  rw [intervalIntegral.integral_const_mul, integral_one_sub_pow] at hlow hhigh
  rw [degNormRemainder_def]
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hn_ne : (n + 1 : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hlow hn_pos.le
    have hL_eq : (n + 1 : ℝ) * (L * (1 / (n + 1 : ℝ))) = L := by field_simp [hn_ne]
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hhigh hn_pos.le
    have hU_eq : (n + 1 : ℝ) * (U * (1 / (n + 1 : ℝ))) = U := by field_simp [hn_ne]
    linarith

/-- At the critical threshold $\lambda = 1 / (n + 1)$, the normalized degenerate remainder is
identically equal to $1$. -/
theorem degNormRemainder_eq_one_of_inv_nat {n : ℕ} {lam : ℝ}
    (hlam : lam = 1 / (n + 1 : ℝ)) :
    ∀ u : ℝ, degNormRemainder n lam u = 1 := by
  intro u
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hexp : 1 / lam - n - 1 = 0 := by
    rw [hlam, one_div_one_div]
    ring
  rw [degNormRemainder_def]
  simp only [hexp, Real.rpow_zero, mul_one, integral_one_sub_pow]
  field_simp [hn]

/-- Two-sided bounds $1 \le T_{n, \lambda}[e_\lambda](u) \le (1 + \lambda u)^{1/\lambda - n - 1}$
for $u > 0$ in the subcritical regime $0 < \lambda < 1/(n+1)$. -/
theorem degNormRemainder_bounds_of_pos_of_lt {n : ℕ} {lam u : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (n + 1 : ℝ)) (hu : 0 < u) :
    1 ≤ degNormRemainder n lam u ∧
      degNormRemainder n lam u ≤ (1 + lam * u) ^ (1 / lam - n - 1) := by
  have hu_gt : -1 / lam < u := lt_trans (div_neg_of_neg_of_pos (by norm_num) hlam_pos) hu
  have hexp : 0 ≤ 1 / lam - n - 1 := (exp_pos_of_lt hlam_pos hlam_lt).le
  refine degNormRemainder_bounds_of_integrand_bounds hlam_pos hu_gt fun v hv ↦ ?_
  have h1 : 1 ≤ 1 + lam * u * v :=
    le_add_of_nonneg_right (mul_nonneg (mul_pos hlam_pos hu).le hv.1)
  have h2 : 1 + lam * u * v ≤ 1 + lam * u := by
    have hmul : lam * u * v ≤ lam * u * 1 :=
      mul_le_mul_of_nonneg_left hv.2 (mul_pos hlam_pos hu).le
    linarith
  refine ⟨?_, Real.rpow_le_rpow (zero_le_one.trans h1) h2 hexp⟩
  simpa using Real.rpow_le_rpow zero_le_one h1 hexp

/-- Two-sided bounds $(1 + \lambda u)^{1/\lambda - n - 1} \le T_{n, \lambda}[e_\lambda](u) \le 1$
for $u > 0$ in the supercritical regime $\lambda > 1/(n+1)$. -/
theorem degNormRemainder_bounds_of_pos_of_gt {n : ℕ} {lam u : ℝ}
    (hlam_gt : 1 / (n + 1 : ℝ) < lam) (hu : 0 < u) :
    (1 + lam * u) ^ (1 / lam - n - 1) ≤ degNormRemainder n lam u ∧
      degNormRemainder n lam u ≤ 1 := by
  have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr (by positivity)) hlam_gt
  have hu_gt : -1 / lam < u := lt_trans (div_neg_of_neg_of_pos (by norm_num) hlam_pos) hu
  have hexp : 1 / lam - n - 1 ≤ 0 := (exp_neg_of_gt hlam_gt).le
  refine degNormRemainder_bounds_of_integrand_bounds hlam_pos hu_gt fun v hv ↦ ?_
  have h1 : 1 ≤ 1 + lam * u * v :=
    le_add_of_nonneg_right (mul_nonneg (mul_pos hlam_pos hu).le hv.1)
  have h2 : 1 + lam * u * v ≤ 1 + lam * u := by
    have hmul : lam * u * v ≤ lam * u * 1 :=
      mul_le_mul_of_nonneg_left hv.2 (mul_pos hlam_pos hu).le
    linarith
  refine ⟨Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h1) h2 hexp, ?_⟩
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1 hexp

/-- Two-sided bounds $(1 + \lambda u)^{1/\lambda - n - 1} \le T_{n, \lambda}[e_\lambda](u) \le 1$
for $u \in (-1/\lambda, 0)$ in the subcritical regime $0 < \lambda < 1/(n+1)$. -/
theorem degNormRemainder_bounds_of_neg_of_lt {n : ℕ} {lam u : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (n + 1 : ℝ))
    (hu_gt : -1 / lam < u) (hu_lt : u < 0) :
    (1 + lam * u) ^ (1 / lam - n - 1) ≤ degNormRemainder n lam u ∧
      degNormRemainder n lam u ≤ 1 := by
  have hexp : 0 ≤ 1 / lam - n - 1 := (exp_pos_of_lt hlam_pos hlam_lt).le
  have h1u_pos : 0 < 1 + lam * u := by
    simpa using Real.one_add_mul_pos_of_mem_Ioi hlam_pos hu_gt (Set.right_mem_Icc.mpr zero_le_one)
  refine degNormRemainder_bounds_of_integrand_bounds hlam_pos hu_gt fun v hv ↦ ?_
  have hlu_neg : lam * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hu_lt.le
  have h1 : 1 + lam * u ≤ 1 + lam * u * v := by
    have hmul : lam * u * 1 ≤ lam * u * v := mul_le_mul_of_nonpos_left hv.2 hlu_neg
    linarith
  have h2 : 1 + lam * u * v ≤ 1 := by
    have hmul : lam * u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlu_neg hv.1
    linarith
  refine ⟨Real.rpow_le_rpow h1u_pos.le h1 hexp, ?_⟩
  simpa using Real.rpow_le_rpow (h1u_pos.le.trans h1) h2 hexp

/-- Two-sided bounds $1 \le T_{n, \lambda}[e_\lambda](u) \le (1 + \lambda u)^{1/\lambda - n - 1}$
for $u \in (-1/\lambda, 0)$ in the supercritical regime $\lambda > 1/(n+1)$. -/
theorem degNormRemainder_bounds_of_neg_of_gt {n : ℕ} {lam u : ℝ}
    (hlam_gt : 1 / (n + 1 : ℝ) < lam) (hu_gt : -1 / lam < u) (hu_lt : u < 0) :
    1 ≤ degNormRemainder n lam u ∧
      degNormRemainder n lam u ≤ (1 + lam * u) ^ (1 / lam - n - 1) := by
  have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr (by positivity)) hlam_gt
  have hexp : 1 / lam - n - 1 ≤ 0 := (exp_neg_of_gt hlam_gt).le
  have h1u_pos : 0 < 1 + lam * u := by
    simpa using Real.one_add_mul_pos_of_mem_Ioi hlam_pos hu_gt (Set.right_mem_Icc.mpr zero_le_one)
  refine degNormRemainder_bounds_of_integrand_bounds hlam_pos hu_gt fun v hv ↦ ?_
  have hlu_neg : lam * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hu_lt.le
  have h1 : 1 + lam * u ≤ 1 + lam * u * v := by
    have hmul : lam * u * 1 ≤ lam * u * v := mul_le_mul_of_nonpos_left hv.2 hlu_neg
    linarith
  have h2 : 1 + lam * u * v ≤ 1 := by
    have hmul : lam * u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlu_neg hv.1
    linarith
  refine ⟨?_, Real.rpow_le_rpow_of_nonpos h1u_pos h1 hexp⟩
  simpa using Real.rpow_le_rpow_of_nonpos (h1u_pos.trans_le h1) h2 hexp

/-- Pointwise sharpness of the two-sided bounds at the origin $u = 0$. -/
theorem degNormRemainder_bounds_sharp_at_zero (n : ℕ) (lam : ℝ) :
    degNormRemainder n lam 0 = 1 ∧ (1 + lam * 0) ^ (1 / lam - n - 1) = 1 := by
  simp

private lemma degFallingFactorial_one_succ_div_pos (n : ℕ) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (n + 1 : ℝ)) :
    0 < degFallingFactorial (1 : ℝ) (n + 1) lam / ((n + 1)! : ℝ) := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hlt : ((n + 1 - 1 : ℕ) : ℝ) * lam < 1 := by
    rw [Nat.add_sub_cancel]
    have hle : (n : ℝ) * lam ≤ (n + 1 : ℝ) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam_pos.le
    have hlt' : (n + 1 : ℝ) * lam < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hn_pos).mp hlam_lt
    exact hle.trans_lt hlt'
  exact div_pos (degFallingFactorial_one_pos hlt) (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))

/-- Explicit two-sided truncation-error bounds for $R_{n, \lambda}[e_\lambda](u)$ when $u > 0$
and $0 < \lambda < 1/(n+1)$. -/
theorem degExpRemainder_bounds_of_pos {n : ℕ} {lam u : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (n + 1 : ℝ)) (hu : 0 < u) :
    degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) ≤
        degExpRemainder n lam u ∧
      degExpRemainder n lam u ≤
        degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) *
          (1 + lam * u) ^ (1 / lam - n - 1) := by
  have hu_gt : -1 / lam < u := lt_trans (div_neg_of_neg_of_pos (by norm_num) hlam_pos) hu
  have hc_pos : 0 < degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) :=
    mul_pos (degFallingFactorial_one_succ_div_pos n hlam_pos hlam_lt) (pow_pos hu (n + 1))
  obtain ⟨hlow, hhigh⟩ := degNormRemainder_bounds_of_pos_of_lt hlam_pos hlam_lt hu
  rw [degExpRemainder_eq_mul_degNormRemainder n hlam_pos hu_gt]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hlow hc_pos.le,
    mul_le_mul_of_nonneg_left hhigh hc_pos.le⟩

/-- Explicit two-sided truncation-error bounds for $R_{n, \lambda}[e_\lambda](u)$ when
$u \in (-1/\lambda, 0)$, $0 < \lambda < 1/(n+1)$, and $n$ is odd. -/
theorem degExpRemainder_bounds_of_neg_of_odd {n : ℕ} {lam u : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (n + 1 : ℝ))
    (hu_gt : -1 / lam < u) (hu_lt : u < 0) (hn : Odd n) :
    degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) *
        (1 + lam * u) ^ (1 / lam - n - 1) ≤
        degExpRemainder n lam u ∧
      degExpRemainder n lam u ≤
        degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) := by
  have hc_nonneg : 0 ≤ degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) :=
    mul_nonneg (degFallingFactorial_one_succ_div_pos n hlam_pos hlam_lt).le
      (hn.add_one.pow_nonneg u)
  obtain ⟨hlow, hhigh⟩ := degNormRemainder_bounds_of_neg_of_lt hlam_pos hlam_lt hu_gt hu_lt
  rw [degExpRemainder_eq_mul_degNormRemainder n hlam_pos hu_gt]
  exact ⟨mul_le_mul_of_nonneg_left hlow hc_nonneg,
    by simpa using mul_le_mul_of_nonneg_left hhigh hc_nonneg⟩

/-- Explicit two-sided truncation-error bounds for $R_{n, \lambda}[e_\lambda](u)$ when
$u \in (-1/\lambda, 0)$, $0 < \lambda < 1/(n+1)$, and $n$ is even. -/
theorem degExpRemainder_bounds_of_neg_of_even {n : ℕ} {lam u : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (n + 1 : ℝ))
    (hu_gt : -1 / lam < u) (hu_lt : u < 0) (hn : Even n) :
    degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) ≤
        degExpRemainder n lam u ∧
      degExpRemainder n lam u ≤
        degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) *
          (1 + lam * u) ^ (1 / lam - n - 1) := by
  have hc_nonpos : degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (degFallingFactorial_one_succ_div_pos n hlam_pos hlam_lt).le
      (hn.add_one.pow_neg hu_lt).le
  obtain ⟨hlow, hhigh⟩ := degNormRemainder_bounds_of_neg_of_lt hlam_pos hlam_lt hu_gt hu_lt
  rw [degExpRemainder_eq_mul_degNormRemainder n hlam_pos hu_gt]
  exact ⟨by simpa using mul_le_mul_of_nonpos_left hhigh hc_nonpos,
    mul_le_mul_of_nonpos_left hlow hc_nonpos⟩

/-! ### Section 8: Classical Exponential Limit and Strict Monotonicity -/

/-- The classical normalized exponential remainder
$T_n[e^u] = (n + 1) \int_0^1 (1 - v)^n e^{u v}\,\mathrm{d}v$. -/
noncomputable def classicalNormRemainder (n : ℕ) (u : ℝ) : ℝ :=
  (n + 1 : ℝ) * ∫ v in (0 : ℝ)..1, (1 - v) ^ n * Real.exp (u * v)

/-- Definitional formula for `classicalNormRemainder`. -/
theorem classicalNormRemainder_def (n : ℕ) (u : ℝ) :
    classicalNormRemainder n u =
      (n + 1 : ℝ) * ∫ v in (0 : ℝ)..1, (1 - v) ^ n * Real.exp (u * v) :=
  rfl

/-- Origin normalization $T_n[e^0] = 1$. -/
@[simp, grind =]
theorem classicalNormRemainder_zero (n : ℕ) :
    classicalNormRemainder n 0 = 1 := by
  rw [classicalNormRemainder_def]
  simp only [zero_mul, Real.exp_zero, mul_one, integral_one_sub_pow]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]

private lemma three_fourths_le_one_add_mul {lam lam₀ u v : ℝ} (hlam : 0 < lam)
    (hlam_le : lam ≤ lam₀) (hlam₀_le : lam₀ ≤ 1 / (4 * |u| + 1)) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (3 / 4 : ℝ) ≤ 1 + lam * u * v := by
  have hlu : lam * |u| ≤ 1 / 4 := by
    have h1 : lam * |u| ≤ lam₀ * |u| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg u)
    have h2 : lam₀ * |u| ≤ 1 / (4 * |u| + 1) * |u| :=
      mul_le_mul_of_nonneg_right hlam₀_le (abs_nonneg u)
    have h3 : 1 / (4 * |u| + 1) * |u| ≤ 1 / 4 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h1.trans (h2.trans h3)
  have hneg : -lam * |u| ≤ lam * u * v := by
    have huv : -|u| ≤ u * v := by
      rcases le_total 0 u with hu0 | hu0
      · have h1 : -|u| ≤ 0 := neg_nonpos.mpr (abs_nonneg u)
        exact h1.trans (mul_nonneg hu0 hv.1)
      · rw [abs_of_nonpos hu0, neg_neg]
        simpa using mul_le_mul_of_nonpos_left hv.2 hu0
    calc
      -lam * |u| = lam * (-|u|) := by ring
      _ ≤ lam * (u * v) := mul_le_mul_of_nonneg_left huv hlam.le
      _ = lam * u * v := by ring
  linarith

private lemma integrand_rpow_le_dom {n : ℕ} {lam lam₀ u v : ℝ} (hlam : 0 < lam)
    (hlam_le : lam ≤ lam₀) (hlam₀_le : lam₀ ≤ 1 / (4 * |u| + 1)) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)‖ ≤
      (4 / 3 : ℝ) ^ (n + 1) * Real.exp |u| := by
  have h34 : (3 / 4 : ℝ) ≤ 1 + lam * u * v :=
    three_fourths_le_one_add_mul hlam hlam_le hlam₀_le hv
  have hs_pos : 0 < 1 + lam * u * v := by linarith
  have hexp_eq : 1 / lam - n - 1 = 1 / lam + (-(n + 1 : ℝ)) := by ring
  have hrpow_split :
      (1 + lam * u * v) ^ (1 / lam - n - 1) =
        (1 + lam * u * v) ^ (1 / lam) * (1 + lam * u * v) ^ (-(n + 1 : ℝ)) := by
    rw [hexp_eq, Real.rpow_add hs_pos]
  have hpart1 : (1 + lam * u * v) ^ (1 / lam) ≤ Real.exp |u| := by
    rw [Real.rpow_def_of_pos hs_pos, Real.exp_le_exp]
    have hlog : Real.log (1 + lam * u * v) ≤ lam * u * v := by
      have h := Real.log_le_sub_one_of_pos hs_pos
      linarith
    have h1 : Real.log (1 + lam * u * v) * (1 / lam) ≤ (lam * u * v) * (1 / lam) :=
      mul_le_mul_of_nonneg_right hlog (one_div_pos.mpr hlam).le
    have h2 : (lam * u * v) * (1 / lam) = u * v := by
      field_simp [hlam.ne']
    have h3 : u * v ≤ |u| := by
      calc
        u * v ≤ |u * v| := le_abs_self _
        _ = |u| * |v| := abs_mul u v
        _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)
          (abs_nonneg u)
        _ = |u| := mul_one _
    exact h1.trans (h2.trans_le h3)
  have hpart2 : (1 + lam * u * v) ^ (-(n + 1 : ℝ)) ≤ (4 / 3 : ℝ) ^ (n + 1) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 3 / 4) h34
      (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ n + 1))
    have h2 : (3 / 4 : ℝ) ^ (-(n + 1 : ℝ)) = (4 / 3 : ℝ) ^ (n + 1) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4), ← Real.rpow_natCast,
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    exact h1.trans_eq h2
  have h1v_nonneg : 0 ≤ (1 - v) ^ n := pow_nonneg (sub_nonneg.mpr hv.2) n
  have h1v_le : (1 - v) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1])
  have hrpow_pos : 0 < (1 + lam * u * v) ^ (1 / lam - n - 1) :=
    Real.rpow_pos_of_pos hs_pos _
  rw [Real.norm_of_nonneg (mul_nonneg h1v_nonneg hrpow_pos.le), hrpow_split]
  calc
    (1 - v) ^ n * ((1 + lam * u * v) ^ (1 / lam) * (1 + lam * u * v) ^ (-(n + 1 : ℝ)))
        ≤ 1 * (Real.exp |u| * (4 / 3 : ℝ) ^ (n + 1)) :=
          mul_le_mul h1v_le
            (mul_le_mul hpart1 hpart2 (Real.rpow_pos_of_pos hs_pos (-(n + 1 : ℝ))).le
              (Real.exp_pos |u|).le)
            (hrpow_split ▸ hrpow_pos.le) zero_le_one
    _ = (4 / 3 : ℝ) ^ (n + 1) * Real.exp |u| := by ring

/-- Classical exponential limit $\lim_{\lambda \to 0^+} T_{n, \lambda}[e_\lambda](u) = T_n[e^u]$
for every $n \in \mathbb{N}$ and $u \in \mathbb{R}$. -/
theorem tendsto_degNormRemainder_nhdsGT_zero (n : ℕ) (u : ℝ) :
    Filter.Tendsto (fun lam ↦ degNormRemainder n lam u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (classicalNormRemainder n u)) := by
  simp_rw [degNormRemainder_def, classicalNormRemainder_def,
    intervalIntegral.integral_of_le zero_le_one]
  refine Tendsto.const_mul (n + 1 : ℝ) ?_
  let lam₀ : ℝ := min (1 / (4 * (n + 2 : ℝ))) (1 / (4 * |u| + 1))
  have hlam₀_pos : 0 < lam₀ := by positivity
  have hlam₀_le : lam₀ ≤ 1 / (4 * |u| + 1) := min_le_right _ _
  have hIoc_mem : Set.Ioc 0 lam₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    refine Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlam₀_pos))) ?_
    intro lam ⟨h1, h2⟩
    exact ⟨h1, h2.le⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun lam v ↦ (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)
  let bound : ℝ → ℝ := fun _ ↦ (4 / 3 : ℝ) ^ (n + 1) * Real.exp |u|
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun v ↦ (1 - v) ^ n * Real.exp (u * v)) bound ?_ ?_ ?_ ?_
  · filter_upwards [hIoc_mem] with lam ⟨hlam_pos, hlam_le⟩
    have hcont : ContinuousOn (F lam) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun v hv ↦ Or.inl ?_
      have h34 := three_fourths_le_one_add_mul hlam_pos hlam_le hlam₀_le hv
      linarith
    exact (hcont.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_set
      Ioc_subset_Icc_self
  · filter_upwards [hIoc_mem] with lam ⟨hlam_pos, hlam_le⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact integrand_rpow_le_dom hlam_pos hlam_le hlam₀_le (Ioc_subset_Icc_self hv)
  · exact integrable_const _
  · filter_upwards with v
    have hpos_ev : ∀ᶠ lam in nhds (0 : ℝ), 0 < 1 + lam * (u * v) := by
      have hc : Continuous (fun lam : ℝ ↦ (1 : ℝ) + lam * (u * v)) := by fun_prop
      have ht1 : Filter.Tendsto (fun lam : ℝ ↦ (1 : ℝ) + lam * (u * v)) (nhds 0) (nhds 1) := by
        simpa using hc.tendsto 0
      exact ht1.eventually (Ioi_mem_nhds zero_lt_one)
    have hexp_deg :
        Filter.Tendsto (fun lam ↦ Real.expDeg lam (u * v))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (u * v))) :=
      Real.tendsto_expDeg_nhdsGT_zero (u * v)
    have hrpow_neg :
        Filter.Tendsto (fun lam : ℝ ↦ (1 + lam * (u * v)) ^ (-(n + 1 : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hca : ContinuousAt (fun lam : ℝ ↦ (1 + lam * (u * v)) ^ (-(n + 1 : ℝ))) 0 :=
        ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
      simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
    have hprod :
        Filter.Tendsto
          (fun lam ↦ (1 - v) ^ n * (Real.expDeg lam (u * v) *
            (1 + lam * (u * v)) ^ (-(n + 1 : ℝ))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - v) ^ n * Real.exp (u * v))) := by
      simpa using tendsto_const_nhds.mul (hexp_deg.mul hrpow_neg)
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hpos_ev] with lam hpos
    have hbase : 1 + lam * (u * v) = 1 + lam * u * v := by ring
    have hexp : 1 / lam - n - 1 = 1 / lam + (-(n + 1 : ℝ)) := by ring
    dsimp only [F]
    rw [Real.expDeg_def, hbase, ← Real.rpow_add (hbase ▸ hpos), ← hexp]

/-- Strict monotonicity of $u \mapsto T_{n, \lambda}[e_\lambda](u)$ on $(-1/\lambda, \infty)$
for every $n \in \mathbb{N}$ and $\lambda \in (0, 1/(n+1))$. -/
theorem strictMonoOn_degNormRemainder_of_mem_Ioo (n : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ))) :
    StrictMonoOn (degNormRemainder n lam) (Set.Ioi (-1 / lam)) := by
  rcases hlam with ⟨hlam_pos, hlam_lt⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-1 / lam))
    (contDiffOn_degNormRemainder n hlam_pos).continuousOn fun u hu ↦ ?_
  rw [isOpen_Ioi.interior_eq, Set.mem_Ioi] at hu
  rw [← iteratedDeriv_one, iteratedDeriv_degNormRemainder n 1 hlam_pos hu]
  have hpoch : (descPochhammer ℝ 1).eval (1 / lam - n - 1) = 1 / lam - n - 1 := by simp
  have hexp : 0 < 1 / lam - n - 1 := exp_pos_of_lt hlam_pos hlam_lt
  have hint :
      0 < ∫ v in (0 : ℝ)..1,
        v ^ 1 * (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1 - 1) :=
    integral_pow_mul_one_sub_pow_mul_rpow_pos hlam_pos hu 1 n (1 / lam - n - 1 - 1)
  have hint' :
      0 < ∫ v in (0 : ℝ)..1,
        v ^ 1 * (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1 - ((1 : ℕ) : ℝ)) := by
    simpa using hint
  rw [hpoch, pow_one]
  exact mul_pos (mul_pos (mul_pos (by positivity) hexp) hlam_pos) hint'

/-- Combined classical limit and strict monotonicity theorem for $T_{n, \lambda}[e_\lambda]$. -/
theorem classical_limit_and_strictMono (n : ℕ) :
    (∀ u : ℝ, Filter.Tendsto (fun lam ↦ degNormRemainder n lam u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (classicalNormRemainder n u))) ∧
    (∀ lam ∈ Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)),
      StrictMonoOn (degNormRemainder n lam) (Set.Ioi (-1 / lam))) :=
  ⟨tendsto_degNormRemainder_nhdsGT_zero n,
    fun _ hlam ↦ strictMonoOn_degNormRemainder_of_mem_Ioo n hlam⟩

/-! ### Non-Vacuity and Concrete Benchmark Evaluations -/

/-- Exact affine evaluation $T_{0, 1/2}[e_{1/2}](u) = 1 + u / 4$ for all $u > -2$. -/
theorem degNormRemainder_zero_half_eq {u : ℝ} (hu : -2 < u) :
    degNormRemainder 0 (1 / 2) u = 1 + u / 4 := by
  have hu' : -1 / (1 / 2 : ℝ) < u := by linarith
  rw [degNormRemainder_def]
  have hexp : 1 / (1 / 2 : ℝ) - (0 : ℕ) - 1 = 1 := by norm_num
  have hcongr :
      (∫ v in (0 : ℝ)..1,
          (1 - v) ^ 0 * (1 + (1 / 2 : ℝ) * u * v) ^ (1 / (1 / 2 : ℝ) - (0 : ℕ) - 1)) =
        ∫ v in (0 : ℝ)..1, (1 + (u / 2) * v) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hpos := Real.one_add_mul_pos_of_mem_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hu' hv
    rw [hexp, pow_zero, one_mul, Real.rpow_def_of_pos hpos, mul_one, Real.exp_log hpos]
    ring
  have hint_id : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    simpa using integral_pow_mul_one_sub_pow 1 0
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const_mul, hint_id]
  simp only [Nat.cast_zero, zero_add, one_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]
  ring

/-- Non-vacuity and continuation witness at the exceptional parameter $\lambda = 1 \in \Lambda_1$:
$(1)_{2, 1} = 0$, $T_{1, 1}[e_1](0) = 1$, and $T_{1, 1}[e_1](u) > 0$ for all $u > -1$. -/
theorem degNormRemainder_exceptional_one_one_pos :
    (1 : ℝ) ∈ exceptionalSet 1 ∧
      degNormRemainder 1 1 0 = 1 ∧
      ∀ u > -1, 0 < degNormRemainder 1 1 u := by
  refine ⟨?_, degNormRemainder_zero 1 1, fun u hu ↦ ?_⟩
  · rw [mem_exceptionalSet_iff]
    exact ⟨1, le_rfl, le_rfl, by norm_num⟩
  · exact degNormRemainder_pos 1 zero_lt_one (by linarith)

end Papers.arxiv_2607_01268
