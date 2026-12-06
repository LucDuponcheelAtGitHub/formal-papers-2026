module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_01463.ProblemIAsymptotics
public import Papers.arxiv_2607_01463.ProblemINonzeroPoles

/-!
# Problem I: Main Mean Asymptotic Expansions and Leading-Order Variance

Complete assembly of the main asymptotic theorems for Problem I (keep all newly observed coupons,
waiting time $T_{N,d}$) in Doumas and Spektor (*Two Multi--Draw Coupon Collector models with
different retention rules*, `arXiv:2607.01463`, Sections 2, 3.1, and 5):

1. **Full asymptotic expansion of $\mathbb{E}[T_{N,d}]$ (`\label{thm:fullI}`, `\label{39}`)**:
   combining the $s = 0$ residue expansion (`neg_residue_keepAllIntegrand_zero_full_asymptotic`)
   with the exponential decay of nonzero-pole residues
   (`sum_residue_keepAllIntegrand_nonzero_isBigO_exp`) via the residue decomposition
   `ofReal_integral_keepAllTime_eq_neg_residue_sub_sum` to prove `fullI_asymptotic_expansion`.
2. **Four-term expansion (`\label{result}`, `\label{32}`) and special cases (`\label{cor:d1}`,
   `\label{rem:d3}`)**: `integral_keepAllTime_asymptotic_four_term`, `fullI_asymptotic_one`, and
   `fullI_asymptotic_three`.
3. **Leading-order variance (`\label{thm:varI}`, `\label{varI}`)**: combining the exact second
   moment residue decomposition (`ofReal_integral_keepAllTime_sq_eq_sum_keepAllPhi` and
   `sum_keepAllPhi_sq_eq_neg_residue_sub_sum`), the $s = 0$ double-pole residue expansion
   (`neg_residue_riceKernel_mul_keepAllPhi_sq_zero_asymptotic`), and the nonzero-pole exponential
   decay (`sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`) to prove
   $\mathrm{Var}[T_{N,d}] = \frac{\pi^2}{6}\frac{N^2}{d^2} + o(N^2)$
   (`variance_keepAllTime_isLittleO`, `tendsto_variance_keepAllTime_div`, and
   `variance_keepAllTime_isEquivalent`).

## Main declarations

- **Full expansion, four-term expansion, and special cases**:
  `Papers.«arxiv-2607.01463».fullI_asymptotic_expansion`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_asymptotic_four_term`,
  `Papers.«arxiv-2607.01463».fullI_asymptotic_one`,
  `Papers.«arxiv-2607.01463».fullI_asymptotic_three`.
- **Leading-order variance**:
  `Papers.«arxiv-2607.01463».variance_keepAllTime_isLittleO`,
  `Papers.«arxiv-2607.01463».tendsto_variance_keepAllTime_div`,
  `Papers.«arxiv-2607.01463».variance_keepAllTime_isEquivalent`.

## Source correspondence

- `d_CCP_03.tex`:
  - `\label{result}`, `\label{32}` (lines 673–684): `integral_keepAllTime_asymptotic_four_term`.
  - `\label{thm:fullI}`, `\label{39}` (lines 749–759): `fullI_asymptotic_expansion`.
  - `\label{rem:d3}` (lines 1116–1135): `fullI_asymptotic_three`.
  - `\label{cor:d1}` (lines 1171–1186): `fullI_asymptotic_one`.
  - `\label{thm:varI}`, `\label{varI}` (lines 1794–1815): `variance_keepAllTime_isLittleO`,
    `tendsto_variance_keepAllTime_div`, `variance_keepAllTime_isEquivalent`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Nat

namespace Papers.arxiv_2607_01463

/-! ### 1. Exponential Decay vs. Polynomial-Logarithmic Scales -/

private lemma one_le_log_natCast_main {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) h1

private lemma exp_neg_isBigO_pow_inv {A : ℝ} (hA : 0 < A) (K : ℕ) :
    (fun N : ℕ ↦ Real.exp (-A * (N : ℝ))) =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ K)⁻¹ := by
  have hAK_pos : 0 < A ^ K := pow_pos hA K
  have hlim0 : Tendsto (fun N : ℕ ↦ A ^ K * ((N : ℝ) ^ K * Real.exp (-A * (N : ℝ))))
      atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hA)).congr fun N ↦ by
        simp only [Function.comp_apply]
        have hpow : ((N : ℝ) * A) ^ K = A ^ K * (N : ℝ) ^ K := by ring
        have hexp : -((N : ℝ) * A) = -A * (N : ℝ) := by ring
        rw [hpow, hexp, mul_assoc]
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ K * Real.exp (-A * (N : ℝ))) atTop (𝓝 0) := by
    simpa [hAK_pos.ne'] using hlim0.const_mul (A ^ K)⁻¹
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.mp hlim) 1 zero_lt_one] with N hN1 hlt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), one_mul]
  calc Real.exp (-A * (N : ℝ))
      = ((N : ℝ) ^ K * Real.exp (-A * (N : ℝ))) * ((N : ℝ) ^ K)⁻¹ := by
        field_simp [hN_pos.ne']
    _ ≤ 1 * ((N : ℝ) ^ K)⁻¹ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
    _ = ((N : ℝ) ^ K)⁻¹ := one_mul _

private lemma exp_neg_isBigO_log_div_pow {A : ℝ} (hA : 0 < A) (K : ℕ) :
    (fun N : ℕ ↦ Real.exp (-A * (N : ℝ))) =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ K := by
  refine (exp_neg_isBigO_pow_inv hA K).trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop 3] with N hN3
  have hlog_ge := one_le_log_natCast_main hN3
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    div_eq_mul_inv]
  exact le_mul_of_one_le_left (by positivity) hlog_ge

private lemma exp_neg_isLittleO_sq {A : ℝ} (hA : 0 < A) :
    (fun N : ℕ ↦ Real.exp (-A * (N : ℝ))) =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (by positivity : (0 : ℝ) < (N : ℝ) ^ 2).ne')]
  have hinv_o : (fun N : ℕ ↦ ((N : ℝ) ^ 1)⁻¹) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    Asymptotics.isLittleO_iff_tendsto' (by simp) |>.mpr
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun N ↦ by simp)
  have hlim : Tendsto (fun N : ℕ ↦ Real.exp (-A * (N : ℝ))) atTop (𝓝 0) := by
    have h0 := (exp_neg_isBigO_pow_inv hA 1).trans_isLittleO hinv_o
    exact h0.tendsto_div_nhds_zero.congr fun N ↦ by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N _; positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_self (Real.exp_pos _).le (by nlinarith)

/-! ### 2. Full Asymptotic Expansion and Specializations for Problem I -/

/-- **Full asymptotic expansion of $\mathbb{E}[T_{N,d}]$ (`\label{thm:fullI}`, `\label{39}`)**:
for fixed $d \ge 1$ and every truncation order $M \ge 0$,
$$\mathbb{E}[T_{N,d}] = \frac{N}{d}\log N + \frac{\gamma}{d} N +
  \sum_{m=0}^M \bigl(\lambda_m(d)\log N + \nu_m(d)\bigr) N^{-m} +
  O\!\left(\frac{\log N}{N^{M+1}}\right), \qquad N \to \infty.$$ -/
theorem fullI_asymptotic_expansion {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d)) -
        ((N : ℝ) / (d : ℝ) * Real.log N +
          Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) +
          ∑ m ∈ Finset.range (M + 1),
            (fullILambda d m * Real.log N + fullINu d m) * (N : ℝ) ^ (-(m : ℤ))))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ (M + 1) := by
  obtain ⟨A, hA_pos, hnonz⟩ := sum_residue_keepAllIntegrand_nonzero_isBigO_exp hd
  have hnonz_re : (fun N : ℕ ↦
      -(∑ s ∈ keepAllNonzeroZeros N d,
          TauCeti.Contour.residue (keepAllIntegrand N d) s).re)
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ (M + 1) := by
    have hnorm : (fun N : ℕ ↦
        -(∑ s ∈ keepAllNonzeroZeros N d,
            TauCeti.Contour.residue (keepAllIntegrand N d) s).re)
        =O[atTop] fun N : ℕ ↦ Real.exp (-A * (N : ℝ)) := by
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hnonz
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hC] with N hN
      rw [Real.norm_eq_abs, abs_neg]
      exact (Complex.abs_re_le_norm _).trans hN
    exact hnorm.trans (exp_neg_isBigO_log_div_pow hA_pos (M + 1))
  refine ((neg_residue_keepAllIntegrand_zero_full_asymptotic hd M).add hnonz_re).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop d] with N hdN
  have hdecomp := congrArg Complex.re
    (ofReal_integral_keepAllTime_eq_neg_residue_sub_sum hd hdN)
  rw [Complex.ofReal_re, Complex.sub_re, ← keepAllNonzeroZeros_def] at hdecomp
  rw [hdecomp]
  ring

/-- **Four-term asymptotic expansion of $\mathbb{E}[T_{N,d}]$ (`\label{result}`, `\label{32}`)**:
for fixed $d \ge 1$,
$$\mathbb{E}[T_{N,d}] = \frac{N}{d}\log N + \frac{\gamma N}{d} -
  \frac{d - 1}{2 d}\log N + \left(\frac{1}{2} - \frac{d - 1}{2 d}\gamma\right) +
  O\!\left(\frac{\log N}{N}\right), \qquad N \to \infty.$$ -/
theorem integral_keepAllTime_asymptotic_four_term {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦
      (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d)) -
        ((N : ℝ) / (d : ℝ) * Real.log N +
          Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) -
          ((d : ℝ) - 1) / (2 * (d : ℝ)) * Real.log N +
          (1 / 2 - ((d : ℝ) - 1) / (2 * (d : ℝ)) * Real.eulerMascheroniConstant)))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) := by
  refine (fullI_asymptotic_expansion hd 0).congr (fun N ↦ ?_) (fun _ ↦ by simp)
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero,
    zpow_zero, mul_one, fullILambda_zero hd, fullINu_zero hd]
  ring

/-- **Explicit $d = 3$ asymptotic expansion of $\mathbb{E}[T_{N,3}]$ up to $O(\log N / N^2)$
(`\label{rem:d3}`)**:
$$\mathbb{E}[T_{N,3}] = \frac{N}{3}\log N + \frac{\gamma}{3} N - \frac{1}{3}\log N +
  \left(\frac{1}{2} - \frac{\gamma}{3}\right) - \frac{2}{9}\frac{\log N}{N} -
  \left(\frac{2\gamma}{9} + \frac{7}{36}\right)\frac{1}{N} +
  O\!\left(\frac{\log N}{N^2}\right).$$ -/
theorem fullI_asymptotic_three :
    (fun N : ℕ ↦
      (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N 3)) -
        ((N : ℝ) / 3 * Real.log N + Real.eulerMascheroniConstant / 3 * (N : ℝ) -
          (1 / 3 : ℝ) * Real.log N + (1 / 2 - Real.eulerMascheroniConstant / 3) -
          (2 / 9 : ℝ) * (Real.log N / (N : ℝ)) -
          (2 * Real.eulerMascheroniConstant / 9 + 7 / 36) * ((N : ℝ)⁻¹)))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ 2 := by
  refine (fullI_asymptotic_expansion (by decide : 1 ≤ 3) 1).congr
    (fun N ↦ ?_) (fun _ ↦ by push_cast; rfl)
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.cast_one, zpow_neg_one]
  rw [fullILambda_zero (by decide : 1 ≤ 3), fullINu_zero (by decide : 1 ≤ 3),
    fullILambda_one (by decide : 1 ≤ 3), fullINu_one (by decide : 1 ≤ 3)]
  push_cast; ring

/-- **Classical coupon-collector asymptotic collapse at $d = 1$ (`\label{cor:d1}`)**:
$$\mathbb{E}[T_{N,1}] = N H_N = N\log N + \gamma N + \frac{1}{2} + O\!\left(\frac{1}{N}\right),
\qquad N \to \infty.$$ -/
theorem fullI_asymptotic_one :
    (fun N : ℕ ↦
      (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N 1)) -
        ((N : ℝ) * Real.log N + Real.eulerMascheroniConstant * (N : ℝ) + 1 / 2))
      =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 6, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one hN_pos.le), Real.norm_eq_abs,
    integral_keepAllTime_one hN, show (N : ℝ) * (harmonic N : ℝ) -
      ((N : ℝ) * Real.log N + Real.eulerMascheroniConstant * (N : ℝ) + 1 / 2) =
      (N : ℝ) * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant -
        1 / (2 * (N : ℝ))) by field_simp [hN_pos.ne']; ring, abs_mul, abs_of_pos hN_pos]
  exact (mul_le_mul_of_nonneg_left
    (Real.abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le hN) hN_pos.le).trans_eq
    (by field_simp [hN_pos.ne'])

/-! ### 3. Leading-Order Variance of $T_{N,d}$ (`\label{thm:varI}`, `\label{varI}`) -/

private lemma isLittleO_natCast_mul_log_sq_main :
    (fun N : ℕ ↦ (N : ℝ) * (Real.log N) ^ 2) =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (by positivity : (0 : ℝ) < (N : ℝ) ^ 2).ne')]
  have hlim : Tendsto (fun N : ℕ ↦ 16 * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 16
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN); positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let t : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    have ht4 : t ^ 4 = (N : ℝ) := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hlog_le : Real.log N ≤ 4 * t := by
      rw [← ht4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos ht_pos]
    have hsq : (Real.log N) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
      calc (Real.log N) ^ 2 ≤ (4 * t) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN)) hlog_le 2
        _ = 16 * t ^ 2 := by ring
        _ = 16 * Real.sqrt (N : ℝ) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have hsp : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    calc (N : ℝ) * (Real.log N) ^ 2 / (N : ℝ) ^ 2
        = (Real.log N) ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ (16 * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hsq hN_pos.le
      _ = 16 * Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsqN]
      _ = 16 * (Real.sqrt (N : ℝ))⁻¹ := by field_simp [hsp]

/-- **Leading-order variance expansion of $T_{N,d}$ (`\label{thm:varI}`, `\label{varI}`)**:
for fixed $d \ge 1$,
$$\mathrm{Var}[T_{N,d}] - \frac{\pi^2}{6}\frac{N^2}{d^2} = o(N^2), \qquad N \to \infty.$$ -/
theorem variance_keepAllTime_isLittleO {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦
      variance (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d) -
        (Real.pi ^ 2 / 6) * ((N : ℝ) / (d : ℝ)) ^ 2)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let muN : ℕ → ℝ := fun N ↦
    (N : ℝ) / (d : ℝ) * Real.log N + Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ)
  have hmean_diff : (fun N : ℕ ↦
      (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d)) - muN N)
      =O[atTop] fun N : ℕ ↦ Real.log N := by
    let c₂ : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))
    let c₃ : ℝ := 1 / 2 - ((d : ℝ) - 1) / (2 * (d : ℝ)) * Real.eulerMascheroniConstant
    have h4 := (integral_keepAllTime_asymptotic_four_term hd).trans
      (Asymptotics.isBigO_iff.mpr ⟨1, by
        filter_upwards [eventually_ge_atTop 3] with N hN3
        have hlog_ge := one_le_log_natCast_main hN3
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith), one_mul]
        exact div_le_self (by linarith) (by exact_mod_cast (by omega : 1 ≤ N))⟩ :
        (fun N : ℕ ↦ Real.log N / (N : ℝ)) =O[atTop] fun N : ℕ ↦ Real.log N)
    have hrem : (fun N : ℕ ↦ -c₂ * Real.log N + c₃) =O[atTop] fun N : ℕ ↦ Real.log N := by
      refine Asymptotics.isBigO_iff.mpr ⟨|c₂| + |c₃|, ?_⟩
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast_main hN3
      have h1 : |-c₂ * Real.log N| = |c₂| * Real.log N := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ Real.log N)]
      have h2 : |c₃| ≤ |c₃| * Real.log N := le_mul_of_one_le_right (abs_nonneg c₃) hlog_ge
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log N)]
      linarith [abs_add_le (-c₂ * Real.log N) c₃]
    refine ((h4.add hrem).congr' ?_ EventuallyEq.rfl)
    filter_upwards with N; dsimp only [muN, c₂, c₃]; ring
  have hmu_O : muN =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N := by
    refine Asymptotics.isBigO_iff.mpr ⟨1 / (d : ℝ) + |Real.eulerMascheroniConstant / (d : ℝ)|, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN3
    have hlog_ge := one_le_log_natCast_main hN3
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; dsimp only [muN]
    have h1 : |(N : ℝ) / (d : ℝ) * Real.log N| = (1 / (d : ℝ)) * ((N : ℝ) * Real.log N) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (d : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ Real.log N)]; ring
    have h2 : |Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ)| ≤
        |Real.eulerMascheroniConstant / (d : ℝ)| * ((N : ℝ) * Real.log N) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge)
        (abs_nonneg _)
    linarith [abs_add_le ((N : ℝ) / (d : ℝ) * Real.log N)
      (Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ))]
  have hmean_sq_o : (fun N : ℕ ↦
      (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d)) ^ 2 - (muN N) ^ 2)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    have hlog_O : (fun N : ℕ ↦ Real.log N) =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), one_mul]
      exact le_mul_of_one_le_left hlog_nn (by exact_mod_cast hN1)
    have hsum : (fun N : ℕ ↦
        (∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d)) + muN N)
        =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N :=
      ((hmean_diff.trans hlog_O).add (hmu_O.const_mul_left 2)).congr'
        (EventuallyEq.of_eq (funext fun N ↦ by ring)) EventuallyEq.rfl
    exact ((hmean_diff.mul hsum).congr'
      (EventuallyEq.of_eq (funext fun N ↦ by ring))
      (EventuallyEq.of_eq (funext fun N ↦ by ring))).trans_isLittleO
        isLittleO_natCast_mul_log_sq_main
  have hmean_oN2 : (fun N : ℕ ↦ ∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d))
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    have hlog_O : (fun N : ℕ ↦ Real.log N) =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), one_mul]
      exact le_mul_of_one_le_left hlog_nn (by exact_mod_cast hN1)
    have hmean_O : (fun N : ℕ ↦ ∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d))
        =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N :=
      ((hmean_diff.trans hlog_O).add hmu_O).congr'
        (EventuallyEq.of_eq (funext fun N ↦ by ring)) EventuallyEq.rfl
    have hlog_sq_O : (fun N : ℕ ↦ (N : ℝ) * Real.log N)
        =O[atTop] fun N : ℕ ↦ (N : ℝ) * (Real.log N) ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast_main hN3
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul, sq,
        ← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hlog_ge
    exact (hmean_O.trans hlog_sq_O).trans_isLittleO isLittleO_natCast_mul_log_sq_main
  obtain ⟨A, hA_pos, hnonz2⟩ :=
    sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp hd
  have hnonz2_o : (fun N : ℕ ↦
      -(∑ s ∈ keepAllNonzeroZeros N d,
          TauCeti.Contour.residue
            (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z * (keepAllPhi N d z) ^ 2)
            s).re)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    have hnorm : (fun N : ℕ ↦
        -(∑ s ∈ keepAllNonzeroZeros N d,
            TauCeti.Contour.residue
              (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z * (keepAllPhi N d z) ^ 2)
              s).re)
        =O[atTop] fun N : ℕ ↦ Real.exp (-A * (N : ℝ)) := by
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hnonz2
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hC] with N hN
      rw [Real.norm_eq_abs, abs_neg]
      exact (Complex.abs_re_le_norm _).trans hN
    exact hnorm.trans_isLittleO (exp_neg_isLittleO_sq hA_pos)
  have hres0_2 := (neg_residue_riceKernel_mul_keepAllPhi_sq_zero_asymptotic hd).const_mul_left 2
  have hcomb := ((hres0_2.add (hnonz2_o.const_mul_left 2)).sub hmean_oN2).sub hmean_sq_o
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop d] with N hdN
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  have hmemLp : MemLp (fun ω ↦ (keepAllTime N ω : ℝ)) 2 (drawProcessMeasure N d) :=
    (memLp_two_iff_integrable_sq
      (measurable_from_top.comp (measurable_keepAllTime N)).aestronglyMeasurable).mpr
      (integrable_keepAllTime_sq hd hdN)
  have hvar := variance_eq_sub hmemLp
  simp only [Pi.pow_apply] at hvar
  have hsq_decomp := congrArg Complex.re
    ((ofReal_integral_keepAllTime_sq_eq_sum_keepAllPhi hd hdN).trans
      (by rw [sum_keepAllPhi_sq_eq_neg_residue_sub_sum hd hdN]))
  rw [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, Complex.sub_re, Complex.ofReal_re, ← keepAllNonzeroZeros_def] at hsq_decomp
  rw [hvar, hsq_decomp]
  dsimp only [muN]
  ring

/-- **Ratio convergence of the Problem I variance (`\label{thm:varI}`, `\label{varI}`)**:
$$\lim_{N \to \infty} \frac{\mathrm{Var}[T_{N,d}]}{\frac{\pi^2}{6}\frac{N^2}{d^2}} = 1.$$ -/
theorem tendsto_variance_keepAllTime_div {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun N : ℕ ↦
        variance (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d) /
          ((Real.pi ^ 2 / 6) * ((N : ℝ) / (d : ℝ)) ^ 2))
      atTop (𝓝 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hlim := (variance_keepAllTime_isLittleO hd).tendsto_div_nhds_zero
  have hev : (fun N : ℕ ↦
      (variance (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d) -
        (Real.pi ^ 2 / 6) * ((N : ℝ) / (d : ℝ)) ^ 2) / (N : ℝ) ^ 2) =ᶠ[atTop]
      fun N : ℕ ↦
        (Real.pi ^ 2 / 6 / (d : ℝ) ^ 2) *
          (variance (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d) /
            ((Real.pi ^ 2 / 6) * ((N : ℝ) / (d : ℝ)) ^ 2) - 1) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0, hd0, hpi0]
  have hlim2 := (hlim.congr' hev).const_mul ((Real.pi ^ 2 / 6 / (d : ℝ) ^ 2)⁻¹)
  have hcoeff : (Real.pi ^ 2 / 6 / (d : ℝ) ^ 2) ≠ 0 := by positivity
  simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul] at hlim2
  simpa using hlim2.add_const 1

/-- **Asymptotic equivalence of the Problem I variance (`\label{thm:varI}`, `\label{varI}`)**:
$$\mathrm{Var}[T_{N,d}] \sim \frac{\pi^2}{6}\frac{N^2}{d^2}, \qquad N \to \infty.$$ -/
theorem variance_keepAllTime_isEquivalent {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦ variance (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d))
      ~[atTop] fun N : ℕ ↦ (Real.pi ^ 2 / 6) * ((N : ℝ) / (d : ℝ)) ^ 2 := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact tendsto_variance_keepAllTime_div hd
  · filter_upwards [eventually_ge_atTop 1] with N hN h0
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    exact absurd h0 (by positivity)

end Papers.arxiv_2607_01463
