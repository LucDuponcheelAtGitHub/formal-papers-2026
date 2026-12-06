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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2607_01463.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Analytic Theory, Digamma Representation, Asymptotics, and Exact Values of $C_d$ and $D_d$

Complete formalization of the properties of the Problem II penalty constant $C_d$ (`cdConst d`),
its smooth integrand `cdIntegrand d`, and the companion constant $D_d$ (`ddConst d`) studied by
Doumas and Spektor (*Two Multi--Draw Coupon Collector models with different retention rules*,
`arXiv:2607.01463`, Section 3).

## Main declarations

- **Bounds and positivity**:
  `Papers.«arxiv-2607.01463».cdIntegrand_apply_one`,
  `Papers.«arxiv-2607.01463».cdIntegrand_zero_left`,
  `Papers.«arxiv-2607.01463».cdConst_zero`,
  `Papers.«arxiv-2607.01463».cdIntegrand_nonneg`,
  `Papers.«arxiv-2607.01463».cdIntegrand_pos`,
  `Papers.«arxiv-2607.01463».cdIntegrand_le_sub_one_div`,
  `Papers.«arxiv-2607.01463».cdIntegrand_lt_one`,
  `Papers.«arxiv-2607.01463».cdIntegrand_mem_Ico`,
  `Papers.«arxiv-2607.01463».cdIntegrand_mem_Ioo`,
  `Papers.«arxiv-2607.01463».cdConst_nonneg`,
  `Papers.«arxiv-2607.01463».cdConst_le_sub_one_div`,
  `Papers.«arxiv-2607.01463».cdConst_lt_one`,
  `Papers.«arxiv-2607.01463».cdConst_pos`,
  `Papers.«arxiv-2607.01463».cdConst_pos_and_lt_one`.
- **Digamma closed forms**:
  `Papers.«arxiv-2607.01463».cdConst_eq_integral_Ioi`,
  `Papers.«arxiv-2607.01463».cdConst_eq_digamma`,
  `Papers.«arxiv-2607.01463».ddConst_eq_digamma`.
- **Strict monotonicity and ceiling asymptotics in $d$**:
  `Papers.«arxiv-2607.01463».cdIntegrand_lt_succ`,
  `Papers.«arxiv-2607.01463».cdConst_lt_succ`,
  `Papers.«arxiv-2607.01463».strictMonoOn_cdConst`,
  `Papers.«arxiv-2607.01463».cdConst_strictMono`,
  `Papers.«arxiv-2607.01463».abs_cdConst_sub_zeta_sum_le`,
  `Papers.«arxiv-2607.01463».abs_cdConst_sub_one_sub_log_div_le`,
  `Papers.«arxiv-2607.01463».hasSum_cdConst_zeta`,
  `Papers.«arxiv-2607.01463».cdConst_eq_one_sub_log_div_sub_tsum_zeta`,
  `Papers.«arxiv-2607.01463».isBigO_cdConst_sub_zeta_sum`,
  `Papers.«arxiv-2607.01463».isBigO_cdConst_sub_one_sub_log_div`,
  `Papers.«arxiv-2607.01463».tendsto_cdConst_atTop`,
  `Papers.«arxiv-2607.01463».isEquivalent_one_sub_cdConst`.
- **Exact closed forms for $d = 2, 3, 4, 5, 6$**:
  `Papers.«arxiv-2607.01463».cdConst_eq_integral_reflect`,
  `Papers.«arxiv-2607.01463».cdConst_two`,
  `Papers.«arxiv-2607.01463».cdConst_three`,
  `Papers.«arxiv-2607.01463».cdConst_four`,
  `Papers.«arxiv-2607.01463».cdConst_five`,
  `Papers.«arxiv-2607.01463».cdConst_six`,
  `Papers.«arxiv-2607.01463».ddConst_two`,
  `Papers.«arxiv-2607.01463».ddConst_three`,
  `Papers.«arxiv-2607.01463».ddConst_three_explicit`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 3 (`\label{0100}`, `\label{101}`, unlabelled remark lines 979–1008): bounds
    $0 < C_d < 1$ for $d \ge 2$, digamma identity $C_d = -(\psi(1/d) + \ln d + \gamma)/d$, and
    exact evaluations of $C_2, C_3, C_4, C_5, C_6$.
  - Section 3 (`\label{rem:Cdmono}`, lines 1016–1039; `\label{rem:d3}`, line 1145): strict
    monotonicity of $d \mapsto C_d$, limit $C_d \to 1$, all-orders Riemann zeta asymptotic
    expansion, logarithmic gap equivalence $1 - C_d \sim (\ln d)/d$, and specialization of $D_3$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Nat Topology

namespace Papers.arxiv_2607_01463

/-! ### 1. Pointwise Bounds and Positivity of `cdIntegrand` and `cdConst` -/

/-- Value of `cdIntegrand d` at `x = 1` (`1 ≤ d`) is `(d - 1) / d`. -/
@[simp]
theorem cdIntegrand_apply_one {d : ℕ} (hd : 1 ≤ d) :
    cdIntegrand d 1 = ((d : ℝ) - 1) / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (1 - (1 : ℝ)) ^ d = 0 := by
    rw [sub_self, zero_pow (by omega)]
  rw [cdIntegrand_eq_inv_sub_inv hd one_ne_zero (by rw [hpow]; norm_num), hpow]
  field_simp [hd0]
  ring

/-- At `d = 0`, `cdIntegrand 0 x = 0` everywhere. -/
@[simp, grind =]
theorem cdIntegrand_zero_left (x : ℝ) : cdIntegrand 0 x = 0 := by
  simp [cdIntegrand_def]

/-- At `d = 0`, `cdConst 0 = 0`. -/
@[simp, grind =]
theorem cdConst_zero : cdConst 0 = 0 := by
  simp [cdConst_def]

/-- Nonnegativity of `cdIntegrand d x` for all `d : ℕ` and `x ≤ 1`. -/
theorem cdIntegrand_nonneg (d : ℕ) {x : ℝ} (hx : x ≤ 1) : 0 ≤ cdIntegrand d x := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx
  rw [cdIntegrand_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy m))
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ ↦ pow_nonneg hy k))

/-- Strict positivity of `cdIntegrand d x` for `2 ≤ d` and `x ≤ 1`. -/
theorem cdIntegrand_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ≤ 1) : 0 < cdIntegrand d x := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have hd1 : 1 ≤ d := by omega
  have h0mem : 0 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
  have hnum_ge : ((d - 1 - 0 : ℕ) : ℝ) * (1 - x) ^ 0 ≤
      ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy m)) h0mem
  have hnum_pos : 0 < ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m := by
    have h1 : (0 : ℝ) < ((d - 1 - 0 : ℕ) : ℝ) * (1 - x) ^ 0 := by
      simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_pos]
      omega
    exact h1.trans_le hnum_ge
  have hden_ge := one_le_sum_one_sub_pow hd1 hx
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [cdIntegrand_def]
  exact div_pos hnum_pos (mul_pos hd_pos (zero_lt_one.trans_le hden_ge))

/-- Sharp uniform upper bound `cdIntegrand d x ≤ (d - 1) / d` for `1 ≤ d` and `x ≤ 1`. -/
theorem cdIntegrand_le_sub_one_div {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≤ 1) :
    cdIntegrand d x ≤ ((d : ℝ) - 1) / (d : ℝ) := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum_pos : 0 < ∑ k ∈ Finset.range d, (1 - x) ^ k :=
    zero_lt_one.trans_le (one_le_sum_one_sub_pow hd hx)
  have hnum_le : ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m ≤
      ((d : ℝ) - 1) * ∑ k ∈ Finset.range d, (1 - x) ^ k := by
    calc ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m
        ≤ ∑ m ∈ Finset.range (d - 1), ((d - 1 : ℕ) : ℝ) * (1 - x) ^ m := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le (d - 1) m))
            (pow_nonneg hy m)
      _ ≤ ∑ k ∈ Finset.range d, ((d - 1 : ℕ) : ℝ) * (1 - x) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le d 1)) ?_
          intro k _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy k)
      _ = ((d : ℝ) - 1) * ∑ k ∈ Finset.range d, (1 - x) ^ k := by
          rw [← Finset.mul_sum, Nat.cast_sub hd, Nat.cast_one]
  rw [cdIntegrand_def]
  calc (∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m) /
        ((d : ℝ) * ∑ k ∈ Finset.range d, (1 - x) ^ k)
      ≤ (((d : ℝ) - 1) * ∑ k ∈ Finset.range d, (1 - x) ^ k) /
          ((d : ℝ) * ∑ k ∈ Finset.range d, (1 - x) ^ k) := by
        gcongr
    _ = ((d : ℝ) - 1) / (d : ℝ) := by
        field_simp [hd_pos.ne', hsum_pos.ne']

/-- Strict upper bound `cdIntegrand d x < 1` for all `d : ℕ` and `x ≤ 1`. -/
theorem cdIntegrand_lt_one (d : ℕ) {x : ℝ} (hx : x ≤ 1) : cdIntegrand d x < 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    refine (cdIntegrand_le_sub_one_div hd hx).trans_lt ?_
    rw [div_lt_one hd_pos]
    linarith

/-- For every `d : ℕ` and `x ∈ [0, 1]`, `0 ≤ cdIntegrand d x < 1`. -/
theorem cdIntegrand_mem_Ico (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdIntegrand d x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨cdIntegrand_nonneg d hx.2, cdIntegrand_lt_one d hx.2⟩

/-- For `2 ≤ d` and `x ∈ [0, 1]`, `0 < cdIntegrand d x < 1`. -/
theorem cdIntegrand_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdIntegrand d x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨cdIntegrand_pos hd hx.2, cdIntegrand_lt_one d hx.2⟩

/-- Nonnegativity of `cdConst d` for all `d : ℕ`. -/
theorem cdConst_nonneg (d : ℕ) : 0 ≤ cdConst d := by
  rw [cdConst_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ cdIntegrand_nonneg d hx.2

/-- Upper bound `cdConst d ≤ (d - 1) / d` for `1 ≤ d`. -/
theorem cdConst_le_sub_one_div {d : ℕ} (hd : 1 ≤ d) :
    cdConst d ≤ ((d : ℝ) - 1) / (d : ℝ) := by
  rw [cdConst_def]
  have hint : IntervalIntegrable (cdIntegrand d) volume 0 1 :=
    (continuousOn_cdIntegrand hd).intervalIntegrable_of_Icc zero_le_one
  have hc : IntervalIntegrable (fun _ : ℝ ↦ ((d : ℝ) - 1) / (d : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on zero_le_one hint hc
    fun x hx ↦ cdIntegrand_le_sub_one_div hd hx.2
  simpa using hle

/-- Strict ceiling bound `cdConst d < 1` for all `d : ℕ`. -/
theorem cdConst_lt_one (d : ℕ) : cdConst d < 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    refine (cdConst_le_sub_one_div hd).trans_lt ?_
    rw [div_lt_one hd_pos]
    linarith

/-- Strict positivity `0 < cdConst d` for `2 ≤ d`. -/
theorem cdConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cdConst d := by
  have hd1 : 1 ≤ d := by omega
  rw [cdConst_def]
  exact intervalIntegral.integral_pos zero_lt_one (continuousOn_cdIntegrand hd1)
    (fun x hx ↦ cdIntegrand_nonneg d hx.2)
    ⟨0, ⟨le_rfl, zero_le_one⟩, cdIntegrand_pos hd zero_le_one⟩

/-- Combined strict positivity and ceiling bound `0 < cdConst d ∧ cdConst d < 1` for `2 ≤ d`. -/
theorem cdConst_pos_and_lt_one {d : ℕ} (hd : 2 ≤ d) : 0 < cdConst d ∧ cdConst d < 1 :=
  ⟨cdConst_pos hd, cdConst_lt_one d⟩

/-! ### 2. Digamma Closed Forms for `cdConst` and `ddConst` -/

private lemma integrableOn_frullani_exp_Ioi {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (exp (-t) - exp (-(a * t))) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-(a * t))) / t = log a := by
  rcases eq_or_lt_of_le ha with rfl | ha1
  · simp
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc (1 : ℝ) a)
  have hexp_int {r : ℝ} (hr : 0 < r) :
      IntegrableOn (fun t : ℝ ↦ exp (-(r * t))) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), exp (-(r * t)) = 1 / r := by
    have hneg : -r < 0 := neg_lt_zero.mpr hr
    have hfun : (fun t : ℝ ↦ exp (-(r * t))) = fun t : ℝ ↦ exp (-r * t) := by
      ext t; ring_nf
    rw [hfun]
    refine ⟨integrableOn_exp_mul_Ioi hneg 0, ?_⟩
    rw [integral_exp_mul_Ioi hneg 0, mul_zero, exp_zero]
    field_simp [hr.ne']
  have hinner (t : ℝ) (ht : 0 < t) :
      ∫ s in Ioc (1 : ℝ) a, exp (-(s * t)) = (exp (-t) - exp (-(a * t))) / t := by
    have hd : ∀ s ∈ uIcc (1 : ℝ) a,
        HasDerivAt (fun s : ℝ ↦ -exp (-(s * t)) / t) (exp (-(s * t))) s := fun s _ ↦
      ((((hasDerivAt_mul_const t (x := s)).neg.exp.neg).div_const t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; field_simp [ht.ne'])
    rw [← intervalIntegral.integral_of_le ha1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).intervalIntegrable _ _)]
    simp only [one_mul, neg_div, sub_neg_eq_add]
    ring
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun t s ↦ ENNReal.ofReal (exp (-(s * t)))) (by fun_prop)
  have hlhs : ∫⁻ t, (∫⁻ s, ENNReal.ofReal (exp (-(s * t))) ∂ν) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-t) - exp (-(a * t))) / t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).integrableOn_Ioc)
        (ae_of_all _ fun _ ↦ exp_nonneg _), hinner t ht]
  have hrhs : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν = ENNReal.ofReal (log a) := by
    have h1 : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν =
        ∫⁻ s in Ioc (1 : ℝ) a, ENNReal.ofReal (s⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hs0 : 0 < s := zero_lt_one.trans hs.1
        rw [← ofReal_integral_eq_lintegral_ofReal (hexp_int hs0).1
          (ae_of_all _ fun _ ↦ exp_nonneg _), (hexp_int hs0).2, one_div]
    have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc (1 : ℝ) a) :=
      (ContinuousOn.integrableOn_Icc fun s hs ↦
        (continuousAt_inv₀ (by linarith [hs.1])).continuousWithinAt).mono_set Ioc_subset_Icc_self
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        inv_nonneg.mpr (zero_lt_one.trans hs.1).le),
      ← intervalIntegral.integral_of_le ha1.le,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans ha1), div_one]
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ (exp (-t) - exp (-(a * t))) / t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))) ht.le
  have hl_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-t) - exp (-(a * t))) / t) =
      ENNReal.ofReal (log a) := by
    rw [← hlhs, htonelli, hrhs]
  refine ⟨⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hl_eq]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
      hl_eq, ENNReal.toReal_ofReal (log_nonneg ha1.le)]

/-- Half-line Laplace integral representation of `cdConst d` (`1 ≤ d`) under the substitution
`x = 1 - exp (-t)`:
`cdConst d = ∫_{t > 0} (e^{-t} / (1 - e^{-d t}) - e^{-t} / (d (1 - e^{-t}))) dt`. -/
theorem cdConst_eq_integral_Ioi {d : ℕ} (hd : 1 ≤ d) :
    cdConst d =
      ∫ t in Set.Ioi (0 : ℝ),
        (exp (-t) / (1 - exp (-(d : ℝ) * t)) - exp (-t) / ((d : ℝ) * (1 - exp (-t)))) := by
  let uMap : ℝ → ℝ := fun t ↦ 1 - exp (-t)
  have hu_deriv (t : ℝ) : HasDerivAt uMap (exp (-t)) t := by
    have h1 := ((hasDerivAt_id' t).neg).exp
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub h1
    exact h2.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hu_inj : InjOn uMap (Ioi 0) := by
    intro t₁ _ t₂ _ h
    dsimp [uMap] at h
    have hexp : exp (-t₁) = exp (-t₂) := by linarith
    linarith [exp_injective hexp]
  have hu_img : uMap '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo, uMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)),
        sub_lt_self 1 (exp_pos (-t))⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-log (1 - x), neg_pos.mpr (log_neg (by linarith) (by linarith)), ?_⟩
      rw [neg_neg, exp_log (by linarith)]
      ring
  rw [cdConst_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← hu_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (hu_deriv t).hasDerivWithinAt) hu_inj (cdIntegrand d)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 1 - exp (-t) ≠ 0 :=
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have hpow : (1 - (1 - exp (-t))) ^ d = exp (-(d : ℝ) * t) := by
    rw [sub_sub_cancel, ← exp_nat_mul]
    ring_nf
  have hx1 : 1 - (1 - (1 - exp (-t))) ^ d ≠ 0 := by
    rw [hpow]
    exact (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))).ne'
  change |exp (-t)| • cdIntegrand d (1 - exp (-t)) = _
  rw [abs_of_pos (exp_pos (-t)), smul_eq_mul, cdIntegrand_eq_inv_sub_inv hd hx0 hx1, hpow]
  ring

/-- Digamma closed form for `cdConst d` (`1 ≤ d`):
$$C_d = -\frac{\psi(1 / d) + \ln d + \gamma}{d}.$$ -/
theorem cdConst_eq_digamma {d : ℕ} (hd : 1 ≤ d) :
    cdConst d =
      -(Real.digamma ((d : ℝ)⁻¹) + Real.log (d : ℝ) + Real.eulerMascheroniConstant) / (d : ℝ) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans_le hd_ge1
  have hd_inv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  let G : ℝ → ℝ := fun u ↦ exp (-u) / u - exp (-(d : ℝ)⁻¹ * u) / (1 - exp (-u))
  have hG_int_u : IntegrableOn G (Ioi ((d : ℝ) * 0)) := by
    rw [mul_zero]
    exact integrableOn_gauss_digamma_Ioi hd_inv_pos
  let g₁ : ℝ → ℝ := fun t ↦ G ((d : ℝ) * t)
  have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff G 0 hd_pos).mpr hG_int_u
  have hg₁_val : ∫ t in Ioi (0 : ℝ), g₁ t = (d : ℝ)⁻¹ * digamma ((d : ℝ)⁻¹) := by
    dsimp [g₁]
    rw [integral_comp_mul_left_Ioi G 0 hd_pos, mul_zero, smul_eq_mul,
      ← digamma_eq_integral_Ioi hd_inv_pos]
  let E : ℝ → ℝ := fun t ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-t)
  let g₂ : ℝ → ℝ := fun t ↦ (d : ℝ)⁻¹ * E t
  have hg₂_int : IntegrableOn g₂ (Ioi 0) := integrableOn_euler_kernel_Ioi.const_mul (d : ℝ)⁻¹
  let F : ℝ → ℝ := fun t ↦ (exp (-t) - exp (-((d : ℝ) * t))) / t
  have hF_pair := integrableOn_frullani_exp_Ioi hd_ge1
  let g₃ : ℝ → ℝ := fun t ↦ (d : ℝ)⁻¹ * F t
  have hg₃_int : IntegrableOn g₃ (Ioi 0) := hF_pair.1.const_mul (d : ℝ)⁻¹
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      exp (-t) / (1 - exp (-(d : ℝ) * t)) - exp (-t) / ((d : ℝ) * (1 - exp (-t))) =
        (-g₁ - g₂) t - g₃ t := by
    intro t (ht : 0 < t)
    have hdt : -(d : ℝ)⁻¹ * ((d : ℝ) * t) = -t := by field_simp [hd_pos.ne']
    have hnd : -((d : ℝ) * t) = -(d : ℝ) * t := by ring
    simp only [Pi.sub_apply, Pi.neg_apply, g₁, g₂, g₃, G, E, F, hdt, hnd]
    have h1 : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have h2 : 1 - exp (-(d : ℝ) * t) ≠ 0 :=
      (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))).ne'
    field_simp [hd_pos.ne', ht.ne', h1, h2]
    ring
  have hg₁_neg : ∫ t in Ioi (0 : ℝ), (-g₁) t = -(∫ t in Ioi (0 : ℝ), g₁ t) := integral_neg g₁
  have hg₂_val : ∫ t in Ioi (0 : ℝ), g₂ t = (d : ℝ)⁻¹ * eulerMascheroniConstant := by
    dsimp [g₂]
    rw [integral_const_mul, ← eulerMascheroniConstant_eq_integral]
  have hg₃_val : ∫ t in Ioi (0 : ℝ), g₃ t = (d : ℝ)⁻¹ * log (d : ℝ) := by
    dsimp [g₃]
    rw [integral_const_mul, hF_pair.2]
  have hsub12 : ∫ t in Ioi (0 : ℝ), (-g₁ - g₂) t =
      (∫ t in Ioi (0 : ℝ), (-g₁) t) - ∫ t in Ioi (0 : ℝ), g₂ t :=
    integral_sub hg₁_int.neg hg₂_int
  rw [cdConst_eq_integral_Ioi hd, setIntegral_congr_fun measurableSet_Ioi hpoint,
    integral_sub (hg₁_int.neg.sub hg₂_int) hg₃_int, hsub12,
    hg₁_neg, hg₁_val, hg₂_val, hg₃_val]
  field_simp [hd_pos.ne']
  ring

/-- Digamma closed form for `ddConst d` (`1 ≤ d`), in which Euler's constant cancels against
$\psi(1/d)$:
$$D_d = \frac{2d^2 - 3d + 3}{4d} + \frac{d - 1}{2d}\bigl(\psi(1 / d) + \ln d\bigr).$$ -/
theorem ddConst_eq_digamma {d : ℕ} (hd : 1 ≤ d) :
    ddConst d =
      (2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) / (4 * (d : ℝ)) +
        ((d : ℝ) - 1) / (2 * (d : ℝ)) * (Real.digamma ((d : ℝ)⁻¹) + Real.log (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ddConst_def, cdConst_eq_digamma hd]
  field_simp [hd0]
  ring

/-! ### 3. Strict Monotonicity in `d` -/

private lemma mul_geom_sum_succ_gt {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (d : ℝ) * ((d : ℝ) + 1) * y ^ d <
      (∑ i ∈ Finset.range d, y ^ i) * (∑ k ∈ Finset.range (d + 1), y ^ k) := by
  have hpair : ∀ i ∈ Finset.range d, ∀ k ∈ Finset.range (d + 1),
      2 * y ^ d < y ^ (i + k) + y ^ ((d - 1 - i) + (d - k)) := by
    intro i hi k hk
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hk_lt : k < d + 1 := Finset.mem_range.mp hk
    set m := i + k
    have hm_le : m ≤ 2 * d - 1 := by omega
    have hexp_eq : (d - 1 - i) + (d - k) = 2 * d - 1 - m := by omega
    rw [hexp_eq]
    have hsq_nonneg : 0 ≤ (y ^ m - y ^ d) ^ 2 := sq_nonneg _
    have hmul_eq : y ^ m * (y ^ m + y ^ (2 * d - m) - 2 * y ^ d) = (y ^ m - y ^ d) ^ 2 := by
      have hm2d : m + (2 * d - m) = 2 * d := by omega
      calc y ^ m * (y ^ m + y ^ (2 * d - m) - 2 * y ^ d)
          = y ^ m * y ^ m + y ^ (m + (2 * d - m)) - 2 * y ^ m * y ^ d := by
            rw [pow_add]
            ring
        _ = (y ^ m - y ^ d) ^ 2 := by
            rw [hm2d, show 2 * d = d + d by omega, pow_add]
            ring
    have hge : 2 * y ^ d ≤ y ^ m + y ^ (2 * d - m) := by
      have h0 : 0 ≤ y ^ m + y ^ (2 * d - m) - 2 * y ^ d :=
        nonneg_of_mul_nonneg_right (hmul_eq ▸ hsq_nonneg) (pow_pos hy0 m)
      linarith
    have hstrict : y ^ (2 * d - m) < y ^ (2 * d - 1 - m) := by
      have hsucc : 2 * d - m = (2 * d - 1 - m) + 1 := by omega
      rw [hsucc, pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hy0 _) hy1
    linarith
  have hne_d : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hne_d1 : (Finset.range (d + 1)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum_lt : ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1), (2 * y ^ d) <
      ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1),
        (y ^ (i + k) + y ^ ((d - 1 - i) + (d - k))) :=
    Finset.sum_lt_sum_of_nonempty hne_d fun i hi ↦
      Finset.sum_lt_sum_of_nonempty hne_d1 fun k hk ↦ hpair i hi k hk
  have hlhs : ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1), (2 * y ^ d) =
      2 * (d : ℝ) * ((d : ℝ) + 1) * y ^ d := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hprod1 : ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1), y ^ (i + k) =
      (∑ i ∈ Finset.range d, y ^ i) * (∑ k ∈ Finset.range (d + 1), y ^ k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ pow_add y i k
  have hprod2 : ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1), y ^ ((d - 1 - i) + (d - k)) =
      (∑ i ∈ Finset.range d, y ^ i) * (∑ k ∈ Finset.range (d + 1), y ^ k) := by
    trans ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1), y ^ ((d - 1 - i) + k)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun k ↦ y ^ ((d - 1 - i) + k)) (d + 1)
    · rw [Finset.sum_range_reflect (fun i ↦ ∑ k ∈ Finset.range (d + 1), y ^ (i + k)) d, hprod1]
  have hrhs : ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range (d + 1),
      (y ^ (i + k) + y ^ ((d - 1 - i) + (d - k))) =
        2 * ((∑ i ∈ Finset.range d, y ^ i) * (∑ k ∈ Finset.range (d + 1), y ^ k)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hprod1, hprod2]
    ring
  linarith

/-- Pointwise strict monotonicity `cdIntegrand d x < cdIntegrand (d + 1) x` for `1 ≤ d` and
`x ∈ [0, 1]`. -/
theorem cdIntegrand_lt_succ {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdIntegrand d x < cdIntegrand (d + 1) x := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [cdIntegrand_zero hd, cdIntegrand_zero (by omega : 1 ≤ d + 1), Nat.cast_add, Nat.cast_one]
    have hdiff : ((d : ℝ) + 1 - 1) / (2 * ((d : ℝ) + 1)) - ((d : ℝ) - 1) / (2 * (d : ℝ)) =
        1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by
      field_simp [hd_pos.ne', hd1_pos.ne']
      ring
    have hpos : 0 < 1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by positivity
    linarith
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [cdIntegrand_apply_one hd, cdIntegrand_apply_one (by omega : 1 ≤ d + 1), Nat.cast_add,
      Nat.cast_one]
    have hdiff : ((d : ℝ) + 1 - 1) / ((d : ℝ) + 1) - ((d : ℝ) - 1) / (d : ℝ) =
        1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
      field_simp [hd_pos.ne', hd1_pos.ne']
      ring
    have hpos : 0 < 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by positivity
    linarith
  set y : ℝ := 1 - x
  have hy0 : 0 < y := sub_pos.mpr hx1
  have hy1 : y < 1 := sub_lt_self 1 hx0
  set Sd := ∑ i ∈ Finset.range d, y ^ i
  set Sd1 := ∑ k ∈ Finset.range (d + 1), y ^ k
  have hSd_pos : 0 < Sd := zero_lt_one.trans_le (one_le_sum_one_sub_pow hd hx1.le)
  have hSd1_pos : 0 < Sd1 :=
    zero_lt_one.trans_le (one_le_sum_one_sub_pow (by omega : 1 ≤ d + 1) hx1.le)
  have hgeom_d : 1 - y ^ d = x * Sd := by
    have h := geom_sum_mul y d
    have hxy : y - 1 = -x := by simp only [y]; ring
    rw [hxy] at h
    linarith
  have hgeom_d1 : 1 - y ^ (d + 1) = x * Sd1 := by
    have h := geom_sum_mul y (d + 1)
    have hxy : y - 1 = -x := by simp only [y]; ring
    rw [hxy] at h
    linarith
  have hSd1_eq : Sd1 = Sd + y ^ d := Finset.sum_range_succ _ d
  rw [cdIntegrand_eq_inv_sub_inv hd hx0.ne' (by rw [hgeom_d]; positivity),
    cdIntegrand_eq_inv_sub_inv (by omega : 1 ≤ d + 1) hx0.ne' (by rw [hgeom_d1]; positivity)]
  change (1 - y ^ d)⁻¹ - ((d : ℝ) * x)⁻¹ < (1 - y ^ (d + 1))⁻¹ - (((d + 1 : ℕ) : ℝ) * x)⁻¹
  rw [hgeom_d, hgeom_d1, Nat.cast_add, Nat.cast_one]
  have hdiff : (x * Sd1)⁻¹ - (((d : ℝ) + 1) * x)⁻¹ - ((x * Sd)⁻¹ - ((d : ℝ) * x)⁻¹) =
      (Sd * Sd1 - (d : ℝ) * ((d : ℝ) + 1) * y ^ d) /
        (x * (d : ℝ) * ((d : ℝ) + 1) * Sd * Sd1) := by
    field_simp [hx0.ne', hd_pos.ne', hd1_pos.ne', hSd_pos.ne', hSd1_pos.ne']
    rw [hSd1_eq]
    ring
  have hnum_pos : 0 < Sd * Sd1 - (d : ℝ) * ((d : ℝ) + 1) * y ^ d :=
    sub_pos.mpr (mul_geom_sum_succ_gt hd hy0 hy1)
  have hquo_pos : 0 < (Sd * Sd1 - (d : ℝ) * ((d : ℝ) + 1) * y ^ d) /
      (x * (d : ℝ) * ((d : ℝ) + 1) * Sd * Sd1) :=
    div_pos hnum_pos (by positivity)
  linarith

/-- One-step strict monotonicity `cdConst d < cdConst (d + 1)` for `1 ≤ d`. -/
theorem cdConst_lt_succ {d : ℕ} (hd : 1 ≤ d) : cdConst d < cdConst (d + 1) := by
  rw [cdConst_def, cdConst_def]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_cdIntegrand hd) (continuousOn_cdIntegrand (by omega : 1 ≤ d + 1))
    (fun x hx ↦ (cdIntegrand_lt_succ hd (Ioc_subset_Icc_self hx)).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, cdIntegrand_lt_succ hd ⟨le_rfl, zero_le_one⟩⟩

/-- `cdConst` is strictly increasing on `{d : ℕ | 1 ≤ d}`. -/
theorem strictMonoOn_cdConst : StrictMonoOn cdConst (Set.Ici 1) := by
  intro d₁ hd₁ d₂ _ hlt
  induction d₂ with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact cdConst_lt_succ hd₁
    · exact (ih (hd₁.trans hlt'.le) hlt').trans (cdConst_lt_succ (hd₁.trans hlt'.le))

/-- For `1 ≤ d₁` and `d₁ < d₂`, `cdConst d₁ < cdConst d₂`. -/
theorem cdConst_strictMono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    cdConst d₁ < cdConst d₂ :=
  strictMonoOn_cdConst hd₁ (hd₁.trans hlt.le) hlt

/-! ### 4. Zeta-Series Expansion and Ceiling Asymptotics -/

private lemma summable_one_div_add_one_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k))
  exact hs.congr fun n ↦ by push_cast; rfl

private lemma hasSum_re_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k) (riemannZeta (k : ℂ)).re := by
  have hre : 1 < ((k : ℂ)).re := by simp; omega
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (k : ℂ)) hre
  have hsum := (summable_one_div_add_one_pow hk).hasSum
  have hc := Complex.hasSum_ofReal.mpr hsum
  have hc' : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (k : ℂ))
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k : ℝ) : ℂ) := by
    rw [← hsum.tsum_eq] at hc
    refine hc.congr_fun fun n ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  have heq := congrArg Complex.re (hc'.tsum_eq.symm.trans hzeta.symm)
  rw [Complex.ofReal_re] at heq
  rwa [← heq]

private lemma re_riemannZeta_pos {k : ℕ} (hk : 2 ≤ k) : 0 < (riemannZeta (k : ℂ)).re := by
  have hs := hasSum_re_riemannZeta hk
  have h0 : (fun _ : ℕ ↦ (0 : ℝ)) 0 < 1 / (((0 : ℕ) : ℝ) + 1) ^ k := by norm_num
  exact hasSum_lt (f := fun _ : ℕ ↦ (0 : ℝ)) (i := 0) (fun n ↦ by positivity) h0 hasSum_zero hs

private lemma re_riemannZeta_two : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h := congrArg Complex.re riemannZeta_two
  have hcast : ((Real.pi : ℂ) ^ 2 / 6 : ℂ) = (((Real.pi ^ 2 / 6 : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re] at h
  exact h

private lemma re_riemannZeta_le_two {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).re ≤ Real.pi ^ 2 / 6 := by
  have h2 : Real.pi ^ 2 / 6 = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
    have hs := (hasSum_re_riemannZeta (le_refl 2)).tsum_eq
    rw [Nat.cast_ofNat, re_riemannZeta_two] at hs
    exact hs.symm
  rw [h2, ← (hasSum_re_riemannZeta hk).tsum_eq]
  refine (summable_one_div_add_one_pow hk).tsum_le_tsum (fun n ↦ ?_)
    (summable_one_div_add_one_pow (le_refl 2))
  have ha1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ha1 hk)

private lemma div_mul_add_eq_geom_sum_add_rem {a z : ℝ} (ha : 0 < a) (haz : 0 < a + z) (K : ℕ) :
    z / (a * (a + z)) =
      (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * z ^ (j + 1) / a ^ (j + 2)) +
        (-1 : ℝ) ^ K * z ^ (K + 1) / (a ^ (K + 1) * (a + z)) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have ha_ne : a ≠ 0 := ha.ne'
    have haz_ne : a + z ≠ 0 := haz.ne'
    rw [show m + 1 + 1 = m + 2 by omega, show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by ring,
      show z ^ (m + 2) = z ^ (m + 1) * z by ring, show a ^ (m + 2) = a ^ (m + 1) * a by ring]
    field_simp [ha_ne, haz_ne]
    ring

private lemma hasSum_gauss_digamma_add_one {z : ℝ} (hz : 0 < z) :
    HasSum (fun n : ℕ ↦ z / (((n : ℝ) + 1) * ((n : ℝ) + 1 + z)))
      (Real.digamma (z + 1) + Real.eulerMascheroniConstant) := by
  have hnonpole : ∀ m : ℕ, ((z + 1 : ℝ) : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre : z + 1 = -(m : ℝ) := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := Complex.hasSum_re (Complex.summable_gaussSeries ((z + 1 : ℝ) : ℂ)).hasSum
  have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries hnonpole)
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at heq
  rw [show (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((z + 1 : ℝ) : ℂ) + n))).re =
      Real.digamma (z + 1) + Real.eulerMascheroniConstant by linarith] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hc : 1 / ((n : ℂ) + 1) - 1 / (((z + 1 : ℝ) : ℂ) + n) =
      (((1 / ((n : ℝ) + 1) - 1 / (z + 1 + (n : ℝ)) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.ofReal_re]
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have haz : (0 : ℝ) < z + 1 + (n : ℝ) := by linarith
  field_simp [ha.ne', haz.ne']
  ring

private lemma digamma_add_one_eq_zeta_sum_add_rem {z : ℝ} (hz : 0 < z) (K : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ (riemannZeta ((K + 2 : ℕ) : ℂ)).re ∧
      Real.digamma (z + 1) + Real.eulerMascheroniConstant =
        (∑ j ∈ Finset.range K,
            (-1 : ℝ) ^ j * z ^ (j + 1) * (riemannZeta ((j + 2 : ℕ) : ℂ)).re) +
          (-1 : ℝ) ^ K * z ^ (K + 1) * R := by
  let r : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 1) ^ (K + 1) * ((n : ℝ) + 1 + z))
  have hr_nonneg (n : ℕ) : 0 ≤ r n := by
    dsimp [r]
    have : (0 : ℝ) < (n : ℝ) + 1 + z := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity
  have hr_le (n : ℕ) : r n ≤ 1 / ((n : ℝ) + 1) ^ (K + 2) := by
    dsimp [r]
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show K + 2 = (K + 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmaj := summable_one_div_add_one_pow (by omega : 2 ≤ K + 2)
  have hr_sum : Summable r := Summable.of_nonneg_of_le hr_nonneg hr_le hmaj
  refine ⟨∑' n : ℕ, r n, tsum_nonneg hr_nonneg, ?_, ?_⟩
  · rw [← (hasSum_re_riemannZeta (by omega : 2 ≤ K + 2)).tsum_eq]
    exact hr_sum.tsum_le_tsum hr_le hmaj
  · have hfin : HasSum
        (fun n : ℕ ↦ ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * z ^ (j + 1) / ((n : ℝ) + 1) ^ (j + 2))
        (∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * z ^ (j + 1) * (riemannZeta ((j + 2 : ℕ) : ℂ)).re) :=
      hasSum_sum fun j _ ↦
        ((hasSum_re_riemannZeta (by omega : 2 ≤ j + 2)).mul_left
          ((-1 : ℝ) ^ j * z ^ (j + 1))).congr_fun fun n ↦ by ring
    have hrem : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ K * z ^ (K + 1) * r n)
        ((-1 : ℝ) ^ K * z ^ (K + 1) * ∑' n : ℕ, r n) :=
      hr_sum.hasSum.mul_left ((-1 : ℝ) ^ K * z ^ (K + 1))
    have htot := (hfin.add hrem).congr_fun
      (g := fun n : ℕ ↦ z / (((n : ℝ) + 1) * ((n : ℝ) + 1 + z))) fun n ↦ by
        have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have haz : (0 : ℝ) < (n : ℝ) + 1 + z := by linarith
        rw [div_mul_add_eq_geom_sum_add_rem ha haz K]
        dsimp [r]
        ring
    exact (hasSum_gauss_digamma_add_one hz).unique htot

/-- Arbitrary-order Riemann zeta remainder bound for `cdConst d` (`1 ≤ d`, `1 ≤ M`):
$$\left|C_d - \left(1 - \frac{\ln d}{d} - \sum_{k=2}^M \frac{(-1)^k \zeta(k)}{d^k}\right)\right|
  \le \frac{\zeta(M + 1)}{d^{M + 1}}.$$ -/
theorem abs_cdConst_sub_zeta_sum_le {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    |cdConst d -
        (1 - Real.log (d : ℝ) / (d : ℝ) -
          ∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) ^ k * (riemannZeta k).re / (d : ℝ) ^ k)| ≤
      (riemannZeta (M + 1)).re / (d : ℝ) ^ (M + 1) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hnonpole : ∀ m : ℕ, (d : ℝ)⁻¹ ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hshift := Real.digamma_apply_add_one hnonpole
  rw [one_div, inv_inv] at hshift
  obtain ⟨R, hR0, hR_le, hdig⟩ := digamma_add_one_eq_zeta_sum_add_rem hinv_pos (M - 1)
  have hcd_eq : cdConst d = 1 - Real.log (d : ℝ) / (d : ℝ) -
      (Real.digamma ((d : ℝ)⁻¹ + 1) + Real.eulerMascheroniConstant) / (d : ℝ) := by
    rw [cdConst_eq_digamma hd]
    have h1 : Real.digamma ((d : ℝ)⁻¹) = Real.digamma ((d : ℝ)⁻¹ + 1) - (d : ℝ) := by linarith
    rw [h1]
    field_simp [hd_pos.ne']
    ring
  have hsum_eq : (∑ j ∈ Finset.range (M - 1),
        (-1 : ℝ) ^ j * ((d : ℝ)⁻¹) ^ (j + 1) * (riemannZeta ((j + 2 : ℕ) : ℂ)).re) / (d : ℝ) =
      ∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) ^ k * (riemannZeta k).re / (d : ℝ) ^ k := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [inv_pow, show (-1 : ℝ) ^ (j + 2) = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ 2) by ring,
        show (d : ℝ) ^ (j + 2) = (d : ℝ) ^ (j + 1) * (d : ℝ) by ring]
      push_cast
      field_simp [hd_pos.ne']
  have hdiff : cdConst d -
      (1 - Real.log (d : ℝ) / (d : ℝ) -
        ∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) ^ k * (riemannZeta k).re / (d : ℝ) ^ k) =
      -((-1 : ℝ) ^ (M - 1) * R / (d : ℝ) ^ (M + 1)) := by
    rw [hcd_eq, hdig, add_div, hsum_eq]
    have hM_exp : ((d : ℝ)⁻¹) ^ (M - 1 + 1) / (d : ℝ) = 1 / (d : ℝ) ^ (M + 1) := by
      rw [show M - 1 + 1 = M by omega, pow_succ, inv_pow]
      field_simp [hd_pos.ne', pow_ne_zero M hd_pos.ne']
    calc 1 - Real.log (d : ℝ) / (d : ℝ) -
          ((∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) ^ k * (riemannZeta k).re / (d : ℝ) ^ k) +
            (-1 : ℝ) ^ (M - 1) * ((d : ℝ)⁻¹) ^ (M - 1 + 1) * R / (d : ℝ)) -
          (1 - Real.log (d : ℝ) / (d : ℝ) -
            ∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) ^ k * (riemannZeta k).re / (d : ℝ) ^ k)
        = -((-1 : ℝ) ^ (M - 1) * R * (((d : ℝ)⁻¹) ^ (M - 1 + 1) / (d : ℝ))) := by ring
      _ = -((-1 : ℝ) ^ (M - 1) * R / (d : ℝ) ^ (M + 1)) := by
        rw [hM_exp]
        ring
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hR0, abs_of_pos (pow_pos hd_pos (M + 1))]
  have hM2 : ((M - 1 + 2 : ℕ) : ℂ) = (M : ℂ) + 1 := by
    rw [show M - 1 + 2 = M + 1 by omega]
    push_cast
    rfl
  rw [hM2] at hR_le
  exact div_le_div_of_nonneg_right hR_le (by positivity)

/-- Explicit second-order bound (`M = 1`) for `cdConst d` (`1 ≤ d`):
$$\left|C_d - \left(1 - \frac{\ln d}{d}\right)\right| \le \frac{\pi^2}{6 d^2}.$$ -/
theorem abs_cdConst_sub_one_sub_log_div_le {d : ℕ} (hd : 1 ≤ d) :
    |cdConst d - (1 - Real.log (d : ℝ) / (d : ℝ))| ≤ Real.pi ^ 2 / (6 * (d : ℝ) ^ 2) := by
  have h := abs_cdConst_sub_zeta_sum_le hd (le_refl 1)
  have hempty : Finset.Icc 2 1 = ∅ := by simp
  rw [hempty, Finset.sum_empty, sub_zero, Nat.cast_one, show (1 : ℂ) + 1 = 2 by norm_num,
    re_riemannZeta_two, div_div] at h
  exact h

/-- Convergent Riemann zeta power series for `cdConst d` when `2 ≤ d`:
$$\sum_{k=0}^\infty \frac{(-1)^{k+2} \zeta(k + 2)}{d^{k+2}} = 1 - \frac{\ln d}{d} - C_d.$$ -/
theorem hasSum_cdConst_zeta {d : ℕ} (hd : 2 ≤ d) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 2) * (riemannZeta (k + 2)).re / (d : ℝ) ^ (k + 2))
      (1 - Real.log (d : ℝ) / (d : ℝ) - cdConst d) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_inv_lt : (1 : ℝ) / (d : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlim : Tendsto (fun N : ℕ ↦ (Real.pi ^ 2 / 6) * ((1 : ℝ) / (d : ℝ)) ^ (N + 2))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd_inv_lt).comp
        (tendsto_add_atTop_nat 2)).const_mul (Real.pi ^ 2 / 6)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    set S := ∑ m ∈ Finset.Icc 2 (N + 1), (-1 : ℝ) ^ m * (riemannZeta m).re / (d : ℝ) ^ m
    have hsum_reindex : ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (k + 2) * (riemannZeta (k + 2)).re / (d : ℝ) ^ (k + 2) = S := by
      refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        push_cast
        rfl
    rw [dist_eq_norm, Real.norm_eq_abs, hsum_reindex]
    have habs_eq : |S - (1 - Real.log (d : ℝ) / (d : ℝ) - cdConst d)| =
        |cdConst d - (1 - Real.log (d : ℝ) / (d : ℝ) - S)| := by
      congr 1
      ring
    rw [habs_eq]
    have hbound := abs_cdConst_sub_zeta_sum_le (by omega : 1 ≤ d) (by omega : 1 ≤ N + 1)
    have hzeta_le : (riemannZeta ((N + 1 : ℕ) + 1)).re ≤ Real.pi ^ 2 / 6 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        re_riemannZeta_le_two (k := N + 2) (by omega)
    have hN_bound := hN₀ N hN
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hN_bound
    calc |cdConst d - (1 - Real.log (d : ℝ) / (d : ℝ) - S)|
        ≤ (riemannZeta ((N + 1 : ℕ) + 1)).re / (d : ℝ) ^ (N + 1 + 1) := hbound
      _ ≤ (Real.pi ^ 2 / 6) / (d : ℝ) ^ (N + 2) := by
        rw [show N + 1 + 1 = N + 2 by omega]
        exact div_le_div_of_nonneg_right hzeta_le (by positivity)
      _ = (Real.pi ^ 2 / 6) * ((1 : ℝ) / (d : ℝ)) ^ (N + 2) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      _ < ε := hN_bound
  · have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_inv_lt : (1 : ℝ) / (d : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hgeom : Summable fun k : ℕ ↦ (Real.pi ^ 2 / 6) * ((1 : ℝ) / (d : ℝ)) ^ (k + 2) :=
      ((summable_nat_add_iff 2).mpr
        (summable_geometric_of_lt_one (by positivity) hd_inv_lt)).mul_left (Real.pi ^ 2 / 6)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hk_pos : 0 < (riemannZeta ((k : ℂ) + 2)).re := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using re_riemannZeta_pos (k := k + 2) (by omega)
    have hk_le : (riemannZeta ((k : ℂ) + 2)).re ≤ Real.pi ^ 2 / 6 := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using re_riemannZeta_le_two (k := k + 2) (by omega)
    rw [abs_of_pos hk_pos, abs_of_pos (by positivity)]
    calc (riemannZeta ((k : ℂ) + 2)).re / (d : ℝ) ^ (k + 2)
        ≤ (Real.pi ^ 2 / 6) / (d : ℝ) ^ (k + 2) :=
          div_le_div_of_nonneg_right hk_le (by positivity)
      _ = (Real.pi ^ 2 / 6) * ((1 : ℝ) / (d : ℝ)) ^ (k + 2) := by
          rw [one_div, inv_pow, div_eq_mul_inv]

/-- Exact `tsum` formula for `cdConst d` (`2 ≤ d`) in terms of Riemann zeta values:
$$C_d = 1 - \frac{\ln d}{d} - \sum_{k=0}^\infty \frac{(-1)^{k+2} \zeta(k + 2)}{d^{k+2}}.$$ -/
theorem cdConst_eq_one_sub_log_div_sub_tsum_zeta {d : ℕ} (hd : 2 ≤ d) :
    cdConst d =
      1 - Real.log (d : ℝ) / (d : ℝ) -
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (riemannZeta (k + 2)).re / (d : ℝ) ^ (k + 2) := by
  linarith [(hasSum_cdConst_zeta hd).tsum_eq]

/-- All-orders Big-O asymptotic expansion of `cdConst d` (`1 ≤ M`) as `d → ∞`. -/
theorem isBigO_cdConst_sub_zeta_sum {M : ℕ} (hM : 1 ≤ M) :
    (fun d : ℕ ↦ cdConst d -
        (1 - Real.log (d : ℝ) / (d : ℝ) -
          ∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) ^ k * (riemannZeta k).re / (d : ℝ) ^ k)) =O[Filter.atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ (M + 1)) := by
  refine Asymptotics.IsBigO.of_bound (riemannZeta (M + 1)).re ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_one, abs_of_pos (pow_pos hd_pos (M + 1)),
    mul_one_div]
  exact abs_cdConst_sub_zeta_sum_le hd hM

/-- Leading-order Big-O asymptotic estimate `C_d - (1 - ln d / d) = O(1 / d^2)` as `d → ∞`. -/
theorem isBigO_cdConst_sub_one_sub_log_div :
    (fun d : ℕ ↦ cdConst d - (1 - Real.log (d : ℝ) / (d : ℝ))) =O[Filter.atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  have h := isBigO_cdConst_sub_zeta_sum (le_refl 1)
  have hempty : Finset.Icc 2 1 = ∅ := by simp
  simpa [hempty] using h

/-- Ceiling limit `lim_{d → ∞} C_d = 1`. -/
theorem tendsto_cdConst_atTop : Filter.Tendsto cdConst Filter.atTop (nhds 1) := by
  have hlog : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have hreal := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at hreal
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun d : ℕ ↦ Real.pi ^ 2 / (6 * (d : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)
    have hc := hinv.const_mul (Real.pi ^ 2 / 6)
    rw [mul_zero] at hc
    exact hc.congr fun d ↦ by ring
  have hrem : Tendsto (fun d : ℕ ↦ cdConst d - (1 - Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [eventually_ge_atTop 1] with d hd
    rw [Real.norm_eq_abs]
    exact abs_cdConst_sub_one_sub_log_div_le hd
  have hmain : Tendsto (fun d : ℕ ↦ 1 - Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlog
  have htot := hmain.add hrem
  rw [add_zero] at htot
  exact htot.congr fun d ↦ by ring

/-- Logarithmic gap equivalence `1 - C_d ~ (ln d) / d` as `d → ∞`. -/
theorem isEquivalent_one_sub_cdConst :
    (fun d : ℕ ↦ 1 - cdConst d) ~[Filter.atTop] (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) := by
  have hbig : ((fun d : ℕ ↦ 1 - cdConst d) - fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) :=
    isBigO_cdConst_sub_one_sub_log_div.neg_left.congr_left fun d ↦ by
      simp only [Pi.sub_apply]
      ring
  have hlittle : (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) =o[atTop]
      (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hprod_atTop : Tendsto (fun d : ℕ ↦ (d : ℝ) * Real.log (d : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hinv : Tendsto (fun d : ℕ ↦ ((d : ℝ) * Real.log (d : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hprod_atTop
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hlog_pos : 0 < Real.log (d : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      field_simp [hd_pos.ne', hlog_pos.ne']
    · filter_upwards [eventually_ge_atTop 2] with d hd h0
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hlog_pos : 0 < Real.log (d : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      exact absurd h0 (div_pos hlog_pos hd_pos).ne'
  exact hbig.trans_isLittleO hlittle

/-! ### 5. Exact Closed Forms for $C_2, C_3, C_4, C_5, C_6$ and $D_2, D_3$ -/

/-- Reflection identity `cdConst d = ∫_{0}^{1} cdIntegrand d (1 - y) dy` via `y = 1 - x`. -/
theorem cdConst_eq_integral_reflect (d : ℕ) :
    cdConst d = ∫ y in (0 : ℝ)..1, cdIntegrand d (1 - y) := by
  rw [cdConst_def, intervalIntegral.integral_comp_sub_left (cdIntegrand d) 1, sub_self, sub_zero]

private lemma cdIntegrand_reflect_eq (d : ℕ) (y : ℝ) :
    cdIntegrand d (1 - y) =
      (∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * y ^ m) /
        ((d : ℝ) * ∑ k ∈ Finset.range d, y ^ k) := by
  rw [cdIntegrand_def, sub_sub_cancel]

private lemma cdConst_eq_sub_of_hasDerivAt_reflect {d : ℕ} (hd : 1 ≤ d) {F : ℝ → ℝ}
    (hF : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cdIntegrand d (1 - y)) y) :
    cdConst d = F 1 - F 0 := by
  have hcont : ContinuousOn (fun y : ℝ ↦ cdIntegrand d (1 - y)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_cdIntegrand hd).comp (by fun_prop)
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [cdConst_eq_integral_reflect,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]

/-- Exact value $C_2 = \frac{\ln 2}{2}$. -/
theorem cdConst_two : cdConst 2 = Real.log 2 / 2 := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + y) / 2) (cdIntegrand 2 (1 - y)) y := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have h1 := (((hasDerivAt_id' y).const_add 1).log hy1.ne').div_const 2
    refine h1.congr_deriv ?_
    rw [cdIntegrand_reflect_eq]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hy1.ne']
  rw [cdConst_eq_sub_of_hasDerivAt_reflect (by omega) hd]
  norm_num

/-- Exact value $C_3 = \frac{\pi}{6\sqrt{3}} + \frac{\ln 3}{6}$. -/
theorem cdConst_three : cdConst 3 = Real.pi / (6 * Real.sqrt 3) + Real.log 3 / 6 := by
  let F : ℝ → ℝ := fun y ↦
    Real.log (1 + y + y ^ 2) / 6 + (Real.sqrt 3)⁻¹ * Real.arctan ((2 * y + 1) / Real.sqrt 3)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hQ_pos (y : ℝ) : 0 < 1 + y + y ^ 2 := by
    have : 0 ≤ (y + 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cdIntegrand 3 (1 - y)) y := by
    intro y _
    have hp1 : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2) (1 + 2 * y) y := by
      have h := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id' y)).add
        ((hasDerivAt_id' y).pow 2)
      exact h.congr_deriv (by simp)
    have hlog := (hp1.log (hQ_pos y).ne').div_const 6
    have hp2 : HasDerivAt (fun u : ℝ ↦ (2 * u + 1) / Real.sqrt 3) (2 / Real.sqrt 3) y := by
      have h := (((hasDerivAt_id' y).const_mul 2).add_const 1).div_const (Real.sqrt 3)
      exact h.congr_deriv (by simp)
    have harc := (hp2.arctan).const_mul (Real.sqrt 3)⁻¹
    refine (hlog.add harc).congr_deriv ?_
    rw [cdIntegrand_reflect_eq]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat]
    have hden_arc : 1 + ((2 * y + 1) / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
    field_simp [(hQ_pos y).ne', h3_pos.ne', hden_arc]
    ring_nf
    simp only [hsq3]
    ring
  rw [cdConst_eq_sub_of_hasDerivAt_reflect (by omega) hd]
  dsimp [F]
  have harg1 : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
    field_simp [h3_pos.ne']
    linarith [hsq3]
  have harg0 : (2 * (0 : ℝ) + 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by ring
  rw [harg1, harg0, Real.arctan_sqrt_three, Real.arctan_inv_sqrt_three]
  norm_num
  field_simp [h3_pos.ne']
  ring

/-- Exact value $C_4 = \frac{\pi}{8} + \frac{\ln 2}{4}$. -/
theorem cdConst_four : cdConst 4 = Real.pi / 8 + Real.log 2 / 4 := by
  let F : ℝ → ℝ := fun y ↦ Real.log (1 + y) / 4 + Real.arctan y / 2
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cdIntegrand 4 (1 - y)) y := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hy2 : 0 < 1 + y ^ 2 := by positivity
    have h1 := (((hasDerivAt_id' y).const_add 1).log hy1.ne').div_const 4
    have h2 := (Real.hasDerivAt_arctan y).div_const 2
    refine (h1.add h2).congr_deriv ?_
    rw [cdIntegrand_reflect_eq]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat]
    have hden : 1 + y + y ^ 2 + y ^ 3 ≠ 0 := by
      have : 1 + y + y ^ 2 + y ^ 3 = (1 + y) * (1 + y ^ 2) := by ring
      rw [this]
      positivity
    field_simp [hy1.ne', hy2.ne', hden]
    ring
  rw [cdConst_eq_sub_of_hasDerivAt_reflect (by omega) hd]
  dsimp [F]
  rw [Real.arctan_one, Real.arctan_zero]
  norm_num
  ring

/-- Exact value of $C_5$:
$$C_5 = \frac{1}{5}\left[\ln 2 + \frac{\pi}{2}\sqrt{\frac{5 + 2\sqrt{5}}{5}}
  + \frac{\sqrt{5} + 1}{2}\ln\left(\sin\frac{2\pi}{5}\right)
  - \frac{\sqrt{5} - 1}{2}\ln\left(\sin\frac{\pi}{5}\right)\right].$$ -/
theorem cdConst_five :
    cdConst 5 =
      (1 / 5 : ℝ) *
        (Real.log 2 + (Real.pi / 2) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) +
          ((Real.sqrt 5 + 1) / 2) * Real.log (Real.sin (2 * Real.pi / 5)) -
          ((Real.sqrt 5 - 1) / 2) * Real.log (Real.sin (Real.pi / 5))) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
  let c₁ := Real.cos (Real.pi / 5)
  let s₁ := Real.sin (Real.pi / 5)
  let c₂ := Real.cos (2 * Real.pi / 5)
  let s₂ := Real.sin (2 * Real.pi / 5)
  have hc₁ : c₁ = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hs₁_pos : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs₂_pos : 0 < s₂ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs₁_sq : s₁ ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
    change s₁ ^ 2 + c₁ ^ 2 = 1 at hsc
    rw [hc₁] at hsc
    nlinarith [hsc, hsq5]
  have hc₂ : c₂ = (Real.sqrt 5 - 1) / 4 := by
    have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    change Real.cos (2 * Real.pi / 5) = _
    rw [h2, Real.cos_two_mul, ← show c₁ = Real.cos (Real.pi / 5) from rfl, hc₁]
    nlinarith [hsq5]
  have hs₂_sq : s₂ ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    change s₂ ^ 2 + c₂ ^ 2 = 1 at hsc
    rw [hc₂] at hsc
    nlinarith [hsc, hsq5]
  have hs₁s₂ : s₁ * s₂ = Real.sqrt 5 / 4 := by
    have hsq_eq : (s₁ * s₂) ^ 2 = (Real.sqrt 5 / 4) ^ 2 := by
      rw [mul_pow, hs₁_sq, hs₂_sq]
      nlinarith [hsq5]
    nlinarith [sq_nonneg (s₁ * s₂ - Real.sqrt 5 / 4), mul_pos hs₁_pos hs₂_pos]
  let a₁ := (Real.sqrt 5 + 1) / 2
  let a₂ := (Real.sqrt 5 - 1) / 2
  let Q₁ : ℝ → ℝ := fun y ↦ (y + c₁) ^ 2 + s₁ ^ 2
  let Q₂ : ℝ → ℝ := fun y ↦ (y - c₂) ^ 2 + s₂ ^ 2
  have hQ₁_pos (y : ℝ) : 0 < Q₁ y := by dsimp [Q₁]; positivity
  have hQ₂_pos (y : ℝ) : 0 < Q₂ y := by dsimp [Q₂]; positivity
  have hQ₁_eq (y : ℝ) : Q₁ y = 1 + a₁ * y + y ^ 2 := by
    dsimp [Q₁, a₁]
    rw [hc₁, hs₁_sq]
    nlinarith [hsq5]
  have hQ₂_eq (y : ℝ) : Q₂ y = 1 - a₂ * y + y ^ 2 := by
    dsimp [Q₂, a₂]
    rw [hc₂, hs₂_sq]
    nlinarith [hsq5]
  have hQ_prod (y : ℝ) : Q₁ y * Q₂ y = 1 + y + y ^ 2 + y ^ 3 + y ^ 4 := by
    rw [hQ₁_eq, hQ₂_eq]
    dsimp [a₁, a₂]
    linear_combination -((y ^ 2) / 4) * hsq5
  let F : ℝ → ℝ := fun y ↦
    (1 / 5 : ℝ) *
      ((a₁ / 2) * Real.log (Q₁ y) - (a₂ / 2) * Real.log (Q₂ y) +
        2 * s₁ * Real.arctan ((y + c₁) / s₁) + 2 * s₂ * Real.arctan ((y - c₂) / s₂))
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cdIntegrand 5 (1 - y)) y := by
    intro y _
    have hdQ₁ : HasDerivAt Q₁ (2 * (y + c₁)) y := by
      dsimp [Q₁]
      simpa using (((hasDerivAt_id' y).add_const c₁).pow 2).add_const (s₁ ^ 2)
    have hdQ₂ : HasDerivAt Q₂ (2 * (y - c₂)) y := by
      dsimp [Q₂]
      simpa using (((hasDerivAt_id' y).sub_const c₂).pow 2).add_const (s₂ ^ 2)
    have hdL₁ := (hdQ₁.log (hQ₁_pos y).ne').const_mul (a₁ / 2)
    have hdL₂ := (hdQ₂.log (hQ₂_pos y).ne').const_mul (a₂ / 2)
    have hdA₁ := ((((hasDerivAt_id' y).add_const c₁).div_const s₁).arctan).const_mul (2 * s₁)
    have hdA₂ := ((((hasDerivAt_id' y).sub_const c₂).div_const s₂).arctan).const_mul (2 * s₂)
    have hd_all := (((hdL₁.sub hdL₂).add hdA₁).add hdA₂).const_mul (1 / 5 : ℝ)
    refine hd_all.congr_deriv ?_
    rw [cdIntegrand_reflect_eq]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat, ← hQ_prod y]
    have h1s₁ : 1 + ((y + c₁) / s₁) ^ 2 = Q₁ y / s₁ ^ 2 := by
      dsimp [Q₁]; field_simp [hs₁_pos.ne']; ring
    have h1s₂ : 1 + ((y - c₂) / s₂) ^ 2 = Q₂ y / s₂ ^ 2 := by
      dsimp [Q₂]; field_simp [hs₂_pos.ne']; ring
    rw [h1s₁, h1s₂]
    have hs₁_sq_ne : s₁ ^ 2 ≠ 0 := pow_ne_zero 2 hs₁_pos.ne'
    have hs₂_sq_ne : s₂ ^ 2 ≠ 0 := pow_ne_zero 2 hs₂_pos.ne'
    field_simp [(hQ₁_pos y).ne', (hQ₂_pos y).ne', hs₁_pos.ne', hs₂_pos.ne', hs₁_sq_ne, hs₂_sq_ne]
    rw [hQ₁_eq, hQ₂_eq]
    dsimp [a₁, a₂]
    rw [hc₁, hc₂, hs₁_sq, hs₂_sq]
    ring_nf
    simp only [hsq5]
    ring
  rw [cdConst_eq_sub_of_hasDerivAt_reflect (by omega) hd]
  dsimp [F]
  have hQ₁_0 : Q₁ 0 = 1 := by rw [hQ₁_eq]; ring
  have hQ₂_0 : Q₂ 0 = 1 := by rw [hQ₂_eq]; ring
  have hQ₁_1 : Q₁ 1 = (2 * s₂) ^ 2 := by
    rw [hQ₁_eq, mul_pow, hs₂_sq]
    dsimp [a₁]
    ring
  have hQ₂_1 : Q₂ 1 = (2 * s₁) ^ 2 := by
    rw [hQ₂_eq, mul_pow, hs₁_sq]
    dsimp [a₂]
    ring
  have harc1_0 : Real.arctan ((0 + c₁) / s₁) = 3 * Real.pi / 10 := by
    have htan : (0 + c₁) / s₁ = Real.tan (3 * Real.pi / 10) := by
      rw [zero_add, show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring,
        Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    rw [htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harc1_1 : Real.arctan ((1 + c₁) / s₁) = 2 * Real.pi / 5 := by
    have hcos10_pos : 0 < Real.cos (Real.pi / 10) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin10_pos : 0 < Real.sin (Real.pi / 10) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have htan : (1 + c₁) / s₁ = Real.tan (2 * Real.pi / 5) := by
      change (1 + Real.cos (Real.pi / 5)) / Real.sin (Real.pi / 5) = Real.tan (2 * Real.pi / 5)
      rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul, Real.sin_two_mul,
        show 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 by ring,
        Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
      field_simp [hcos10_pos.ne', hsin10_pos.ne']
      ring
    rw [htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harc2_0 : Real.arctan ((0 - c₂) / s₂) = -(Real.pi / 10) := by
    have htan : (0 - c₂) / s₂ = Real.tan (-(Real.pi / 10)) := by
      rw [zero_sub, neg_div, Real.tan_neg,
        show Real.pi / 10 = Real.pi / 2 - 2 * Real.pi / 5 by ring,
        Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    rw [htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harc2_1 : Real.arctan ((1 - c₂) / s₂) = Real.pi / 5 := by
    have hcos5_pos : 0 < c₁ := by rw [hc₁]; linarith
    have htan : (1 - c₂) / s₂ = Real.tan (Real.pi / 5) := by
      change (1 - Real.cos (2 * Real.pi / 5)) / Real.sin (2 * Real.pi / 5) = Real.tan (Real.pi / 5)
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.sin_two_mul,
        Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
      have hsin5_ne : Real.sin (Real.pi / 5) ≠ 0 := hs₁_pos.ne'
      have hcos5_ne : Real.cos (Real.pi / 5) ≠ 0 := hcos5_pos.ne'
      field_simp [hsin5_ne, hcos5_ne]
      linarith [hsc]
    rw [htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hlog₁ : Real.log ((2 * s₂) ^ 2) = 2 * Real.log 2 + 2 * Real.log s₂ := by
    rw [Real.log_pow, Real.log_mul two_ne_zero hs₂_pos.ne']
    push_cast
    ring
  have hlog₂ : Real.log ((2 * s₁) ^ 2) = 2 * Real.log 2 + 2 * Real.log s₁ := by
    rw [Real.log_pow, Real.log_mul two_ne_zero hs₁_pos.ne']
    push_cast
    ring
  have hrad_eq : (1 / 5 : ℝ) * s₁ + (3 / 5 : ℝ) * s₂ =
      (1 / 2 : ℝ) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) := by
    have hlhs_pos : 0 < (1 / 5 : ℝ) * s₁ + (3 / 5 : ℝ) * s₂ := by positivity
    have hrhs_pos : 0 < (1 / 2 : ℝ) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) := by positivity
    have hsq_rad : Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) ^ 2 = (5 + 2 * Real.sqrt 5) / 5 :=
      Real.sq_sqrt (by positivity)
    have hsq_both : ((1 / 5 : ℝ) * s₁ + (3 / 5 : ℝ) * s₂) ^ 2 =
        ((1 / 2 : ℝ) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) ^ 2 := by
      calc ((1 / 5 : ℝ) * s₁ + (3 / 5 : ℝ) * s₂) ^ 2
          = (1 / 25 : ℝ) * s₁ ^ 2 + (9 / 25 : ℝ) * s₂ ^ 2 + (6 / 25 : ℝ) * (s₁ * s₂) := by ring
        _ = (5 + 2 * Real.sqrt 5) / 20 := by
          rw [hs₁_sq, hs₂_sq, hs₁s₂]
          ring
        _ = ((1 / 2 : ℝ) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) ^ 2 := by
          rw [mul_pow, hsq_rad]
          ring
    nlinarith [sq_nonneg (((1 / 5 : ℝ) * s₁ + (3 / 5 : ℝ) * s₂) -
      (1 / 2 : ℝ) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5))]
  rw [hQ₁_0, hQ₂_0, hQ₁_1, hQ₂_1, Real.log_one, hlog₁, hlog₂, harc1_0, harc1_1, harc2_0, harc2_1]
  have ha_sub : a₁ - a₂ = 1 := by dsimp [a₁, a₂]; ring
  calc (1 / 5 : ℝ) *
        (a₁ / 2 * (2 * Real.log 2 + 2 * Real.log s₂) -
          a₂ / 2 * (2 * Real.log 2 + 2 * Real.log s₁) +
          2 * s₁ * (2 * Real.pi / 5) + 2 * s₂ * (Real.pi / 5)) -
        (1 / 5 : ℝ) * (a₁ / 2 * 0 - a₂ / 2 * 0 + 2 * s₁ * (3 * Real.pi / 10) +
          2 * s₂ * -(Real.pi / 10))
      = (1 / 5 : ℝ) *
          ((a₁ - a₂) * Real.log 2 + Real.pi * ((1 / 5 : ℝ) * s₁ + (3 / 5 : ℝ) * s₂) +
            a₁ * Real.log s₂ - a₂ * Real.log s₁) := by ring
    _ = (1 / 5 : ℝ) *
        (Real.log 2 + (Real.pi / 2) * Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) +
          ((Real.sqrt 5 + 1) / 2) * Real.log (Real.sin (2 * Real.pi / 5)) -
          ((Real.sqrt 5 - 1) / 2) * Real.log (Real.sin (Real.pi / 5))) := by
        rw [ha_sub, hrad_eq]
        dsimp [a₁, a₂, s₁, s₂]
        ring

/-- Exact value $C_6 = \frac{\pi \sqrt{3}}{12} + \frac{\ln 2}{6} + \frac{\ln 3}{12}$. -/
theorem cdConst_six :
    cdConst 6 = Real.pi * Real.sqrt 3 / 12 + Real.log 2 / 6 + Real.log 3 / 12 := by
  let F : ℝ → ℝ := fun y ↦
    Real.log (1 + y) / 6 - Real.log (1 - y + y ^ 2) / 12 + Real.log (1 + y + y ^ 2) / 12 +
      (2 * Real.sqrt 3)⁻¹ * Real.arctan ((2 * y - 1) / Real.sqrt 3) +
      (2 * Real.sqrt 3)⁻¹ * Real.arctan ((2 * y + 1) / Real.sqrt 3)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hQm_pos (y : ℝ) : 0 < 1 - y + y ^ 2 := by
    have : 0 ≤ (y - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hQp_pos (y : ℝ) : 0 < 1 + y + y ^ 2 := by
    have : 0 ≤ (y + 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cdIntegrand 6 (1 - y)) y := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hp1 := (((hasDerivAt_id' y).const_add 1).log hy1.ne').div_const 6
    have hp_m : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2) (-1 + 2 * y) y := by
      have h := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).add
        ((hasDerivAt_id' y).pow 2)
      exact h.congr_deriv (by simp)
    have hp_p : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2) (1 + 2 * y) y := by
      have h := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id' y)).add
        ((hasDerivAt_id' y).pow 2)
      exact h.congr_deriv (by simp)
    have hlog_m := (hp_m.log (hQm_pos y).ne').div_const 12
    have hlog_p := (hp_p.log (hQp_pos y).ne').div_const 12
    have ha_m : HasDerivAt (fun u : ℝ ↦ (2 * u - 1) / Real.sqrt 3) (2 / Real.sqrt 3) y := by
      have h := (((hasDerivAt_id' y).const_mul 2).sub_const 1).div_const (Real.sqrt 3)
      exact h.congr_deriv (by simp)
    have ha_p : HasDerivAt (fun u : ℝ ↦ (2 * u + 1) / Real.sqrt 3) (2 / Real.sqrt 3) y := by
      have h := (((hasDerivAt_id' y).const_mul 2).add_const 1).div_const (Real.sqrt 3)
      exact h.congr_deriv (by simp)
    have harc_m := (ha_m.arctan).const_mul (2 * Real.sqrt 3)⁻¹
    have harc_p := (ha_p.arctan).const_mul (2 * Real.sqrt 3)⁻¹
    refine ((((hp1.sub hlog_m).add hlog_p).add harc_m).add harc_p).congr_deriv ?_
    rw [cdIntegrand_reflect_eq]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat]
    have hfact : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 =
        (1 + y) * (1 - y + y ^ 2) * (1 + y + y ^ 2) := by ring
    rw [hfact]
    have hden_m : 1 + ((2 * y - 1) / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
    have hden_p : 1 + ((2 * y + 1) / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
    field_simp [hy1.ne', (hQm_pos y).ne', (hQp_pos y).ne', h3_pos.ne', hden_m, hden_p]
    ring_nf
    simp only [hsq3, hsq3_4]
    ring
  rw [cdConst_eq_sub_of_hasDerivAt_reflect (by omega) hd]
  dsimp [F]
  have ha1_m : (2 * (1 : ℝ) - 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by ring
  have ha1_p : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
    field_simp [h3_pos.ne']
    linarith [hsq3]
  have ha0_m : (2 * (0 : ℝ) - 1) / Real.sqrt 3 = -(Real.sqrt 3)⁻¹ := by ring
  have ha0_p : (2 * (0 : ℝ) + 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by ring
  rw [ha1_m, ha1_p, ha0_m, ha0_p, Real.arctan_neg, Real.arctan_sqrt_three,
    Real.arctan_inv_sqrt_three]
  norm_num
  field_simp [h3_pos.ne']
  ring_nf
  simp only [hsq3]
  ring

/-- Exact value of $D_2$: $D_2 = \frac{5 - 2\gamma}{8} - \frac{\ln 2}{4}$. -/
theorem ddConst_two : ddConst 2 = (5 - 2 * Real.eulerMascheroniConstant) / 8 - Real.log 2 / 4 := by
  rw [ddConst_def, cdConst_two]
  norm_num
  ring

/-- Relation $D_3 = 1 - \frac{\gamma}{3} - C_3$. -/
theorem ddConst_three : ddConst 3 = 1 - Real.eulerMascheroniConstant / 3 - cdConst 3 := by
  rw [ddConst_def]
  norm_num
  ring

/-- Explicit closed form $D_3 = 1 - \frac{\gamma}{3} - \frac{\pi}{6\sqrt{3}} - \frac{\ln 3}{6}$. -/
theorem ddConst_three_explicit :
    ddConst 3 =
      1 - Real.eulerMascheroniConstant / 3 - Real.pi / (6 * Real.sqrt 3) - Real.log 3 / 6 := by
  rw [ddConst_three, cdConst_three]
  ring

end Papers.arxiv_2607_01463
