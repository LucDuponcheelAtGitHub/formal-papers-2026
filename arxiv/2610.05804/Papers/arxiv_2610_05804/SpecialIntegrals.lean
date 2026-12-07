module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Special Integrals, Hypergeometric Moments, and Laplace Transforms for Branching Diffusions

This module formalizes the exponential-integral, hypergeometric, Gamma-asymptotic, and Laplace
transform identities used to invert the one-ancestor Laplace transform and compute population
moments in `arXiv:2610.05804` (Table 1 and Appendix D), under standard Lean axioms:

1. **Scaled integral and half-line integrability of $E_1$**:
   $E_1(z) = \int_1^\infty e^{-z \tau} \frac{d\tau}{\tau}$ ($z > 0$) and integrability on
   $(0, \infty)$ of $u^n e^{-s u} e^{(c - 1) u} E_1(c u)$ and
   $u^n e^{-s u} \left(E_1(u) - E_1(c u) e^{(c - 1) u}\right)$ for all $c > 0$, $s > -1$,
   $n \in \mathbb{N}$.
2. **Euler-integral hypergeometric continuation and Appendix D moment integrals**:
   $\mathrm{eulerHypergeomOneNat}(n, z) = (n + 1) \int_0^1 \frac{w^n}{1 - z w}\,dw$ on
   $(-\infty, 1)$, its quadratic Taylor remainder at $z = 0$, bridge to `ordinaryHypergeometric`
   on $|z| < 1$, finite geometric-harmonic form, moments of $E_1$, and uniform quantitative
   remainder bounds for $\int_0^\infty u^{\lambda \theta + n - 1} e^{-u}\,du$.
3. **Laplace transform table and combined $E_1$ difference transforms**:
   all nine entries of Table 1 together with the Laplace transform of
   $E_1(u) - E_1((1 + a) u) e^{a u}$ for all $s > -1$ (including $s = 0$ and $s = a$).

## Main declarations

- `integrableOn_exp_neg_mul_div_Ioi_one`, `expIntegralE1_eq_integral_Ioi_one`,
  `integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi_of_gt_neg_one`,
  `integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi`,
  `integrableOn_pow_mul_exp_mul_expIntegralE1_sub_Ioi`: scaled integral and integrability.
- `eulerHypergeomOneNat`, `eulerHypergeomOneNat_def`, `eulerHypergeomOneNat_zero`,
  `continuousAt_eulerHypergeomOneNat`, `continuousOn_eulerHypergeomOneNat`,
  `eulerHypergeomOneNat_sub_linear_le`, `isBigO_eulerHypergeomOneNat_sub_linear`,
  `eulerHypergeomOneNat_eq_ordinaryHypergeometric`,
  `eulerHypergeomOneNat_eq_sum_of_lt_one`: Euler-integral continuation on $(-\infty, 1)$.
- `integrableOn_pow_mul_expIntegralE1_Ioi`, `integral_Ioi_pow_mul_expIntegralE1`,
  `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_eulerHypergeomOneNat`,
  `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_ordinaryHypergeometric`,
  `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum`,
  `integral_Ioi_exp_mul_expIntegralE1_eq`: Appendix D exponential-integral moments.
- `exists_integral_Ioi_rpow_sub_one_mul_exp_neg_sub_le`,
  `exists_integral_Ioi_rpow_add_nat_sub_one_mul_exp_neg_sub_le`,
  `isBigO_integral_Ioi_rpow_mul_theta_sub_one_exp_neg`,
  `isBigO_integral_Ioi_rpow_mul_theta_add_nat_sub_one_exp_neg`: Gamma expansions.
- `laplace_linear_exp_neg_sub_one`, `laplace_scaled_linear_exp_neg_add_one`,
  `laplace_neg_mul_exp_sub_one`, `exists_laplace_regularized_rpow_exp_neg_sub_log_le`,
  `isBigO_laplace_regularized_rpow_exp_neg_sub_log`,
  `laplace_expIntegralE1_add_log_mul_exp`, `laplace_expIntegralE1_of_gt_neg_one`,
  `laplace_expIntegralE1`, `laplace_mul_exp_neg`, `laplace_one_sub_mul_exp_neg`,
  `laplace_sub_two_mul_exp_neg_add_one`, `laplace_expIntegralE1_mul_exp`,
  `integral_Ioi_expIntegralE1_mul_exp`, `laplace_expIntegralE1_sub_mul_exp`,
  `integral_Ioi_expIntegralE1_sub_mul_exp`,
  `laplace_expIntegralE1_sub_mul_exp_self`: Table 1 and combined $E_1$ Laplace transforms.
- `not_integrableOn_surface_rpow_of_id`: divergence of the unbounded-exponent
  `λ(u) = u` surface power-kernel integral on `(0, ∞)`.

## Source correspondence

- `Multitype_branching_paper_ArXiv.tex`:
  - Section 4.2 (Theorem 1, line 461):
    `not_integrableOn_surface_rpow_of_id`.
  - Table 1 (rows 1–9, lines 923–945):
    `expIntegralE1_eq_integral_Ioi_one`, `laplace_linear_exp_neg_sub_one`,
    `laplace_scaled_linear_exp_neg_add_one`, `laplace_neg_mul_exp_sub_one`,
    `exists_laplace_regularized_rpow_exp_neg_sub_log_le`,
    `isBigO_laplace_regularized_rpow_exp_neg_sub_log`,
    `laplace_expIntegralE1_add_log_mul_exp`, `laplace_expIntegralE1`,
    `laplace_mul_exp_neg`, `laplace_one_sub_mul_exp_neg`,
    `laplace_sub_two_mul_exp_neg_add_one`, `laplace_expIntegralE1_sub_mul_exp`,
    `integral_Ioi_expIntegralE1_sub_mul_exp`, `laplace_expIntegralE1_sub_mul_exp_self`.
  - Appendix D:
    - Eq. (51) (line 1065): `integrableOn_pow_mul_expIntegralE1_Ioi`,
      `integral_Ioi_pow_mul_expIntegralE1`.
    - Eq. (54) (lines 1066–1069): `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum`,
      `integral_Ioi_exp_mul_expIntegralE1_eq`.
    - Eq. (55) (line 1070): `eulerHypergeomOneNat`,
      `eulerHypergeomOneNat_eq_ordinaryHypergeometric`,
      `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_eulerHypergeomOneNat`,
      `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_ordinaryHypergeometric`.
    - Appendix D (lines 1071–1074): `exists_integral_Ioi_rpow_sub_one_mul_exp_neg_sub_le`,
      `exists_integral_Ioi_rpow_add_nat_sub_one_mul_exp_neg_sub_le`,
      `isBigO_integral_Ioi_rpow_mul_theta_sub_one_exp_neg`,
      `isBigO_integral_Ioi_rpow_mul_theta_add_nat_sub_one_exp_neg`.

## Formalization Notes

None. Note on hypergeometric analytic continuation: in Appendix D,
${}_2F_1(1, n + 1; n + 2; 1 - e^{\alpha t})$ denotes the standard analytic continuation along
$(-\infty, 1)$ when $\alpha t \ge \log 2$ (outside the unit-disk series domain of Mathlib's
`ordinaryHypergeometric`). Both the unconditional Euler-integral form `eulerHypergeomOneNat`
and the `ordinaryHypergeometric` series form on $|1 - e^{\alpha t}| < 1$ are proved here.
-/

public section

namespace Papers.arxiv_2610_05804

open Asymptotics Filter Finset MeasureTheory Real Set
open scoped ContDiff Nat Topology

/-! ### 1. Scaled integral representation and global integrability of `Real.expIntegralE1` -/

/-- For every $z > 0$, the rescaled kernel $\tau \mapsto e^{-z \tau} / \tau$ is Lebesgue
integrable on $(1, \infty)$. -/
theorem integrableOn_exp_neg_mul_div_Ioi_one {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun τ : ℝ ↦ exp (-z * τ) / τ) (Ioi 1) := by
  have hcomp : IntegrableOn (fun τ : ℝ ↦ exp (-(z * τ)) / (z * τ)) (Ioi 1) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ exp (-t) / t) 1 hz).2
      (by simpa only [mul_one] using integrableOn_exp_neg_div_Ioi hz)
  exact IntegrableOn.congr_fun (hcomp.const_mul z) (fun _ _ ↦ by field_simp [hz.ne'])
    measurableSet_Ioi

/-- Rescaled integral representation $E_1(z) = \int_1^\infty e^{-z \tau} \frac{d\tau}{\tau}$ for
every $z > 0$. -/
theorem expIntegralE1_eq_integral_Ioi_one {z : ℝ} (hz : 0 < z) :
    expIntegralE1 z = ∫ τ in Ioi (1 : ℝ), exp (-z * τ) / τ := by
  have hcongr : ∫ τ in Ioi (1 : ℝ), exp (-z * τ) / τ =
      ∫ τ in Ioi (1 : ℝ), z * (exp (-(z * τ)) / (z * τ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by field_simp [hz.ne']
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun t : ℝ ↦ exp (-t) / t) 1 hz,
    mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul, expIntegralE1_apply]

private lemma linear_denom_pos {c b τ : ℝ} (hc : 0 < c) (hb : 0 < b) (hτ : 1 < τ) :
    0 < c * τ + b - c := by
  rw [show c * τ + b - c = c * (τ - 1) + b by ring]
  have hsub : 0 < τ - 1 := sub_pos.mpr hτ
  positivity

private lemma integrableOn_tau_rational_Ioi_one (n : ℕ) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    IntegrableOn (fun τ : ℝ ↦ (n ! : ℝ) / (τ * (c * τ + b - c) ^ (n + 1))) (Ioi 1) := by
  let m : ℝ := min c b
  have hm : 0 < m := lt_min hc hb
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
    ((n ! : ℝ) / (b ^ n * m))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 1 < τ)
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hden : 0 < c * τ + b - c := linear_denom_pos hc hb hτ
  have hge_b : b ≤ c * τ + b - c := by linarith [mul_nonneg hc.le (sub_pos.mpr hτ).le]
  have hge_m : m * τ ≤ c * τ + b - c := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left c b) (sub_pos.mpr hτ).le, min_le_right c b]
  have hpow : b ^ n * (m * τ) ≤ (c * τ + b - c) ^ (n + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hb.le hge_b n) hge_m (mul_nonneg hm.le hτ0.le)
      (pow_nonneg hden.le n)
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hτ0.le (pow_nonneg hden.le _))),
    show (n ! : ℝ) / (b ^ n * m) * τ ^ (-2 : ℝ) = (n ! : ℝ) / (τ * (b ^ n * (m * τ))) by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hτ0.le, rpow_natCast]
      field_simp [hτ0.ne', hb.ne', hm.ne']]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hpow hτ0.le)

private lemma inner_u_integral_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), u ^ n * exp (-(r * u)) = (n ! : ℝ) / r ^ (n + 1) := by
  rw [show (∫ u in Ioi (0 : ℝ), u ^ n * exp (-(r * u))) =
      ∫ u in Ioi (0 : ℝ), u ^ (((n : ℝ) + 1) - 1) * exp (-(r * u)) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [add_sub_cancel_right, rpow_natCast],
    integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity : 0 < (n : ℝ) + 1) hr,
    Gamma_nat_eq_factorial, rpow_neg hr.le, ← Nat.cast_succ, rpow_natCast, Nat.succ_eq_add_one,
    inv_eq_one_div]; ring

private lemma integrable_prod_tau_u (n : ℕ) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ n * exp (-((c * p.1 + b - c) * p.2)) / p.1)
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 1 < τ)
    refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) + 1) (by positivity)
      (linear_denom_pos hc hb hτ) le_rfl).congr_fun (fun u (hu : 0 < u) ↦ by
        rw [add_sub_cancel_right, rpow_natCast]) measurableSet_Ioi).div_const τ
  · refine (integrableOn_tau_rational_Ioi_one n hc hb).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 1 < τ)
    have hτ0 : 0 < τ := zero_lt_one.trans hτ
    have hnorm : ∫ u in Ioi (0 : ℝ), ‖u ^ n * exp (-((c * τ + b - c) * u)) / τ‖ =
        (∫ u in Ioi (0 : ℝ), u ^ n * exp (-((c * τ + b - c) * u))) / τ := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
        Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hu.le n) (exp_nonneg _)) hτ0.le)
    rw [hnorm, inner_u_integral_eq n (linear_denom_pos hc hb hτ), div_div]; ring

private lemma fiber_tau_integral_eq (n : ℕ) {c b u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ∫ τ in Ioi (1 : ℝ), u ^ n * exp (-((c * τ + b - c) * u)) / τ =
      u ^ n * exp ((c - b) * u) * expIntegralE1 (c * u) := by
  rw [expIntegralE1_eq_integral_Ioi_one (mul_pos hc hu), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  have hexp : exp (-((c * τ + b - c) * u)) = exp ((c - b) * u) * exp (-(c * u) * τ) := by
    rw [← exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma integrableOn_and_integral_pow_mul_exp_sub_mul_expIntegralE1 (n : ℕ) {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * exp ((c - b) * u) * expIntegralE1 (c * u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u ^ n * exp ((c - b) * u) * expIntegralE1 (c * u) =
        ∫ τ in Ioi (1 : ℝ), (n ! : ℝ) / (τ * (c * τ + b - c) ^ (n + 1)) := by
  have hprod := integrable_prod_tau_u n hc hb
  have hint : IntegrableOn
      (fun u : ℝ ↦ u ^ n * exp ((c - b) * u) * expIntegralE1 (c * u)) (Ioi 0) :=
    IntegrableOn.congr_fun hprod.swap.integral_prod_left
      (fun u (hu : 0 < u) ↦ fiber_tau_integral_eq n hc hu) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have h1 : ∫ u in Ioi (0 : ℝ), u ^ n * exp ((c - b) * u) * expIntegralE1 (c * u) =
      ∫ u in Ioi (0 : ℝ), ∫ τ in Ioi (1 : ℝ), u ^ n * exp (-((c * τ + b - c) * u)) / τ :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
      (fiber_tau_integral_eq n hc hu).symm
  rw [h1, ← integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 1 < τ) ↦ ?_
  rw [integral_div, inner_u_integral_eq n (linear_denom_pos hc hb hτ), div_div, mul_comm _ τ]

/-- Global half-line integrability of $u \mapsto u^n e^{-s u} (e^{(c - 1) u} E_1(c u))$ for every
$n \in \mathbb{N}$, $c > 0$, and $s > -1$. -/
theorem integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi_of_gt_neg_one (n : ℕ) {c s : ℝ}
    (hc : 0 < c) (hs : -1 < s) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ n * exp (-s * u) * (exp ((c - 1) * u) * expIntegralE1 (c * u)))
      (Ioi 0) := by
  refine (integrableOn_and_integral_pow_mul_exp_sub_mul_expIntegralE1 n hc
    (by linarith : 0 < 1 + s)).1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hexp : exp ((c - (1 + s)) * u) = exp (-s * u) * exp ((c - 1) * u) := by
    rw [← exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Global half-line integrability of $u \mapsto u^n e^{(c - 1) u} E_1(c u)$ for every
$n \in \mathbb{N}$ and $c > 0$. -/
theorem integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * exp ((c - 1) * u) * expIntegralE1 (c * u)) (Ioi 0) :=
  (integrableOn_and_integral_pow_mul_exp_sub_mul_expIntegralE1 n hc zero_lt_one).1

/-- Global half-line integrability of the difference kernel
$u \mapsto u^n e^{-s u} \left(E_1(u) - E_1(c u) e^{(c - 1) u}\right)$ for every $n \in \mathbb{N}$,
$c > 0$, and $s > -1$. -/
theorem integrableOn_pow_mul_exp_mul_expIntegralE1_sub_Ioi (n : ℕ) {c s : ℝ}
    (hc : 0 < c) (hs : -1 < s) :
    IntegrableOn
      (fun u : ℝ ↦
        u ^ n * exp (-s * u) * (expIntegralE1 u - expIntegralE1 (c * u) * exp ((c - 1) * u)))
      (Ioi 0) := by
  have h1 := integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi_of_gt_neg_one n zero_lt_one hs
  have h2 := integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi_of_gt_neg_one n hc hs
  refine IntegrableOn.congr_fun (h1.sub h2) (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]
  rw [sub_self, zero_mul, exp_zero, one_mul, one_mul]
  ring

/-! ### 2. Euler-integral hypergeometric continuation and Appendix D moment identities -/

/-- Euler-integral analytic continuation
$(n + 1) \int_0^1 \frac{w^n}{1 - z w}\,dw$ of Gauss's hypergeometric function
${}_2F_1(1, n + 1; n + 2; z)$ on $(-\infty, 1)$. -/
noncomputable def eulerHypergeomOneNat (n : ℕ) (z : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∫ w in (0 : ℝ)..1, w ^ n / (1 - z * w)

/-- Definitional unfolding of `eulerHypergeomOneNat`. -/
lemma eulerHypergeomOneNat_def (n : ℕ) (z : ℝ) :
    eulerHypergeomOneNat n z = ((n : ℝ) + 1) * ∫ w in (0 : ℝ)..1, w ^ n / (1 - z * w) := by rfl

private lemma min_le_one_sub_mul_of_mem_Icc {z w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    min (1 : ℝ) (1 - z) ≤ 1 - z * w := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (1 - z)) (sub_nonneg.mpr hw.2)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (1 - z)) hw.1
  linarith

private lemma one_sub_mul_pos_of_lt_one {z w : ℝ} (hz : z < 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    0 < 1 - z * w :=
  (lt_min zero_lt_one (sub_pos.mpr hz)).trans_le (min_le_one_sub_mul_of_mem_Icc hw)

private lemma intervalIntegrable_pow_div_one_sub_mul (n : ℕ) {z : ℝ} (hz : z < 1) :
    IntervalIntegrable (fun w : ℝ ↦ w ^ n / (1 - z * w)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact (continuousOn_pow n).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    fun w hw ↦ (one_sub_mul_pos_of_lt_one hz hw).ne'

@[simp, grind =]
lemma eulerHypergeomOneNat_zero (n : ℕ) : eulerHypergeomOneNat n 0 = 1 := by
  rw [eulerHypergeomOneNat_def]
  simp only [zero_mul, sub_zero, div_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero]
  exact mul_div_cancel₀ 1 (by positivity : ((n : ℝ) + 1) ≠ 0)

/-- Continuity of `eulerHypergeomOneNat n` at every $z < 1$. -/
theorem continuousAt_eulerHypergeomOneNat (n : ℕ) {z : ℝ} (hz : z < 1) :
    ContinuousAt (eulerHypergeomOneNat n) z := by
  let r : ℝ := (z + 1) / 2
  have hzr : z < r := by dsimp [r]; linarith
  have hm : 0 < min (1 : ℝ) (1 - r) := lt_min zero_lt_one (by dsimp [r]; linarith)
  refine continuousAt_const.mul (intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ : ℝ ↦ 1 / min (1 : ℝ) (1 - r)) ?_ ?_ intervalIntegrable_const ?_)
  · filter_upwards [Iio_mem_nhds hzr] with _ _ using Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Iio_mem_nhds hzr] with x (hx : x < r)
    filter_upwards with w hw
    rw [uIoc_of_le zero_le_one] at hw
    have hden_r : min (1 : ℝ) (1 - r) ≤ 1 - x * w :=
      (min_le_min_left 1 (by linarith : 1 - r ≤ 1 - x)).trans
        (min_le_one_sub_mul_of_mem_Icc ⟨hw.1.le, hw.2⟩)
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hw.1.le n) (hm.trans_le hden_r).le)]
    exact div_le_div₀ zero_le_one (pow_le_one₀ hw.1.le hw.2) hm hden_r
  · filter_upwards with w hw
    rw [uIoc_of_le zero_le_one] at hw
    have hne : 1 - z * w ≠ 0 := (one_sub_mul_pos_of_lt_one hz ⟨hw.1.le, hw.2⟩).ne'
    fun_prop (disch := assumption)

/-- Continuity of `eulerHypergeomOneNat n` on $(-\infty, 1)$. -/
theorem continuousOn_eulerHypergeomOneNat (n : ℕ) :
    ContinuousOn (eulerHypergeomOneNat n) (Iio 1) :=
  fun _ hz ↦ (continuousAt_eulerHypergeomOneNat n hz).continuousWithinAt

/-- Uniform quantitative quadratic Taylor remainder bound for `eulerHypergeomOneNat n` on
$|z| \le 1 / 2$:
$\left|\mathrm{eulerHypergeomOneNat}(n, z) - \left(1 + \frac{n + 1}{n + 2} z\right)\right|
\le 2 (n + 1) z^2$. -/
theorem eulerHypergeomOneNat_sub_linear_le (n : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |eulerHypergeomOneNat n z - (1 + ((n : ℝ) + 1) / ((n : ℝ) + 2) * z)| ≤
      2 * ((n : ℝ) + 1) * z ^ 2 := by
  have hz1 : z < 1 := by linarith [(abs_le.mp hz).2]
  have hint_full := intervalIntegrable_pow_div_one_sub_mul n hz1
  have hint_pow0 : IntervalIntegrable (fun w : ℝ ↦ w ^ n) volume 0 1 :=
    (continuousOn_pow n).intervalIntegrable
  have hint_pow1 : IntervalIntegrable (fun w : ℝ ↦ z * w ^ (n + 1)) volume 0 1 :=
    ((continuousOn_pow (n + 1)).const_mul z).intervalIntegrable
  have hlin0 : ((n : ℝ) + 1) * ∫ w in (0 : ℝ)..1, w ^ n = 1 := by
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    exact mul_div_cancel₀ 1 (by positivity : ((n : ℝ) + 1) ≠ 0)
  have hlin1 : ((n : ℝ) + 1) * ∫ w in (0 : ℝ)..1, z * w ^ (n + 1) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * z := by
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]; push_cast; ring
  have hdiff : eulerHypergeomOneNat n z - (1 + ((n : ℝ) + 1) / ((n : ℝ) + 2) * z) =
      ((n : ℝ) + 1) * z ^ 2 * ∫ w in (0 : ℝ)..1, w ^ (n + 2) / (1 - z * w) := by
    have hint_int : ∫ w in (0 : ℝ)..1, z ^ 2 * (w ^ (n + 2) / (1 - z * w)) =
        ∫ w in (0 : ℝ)..1, (w ^ n / (1 - z * w) - (w ^ n + z * w ^ (n + 1))) := by
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hw
      have hne : 1 - z * w ≠ 0 := (one_sub_mul_pos_of_lt_one hz1 hw).ne'
      field_simp [hne]; ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hint_full (hint_pow0.add hint_pow1),
      intervalIntegral.integral_add hint_pow0 hint_pow1] at hint_int
    have hmul := congrArg (((n : ℝ) + 1) * ·) hint_int
    rw [mul_sub, mul_add, hlin0, hlin1, ← eulerHypergeomOneNat_def] at hmul; linarith
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) * z ^ 2),
    intervalIntegral.integral_of_le zero_le_one]
  have hint_rem : IntegrableOn (fun w : ℝ ↦ w ^ (n + 2) / (1 - z * w)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_pow_div_one_sub_mul (n + 2) hz1)
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun w hw ↦
    div_nonneg (pow_nonneg hw.1.le _) (one_sub_mul_pos_of_lt_one hz1 ⟨hw.1.le, hw.2⟩).le)]
  have hle2 : ∫ w in Ioc (0 : ℝ) 1, w ^ (n + 2) / (1 - z * w) ≤ 2 := by
    calc ∫ w in Ioc (0 : ℝ) 1, w ^ (n + 2) / (1 - z * w)
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 : ℝ) := by
        refine setIntegral_mono_on hint_rem (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun w hw ↦ ?_
        have hzw : z * w ≤ 1 / 2 := by
          have hz_hi : z ≤ 1 / 2 := (abs_le.mp hz).2
          rcases le_or_gt z 0 with hz0 | hz0
          · linarith [mul_nonpos_of_nonpos_of_nonneg hz0 hw.1.le]
          · linarith [mul_le_mul_of_nonneg_left hw.2 hz0.le]
        calc w ^ (n + 2) / (1 - z * w)
          _ ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one (pow_le_one₀ hw.1.le hw.2) (by norm_num)
              (by linarith)
          _ = 2 := by norm_num
      _ = 2 := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]; simp
  calc ((n : ℝ) + 1) * z ^ 2 * ∫ w in Ioc (0 : ℝ) 1, w ^ (n + 2) / (1 - z * w)
    _ ≤ ((n : ℝ) + 1) * z ^ 2 * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
    _ = 2 * ((n : ℝ) + 1) * z ^ 2 := by ring

/-- Quadratic Taylor asymptotic at $z = 0$:
$\mathrm{eulerHypergeomOneNat}(n, z) - \left(1 + \frac{n + 1}{n + 2} z\right) = \mathcal{O}(z^2)$
as $z \to 0$. -/
theorem isBigO_eulerHypergeomOneNat_sub_linear (n : ℕ) :
    (fun z : ℝ ↦ eulerHypergeomOneNat n z - (1 + ((n : ℝ) + 1) / ((n : ℝ) + 2) * z)) =O[𝓝 0]
      (fun z : ℝ ↦ z ^ 2) := by
  refine IsBigO.of_bound (2 * ((n : ℝ) + 1)) ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
    with z hz
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg z)]
  exact eulerHypergeomOneNat_sub_linear_le n (abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩)

/-- Identification of `eulerHypergeomOneNat n z` with Mathlib's `ordinaryHypergeometric`
(${}_2F_1(1, n + 1; n + 2; z)$) on the unit interval $|z| < 1$. -/
theorem eulerHypergeomOneNat_eq_ordinaryHypergeometric (n : ℕ) {z : ℝ} (hz : |z| < 1) :
    eulerHypergeomOneNat n z =
      ordinaryHypergeometric (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2) z := by
  have ha : 0 < (n : ℝ) + 1 := by positivity
  rw [ordinaryHypergeometric_symm (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2) z,
    ordinaryHypergeometric_eq_euler_integral (1 : ℝ) ha (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
      hz, eulerHypergeomOneNat_def]
  have hGamma :
      Gamma ((n : ℝ) + 2) / (Gamma ((n : ℝ) + 1) * Gamma ((n : ℝ) + 2 - ((n : ℝ) + 1))) =
        (n : ℝ) + 1 := by
    rw [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring, Gamma_one, mul_one,
      show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, Gamma_add_one ha.ne',
      mul_div_cancel_right₀ _ (Gamma_pos_of_pos ha).ne']
  rw [hGamma]; congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring,
    show (n : ℝ) + 2 - ((n : ℝ) + 1) - 1 = 0 by ring,
    rpow_natCast, rpow_zero, mul_one, rpow_neg_one, div_eq_mul_inv]

/-- Closed-form finite geometric-harmonic evaluation of `eulerHypergeomOneNat n z` for
$z < 1$ with $z \ne 0$:
$\mathrm{eulerHypergeomOneNat}(n, z) =
-\frac{n + 1}{z^{n + 1}} \left(\log(1 - z) + \sum_{l = 1}^n \frac{z^l}{l}\right)$. -/
theorem eulerHypergeomOneNat_eq_sum_of_lt_one (n : ℕ) {z : ℝ} (hz : z < 1) (hz0 : z ≠ 0) :
    eulerHypergeomOneNat n z =
      -(((n : ℝ) + 1) / z ^ (n + 1)) *
        (log (1 - z) + ∑ l ∈ Icc 1 n, z ^ l / (l : ℝ)) := by
  have hint_l : IntervalIntegrable (fun w : ℝ ↦ z / (1 - z * w)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun w hw ↦ (one_sub_mul_pos_of_lt_one hz hw).ne'
  have hint_log : ∫ w in (0 : ℝ)..1, z / (1 - z * w) = -log (1 - z) := by
    have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -log (1 - z * t)) (z / (1 - z * w)) w := by
      intro w hw
      rw [Set.uIcc_of_le zero_le_one] at hw
      have hpos : 0 < 1 - z * w := one_sub_mul_pos_of_lt_one hz hw
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - z * t) (-z) w := by
        simpa using ((hasDerivAt_id w).const_mul z).const_sub 1
      refine (hd1.log hpos.ne').neg.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_l]
    simp
  have hint_r : IntervalIntegrable (fun w : ℝ ↦ ∑ k ∈ range n, z ^ (k + 1) * w ^ k) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hint_sum : ∫ w in (0 : ℝ)..1, (∑ k ∈ range n, z ^ (k + 1) * w ^ k) =
      ∑ l ∈ Icc 1 n, z ^ l / (l : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_finsetSum (range n) fun k _ ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (((continuousOn_pow k).const_mul (z ^ (k + 1))).intervalIntegrable)]
    have h1 : ∑ k ∈ range n, ∫ w in Ioc (0 : ℝ) 1, z ^ (k + 1) * w ^ k =
        ∑ k ∈ range n, z ^ (k + 1) / ((k : ℝ) + 1) :=
      sum_congr rfl fun k _ ↦ by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]; ring
    rw [h1, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
    exact sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have hscaled : z ^ (n + 1) * ∫ w in (0 : ℝ)..1, w ^ n / (1 - z * w) =
      -(log (1 - z) + ∑ l ∈ Icc 1 n, z ^ l / (l : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ w in (0 : ℝ)..1, z ^ (n + 1) * (w ^ n / (1 - z * w)) =
        ∫ w in (0 : ℝ)..1, (z / (1 - z * w) - ∑ k ∈ range n, z ^ (k + 1) * w ^ k) := by
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hw
      have hne : 1 - z * w ≠ 0 := (one_sub_mul_pos_of_lt_one hz hw).ne'
      have hgeom := geom_sum_mul_neg (z * w) n
      have hsum_z : ∑ k ∈ range n, z ^ (k + 1) * w ^ k = z * ∑ k ∈ range n, (z * w) ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [mul_pow, pow_succ]; ring
      rw [hsum_z, eq_sub_iff_add_eq]; field_simp [hne]
      have hpow_zw : z * (z * w) ^ n = z ^ (n + 1) * w ^ n := by rw [mul_pow, pow_succ']; ring
      rw [← hpow_zw]; linear_combination z * hgeom
    rw [hcongr, intervalIntegral.integral_sub hint_l hint_r, hint_log, hint_sum]; ring
  have hint_val : ∫ w in (0 : ℝ)..1, w ^ n / (1 - z * w) =
      -(log (1 - z) + ∑ l ∈ Icc 1 n, z ^ l / (l : ℝ)) / z ^ (n + 1) :=
    (eq_div_iff (pow_ne_zero (n + 1) hz0)).mpr (by linarith)
  rw [eulerHypergeomOneNat_def, hint_val]; ring

private lemma tau_integral_eq_eulerHypergeomOneNat (n : ℕ) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∫ τ in Ioi (1 : ℝ), (n ! : ℝ) / (τ * (c * τ + b - c) ^ (n + 1)) =
      (n ! : ℝ) / (((n : ℝ) + 1) * b ^ (n + 1)) * eulerHypergeomOneNat n (1 - c / b) := by
  let ψ : ℝ → ℝ := fun w ↦ 1 + b / c * (w⁻¹ - 1)
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-(b / (c * w ^ 2))) (Ioo 0 1) w := by
    intro w hw
    have hd_inv : HasDerivAt (fun t : ℝ ↦ t⁻¹ - 1) (-(w ^ 2)⁻¹) w := by
      simpa using (hasDerivAt_inv hw.1.ne').sub_const 1
    exact (((hd_inv.const_mul (b / c)).const_add 1).congr_deriv
      (by field_simp [hc.ne', hw.1.ne'])).hasDerivWithinAt
  have hinj : InjOn ψ (Ioo 0 1) := by
    intro w₁ _ w₂ _ heq
    have hbc_ne : b / c ≠ 0 := div_ne_zero hb.ne' hc.ne'
    have h1 : b / c * (w₁⁻¹ - 1) = b / c * (w₂⁻¹ - 1) := by dsimp only [ψ] at heq; linarith
    exact inv_injective (by linarith [mul_left_cancel₀ hbc_ne h1])
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext τ
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    refine ⟨fun ⟨w, ⟨hw0, hw1⟩, hψ⟩ ↦ ?_, fun hτ ↦ ?_⟩
    · have hpos : 0 < b / c * (w⁻¹ - 1) :=
        mul_pos (div_pos hb hc) (sub_pos.mpr ((one_lt_inv₀ hw0).mpr hw1))
      dsimp only [ψ] at hψ; linarith
    · have hsub : 0 < τ - 1 := sub_pos.mpr hτ
      have hden : 0 < c * (τ - 1) + b := by positivity
      refine ⟨b / (c * (τ - 1) + b), ⟨div_pos hb hden, (div_lt_one hden).mpr ?_⟩, ?_⟩
      · linarith [mul_pos hc hsub]
      · dsimp only [ψ]; field_simp [hb.ne', hc.ne', hden.ne']; ring
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : ∫ w in Ioo (0 : ℝ) 1,
        |-(b / (c * w ^ 2))| • ((n ! : ℝ) / (ψ w * (c * ψ w + b - c) ^ (n + 1))) =
      ∫ w in Ioo (0 : ℝ) 1, (n ! : ℝ) / b ^ (n + 1) * (w ^ n / (1 - (1 - c / b) * w)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw0 : 0 < w := hw.1
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ b / (c * w ^ 2)), smul_eq_mul]
    have hlin : c * ψ w + b - c = b / w := by dsimp only [ψ]; field_simp [hc.ne', hw0.ne']; ring
    have hpsi : ψ w = b * (1 - (1 - c / b) * w) / (c * w) := by
      dsimp only [ψ]; field_simp [hc.ne', hb.ne', hw0.ne']; ring
    have h1m_ne : 1 - (1 - c / b) * w ≠ 0 :=
      (one_sub_mul_pos_of_lt_one (sub_lt_self 1 (div_pos hc hb)) ⟨hw.1.le, hw.2.le⟩).ne'
    rw [hlin, hpsi, div_pow]; field_simp [hc.ne', hb.ne', hw0.ne', h1m_ne]; ring
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, eulerHypergeomOneNat_def]
  set J : ℝ := ∫ w in (0 : ℝ)..1, w ^ n / (1 - (1 - c / b) * w)
  field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity, pow_ne_zero (n + 1) hb.ne']

private lemma master_integral_pow_mul_exp_sub_mul_expIntegralE1 (n : ℕ) {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), u ^ n * exp ((c - b) * u) * expIntegralE1 (c * u) =
      (n ! : ℝ) / (((n : ℝ) + 1) * b ^ (n + 1)) * eulerHypergeomOneNat n (1 - c / b) := by
  rw [(integrableOn_and_integral_pow_mul_exp_sub_mul_expIntegralE1 n hc hb).2,
    tau_integral_eq_eulerHypergeomOneNat n hc hb]

/-- For every $n \in \mathbb{N}$, the moment integrand $u \mapsto u^n E_1(u)$ is Lebesgue
integrable on $(0, \infty)$. -/
theorem integrableOn_pow_mul_expIntegralE1_Ioi (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * expIntegralE1 u) (Ioi 0) := by
  simpa using integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi n zero_lt_one

/-- Exact evaluation of the exponential-integral moments on $(0, \infty)$:
$\int_0^\infty u^n E_1(u)\,du = \frac{n!}{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem integral_Ioi_pow_mul_expIntegralE1 (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ n * expIntegralE1 u = (n ! : ℝ) / ((n : ℝ) + 1) := by
  simpa using master_integral_pow_mul_exp_sub_mul_expIntegralE1 n zero_lt_one zero_lt_one

/-- Unconditional Euler-hypergeometric moment formula for all $n \in \mathbb{N}$ and
$\alpha, t \in \mathbb{R}$:
$\int_0^\infty u^n e^{(e^{\alpha t} - 1) u} E_1(u e^{\alpha t})\,du =
\frac{n!}{n + 1} \mathrm{eulerHypergeomOneNat}(n, 1 - e^{\alpha t})$. -/
theorem integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_eulerHypergeomOneNat (n : ℕ) (α t : ℝ) :
    ∫ u in Ioi (0 : ℝ), u ^ n * exp ((exp (α * t) - 1) * u) * expIntegralE1 (u * exp (α * t)) =
      (n ! : ℝ) / ((n : ℝ) + 1) * eulerHypergeomOneNat n (1 - exp (α * t)) := by
  have h := master_integral_pow_mul_exp_sub_mul_expIntegralE1 n (exp_pos (α * t)) zero_lt_one
  simp only [one_pow, mul_one, div_one] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm u (exp (α * t))]

/-- Hypergeometric power-series specialization of the exponential-integral moment identity on the
convergence region $|1 - e^{\alpha t}| < 1$:
$\int_0^\infty u^n e^{(e^{\alpha t} - 1) u} E_1(u e^{\alpha t})\,du =
\frac{n!}{n + 1} {}_2F_1(1, n + 1; n + 2; 1 - e^{\alpha t})$. -/
theorem integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_ordinaryHypergeometric (n : ℕ) {α t : ℝ}
    (h : |1 - exp (α * t)| < 1) :
    ∫ u in Ioi (0 : ℝ), u ^ n * exp ((exp (α * t) - 1) * u) * expIntegralE1 (u * exp (α * t)) =
      (n ! : ℝ) / ((n : ℝ) + 1) *
        ordinaryHypergeometric (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2) (1 - exp (α * t)) := by
  rw [integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_eulerHypergeomOneNat,
    eulerHypergeomOneNat_eq_ordinaryHypergeometric n h]

/-- Finite harmonic-sum formula for
$\int_0^\infty u^n e^{(e^{\alpha t} - 1) u} E_1(u e^{\alpha t})\,du$ when $\alpha t \ne 0$, valid
uniformly for all $n \in \mathbb{N}$ (with empty sum at $n = 0$):
$-\frac{n!}{(1 - e^{\alpha t})^{n + 1}} \left(\alpha t +
\sum_{l = 1}^n \frac{(1 - e^{\alpha t})^l}{l}\right)$. -/
theorem integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum (n : ℕ) {α t : ℝ} (hαt : α * t ≠ 0) :
    ∫ u in Ioi (0 : ℝ), u ^ n * exp ((exp (α * t) - 1) * u) * expIntegralE1 (u * exp (α * t)) =
      -(n ! : ℝ) / (1 - exp (α * t)) ^ (n + 1) *
        (α * t + ∑ l ∈ Icc 1 n, (1 - exp (α * t)) ^ l / (l : ℝ)) := by
  have hz : 1 - exp (α * t) < 1 := sub_lt_self 1 (exp_pos (α * t))
  have hz0 : 1 - exp (α * t) ≠ 0 := fun heq ↦ hαt (by
    have hlog := congrArg log (show exp (α * t) = 1 by linarith)
    rwa [log_exp, log_one] at hlog)
  rw [integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_eulerHypergeomOneNat,
    eulerHypergeomOneNat_eq_sum_of_lt_one n hz hz0, sub_sub_cancel, log_exp]
  field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity, pow_ne_zero (n + 1) hz0]

/-- Degree-zero specialization $\int_0^\infty e^{(e^{\alpha t} - 1) u} E_1(u e^{\alpha t})\,du =
-\frac{\alpha t}{1 - e^{\alpha t}}$ for $\alpha t \ne 0$. -/
theorem integral_Ioi_exp_mul_expIntegralE1_eq {α t : ℝ} (hαt : α * t ≠ 0) :
    ∫ u in Ioi (0 : ℝ), exp ((exp (α * t) - 1) * u) * expIntegralE1 (u * exp (α * t)) =
      -(α * t) / (1 - exp (α * t)) := by
  have h := integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum 0 hαt
  have hempty : (Icc 1 0 : Finset ℕ) = ∅ := rfl
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, hempty,
    sum_empty, add_zero] at h
  rw [h]; ring

/-! ### 3. Quantitative Gamma expansions and regularized power Laplace transforms -/

private lemma contDiffAt_deriv (m : ℕ) {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hmn : (m : WithTop ℕ∞) + 1 ≤ n) :
    ContDiffAt ℝ m (deriv f) x :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

private lemma contDiffAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Gamma x := by
  have hanal : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
    rw [hm] at hz; simp only [Complex.neg_re, Complex.natCast_re, Left.neg_pos_iff] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re) x :=
    (hanal (x : ℂ) (by simpa using hx)).contDiffAt.real_of_complex
  have heq : (fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re) = Gamma :=
    funext fun y ↦ by rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  rw [heq] at hc; exact hc.of_le (by simp)

private lemma exists_quadratic_taylor_bound_Icc {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ContDiffAt ℝ 2 f x) :
    ∃ C ≥ 0, ∀ h ∈ Icc (0 : ℝ) (1 / 2), |f h - (f 0 + deriv f 0 * h)| ≤ C * h ^ 2 := by
  have hd_diff : ∀ x ∈ Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ f x :=
    fun x hx ↦ (hf x hx).differentiableAt (by norm_num)
  have hd1_cd : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ContDiffAt ℝ 1 (deriv f) x :=
    fun x hx ↦ contDiffAt_deriv 1 (hf x hx) (by norm_num)
  have hd2_diff : ∀ x ∈ Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ (deriv f) x :=
    fun x hx ↦ (hd1_cd x hx).differentiableAt one_ne_zero
  have hd2_cont : ContinuousOn (deriv (deriv f)) (Icc 0 (1 / 2)) :=
    fun x hx ↦ (contDiffAt_deriv 0 (hd1_cd x hx) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont
  let C : ℝ := max M 0
  have hC0 : 0 ≤ C := le_max_right M 0
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ f x - f 0 - deriv f 0 * x
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) h, HasDerivAt g (deriv f x - deriv f 0) x := fun x hx ↦
    (((hd_diff x ⟨hx.1, hx.2.trans hh.2⟩).hasDerivAt.sub_const (f 0)).sub
      ((hasDerivAt_id x).const_mul (deriv f 0))).congr_deriv (by ring)
  have hg'_bound : ∀ x ∈ Icc (0 : ℝ) h, ‖deriv f x - deriv f 0‖ ≤ C * h := by
    intro x hx
    have hsub_x : Icc (0 : ℝ) x ⊆ Icc 0 (1 / 2) :=
      fun y hy ↦ ⟨hy.1, hy.2.trans (hx.2.trans hh.2)⟩
    have hmvt1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 x)
      (fun y hy ↦ hd2_diff y (hsub_x hy)) (fun y hy ↦ (hM y (hsub_x hy)).trans (le_max_left M 0))
      (convex_Icc 0 x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    rw [sub_zero, Real.norm_of_nonneg hx.1] at hmvt1
    exact hmvt1.trans (mul_le_mul_of_nonneg_left hx.2 hC0)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 h)
    (fun x hx ↦ (hg_deriv x hx).differentiableAt)
    (fun x hx ↦ by rw [(hg_deriv x hx).deriv]; exact hg'_bound x hx)
    (convex_Icc 0 h) (left_mem_Icc.mpr hh.1) (right_mem_Icc.mpr hh.1)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_of_nonneg hh.1, Real.norm_eq_abs] at hmvt2
  rw [show f h - (f 0 + deriv f 0 * h) = g h by dsimp [g]; ring]; linarith [hmvt2]

/-- Uniform quantitative bound for Row 4 of Table 1: for every $s > -1$, there exists $C \ge 0$
such that for all $h \in (0, 1 / 2)$,
$\left|\left(\frac{1}{h} - \gamma - \int_0^\infty u^{h - 1} e^{-u} e^{-s u}\,du\right)
- \log(1 + s)\right| \le C h$. -/
theorem exists_laplace_regularized_rpow_exp_neg_sub_log_le {s : ℝ} (hs : -1 < s) :
    ∃ C ≥ 0, ∀ h ∈ Ioo (0 : ℝ) (1 / 2),
      |(1 / h - eulerMascheroniConstant -
          ∫ u in Ioi (0 : ℝ), u ^ (h - 1) * exp (-u) * exp (-s * u)) - log (1 + s)| ≤ C * h := by
  have hs1 : 0 < 1 + s := by linarith
  let f : ℝ → ℝ := fun x ↦ Gamma (1 + x) * exp (-x * log (1 + s))
  obtain ⟨C, hC0, hC⟩ := exists_quadratic_taylor_bound_Icc (f := f) fun x hx ↦
    ((contDiffAt_Gamma_of_pos (by linarith [hx.1] : 0 < 1 + x)).comp x
      (contDiff_const.add contDiff_id).contDiffAt).mul (by fun_prop)
  have hdf0 : deriv f 0 = -(eulerMascheroniConstant + log (1 + s)) := by
    have hG1 : HasDerivAt Gamma (-eulerMascheroniConstant) ((1 : ℝ) + 0) := by
      simpa using hasDerivAt_Gamma_one
    have hd1 : HasDerivAt (fun x : ℝ ↦ Gamma (1 + x)) (-eulerMascheroniConstant) 0 :=
      (hG1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)).congr_deriv (mul_one _)
    have hd2 : HasDerivAt (fun x : ℝ ↦ exp (-x * log (1 + s))) (-log (1 + s)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const (log (1 + s))).exp)
    exact ((hd1.mul hd2).congr_deriv (by
      simp only [add_zero, Gamma_one, neg_zero, zero_mul, exp_zero]; ring)).deriv
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  have hint_eq : ∫ u in Ioi (0 : ℝ), u ^ (h - 1) * exp (-u) * exp (-s * u) = f h / h := by
    rw [show (∫ u in Ioi (0 : ℝ), u ^ (h - 1) * exp (-u) * exp (-s * u)) =
        ∫ u in Ioi (0 : ℝ), u ^ (h - 1) * exp (-((1 + s) * u)) from
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          rw [mul_assoc, ← exp_add]; congr 2; ring,
      integral_Ioi_zero_rpow_mul_exp_neg_mul hh.1 hs1]
    have hG : Gamma (1 + h) = h * Gamma h := by rw [add_comm 1 h, Gamma_add_one hh.1.ne']
    have hrpow : (1 + s) ^ (-h) = exp (-h * log (1 + s)) := by rw [rpow_def_of_pos hs1]; ring_nf
    dsimp only [f]; rw [hG, hrpow]; field_simp [hh.1.ne']
  have hbound := hC h ⟨hh.1.le, hh.2.le⟩
  rw [show f 0 = 1 by simp [f, Gamma_one], hdf0] at hbound
  rw [hint_eq, show (1 / h - eulerMascheroniConstant - f h / h) - log (1 + s) =
      -(f h - (1 + -(eulerMascheroniConstant + log (1 + s)) * h)) / h by
      field_simp [hh.1.ne']; ring,
    abs_div, abs_neg, abs_of_pos hh.1, div_le_iff₀ hh.1]; linarith

private lemma isBigO_nhdsGT_zero_of_bound_Ioo {g : ℝ → ℝ} {C lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ h ∈ Ioo (0 : ℝ) (1 / 2), |g h| ≤ C * h) :
    (fun θ : ℝ ↦ g (lam * θ)) =O[𝓝[>] 0] id := by
  refine IsBigO.of_bound (C * lam) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hlam)] with θ hθ
  have hh : lam * θ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨mul_pos hlam hθ.1, (lt_div_iff₀' hlam).mp hθ.2⟩
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hθ.1.le, mul_assoc]
  exact hbound (lam * θ) hh

/-- Asymptotic form of Row 4 of Table 1 ($s > -1$, $\lambda > 0$):
$\left(\frac{1}{\lambda \theta} - \gamma -
\int_0^\infty u^{\lambda \theta - 1} e^{-u} e^{-s u}\,du\right) - \log(1 + s)
= \mathcal{O}(\theta)$ as $\theta \to 0^+$. -/
theorem isBigO_laplace_regularized_rpow_exp_neg_sub_log {s lam : ℝ} (hs : -1 < s)
    (hlam : 0 < lam) :
    (fun θ : ℝ ↦ (1 / (lam * θ) - eulerMascheroniConstant -
        ∫ u in Ioi (0 : ℝ), u ^ (lam * θ - 1) * exp (-u) * exp (-s * u)) - log (1 + s))
      =O[𝓝[>] 0] id := by
  obtain ⟨C, _, hC⟩ := exists_laplace_regularized_rpow_exp_neg_sub_log_le hs
  exact isBigO_nhdsGT_zero_of_bound_Ioo hlam hC

/-- Uniform quantitative small-exponent Gamma expansion (`n = 0`): there exists $C \ge 0$ such
that for all $h \in (0, 1 / 2)$,
$\left|\int_0^\infty u^{h - 1} e^{-u}\,du - \left(\frac{1}{h} - \gamma\right)\right| \le C h$. -/
theorem exists_integral_Ioi_rpow_sub_one_mul_exp_neg_sub_le :
    ∃ C ≥ 0, ∀ h ∈ Ioo (0 : ℝ) (1 / 2),
      |(∫ u in Ioi (0 : ℝ), u ^ (h - 1) * exp (-u)) - (1 / h - eulerMascheroniConstant)| ≤
        C * h := by
  obtain ⟨C, hC0, hC⟩ := exists_laplace_regularized_rpow_exp_neg_sub_log_le
    (by norm_num : (-1 : ℝ) < 0)
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  have h0 := hC h hh
  simp only [neg_zero, zero_mul, exp_zero, mul_one, add_zero, log_one, sub_zero] at h0
  rwa [abs_sub_comm] at h0

/-- Uniform quantitative shifted-integer Gamma expansion (`n ≥ 1`): for $1 \le n$, there exists
$C \ge 0$ such that for all $h \in [0, 1 / 2]$,
$\left|\int_0^\infty u^{h + n - 1} e^{-u}\,du - (n - 1)!\right| \le C h$. -/
theorem exists_integral_Ioi_rpow_add_nat_sub_one_mul_exp_neg_sub_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C ≥ 0, ∀ h ∈ Icc (0 : ℝ) (1 / 2),
      |(∫ u in Ioi (0 : ℝ), u ^ (h + (n : ℝ) - 1) * exp (-u)) - ((n - 1)! : ℝ)| ≤ C * h := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (n : ℝ) ((n : ℝ) + 1 / 2)) (f := deriv Gamma) fun x hx ↦
      (contDiffAt_deriv 1 (contDiffAt_Gamma_of_pos (hn_pos.trans_le hx.1))
        (by norm_num)).continuousAt.continuousWithinAt
  refine ⟨max M 0, le_max_right M 0, fun h hh ↦ ?_⟩
  rw [show (∫ u in Ioi (0 : ℝ), u ^ (h + (n : ℝ) - 1) * exp (-u)) = Gamma ((n : ℝ) + h) by
      rw [add_comm (n : ℝ) h, Gamma_eq_integral (by linarith [hh.1] : 0 < h + (n : ℝ))]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _,
    show ((n - 1)! : ℝ) = Gamma (n : ℝ) by
      rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hn).symm,
        Gamma_nat_eq_factorial]]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (n : ℝ) ((n : ℝ) + h))
    (fun x hx ↦ (contDiffAt_Gamma_of_pos (hn_pos.trans_le hx.1)).differentiableAt (by norm_num))
    (fun x hx ↦ (hM x ⟨hx.1, hx.2.trans (by linarith [hh.2])⟩).trans (le_max_left M 0))
    (convex_Icc (n : ℝ) ((n : ℝ) + h))
    (left_mem_Icc.mpr (by linarith [hh.1])) (right_mem_Icc.mpr (by linarith [hh.1]))
  rwa [add_sub_cancel_left, Real.norm_of_nonneg hh.1, Real.norm_eq_abs] at hmvt

/-- Small-$\theta$ asymptotic Gamma expansion (`n = 0`, $\lambda > 0$):
$\int_0^\infty u^{\lambda \theta - 1} e^{-u}\,du - \left(\frac{1}{\lambda \theta} - \gamma\right)
= \mathcal{O}(\theta)$ as $\theta \to 0^+$. -/
theorem isBigO_integral_Ioi_rpow_mul_theta_sub_one_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    (fun θ : ℝ ↦ (∫ u in Ioi (0 : ℝ), u ^ (lam * θ - 1) * exp (-u)) -
        (1 / (lam * θ) - eulerMascheroniConstant)) =O[𝓝[>] 0] id := by
  obtain ⟨C, _, hC⟩ := exists_integral_Ioi_rpow_sub_one_mul_exp_neg_sub_le
  exact isBigO_nhdsGT_zero_of_bound_Ioo hlam hC

/-- Small-$\theta$ asymptotic Gamma expansion (`n ≥ 1`, $\lambda > 0$):
$\int_0^\infty u^{\lambda \theta + n - 1} e^{-u}\,du - (n - 1)! = \mathcal{O}(\theta)$ as
$\theta \to 0^+$. -/
theorem isBigO_integral_Ioi_rpow_mul_theta_add_nat_sub_one_exp_neg {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) :
    (fun θ : ℝ ↦ (∫ u in Ioi (0 : ℝ), u ^ (lam * θ + (n : ℝ) - 1) * exp (-u)) - ((n - 1)! : ℝ))
      =O[𝓝[>] 0] id := by
  obtain ⟨C, _, hC⟩ := exists_integral_Ioi_rpow_add_nat_sub_one_mul_exp_neg_sub_le hn
  exact isBigO_nhdsGT_zero_of_bound_Ioo hlam fun h hh ↦ hC h ⟨hh.1.le, hh.2.le⟩

/-! ### 4. Laplace transforms of Table 1 and combined $E_1$ difference transforms -/

private lemma integrableOn_exp_neg_one_add_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * exp (-s * u)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by linarith : -(1 + s) < 0) 0).congr_fun
    (fun _ _ ↦ by dsimp only; rw [← exp_add]; congr 1; ring) measurableSet_Ioi

private lemma integral_exp_neg_one_add_Ioi {s : ℝ} (hs : -1 < s) :
    ∫ u in Ioi (0 : ℝ), exp (-u) * exp (-s * u) = 1 / (1 + s) := by
  have hcongr : ∫ u in Ioi (0 : ℝ), exp (-u) * exp (-s * u) =
      ∫ u in Ioi (0 : ℝ), exp (-(1 + s) * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [← exp_add]; congr 1; ring
  rw [hcongr, integral_exp_mul_Ioi (by linarith : -(1 + s) < 0) 0, mul_zero, exp_zero]
  field_simp [show 1 + s ≠ 0 by linarith]

private lemma integrableOn_mul_exp_neg_one_add_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ (u * exp (-u)) * exp (-s * u)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2) (by norm_num)
    (by linarith : 0 < 1 + s) le_rfl).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, mul_assoc, ← exp_add]; congr 2; ring

/-- Row 7 of Table 1: for $s > -1$,
$\int_0^\infty u e^{-u} e^{-s u}\,du = \frac{1}{(1 + s)^2}$. -/
theorem laplace_mul_exp_neg {s : ℝ} (hs : -1 < s) :
    ∫ u in Ioi (0 : ℝ), (u * exp (-u)) * exp (-s * u) = 1 / (1 + s) ^ 2 := by
  have hcongr : ∫ u in Ioi (0 : ℝ), (u * exp (-u)) * exp (-s * u) =
      ∫ u in Ioi (0 : ℝ), u ^ (1 : ℕ) * exp (-((1 + s) * u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [pow_one, mul_assoc, ← exp_add]; congr 2; ring
  rw [hcongr, inner_u_integral_eq 1 (by linarith : 0 < 1 + s)]; simp

private lemma laplace_affine_exp_neg (c₀ c₁ : ℝ) {s : ℝ} (hs : -1 < s) :
    ∫ u in Ioi (0 : ℝ), ((c₀ + c₁ * u) * exp (-u)) * exp (-s * u) =
      (c₀ * (1 + s) + c₁) / (1 + s) ^ 2 := by
  have hcongr : ∫ u in Ioi (0 : ℝ), ((c₀ + c₁ * u) * exp (-u)) * exp (-s * u) =
      ∫ u in Ioi (0 : ℝ), (c₀ * (exp (-u) * exp (-s * u)) + c₁ * ((u * exp (-u)) * exp (-s * u))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcongr, integral_add ((integrableOn_exp_neg_one_add_Ioi hs).const_mul c₀)
    ((integrableOn_mul_exp_neg_one_add_Ioi hs).const_mul c₁), integral_const_mul,
    integral_const_mul, integral_exp_neg_one_add_Ioi hs, laplace_mul_exp_neg hs]
  field_simp [show 1 + s ≠ 0 by linarith]

/-- Row 8 of Table 1: for $s > -1$,
$\int_0^\infty (1 - u) e^{-u} e^{-s u}\,du = \frac{s}{(1 + s)^2}$. -/
theorem laplace_one_sub_mul_exp_neg {s : ℝ} (hs : -1 < s) :
    ∫ u in Ioi (0 : ℝ), ((1 - u) * exp (-u)) * exp (-s * u) = s / (1 + s) ^ 2 := by
  rw [show (∫ u in Ioi (0 : ℝ), ((1 - u) * exp (-u)) * exp (-s * u)) =
      ∫ u in Ioi (0 : ℝ), ((1 + (-1) * u) * exp (-u)) * exp (-s * u) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    laplace_affine_exp_neg 1 (-1) hs]; ring

/-- Row 9 of Table 1: for $s > -1$,
$\left(\int_0^\infty (u - 2) e^{-u} e^{-s u}\,du\right) + 1 = \frac{s^2}{(1 + s)^2}$. -/
theorem laplace_sub_two_mul_exp_neg_add_one {s : ℝ} (hs : -1 < s) :
    (∫ u in Ioi (0 : ℝ), ((u - 2) * exp (-u)) * exp (-s * u)) + 1 = s ^ 2 / (1 + s) ^ 2 := by
  have hs_ne : 1 + s ≠ 0 := by linarith
  rw [show (∫ u in Ioi (0 : ℝ), ((u - 2) * exp (-u)) * exp (-s * u)) =
      ∫ u in Ioi (0 : ℝ), ((-2 + 1 * u) * exp (-u)) * exp (-s * u) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    laplace_affine_exp_neg (-2) 1 hs]; field_simp [hs_ne]; ring

/-- Row 1 of Table 1: for any $a \in \mathbb{R}$ and $s > -1$,
$\left(\int_0^\infty (a + 2 - (1 + a) u) e^{-u} e^{-s u}\,du\right) - 1 =
\frac{s (a - s)}{(1 + s)^2}$. -/
theorem laplace_linear_exp_neg_sub_one (a : ℝ) {s : ℝ} (hs : -1 < s) :
    (∫ u in Ioi (0 : ℝ), ((a + 2 - (1 + a) * u) * exp (-u)) * exp (-s * u)) - 1 =
      s * (a - s) / (1 + s) ^ 2 := by
  have hs_ne : 1 + s ≠ 0 := by linarith
  rw [show (∫ u in Ioi (0 : ℝ), ((a + 2 - (1 + a) * u) * exp (-u)) * exp (-s * u)) =
      ∫ u in Ioi (0 : ℝ), (((a + 2) + (-(1 + a)) * u) * exp (-u)) * exp (-s * u) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    laplace_affine_exp_neg (a + 2) (-(1 + a)) hs]; field_simp [hs_ne]; ring

/-- Row 2 of Table 1: for any $a \in \mathbb{R}$ and $s > -1$,
$\left(\int_0^\infty (1 + a) ((1 + a) u - 2) e^{-u} e^{-s u}\,du\right) + 1 =
\frac{(a - s)^2}{(1 + s)^2}$. -/
theorem laplace_scaled_linear_exp_neg_add_one (a : ℝ) {s : ℝ} (hs : -1 < s) :
    (∫ u in Ioi (0 : ℝ), ((1 + a) * ((1 + a) * u - 2) * exp (-u)) * exp (-s * u)) + 1 =
      (a - s) ^ 2 / (1 + s) ^ 2 := by
  have hs_ne : 1 + s ≠ 0 := by linarith
  rw [show (∫ u in Ioi (0 : ℝ), ((1 + a) * ((1 + a) * u - 2) * exp (-u)) * exp (-s * u)) =
      ∫ u in Ioi (0 : ℝ), ((-2 * (1 + a) + (1 + a) ^ 2 * u) * exp (-u)) * exp (-s * u) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    laplace_affine_exp_neg (-2 * (1 + a)) ((1 + a) ^ 2) hs]; field_simp [hs_ne]; ring

/-- Row 3 of Table 1: for $a < s$,
$\left(\int_0^\infty (-a e^{a u}) e^{-s u}\,du\right) - 1 = \frac{s}{a - s}$. -/
theorem laplace_neg_mul_exp_sub_one {a s : ℝ} (hs : a < s) :
    (∫ u in Ioi (0 : ℝ), (-a * exp (a * u)) * exp (-s * u)) - 1 = s / (a - s) := by
  have has_neg : a - s < 0 := sub_neg.mpr hs
  have hcongr : ∫ u in Ioi (0 : ℝ), (-a * exp (a * u)) * exp (-s * u) =
      ∫ u in Ioi (0 : ℝ), (-a) * exp ((a - s) * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [hcongr, integral_const_mul, integral_exp_mul_Ioi has_neg 0, mul_zero, exp_zero]
  field_simp [has_neg.ne]; ring

private lemma integrableOn_expIntegralE1_mul_exp_Ioi {a s : ℝ} (ha : 0 < 1 + a) (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ (expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u))
      (Ioi 0) := by
  refine (integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi_of_gt_neg_one 0 ha hs).congr_fun
    (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only; simp only [pow_zero, one_mul, add_sub_cancel_left]; ring

private lemma integrableOn_expIntegralE1_mul_exp_neg_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ expIntegralE1 u * exp (-s * u)) (Ioi 0) := by
  refine (integrableOn_expIntegralE1_mul_exp_Ioi (a := 0) (by norm_num) hs).congr_fun
    (fun _ _ ↦ ?_) measurableSet_Ioi
  dsimp only; simp only [add_zero, one_mul, zero_mul, exp_zero, mul_one]

private lemma integral_Ioi_expIntegralE1 : ∫ u in Ioi (0 : ℝ), expIntegralE1 u = 1 := by
  simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
    div_one] using integral_Ioi_pow_mul_expIntegralE1 0

/-- Shifted exponential-integral Laplace transform: for $1 + a > 0$ and $s > -1$ with $s \ne a$,
$\int_0^\infty E_1((1 + a) u) e^{a u} e^{-s u}\,du = \frac{\log(1 + s) - \log(1 + a)}{s - a}$. -/
theorem laplace_expIntegralE1_mul_exp {a s : ℝ} (ha : 0 < 1 + a) (hs : -1 < s) (hsa : s ≠ a) :
    ∫ u in Ioi (0 : ℝ), (expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u) =
      (log (1 + s) - log (1 + a)) / (s - a) := by
  have hs1 : 0 < 1 + s := by linarith
  have hcongr : ∫ u in Ioi (0 : ℝ), (expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u) =
      ∫ u in Ioi (0 : ℝ), u ^ (0 : ℕ) * exp (((1 + a) - (1 + s)) * u) *
        expIntegralE1 ((1 + a) * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : exp (a * u) * exp (-s * u) = exp (((1 + a) - (1 + s)) * u) := by
      rw [← exp_add]; congr 1; ring
    rw [pow_zero, one_mul, mul_assoc, hexp, mul_comm]
  have hz : 1 - (1 + a) / (1 + s) < 1 := sub_lt_self 1 (div_pos ha hs1)
  have hz0 : 1 - (1 + a) / (1 + s) ≠ 0 := fun heq ↦ hsa (by
    have hdiv1 : (1 + a) / (1 + s) = 1 := by linarith
    linarith [(div_eq_one_iff_eq hs1.ne').mp hdiv1])
  have hempty : (Icc 1 0 : Finset ℕ) = ∅ := rfl
  rw [hcongr, master_integral_pow_mul_exp_sub_mul_expIntegralE1 0 ha hs1,
    eulerHypergeomOneNat_eq_sum_of_lt_one 0 hz hz0]
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, pow_one, one_mul, hempty,
    sum_empty, add_zero, sub_sub_cancel]
  rw [log_div ha.ne' hs1.ne']; field_simp [hs1.ne', sub_ne_zero.mpr hsa]; ring

/-- Evaluation of $\int_0^\infty E_1((1 + a) u) e^{a u}\,du = \frac{\log(1 + a)}{a}$ for
$1 + a > 0$ and $a \ne 0$. -/
theorem integral_Ioi_expIntegralE1_mul_exp {a : ℝ} (ha : 0 < 1 + a) (ha0 : a ≠ 0) :
    ∫ u in Ioi (0 : ℝ), expIntegralE1 ((1 + a) * u) * exp (a * u) = log (1 + a) / a := by
  have h := laplace_expIntegralE1_mul_exp ha (by norm_num : (-1 : ℝ) < 0) ha0.symm
  simp only [neg_zero, zero_mul, exp_zero, mul_one, add_zero, log_one, zero_sub] at h
  rw [h, neg_div_neg_eq]

/-- Row 5 of Table 1: for $1 + a > 0$ and $\max(a, -1) < s$,
$\int_0^\infty (E_1((1 + a) u) + \log(1 + a)) e^{a u} e^{-s u}\,du = \frac{\log(1 + s)}{s - a}$. -/
theorem laplace_expIntegralE1_add_log_mul_exp {a s : ℝ} (ha : 0 < 1 + a) (hs : max a (-1) < s) :
    ∫ u in Ioi (0 : ℝ), ((expIntegralE1 ((1 + a) * u) + log (1 + a)) * exp (a * u)) * exp (-s * u) =
      log (1 + s) / (s - a) := by
  have hsa_lt : a < s := (le_max_left a (-1)).trans_lt hs
  have hs_gt : -1 < s := (le_max_right a (-1)).trans_lt hs
  have has_neg : a - s < 0 := sub_neg.mpr hsa_lt
  have hcongr : ∫ u in Ioi (0 : ℝ),
        ((expIntegralE1 ((1 + a) * u) + log (1 + a)) * exp (a * u)) * exp (-s * u) =
      ∫ u in Ioi (0 : ℝ), ((expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u) +
          log (1 + a) * exp ((a - s) * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : exp (a * u) * exp (-s * u) = exp ((a - s) * u) := by rw [← exp_add]; congr 1; ring
    linear_combination log (1 + a) * hexp
  rw [hcongr, integral_add (integrableOn_expIntegralE1_mul_exp_Ioi ha hs_gt)
      ((integrableOn_exp_mul_Ioi has_neg 0).const_mul (log (1 + a))),
    laplace_expIntegralE1_mul_exp ha hs_gt hsa_lt.ne',
    integral_const_mul, integral_exp_mul_Ioi has_neg 0, mul_zero, exp_zero]
  field_simp [sub_ne_zero.mpr hsa_lt.ne', has_neg.ne]; ring

/-- Laplace transform of `Real.expIntegralE1` on $(-1, \infty) \setminus \{0\}$:
$\int_0^\infty E_1(u) e^{-s u}\,du = \frac{\log(1 + s)}{s}$. -/
theorem laplace_expIntegralE1_of_gt_neg_one {s : ℝ} (hs : -1 < s) (hs0 : s ≠ 0) :
    ∫ u in Ioi (0 : ℝ), expIntegralE1 u * exp (-s * u) = log (1 + s) / s := by
  simpa using laplace_expIntegralE1_mul_exp (a := 0) (by norm_num) hs hs0

/-- Row 6 of Table 1: for $s > 0$,
$\int_0^\infty E_1(u) e^{-s u}\,du = \frac{\log(1 + s)}{s}$. -/
theorem laplace_expIntegralE1 {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), expIntegralE1 u * exp (-s * u) = log (1 + s) / s :=
  laplace_expIntegralE1_of_gt_neg_one (by linarith) hs.ne'

/-- Combined $E_1$ difference Laplace transform on $(-1, \infty) \setminus \{0, a\}$
($1 + a > 0$):
$\int_0^\infty \left(E_1(u) - E_1((1 + a) u) e^{a u}\right) e^{-s u}\,du =
\frac{\log(1 + s)}{s} - \frac{\log(1 + s) - \log(1 + a)}{s - a}$. -/
theorem laplace_expIntegralE1_sub_mul_exp {a s : ℝ} (ha : 0 < 1 + a) (hs : -1 < s)
    (hs0 : s ≠ 0) (hsa : s ≠ a) :
    ∫ u in Ioi (0 : ℝ),
        (expIntegralE1 u - expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u) =
      log (1 + s) / s - (log (1 + s) - log (1 + a)) / (s - a) := by
  rw [show (∫ u in Ioi (0 : ℝ),
        (expIntegralE1 u - expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u)) =
      ∫ u in Ioi (0 : ℝ), (expIntegralE1 u * exp (-s * u) -
          (expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-s * u)) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ sub_mul _ _ _,
    integral_sub (integrableOn_expIntegralE1_mul_exp_neg_Ioi hs)
      (integrableOn_expIntegralE1_mul_exp_Ioi ha hs),
    laplace_expIntegralE1_of_gt_neg_one hs hs0, laplace_expIntegralE1_mul_exp ha hs hsa]

/-- Value at $s = 0$ of the combined $E_1$ difference integral for $1 + a > 0$ and $a \ne 0$:
$\int_0^\infty \left(E_1(u) - E_1((1 + a) u) e^{a u}\right)\,du = 1 - \frac{\log(1 + a)}{a}$. -/
theorem integral_Ioi_expIntegralE1_sub_mul_exp {a : ℝ} (ha : 0 < 1 + a) (ha0 : a ≠ 0) :
    ∫ u in Ioi (0 : ℝ), (expIntegralE1 u - expIntegralE1 ((1 + a) * u) * exp (a * u)) =
      1 - log (1 + a) / a := by
  have hint1 : IntegrableOn expIntegralE1 (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_mul_expIntegralE1_Ioi 0
  have hint2 : IntegrableOn (fun u : ℝ ↦ expIntegralE1 ((1 + a) * u) * exp (a * u)) (Ioi 0) :=
    (integrableOn_expIntegralE1_mul_exp_Ioi ha (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun _ _ ↦ by dsimp only; simp only [neg_zero, zero_mul, exp_zero, mul_one])
      measurableSet_Ioi
  rw [integral_sub hint1 hint2, integral_Ioi_expIntegralE1,
    integral_Ioi_expIntegralE1_mul_exp ha ha0]

/-- Value at $s = a$ of the combined $E_1$ difference Laplace transform ($1 + a > 0$, $a \ne 0$):
$\int_0^\infty \left(E_1(u) - E_1((1 + a) u) e^{a u}\right) e^{-a u}\,du =
\frac{\log(1 + a)}{a} - \frac{1}{1 + a}$. -/
theorem laplace_expIntegralE1_sub_mul_exp_self {a : ℝ} (ha : 0 < 1 + a) (ha0 : a ≠ 0) :
    ∫ u in Ioi (0 : ℝ),
        (expIntegralE1 u - expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-a * u) =
      log (1 + a) / a - 1 / (1 + a) := by
  have hsa : -1 < a := by linarith
  have hint2 : IntegrableOn (fun u : ℝ ↦ expIntegralE1 ((1 + a) * u)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff expIntegralE1 0 ha).2
      (by simpa only [mul_zero, pow_zero, one_mul] using integrableOn_pow_mul_expIntegralE1_Ioi 0)
  rw [show (∫ u in Ioi (0 : ℝ),
        (expIntegralE1 u - expIntegralE1 ((1 + a) * u) * exp (a * u)) * exp (-a * u)) =
      ∫ u in Ioi (0 : ℝ), (expIntegralE1 u * exp (-a * u) - expIntegralE1 ((1 + a) * u)) from
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [sub_mul, mul_assoc, ← exp_add, show a * u + -a * u = 0 by ring, exp_zero, mul_one],
    integral_sub (integrableOn_expIntegralE1_mul_exp_neg_Ioi hsa) hint2,
    laplace_expIntegralE1_of_gt_neg_one hsa ha0,
    integral_comp_mul_left_Ioi expIntegralE1 0 ha, mul_zero, smul_eq_mul,
    integral_Ioi_expIntegralE1, mul_one, inv_eq_one_div]

/-- Counterexample showing that mere positivity and real analyticity of $\lambda_{ij}$ on
`(0, ∞)` without an upper bound do not suffice for integrability of the regularized
surface-profile power kernel: for `lam_fn ui = ui` (positive and real analytic on `(0, ∞)`) and
any `θ > 0`, the outer integrand
`ui ↦ (ui * Real.exp (-ui)) * ∫ uj in Set.Ioi (0 : ℝ), uj ^ (ui * θ - 1) * Real.exp (-uj)` fails
to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_surface_rpow_of_id {θ : ℝ} (hθ : 0 < θ) :
    (∀ u : ℝ, 0 < u → 0 < u) ∧
      AnalyticOnNhd ℝ (id : ℝ → ℝ) (Set.Ioi 0) ∧
      ¬ IntegrableOn (fun ui : ℝ ↦
          (ui * Real.exp (-ui)) *
            ∫ uj in Set.Ioi (0 : ℝ), uj ^ (ui * θ - 1) * Real.exp (-uj))
        (Set.Ioi 0) := by
  refine ⟨fun _ hu ↦ hu, fun _ _ ↦ analyticAt_id, fun hint ↦ ?_⟩
  set T : ℝ := Real.exp (2 / θ)
  have hT_pos : 0 < T := Real.exp_pos _
  set M : ℝ := max 1 (max (1 / θ) (2 / θ + T))
  have hM_ge_1 : 1 ≤ M := le_max_left _ _
  have hM_ge_inv : 1 / θ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ge_sum : 2 / θ + T ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hint_Ici : IntegrableOn (fun ui : ℝ ↦
      (ui * Real.exp (-ui)) *
        ∫ uj in Set.Ioi (0 : ℝ), uj ^ (ui * θ - 1) * Real.exp (-uj)) (Set.Ici M) :=
    hint.mono_set (fun _ hx ↦ lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hM_ge_1) hx)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici M) := by
    refine hint_Ici.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ui (hui : M ≤ ui)
    have hui_pos : 0 < ui := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hM_ge_1) hui
    have hexp_ge0 : 0 ≤ ui * θ - 1 := by
      have h1 : 1 ≤ ui * θ := (div_le_iff₀ hθ).mp (hM_ge_inv.trans hui)
      linarith
    have hint_inner : IntegrableOn (fun uj : ℝ ↦ uj ^ (ui * θ - 1) * Real.exp (-uj))
        (Set.Ioi 0) := by
      simpa [one_mul] using
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (mul_pos hui_pos hθ) one_pos le_rfl
    have hlow_T : IntegrableOn (fun uj : ℝ ↦ Real.exp (2 * ui - 2 / θ) * Real.exp (-uj))
        (Set.Ioi T) :=
      (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) T)
        (fun u _ ↦ by simp) measurableSet_Ioi).const_mul _
    have hmono_set : ∫ uj in Set.Ioi T, uj ^ (ui * θ - 1) * Real.exp (-uj) ≤
        ∫ uj in Set.Ioi 0, uj ^ (ui * θ - 1) * Real.exp (-uj) :=
      setIntegral_mono_set hint_inner
        (ae_restrict_of_forall_mem measurableSet_Ioi fun uj (huj : 0 < uj) ↦
          mul_nonneg (Real.rpow_nonneg huj.le _) (Real.exp_pos _).le)
        (Eventually.of_forall fun uj (huj : T < uj) ↦ hT_pos.trans huj)
    have hmono_fun : ∫ uj in Set.Ioi T, Real.exp (2 * ui - 2 / θ) * Real.exp (-uj) ≤
        ∫ uj in Set.Ioi T, uj ^ (ui * θ - 1) * Real.exp (-uj) := by
      refine setIntegral_mono_on hlow_T (hint_inner.mono_set fun _ hx ↦ hT_pos.trans hx)
        measurableSet_Ioi fun uj (huj : T < uj) ↦ ?_
      have hpow_eq : T ^ (ui * θ - 1) = Real.exp (2 * ui - 2 / θ) := by
        rw [Real.rpow_def_of_pos hT_pos, show T = Real.exp (2 / θ) from rfl, Real.log_exp]
        congr 1; field_simp
      rw [← hpow_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hT_pos.le huj.le hexp_ge0) (Real.exp_pos _).le
    have hT_eval : ∫ uj in Set.Ioi T, Real.exp (2 * ui - 2 / θ) * Real.exp (-uj) =
        Real.exp (2 * ui - 2 / θ - T) := by
      have hexp_T : ∫ uj in Set.Ioi T, Real.exp (-uj) = Real.exp (-T) := by
        simpa [neg_one_mul] using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) T
      rw [integral_const_mul, hexp_T, ← Real.exp_add]
      congr 1
    have hinner_ge : Real.exp (2 * ui - 2 / θ - T) ≤
        ∫ uj in Set.Ioi 0, uj ^ (ui * θ - 1) * Real.exp (-uj) :=
      hT_eval ▸ hmono_fun.trans hmono_set
    have h1 : ui * Real.exp (-ui) * Real.exp (2 * ui - 2 / θ - T) =
        ui * Real.exp (ui - 2 / θ - T) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : 1 ≤ ui * Real.exp (ui - 2 / θ - T) := by
      have hu1 : 1 ≤ ui := hM_ge_1.trans hui
      have he1 : 1 ≤ Real.exp (ui - 2 / θ - T) :=
        Real.one_le_exp (by linarith [hM_ge_sum.trans hui])
      nlinarith
    rw [norm_one]
    calc (1 : ℝ) ≤ ui * Real.exp (ui - 2 / θ - T) := h2
      _ = (ui * Real.exp (-ui)) * Real.exp (2 * ui - 2 / θ - T) := h1.symm
      _ ≤ (ui * Real.exp (-ui)) *
          ∫ uj in Set.Ioi 0, uj ^ (ui * θ - 1) * Real.exp (-uj) :=
        mul_le_mul_of_nonneg_left hinner_ge (by positivity)
  have hmeas_lt : volume (Set.Ici M) < ⊤ :=
    ((integrableOn_const_iff (C := (1 : ℝ))).mp hconst_int).resolve_left (by simp)
  simp [Real.volume_Ici] at hmeas_lt

end Papers.arxiv_2610_05804
