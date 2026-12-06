module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_04047.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Moments, Variance, and Asymptotics of the Scaled Log-Chi-Squared Distribution

This module establishes the exact moment-generating function, cumulant-generating function, mean,
and variance formulas for the scaled log-chi-squared distribution `logScaledChiSqLaw`, their
quantitative finite-$n$ and asymptotic expansions (`lem_log_chi_sq`), and the uniform Cramér
exponential-moment verification for standardized log-chi-squared variables, formalized in Lean
under standard Lean axioms.

## Main declarations

* **Exact moments, variance, MGF, and CGF of `logScaledChiSqLaw`**:
  `integrable_exp_mul_logScaledChiSqLaw_iff`, `integrable_exp_mul_logScaledChiSqLaw`,
  `integrableExpSet_id_logScaledChiSqLaw`, `mgf_logScaledChiSqLaw`, `mgf_id_logScaledChiSqLaw`,
  `cgf_id_logScaledChiSqLaw`, `memLp_id_logScaledChiSqLaw`, `memLp_two_id_logScaledChiSqLaw`,
  `integrable_id_logScaledChiSqLaw`, `integral_id_logScaledChiSqLaw`,
  `variance_id_logScaledChiSqLaw`.
* **Quantitative and asymptotic log-chi-squared estimates**:
  `abs_integral_id_logScaledChiSqLaw_sub_le`, `exists_abs_integral_id_logScaledChiSqLaw_sub_le`,
  `integral_id_logScaledChiSqLaw_add_le`, `polygamma_one_bounds_of_pos`,
  `variance_id_logScaledChiSqLaw_bounds`, `abs_variance_id_logScaledChiSqLaw_sub_le`,
  `variance_id_logScaledChiSqLaw_pos`, `integrable_exp_mul_sum_isIIDLogChiSq`,
  `integral_exp_mul_sum_isIIDLogChiSq`, `abs_log_mgf_logScaledChiSqLaw_sub_le`,
  `abs_log_integral_exp_sum_isIIDLogChiSq_sub_le`,
  `exists_abs_log_integral_exp_sum_isIIDLogChiSq_sub_le`,
  `integrable_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw`,
  `exists_integral_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw_le`,
  `isBigO_integral_id_logScaledChiSqLaw_sub`, `isBigO_variance_id_logScaledChiSqLaw_sub`,
  `lem_log_chi_sq`.

## Source correspondence

* Log-chi-squared mean, variance, and moment-generating function expansions:
  `4_REM_ultrahigh_proof.tex`.
* Standardized exponential moment verification: `51_REM_CLT_proof.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. Exact Moments, Variance, MGF, and CGF of `logScaledChiSqLaw` -/

section LogChiSqMoments

private lemma ae_exp_mul_log_scaled_eq {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) :
    (fun x : ℝ ↦ Real.exp (2 * ν * ((1 / 2 : ℝ) * Real.log ((1 / (n : ℝ)) * x)))) =ᵐ[
        TauCeti.Probability.chiSquaredMeasure (n : ℝ)]
      fun x : ℝ ↦ (1 / (n : ℝ)) ^ ν * x ^ ν := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hn_pos] with x hx
  have hnx : 0 < (1 / (n : ℝ)) * x := by positivity
  calc
    Real.exp (2 * ν * ((1 / 2 : ℝ) * Real.log ((1 / (n : ℝ)) * x))) =
        Real.exp (Real.log ((1 / (n : ℝ)) * x) * ν) := by ring_nf
    _ = ((1 / (n : ℝ)) * x) ^ ν := (Real.rpow_def_of_pos hnx ν).symm
    _ = (1 / (n : ℝ)) ^ ν * x ^ ν := Real.mul_rpow (by positivity) hx.le

/-- Exponential integrability criterion for `logScaledChiSqLaw n` ($1 \le n$):
$y \mapsto e^{2 \nu y}$ is integrable if and only if $-\frac{n}{2} < \nu$. -/
@[simp]
theorem integrable_exp_mul_logScaledChiSqLaw_iff {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (2 * ν * y)) (logScaledChiSqLaw n) ↔ -(n : ℝ) / 2 < ν := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hconst_ne : (1 / (n : ℝ)) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (by positivity) ν).ne'
  rw [logScaledChiSqLaw_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]
  rw [integrable_congr (ae_exp_mul_log_scaled_eq hn ν), integrable_const_mul_iff hconst_ne.isUnit,
    TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hn_pos ν, neg_div]

/-- For $1 \le n$ and $-\frac{n}{2} < \nu$, $y \mapsto e^{2 \nu y}$ is integrable under
`logScaledChiSqLaw n`. -/
theorem integrable_exp_mul_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : -(n : ℝ) / 2 < ν) :
    Integrable (fun y : ℝ ↦ Real.exp (2 * ν * y)) (logScaledChiSqLaw n) :=
  (integrable_exp_mul_logScaledChiSqLaw_iff hn ν).mpr hν

/-- For $1 \le n$, the exponential-moment domain of `id` under `logScaledChiSqLaw n` is
$(-n, \infty)$. -/
@[simp]
theorem integrableExpSet_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.integrableExpSet id (logScaledChiSqLaw n) = Set.Ioi (-(n : ℝ)) := by
  ext t
  change Integrable (fun y : ℝ ↦ Real.exp (t * y)) (logScaledChiSqLaw n) ↔ -(n : ℝ) < t
  have heq : (fun y : ℝ ↦ Real.exp (t * y)) = fun y : ℝ ↦ Real.exp (2 * (t / 2) * y) := by
    funext y; ring_nf
  rw [heq, integrable_exp_mul_logScaledChiSqLaw_iff hn (t / 2)]
  constructor <;> intro h <;> linarith

/-- Exact exponential moment formula for `logScaledChiSqLaw n` ($1 \le n$, $-\frac{n}{2} < \nu$):
$\int e^{2 \nu y}\, \mathrm{d}\mu_n(y) = \big(\frac{2}{n}\big)^\nu \frac{\Gamma(n/2 + \nu)}
{\Gamma(n/2)}$. -/
theorem mgf_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : -(n : ℝ) / 2 < ν) :
    ∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n) =
      (2 / (n : ℝ)) ^ ν * Real.Gamma ((n : ℝ) / 2 + ν) / Real.Gamma ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hν' : -((n : ℝ) / 2) < ν := by linarith
  rw [logScaledChiSqLaw_def, integral_map (by fun_prop) (by fun_prop),
    integral_congr_ae (ae_exp_mul_log_scaled_eq hn ν), integral_const_mul,
    TauCeti.Probability.integral_rpow_chiSquaredMeasure hn_pos hν', ← mul_div_assoc, ← mul_assoc,
    ← Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / (n : ℝ)) * 2 = 2 / (n : ℝ) by ring]

/-- Moment-generating function of `id` under `logScaledChiSqLaw n` for $1 \le n$ and $-n < t$. -/
theorem mgf_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : -(n : ℝ) < t) :
    ProbabilityTheory.mgf id (logScaledChiSqLaw n) t =
      (2 / (n : ℝ)) ^ (t / 2) * Real.Gamma ((n : ℝ) / 2 + t / 2) /
        Real.Gamma ((n : ℝ) / 2) := by
  change ∫ y : ℝ, Real.exp (t * y) ∂(logScaledChiSqLaw n) = _
  have heq : (fun y : ℝ ↦ Real.exp (t * y)) = fun y : ℝ ↦ Real.exp (2 * (t / 2) * y) := by
    funext y; ring_nf
  rw [heq, mgf_logScaledChiSqLaw hn (by linarith : -(n : ℝ) / 2 < t / 2)]

/-- Cumulant-generating function of `id` under `logScaledChiSqLaw n` for $1 \le n$ and $-n < t$. -/
theorem cgf_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : -(n : ℝ) < t) :
    ProbabilityTheory.cgf id (logScaledChiSqLaw n) t =
      (t / 2) * Real.log (2 / (n : ℝ)) +
        Real.log (Real.Gamma ((n : ℝ) / 2 + t / 2)) -
        Real.log (Real.Gamma ((n : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg_pos : 0 < (n : ℝ) / 2 + t / 2 := by linarith
  have h2n_pos : 0 < 2 / (n : ℝ) := by positivity
  change Real.log (ProbabilityTheory.mgf id (logScaledChiSqLaw n) t) = _
  rw [mgf_id_logScaledChiSqLaw hn ht,
    Real.log_div (mul_pos (Real.rpow_pos_of_pos h2n_pos _) (Real.Gamma_pos_of_pos harg_pos)).ne'
      (Real.Gamma_pos_of_pos (half_pos hn_pos)).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2n_pos _).ne' (Real.Gamma_pos_of_pos harg_pos).ne',
    Real.log_rpow h2n_pos]

private lemma zero_mem_interior_integrableExpSet_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id (logScaledChiSqLaw n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [integrableExpSet_id_logScaledChiSqLaw hn, interior_Ioi, Set.mem_Ioi]
  linarith

/-- For $1 \le n$ and every finite exponent $p \in \mathbb{R}_{\ge 0}$, `id` belongs to
$\mathcal{L}^p(\mu_n)$ under `logScaledChiSqLaw n`. -/
theorem memLp_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0) :
    MemLp id p (logScaledChiSqLaw n) :=
  ProbabilityTheory.memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_logScaledChiSqLaw hn) p

/-- For $1 \le n$, `id` belongs to $\mathcal{L}^2$ under `logScaledChiSqLaw n`. -/
theorem memLp_two_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    MemLp id 2 (logScaledChiSqLaw n) :=
  memLp_id_logScaledChiSqLaw hn 2

/-- For $1 \le n$, `id` is integrable under `logScaledChiSqLaw n`. -/
theorem integrable_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    Integrable id (logScaledChiSqLaw n) :=
  ProbabilityTheory.integrable_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_logScaledChiSqLaw hn)

private lemma hasDerivAt_cgf_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : -(n : ℝ) < t) :
    HasDerivAt (ProbabilityTheory.cgf id (logScaledChiSqLaw n))
      ((1 / 2 : ℝ) * (Real.digamma ((n : ℝ) / 2 + t / 2) + Real.log (2 / (n : ℝ)))) t := by
  have harg_pos : 0 < (n : ℝ) / 2 + t / 2 := by linarith
  have hreg : ∀ m : ℕ, (n : ℝ) / 2 + t / 2 ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlin : HasDerivAt (fun u : ℝ ↦ (n : ℝ) / 2 + u / 2) (1 / 2 : ℝ) t := by
    simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).const_add ((n : ℝ) / 2)
  have hgam : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma ((n : ℝ) / 2 + u / 2)))
      (Real.digamma ((n : ℝ) / 2 + t / 2) * (1 / 2)) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log_Gamma hreg).comp t hlin
  have hterm1 : HasDerivAt (fun u : ℝ ↦ (u / 2) * Real.log (2 / (n : ℝ)))
      ((1 / 2 : ℝ) * Real.log (2 / (n : ℝ))) t := by
    simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).mul_const (Real.log (2 / (n : ℝ)))
  have hrhs : HasDerivAt
      (fun u : ℝ ↦ (u / 2) * Real.log (2 / (n : ℝ)) +
        Real.log (Real.Gamma ((n : ℝ) / 2 + u / 2)) - Real.log (Real.Gamma ((n : ℝ) / 2)))
      ((1 / 2 : ℝ) * (Real.digamma ((n : ℝ) / 2 + t / 2) + Real.log (2 / (n : ℝ)))) t :=
    ((hterm1.add hgam).sub_const (Real.log (Real.Gamma ((n : ℝ) / 2)))).congr_deriv (by ring)
  have hev : (fun u : ℝ ↦ (u / 2) * Real.log (2 / (n : ℝ)) +
      Real.log (Real.Gamma ((n : ℝ) / 2 + u / 2)) - Real.log (Real.Gamma ((n : ℝ) / 2))) =ᶠ[𝓝 t]
      ProbabilityTheory.cgf id (logScaledChiSqLaw n) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact (cgf_id_logScaledChiSqLaw hn hu).symm
  exact hrhs.congr_of_eventuallyEq hev.symm

/-- Exact mean of `logScaledChiSqLaw n` for $1 \le n$:
$\int y\, \mathrm{d}\mu_n(y) = \frac{1}{2}\big(\psi(n/2) + \log 2 - \log n\big)$. -/
theorem integral_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    ∫ y, y ∂(logScaledChiSqLaw n) =
      (1 / 2 : ℝ) * (Real.digamma ((n : ℝ) / 2) + Real.log 2 - Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id (logScaledChiSqLaw n)) :=
    zero_mem_interior_integrableExpSet_logScaledChiSqLaw hn
  have hderiv0 := ProbabilityTheory.deriv_cgf_zero h0
  simp only [id_eq, MeasureTheory.probReal_univ, div_one] at hderiv0
  have hd := (hasDerivAt_cgf_id_logScaledChiSqLaw hn (by linarith : -(n : ℝ) < 0)).deriv
  rw [← hderiv0, hd, zero_div, add_zero, Real.log_div two_ne_zero hn_pos.ne']
  ring

/-- Exact variance of `logScaledChiSqLaw n` for $1 \le n$:
$\mathrm{Var}_{\mu_n}(y) = \frac{1}{4} \psi^{(1)}(n / 2)$. -/
theorem variance_id_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.variance id (logScaledChiSqLaw n) =
      (1 / 4 : ℝ) * Real.polygamma 1 ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id (logScaledChiSqLaw n)) :=
    zero_mem_interior_integrableExpSet_logScaledChiSqLaw hn
  have hvar_eq : ProbabilityTheory.variance id (logScaledChiSqLaw n) =
      iteratedDeriv 2 (ProbabilityTheory.cgf id (logScaledChiSqLaw n)) 0 := by
    rw [ProbabilityTheory.iteratedDeriv_two_cgf_eq_integral h0, ProbabilityTheory.deriv_cgf_zero h0,
      ProbabilityTheory.mgf_zero, ProbabilityTheory.variance_eq_integral aemeasurable_id]
    simp
  have hnonpole : ∀ k : ℕ, (n : ℝ) / 2 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdig_diff : HasDerivAt Real.digamma (Real.polygamma 1 ((n : ℝ) / 2)) ((n : ℝ) / 2) := by
    rw [Real.polygamma_one, ← funext Real.polygamma_zero]
    exact (Real.differentiableAt_polygamma 0 hnonpole).hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ ↦ (n : ℝ) / 2 + u / 2) (1 / 2 : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)).const_add ((n : ℝ) / 2)
  have hdig_diff' : HasDerivAt Real.digamma (Real.polygamma 1 ((n : ℝ) / 2))
      ((fun u : ℝ ↦ (n : ℝ) / 2 + u / 2) 0) := by
    simpa [zero_div, add_zero] using hdig_diff
  have hcomp : HasDerivAt
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.digamma ((n : ℝ) / 2 + u / 2) + Real.log (2 / (n : ℝ))))
      ((1 / 4 : ℝ) * Real.polygamma 1 ((n : ℝ) / 2)) 0 := by
    have h1 := ((hdig_diff'.comp (0 : ℝ) hlin).add_const
      (Real.log (2 / (n : ℝ)))).const_mul (1 / 2 : ℝ)
    simpa only [Function.comp_def] using h1.congr_deriv (by ring)
  have hev : (fun u : ℝ ↦ (1 / 2 : ℝ) *
      (Real.digamma ((n : ℝ) / 2 + u / 2) + Real.log (2 / (n : ℝ)))) =ᶠ[𝓝 0]
      deriv (ProbabilityTheory.cgf id (logScaledChiSqLaw n)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -(n : ℝ) < (0 : ℝ))] with u hu
    exact (hasDerivAt_cgf_id_logScaledChiSqLaw hn hu).deriv.symm
  rw [hvar_eq, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hcomp.congr_of_eventuallyEq hev.symm).deriv

end LogChiSqMoments

/-! ### 2. Quantitative and Asymptotic Properties of `logScaledChiSqLaw` -/

section LogChiSqAsymptotics

private lemma abs_digamma_sub_log_add_inv_two_mul_le {x : ℝ} (hx : 0 < x) :
    |Real.digamma x - Real.log x + 1 / (2 * x)| ≤ 2 / x ^ 2 := by
  have harg : |((x : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith [Real.pi_pos]
  have hsec := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := (x : ℂ)) Real.pi_div_two_pos (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hx.le] at hsec
  have hcast : Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹ =
      ((Real.digamma x - Real.log x + 1 / (2 * x) : ℝ) : ℂ) := by
    rw [Complex.digamma_ofReal, ← Complex.ofReal_log hx.le, one_div]
    push_cast
    rfl
  rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hsec

/-- Quantitative $O(n^{-2})$ bound on the mean of `logScaledChiSqLaw n` for $1 \le n$:
$\big|\int y\, \mathrm{d}\mu_n(y) - (-\frac{1}{2n})\big| \le \frac{4}{n^2}$. -/
theorem abs_integral_id_logScaledChiSqLaw_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |(∫ y, y ∂(logScaledChiSqLaw n)) - (-1 / (2 * (n : ℝ)))| ≤ 4 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 0 < (n : ℝ) / 2 := half_pos hn_pos
  have hid : (∫ y, y ∂(logScaledChiSqLaw n)) - (-1 / (2 * (n : ℝ))) =
      (1 / 2 : ℝ) *
        (Real.digamma ((n : ℝ) / 2) - Real.log ((n : ℝ) / 2) +
          1 / (2 * ((n : ℝ) / 2))) := by
    rw [integral_id_logScaledChiSqLaw hn, Real.log_div hn_pos.ne' two_ne_zero]
    field_simp [hn_pos.ne']
    ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) *
        |Real.digamma ((n : ℝ) / 2) - Real.log ((n : ℝ) / 2) + 1 / (2 * ((n : ℝ) / 2))|
      ≤ (1 / 2 : ℝ) * (2 / ((n : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_digamma_sub_log_add_inv_two_mul_le hx) (by norm_num)
    _ = 4 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring

/-- Existential $O(n^{-2})$ bound on the mean of `logScaledChiSqLaw n` for $1 \le n$. -/
theorem exists_abs_integral_id_logScaledChiSqLaw_sub_le :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |(∫ y, y ∂(logScaledChiSqLaw n)) - (-1 / (2 * (n : ℝ)))| ≤ C / (n : ℝ) ^ 2 :=
  ⟨4, by norm_num, fun hn ↦ abs_integral_id_logScaledChiSqLaw_sub_le hn⟩

private lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hdf {t : ℝ} (ht : 0 ≤ t) : HasDerivAt f (t ^ 3 / (1 + t)) t := by
    have h1 : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have hs1 := hasDerivAt_id t
      have hs2 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      have hs3 := ((hasDerivAt_pow 3 t).div_const (3 : ℝ))
      exact ((hs1.sub hs2).add hs3).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_id t).const_add 1)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1.ne']
    ring
  have hcont : ContinuousOn f (Set.Ici 0) := fun t ht ↦
    (hdf ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hdf ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hdf ht.le).deriv]
      exact div_nonneg (pow_nonneg ht.le 3) (by linarith [ht.out])
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [f] at h0
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero,
    add_zero, Real.log_one] at h0
  linarith

private lemma digamma_sub_log_add_inv_two_mul_le_neg {w : ℝ} (hw : 4 ≤ w) :
    Real.digamma w - Real.log w + 1 / (2 * w) ≤ -1 / (72 * w ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.digamma u - Real.log u + 1 / (2 * u)
  have hstep {u : ℝ} (hu : 4 ≤ u) :
      (1 / 72 : ℝ) * (1 / u ^ 2 - 1 / (u + 1) ^ 2) ≤ g (u + 1) - g u := by
    have hu_pos : 0 < u := by linarith
    have hu1_pos : 0 < u + 1 := by linarith
    have hreg : ∀ m : ℕ, u ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlog_diff : Real.log (u + 1) - Real.log u = Real.log (1 + 1 / u) := by
      rw [← Real.log_div hu1_pos.ne' hu_pos.ne']
      congr 1; field_simp [hu_pos.ne']
    have hcub := log_one_add_le_cubic (by positivity : 0 ≤ 1 / u)
    have hgd : g (u + 1) - g u =
        1 / u - Real.log (1 + 1 / u) + 1 / (2 * (u + 1)) - 1 / (2 * u) := by
      dsimp [g]
      rw [Real.digamma_apply_add_one hreg]
      linarith [hlog_diff]
    have hrat : (1 / u - (1 / u - (1 / u) ^ 2 / 2 + (1 / u) ^ 3 / 3) +
          1 / (2 * (u + 1)) - 1 / (2 * u)) -
        (1 / 72 : ℝ) * (1 / u ^ 2 - 1 / (u + 1) ^ 2) =
        (10 * u ^ 2 - 13 * u - 24) / (72 * u ^ 3 * (u + 1) ^ 2) := by
      field_simp [hu_pos.ne', hu1_pos.ne']
      ring
    have hnum_nn : 0 ≤ 10 * u ^ 2 - 13 * u - 24 := by nlinarith
    have hden_pos : 0 < 72 * u ^ 3 * (u + 1) ^ 2 := by positivity
    have hpos_diff : 0 ≤ (10 * u ^ 2 - 13 * u - 24) / (72 * u ^ 3 * (u + 1) ^ 2) :=
      div_nonneg hnum_nn hden_pos.le
    linarith
  have htel (M : ℕ) :
      g w ≤ g (w + M) - (1 / 72 : ℝ) * (1 / w ^ 2 - 1 / (w + M) ^ 2) := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hwM : 4 ≤ w + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have hs := hstep hwM
      rw [Nat.cast_succ, ← add_assoc]
      linarith
  have h_atTop : Tendsto (fun M : ℕ ↦ w + (M : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop w tendsto_natCast_atTop_atTop
  have hinv_sq : Tendsto (fun M : ℕ ↦ 1 / (w + (M : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h_atTop)
  have hg_lim : Tendsto (fun M : ℕ ↦ g (w + M)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_) (by simpa [mul_zero] using hinv_sq.const_mul 2)
    have hwM : 0 < w + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    rw [Real.norm_eq_abs]
    exact (abs_digamma_sub_log_add_inv_two_mul_le hwM).trans_eq (by ring)
  have hrhs_lim : Tendsto
      (fun M : ℕ ↦ g (w + M) - (1 / 72 : ℝ) * (1 / w ^ 2 - 1 / (w + M) ^ 2))
      atTop (𝓝 (-1 / (72 * w ^ 2))) := by
    have h := hg_lim.sub ((tendsto_const_nhds (x := 1 / w ^ 2)).sub hinv_sq |>.const_mul
      (1 / 72 : ℝ))
    convert h using 1
    ring
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall htel)

/-- Sharp negative second-order bound on the mean of `logScaledChiSqLaw n` for $8 \le n$:
$\int y\, \mathrm{d}\mu_n(y) + \frac{1}{2n} \le -\frac{1}{36 n^2}$. -/
theorem integral_id_logScaledChiSqLaw_add_le {n : ℕ} (hn : 8 ≤ n) :
    (∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ)) ≤ -1 / (36 * (n : ℝ) ^ 2) := by
  have hn_real : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hw : 4 ≤ (n : ℝ) / 2 := by linarith
  have hid : (∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ)) =
      (1 / 2 : ℝ) *
        (Real.digamma ((n : ℝ) / 2) - Real.log ((n : ℝ) / 2) +
          1 / (2 * ((n : ℝ) / 2))) := by
    rw [integral_id_logScaledChiSqLaw (by omega : 1 ≤ n), Real.log_div hn_pos.ne' two_ne_zero]
    field_simp [hn_pos.ne']
    ring
  rw [hid]
  calc
    (1 / 2 : ℝ) *
        (Real.digamma ((n : ℝ) / 2) - Real.log ((n : ℝ) / 2) + 1 / (2 * ((n : ℝ) / 2)))
      ≤ (1 / 2 : ℝ) * (-1 / (72 * ((n : ℝ) / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (digamma_sub_log_add_inv_two_mul_le_neg hw) (by norm_num)
    _ = -1 / (36 * (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring

/-- Double-sided telescoping bounds on the real trigamma function $\psi^{(1)}(x)$ for $0 < x$:
$\frac{1}{x} \le \psi^{(1)}(x) \le \frac{1}{x} + \frac{1}{x^2}$. -/
theorem polygamma_one_bounds_of_pos {x : ℝ} (hx : 0 < x) :
    1 / x ≤ Real.polygamma 1 x ∧ Real.polygamma 1 x ≤ 1 / x + 1 / x ^ 2 := by
  have hpoly : HasSum (fun k : ℕ ↦ 1 / (x + k) ^ 2) (Real.polygamma 1 x) :=
    (Real.hasSum_polygamma_of_pos (le_refl 1) hx).congr_fun fun k ↦ by simp
  have htel : HasSum (fun k : ℕ ↦ 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ))) (1 / x) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hfin (M : ℕ) :
          ∑ k ∈ Finset.range M, (1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ))) =
            1 / x - 1 / (x + M) := by
        simpa [Nat.cast_zero, add_zero] using
          Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (x + (k : ℝ))) M
      simp_rw [hfin]
      have hlim : Tendsto (fun M : ℕ ↦ 1 / (x + (M : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hlim
    · intro k
      have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hxk (by push_cast; linarith))
  constructor
  · refine hasSum_le (fun k ↦ ?_) htel hpoly
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk1 : 0 < x + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiff : 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ)) =
        1 / ((x + k) * (x + ((k + 1 : ℕ) : ℝ))) := by
      field_simp [hxk.ne', hxk1.ne']; push_cast; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hxk) (by push_cast; nlinarith)
  · have hshift := (hasSum_nat_add_iff' 1).mpr hpoly
    simp only [Finset.sum_range_one, Nat.cast_zero, add_zero] at hshift
    have hle : Real.polygamma 1 x - 1 / x ^ 2 ≤ 1 / x := by
      refine hasSum_le (fun k ↦ ?_) hshift htel
      have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hxk1 : 0 < x + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hdiff : 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ)) =
          1 / ((x + k) * (x + ((k + 1 : ℕ) : ℝ))) := by
        field_simp [hxk.ne', hxk1.ne']; push_cast; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hxk hxk1) (by push_cast; nlinarith)
    linarith

/-- Quantitative double-sided bounds on the variance of `logScaledChiSqLaw n` for $1 \le n$:
$\frac{1}{2n} \le \mathrm{Var}_{\mu_n}(y) \le \frac{1}{2n} + \frac{1}{n^2}$. -/
theorem variance_id_logScaledChiSqLaw_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) ≤ ProbabilityTheory.variance id (logScaledChiSqLaw n) ∧
      ProbabilityTheory.variance id (logScaledChiSqLaw n) ≤
        1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hl, hu⟩ := polygamma_one_bounds_of_pos (half_pos hn_pos)
  rw [variance_id_logScaledChiSqLaw hn]
  constructor
  · calc
      1 / (2 * (n : ℝ)) = (1 / 4 : ℝ) * (1 / ((n : ℝ) / 2)) := by
        field_simp [hn_pos.ne']; ring
      _ ≤ (1 / 4 : ℝ) * Real.polygamma 1 ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hl (by norm_num)
  · calc
      (1 / 4 : ℝ) * Real.polygamma 1 ((n : ℝ) / 2)
        ≤ (1 / 4 : ℝ) * (1 / ((n : ℝ) / 2) + 1 / ((n : ℝ) / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = 1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring

/-- Quantitative $O(n^{-2})$ error bound on the variance of `logScaledChiSqLaw n` for $1 \le n$:
$\big|\mathrm{Var}_{\mu_n}(y) - \frac{1}{2n}\big| \le \frac{1}{n^2}$. -/
theorem abs_variance_id_logScaledChiSqLaw_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |ProbabilityTheory.variance id (logScaledChiSqLaw n) - 1 / (2 * (n : ℝ))| ≤
      1 / (n : ℝ) ^ 2 := by
  obtain ⟨hl, hu⟩ := variance_id_logScaledChiSqLaw_bounds hn
  rw [abs_le]
  constructor <;> linarith

/-- For $1 \le n$, the variance of `logScaledChiSqLaw n` is strictly positive. -/
theorem variance_id_logScaledChiSqLaw_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ProbabilityTheory.variance id (logScaledChiSqLaw n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (by positivity : 0 < 1 / (2 * (n : ℝ))).trans_le
    (variance_id_logScaledChiSqLaw_bounds hn).1

/-- Exact exponential moment formula for a row sum $\sum_{j} Y_{ij}$ under `IsIIDLogChiSq n P Y`
and $-\frac{n}{2} < \nu$. -/
theorem integral_exp_mul_sum_isIIDLogChiSq {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y) (i : Fin m)
    {ν : ℝ} (hν : -(n : ℝ) / 2 < ν) :
    ∫ ω, Real.exp (2 * ν * ∑ j : Fin k, Y i j ω) ∂P =
      ((2 / (n : ℝ)) ^ ν * Real.Gamma ((n : ℝ) / 2 + ν) /
        Real.Gamma ((n : ℝ) / 2)) ^ k := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hrow : ProbabilityTheory.iIndepFun (fun j : Fin k ↦ Y i j) P :=
    h.iIndepFun.precomp (g := fun j : Fin k ↦ (i, j)) fun _ _ heq ↦ Prod.ext_iff.mp heq |>.2
  have hlhs : (∫ ω, Real.exp (2 * ν * ∑ j : Fin k, Y i j ω) ∂P) =
      ProbabilityTheory.mgf (∑ j ∈ Finset.univ, Y i j) P (2 * ν) := by
    change _ = ∫ ω, Real.exp ((2 * ν) * (∑ j ∈ Finset.univ, Y i j) ω) ∂P
    congr 1; funext ω; rw [Finset.sum_apply]
  rw [hlhs, hrow.mgf_sum₀ (fun j ↦ h.aemeasurable i j) Finset.univ]
  have hterm (j : Fin k) : ProbabilityTheory.mgf (Y i j) P (2 * ν) =
      (2 / (n : ℝ)) ^ ν * Real.Gamma ((n : ℝ) / 2 + ν) / Real.Gamma ((n : ℝ) / 2) := by
    rw [← ProbabilityTheory.mgf_id_map (h.aemeasurable i j), (h.hasLaw i j).map_eq]
    exact mgf_logScaledChiSqLaw h.one_le_n hν
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Integrability of $\omega \mapsto e^{2 \nu \sum_j Y_{ij}(\omega)}$ under `IsIIDLogChiSq n P Y`
whenever $-\frac{n}{2} < \nu$. -/
theorem integrable_exp_mul_sum_isIIDLogChiSq {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y) (i : Fin m)
    {ν : ℝ} (hν : -(n : ℝ) / 2 < ν) :
    Integrable (fun ω ↦ Real.exp (2 * ν * ∑ j : Fin k, Y i j ω)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  have harg_pos : 0 < (n : ℝ) / 2 + ν := by linarith
  have hbase_pos : 0 < (2 / (n : ℝ)) ^ ν * Real.Gamma ((n : ℝ) / 2 + ν) /
      Real.Gamma ((n : ℝ) / 2) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) ν) (Real.Gamma_pos_of_pos harg_pos))
      (Real.Gamma_pos_of_pos (half_pos hn_pos))
  have hmgf_pos : 0 < ProbabilityTheory.mgf (∑ j ∈ Finset.univ, Y i j) P (2 * ν) := by
    have heq : ProbabilityTheory.mgf (∑ j ∈ Finset.univ, Y i j) P (2 * ν) =
        ∫ ω, Real.exp (2 * ν * ∑ j : Fin k, Y i j ω) ∂P := by
      change (∫ ω, Real.exp ((2 * ν) * (∑ j ∈ Finset.univ, Y i j) ω) ∂P) = _
      congr 1; funext ω; rw [Finset.sum_apply]
    rw [heq, integral_exp_mul_sum_isIIDLogChiSq h i hν]
    exact pow_pos hbase_pos k
  have hint := (ProbabilityTheory.mgf_pos_iff (μ := P) (X := ∑ j ∈ Finset.univ, Y i j)
    (t := 2 * ν)).mp hmgf_pos
  exact hint.congr (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])

private lemma abs_log_one_add_sub_quad_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ (2 / 3 : ℝ) * |x| ^ 3 := by
  let r : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hdr {t : ℝ} (ht : -1 / 2 ≤ t) : HasDerivAt r (t ^ 2 / (1 + t)) t := by
    have h1 : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_id t).const_add 1)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).congr_deriv (by ring)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1.ne']
    ring
  have hmaj_deriv {t : ℝ} (ht : -1 / 2 ≤ t) :
      HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ 3 - r s) (2 * t ^ 2 - t ^ 2 / (1 + t)) t :=
    (((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).sub (hdr ht)).congr_deriv (by ring)
  have hderiv_r_nn {t : ℝ} (ht : -1 / 2 ≤ t) : 0 ≤ t ^ 2 / (1 + t) :=
    div_nonneg (sq_nonneg t) (by linarith)
  have hderiv_maj_nn {t : ℝ} (ht : -1 / 2 ≤ t) : 0 ≤ 2 * t ^ 2 - t ^ 2 / (1 + t) := by
    have h1 : 1 / 2 ≤ 1 + t := by linarith
    have hle : t ^ 2 / (1 + t) ≤ t ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) h1
    linarith
  have hmono_r : MonotoneOn r (Set.Ici (-1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht ↦ (hdr ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht; exact (hdr ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hdr ht.le).deriv]
      exact hderiv_r_nn ht.le
  have hmono_maj : MonotoneOn (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ 3 - r s) (Set.Ici (-1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht ↦ (hmaj_deriv ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht; exact (hmaj_deriv ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hmaj_deriv ht.le).deriv]
      exact hderiv_maj_nn ht.le
  have hr0 : r 0 = 0 := by simp [r]
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have hx_mem : x ∈ Set.Ici (-1 / 2 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (-1 / 2 : ℝ) := Set.mem_Ici.mpr (by norm_num)
  rcases le_total 0 x with h0x | hx0
  · have h1 : 0 ≤ r x := by simpa [hr0] using hmono_r h0_mem hx_mem h0x
    have h2 : 0 ≤ (2 / 3 : ℝ) * x ^ 3 - r x := by
      simpa [hr0] using hmono_maj h0_mem hx_mem h0x
    rw [abs_of_nonneg h1, abs_of_nonneg h0x]
    linarith
  · have h1 : r x ≤ 0 := by simpa [hr0] using hmono_r hx_mem h0_mem hx0
    have h2 : (2 / 3 : ℝ) * x ^ 3 - r x ≤ 0 := by
      simpa [hr0] using hmono_maj hx_mem h0_mem hx0
    rw [abs_of_nonpos h1, abs_of_nonpos hx0]
    ring_nf at h2 ⊢
    linarith

private lemma abs_log_Gamma_stirling_one_le {u : ℝ} (hu : 0 < u) :
    |Real.log (Real.Gamma u) -
        ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + 1 / (12 * u))| ≤
      1 / (360 * u ^ 3) := by
  have h := Real.abs_log_Gamma_sub_stirling_sum_le hu 1
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  simp only [Finset.sum_range_one, zero_add, mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul,
    pow_one, bernoulli_two, hb4] at h
  norm_num at h
  have h1 : (1 / 6 : ℝ) / (2 * u) = 1 / (12 * u) := by ring
  have h2 : (1 / 30 : ℝ) / (12 * u ^ 3) = 1 / (360 * u ^ 3) := by ring
  rwa [h1, h2] at h

/-- Quantitative single-variable log-MGF expansion for `logScaledChiSqLaw n` ($1 \le n$,
$|\nu| \le \frac{n}{4}$):
$\big|\log \int e^{2\nu y}\,\mathrm{d}\mu_n(y) - \frac{\nu^2 - \nu}{n}\big|
\le \frac{8(1 + |\nu|^3)}{n^2}$. -/
theorem abs_log_mgf_logScaledChiSqLaw_sub_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : |ν| ≤ (n : ℝ) / 4) :
    |Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) -
        (ν ^ 2 - ν) / (n : ℝ)| ≤
      8 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  obtain ⟨hν_lo, hν_hi⟩ := abs_le.mp hν
  let w : ℝ := (n : ℝ) / 2
  have hw_ge : (1 / 2 : ℝ) ≤ w := by dsimp [w]; linarith
  have hw_pos : 0 < w := by linarith
  have hwν_ge : w / 2 ≤ w + ν := by dsimp [w]; linarith
  have hwν_pos : 0 < w + ν := by linarith
  have hν_dom : -(n : ℝ) / 2 < ν := by linarith
  let R : ℝ → ℝ := fun u ↦ Real.log (Real.Gamma u) -
    ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + 1 / (12 * u))
  let L : ℝ := Real.log (1 + ν / w) - (ν / w - (ν / w) ^ 2 / 2)
  have hlog_mgf : Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) =
      ν * Real.log (2 / (n : ℝ)) + Real.log (Real.Gamma (w + ν)) -
        Real.log (Real.Gamma w) := by
    rw [mgf_logScaledChiSqLaw hn hν_dom,
      Real.log_div (mul_pos (Real.rpow_pos_of_pos (by positivity) ν)
        (Real.Gamma_pos_of_pos hwν_pos)).ne' (Real.Gamma_pos_of_pos hw_pos).ne',
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) ν).ne'
        (Real.Gamma_pos_of_pos hwν_pos).ne',
      Real.log_rpow (by positivity)]
  have hlog_2n : Real.log (2 / (n : ℝ)) = -Real.log w := by
    rw [show 2 / (n : ℝ) = w⁻¹ by dsimp [w]; field_simp [hn_pos.ne'], Real.log_inv]
  have hlog_wν : Real.log (w + ν) = Real.log w + Real.log (1 + ν / w) := by
    have h1 : 0 < 1 + ν / w := by
      have : w + ν = w * (1 + ν / w) := by field_simp [hw_pos.ne']
      nlinarith
    rw [← Real.log_mul hw_pos.ne' h1.ne', show w * (1 + ν / w) = w + ν by field_simp [hw_pos.ne']]
  have hdecomp : Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) -
      (ν ^ 2 - ν) / (n : ℝ) =
      (ν ^ 2 - 2 * ν ^ 3) / (n : ℝ) ^ 2 +
        (w + ν - 1 / 2) * L +
        (1 / (12 * (w + ν)) - 1 / (12 * w)) +
        (R (w + ν) - R w) := by
    have hRw : Real.log (Real.Gamma w) =
        (w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + 1 / (12 * w) + R w := by
      dsimp [R]; ring
    have hRwν : Real.log (Real.Gamma (w + ν)) =
        (w + ν - 1 / 2) * Real.log (w + ν) - (w + ν) + Real.log (2 * Real.pi) / 2 +
          1 / (12 * (w + ν)) + R (w + ν) := by
      dsimp [R]; ring
    have hL : Real.log (1 + ν / w) = ν / w - (ν / w) ^ 2 / 2 + L := by dsimp [L]; ring
    rw [hlog_mgf, hlog_2n, hRw, hRwν, hlog_wν, hL]
    dsimp [w]
    field_simp [hn_pos.ne']
    ring
  have h_u1 : |ν| ≤ 1 + |ν| ^ 3 := by
    rcases le_total |ν| 1 with h1 | h1
    · linarith only [h1, pow_nonneg (abs_nonneg ν) 3]
    · have hpow : |ν| ≤ |ν| ^ 3 := le_self_pow₀ h1 (by decide)
      linarith only [hpow]
  have h_u2 : ν ^ 2 ≤ 1 + |ν| ^ 3 := by
    have hsq : ν ^ 2 = |ν| ^ 2 := (sq_abs ν).symm
    rw [hsq]
    rcases le_total |ν| 1 with h1 | h1
    · have h2 : |ν| ^ 2 ≤ 1 := by nlinarith only [h1, abs_nonneg ν]
      linarith only [h2, pow_nonneg (abs_nonneg ν) 3]
    · have h2 : |ν| ^ 2 ≤ |ν| ^ 3 := by nlinarith only [h1, sq_nonneg |ν|]
      linarith only [h2]
  have hb1 : |(ν ^ 2 - 2 * ν ^ 3) / (n : ℝ) ^ 2| ≤ 3 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have htri := abs_sub (ν ^ 2) (2 * ν ^ 3)
    rw [abs_of_nonneg (sq_nonneg ν), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow] at htri
    linarith only [htri, h_u2]
  have hx_le : |ν / w| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    dsimp [w]; linarith only [hν]
  have hL_le : |L| ≤ (2 / 3 : ℝ) * (|ν| / w) ^ 3 := by
    simpa [L, abs_div, abs_of_pos hw_pos] using abs_log_one_add_sub_quad_le hx_le
  have hb2 : |(w + ν - 1 / 2) * L| ≤ 4 * |ν| ^ 3 / (n : ℝ) ^ 2 := by
    have hw_coef : |w + ν - 1 / 2| ≤ (3 / 2 : ℝ) * w := by
      rw [abs_le]; dsimp [w] at *; constructor <;> linarith only [hν_lo, hν_hi, hn_real]
    rw [abs_mul]
    calc
      |w + ν - 1 / 2| * |L| ≤ ((3 / 2 : ℝ) * w) * ((2 / 3 : ℝ) * (|ν| / w) ^ 3) :=
        mul_le_mul hw_coef hL_le (abs_nonneg L) (by positivity)
      _ = 4 * |ν| ^ 3 / (n : ℝ) ^ 2 := by
        dsimp [w]; field_simp [hn_pos.ne']; ring
  have hb3 : |1 / (12 * (w + ν)) - 1 / (12 * w)| ≤ (2 / 3 : ℝ) * |ν| / (n : ℝ) ^ 2 := by
    have hdiff : 1 / (12 * (w + ν)) - 1 / (12 * w) = -ν / (12 * w * (w + ν)) := by
      field_simp [hw_pos.ne', hwν_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 12 * w * (w + ν))]
    have hden : (3 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ 12 * w * (w + ν) := by
      have : 12 * w * (w / 2) ≤ 12 * w * (w + ν) :=
        mul_le_mul_of_nonneg_left hwν_ge (by positivity)
      dsimp [w] at this ⊢; linarith only [this]
    calc
      |ν| / (12 * w * (w + ν)) ≤ |ν| / ((3 / 2 : ℝ) * (n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (abs_nonneg ν) (by positivity) hden
      _ = (2 / 3 : ℝ) * |ν| / (n : ℝ) ^ 2 := by ring
  have hb4 : |R (w + ν) - R w| ≤ (1 / 5 : ℝ) / (n : ℝ) ^ 2 := by
    have hR1 := abs_log_Gamma_stirling_one_le hwν_pos
    have hR2 := abs_log_Gamma_stirling_one_le hw_pos
    have hcube1 : (w / 2) ^ 3 ≤ (w + ν) ^ 3 := pow_le_pow_left₀ (by positivity) hwν_ge 3
    have hR1' : |R (w + ν)| ≤ 1 / (360 * (w / 2) ^ 3) :=
      hR1.trans (one_div_le_one_div_of_le (by positivity) (by linarith only [hcube1]))
    have hsum_R : |R (w + ν) - R w| ≤ 1 / (5 * (n : ℝ) ^ 3) := by
      calc
        |R (w + ν) - R w| ≤ |R (w + ν)| + |R w| := abs_sub _ _
        _ ≤ 1 / (360 * (w / 2) ^ 3) + 1 / (360 * w ^ 3) := add_le_add hR1' hR2
        _ = 1 / (5 * (n : ℝ) ^ 3) := by dsimp [w]; field_simp [hn_pos.ne']; ring
    have hn_pow : 5 * (n : ℝ) ^ 2 ≤ 5 * (n : ℝ) ^ 3 := by
      nlinarith only [hn_real, sq_nonneg (n : ℝ)]
    calc
      |R (w + ν) - R w| ≤ 1 / (5 * (n : ℝ) ^ 3) := hsum_R
      _ ≤ 1 / (5 * (n : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hn_pow
      _ = (1 / 5 : ℝ) / (n : ℝ) ^ 2 := by ring
  rw [hdecomp]
  have htri4 : |(ν ^ 2 - 2 * ν ^ 3) / (n : ℝ) ^ 2 + (w + ν - 1 / 2) * L +
        (1 / (12 * (w + ν)) - 1 / (12 * w)) + (R (w + ν) - R w)| ≤
      |(ν ^ 2 - 2 * ν ^ 3) / (n : ℝ) ^ 2| + |(w + ν - 1 / 2) * L| +
        |1 / (12 * (w + ν)) - 1 / (12 * w)| + |R (w + ν) - R w| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hcomb : 3 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 + 4 * |ν| ^ 3 / (n : ℝ) ^ 2 +
        (2 / 3 : ℝ) * |ν| / (n : ℝ) ^ 2 + (1 / 5 : ℝ) / (n : ℝ) ^ 2 ≤
      8 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := by
    have hnum : 3 * (1 + |ν| ^ 3) + 4 * |ν| ^ 3 + (2 / 3 : ℝ) * |ν| + 1 / 5 ≤
        8 * (1 + |ν| ^ 3) := by linarith only [h_u1, abs_nonneg ν]
    calc
      3 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 + 4 * |ν| ^ 3 / (n : ℝ) ^ 2 +
          (2 / 3 : ℝ) * |ν| / (n : ℝ) ^ 2 + (1 / 5 : ℝ) / (n : ℝ) ^ 2 =
        (3 * (1 + |ν| ^ 3) + 4 * |ν| ^ 3 + (2 / 3 : ℝ) * |ν| + 1 / 5) / (n : ℝ) ^ 2 := by ring
      _ ≤ 8 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
  exact htri4.trans ((add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4).trans hcomb)

/-- Quantitative log-MGF expansion for a row sum $\sum_{j} Y_{ij}$ under `IsIIDLogChiSq n P Y`
and $|\nu| \le \frac{n}{4}$. -/
theorem abs_log_integral_exp_sum_isIIDLogChiSq_sub_le {m k n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {ν : ℝ} (hν : |ν| ≤ (n : ℝ) / 4) :
    |Real.log (∫ ω, Real.exp (2 * ν * ∑ j : Fin k, Y i j ω) ∂P) -
        (ν ^ 2 - ν) * (k : ℝ) / (n : ℝ)| ≤
      8 * (k : ℝ) * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  have hν_dom : -(n : ℝ) / 2 < ν := by linarith [abs_le.mp hν |>.1]
  have h1_pos : 0 < ∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n) := by
    rw [mgf_logScaledChiSqLaw h.one_le_n hν_dom]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) ν)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (half_pos hn_pos))
  have hpow : (∫ ω, Real.exp (2 * ν * ∑ j : Fin k, Y i j ω) ∂P) =
      (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) ^ k := by
    rw [integral_exp_mul_sum_isIIDLogChiSq h i hν_dom, mgf_logScaledChiSqLaw h.one_le_n hν_dom]
  rw [hpow, Real.log_pow]
  have hfac : (k : ℝ) * Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) -
      (ν ^ 2 - ν) * (k : ℝ) / (n : ℝ) =
      (k : ℝ) * (Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) -
        (ν ^ 2 - ν) / (n : ℝ)) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  calc
    (k : ℝ) *
        |Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) -
          (ν ^ 2 - ν) / (n : ℝ)|
      ≤ (k : ℝ) * (8 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_log_mgf_logScaledChiSqLaw_sub_le h.one_le_n hν)
          (Nat.cast_nonneg k)
    _ = 8 * (k : ℝ) * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := by ring

/-- Existential quantitative log-MGF expansion for $\sum_{j=1}^{N-1} Y_{ij}$ under
`IsIIDLogChiSq n P Y` and $|\nu| \le \frac{n}{4}$. -/
theorem exists_abs_log_integral_exp_sum_isIIDLogChiSq_sub_le :
    ∃ C > 0, ∀ {n N : ℕ}, 1 ≤ n → 1 ≤ N → ∀ {ν : ℝ}, |ν| ≤ (n : ℝ) / 4 →
      ∀ {m : ℕ} (i : Fin m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Y : Fin m → Fin (N - 1) → Ω → ℝ},
        IsIIDLogChiSq n P Y →
        |Real.log (∫ ω, Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) ∂P) -
            (ν ^ 2 - ν) * ((N - 1 : ℕ) : ℝ) / (n : ℝ)| ≤
          C * ((N - 1 : ℕ) : ℝ) * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro n N _ _ ν hν m i Ω _ P Y hY
  exact abs_log_integral_exp_sum_isIIDLogChiSq_sub_le hY i hν

private lemma inv_two_mul_sqrt_variance_lt_half_nat {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n))) < (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar_pos := variance_id_logScaledChiSqLaw_pos hn
  have hσ_pos : 0 < Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n)) :=
    Real.sqrt_pos.mpr hvar_pos
  have hvar_gt : 1 / (n : ℝ) ^ 2 < ProbabilityTheory.variance id (logScaledChiSqLaw n) := by
    by_cases hn3 : 3 ≤ n
    · have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hlt : 1 / (n : ℝ) ^ 2 < 1 / (2 * (n : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      exact hlt.trans_le (variance_id_logScaledChiSqLaw_bounds hn).1
    · interval_cases n
      · rw [variance_id_logScaledChiSqLaw (le_refl 1)]
        simp only [Nat.cast_one, one_pow, div_one, Real.polygamma_one_one_half]
        have hpi : 3 < Real.pi := Real.pi_gt_three
        nlinarith
      · rw [variance_id_logScaledChiSqLaw (by omega : 1 ≤ 2)]
        simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.polygamma_one_one]
        have hpi : 3 < Real.pi := Real.pi_gt_three
        nlinarith
  have hσ_gt : 1 / (n : ℝ) < Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (n : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) (by simpa [one_div, inv_pow] using hvar_gt)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_lt_mul_of_pos_left hσ_gt hn_pos, mul_one_div_cancel hn_pos.ne']

/-- For every $1 \le n$, the standardized exponential moment
$y \mapsto \exp\big(|y - \mu_n| / \sigma_n\big)$ is integrable under `logScaledChiSqLaw n`. -/
theorem integrable_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw {n : ℕ} (hn : 1 ≤ n) :
    Integrable
      (fun y : ℝ ↦
        Real.exp (|y - ∫ z, z ∂(logScaledChiSqLaw n)| /
          Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n))))
      (logScaledChiSqLaw n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ_n : ℝ := ∫ z, z ∂(logScaledChiSqLaw n)
  let σ_n : ℝ := Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n))
  have hσ_pos : 0 < σ_n := Real.sqrt_pos.mpr (variance_id_logScaledChiSqLaw_pos hn)
  have hlt := inv_two_mul_sqrt_variance_lt_half_nat hn
  have hpos_ν : 0 < 1 / (2 * σ_n) := by positivity
  have hint_pos : Integrable (fun y : ℝ ↦ Real.exp ((y - μ_n) / σ_n)) (logScaledChiSqLaw n) := by
    have heq : (fun y : ℝ ↦ Real.exp ((y - μ_n) / σ_n)) =
        fun y : ℝ ↦ Real.exp (-μ_n / σ_n) * Real.exp (2 * (1 / (2 * σ_n)) * y) := by
      funext y; rw [← Real.exp_add]; congr 1; field_simp [hσ_pos.ne']; ring
    rw [heq]
    exact (integrable_exp_mul_logScaledChiSqLaw hn (by linarith)).const_mul _
  have hint_neg : Integrable (fun y : ℝ ↦ Real.exp (-(y - μ_n) / σ_n)) (logScaledChiSqLaw n) := by
    have heq : (fun y : ℝ ↦ Real.exp (-(y - μ_n) / σ_n)) =
        fun y : ℝ ↦ Real.exp (μ_n / σ_n) * Real.exp (2 * (-1 / (2 * σ_n)) * y) := by
      funext y; rw [← Real.exp_add]; congr 1; field_simp [hσ_pos.ne']; ring
    rw [heq]
    have hdom_neg : -(n : ℝ) / 2 < -1 / (2 * σ_n) := by
      rw [neg_div, neg_div]; dsimp [σ_n]; linarith
    exact (integrable_exp_mul_logScaledChiSqLaw hn hdom_neg).const_mul _
  refine (hint_pos.add hint_neg).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  rcases le_total 0 (y - μ_n) with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [Real.exp_pos (-(y - μ_n) / σ_n)]
  · rw [abs_of_nonpos hy]
    linarith [Real.exp_pos ((y - μ_n) / σ_n)]

private lemma integral_exp_abs_sub_div_sqrt_variance_le_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ∫ y : ℝ,
      Real.exp (|y - ∫ z, z ∂(logScaledChiSqLaw n)| /
        Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n)))
      ∂(logScaledChiSqLaw n) ≤ 2 * Real.exp (7 / 2 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_real : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let μ_n : ℝ := ∫ z, z ∂(logScaledChiSqLaw n)
  let σ_n : ℝ := Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n))
  have hvar_lo : 1 / (2 * (n : ℝ)) ≤ σ_n ^ 2 := by
    rw [Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)]
    exact (variance_id_logScaledChiSqLaw_bounds hn1).1
  have hσ_pos : 0 < σ_n := Real.sqrt_pos.mpr (variance_id_logScaledChiSqLaw_pos hn1)
  have hσ_ge_two_div : 2 / (n : ℝ) ≤ σ_n := by
    have hsq : (2 / (n : ℝ)) ^ 2 ≤ σ_n ^ 2 := by
      have : 4 / (n : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [show (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) ^ 2 by ring]
    exact le_of_sq_le_sq hsq hσ_pos.le
  have hν_le : 1 / (2 * σ_n) ≤ (n : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_div_cancel₀ (2 : ℝ) hn_pos.ne',
      mul_le_mul_of_nonneg_left hσ_ge_two_div hn_pos.le]
  have hinv_σ_le : 1 / σ_n ≤ Real.sqrt (2 * (n : ℝ)) := by
    have hsq : (1 / σ_n) ^ 2 ≤ Real.sqrt (2 * (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), one_div_pow, one_div]
      simpa [one_div] using (inv_le_inv₀ (sq_pos_of_pos hσ_pos)
        (by positivity : 0 < (2 * (n : ℝ))⁻¹)).mpr (one_div (2 * (n : ℝ)) ▸ hvar_lo)
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) := by
    calc
      Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt ((2 * (n : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hν_cube : (1 / (2 * σ_n)) ^ 3 ≤ (n : ℝ) ^ 2 / 8 := by
    have hσ6 : (1 / σ_n ^ 2) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have h1 : 1 / σ_n ^ 2 ≤ 2 * (n : ℝ) := by
        have := (one_div_le_one_div (sq_pos_of_pos hσ_pos) (by positivity)).mpr hvar_lo
        simpa [one_div_one_div] using this
      calc
        (1 / σ_n ^ 2) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = 8 * (n : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hn_real (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have hσ3 : 1 / σ_n ^ 3 ≤ (n : ℝ) ^ 2 := by
      have hsq : (1 / σ_n ^ 3) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by
        calc
          (1 / σ_n ^ 3) ^ 2 = (1 / σ_n ^ 2) ^ 3 := by ring
          _ ≤ (n : ℝ) ^ 4 := hσ6
          _ = ((n : ℝ) ^ 2) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    calc
      (1 / (2 * σ_n)) ^ 3 = (1 / 8 : ℝ) * (1 / σ_n ^ 3) := by ring
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hσ3 (by norm_num)
      _ = (n : ℝ) ^ 2 / 8 := by ring
  have hside (s : ℝ) (hs : |s| = 1) :
      Real.exp (-2 * (s / (2 * σ_n)) * μ_n) *
          ∫ y : ℝ, Real.exp (2 * (s / (2 * σ_n)) * y) ∂(logScaledChiSqLaw n) ≤
        Real.exp (7 / 2 : ℝ) := by
    let ν : ℝ := s / (2 * σ_n)
    have hν_abs : |ν| = 1 / (2 * σ_n) := by
      dsimp [ν]; rw [abs_div, hs, abs_of_pos (by positivity)]
    have hν_dom : |ν| ≤ (n : ℝ) / 4 := hν_abs ▸ hν_le
    have hmgf_pos : 0 < ∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n) := by
      rw [mgf_logScaledChiSqLaw hn1 (by linarith [abs_le.mp hν_dom |>.1])]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) ν)
        (Real.Gamma_pos_of_pos (by linarith [abs_le.mp hν_dom |>.1])))
        (Real.Gamma_pos_of_pos (half_pos hn_pos))
    have hlog_bd := abs_log_mgf_logScaledChiSqLaw_sub_le hn1 hν_dom
    have hmean_bd : |μ_n - (-1 / (2 * (n : ℝ)))| ≤ 4 / (n : ℝ) ^ 2 :=
      abs_integral_id_logScaledChiSqLaw_sub_le hn1
    have hterm1 : |-2 * ν * (μ_n - (-1 / (2 * (n : ℝ))))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), hν_abs]
      calc
        2 * (1 / (2 * σ_n)) * |μ_n - (-1 / (2 * (n : ℝ)))|
          = (1 / σ_n) * |μ_n - (-1 / (2 * (n : ℝ)))| := by field_simp [hσ_pos.ne']
        _ ≤ (2 * (n : ℝ)) * (4 / (n : ℝ) ^ 2) :=
          mul_le_mul (hinv_σ_le.trans hsqrt_le) hmean_bd (abs_nonneg _) (by positivity)
        _ = 8 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
        _ ≤ 1 := (div_le_one hn_pos).mpr hn_real
    have hterm2 : ν ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hν2 : ν ^ 2 = 1 / (4 * σ_n ^ 2) := by dsimp [ν]; rw [div_pow, hs2]; ring
      rw [hν2, div_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have h2n : 1 ≤ 2 * (n : ℝ) * σ_n ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hvar_lo (by positivity : 0 ≤ 2 * (n : ℝ)),
          mul_one_div_cancel (by positivity : (2 * (n : ℝ)) ≠ 0)]
      linarith
    have hterm3 : 8 * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 ≤ 2 := by
      rw [hν_abs]
      calc
        8 * (1 + (1 / (2 * σ_n)) ^ 3) / (n : ℝ) ^ 2
          ≤ 8 * (1 + (n : ℝ) ^ 2 / 8) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = 8 / (n : ℝ) ^ 2 + 1 := by field_simp [hn_pos.ne']
        _ ≤ 2 := by
          have : 8 ≤ (n : ℝ) ^ 2 := by nlinarith
          linarith [(div_le_one (sq_pos_of_pos hn_pos)).mpr this]
    have hexp_le : -2 * ν * μ_n + Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)) ≤
        7 / 2 := by
      have hid : -2 * ν * μ_n + (ν ^ 2 - ν) / (n : ℝ) =
          -2 * ν * (μ_n - (-1 / (2 * (n : ℝ)))) + ν ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      linarith [abs_le.mp hlog_bd |>.2, le_abs_self (-2 * ν * (μ_n - (-1 / (2 * (n : ℝ)))))]
    calc
      Real.exp (-2 * ν * μ_n) * ∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n)
        = Real.exp (-2 * ν * μ_n +
            Real.log (∫ y : ℝ, Real.exp (2 * ν * y) ∂(logScaledChiSqLaw n))) := by
            rw [Real.exp_add, Real.exp_log hmgf_pos]
      _ ≤ Real.exp (7 / 2 : ℝ) := Real.exp_le_exp.mpr hexp_le
  have hpos_ν : 0 < 1 / (2 * σ_n) := by positivity
  have hint_pos : Integrable (fun y : ℝ ↦ Real.exp ((y - μ_n) / σ_n)) (logScaledChiSqLaw n) := by
    have heq : (fun y : ℝ ↦ Real.exp ((y - μ_n) / σ_n)) =
        fun y : ℝ ↦ Real.exp (-2 * ((1 : ℝ) / (2 * σ_n)) * μ_n) *
          Real.exp (2 * ((1 : ℝ) / (2 * σ_n)) * y) := by
      funext y; rw [← Real.exp_add]; congr 1; field_simp [hσ_pos.ne']; ring
    rw [heq]
    exact (integrable_exp_mul_logScaledChiSqLaw hn1 (by linarith)).const_mul _
  have hint_neg : Integrable (fun y : ℝ ↦ Real.exp (-(y - μ_n) / σ_n)) (logScaledChiSqLaw n) := by
    have heq : (fun y : ℝ ↦ Real.exp (-(y - μ_n) / σ_n)) =
        fun y : ℝ ↦ Real.exp (-2 * ((-1 : ℝ) / (2 * σ_n)) * μ_n) *
          Real.exp (2 * ((-1 : ℝ) / (2 * σ_n)) * y) := by
      funext y; rw [← Real.exp_add]; congr 1; field_simp [hσ_pos.ne']; ring
    rw [heq]
    have hdom_neg : -(n : ℝ) / 2 < (-1 : ℝ) / (2 * σ_n) := by
      rw [neg_div, neg_div]; linarith
    exact (integrable_exp_mul_logScaledChiSqLaw hn1 hdom_neg).const_mul _
  have hmono : ∫ y : ℝ, Real.exp (|y - μ_n| / σ_n) ∂(logScaledChiSqLaw n) ≤
      (∫ y : ℝ, Real.exp ((y - μ_n) / σ_n) ∂(logScaledChiSqLaw n)) +
        ∫ y : ℝ, Real.exp (-(y - μ_n) / σ_n) ∂(logScaledChiSqLaw n) := by
    rw [← integral_add hint_pos hint_neg]
    refine integral_mono (integrable_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw hn1)
      (hint_pos.add hint_neg) fun y ↦ ?_
    dsimp only [Pi.add_apply]
    rcases le_total 0 (y - μ_n) with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(y - μ_n) / σ_n)]
    · rw [abs_of_nonpos hy]; linarith [Real.exp_pos ((y - μ_n) / σ_n)]
  have heq_pos : (∫ y : ℝ, Real.exp ((y - μ_n) / σ_n) ∂(logScaledChiSqLaw n)) =
      Real.exp (-2 * ((1 : ℝ) / (2 * σ_n)) * μ_n) *
        ∫ y : ℝ, Real.exp (2 * ((1 : ℝ) / (2 * σ_n)) * y) ∂(logScaledChiSqLaw n) := by
    rw [← integral_const_mul]
    congr 1; funext y; rw [← Real.exp_add]; congr 1; field_simp [hσ_pos.ne']; ring
  have heq_neg : (∫ y : ℝ, Real.exp (-(y - μ_n) / σ_n) ∂(logScaledChiSqLaw n)) =
      Real.exp (-2 * ((-1 : ℝ) / (2 * σ_n)) * μ_n) *
        ∫ y : ℝ, Real.exp (2 * ((-1 : ℝ) / (2 * σ_n)) * y) ∂(logScaledChiSqLaw n) := by
    rw [← integral_const_mul]
    congr 1; funext y; rw [← Real.exp_add]; congr 1; field_simp [hσ_pos.ne']; ring
  linarith [hside 1 (by norm_num), hside (-1) (by norm_num)]

/-- Uniform Cramér exponential-moment bound at $t_0 = 1$ for standardized `logScaledChiSqLaw n`
across **all** $1 \le n$. -/
theorem exists_integral_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw_le :
    ∃ C_mgf : ℝ, 1 ≤ C_mgf ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∫ y : ℝ,
        Real.exp (|y - ∫ z, z ∂(logScaledChiSqLaw n)| /
          Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n)))
        ∂(logScaledChiSqLaw n) ≤ C_mgf := by
  let I : ℕ → ℝ := fun n ↦ ∫ y : ℝ,
    Real.exp (|y - ∫ z, z ∂(logScaledChiSqLaw n)| /
      Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n)))
    ∂(logScaledChiSqLaw n)
  have hS_ne : (Finset.Ico 1 8).Nonempty := ⟨1, by simp⟩
  let C_mgf : ℝ := max (max 1 (2 * Real.exp (7 / 2 : ℝ))) ((Finset.Ico 1 8).sup' hS_ne I)
  refine ⟨C_mgf, (le_max_left 1 _).trans (le_max_left _ _), fun {n} hn ↦ ?_⟩
  by_cases hn8 : 8 ≤ n
  · exact (integral_exp_abs_sub_div_sqrt_variance_le_of_eight_le hn8).trans
      ((le_max_right 1 _).trans (le_max_left _ _))
  · have hmem : n ∈ Finset.Ico 1 8 := Finset.mem_Ico.mpr ⟨hn, not_le.mp hn8⟩
    exact (Finset.le_sup' I hmem).trans (le_max_right _ _)

/-- Asymptotic $O(n^{-2})$ expansion of the mean of `logScaledChiSqLaw n` as $n \to \infty$. -/
theorem isBigO_integral_id_logScaledChiSqLaw_sub :
    (fun n : ℕ ↦ (∫ y, y ∂(logScaledChiSqLaw n)) - (-1 / (2 * (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrhs_nn : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  exact (abs_integral_id_logScaledChiSqLaw_sub_le hn).trans_eq (by ring)

/-- Asymptotic $O(n^{-2})$ expansion of the variance of `logScaledChiSqLaw n` as $n \to \infty$. -/
theorem isBigO_variance_id_logScaledChiSqLaw_sub :
    (fun n : ℕ ↦ ProbabilityTheory.variance id (logScaledChiSqLaw n) - 1 / (2 * (n : ℝ)))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrhs_nn : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn, one_mul]
  exact abs_variance_id_logScaledChiSqLaw_sub_le hn

/-- Combined asymptotic expansions of the mean, variance, and row-sum log-moment-generating
function of the scaled log-chi-squared law along any scaling filter $l$ with $n \to \infty$ and
$\nu = o(n)$. -/
theorem lem_log_chi_sq {ι : Type*} {l : Filter ι} {m n N : ι → ℕ} {ν : ι → ℝ}
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ} (i : ∀ k, Fin (m k))
    (hn : Filter.Tendsto n l Filter.atTop)
    (hν : ν =o[l] (fun k ↦ (n k : ℝ)))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ((fun k ↦ (∫ y, y ∂(logScaledChiSqLaw (n k))) - (-1 / (2 * (n k : ℝ)))) =O[l]
        (fun k ↦ 1 / (n k : ℝ) ^ 2)) ∧
      ((fun k ↦ ProbabilityTheory.variance id (logScaledChiSqLaw (n k)) - 1 / (2 * (n k : ℝ)))
        =O[l] (fun k ↦ 1 / (n k : ℝ) ^ 2)) ∧
      ((fun k ↦ Real.log (∫ ω, Real.exp (2 * ν k * ∑ j : Fin (N k - 1), Y k (i k) j ω) ∂(P k)) -
          (ν k ^ 2 - ν k) * ((N k - 1 : ℕ) : ℝ) / (n k : ℝ)) =O[l]
        (fun k ↦ ((N k - 1 : ℕ) : ℝ) * (1 + |ν k| ^ 3) / (n k : ℝ) ^ 2)) := by
  refine ⟨isBigO_integral_id_logScaledChiSqLaw_sub.comp_tendsto hn,
    isBigO_variance_id_logScaledChiSqLaw_sub.comp_tendsto hn, ?_⟩
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hν.bound (by norm_num : (0 : ℝ) < 1 / 4),
    hY] with k hnk hνk hYk
  have hν_le : |ν k| ≤ (n k : ℝ) / 4 := by
    have hnn : 0 ≤ (n k : ℝ) := Nat.cast_nonneg (n k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn] at hνk
    linarith
  have hrhs_nn : 0 ≤ ((N k - 1 : ℕ) : ℝ) * (1 + |ν k| ^ 3) / (n k : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  calc
    |Real.log (∫ ω, Real.exp (2 * ν k * ∑ j : Fin (N k - 1), Y k (i k) j ω) ∂(P k)) -
        (ν k ^ 2 - ν k) * ((N k - 1 : ℕ) : ℝ) / (n k : ℝ)|
      ≤ 8 * ((N k - 1 : ℕ) : ℝ) * (1 + |ν k| ^ 3) / (n k : ℝ) ^ 2 :=
        abs_log_integral_exp_sum_isIIDLogChiSq_sub_le hYk (i k) hν_le
    _ = 8 * (((N k - 1 : ℕ) : ℝ) * (1 + |ν k| ^ 3) / (n k : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']

end LogChiSqAsymptotics

end Papers.arxiv_2607_04047
