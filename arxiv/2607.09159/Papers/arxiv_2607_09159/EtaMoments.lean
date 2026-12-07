module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.ModularForms.DedekindEta

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Holomorphic Logarithm and Moment Expansions of Dedekind's Eta Function

This file formalizes the canonical holomorphic logarithm $\log \eta(z)$ of Dedekind's eta function
on the upper half-plane $\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, Tyler's moment functions
$\mu_m(z) = -\frac{z^{m+1}}{2\pi i} \left(\frac{d}{dz}\right)^m \log \eta(z)$, their $q$-expansions
and derivative $q$-expansions, Tyler's rational functions $P_m$ and $Q_m$, and the modular-inversion
expansions of $\mu_m(z)$ and $\mu_m'(z)$.

## Main declarations

* `Papers.arxiv_2607_09159.logEta`: canonical holomorphic logarithm of $\eta(z)$ on the upper
  half-plane.
* `Papers.arxiv_2607_09159.cexp_logEta`: $\exp(\log \eta(z)) = \eta(z)$ for $\mathrm{Im}(z) > 0$.
* `Papers.arxiv_2607_09159.logEta_neg_one_div`: modular inversion
  $\log \eta(-1/z) = \log \eta(z) + \frac{1}{2} \log(-i z)$ for $\mathrm{Im}(z) > 0$.
* `Papers.arxiv_2607_09159.mu`: Tyler's moment functions $\mu_m(z)$.
* `Papers.arxiv_2607_09159.mu_qExpansion`, `Papers.arxiv_2607_09159.deriv_mu_qExpansion`:
  $q$-series expansions of $\mu_m(z)$ and $\mu_m'(z)$.
* `Papers.arxiv_2607_09159.tylerPoly`, `Papers.arxiv_2607_09159.tylerP`,
  `Papers.arxiv_2607_09159.tylerQ`: Tyler's polynomials $P_m$ and rational functions $P_m, Q_m$.
* `Papers.arxiv_2607_09159.mu_modularInversion`,
  `Papers.arxiv_2607_09159.deriv_mu_modularInversion`: modular-inversion series for $\mu_m(z)$
  and $\mu_m'(z)$.

## Source correspondence

* Equation `\label{eq-muk}` (lines 125–127): `mu`.
* Lemma 3.4 (`\label{eq-(2.1)}`, lines 324–338): `mu_qExpansion`, `deriv_mu_qExpansion`.
* Lemma 3.5 (`\label{eq-mue}`, lines 339–353): `tylerPoly`, `tylerP`, `tylerQ`,
  `mu_modularInversion`, `deriv_mu_modularInversion`.

## Formalization Notes

None.
-/

public section

open Filter Set Function Complex
open scoped Real Topology Interval Nat ArithmeticFunction.sigma

namespace Papers.arxiv_2607_09159

/-! ### 1. Holomorphic logarithm of Dedekind's eta function and Tyler's moment functions -/

/-- The canonical holomorphic logarithm of Dedekind's eta function on the upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, defined by the Fourier expansion
$\frac{\pi i z}{12} - \sum_{n=0}^{\infty} \frac{\sigma_1(n+1)}{n+1} e^{2\pi i (n+1) z}$. -/
noncomputable def logEta (z : ℂ) : ℂ :=
  Real.pi * Complex.I * z / 12 -
    ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)

/-- Unfolding lemma for `logEta`. -/
theorem logEta_def (z : ℂ) :
    logEta z =
      Real.pi * Complex.I * z / 12 -
        ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
  rfl

private noncomputable def logEtaCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ((ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ))

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma logEtaCoeff_isBigO :
    logEtaCoeff =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 : ℕ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have hn0 : n ≠ 0 := by omega
  simp only [logEtaCoeff, hn0, ↓reduceIte, norm_div, Complex.norm_natCast, norm_pow,
    Real.norm_natCast, one_mul]
  have hsig : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 n).trans_eq (by ring)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)
      ≤ (ArithmeticFunction.sigma 1 n : ℝ) := div_le_self (by positivity) hn1
    _ ≤ (n : ℝ) ^ 2 := hsig

private lemma exp_pow_eq_cexp_mul (n : ℕ) (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * z) ^ n =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma summableLocallyUniformlyOn_iteratedDerivWithin_logEta_full (k : ℕ) :
    SummableLocallyUniformlyOn
      (fun n : ℕ ↦ iteratedDerivWithin k
        (fun z : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ n)
        {z : ℂ | 0 < z.im})
      {z : ℂ | 0 < z.im} := by
  have hS := summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp k 2 (p := 1)
    zero_lt_one logEtaCoeff_isBigO
  refine SummableLocallyUniformlyOn_congr (fun n z hz ↦ ?_) hS
  have hcd : ContDiffWithinAt ℂ k
      (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w / (1 : ℝ)) ^ n)
      {w : ℂ | 0 < w.im} z := by fun_prop
  have h1 := (iteratedDerivWithin_const_mul (c := logEtaCoeff n) hz
    isOpen_upperHalfPlane.uniqueDiffOn hcd).symm
  simpa only [Pi.smul_apply, smul_eq_mul, ofReal_one] using h1

private lemma logEtaTerm_eq (n : ℕ) (z : ℂ) :
    ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) =
    logEtaCoeff (n + 1) * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ (n + 1) := by
  simp only [logEtaCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    div_one, exp_pow_eq_cexp_mul]

private lemma summable_logEta_full {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ n := by
  simpa [iteratedDerivWithin_zero] using
    (summableLocallyUniformlyOn_iteratedDerivWithin_logEta_full 0).summable hz

private lemma summable_logEta_series {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
  refine ((summable_nat_add_iff 1).2 (summable_logEta_full hz)).congr fun n ↦ ?_
  exact (logEtaTerm_eq n z).symm

private lemma tsum_logEta_eq_full {z : ℂ} (hz : 0 < z.im) :
    (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) =
    ∑' n : ℕ, logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ n := by
  have hfull := (summable_logEta_full hz).sum_add_tsum_nat_add 1
  have h0 : ∑ i ∈ Finset.range 1,
      logEtaCoeff i * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ i = 0 := by
    simp [logEtaCoeff]
  rw [h0, zero_add] at hfull
  rw [← hfull]
  exact tsum_congr fun n ↦ logEtaTerm_eq n z

private lemma iteratedDeriv_logEta_series_term (k n : ℕ) (z : ℂ) :
    iteratedDeriv k
      (fun w : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * w / 1) ^ n) z =
    logEtaCoeff n * (2 * Real.pi * Complex.I * (n : ℂ)) ^ k *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  have hfun : (fun w : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * w / 1) ^ n) =
      fun w : ℂ ↦ logEtaCoeff n * Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * w) := by
    ext w
    rw [div_one, exp_pow_eq_cexp_mul]
  rw [hfun, iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_cexp_const_mul]
  ring

private lemma iteratedDerivWithin_tsum_logEta_full (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    iteratedDerivWithin k
      (fun w : ℂ ↦ ∑' n : ℕ,
        logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * w / 1) ^ n)
      {w : ℂ | 0 < w.im} z =
    ∑' n : ℕ, logEtaCoeff n * (2 * Real.pi * Complex.I * (n : ℂ)) ^ k *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  rw [iteratedDerivWithin_tsum k isOpen_upperHalfPlane hz
    (fun w hw ↦ summable_logEta_full hw)
    (fun m _ _ ↦ summableLocallyUniformlyOn_iteratedDerivWithin_logEta_full m)]
  · refine tsum_congr fun n ↦ ?_
    rw [iteratedDerivWithin_of_isOpen isOpen_upperHalfPlane hz,
      iteratedDeriv_logEta_series_term]
  · intro n m r _ hr
    apply DifferentiableOn.differentiableAt _ (isOpen_upperHalfPlane.mem_nhds hr)
    refine DifferentiableOn.congr (f := iteratedDeriv m
      (fun w : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * w / 1) ^ n)) ?_
      (iteratedDerivWithin_of_isOpen isOpen_upperHalfPlane)
    intro w _
    exact ((by fun_prop : Differentiable ℂ
      (fun w : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * w / 1) ^ n)).contDiff
      (n := ⊤).differentiable_iteratedDeriv m (by simp) w).differentiableWithinAt

/-- `logEta` is complex differentiable on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_logEta : DifferentiableOn ℂ logEta {z : ℂ | 0 < z.im} := by
  have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ Real.pi * Complex.I * z / 12)
      {z : ℂ | 0 < z.im} := by fun_prop
  have hser : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' n : ℕ,
        logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ n)
      {z : ℂ | 0 < z.im} := by
    have h0 := (summableLocallyUniformlyOn_iteratedDerivWithin_logEta_full 0).differentiableOn
      isOpen_upperHalfPlane fun n r _ ↦ by
        simpa [iteratedDerivWithin_zero] using (by fun_prop : DifferentiableAt ℂ
          (fun z : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ n) r)
    exact h0.congr fun z _ ↦ by simp [iteratedDerivWithin_zero]
  refine (hlin.sub hser).congr ?_
  intro z hz
  simp only [logEta, Pi.sub_apply, tsum_logEta_eq_full hz]

/-- `logEta` is complex analytic on neighborhoods of points in `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_logEta : AnalyticOnNhd ℂ logEta {z : ℂ | 0 < z.im} :=
  differentiableOn_logEta.analyticOnNhd isOpen_upperHalfPlane

private lemma summable_iteratedDeriv_logEta_full (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      logEtaCoeff n * (2 * Real.pi * Complex.I * (n : ℂ)) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  have hS := (summableLocallyUniformlyOn_iteratedDerivWithin_logEta_full k).summable hz
  refine hS.congr fun n ↦ ?_
  rw [iteratedDerivWithin_of_isOpen isOpen_upperHalfPlane hz, iteratedDeriv_logEta_series_term]

private lemma summable_iteratedDeriv_logEta_series (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
  refine ((summable_nat_add_iff 1).2 (summable_iteratedDeriv_logEta_full k hz)).congr fun n ↦ ?_
  simp [logEtaCoeff]

private lemma iteratedDeriv_logEta_eq (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    iteratedDeriv k logEta z =
      (if k = 0 then Real.pi * Complex.I * z / 12
        else if k = 1 then Real.pi * Complex.I / 12 else 0) -
      ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
  have hmem := isOpen_upperHalfPlane.mem_nhds hz
  let f1 : ℂ → ℂ := fun w ↦ Real.pi * Complex.I * w / 12
  let f2 : ℂ → ℂ := fun w ↦ ∑' n : ℕ,
    logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * w / 1) ^ n
  have heq : logEta =ᶠ[𝓝 z] (f1 - f2) := by
    filter_upwards [hmem] with w hw
    simp only [logEta, f1, f2, Pi.sub_apply, tsum_logEta_eq_full hw]
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  have hlin : DifferentiableOn ℂ f1 {w : ℂ | 0 < w.im} := by fun_prop
  have hser : DifferentiableOn ℂ f2 {w : ℂ | 0 < w.im} := by
    have h0 := (summableLocallyUniformlyOn_iteratedDerivWithin_logEta_full 0).differentiableOn
      isOpen_upperHalfPlane fun n r _ ↦ by
        simpa [iteratedDerivWithin_zero] using (by fun_prop : DifferentiableAt ℂ
          (fun z : ℂ ↦ logEtaCoeff n * Complex.exp (2 * Real.pi * Complex.I * z / 1) ^ n) r)
    exact h0.congr fun w _ ↦ by simp [f2, iteratedDerivWithin_zero]
  have hcd1 : ContDiffAt ℂ k f1 z := (hlin.contDiffOn isOpen_upperHalfPlane).contDiffAt hmem
  have hcd2 : ContDiffAt ℂ k f2 z := (hser.contDiffOn isOpen_upperHalfPlane).contDiffAt hmem
  rw [iteratedDeriv_sub hcd1 hcd2]
  congr 1
  · rcases k with _ | _ | k
    · simp [f1]
    · rw [iteratedDeriv_one]
      have hd : HasDerivAt f1 (Real.pi * Complex.I / 12) z := by
        simpa [f1, mul_div_right_comm] using
          (hasDerivAt_id z).const_mul (Real.pi * Complex.I / 12)
      simp [hd.deriv]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_eq_right, ↓reduceIte]
      have hd1 : deriv f1 = fun _ : ℂ ↦ Real.pi * Complex.I / 12 := by
        ext w
        have hdw : HasDerivAt f1 (Real.pi * Complex.I / 12) w := by
          simpa [f1, mul_div_right_comm] using
            (hasDerivAt_id w).const_mul (Real.pi * Complex.I / 12)
        exact hdw.deriv
      rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]
      simp
  · rw [← iteratedDerivWithin_of_isOpen isOpen_upperHalfPlane hz,
      iteratedDerivWithin_tsum_logEta_full k hz]
    have hsum := (summable_iteratedDeriv_logEta_full k hz).sum_add_tsum_nat_add 1
    have h0 : ∑ i ∈ Finset.range 1,
        logEtaCoeff i * (2 * Real.pi * Complex.I * (i : ℂ)) ^ k *
          Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * z) = 0 := by
      simp [logEtaCoeff]
    rw [h0, zero_add] at hsum
    rw [← hsum]
    refine tsum_congr fun n ↦ ?_
    simp [logEtaCoeff]

/-- The complex derivative of `logEta` on `{z : ℂ | 0 < z.im}` equals the logarithmic derivative
of Dedekind's eta function `ModularForm.eta`. -/
theorem deriv_logEta_eq_logDeriv_eta {z : ℂ} (hz : 0 < z.im) :
    deriv logEta z = logDeriv ModularForm.eta z := by
  rw [← iteratedDeriv_one, iteratedDeriv_logEta_eq 1 hz]
  simp only [one_ne_zero, ↓reduceIte, pow_one]
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hlog := ModularForm.logDeriv_eta_eq_E2 τ
  have hE2 := EisensteinSeries.E2_eq_tsum_cexp τ
  change _ = logDeriv ModularForm.eta (τ : ℂ)
  rw [hlog, hE2, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
    (ArithmeticFunction.sigma 1 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ n)]
  change _ = (Real.pi * Complex.I / 12) * (1 - 24 * ∑' n : ℕ,
    (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1))
  have htsum :
      (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) =
      (2 * Real.pi * Complex.I) * ∑' n : ℕ,
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    rw [exp_pow_eq_cexp_mul]
    field_simp [hn]
  rw [htsum]
  ring

private lemma tendsto_logEta_series_mul_I_atTop :
    Tendsto (fun y : ℝ ↦ ∑' n : ℕ,
      ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))))
      atTop (𝓝 0) := by
  have hm : Summable fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi) ^ (n + 1) := by
    have hr : ‖Real.exp (-Real.pi)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    refine ((summable_nat_add_iff 1).2
      (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hr)).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  let C : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi) ^ (n + 1)
  refine tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero' (g := fun y : ℝ ↦ Real.exp (-Real.pi * y) * C)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < (Complex.I * (y : ℂ)).im := by simp; linarith
    refine (norm_tsum_le_tsum_norm (summable_logEta_series hy0).norm).trans ?_
    change _ ≤ Real.exp (-Real.pi * y) *
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi) ^ (n + 1)
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_logEta_series hy0).norm
      (hm.mul_left (Real.exp (-Real.pi * y)))
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))).re =
        -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y := by
      have : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)) =
          ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))
            = 2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
          _ = ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
      rw [this, ofReal_re]
    rw [hre]
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
      exact (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)).trans h1
    have hexp : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) ≤
        Real.exp (-Real.pi * y) * Real.exp (-Real.pi) ^ (n + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hprod : 0 ≤ (((n + 1 : ℕ) : ℝ) * y - y) + (((n + 1 : ℕ) : ℝ) * y - ((n + 1 : ℕ) : ℝ)) :=
        add_nonneg (by nlinarith) (by nlinarith)
      nlinarith [Real.pi_pos]
    calc ((ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-Real.pi * y) * Real.exp (-Real.pi) ^ (n + 1)) := by
          gcongr
      _ = Real.exp (-Real.pi * y) * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi) ^ (n + 1)) := by
          ring
  · have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-Real.pi * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos) tendsto_id)
    simpa using hexp0.mul_const C

/-- Exponentiation of `logEta z` recovers `ModularForm.eta z` throughout the upper half-plane. -/
theorem cexp_logEta {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (logEta z) = ModularForm.eta z := by
  have hdiff_exp : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (logEta w))
      {w : ℂ | 0 < w.im} := differentiableOn_logEta.cexp
  have hdiff_eta : DifferentiableOn ℂ ModularForm.eta {w : ℂ | 0 < w.im} :=
    fun _ hw ↦ (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).differentiableWithinAt
  have hlogeq : EqOn (logDeriv (fun w : ℂ ↦ Complex.exp (logEta w)))
      (logDeriv ModularForm.eta) {w : ℂ | 0 < w.im} := by
    intro w hw
    have hd : DifferentiableAt ℂ logEta w :=
      differentiableOn_logEta.differentiableAt (isOpen_upperHalfPlane.mem_nhds hw)
    rw [show (fun u : ℂ ↦ Complex.exp (logEta u)) = Complex.exp ∘ logEta from rfl,
      logDeriv_comp (Complex.differentiableAt_exp) hd, logDeriv_exp, Pi.one_apply, one_mul,
      deriv_logEta_eq_logDeriv_eta hw]
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hdiff_exp hdiff_eta isOpen_upperHalfPlane
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun _ hw ↦ ModularForm.eta_ne_zero hw)
    (fun _ _ ↦ Complex.exp_ne_zero _)).1 hlogeq
  suffices hc1 : c = 1 by
    simpa [hc1] using hc hz
  have hneg0 : Tendsto (fun y : ℝ ↦ -∑' n : ℕ,
      ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))))
      atTop (𝓝 0) := by
    simpa using tendsto_logEta_series_mul_I_atTop.neg
  have hlim_lhs : Tendsto (fun y : ℝ ↦
      Complex.exp (-∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hneg0
  have hq0 : Tendsto (fun y : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ)))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hnorm : (fun y : ℝ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ)))‖) =
        fun y : ℝ ↦ Real.exp (-2 * Real.pi * y) := by
      ext y
      rw [Complex.norm_exp]
      congr 1
      have : 2 * Real.pi * Complex.I * (Complex.I * (y : ℂ)) =
          ((-2 * Real.pi * y : ℝ) : ℂ) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))
            = 2 * (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
          _ = ((-2 * Real.pi * y : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      rw [this, ofReal_re]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id)
  have hlim_rhs : Tendsto (fun y : ℝ ↦
      c * ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ))) ^ (n + 1)))
      atTop (𝓝 c) := by
    have htprod := TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℝ ↦ (1 : ℂ)) hq0
      (by simpa using hq0)
    simpa using htprod.const_mul c
  have hev : (fun y : ℝ ↦
      Complex.exp (-∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) *
            (Complex.I * (y : ℂ))))) =ᶠ[atTop]
      fun y : ℝ ↦ c * ∏' n : ℕ,
        (1 - Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ))) ^ (n + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
    have hcy := hc hy_im
    simp only [Pi.smul_apply, smul_eq_mul] at hcy
    rw [logEta_def, sub_eq_add_neg, Complex.exp_add,
      TauCeti.ModularForm.eta_eq_exp_mul_tprod,
      show 2 * Real.pi * Complex.I * (Complex.I * (y : ℂ)) / 24 =
        Real.pi * Complex.I * (Complex.I * (y : ℂ)) / 12 by ring] at hcy
    have hcy' : Complex.exp (Real.pi * Complex.I * (Complex.I * (y : ℂ)) / 12) *
        Complex.exp (-∑' n : ℕ,
          ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)))) =
      Complex.exp (Real.pi * Complex.I * (Complex.I * (y : ℂ)) / 12) *
        (c * ∏' n : ℕ,
          (1 - Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ))) ^ (n + 1))) := by
      linear_combination hcy
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hcy'
  exact (tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs).symm

private lemma im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have h := (⟨z, hz⟩ : UpperHalfPlane).im_inv_neg_coe_pos
  simpa [neg_div, one_div] using h

private lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.im) :
    -Complex.I * z ∈ Complex.slitPlane :=
  Or.inl (by simpa using hz)

/-- Modular inversion formula for `logEta` on the upper half-plane:
$\log \eta(-1/z) = \log \eta(z) + \frac{1}{2} \log(-i z)$ for $\mathrm{Im}(z) > 0$. -/
theorem logEta_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    logEta (-1 / z) = logEta z + (1 / 2 : ℂ) * Complex.log (-Complex.I * z) := by
  let F : ℂ → ℂ := fun w ↦
    logEta (-1 / w) - (logEta w + (1 / 2 : ℂ) * Complex.log (-Complex.I * w))
  have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_upperHalfPlane
  have hU_conn : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hinv_diff : DifferentiableOn ℂ (fun w : ℂ ↦ -1 / w) {w : ℂ | 0 < w.im} :=
    DifferentiableOn.div (differentiableOn_const _) differentiableOn_id
      fun w (hw : 0 < w.im) ↦ by intro h0; simp [h0] at hw
  have hcomp_diff : DifferentiableOn ℂ (fun w : ℂ ↦ logEta (-1 / w)) {w : ℂ | 0 < w.im} :=
    differentiableOn_logEta.comp hinv_diff fun _ hw ↦ im_neg_one_div_pos hw
  have hlog_diff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.log (-Complex.I * w))
      {w : ℂ | 0 < w.im} := by
    intro w hw
    exact ((Complex.hasDerivAt_log (neg_I_mul_mem_slitPlane hw)).comp w
      ((hasDerivAt_id w).const_mul (-Complex.I))).differentiableAt.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} :=
    hcomp_diff.sub (differentiableOn_logEta.add (hlog_diff.const_mul _))
  have hF_deriv : EqOn (deriv F) 0 {w : ℂ | 0 < w.im} := by
    intro w hw
    have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
    have hd_eta_sq : HasDerivAt (fun u : ℂ ↦ ModularForm.eta u ^ 2)
        (2 * ModularForm.eta w ^ 1 * deriv ModularForm.eta w) w :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).hasDerivAt.pow 2
    have hd_inv : HasDerivAt (fun u : ℂ ↦ -1 / u) (w ^ 2)⁻¹ w := by
      convert ((hasDerivAt_inv hw0).const_mul (-1 : ℂ)) using 1 <;> field_simp [hw0]
    have hd_comp_sq : HasDerivAt (fun u : ℂ ↦ ModularForm.eta (-1 / u) ^ 2)
        ((2 * ModularForm.eta (-1 / w) ^ 1 * deriv ModularForm.eta (-1 / w)) * (w ^ 2)⁻¹) w :=
      ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (im_neg_one_div_pos hw)).hasDerivAt.pow 2).comp w hd_inv
    have hd_rhs_sq : HasDerivAt (fun u : ℂ ↦ -Complex.I * u * ModularForm.eta u ^ 2)
        (-Complex.I * ModularForm.eta w ^ 2 +
          (-Complex.I * w) * (2 * ModularForm.eta w ^ 1 * deriv ModularForm.eta w)) w := by
      have hd_lin : HasDerivAt (fun u : ℂ ↦ -Complex.I * u) (-Complex.I) w := by
        simpa using (hasDerivAt_id w).const_mul (-Complex.I)
      exact hd_lin.mul hd_eta_sq
    have heq_sq : (fun u : ℂ ↦ ModularForm.eta (-1 / u) ^ 2) =ᶠ[𝓝 w]
        (fun u : ℂ ↦ -Complex.I * u * ModularForm.eta u ^ 2) := by
      filter_upwards [hU_open.mem_nhds hw] with u hu
      exact TauCeti.ModularForm.eta_neg_one_div_sq hu
    have hderiv_sq := (hd_comp_sq.congr_of_eventuallyEq heq_sq.symm).unique hd_rhs_sq
    have heta_w : ModularForm.eta w ≠ 0 := ModularForm.eta_ne_zero hw
    have heta_inv : ModularForm.eta (-1 / w) ≠ 0 :=
      ModularForm.eta_ne_zero (im_neg_one_div_pos hw)
    have hsq_val := TauCeti.ModularForm.eta_neg_one_div_sq hw
    have hlog_rel : logDeriv ModularForm.eta (-1 / w) * (w ^ 2)⁻¹ =
        (1 / 2 : ℂ) * w⁻¹ + logDeriv ModularForm.eta w := by
      rw [logDeriv_apply, logDeriv_apply]
      have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
      apply mul_left_cancel₀ (mul_ne_zero h2ne (pow_ne_zero 2 heta_inv))
      calc 2 * ModularForm.eta (-1 / w) ^ 2 *
            (deriv ModularForm.eta (-1 / w) / ModularForm.eta (-1 / w) * (w ^ 2)⁻¹)
          = (2 * ModularForm.eta (-1 / w) ^ 1 * deriv ModularForm.eta (-1 / w)) * (w ^ 2)⁻¹ := by
            field_simp [heta_inv]
        _ = -Complex.I * ModularForm.eta w ^ 2 +
            (-Complex.I * w) * (2 * ModularForm.eta w ^ 1 * deriv ModularForm.eta w) := hderiv_sq
        _ = 2 * (-Complex.I * w * ModularForm.eta w ^ 2) *
            ((1 / 2 : ℂ) * w⁻¹ + deriv ModularForm.eta w / ModularForm.eta w) := by
            field_simp [hw0, heta_w]; ring
        _ = 2 * ModularForm.eta (-1 / w) ^ 2 *
            ((1 / 2 : ℂ) * w⁻¹ + deriv ModularForm.eta w / ModularForm.eta w) := by
            rw [hsq_val]
    have hd1 : HasDerivAt (fun u : ℂ ↦ logEta (-1 / u))
        (deriv logEta (-1 / w) * (w ^ 2)⁻¹) w :=
      (differentiableOn_logEta.differentiableAt
        (hU_open.mem_nhds (im_neg_one_div_pos hw))).hasDerivAt.comp w hd_inv
    have hd2 : HasDerivAt logEta (logDeriv ModularForm.eta w) w := by
      rw [← deriv_logEta_eq_logDeriv_eta hw]
      exact (differentiableOn_logEta.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hd3 : HasDerivAt (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.log (-Complex.I * u))
        ((1 / 2 : ℂ) * w⁻¹) w := by
      have hlogw : HasDerivAt (fun u : ℂ ↦ Complex.log (-Complex.I * u))
          ((-Complex.I * w)⁻¹ * (-Complex.I * 1)) w :=
        (Complex.hasDerivAt_log (neg_I_mul_mem_slitPlane hw)).comp w
          ((hasDerivAt_id w).const_mul (-Complex.I))
      have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
      have hval : (1 / 2 : ℂ) * ((-Complex.I * w)⁻¹ * (-Complex.I * 1)) = (1 / 2 : ℂ) * w⁻¹ := by
        field_simp [hI, hw0]
      simpa only [hval] using hlogw.const_mul (1 / 2 : ℂ)
    have hdF : HasDerivAt F 0 w := by
      convert hd1.sub (hd2.add hd3) using 1
      rw [deriv_logEta_eq_logDeriv_eta (im_neg_one_div_pos hw), hlog_rel]
      ring
    exact hdF.deriv
  obtain ⟨c, hc⟩ := hU_open.exists_is_const_of_deriv_eq_zero hU_conn hF_diff hF_deriv
  have hI_mem : Complex.I ∈ {w : ℂ | 0 < w.im} := by simp
  have hFI : F Complex.I = 0 := by
    have h1 : (-1 : ℂ) / Complex.I = Complex.I := by
      rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]
    simp [F, h1]
  have hc0 : c = 0 := (hc Complex.I hI_mem).symm.trans hFI
  exact sub_eq_zero.mp ((hc z hz).trans hc0)

/-- Tyler's moment function
$\mu_m(z) = -\frac{z^{m+1}}{2\pi i} \left(\frac{d}{dz}\right)^m \log \eta(z)$. -/
noncomputable def mu (m : ℕ) (z : ℂ) : ℂ :=
  -(z ^ (m + 1) / (2 * Real.pi * Complex.I)) * iteratedDeriv m logEta z

/-- Unfolding lemma for `mu`. -/
theorem mu_def (m : ℕ) (z : ℂ) :
    mu m z = -(z ^ (m + 1) / (2 * Real.pi * Complex.I)) * iteratedDeriv m logEta z := by
  rfl

private lemma differentiableOn_iteratedDeriv_logEta (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m logEta) {z : ℂ | 0 < z.im} := by
  have hcd : ContDiffOn ℂ ⊤ logEta {z : ℂ | 0 < z.im} :=
    differentiableOn_logEta.contDiffOn isOpen_upperHalfPlane
  exact (hcd.differentiableOn_iteratedDerivWithin (by simp)
    isOpen_upperHalfPlane.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen isOpen_upperHalfPlane).symm

/-- Each moment function `mu m` is complex differentiable on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_mu (m : ℕ) : DifferentiableOn ℂ (mu m) {z : ℂ | 0 < z.im} :=
  (DifferentiableOn.neg ((differentiableOn_id.pow (m + 1)).div_const _)).mul
    (differentiableOn_iteratedDeriv_logEta m)

/-- Differential recurrence $\mu_{m+1}(z) = z \mu_m'(z) - (m + 1) \mu_m(z)$ on the upper
half-plane. -/
theorem mu_succ_eq {z : ℂ} (hz : 0 < z.im) (m : ℕ) :
    mu (m + 1) z = z * deriv (mu m) z - ((m + 1 : ℕ) : ℂ) * mu m z := by
  have hd_it : HasDerivAt (iteratedDeriv m logEta) (iteratedDeriv (m + 1) logEta z) z := by
    rw [iteratedDeriv_succ]
    exact ((differentiableOn_iteratedDeriv_logEta m).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hz)).hasDerivAt
  have hd_pow : HasDerivAt (fun w : ℂ ↦ -(w ^ (m + 1) / (2 * Real.pi * Complex.I)))
      (-(((m + 1 : ℕ) : ℂ) * z ^ m / (2 * Real.pi * Complex.I))) z := by
    have hp := HasDerivAt.neg ((hasDerivAt_pow (m + 1) z).div_const (2 * Real.pi * Complex.I))
    rw [Nat.add_sub_cancel] at hp
    exact hp
  have hd_mu : HasDerivAt (mu m)
      (-(((m + 1 : ℕ) : ℂ) * z ^ m / (2 * Real.pi * Complex.I)) * iteratedDeriv m logEta z +
        -(z ^ (m + 1) / (2 * Real.pi * Complex.I)) * iteratedDeriv (m + 1) logEta z) z :=
    hd_pow.mul hd_it
  rw [hd_mu.deriv, mu_def, mu_def]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [hpi]
  ring

/-! ### 2. $q$-series expansions of $\mu_m(z)$ and $\mu_m'(z)$ -/

private lemma summable_mu_qExpansion_series (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      z ^ (m + 1) * (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ ((m : ℤ) - 1) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
  have hS := (summable_iteratedDeriv_logEta_series m hz).mul_left
    (z ^ (m + 1) / (2 * Real.pi * Complex.I))
  refine hS.congr fun n ↦ ?_
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hw : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero hpi hn
  rw [zpow_sub₀ hw, zpow_natCast, zpow_one]
  field_simp [hn, hpi]

/-- Fourier ($q$-series) expansion of $\mu_m(z)$ on the upper half-plane. -/
theorem mu_qExpansion (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    mu m z =
      (∑' n : ℕ, z ^ (m + 1) * (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ ((m : ℤ) - 1) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) -
      (if m ≤ 1 then z ^ 2 / 24 else 0) := by
  rw [mu_def, iteratedDeriv_logEta_eq m hz]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hlin : -(z ^ (m + 1) / (2 * Real.pi * Complex.I)) *
      (if m = 0 then Real.pi * Complex.I * z / 12
        else if m = 1 then Real.pi * Complex.I / 12 else 0) =
      -(if m ≤ 1 then z ^ 2 / 24 else 0) := by
    have hI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    rcases m with _ | _ | m
    · simp only [↓reduceIte, zero_le, zero_add, pow_one]
      field_simp [hI]; ring
    · have h10 : (1 : ℕ) ≠ 0 := one_ne_zero
      simp only [h10, ↓reduceIte, le_refl]
      field_simp [hI]; ring
    · have hnot : ¬ (m + 1 + 1 ≤ 1) := by omega
      simp [hnot]
  have hser : (z ^ (m + 1) / (2 * Real.pi * Complex.I)) *
      (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ m *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) =
      ∑' n : ℕ, z ^ (m + 1) * (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ ((m : ℤ) - 1) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hw : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero hpi hn
    rw [zpow_sub₀ hw, zpow_natCast, zpow_one]
    field_simp [hn, hpi]
  have halg : -(z ^ (m + 1) / (2 * Real.pi * Complex.I)) *
      ((if m = 0 then Real.pi * Complex.I * z / 12
        else if m = 1 then Real.pi * Complex.I / 12 else 0) -
      ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ m *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) =
      (z ^ (m + 1) / (2 * Real.pi * Complex.I)) *
        (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) +
      (-(z ^ (m + 1) / (2 * Real.pi * Complex.I)) *
        (if m = 0 then Real.pi * Complex.I * z / 12
          else if m = 1 then Real.pi * Complex.I / 12 else 0)) := by ring
  rw [halg, hser, hlin, ← sub_eq_add_neg]

/-- Fourier ($q$-series) expansion of the complex derivative $\mu_m'(z)$ on the upper
half-plane. -/
theorem deriv_mu_qExpansion (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    deriv (mu m) z =
      (∑' n : ℕ, ((2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) ^ (m + 1) +
          ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) ^ m) *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) -
      (if m ≤ 1 then z / 12 else 0) := by
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  have hrec := mu_succ_eq hz m
  have hderiv : deriv (mu m) z = (mu (m + 1) z + ((m + 1 : ℕ) : ℂ) * mu m z) / z := by
    field_simp [hz0]
    linear_combination -hrec
  rw [hderiv, mu_qExpansion (m + 1) hz, mu_qExpansion m hz]
  have hS1 := summable_mu_qExpansion_series (m + 1) hz
  have hS2 := (summable_mu_qExpansion_series m hz).mul_left ((m + 1 : ℕ) : ℂ)
  have hsum_comb :
      ((∑' n : ℕ, z ^ (m + 2) *
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - 1) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) +
        ((m + 1 : ℕ) : ℂ) * (∑' n : ℕ, z ^ (m + 1) *
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ ((m : ℤ) - 1) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z))) / z =
      ∑' n : ℕ, ((2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) ^ (m + 1) +
          ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) ^ m) *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
    rw [← tsum_mul_left, ← hS1.tsum_add hS2, div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    have hw : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero hpi hn
    have hexp1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hexp1, zpow_natCast, zpow_sub₀ hw, zpow_natCast, zpow_one]
    field_simp [hz0, hw]
    ring
  have hpoly_comb :
      ((if m + 1 ≤ 1 then z ^ 2 / 24 else 0) +
        ((m + 1 : ℕ) : ℂ) * (if m ≤ 1 then z ^ 2 / 24 else 0)) / z =
      if m ≤ 1 then z / 12 else 0 := by
    rcases m with _ | _ | m
    · simp only [zero_add, le_refl, ↓reduceIte, zero_le, Nat.cast_one, one_mul]
      field_simp [hz0]; ring
    · have h2 : ¬ ((2 : ℕ) ≤ 1) := by omega
      simp only [Nat.reduceAdd, h2, ↓reduceIte, le_refl, zero_add, Nat.cast_ofNat]
      field_simp [hz0]; ring
    · have h1 : ¬ (m + 1 + 1 ≤ 1) := by omega
      have h2 : ¬ (m + 1 + 1 + 1 ≤ 1) := by omega
      simp [h1, h2]
  calc (((∑' n : ℕ, z ^ (m + 2) *
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - 1) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) -
          (if m + 1 ≤ 1 then z ^ 2 / 24 else 0)) +
        ((m + 1 : ℕ) : ℂ) * ((∑' n : ℕ, z ^ (m + 1) *
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ ((m : ℤ) - 1) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) -
          (if m ≤ 1 then z ^ 2 / 24 else 0))) / z
      = (((∑' n : ℕ, z ^ (m + 2) *
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - 1) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) +
          ((m + 1 : ℕ) : ℂ) * (∑' n : ℕ, z ^ (m + 1) *
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ ((m : ℤ) - 1) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z))) / z) -
        (((if m + 1 ≤ 1 then z ^ 2 / 24 else 0) +
          ((m + 1 : ℕ) : ℂ) * (if m ≤ 1 then z ^ 2 / 24 else 0)) / z) := by ring
    _ = _ := by rw [hsum_comb, hpoly_comb]

/-! ### 3. Tyler polynomials and modular-inversion expansions -/

/-- Tyler's polynomial sequence $P_m \in \mathbb{C}[X]$ for $m \ge 1$ (with `tylerPoly 0 = 0` and
`tylerPoly 1 = 1`), satisfying $P_{m+2}(X) = (X - (m + 2)) P_{m+1}(X) - X P_{m+1}'(X)$. -/
noncomputable def tylerPoly : ℕ → Polynomial ℂ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      (Polynomial.X - Polynomial.C ((m + 2 : ℕ) : ℂ)) * tylerPoly (m + 1) -
        Polynomial.X * Polynomial.derivative (tylerPoly (m + 1))

/-- Tyler's rational function $P_m(s)$, equal to $s^{-1}$ for $m = 0$ and $(P_m)(s)$ for
$m \ge 1$. -/
noncomputable def tylerP (m : ℕ) (s : ℂ) : ℂ :=
  if m = 0 then s⁻¹ else (tylerPoly m).eval s

/-- Tyler's auxiliary function $Q_m(r)$, equal to $r + 1$ for $m = 0$ and
$r^2 (P_m(r) - P_m'(r))$ for $m \ge 1$. -/
noncomputable def tylerQ (m : ℕ) (r : ℂ) : ℂ :=
  if m = 0 then r + 1
  else r ^ 2 * ((tylerPoly m).eval r - (Polynomial.derivative (tylerPoly m)).eval r)

/-- Evaluation of `tylerP` at $m = 0$. -/
@[simp, grind =]
theorem tylerP_zero (s : ℂ) : tylerP 0 s = s⁻¹ := by
  rfl

/-- Unfolding lemma for `tylerP`. -/
theorem tylerP_def (m : ℕ) (s : ℂ) :
    tylerP m s = if m = 0 then s⁻¹ else (tylerPoly m).eval s := by
  rfl

/-- Unfolding lemma for `tylerQ`. -/
theorem tylerQ_def (m : ℕ) (r : ℂ) :
    tylerQ m r =
      if m = 0 then r + 1
      else r ^ 2 * ((tylerPoly m).eval r - (Polynomial.derivative (tylerPoly m)).eval r) := by
  rfl

/-- Recurrence $P_{m+1}(s) = (s - (m + 1)) P_m(s) - s P_m'(s)$ for all $m \ge 0$ and $s \ne 0$. -/
theorem tylerP_succ (m : ℕ) {s : ℂ} (hs : s ≠ 0) :
    tylerP (m + 1) s =
      (s - ((m + 1 : ℕ) : ℂ)) * tylerP m s - s * deriv (tylerP m) s := by
  rcases m with _ | m
  · simp only [tylerP, Nat.zero_add, one_ne_zero, ↓reduceIte, tylerPoly, Polynomial.eval_one,
      Nat.cast_one]
    have hd : deriv (fun w : ℂ ↦ w⁻¹) s = -(s ^ 2)⁻¹ := (hasDerivAt_inv hs).deriv
    change (1 : ℂ) = (s - 1) * s⁻¹ - s * deriv (fun w : ℂ ↦ w⁻¹) s
    rw [hd]
    field_simp [hs]
    ring
  · have hm2 : m + 2 ≠ 0 := by omega
    have hev : tylerP (m + 1) = fun w : ℂ ↦ (tylerPoly (m + 1)).eval w := by
      ext w; simp [tylerP]
    rw [hev]
    simp only [tylerP, hm2, ↓reduceIte, tylerPoly, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.deriv]

/-- Explicit formula $P_1(s) = 1$. -/
@[simp, grind =]
theorem tylerP_one (s : ℂ) : tylerP 1 s = 1 := by
  simp [tylerP, tylerPoly]

/-- Explicit formula $P_2(s) = s - 2$. -/
theorem tylerP_two (s : ℂ) : tylerP 2 s = s - 2 := by
  simp [tylerP, tylerPoly]

/-- Explicit formula $P_3(s) = s^2 - 6 s + 6$. -/
theorem tylerP_three (s : ℂ) : tylerP 3 s = s ^ 2 - 6 * s + 6 := by
  simp [tylerP, tylerPoly]
  ring

/-- Explicit formula $P_4(s) = s^3 - 12 s^2 + 36 s - 24$. -/
theorem tylerP_four (s : ℂ) : tylerP 4 s = s ^ 3 - 12 * s ^ 2 + 36 * s - 24 := by
  simp [tylerP, tylerPoly]
  ring

private lemma tylerPoly_monic_and_deg :
    ∀ k : ℕ, (tylerPoly (k + 1)).Monic ∧ (tylerPoly (k + 1)).natDegree = k
  | 0 => ⟨by simp [tylerPoly], by simp [tylerPoly]⟩
  | k + 1 => by
      obtain ⟨hmon, hdeg⟩ := tylerPoly_monic_and_deg k
      have hlin : (Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℂ)).Monic :=
        Polynomial.monic_X_sub_C _
      have hprod : ((Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℂ)) * tylerPoly (k + 1)).Monic :=
        hlin.mul hmon
      have hprod_deg :
          ((Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℂ)) * tylerPoly (k + 1)).natDegree =
            k + 1 := by
        rw [hlin.natDegree_mul hmon, Polynomial.natDegree_X_sub_C, hdeg, add_comm]
      have hlt_deg : (Polynomial.X * Polynomial.derivative (tylerPoly (k + 1))).degree <
          ((Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℂ)) * tylerPoly (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hprod.ne_zero, hprod_deg]
        calc (Polynomial.X * Polynomial.derivative (tylerPoly (k + 1))).degree
            ≤ Polynomial.X.degree + (Polynomial.derivative (tylerPoly (k + 1))).degree :=
              Polynomial.degree_mul_le _ _
          _ < 1 + (tylerPoly (k + 1)).degree := by
              rw [Polynomial.degree_X]
              exact WithBot.add_lt_add_left (by simp)
                (Polynomial.degree_derivative_lt hmon.ne_zero)
          _ = ((k + 1 : ℕ) : WithBot ℕ) := by
              rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg, add_comm]
              rfl
      have hlt_nat : (Polynomial.X * Polynomial.derivative (tylerPoly (k + 1))).natDegree <
          ((Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℂ)) * tylerPoly (k + 1)).natDegree := by
        by_cases hx0 : Polynomial.X * Polynomial.derivative (tylerPoly (k + 1)) = 0
        · rw [hx0, Polynomial.natDegree_zero, hprod_deg]
          omega
        · exact Polynomial.natDegree_lt_natDegree hx0 hlt_deg
      refine ⟨by simpa only [tylerPoly] using hprod.sub_of_left hlt_deg, ?_⟩
      change ((Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℂ)) * tylerPoly (k + 1) -
        Polynomial.X * Polynomial.derivative (tylerPoly (k + 1))).natDegree = k + 1
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_nat, hprod_deg]

/-- For every $m \ge 1$, the polynomial `tylerPoly m` has degree $m - 1$. -/
theorem natDegree_tylerPoly {m : ℕ} (hm : 1 ≤ m) :
    (tylerPoly m).natDegree = m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k, Nat.add_sub_cancel]
  exact (tylerPoly_monic_and_deg k).2

private lemma tylerQ_rel (m : ℕ) {r : ℂ} (hr : r ≠ 0) :
    tylerQ m r - ((m + 1 : ℕ) : ℂ) * r * tylerP m r = r * tylerP (m + 1) r := by
  rcases m with _ | m
  · simp only [tylerQ, ↓reduceIte, zero_add, Nat.cast_one, one_mul, tylerP_zero, tylerP_one,
      mul_one]
    rw [mul_inv_cancel₀ hr]
    ring
  · have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hm2 : m + 2 ≠ 0 := by omega
    simp only [tylerQ, tylerP, hm1, hm2, ↓reduceIte, tylerPoly, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
    ring

private lemma hasDerivAt_tylerTerm (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt
      (fun w : ℂ ↦ tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w))
      (tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) z := by
  let c : ℂ := 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hc : c ≠ 0 := mul_ne_zero hpi hn
  let r : ℂ := c / z
  have hr : HasDerivAt (fun w : ℂ ↦ c / w) (-(c / z ^ 2)) z := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hz).const_mul c
  have hexp : HasDerivAt
      (fun w : ℂ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w))
      (Complex.exp (-r) * (c / z ^ 2)) z := by
    have hneg : HasDerivAt (fun w : ℂ ↦ -c / w) (c / z ^ 2) z := by
      simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hz).const_mul (-c)
    have hcomp := (Complex.hasDerivAt_exp (-c / z)).comp z hneg
    have heq_f : (fun w : ℂ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) =
        (Complex.exp ∘ fun w : ℂ ↦ -c / w) := by
      ext w
      simp only [Function.comp_apply, c]
      congr 1; ring
    rw [heq_f]
    refine hcomp.congr_deriv ?_
    simp only [r, neg_div]
  rcases m with _ | m
  · have hP0 : (fun w : ℂ ↦ tylerP 0 (c / w)) =ᶠ[𝓝 z] fun w : ℂ ↦ w / c := by
      filter_upwards [eventually_ne_nhds hz] with w _
      simp [tylerP, div_eq_mul_inv, mul_comm]
    have hdP0 : HasDerivAt (fun w : ℂ ↦ tylerP 0 (c / w)) (1 / c) z := by
      have hd_lin : HasDerivAt (fun w : ℂ ↦ w / c) (1 / c) z := by
        simpa using (hasDerivAt_id z).div_const c
      exact hd_lin.congr_of_eventuallyEq hP0
    have hprod := (hdP0.mul_const (ArithmeticFunction.sigma 1 (n + 1) : ℂ)).mul hexp
    refine hprod.congr_deriv ?_
    simp only [tylerQ, ↓reduceIte, tylerP_zero, r, c]
    field_simp [hc, hz]
    ring
  · have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hdPm : HasDerivAt (fun w : ℂ ↦ tylerP (m + 1) (c / w))
        ((Polynomial.derivative (tylerPoly (m + 1))).eval r * -(c / z ^ 2)) z := by
      have hfun : (fun w : ℂ ↦ tylerP (m + 1) (c / w)) =
          (fun u : ℂ ↦ (tylerPoly (m + 1)).eval u) ∘ (fun w : ℂ ↦ c / w) := by
        ext w; simp [tylerP]
      rw [hfun]
      exact (Polynomial.hasDerivAt (tylerPoly (m + 1)) r).comp z hr
    have hprod := (hdPm.mul_const (ArithmeticFunction.sigma 1 (n + 1) : ℂ)).mul hexp
    refine hprod.congr_deriv ?_
    simp only [tylerQ, tylerP, hm1, ↓reduceIte, r, c]
    field_simp [hc, hz]
    ring

private lemma poly_norm_div_z_le (P : Polynomial ℂ) {z : ℂ} {δ : ℝ} (hδ : δ ≤ z.im)
    (hδ0 : 0 < δ) (n : ℕ) :
    ‖P.eval (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ ≤
      (P.sum fun k a ↦ ‖a‖ * (2 * Real.pi / δ) ^ k) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ0 (hδ.trans (Complex.im_le_norm z))
  let s : ℂ := 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z
  have hs_norm : ‖s‖ ≤ (2 * Real.pi / δ) * ((n + 1 : ℕ) : ℝ) := by
    have h1 : ‖s‖ = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ‖z‖ := by
      simp only [s, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
    rw [h1, mul_div_right_comm]
    gcongr
    exact hδ.trans (Complex.im_le_norm z)
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * s ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
          (‖P.coeff i‖ * (2 * Real.pi / δ) ^ i) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow]
        have hpow1 : ‖s‖ ^ i ≤ ((2 * Real.pi / δ) * ((n + 1 : ℕ) : ℝ)) ^ i :=
          pow_le_pow_left₀ (norm_nonneg s) hs_norm i
        have hpow2 : (((n + 1 : ℕ) : ℝ)) ^ i ≤ ((n + 1 : ℕ) : ℝ) ^ P.natDegree :=
          pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) hi_le
        calc ‖P.coeff i‖ * ‖s‖ ^ i
            ≤ ‖P.coeff i‖ * ((2 * Real.pi / δ) ^ i * ((n + 1 : ℕ) : ℝ) ^ i) := by
              rw [← mul_pow]; gcongr
          _ ≤ ‖P.coeff i‖ * ((2 * Real.pi / δ) ^ i * ((n + 1 : ℕ) : ℝ) ^ P.natDegree) := by
              gcongr
          _ = (‖P.coeff i‖ * (2 * Real.pi / δ) ^ i) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by ring
    _ = (P.sum fun k a ↦ ‖a‖ * (2 * Real.pi / δ) ^ k) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
        rw [← Finset.sum_mul, Polynomial.sum_over_range' _ _ (P.natDegree + 1) (by omega)]
        intro k; simp

private lemma norm_exp_neg_div_le {z : ℂ} {δ R : ℝ} (hδ : δ ≤ z.im) (hδ0 : 0 < δ)
    (hR : ‖z‖ ≤ R) (n : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ ≤
      Real.exp (-2 * Real.pi * δ / R ^ 2) ^ (n + 1) := by
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hδ0 (hδ.trans (Complex.im_le_norm z))
  have hnsq : 0 < Complex.normSq z := by rw [Complex.normSq_pos]; intro h; simp [h] at hz0
  rw [Complex.norm_exp, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hre : (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z).re =
      -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z.im / Complex.normSq z := by
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hsq_le : Complex.normSq z ≤ R ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg z) hR 2
  have him0 : 0 ≤ z.im := hδ0.le.trans hδ
  have hfrac : δ / R ^ 2 ≤ z.im / Complex.normSq z :=
    div_le_div₀ him0 hδ hnsq hsq_le
  have hpos : 0 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hfrac hpos
  have lhs_eq : -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z.im / Complex.normSq z =
      -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (z.im / Complex.normSq z)) := by ring
  have rhs_eq : ((n + 1 : ℕ) : ℝ) * (-2 * Real.pi * δ / R ^ 2) =
      -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (δ / R ^ 2)) := by ring
  linarith

private lemma summable_tylerP_series (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) := by
  let r : ℝ := Real.exp (-2 * Real.pi * z.im / (‖z‖ + 1) ^ 2)
  have hz_le : ‖z‖ ≤ ‖z‖ + 1 := by linarith
  have hr_lt : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (by positivity)
  rcases m with _ | m
  · have hmaj : Summable fun n : ℕ ↦
        (‖z‖ / (2 * Real.pi)) * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) := by
      refine Summable.mul_left _ ?_
      refine ((summable_nat_add_iff 1).2
        (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hr_lt)).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    simp only [tylerP_zero, norm_mul, norm_inv, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
    have hexp := norm_exp_neg_div_le le_rfl hz hz_le n
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    have hinv : (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ‖z‖)⁻¹ ≤ ‖z‖ / (2 * Real.pi) := by
      rw [inv_div]
      exact div_le_div_of_nonneg_left (norm_nonneg z) (by positivity)
        (by have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            nlinarith [Real.pi_pos])
    calc (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ‖z‖)⁻¹ * (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖
        ≤ (‖z‖ / (2 * Real.pi)) * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by
          gcongr
      _ = (‖z‖ / (2 * Real.pi)) * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) := by ring
  · let P := tylerPoly (m + 1)
    let C := P.sum fun k a ↦ ‖a‖ * (2 * Real.pi / z.im) ^ k
    have hmaj : Summable fun n : ℕ ↦
        C * (((n + 1 : ℕ) : ℝ) ^ (P.natDegree + 2) * r ^ (n + 1)) := by
      refine Summable.mul_left _ ?_
      refine ((summable_nat_add_iff 1).2
        (summable_norm_pow_mul_geometric_of_norm_lt_one (P.natDegree + 2) hr_lt)).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [tylerP, hm1, ↓reduceIte, norm_mul, Complex.norm_natCast]
    have hP := poly_norm_div_z_le P le_rfl hz n
    have hexp := norm_exp_neg_div_le le_rfl hz hz_le n
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
    calc ‖P.eval (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ *
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖
        ≤ (C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree) * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by
          gcongr
      _ = C * (((n + 1 : ℕ) : ℝ) ^ (P.natDegree + 2) * r ^ (n + 1)) := by
          rw [pow_add]; ring

private lemma hasDerivAt_tsum_tylerP (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' n : ℕ,
        tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w))
      (∑' n : ℕ,
        tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
          ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) z := by
  let δ : ℝ := z.im / 2
  have hδ0 : 0 < δ := half_pos hz
  let R : ℝ := ‖z‖ + δ
  let U : Set ℂ := Metric.ball z δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsPreconnected U := (convex_ball z δ).isPreconnected
  have hz_mem : z ∈ U := Metric.mem_ball_self hδ0
  have hU_im : ∀ w ∈ U, δ ≤ w.im := by
    intro w hw
    have hd : ‖w - z‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have him : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have hlow : -‖w - z‖ ≤ w.im - z.im := (abs_le.mp him).1
    have hδ_eq : δ = z.im / 2 := rfl
    linarith
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R := by
    intro w hw
    have hd : ‖w - z‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      simpa using norm_add_le z (w - z)
    have hR_eq : R = ‖z‖ + δ := rfl
    linarith
  have hU_ne : ∀ w ∈ U, w ≠ 0 := by
    intro w hw h0
    have := hU_im w hw
    simp [h0] at this
    linarith
  let q : ℝ := Real.exp (-2 * Real.pi * δ / R ^ 2)
  have hq_lt : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have hR0 : 0 < R := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (by positivity)
  let Qpoly : Polynomial ℂ :=
    if m = 0 then Polynomial.X + 1
    else Polynomial.X ^ 2 * (tylerPoly m - Polynomial.derivative (tylerPoly m))
  have hQ_eval : ∀ s : ℂ, tylerQ m s = Qpoly.eval s := by
    intro s
    rcases m with _ | m
    · simp [tylerQ, Qpoly]
    · simp [tylerQ, Qpoly]
  let CQ : ℝ := Qpoly.sum fun k a ↦ ‖a‖ * (2 * Real.pi / δ) ^ k
  let u : ℕ → ℝ := fun n ↦
    (CQ / (2 * Real.pi)) * (((n + 1 : ℕ) : ℝ) ^ (Qpoly.natDegree + 2) * q ^ (n + 1))
  have hu : Summable u := by
    refine Summable.mul_left _ ?_
    refine ((summable_nat_add_iff 1).2
      (summable_norm_pow_mul_geometric_of_norm_lt_one (Qpoly.natDegree + 2) hq_lt)).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  refine hasDerivAt_tsum_of_isPreconnected hu hU_open hU_conn
    (fun n w hw ↦ hasDerivAt_tylerTerm m n (hU_ne w hw))
    (fun n w hw ↦ ?_) hz_mem (summable_tylerP_series m hz) hz_mem
  have hnorm_den : ‖(2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) : ℂ)‖ =
      2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hQ_eval, norm_mul, norm_mul, norm_div, Complex.norm_natCast, hnorm_den]
  have hQ_le := poly_norm_div_z_le Qpoly (hU_im w hw) hδ0 n
  have hexp_le := norm_exp_neg_div_le (hU_im w hw) hδ0 (hU_norm w hw) n
  have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ≤
      (1 / (2 * Real.pi)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
        ≤ (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / (2 * Real.pi * 1) := by
          gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * Real.pi) := by rw [mul_one]; gcongr
      _ = (1 / (2 * Real.pi)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hCQ0 : 0 ≤ CQ := Finset.sum_nonneg fun k _ ↦ by positivity
  calc ‖Qpoly.eval (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)‖ *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)‖
      ≤ (CQ * ((n + 1 : ℕ) : ℝ) ^ Qpoly.natDegree) *
        ((1 / (2 * Real.pi)) * ((n + 1 : ℕ) : ℝ) ^ 2) * q ^ (n + 1) := by
        gcongr
    _ = u n := by simp only [u, pow_add]; ring

private lemma summable_tylerQ_series (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦
      tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) := by
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hS1 := (summable_tylerP_series (m + 1) hz).mul_left (z⁻¹)
  have hS2 := (summable_tylerP_series m hz).mul_left (((m + 1 : ℕ) : ℂ) * z⁻¹)
  refine (hS1.add hS2).congr fun n ↦ ?_
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hw : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero hpi hn
  have hr : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z ≠ 0 := div_ne_zero hw hz0
  have hrel := tylerQ_rel m hr
  have hQ : tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) =
      (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        tylerP (m + 1) (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) +
      ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) := by
    linear_combination hrel
  rw [hQ]
  field_simp [hz0, hw]

private lemma mu_modularInversion_and_deriv :
    ∀ m : ℕ, ∀ {z : ℂ}, 0 < z.im →
      (mu m z =
        (∑' n : ℕ, tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) +
        ((-1 : ℂ) ^ m * (m.factorial : ℂ)) / 24 +
        (z / (4 * Real.pi * Complex.I)) *
          (if m = 0 then Complex.log (-Complex.I * z)
            else (-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ))) ∧
      (deriv (mu m) z =
        (∑' n : ℕ, tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
          ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) +
        (1 / (4 * Real.pi * Complex.I)) *
          (if m = 0 then 1 + Complex.log (-Complex.I * z)
            else (-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ))) := by
  intro m
  induction m with
  | zero =>
    have h0_eq : ∀ {w : ℂ}, 0 < w.im →
        mu 0 w =
          (∑' n : ℕ, tylerP 0 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) +
          ((-1 : ℂ) ^ 0 * (Nat.factorial 0 : ℂ)) / 24 +
          (w / (4 * Real.pi * Complex.I)) * Complex.log (-Complex.I * w) := by
      intro w hw
      have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
      have hinv_eq := logEta_neg_one_div hw
      have hlogEta_w : logEta w = logEta (-1 / w) - (1 / 2 : ℂ) * Complex.log (-Complex.I * w) := by
        linear_combination -hinv_eq
      rw [mu_def, pow_one, iteratedDeriv_zero, hlogEta_w, logEta_def (-1 / w)]
      have hser : (w / (2 * Real.pi * Complex.I)) *
          (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (-1 / w))) =
          ∑' n : ℕ, tylerP 0 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        simp only [tylerP_zero]
        have hexp_arg : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (-1 / w) =
            -2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w := by ring
        rw [hexp_arg]
        field_simp [hw0, hn, hpi]
      have halg : -(w / (2 * Real.pi * Complex.I)) *
          ((Real.pi * Complex.I * (-1 / w) / 12 -
            ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (-1 / w))) -
            (1 / 2 : ℂ) * Complex.log (-Complex.I * w)) =
          (w / (2 * Real.pi * Complex.I)) *
            (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (-1 / w))) +
          1 / 24 + (w / (4 * Real.pi * Complex.I)) * Complex.log (-Complex.I * w) := by
        have hI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
        field_simp [hw0, hI]
        ring
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, hser] using halg
    intro z hz
    refine ⟨by simpa only [↓reduceIte] using h0_eq hz, ?_⟩
    have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
    have hev : mu 0 =ᶠ[𝓝 z] fun w : ℂ ↦
        (∑' n : ℕ, tylerP 0 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) +
        (1 / 24 : ℂ) +
        (w / (4 * Real.pi * Complex.I)) * Complex.log (-Complex.I * w) := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw
      simpa using h0_eq hw
    have hd_ser := hasDerivAt_tsum_tylerP 0 hz
    have hd_lin : HasDerivAt (fun w : ℂ ↦ w / (4 * Real.pi * Complex.I))
        (1 / (4 * Real.pi * Complex.I)) z := by
      simpa [one_div] using (hasDerivAt_id z).div_const (4 * Real.pi * Complex.I)
    have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (-Complex.I * w)) (z⁻¹) z := by
      have h1 := (Complex.hasDerivAt_log (neg_I_mul_mem_slitPlane hz)).comp z
        ((hasDerivAt_id z).const_mul (-Complex.I))
      have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
      refine h1.congr_deriv ?_
      field_simp [hI, hz0]
    have hd_prod := hd_lin.mul hd_log
    have hd_rhs := (hd_ser.add_const (1 / 24 : ℂ)).add hd_prod
    rw [(hd_rhs.congr_of_eventuallyEq hev).deriv]
    simp only [↓reduceIte]
    have h4pi : (4 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    field_simp [hz0, h4pi]
    ring
  | succ m ih =>
    have hsucc_eq : ∀ {w : ℂ}, 0 < w.im →
        mu (m + 1) w =
          (∑' n : ℕ, tylerP (m + 1) (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) +
          ((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ)) / 24 +
          (w / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
      intro w hw
      have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
      obtain ⟨hmu_m, hdmu_m⟩ := ih hw
      rw [mu_succ_eq hw m, hdmu_m, hmu_m]
      have hSQ := (summable_tylerQ_series m hw).mul_left w
      have hSP := (summable_tylerP_series m hw).mul_left (((m + 1 : ℕ) : ℂ))
      have hser_sub :
          w * (∑' n : ℕ, tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
            ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
              (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) -
          ((m + 1 : ℕ) : ℂ) *
            (∑' n : ℕ, tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
              (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) =
          ∑' n : ℕ, tylerP (m + 1) (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
            (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← hSQ.tsum_sub hSP]
        refine tsum_congr fun n ↦ ?_
        have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        have hc : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero hpi hn
        have hr : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w ≠ 0 := div_ne_zero hc hw0
        have hrel := tylerQ_rel m hr
        have hQ : w * (tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) /
            (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) -
            ((m + 1 : ℕ) : ℂ) * tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) =
            tylerP (m + 1) (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) := by
          field_simp [hw0, hc] at hrel ⊢
          linear_combination hrel
        linear_combination
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) * hQ
      rcases m with _ | m
      · simp only [↓reduceIte, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
          pow_one, Nat.factorial_one] at hser_sub ⊢
        linear_combination hser_sub
      · have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
        have hfac2 :
            (((m + 2).factorial : ℂ)) = ((m + 1 + 1 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) := by
          rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
        have hfac1 : (((m + 1).factorial : ℂ)) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
          rw [Nat.factorial_succ m, Nat.cast_mul]
        have hc2 : ((m + 1 + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
        simp only [hm1, ↓reduceIte, Nat.add_sub_cancel, pow_succ (-1 : ℂ), hfac2, hfac1]
        rw [hc2] at hser_sub ⊢
        linear_combination hser_sub
    intro z hz
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    refine ⟨by simpa only [hm1, ↓reduceIte, Nat.add_sub_cancel] using hsucc_eq hz, ?_⟩
    have hev : mu (m + 1) =ᶠ[𝓝 z] fun w : ℂ ↦
        (∑' n : ℕ, tylerP (m + 1) (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / w)) +
        ((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ)) / 24 +
        (w / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw
      exact hsucc_eq hw
    have hd_ser := hasDerivAt_tsum_tylerP (m + 1) hz
    have hd_lin : HasDerivAt
        (fun w : ℂ ↦ (w / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) ^ m * (m.factorial : ℂ)))
        ((1 / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) ^ m * (m.factorial : ℂ))) z := by
      simpa [one_div] using
        ((hasDerivAt_id z).div_const (4 * Real.pi * Complex.I)).mul_const
          ((-1 : ℂ) ^ m * (m.factorial : ℂ))
    have hd_rhs := (hd_ser.add_const (((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ)) / 24)).add
      hd_lin
    rw [(hd_rhs.congr_of_eventuallyEq hev).deriv]
    simp only [hm1, ↓reduceIte, Nat.add_sub_cancel]

/-- Modular-inversion expansion of $\mu_m(z)$ on the upper half-plane. -/
theorem mu_modularInversion (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    mu m z =
      (∑' n : ℕ, tylerP m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) +
      ((-1 : ℂ) ^ m * (m.factorial : ℂ)) / 24 +
      (z / (4 * Real.pi * Complex.I)) *
        (if m = 0 then Complex.log (-Complex.I * z)
          else (-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) :=
  (mu_modularInversion_and_deriv m hz).1

/-- Modular-inversion expansion of $\mu_m'(z)$ on the upper half-plane. -/
theorem deriv_mu_modularInversion (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    deriv (mu m) z =
      (∑' n : ℕ, tylerQ m (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) /
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) +
      (1 / (4 * Real.pi * Complex.I)) *
        (if m = 0 then 1 + Complex.log (-Complex.I * z)
          else (-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) :=
  (mu_modularInversion_and_deriv m hz).2

end Papers.arxiv_2607_09159
