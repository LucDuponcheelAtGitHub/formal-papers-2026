module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, "Asymptotics of the d'Arcais
   Numbers at Small $k$", arXiv:2601.18599, https://arxiv.org/abs/2601.18599. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Ramanujan
public import PaperLib.NumberTheory.QSeries.EtaAsymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_18599.DArcaisNumbers
public import Papers.arxiv_2601_18599.DivisorConvolution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Generating Functions and Exact Circle-Method Identities for the d'Arcais Numbers

This module formalizes under standard Lean axioms the infinite $q$-Pochhammer generating
functions of the abundance index $\alpha(n, 1) = \sigma_1(n) / n$ and the two-variable d'Arcais
array $A(2, n, k)$, together with the exact analytic identities underlying the Hardy--Ramanujan
circle-method discussion: the right-half-plane series $F(t)$ and $F_{\mathbb{C}}(w)$, the Cauchy
integral formula for $\alpha(n, k)$, the Dedekind-eta modular transformation of $F(t)$ (along with
a concrete counterexample at $t = 1$ to the sign-flipped logarithmic terms in the source display),
the Fourier--Laplace major-arc kernel integral, and the Ramanujan trigonometric-sum Dirichlet
series at even positive integers.

## Main declarations

* `Papers.arxiv_2601_18599.qPochhammerInf_self_pos`,
  `Papers.arxiv_2601_18599.hasSum_log_one_sub_pow`: positivity $0 < (z; z)_\infty$ and
  logarithmic series $\sum_{r=1}^\infty \ln(1 - z^r) = \ln((z; z)_\infty)$ for real $|z| < 1$.
* `Papers.arxiv_2601_18599.hasSum_alpha_one_mul_pow`,
  `Papers.arxiv_2601_18599.tsum_alpha_one_mul_pow_eq_neg_tsum_log`,
  `Papers.arxiv_2601_18599.hasSum_sigma_div_mul_pow`,
  `Papers.arxiv_2601_18599.tsum_sigma_div_mul_pow_eq_neg_tsum_log`,
  `Papers.arxiv_2601_18599.hasSum_dArcais_one_div_factorial_mul_pow`,
  `Papers.arxiv_2601_18599.tsum_dArcais_one_div_factorial_mul_pow_eq_neg_tsum_log`:
  single-orbit / abundance-index generating function $\sum_{n=1}^\infty \alpha(n, 1) z^n =
  -\ln((z; z)_\infty) = -\sum_{r=1}^\infty \ln(1 - z^r)$ for $|z| < 1$.
* `Papers.arxiv_2601_18599.hasSum_alpha_mul_pow`,
  `Papers.arxiv_2601_18599.hasSum_complex_alpha_mul_pow`: $k$-th power Cauchy-product generating
  series $\sum_{n=0}^\infty \alpha(n, k) z^n = (-\ln((z; z)_\infty))^k$ over $\mathbb{R}$
  ($|z| < 1$) and $\mathbb{C}$ ($\lVert z \rVert < 1$).
* `Papers.arxiv_2601_18599.hasSum_dArcais_two_var`,
  `Papers.arxiv_2601_18599.tsum_dArcais_two_var_eq_exp_neg_tsum_log`: two-variable exponential
  generating function $\sum_{n=0}^\infty (\sum_{k=0}^n \frac{A(2, n, k)}{n!} x^k) z^n =
  ((z; z)_\infty)^{-x} = \exp(-x \sum_{d=1}^\infty \ln(1 - z^d))$ for $|z| < 1$ and
  $x \in \mathbb{R}$.
* `Papers.arxiv_2601_18599.circleMethodF`, `Papers.arxiv_2601_18599.circleMethodFC`,
  `Papers.arxiv_2601_18599.circleMethodF_pos`, `Papers.arxiv_2601_18599.circleMethodF_eq_tsum`,
  `Papers.arxiv_2601_18599.ofReal_circleMethodF`: real and complex circle-method generating
  functions $F(t)$ and $F_{\mathbb{C}}(w)$ on $t > 0$ / $\mathrm{Re}(w) > 0$.
* `Papers.arxiv_2601_18599.alpha_cast_eq_cauchy_integral`,
  `Papers.arxiv_2601_18599.alpha_eq_exp_mul_cauchy_integral`: exact Cauchy integral
  representations of $\alpha(n, k)$ over $[-\pi, \pi]$ for $t > 0$.
* `Papers.arxiv_2601_18599.circleMethodF_modular_eq`,
  `Papers.arxiv_2601_18599.circleMethodF_ne_source_modular_display_one`: Dedekind-eta modular
  transformation of $F(t)$ for $t > 0$ and concrete $t = 1$ counterexample to the sign-flipped
  logarithmic terms in the source display.
* `Papers.arxiv_2601_18599.integral_majorArc_kernel`: evaluation of the Fourier--Laplace major-arc
  kernel $\int_{-\infty}^\infty e^{-ik\Theta} (1 - i\Theta)^{-k}\, d\Theta =
  2\pi k^{k-1} / (e^k \Gamma(k))$ for $k \ge 2$.
* `Papers.arxiv_2601_18599.intRamanujanSum_eq_sum_Icc_coprime_cexp`,
  `Papers.arxiv_2601_18599.intRamanujanSum_eq_sum_Icc_coprime_cexp_neg`,
  `Papers.arxiv_2601_18599.hasSum_ramanujanSum_div_pow_two_mul`,
  `Papers.arxiv_2601_18599.tsum_ramanujanSum_div_pow_two_mul`,
  `Papers.arxiv_2601_18599.alpha_one_eq_realZeta_two_mul_tsum_ramanujanSum`: coprime exponential
  expansions of $c_q(n)$, Ramanujan's Dirichlet series $\sum_{q=1}^\infty c_q(n) / q^{2k} =
  \sigma_{-2k+1}(n) / \zeta(2k)$ for $k \ge 1$ and $n \ge 1$, and exact $k = 1$ identity for
  $\alpha(n, 1)$.

## Source correspondence

Source file: `dArcaisSmall.tex` (`arXiv:2601.18599v4`):

* Abstract (lines 87–91) and Section 1 (lines 159–176, 214–238): abundance-index series, infinite
  $q$-Pochhammer product $(z; z)_\infty = \prod_{n=1}^\infty (1 - z^n)$, and two-variable
  generating function of $A(2, n, k)$.
* Section 3 (lines 421–545): definitions of $F(t)$ and $F(t - i\theta)$, Cauchy integral formula for
  $\alpha(n, k)$ (line 429), Dedekind-eta modular transformation of $F(t)$ (line 438), major-arc
  Fourier--Laplace integral (line 516), and Ramanujan trigonometric-sum series (lines 531–539).

## Formalization Notes

* Section 3, p. 5, line 438 of `arXiv:2601.18599v4` displays the modular relation for
  $F(t) = -\ln((e^{-t}; e^{-t})_\infty)$ ($t > 0$) with reversed signs on the logarithmic terms as
  $F(t) = \frac{\zeta(2)}{t} - \frac{\ln(t)}{2} + \frac{\ln(2\pi)}{2} - \frac{t}{24} +
  F(\frac{4\pi^2}{t})$ (preceded on line 436 by $\eta(\tau) = e^{\pi i\tau/2} \exp(-F(-2\pi i\tau))$
  in place of $e^{\pi i\tau/12} \exp(-F(-2\pi i\tau))$). Because
  $(e^{-t}; e^{-t})_\infty^{-1} = \sqrt{t / (2\pi)} \, e^{\pi^2 / (6t) - t / 24}
  (e^{-4\pi^2 / t}; e^{-4\pi^2 / t})_\infty^{-1}$, taking logarithms yields $+\frac{\ln(t)}{2} -
  \frac{\ln(2\pi)}{2}$, proved in `circleMethodF_modular_eq`; at $t = 1 > 0$, the displayed formula
  differs from $F(1)$ by $\ln(2\pi) \ne 0$, verified in
  `circleMethodF_ne_source_modular_display_one`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2601_18599

/-! ### Section 1: Infinite $q$-Pochhammer positivity and abundance-index generating functions -/

private lemma pnat_natPred_add_one (r : ℕ+) : r.natPred + 1 = (r : ℕ) :=
  Nat.sub_add_cancel r.pos

private lemma pow_succ_lt_one_of_abs_lt_one {z : ℝ} (hz : |z| < 1) (r : ℕ) :
    z ^ (r + 1) < 1 := by
  have habs : |z ^ (r + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg z) hz r.succ_ne_zero
  exact (le_abs_self _).trans_lt habs

private lemma abs_pow_pnat_lt_one {z : ℝ} (hz : |z| < 1) (r : ℕ+) :
    |z ^ (r : ℕ)| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg z) hz r.ne_zero

private lemma summable_log_one_sub_pow_succ {z : ℝ} (hz : |z| < 1) :
    Summable (fun r : ℕ ↦ Real.log (1 - z ^ (r + 1))) := by
  have hgeom : Summable (fun r : ℕ ↦ -z ^ (r + 1)) := by
    have h0 : Summable (fun r : ℕ ↦ z ^ r) :=
      summable_geometric_iff_norm_lt_one.mpr (by simpa [Real.norm_eq_abs] using hz)
    exact ((_root_.summable_nat_add_iff 1).mpr h0).neg
  simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hgeom

private lemma qPochhammerInf_self_eq_exp_tsum_log {z : ℝ} (hz : |z| < 1) :
    TauCeti.qPochhammerInf z z = Real.exp (∑' r : ℕ, Real.log (1 - z ^ (r + 1))) := by
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1 : Tendsto (TauCeti.qPochhammer z z) atTop (𝓝 (TauCeti.qPochhammerInf z z)) :=
    TauCeti.tendsto_qPochhammer hz_norm z
  have h2 : Tendsto (fun m : ℕ ↦ Real.exp (∑ r ∈ Finset.range m, Real.log (1 - z ^ (r + 1))))
      atTop (𝓝 (Real.exp (∑' r : ℕ, Real.log (1 - z ^ (r + 1))))) :=
    (Real.continuous_exp.tendsto _).comp (summable_log_one_sub_pow_succ hz).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique h1 (h2.congr fun m ↦ ?_)
  rw [Real.exp_sum, TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Real.exp_log (sub_pos.mpr (pow_succ_lt_one_of_abs_lt_one hz r)), pow_succ']

/-- For real $z$ with $|z| < 1$, the infinite $q$-Pochhammer product $(z; z)_\infty$ is strictly
positive. -/
theorem qPochhammerInf_self_pos {z : ℝ} (hz : |z| < 1) :
    0 < TauCeti.qPochhammerInf z z := by
  rw [qPochhammerInf_self_eq_exp_tsum_log hz]
  exact Real.exp_pos _

/-- For real $z$ with $|z| < 1$, the series $\sum_{r=1}^\infty \ln(1 - z^r)$ converges to
$\ln((z; z)_\infty)$. -/
theorem hasSum_log_one_sub_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun r : ℕ+ ↦ Real.log (1 - z ^ (r : ℕ))) (Real.log (TauCeti.qPochhammerInf z z)) := by
  have hsum : HasSum (fun r : ℕ ↦ Real.log (1 - z ^ (r + 1)))
      (Real.log (TauCeti.qPochhammerInf z z)) := by
    rw [qPochhammerInf_self_eq_exp_tsum_log hz, Real.log_exp]
    exact (summable_log_one_sub_pow_succ hz).hasSum
  refine (Equiv.pnatEquivNat.hasSum_iff.mpr hsum).congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, Equiv.pnatEquivNat_apply, pnat_natPred_add_one]

private lemma log_qPochhammerInf_self_eq_tsum {z : ℝ} (hz : |z| < 1) :
    Real.log (TauCeti.qPochhammerInf z z) = ∑' r : ℕ+, Real.log (1 - z ^ (r : ℕ)) :=
  (hasSum_log_one_sub_pow hz).tsum_eq.symm

private lemma summable_lambert_prod {z : ℝ} (hz : |z| < 1) :
    Summable (fun p : ℕ+ × ℕ+ ↦ z ^ ((p.1 : ℕ) * (p.2 : ℕ)) / ((p.1 : ℕ) : ℝ)) := by
  have hnonneg : ∀ p : ℕ+ × ℕ+, 0 ≤ |z ^ ((p.1 : ℕ) * (p.2 : ℕ)) / ((p.1 : ℕ) : ℝ)| :=
    fun _ ↦ abs_nonneg _
  refine Summable.of_norm ?_
  simp_rw [Real.norm_eq_abs]
  have hdom : Summable (fun p : ℕ+ × ℕ+ ↦ |z| ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    have hrow : ∀ k : ℕ+, Summable (fun r : ℕ+ ↦ |z| ^ ((k : ℕ) * (r : ℕ))) := by
      intro k
      have hk_lt : |z| ^ (k : ℕ) < 1 := pow_lt_one₀ (abs_nonneg z) hz k.ne_zero
      have hgeom : Summable (fun m : ℕ ↦ (|z| ^ (k : ℕ)) ^ m) :=
        summable_geometric_of_lt_one (by positivity) hk_lt
      exact (hgeom.comp_injective PNat.coe_injective).congr fun r ↦ by
        simp only [Function.comp_apply, ← pow_mul]
    refine ⟨hrow, ?_⟩
    have h1 : 0 < 1 - |z| := sub_pos.mpr hz
    have hgeom_z : Summable (fun k : ℕ+ ↦ |z| ^ (k : ℕ) / (1 - |z|)) := by
      have hg : Summable (fun m : ℕ ↦ |z| ^ m) :=
        summable_geometric_of_lt_one (abs_nonneg z) hz
      exact (hg.comp_injective PNat.coe_injective).div_const (1 - |z|)
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ ?_) hgeom_z
    have hk_lt : |z| ^ (k : ℕ) < 1 := pow_lt_one₀ (abs_nonneg z) hz k.ne_zero
    have htsum_k : (∑' r : ℕ+, |z| ^ ((k : ℕ) * (r : ℕ))) =
        |z| ^ (k : ℕ) / (1 - |z| ^ (k : ℕ)) := by
      have hg : HasSum (fun m : ℕ ↦ (|z| ^ (k : ℕ)) ^ (m + 1))
          (|z| ^ (k : ℕ) / (1 - |z| ^ (k : ℕ))) := by
        simpa only [pow_succ', div_eq_mul_inv] using
          (hasSum_geometric_of_lt_one (by positivity) hk_lt).mul_left (|z| ^ (k : ℕ))
      refine ((Equiv.pnatEquivNat.hasSum_iff.mpr hg).congr_fun fun r ↦ ?_).tsum_eq
      simp only [Function.comp_apply, Equiv.pnatEquivNat_apply, pnat_natPred_add_one, ← pow_mul]
    rw [htsum_k]
    have hpow_le : |z| ^ (k : ℕ) ≤ |z| := pow_le_of_le_one (abs_nonneg z) hz.le k.ne_zero
    exact div_le_div_of_nonneg_left (by positivity) h1 (sub_le_sub_left hpow_le 1)
  refine Summable.of_nonneg_of_le hnonneg (fun p ↦ ?_) hdom
  have hp_pos : (0 : ℝ) < ((p.1 : ℕ) : ℝ) := Nat.cast_pos.mpr p.1.pos
  rw [abs_div, abs_pow, abs_of_pos hp_pos]
  exact div_le_self (by positivity) (by exact_mod_cast p.1.pos)

private lemma hasSum_pow_mul_div_pnat {z : ℝ} (hz : |z| < 1) (r : ℕ+) :
    HasSum (fun k : ℕ+ ↦ z ^ ((k : ℕ) * (r : ℕ)) / ((k : ℕ) : ℝ))
      (-Real.log (1 - z ^ (r : ℕ))) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (Real.hasSum_pow_div_natCast (abs_pow_pnat_lt_one hz r))
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at hshift
  refine (Equiv.pnatEquivNat.hasSum_iff.mpr hshift).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.pnatEquivNat_apply, pnat_natPred_add_one]
  rw [← pow_mul, mul_comm (r : ℕ) (k : ℕ)]

/-- Single-orbit / abundance-index generating function: for $|z| < 1$,
$\sum_{n=1}^\infty \alpha(n, 1) z^n = -\ln((z; z)_\infty)$. -/
theorem hasSum_alpha_one_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ+ ↦ alpha n 1 * z ^ (n : ℕ)) (-Real.log (TauCeti.qPochhammerInf z z)) := by
  let g : ℕ+ × ℕ+ → ℝ := fun p ↦ z ^ ((p.1 : ℕ) * (p.2 : ℕ)) / ((p.1 : ℕ) : ℝ)
  have hg : Summable g := summable_lambert_prod hz
  have hcol : HasSum g (-Real.log (TauCeti.qPochhammerInf z z)) := by
    have hg_swap : Summable (g ∘ Prod.swap) := hg.comp_injective Prod.swap_injective
    have hrow := HasSum.prod_fiberwise hg_swap.hasSum (fun r ↦ hasSum_pow_mul_div_pnat hz r)
    have htsum : (∑' p : ℕ+ × ℕ+, (g ∘ Prod.swap) p) =
        -Real.log (TauCeti.qPochhammerInf z z) :=
      hrow.unique (hasSum_log_one_sub_pow hz).neg
    exact (Equiv.prodComm ℕ+ ℕ+).hasSum_iff.mp (htsum ▸ hg_swap.hasSum)
  have hfib : ∀ n : ℕ+,
      HasSum (fun p : { p : ℕ+ × ℕ+ // p.1 * p.2 = n } ↦ g p.1)
        (alpha n 1 * z ^ (n : ℕ)) := by
    intro n
    let e : { d : ℕ // d ∈ (n : ℕ).divisors } ≃ { p : ℕ+ × ℕ+ // p.1 * p.2 = n } :=
      { toFun := fun d ↦
          ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
            ⟨(n : ℕ) / d.1, Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors d.2))
              (Nat.pos_of_mem_divisors d.2)⟩),
            PNat.eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2))⟩
        invFun := fun ⟨⟨k, r⟩, hkr⟩ ↦
          ⟨(k : ℕ), Nat.mem_divisors.mpr ⟨⟨(r : ℕ), by exact_mod_cast hkr.symm⟩, n.ne_zero⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ⟨⟨k, r⟩, hkr⟩ ↦
          Subtype.ext (Prod.ext (PNat.eq rfl) (PNat.eq (by
            change (n : ℕ) / (k : ℕ) = (r : ℕ)
            have hmul : (k : ℕ) * (r : ℕ) = (n : ℕ) := congrArg PNat.val hkr
            rw [← hmul, Nat.mul_div_right _ k.pos]))) }
    let _ : Fintype { p : ℕ+ × ℕ+ // p.1 * p.2 = n } := Fintype.ofEquiv _ e
    have hfsum : (∑ p : { p : ℕ+ × ℕ+ // p.1 * p.2 = n }, g p.1) = alpha n 1 * z ^ (n : ℕ) := by
      rw [← Equiv.sum_comp e, Finset.univ_eq_attach, alpha_one_eq_sum_divisors n.pos,
        Finset.sum_mul, ← Finset.sum_attach (n : ℕ).divisors]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hmul : d.1 * ((n : ℕ) / d.1) = (n : ℕ) :=
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)
      change z ^ (d.1 * ((n : ℕ) / d.1)) / (d.1 : ℝ) = (1 : ℝ) / (d.1 : ℝ) * z ^ (n : ℕ)
      rw [hmul]
      ring
    exact hfsum ▸ hasSum_fintype _
  have hsigma : HasSum (fun x : Σ n : ℕ+, { p : ℕ+ × ℕ+ // p.1 * p.2 = n } ↦ g x.2.1)
      (-Real.log (TauCeti.qPochhammerInf z z)) :=
    (Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2)).hasSum_iff.mpr hcol
  exact hsigma.sigma hfib

/-- Series identity $\sum_{n=1}^\infty \alpha(n, 1) z^n = -\sum_{r=1}^\infty \ln(1 - z^r)$ for
$|z| < 1$. -/
theorem tsum_alpha_one_mul_pow_eq_neg_tsum_log {z : ℝ} (hz : |z| < 1) :
    (∑' n : ℕ+, alpha n 1 * z ^ (n : ℕ)) = -∑' r : ℕ+, Real.log (1 - z ^ (r : ℕ)) := by
  rw [(hasSum_alpha_one_mul_pow hz).tsum_eq, log_qPochhammerInf_self_eq_tsum hz]

/-- Divisor-sum form of the abundance-index generating function: for $|z| < 1$,
$\sum_{n=1}^\infty \frac{\sigma_1(n)}{n} z^n = -\ln((z; z)_\infty)$. -/
theorem hasSum_sigma_div_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ+ ↦
      ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ)) * z ^ (n : ℕ))
      (-Real.log (TauCeti.qPochhammerInf z z)) :=
  (hasSum_alpha_one_mul_pow hz).congr_fun fun n ↦ by rw [alpha_one n.pos]

/-- Divisor-sum series identity $\sum_{n=1}^\infty \frac{\sigma_1(n)}{n} z^n =
-\sum_{r=1}^\infty \ln(1 - z^r)$ for $|z| < 1$. -/
theorem tsum_sigma_div_mul_pow_eq_neg_tsum_log {z : ℝ} (hz : |z| < 1) :
    (∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ)) * z ^ (n : ℕ)) =
      -∑' r : ℕ+, Real.log (1 - z ^ (r : ℕ)) := by
  rw [(hasSum_sigma_div_mul_pow hz).tsum_eq, log_qPochhammerInf_self_eq_tsum hz]

/-- Single-orbit d'Arcais form of the generating function: for $|z| < 1$,
$\sum_{n=1}^\infty \frac{A(2, n, 1)}{n!} z^n = -\ln((z; z)_\infty)$. -/
theorem hasSum_dArcais_one_div_factorial_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ+ ↦ ((dArcais (n : ℕ) 1 : ℝ) / ((n : ℕ).factorial : ℝ)) * z ^ (n : ℕ))
      (-Real.log (TauCeti.qPochhammerInf z z)) :=
  (hasSum_alpha_one_mul_pow hz).congr_fun fun n ↦ by
    rw [alpha_def, Nat.factorial_one, Nat.cast_one, one_mul]

/-- Single-orbit d'Arcais series identity $\sum_{n=1}^\infty \frac{A(2, n, 1)}{n!} z^n =
-\sum_{r=1}^\infty \ln(1 - z^r)$ for $|z| < 1$. -/
theorem tsum_dArcais_one_div_factorial_mul_pow_eq_neg_tsum_log {z : ℝ} (hz : |z| < 1) :
    (∑' n : ℕ+, ((dArcais (n : ℕ) 1 : ℝ) / ((n : ℕ).factorial : ℝ)) * z ^ (n : ℕ)) =
      -∑' r : ℕ+, Real.log (1 - z ^ (r : ℕ)) := by
  rw [(hasSum_dArcais_one_div_factorial_mul_pow hz).tsum_eq, log_qPochhammerInf_self_eq_tsum hz]

/-! ### Cauchy-product $k$-th power series and two-variable d'Arcais generating function -/

private lemma alpha_nonneg (n k : ℕ) : 0 ≤ alpha n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [alpha_zero_zero]; exact zero_le_one
    · rw [alpha_pos_zero (Nat.pos_of_ne_zero hn0)]
  · by_cases hkn : k ≤ n
    · exact (alpha_pos (Nat.pos_of_ne_zero hk0) hkn).le
    · push Not at hkn
      rw [alpha_eq_zero_of_lt hkn]

private lemma hasSum_nat_alpha_one_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ alpha n 1 * z ^ n) (-Real.log (TauCeti.qPochhammerInf z z)) := by
  have h1 : HasSum (fun m : ℕ ↦ alpha (m + 1) 1 * z ^ (m + 1))
      (-Real.log (TauCeti.qPochhammerInf z z)) := by
    refine (Equiv.pnatEquivNat.symm.hasSum_iff.mpr (hasSum_alpha_one_mul_pow hz)).congr_fun
      fun m ↦ ?_
    simp [Equiv.pnatEquivNat]
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one, alpha_zero_pos zero_lt_one] using h1

private lemma sum_range_alpha_cauchy {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), alpha m K * alpha (n - m) 1 = alpha n (K + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Finset.sum_range_one, alpha_zero_pos (by omega : 0 < K), zero_mul,
      alpha_zero_pos (by omega : 0 < K + 1)]
  · rw [alpha_succ_eq_sum hK]
    have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    refine (Finset.sum_subset hsub ?_).symm
    intro m hm hnot
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [alpha_zero_pos (by omega : 0 < K), zero_mul]
    · have hmn : m = n := by omega
      subst hmn
      rw [Nat.sub_self, alpha_zero_pos zero_lt_one, mul_zero]

private lemma summable_norm_complex_alpha_mul_pow_and_hasSum (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(alpha n k : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (alpha n k : ℂ) * z ^ n)
        ((∑' n : ℕ+, (alpha (n : ℕ) 1 : ℂ) * z ^ (n : ℕ)) ^ k) := by
  let S : ℂ := ∑' n : ℕ+, (alpha (n : ℕ) 1 : ℂ) * z ^ (n : ℕ)
  have hnorm1_real : Summable (fun n : ℕ ↦ alpha n 1 * ‖z‖ ^ n) :=
    (hasSum_nat_alpha_one_mul_pow (by rwa [abs_norm])).summable
  have hnorm1 : Summable (fun n : ℕ ↦ ‖(alpha n 1 : ℂ) * z ^ n‖) := by
    refine hnorm1_real.congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (alpha_nonneg n 1), norm_pow]
  have hS_nat : HasSum (fun n : ℕ ↦ (alpha n 1 : ℂ) * z ^ n) S := by
    have hsum_nat : Summable (fun n : ℕ ↦ (alpha n 1 : ℂ) * z ^ n) := hnorm1.of_norm
    have hpnat : HasSum (fun m : ℕ ↦ (alpha (m + 1) 1 : ℂ) * z ^ (m + 1)) S := by
      have hp : Summable (fun n : ℕ+ ↦ (alpha (n : ℕ) 1 : ℂ) * z ^ (n : ℕ)) :=
        hsum_nat.comp_injective PNat.coe_injective
      refine (Equiv.pnatEquivNat.symm.hasSum_iff.mpr hp.hasSum).congr_fun fun m ↦ ?_
      simp [Equiv.pnatEquivNat]
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, alpha_zero_pos zero_lt_one] using hpnat
  induction k with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_, ?_⟩
    · have hn0 : n ≠ 0 := by simpa using hn
      simp [alpha_pos_zero (Nat.pos_of_ne_zero hn0)]
    · rw [pow_zero]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [ite_eq_left rfl, alpha_zero_zero, Complex.ofReal_one, pow_zero, mul_one]
      · simp [hn0, alpha_pos_zero (Nat.pos_of_ne_zero hn0)]
  | succ K ih =>
    rcases eq_or_ne K 0 with rfl | hK0
    · simpa only [zero_add, pow_one] using And.intro hnorm1 hS_nat
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hterm : ∀ n : ℕ,
          (∑ m ∈ Finset.range (n + 1),
            ((alpha m K : ℂ) * z ^ m) * ((alpha (n - m) 1 : ℂ) * z ^ (n - m))) =
            (alpha n (K + 1) : ℂ) * z ^ n := by
        intro n
        rw [← sum_range_alpha_cauchy hK1 n, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hpow : z ^ m * z ^ (n - m) = z ^ n := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc ((alpha m K : ℂ) * z ^ m) * ((alpha (n - m) 1 : ℂ) * z ^ (n - m))
            = (alpha m K : ℂ) * (alpha (n - m) 1 : ℂ) * (z ^ m * z ^ (n - m)) := by ring
          _ = ((alpha m K * alpha (n - m) 1 : ℝ) : ℂ) * z ^ n := by rw [hpow]; push_cast; ring
      have hnorm_succ : Summable (fun n : ℕ ↦ ‖(alpha n (K + 1) : ℂ) * z ^ n‖) :=
        (summable_norm_sum_mul_range_of_summable_norm ih.1 hnorm1).congr
          fun n ↦ congrArg norm (hterm n)
      have hhas_succ :=
        (hasSum_sum_range_mul_of_summable_norm ih.1 hnorm1).congr_fun fun n ↦ (hterm n).symm
      rw [ih.2.tsum_eq, hS_nat.tsum_eq, ← pow_succ] at hhas_succ
      exact ⟨hnorm_succ, hhas_succ⟩

/-- Complex $k$-th power Cauchy-product generating series: for every $k \in \mathbb{N}$ and
$z \in \mathbb{C}$ with $\lVert z \rVert < 1$,
$\sum_{n=0}^\infty \alpha(n, k) z^n = (\sum_{n=1}^\infty \alpha(n, 1) z^n)^k$. -/
theorem hasSum_complex_alpha_mul_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (alpha n k : ℂ) * z ^ n)
      ((∑' n : ℕ+, (alpha (n : ℕ) 1 : ℂ) * z ^ (n : ℕ)) ^ k) :=
  (summable_norm_complex_alpha_mul_pow_and_hasSum k hz).2

/-- Real $k$-th power Cauchy-product generating series: for every $k \in \mathbb{N}$ and
$z \in \mathbb{R}$ with $|z| < 1$,
$\sum_{n=0}^\infty \alpha(n, k) z^n = (-\ln((z; z)_\infty))^k$. -/
theorem hasSum_alpha_mul_pow (k : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ alpha n k * z ^ n) ((-Real.log (TauCeti.qPochhammerInf z z)) ^ k) := by
  have hzC : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz
  have h1 : (∑' n : ℕ+, (alpha (n : ℕ) 1 : ℂ) * (z : ℂ) ^ (n : ℕ)) =
      ((-Real.log (TauCeti.qPochhammerInf z z) : ℝ) : ℂ) := by
    rw [← (hasSum_alpha_one_mul_pow hz).tsum_eq, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  have hc := hasSum_complex_alpha_mul_pow k hzC
  rw [h1, ← Complex.ofReal_pow] at hc
  exact Complex.hasSum_ofReal.mp (hc.congr_fun fun n ↦ by push_cast; rfl)

private lemma hasSum_pow_div_factorial_real (y : ℝ) :
    HasSum (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball ℝ y
    ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)

/-- **Two-variable generating function of the d'Arcais numbers**: for $|z| < 1$ and
$x \in \mathbb{R}$,
$\sum_{n=0}^\infty (\sum_{k=0}^n \frac{A(2, n, k)}{n!} x^k) z^n = ((z; z)_\infty)^{-x}$. -/
theorem hasSum_dArcais_two_var {z : ℝ} (hz : |z| < 1) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (dArcais n k : ℝ) / (n.factorial : ℝ) * x ^ k) * z ^ n)
      ((TauCeti.qPochhammerInf z z) ^ (-x)) := by
  let h : ℕ × ℕ → ℝ := fun p ↦ alpha p.1 p.2 / (p.2.factorial : ℝ) * x ^ p.2 * z ^ p.1
  have hz_abs : |(|z|)| < 1 := by simpa only [abs_abs] using hz
  let L_abs : ℝ := -Real.log (TauCeti.qPochhammerInf |z| |z|)
  have hh_sum : Summable h := by
    have hk_abs : ∀ k : ℕ,
        HasSum (fun n : ℕ ↦ (alpha n k * |z| ^ n) * (|x| ^ k / (k.factorial : ℝ)))
          ((L_abs * |x|) ^ k / (k.factorial : ℝ)) := by
      intro k
      have hk := (hasSum_alpha_mul_pow k hz_abs).mul_right (|x| ^ k / (k.factorial : ℝ))
      rwa [mul_pow, mul_div_assoc]
    have hswap : Summable (fun q : ℕ × ℕ ↦
        (alpha q.2 q.1 * |z| ^ q.2) * (|x| ^ q.1 / (q.1.factorial : ℝ))) := by
      have hnn : ∀ q : ℕ × ℕ,
          0 ≤ (alpha q.2 q.1 * |z| ^ q.2) * (|x| ^ q.1 / (q.1.factorial : ℝ)) :=
        fun q ↦ mul_nonneg (mul_nonneg (alpha_nonneg q.2 q.1) (pow_nonneg (abs_nonneg z) _))
          (div_nonneg (pow_nonneg (abs_nonneg x) _) (Nat.cast_nonneg _))
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun k ↦ (hk_abs k).summable, ?_⟩
      exact (hasSum_pow_div_factorial_real (L_abs * |x|)).summable.congr
        fun k ↦ ((hk_abs k).tsum_eq).symm
    have hdom : Summable (fun p : ℕ × ℕ ↦
        (alpha p.1 p.2 * |z| ^ p.1) * (|x| ^ p.2 / (p.2.factorial : ℝ))) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap
    refine Summable.of_norm (hdom.congr fun p ↦ ?_)
    have hfac_pos : (0 : ℝ) < (p.2.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (alpha_nonneg p.1 p.2),
      abs_of_pos hfac_pos, abs_pow, abs_pow]
    ring
  have hcol : HasSum h ((TauCeti.qPochhammerInf z z) ^ (-x)) := by
    let L : ℝ := -Real.log (TauCeti.qPochhammerInf z z)
    have hh_swap : Summable (h ∘ Prod.swap) := hh_sum.comp_injective Prod.swap_injective
    have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ (h ∘ Prod.swap) (k, n))
        ((L * x) ^ k / (k.factorial : ℝ)) := by
      intro k
      have hk := (hasSum_alpha_mul_pow k hz).mul_right (x ^ k / (k.factorial : ℝ))
      rw [mul_pow, mul_div_assoc]
      refine hk.congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, Prod.swap, h]
      ring
    have hprod_k := HasSum.prod_fiberwise hh_swap.hasSum hrow
    have hexp_hasSum : HasSum (fun k : ℕ ↦ (L * x) ^ k / (k.factorial : ℝ))
        ((TauCeti.qPochhammerInf z z) ^ (-x)) := by
      rw [Real.rpow_def_of_pos (qPochhammerInf_self_pos hz),
        show Real.log (TauCeti.qPochhammerInf z z) * (-x) = L * x by simp only [L]; ring]
      exact hasSum_pow_div_factorial_real (L * x)
    have htsum : (∑' p : ℕ × ℕ, (h ∘ Prod.swap) p) = (TauCeti.qPochhammerInf z z) ^ (-x) :=
      hprod_k.unique hexp_hasSum
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp (htsum ▸ hh_swap.hasSum)
  refine HasSum.prod_fiberwise hcol (fun n ↦ ?_)
  have hfin : HasSum (fun k : ℕ ↦ h (n, k)) (∑ k ∈ Finset.range (n + 1), h (n, k)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    push Not at hk
    simp [h, alpha_eq_zero_of_lt (by omega : n < k)]
  have hfsum : (∑ k ∈ Finset.range (n + 1), h (n, k)) =
      (∑ k ∈ Finset.range (n + 1), (dArcais n k : ℝ) / (n.factorial : ℝ) * x ^ k) * z ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [h, alpha_def]
    field_simp [hk_ne]
  exact hfsum ▸ hfin

/-- Exponential-logarithmic series form of the two-variable d'Arcais generating function: for
$|z| < 1$ and $x \in \mathbb{R}$,
$\sum_{n=0}^\infty (\sum_{k=0}^n \frac{A(2, n, k)}{n!} x^k) z^n =
\exp(-x \sum_{d=1}^\infty \ln(1 - z^d))$. -/
theorem tsum_dArcais_two_var_eq_exp_neg_tsum_log {z : ℝ} (hz : |z| < 1) (x : ℝ) :
    (∑' n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (dArcais n k : ℝ) / (n.factorial : ℝ) * x ^ k) * z ^ n) =
      Real.exp (-x * ∑' d : ℕ+, Real.log (1 - z ^ (d : ℕ))) := by
  rw [(hasSum_dArcais_two_var hz x).tsum_eq,
    Real.rpow_def_of_pos (qPochhammerInf_self_pos hz),
    log_qPochhammerInf_self_eq_tsum hz]
  congr 1
  ring

/-! ### Section 3: Circle-method generating functions and Cauchy integral formula -/

/-- Real circle-method generating function $F(t) = -\ln((e^{-t}; e^{-t})_\infty)$. -/
noncomputable def circleMethodF (t : ℝ) : ℝ :=
  -Real.log (TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t)))

/-- Definitional unfolding of `circleMethodF`. -/
theorem circleMethodF_def (t : ℝ) :
    circleMethodF t = -Real.log (TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t))) := by
  rfl

/-- Complex right-half-plane generating series
$F_{\mathbb{C}}(w) = \sum_{n=1}^\infty \frac{\sigma_1(n)}{n} e^{-nw}$. -/
noncomputable def circleMethodFC (w : ℂ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) / ((n : ℕ) : ℂ)) *
    Complex.exp (-((n : ℕ) : ℂ) * w)

/-- Definitional unfolding of `circleMethodFC`. -/
theorem circleMethodFC_def (w : ℂ) :
    circleMethodFC w =
      ∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) / ((n : ℕ) : ℂ)) *
        Complex.exp (-((n : ℕ) : ℂ) * w) := by
  rfl

private lemma abs_exp_neg_lt_one {t : ℝ} (ht : 0 < t) : |Real.exp (-t)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  linarith

/-- Series representation $F(t) = \sum_{n=1}^\infty \frac{\sigma_1(n)}{n} e^{-nt}$ for $t > 0$. -/
theorem circleMethodF_eq_tsum {t : ℝ} (ht : 0 < t) :
    circleMethodF t =
      ∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ)) *
        Real.exp (-((n : ℕ) : ℝ) * t) := by
  rw [circleMethodF_def, ← (hasSum_sigma_div_mul_pow (abs_exp_neg_lt_one ht)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← Real.exp_nat_mul, mul_neg, neg_mul]

/-- Strict positivity $0 < F(t)$ for $t > 0$. -/
theorem circleMethodF_pos {t : ℝ} (ht : 0 < t) : 0 < circleMethodF t := by
  have hz := abs_exp_neg_lt_one ht
  rw [circleMethodF_def, ← (hasSum_alpha_one_mul_pow hz).tsum_eq]
  have hsum := (hasSum_alpha_one_mul_pow hz).summable
  have hle := hsum.sum_le_tsum ({1} : Finset ℕ+) fun n _ ↦
    mul_nonneg (alpha_nonneg (n : ℕ) 1) (by positivity)
  rw [Finset.sum_singleton] at hle
  have h1 : 0 < alpha ((1 : ℕ+) : ℕ) 1 * Real.exp (-t) ^ ((1 : ℕ+) : ℕ) := by
    simp [alpha_self, Real.exp_pos]
  exact lt_of_lt_of_le h1 hle

/-- Real-to-complex compatibility $(F(t) : \mathbb{C}) = F_{\mathbb{C}}(t)$ for $t > 0$. -/
theorem ofReal_circleMethodF {t : ℝ} (ht : 0 < t) :
    (circleMethodF t : ℂ) = circleMethodFC (t : ℂ) := by
  rw [circleMethodF_eq_tsum ht, circleMethodFC_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

private lemma circleMethodFC_eq_tsum_alpha {w : ℂ} :
    circleMethodFC w = ∑' n : ℕ+, (alpha (n : ℕ) 1 : ℂ) * (Complex.exp (-w)) ^ (n : ℕ) := by
  rw [circleMethodFC_def]
  refine tsum_congr fun n ↦ ?_
  rw [alpha_one n.pos, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma hasSum_circleMethodFC_pow (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun m : ℕ ↦ (alpha m k : ℂ) * Complex.exp (-(m : ℂ) * w))
      ((circleMethodFC w) ^ k) := by
  have hz : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    linarith
  rw [circleMethodFC_eq_tsum_alpha]
  refine (hasSum_complex_alpha_mul_pow k hz).congr_fun fun m ↦ ?_
  rw [← Complex.exp_nat_mul, mul_neg, neg_mul]

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  have h := (hasDerivAt_id' x).ofReal_comp
  rwa [Complex.ofReal_one] at h

private lemma hasDerivAt_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
  have h := (hasDerivAt_ofReal x).const_mul c
  rwa [mul_one] at h

private lemma integral_cexp_I_int_mul (d : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ))) =
      if d = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc_ne : Complex.I * (d : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
    let F : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) / (Complex.I * (d : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have hlin := hasDerivAt_const_mul_ofReal (Complex.I * (d : ℂ)) θ
      exact (hlin.cexp.div_const (Complex.I * (d : ℂ))).congr_deriv (by field_simp [hc_ne])
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ))) volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (Complex.I * (d : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (d : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hsplit : Complex.I * (d : ℂ) * (Real.pi : ℂ) =
          Complex.I * (d : ℂ) * ((-Real.pi : ℝ) : ℂ) +
            (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [F, hper, sub_self]

/-- **Cauchy integral formula for $\alpha(n, k)$** (unnormalized complex form): for $t > 0$ and
$n, k \in \mathbb{N}$,
$\alpha(n, k) = e^{nt} \int_{-\pi}^{\pi} e^{-in\theta} F_{\mathbb{C}}(t - i\theta)^k
\frac{d\theta}{2\pi}$. -/
theorem alpha_cast_eq_cauchy_integral {t : ℝ} (ht : 0 < t) (n k : ℕ) :
    (alpha n k : ℂ) =
      Complex.exp ((n : ℂ) * (t : ℂ)) *
        ((∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ))) ^ k) /
          (2 * (Real.pi : ℂ))) := by
  let F : ℕ → ℝ → ℂ := fun m θ ↦
    (alpha m k : ℂ) * Complex.exp (-(m : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))
  let bound : ℕ → ℝ → ℝ := fun m _ ↦ alpha m k * Real.exp (-t) ^ m
  have hpt : ∀ θ : ℝ, HasSum (fun m : ℕ ↦ F m θ)
      (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ))) ^ k) := by
    intro θ
    have hre : 0 < ((t : ℂ) - Complex.I * (θ : ℂ)).re := by simp [ht]
    refine ((hasSum_circleMethodFC_pow k hre).mul_left
      (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))).congr_fun fun m ↦ ?_
    simp only [F]
    symm
    calc Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          ((alpha m k : ℂ) * Complex.exp (-(m : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))))
        = (alpha m k : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (-(m : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) := by ring
      _ = (alpha m k : ℂ) * Complex.exp (-(m : ℂ) * (t : ℂ) +
            Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = (alpha m k : ℂ) * Complex.exp (-(m : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [Complex.exp_add]; ring
  have hnorm_le : ∀ (m : ℕ) (θ : ℝ), ‖F m θ‖ ≤ bound m θ := by
    intro m θ
    simp only [F, bound]
    have h1 : ‖Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
      have hexp_arg : Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
          ((((m : ℝ) - (n : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp_arg, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (-(m : ℂ) * (t : ℂ))‖ = Real.exp (-t) ^ m := by
      have hexp_arg : -(m : ℂ) * (t : ℂ) = ((-(m : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_arg, Complex.norm_exp, Complex.ofReal_re, ← Real.exp_nat_mul]
      congr 1; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (alpha_nonneg m k), h2, h1,
      mul_one]
  have hsum_bound : Summable (fun m : ℕ ↦ alpha m k * Real.exp (-t) ^ m) :=
    (hasSum_alpha_mul_pow k (abs_exp_neg_lt_one ht)).summable
  have hbound_int : IntervalIntegrable (fun θ : ℝ ↦ ∑' m : ℕ, bound m θ) volume (-Real.pi)
      Real.pi := by
    change IntervalIntegrable (fun _ : ℝ ↦ ∑' m : ℕ, alpha m k * Real.exp (-t) ^ m)
      volume (-Real.pi) Real.pi
    exact intervalIntegrable_const
  have hint_sum : HasSum (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, F m θ)
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ))) ^ k) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound
      (fun m ↦ ?_) (fun m ↦ Eventually.of_forall fun θ _ ↦ hnorm_le m θ)
      (Eventually.of_forall fun _ _ ↦ hsum_bound) hbound_int
      (Eventually.of_forall fun θ _ ↦ hpt θ)
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hterm_int : ∀ m : ℕ,
      (∫ θ in (-Real.pi)..Real.pi, F m θ) =
        if m = n then (alpha n k : ℂ) * Complex.exp (-(n : ℂ) * (t : ℂ)) * (2 * (Real.pi : ℂ))
        else 0 := by
    intro m
    simp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cexp_I_int_mul ((m : ℤ) - (n : ℤ))]
    have hiff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, hiff.not.mpr hmn]
  have heval : (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ))) ^ k) =
        (alpha n k : ℂ) * Complex.exp (-(n : ℂ) * (t : ℂ)) * (2 * (Real.pi : ℂ)) := by
    refine hint_sum.unique ?_
    simp_rw [hterm_int]
    exact hasSum_ite_eq n _
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [heval, mul_div_cancel_right₀ _ h2pi_ne]
  calc (alpha n k : ℂ) = (alpha n k : ℂ) * 1 := (mul_one _).symm
    _ = (alpha n k : ℂ) * (Complex.exp ((n : ℂ) * (t : ℂ)) *
          Complex.exp (-(n : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    _ = Complex.exp ((n : ℂ) * (t : ℂ)) *
          ((alpha n k : ℂ) * Complex.exp (-(n : ℂ) * (t : ℂ))) := by ring

/-- **Cauchy integral formula for $\alpha(n, k)$** (normalized real form): for $t > 0$ and
$n, k \in \mathbb{N}$,
$\alpha(n, k) = e^{k \ln(F(t)) + nt} \mathrm{Re}\!\left(\int_{-\pi}^{\pi} e^{-in\theta}
\left(\frac{F_{\mathbb{C}}(t - i\theta)}{F(t)}\right)^k \frac{d\theta}{2\pi}\right)$. -/
theorem alpha_eq_exp_mul_cauchy_integral {t : ℝ} (ht : 0 < t) (n k : ℕ) :
    alpha n k =
      Real.exp ((k : ℝ) * Real.log (circleMethodF t) + (n : ℝ) * t) *
        ((∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ)) / (circleMethodF t : ℂ)) ^ k) /
          (2 * (Real.pi : ℂ))).re := by
  have hF_pos : 0 < circleMethodF t := circleMethodF_pos ht
  have hF_ne_R : circleMethodF t ^ k ≠ 0 := pow_ne_zero k hF_pos.ne'
  have hF_ne_C : ((circleMethodF t : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr hF_pos.ne')
  have hexp_eq : Real.exp ((k : ℝ) * Real.log (circleMethodF t) + (n : ℝ) * t) =
      circleMethodF t ^ k * Real.exp ((n : ℝ) * t) := by
    rw [Real.exp_add, mul_comm (k : ℝ), ← Real.rpow_def_of_pos hF_pos, Real.rpow_natCast]
  have hint_pull :
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ)) / (circleMethodF t : ℂ)) ^ k) =
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ))) ^ k) *
        ((circleMethodF t : ℂ) ^ k)⁻¹ := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [div_pow, div_eq_mul_inv]
    ring
  have hcauchy := alpha_cast_eq_cauchy_integral ht n k
  have hdiv_eq :
      ((∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ)) / (circleMethodF t : ℂ)) ^ k) /
        (2 * (Real.pi : ℂ))) =
      ((alpha n k / (circleMethodF t ^ k * Real.exp ((n : ℝ) * t)) : ℝ) : ℂ) := by
    rw [hint_pull, mul_div_right_comm]
    let J : ℂ := (∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        (circleMethodFC ((t : ℂ) - Complex.I * (θ : ℂ))) ^ k) / (2 * (Real.pi : ℂ))
    have hJ : J = (alpha n k : ℂ) * Complex.exp (-(n : ℂ) * (t : ℂ)) := by
      have hc' : (alpha n k : ℂ) = Complex.exp ((n : ℂ) * (t : ℂ)) * J := hcauchy
      rw [hc']
      calc J = J * 1 := (mul_one J).symm
        _ = J * (Complex.exp ((n : ℂ) * (t : ℂ)) * Complex.exp (-(n : ℂ) * (t : ℂ))) := by
            rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
        _ = (Complex.exp ((n : ℂ) * (t : ℂ)) * J) * Complex.exp (-(n : ℂ) * (t : ℂ)) := by ring
    change J * ((circleMethodF t : ℂ) ^ k)⁻¹ = _
    rw [hJ, show -(n : ℂ) * (t : ℂ) = -((n : ℂ) * (t : ℂ)) by ring, Complex.exp_neg]
    push_cast
    field_simp [hF_ne_C, Complex.exp_ne_zero]
  rw [hexp_eq, hdiv_eq, Complex.ofReal_re,
    mul_div_cancel₀ _ (mul_ne_zero hF_ne_R (Real.exp_pos _).ne')]

/-! ### Dedekind-eta modular transformation of $F(t)$ and $t = 1$ erratum counterexample -/

/-- **Dedekind-eta modular transformation of $F(t)$**: for all $t > 0$,
$F(t) = \frac{\zeta(2)}{t} + \frac{\ln(t)}{2} - \frac{\ln(2\pi)}{2} - \frac{t}{24} +
F\!\left(\frac{4\pi^2}{t}\right)$. -/
theorem circleMethodF_modular_eq {t : ℝ} (ht : 0 < t) :
    circleMethodF t =
      realZeta 2 / t + Real.log t / 2 - Real.log (2 * Real.pi) / 2 - t / 24 +
        circleMethodF (4 * Real.pi ^ 2 / t) := by
  have ht_re : 0 < (t : ℂ).re := by simpa using ht
  have ht2 : 0 < 4 * Real.pi ^ 2 / t := div_pos (by positivity) ht
  have hq1 : |Real.exp (-t)| < 1 := abs_exp_neg_lt_one ht
  have hq2 : |Real.exp (-(4 * Real.pi ^ 2 / t))| < 1 := abs_exp_neg_lt_one ht2
  let P₁ : ℝ := TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t))
  let P₂ : ℝ := TauCeti.qPochhammerInf (Real.exp (-(4 * Real.pi ^ 2 / t)))
    (Real.exp (-(4 * Real.pi ^ 2 / t)))
  have hP₁_pos : 0 < P₁ := qPochhammerInf_self_pos hq1
  have hP₂_pos : 0 < P₂ := qPochhammerInf_self_pos hq2
  have hmodC := QSeries.inv_qPochhammerInf_cexp_neg_eq ht_re
  have hcast1 : TauCeti.qPochhammerInf (Complex.exp (-(t : ℂ))) (Complex.exp (-(t : ℂ))) =
      (P₁ : ℂ) := by
    rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      ← QSeries.qPochhammerInf_ofReal _ hq1]
  have hcast2 : TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ)))
      (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ))) = (P₂ : ℂ) := by
    have hexp_arg : -4 * (Real.pi : ℂ) ^ 2 / (t : ℂ) =
        ((-(4 * Real.pi ^ 2 / t) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp_arg, ← Complex.ofReal_exp, ← QSeries.qPochhammerInf_ofReal _ hq2]
  have hcast_pow : ((t : ℂ) / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) =
      (((t / (2 * Real.pi)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    have hnonneg : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.le (by positivity)
    rw [show (t : ℂ) / (2 * (Real.pi : ℂ)) = ((t / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) / 2 = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hnonneg]
  have hcast_exp : Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24) =
      ((Real.exp (Real.pi ^ 2 / (6 * t) - t / 24) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast1, hcast2, hcast_pow, hcast_exp] at hmodC
  have hmodR : P₁⁻¹ =
      (t / (2 * Real.pi)) ^ ((1 : ℝ) / 2) *
        Real.exp (Real.pi ^ 2 / (6 * t) - t / 24) * P₂⁻¹ :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_inv, Complex.ofReal_mul] using hmodC)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hrpow_pos : 0 < (t / (2 * Real.pi)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos ht h2pi_pos) _
  have hlog := congrArg Real.log hmodR
  rw [Real.log_inv,
    Real.log_mul (mul_pos hrpow_pos (Real.exp_pos _)).ne' (inv_pos.mpr hP₂_pos).ne',
    Real.log_mul hrpow_pos.ne' (Real.exp_pos _).ne',
    Real.log_rpow (div_pos ht h2pi_pos), Real.log_div ht.ne' h2pi_pos.ne',
    Real.log_exp, Real.log_inv] at hlog
  rw [circleMethodF_def, circleMethodF_def]
  change -Real.log P₁ =
    realZeta 2 / t + Real.log t / 2 - Real.log (2 * Real.pi) / 2 - t / 24 + (-Real.log P₂)
  rw [hlog, realZeta_two]
  ring

/-- Concrete counterexample at $t = 1 > 0$ showing that $F(1)$ is not equal to the sign-flipped
modular expression $\frac{\zeta(2)}{1} - \frac{\ln 1}{2} + \frac{\ln(2\pi)}{2} - \frac{1}{24} +
F(4\pi^2)$. -/
theorem circleMethodF_ne_source_modular_display_one :
    circleMethodF 1 ≠
      realZeta 2 / 1 - Real.log 1 / 2 + Real.log (2 * Real.pi) / 2 - 1 / 24 +
        circleMethodF (4 * Real.pi ^ 2 / 1) := by
  intro hbad
  have htrue := circleMethodF_modular_eq zero_lt_one
  have hlog_pos : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.two_le_pi])
  rw [Real.log_one] at htrue hbad
  linarith

/-! ### Fourier--Laplace major-arc integral -/

private noncomputable def majorArcKernel (m : ℕ) (u : ℝ) : ℂ :=
  ∫ Θ : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ m

private lemma normSq_one_sub_I_mul (Θ : ℝ) :
    Complex.normSq (1 - Complex.I * (Θ : ℂ)) = 1 + Θ ^ 2 := by
  have hre : (1 - Complex.I * (Θ : ℂ)).re = 1 := by simp
  have him : (1 - Complex.I * (Θ : ℂ)).im = -Θ := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

private lemma normSq_one_add_I_mul (Θ : ℝ) :
    Complex.normSq (1 + Complex.I * (Θ : ℂ)) = 1 + Θ ^ 2 := by
  have hre : (1 + Complex.I * (Θ : ℂ)).re = 1 := by simp
  have him : (1 + Complex.I * (Θ : ℂ)).im = Θ := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

private lemma one_sub_I_mul_ne_zero (Θ : ℝ) : 1 - Complex.I * (Θ : ℂ) ≠ 0 := by
  intro h0
  have hns := normSq_one_sub_I_mul Θ
  rw [h0, map_zero] at hns
  nlinarith [sq_nonneg Θ]

private lemma one_add_I_mul_ne_zero (Θ : ℝ) : 1 + Complex.I * (Θ : ℂ) ≠ 0 := by
  intro h0
  have hns := normSq_one_add_I_mul Θ
  rw [h0, map_zero] at hns
  nlinarith [sq_nonneg Θ]

private lemma norm_one_sub_I_mul (Θ : ℝ) :
    ‖1 - Complex.I * (Θ : ℂ)‖ = Real.sqrt (1 + Θ ^ 2) := by
  rw [Complex.norm_def, normSq_one_sub_I_mul]

private lemma one_le_norm_one_sub_I_mul (Θ : ℝ) :
    1 ≤ ‖1 - Complex.I * (Θ : ℂ)‖ := by
  rw [norm_one_sub_I_mul]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Θ])

private lemma norm_cexp_neg_I_mul_mul (u Θ : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ))‖ = 1 := by
  have hexp : -Complex.I * (u : ℂ) * (Θ : ℂ) = ((-u * Θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma norm_majorArc_integrand_le {m : ℕ} (hm : 2 ≤ m) (u Θ : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ m‖ ≤
      (1 + Θ ^ 2)⁻¹ := by
  rw [norm_div, norm_cexp_neg_I_mul_mul, norm_pow]
  have hsq : ‖1 - Complex.I * (Θ : ℂ)‖ ^ 2 = 1 + Θ ^ 2 := by
    rw [norm_one_sub_I_mul, Real.sq_sqrt (by positivity)]
  have hpow : 1 + Θ ^ 2 ≤ ‖1 - Complex.I * (Θ : ℂ)‖ ^ m := by
    rw [← hsq]
    exact pow_le_pow_right₀ (one_le_norm_one_sub_I_mul Θ) hm
  rw [one_div]
  exact inv_anti₀ (by positivity) hpow

private lemma integrable_majorArc_integrand {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    Integrable (fun Θ : ℝ ↦
      Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ m) := by
  have hcont : Continuous (fun Θ : ℝ ↦
      Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ m) := by
    refine (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).div ?_
      fun Θ ↦ pow_ne_zero m (one_sub_I_mul_ne_zero Θ)
    exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow m
  exact integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (norm_majorArc_integrand_le hm u))

private lemma hasDerivAt_cexp_div_one_sub_I_pow {d : ℕ} (hd : 1 ≤ d) (u Θ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) /
        ((Complex.I * (d : ℂ)) * (1 - Complex.I * (x : ℂ)) ^ d))
      (Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ (d + 1) -
        ((u : ℂ) / (d : ℂ)) *
          (Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ d)) Θ := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hId_ne : Complex.I * (d : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hd_ne
  let w : ℂ := 1 - Complex.I * (Θ : ℂ)
  have hw_ne : w ≠ 0 := one_sub_I_mul_ne_zero Θ
  have h1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)))
      (Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) * (-Complex.I * (u : ℂ))) Θ :=
    (hasDerivAt_const_mul_ofReal (-Complex.I * (u : ℂ)) Θ).cexp
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - Complex.I * (x : ℂ)) (-Complex.I) Θ := by
    have hs := (hasDerivAt_const Θ (1 : ℂ)).sub (hasDerivAt_const_mul_ofReal Complex.I Θ)
    rw [zero_sub] at hs
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - Complex.I * (x : ℂ)) ^ d)
      ((d : ℂ) * w ^ (d - 1) * (-Complex.I)) Θ :=
    hbase.pow d
  have hinv : HasDerivAt (fun x : ℝ ↦ ((1 - Complex.I * (x : ℂ)) ^ d)⁻¹)
      ((Complex.I * (d : ℂ)) / w ^ (d + 1)) Θ := by
    refine (hpow.inv (pow_ne_zero d hw_ne)).congr_deriv ?_
    have hsplit : w ^ d = w ^ (d - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [pow_succ w d, hsplit]
    field_simp [hw_ne]
  have hprod := (h1.mul hinv).div_const (Complex.I * (d : ℂ))
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]
      ring
  · change ((Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) * (-Complex.I * (u : ℂ)) * (w ^ d)⁻¹ +
        Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) * ((Complex.I * (d : ℂ)) / w ^ (d + 1))) /
        (Complex.I * (d : ℂ))) =
      Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / w ^ (d + 1) -
        ((u : ℂ) / (d : ℂ)) * (Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / w ^ d)
    rw [pow_succ w d]
    field_simp [hId_ne, hw_ne]
    ring

private lemma tendsto_cexp_div_one_sub_I_pow_zero {d : ℕ} (hd : 1 ≤ d) (u : ℝ)
    {l : Filter ℝ} (hl : Tendsto (fun Θ : ℝ ↦ |Θ|) l atTop) :
    Tendsto (fun Θ : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) /
      ((Complex.I * (d : ℂ)) * (1 - Complex.I * (Θ : ℂ)) ^ d)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hbound : Tendsto (fun Θ : ℝ ↦ ((d : ℝ) * |Θ|)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hl.const_mul_atTop hd_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [hl.eventually_gt_atTop 0] with Θ hΘ
  rw [norm_div, norm_cexp_neg_I_mul_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_natCast, norm_pow]
  have habs_le : |Θ| ≤ ‖1 - Complex.I * (Θ : ℂ)‖ := by
    rw [norm_one_sub_I_mul]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hpow_le : |Θ| ≤ ‖1 - Complex.I * (Θ : ℂ)‖ ^ d :=
    habs_le.trans (le_self_pow₀ (one_le_norm_one_sub_I_mul Θ) (by omega))
  rw [one_div]
  exact inv_anti₀ (mul_pos hd_pos hΘ) (mul_le_mul_of_nonneg_left hpow_le hd_pos.le)

private lemma integral_inv_one_sub_I_pow_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (∫ Θ : ℝ, (1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ (d + 1)) = 0 := by
  have hderiv : ∀ Θ : ℝ, HasDerivAt
      (fun x : ℝ ↦ Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) /
        ((Complex.I * (d : ℂ)) * (1 - Complex.I * (x : ℂ)) ^ d))
      ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ (d + 1)) Θ := by
    intro Θ
    simpa using hasDerivAt_cexp_div_one_sub_I_pow hd 0 Θ
  have hint : Integrable (fun Θ : ℝ ↦ (1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ (d + 1)) := by
    simpa using integrable_majorArc_integrand (by omega : 2 ≤ d + 1) 0
  have hbot := tendsto_cexp_div_one_sub_I_pow_zero hd 0 tendsto_abs_atBot_atTop
  have htop := tendsto_cexp_div_one_sub_I_pow_zero hd 0 tendsto_abs_atTop_atTop
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop

private lemma majorArcKernel_succ {d : ℕ} (hd : 2 ≤ d) (u : ℝ) :
    majorArcKernel (d + 1) u = ((u : ℂ) / (d : ℂ)) * majorArcKernel d u := by
  have hderiv := fun Θ : ℝ ↦ hasDerivAt_cexp_div_one_sub_I_pow (by omega : 1 ≤ d) u Θ
  have hint1 := integrable_majorArc_integrand (by omega : 2 ≤ d + 1) u
  have hint2 := integrable_majorArc_integrand hd u
  have hint := hint1.sub (hint2.const_mul ((u : ℂ) / (d : ℂ)))
  have hbot := tendsto_cexp_div_one_sub_I_pow_zero (by omega : 1 ≤ d) u tendsto_abs_atBot_atTop
  have htop := tendsto_cexp_div_one_sub_I_pow_zero (by omega : 1 ≤ d) u tendsto_abs_atTop_atTop
  have h0 := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self, integral_sub hint1 (hint2.const_mul _), integral_const_mul, sub_eq_zero] at h0
  exact h0

private lemma hasDerivAt_majorArcKernel_three (u₀ : ℝ) :
    HasDerivAt (majorArcKernel 3) (majorArcKernel 2 u₀ - majorArcKernel 3 u₀) u₀ := by
  let F : ℝ → ℝ → ℂ := fun u Θ ↦
    Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ 3
  let F' : ℝ → ℝ → ℂ := fun u Θ ↦
    (-Complex.I * (Θ : ℂ)) * Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) /
      (1 - Complex.I * (Θ : ℂ)) ^ 3
  have hmeas : ∀ u : ℝ, AEStronglyMeasurable (F u) volume :=
    fun u ↦ (integrable_majorArc_integrand (by decide : 2 ≤ 3) u).aestronglyMeasurable
  have hF'_eq : ∀ u Θ : ℝ,
      F' u Θ = Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ 2 -
        Complex.exp (-Complex.I * (u : ℂ) * (Θ : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ 3 := by
    intro u Θ
    have hw_ne := one_sub_I_mul_ne_zero Θ
    simp only [F']
    field_simp [hw_ne]
    ring
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume := by
    have hsub := (integrable_majorArc_integrand (by decide : 2 ≤ 2) u₀).sub
      (integrable_majorArc_integrand (by decide : 2 ≤ 3) u₀)
    exact hsub.aestronglyMeasurable.congr (Eventually.of_forall fun Θ ↦ (hF'_eq u₀ Θ).symm)
  have hbound : ∀ Θ u : ℝ, ‖F' u Θ‖ ≤ (1 + Θ ^ 2)⁻¹ := by
    intro Θ u
    simp only [F']
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_cexp_neg_I_mul_mul, mul_one, norm_pow]
    have habs : |Θ| ≤ ‖1 - Complex.I * (Θ : ℂ)‖ := by
      rw [norm_one_sub_I_mul]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    have hsq : ‖1 - Complex.I * (Θ : ℂ)‖ ^ 2 = 1 + Θ ^ 2 := by
      rw [norm_one_sub_I_mul, Real.sq_sqrt (by positivity)]
    have hpos1 : 0 < ‖1 - Complex.I * (Θ : ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_one_sub_I_mul Θ)
    rw [show ‖1 - Complex.I * (Θ : ℂ)‖ ^ 3 =
        ‖1 - Complex.I * (Θ : ℂ)‖ * (1 + Θ ^ 2) by rw [← hsq]; ring]
    calc |Θ| / (‖1 - Complex.I * (Θ : ℂ)‖ * (1 + Θ ^ 2))
        ≤ ‖1 - Complex.I * (Θ : ℂ)‖ / (‖1 - Complex.I * (Θ : ℂ)‖ * (1 + Θ ^ 2)) :=
          div_le_div_of_nonneg_right habs (by positivity)
      _ = (1 + Θ ^ 2)⁻¹ := by
          rw [div_mul_eq_div_div, div_self hpos1.ne', one_div]
  have hdiff : ∀ Θ u : ℝ, HasDerivAt (F · Θ) (F' u Θ) u := by
    intro Θ u
    have hlin : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ) * (Θ : ℂ))
        (-Complex.I * (Θ : ℂ)) u :=
      (hasDerivAt_const_mul_ofReal (-Complex.I * (Θ : ℂ)) u).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by ring)
    exact (hlin.cexp.div_const ((1 - Complex.I * (Θ : ℂ)) ^ 3)).congr_deriv
      (by simp only [F']; ring)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hmeas) (integrable_majorArc_integrand (by decide : 2 ≤ 3) u₀)
    hF'_meas (Eventually.of_forall fun Θ u _ ↦ hbound Θ u) integrable_inv_one_add_sq
    (Eventually.of_forall fun Θ u _ ↦ hdiff Θ u)).2
  have hint_eq : (∫ Θ : ℝ, F' u₀ Θ) = majorArcKernel 2 u₀ - majorArcKernel 3 u₀ := by
    simp_rw [hF'_eq u₀]
    exact integral_sub (integrable_majorArc_integrand (by decide : 2 ≤ 2) u₀)
      (integrable_majorArc_integrand (by decide : 2 ≤ 3) u₀)
  exact hint_eq ▸ hparam

private lemma majorArcKernel_three_eq_const_mul {u : ℝ} (hu : 0 < u) :
    majorArcKernel 3 u =
      (Complex.exp 1 * majorArcKernel 3 1) * (u : ℂ) ^ 2 * Complex.exp (-(u : ℂ)) := by
  let g : ℝ → ℂ := fun x ↦ ((x : ℂ) ^ 2)⁻¹ * Complex.exp (x : ℂ) * majorArcKernel 3 x
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      refine ((hasDerivAt_ofReal x).pow 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    have hinv : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) ^ 2)⁻¹) (-2 / (x : ℂ) ^ 3) x := by
      refine (hpow.inv (pow_ne_zero 2 hx_ne)).congr_deriv ?_
      field_simp [hx_ne]
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (y : ℂ)) (Complex.exp (x : ℂ)) x := by
      refine (hasDerivAt_ofReal x).cexp.congr_deriv ?_
      rw [mul_one]
    have hpre := hinv.mul hexp
    have hI3 := hasDerivAt_majorArcKernel_three x
    have hrec : majorArcKernel 2 x = (2 / (x : ℂ)) * majorArcKernel 3 x := by
      have h3 := majorArcKernel_succ (by decide : 2 ≤ 2) x
      push_cast at h3
      rw [h3]
      field_simp [hx_ne]
    refine ((hpre.mul hI3).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.mul_apply, hrec]
    field_simp [hx_ne]
    ring
  have hconst : g u = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hg_deriv x hx).deriv) hu zero_lt_one
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hg1 : g 1 = Complex.exp 1 * majorArcKernel 3 1 := by simp [g]
  rw [hg1] at hconst
  calc majorArcKernel 3 u
      = g u * (u : ℂ) ^ 2 * Complex.exp (-(u : ℂ)) := by
          simp only [g, Complex.exp_neg]
          field_simp [hu_ne, Complex.exp_ne_zero]
    _ = (Complex.exp 1 * majorArcKernel 3 1) * (u : ℂ) ^ 2 * Complex.exp (-(u : ℂ)) := by
          rw [hconst]

private lemma integrableOn_Ioi_exp_neg :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u := by
    intro u _
    exact (((hasDerivAt_id' u).neg.exp).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp only [Pi.neg_apply]; ring)
  exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ ↦ (Real.exp_pos _).le)
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)

private lemma integral_Ioi_sq_mul_exp_neg_two :
    (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-2 * u)) = 1 / 4 := by
  let P : ℝ → ℝ := fun u ↦ -(u ^ 2 / 2 + u / 2 + 1 / 4) * Real.exp (-2 * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt P (u ^ 2 * Real.exp (-2 * u)) u := by
    intro u _
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2 + x / 2 + 1 / 4)) (-(u + 1 / 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have h2 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) u := (hasDerivAt_id' u).div_const 2
      exact ((((h1.div_const 2).add h2).add_const (1 / 4)).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * u) * (-2)) u :=
      (((hasDerivAt_id' u).const_mul (-2)).exp).congr_deriv (by ring)
    exact ((hpoly.mul hexp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have htend : Tendsto P atTop (𝓝 0) := by
    have ht : ∀ n : ℕ, Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-2 * u)) atTop (𝓝 0) := by
      intro n
      have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2))
      have hmul := hcomp.const_mul (((2 : ℝ) ^ n)⁻¹)
      rw [mul_zero] at hmul
      refine hmul.congr fun u ↦ ?_
      simp only [Function.comp_apply, id_eq]
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
      rw [mul_pow, show -(2 * u) = -2 * u by ring]
      field_simp [h2n]
    have hsum : Tendsto (fun u : ℝ ↦
        -(1 / 2 : ℝ) * (u ^ 2 * Real.exp (-2 * u)) -
          (1 / 2 : ℝ) * (u ^ 1 * Real.exp (-2 * u)) -
          (1 / 4 : ℝ) * (u ^ 0 * Real.exp (-2 * u))) atTop (𝓝 0) := by
      simpa using (((ht 2).const_mul (-(1 / 2 : ℝ))).sub ((ht 1).const_mul (1 / 2 : ℝ))).sub
        ((ht 0).const_mul (1 / 4 : ℝ))
    exact hsum.congr fun u ↦ by simp only [P, pow_one, pow_zero]; ring
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-2 * u)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun u _ ↦ by positivity) htend
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [P]
  norm_num

private lemma integral_Ioi_cexp_neg_one_add_I_mul (Θ : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(1 + Complex.I * (Θ : ℂ)) * (u : ℂ))) =
      (1 + Complex.I * (Θ : ℂ))⁻¹ := by
  let w : ℂ := 1 + Complex.I * (Θ : ℂ)
  have hw_ne : w ≠ 0 := one_add_I_mul_ne_zero Θ
  let G : ℝ → ℂ := fun u ↦ -Complex.exp (-w * (u : ℂ)) / w
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt G (Complex.exp (-w * (u : ℂ))) u := by
    intro u _
    have hlin := hasDerivAt_const_mul_ofReal (-w) u
    exact ((hlin.cexp.neg.div_const w).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by field_simp [hw_ne])
  have htend : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : ∀ u : ℝ, (-w * (u : ℂ)).re = -u := fun u ↦ by simp [w, Complex.mul_re]
    have hnormG : ∀ u : ℝ, ‖G u‖ = Real.exp (-u) / ‖w‖ := fun u ↦ by
      simp only [G, norm_div, norm_neg, Complex.norm_exp, hre]
    simp_rw [hnormG]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.div_const ‖w‖
  have hint : IntegrableOn (fun u : ℝ ↦ Complex.exp (-w * (u : ℂ))) (Set.Ioi 0) := by
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-w * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine integrableOn_Ioi_exp_neg.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Complex.norm_exp]
    have hre : (-w * (u : ℂ)).re = -u := by simp [w, Complex.mul_re]
    rw [hre]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [G, w, div_eq_mul_inv]

private lemma cexp_one_mul_majorArcKernel_three_one :
    Complex.exp 1 * majorArcKernel 3 1 = (Real.pi : ℂ) := by
  let C : ℂ := Complex.exp 1 * majorArcKernel 3 1
  let Φ : ℝ → ℝ → ℂ := fun u Θ ↦
    Complex.exp (-(1 + Complex.I * (Θ : ℂ)) * (u : ℂ)) / (1 - Complex.I * (Θ : ℂ)) ^ 3
  have hlhs : (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * majorArcKernel 3 u) = C / 4 := by
    have hcongr : EqOn (fun u : ℝ ↦ Complex.exp (-(u : ℂ)) * majorArcKernel 3 u)
        (fun u : ℝ ↦ C * ((u ^ 2 * Real.exp (-2 * u) : ℝ) : ℂ)) (Set.Ioi 0) := by
      intro u hu
      dsimp only
      rw [majorArcKernel_three_eq_const_mul hu]
      push_cast
      calc Complex.exp (-(u : ℂ)) * (C * (u : ℂ) ^ 2 * Complex.exp (-(u : ℂ)))
          = C * ((u : ℂ) ^ 2 * (Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ)))) := by ring
        _ = C * ((u : ℂ) ^ 2 * Complex.exp (-2 * (u : ℂ))) := by
            rw [← Complex.exp_add]; congr 3; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_complex_ofReal, integral_Ioi_sq_mul_exp_neg_two]
    push_cast
    ring
  have hΦ_pull : ∀ u : ℝ,
      Complex.exp (-(u : ℂ)) * majorArcKernel 3 u = ∫ Θ : ℝ, Φ u Θ := by
    intro u
    rw [majorArcKernel, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Θ ↦ ?_)
    simp only [Φ]
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hΦ_int : Integrable (Function.uncurry Φ)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hprod_dom := integrableOn_Ioi_exp_neg.mul_prod integrable_inv_one_add_sq
    have hcont : Continuous (Function.uncurry Φ) := by
      refine (Complex.continuous_exp.comp ?_).div ?_
        fun p ↦ pow_ne_zero 3 (one_sub_I_mul_ne_zero p.2)
      · exact (continuous_const.add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg.mul
          (Complex.continuous_ofReal.comp continuous_fst)
      · exact (continuous_const.sub
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).pow 3
    refine hprod_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, Φ, norm_div, Complex.norm_exp, norm_pow]
    have hre : (-(1 + Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)).re = -p.1 := by
      simp [Complex.mul_re]
    have hsq : ‖1 - Complex.I * (p.2 : ℂ)‖ ^ 2 = 1 + p.2 ^ 2 := by
      rw [norm_one_sub_I_mul, Real.sq_sqrt (by positivity)]
    have hpow : 1 + p.2 ^ 2 ≤ ‖1 - Complex.I * (p.2 : ℂ)‖ ^ 3 := by
      rw [← hsq]
      exact pow_le_pow_right₀ (one_le_norm_one_sub_I_mul p.2) (by decide : 2 ≤ 3)
    rw [hre, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (Real.exp_pos _).le
  have hrhs : (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * majorArcKernel 3 u) =
      (Real.pi : ℂ) / 4 := by
    simp_rw [hΦ_pull]
    rw [integral_integral_swap hΦ_int]
    have hinner : ∀ Θ : ℝ,
        (∫ u in Set.Ioi (0 : ℝ), Φ u Θ) =
          (1 / 2 : ℂ) * ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ 3) +
          (1 / 4 : ℂ) * ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ 2) +
          (1 / 4 : ℂ) * (((1 + Θ ^ 2)⁻¹ : ℝ) : ℂ) := by
      intro Θ
      simp only [Φ, div_eq_mul_inv]
      rw [integral_mul_const, integral_Ioi_cexp_neg_one_add_I_mul]
      have hw1 := one_sub_I_mul_ne_zero Θ
      have hw2 := one_add_I_mul_ne_zero Θ
      have hprod_eq : ((1 + Θ ^ 2 : ℝ) : ℂ) =
          (1 - Complex.I * (Θ : ℂ)) * (1 + Complex.I * (Θ : ℂ)) := by
        push_cast
        calc 1 + (Θ : ℂ) ^ 2 = 1 - Complex.I ^ 2 * (Θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
          _ = (1 - Complex.I * (Θ : ℂ)) * (1 + Complex.I * (Θ : ℂ)) := by ring
      rw [Complex.ofReal_inv, hprod_eq, ← one_div]
      field_simp [hw1, hw2]
      ring
    simp_rw [hinner]
    have hi1 : Integrable (fun Θ : ℝ ↦
        (1 / 2 : ℂ) * ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ 3)) := by
      refine ((integrable_majorArc_integrand (by decide : 2 ≤ 3) 0).const_mul (1 / 2 : ℂ)).congr
        (Eventually.of_forall fun Θ ↦ by simp)
    have hi2 : Integrable (fun Θ : ℝ ↦
        (1 / 4 : ℂ) * ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ 2)) := by
      refine ((integrable_majorArc_integrand (by decide : 2 ≤ 2) 0).const_mul (1 / 4 : ℂ)).congr
        (Eventually.of_forall fun Θ ↦ by simp)
    have hi12 : Integrable (fun Θ : ℝ ↦
        (1 / 2 : ℂ) * ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ 3) +
        (1 / 4 : ℂ) * ((1 : ℂ) / (1 - Complex.I * (Θ : ℂ)) ^ 2)) := hi1.add hi2
    have hi3 : Integrable (fun Θ : ℝ ↦ (1 / 4 : ℂ) * (((1 + Θ ^ 2)⁻¹ : ℝ) : ℂ)) :=
      integrable_inv_one_add_sq.ofReal.const_mul (1 / 4 : ℂ)
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_inv_one_sub_I_pow_eq_zero (by decide : 1 ≤ 2),
      integral_inv_one_sub_I_pow_eq_zero (by decide : 1 ≤ 1),
      integral_complex_ofReal, integral_univ_inv_one_add_sq]
    ring
  have hC4 : C / 4 = (Real.pi : ℂ) / 4 := hlhs.symm.trans hrhs
  calc C = (C / 4) * 4 := by ring
    _ = ((Real.pi : ℂ) / 4) * 4 := by rw [hC4]
    _ = (Real.pi : ℂ) := by ring

private lemma majorArcKernel_eq_closed_form (d : ℕ) {u : ℝ} (hu : 0 < u) :
    majorArcKernel (d + 2) u =
      2 * (Real.pi : ℂ) * (u : ℂ) ^ (d + 1) /
        (((d + 1).factorial : ℂ) * Complex.exp (u : ℂ)) := by
  induction d with
  | zero =>
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have h3 := majorArcKernel_three_eq_const_mul hu
    rw [cexp_one_mul_majorArcKernel_three_one] at h3
    have hrec := majorArcKernel_succ (by decide : 2 ≤ 2) u
    rw [h3] at hrec
    push_cast at hrec ⊢
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
    rw [Complex.exp_neg] at hrec
    have hmul := congrArg (fun z : ℂ ↦ z * (2 / (u : ℂ))) hrec
    rw [show (u : ℂ) / 2 * majorArcKernel 2 u * (2 / (u : ℂ)) = majorArcKernel 2 u by
      field_simp [hu_ne]] at hmul
    rw [← hmul]
    field_simp [hu_ne, Complex.exp_ne_zero]
  | succ d ih =>
    rw [show d + 1 + 2 = (d + 2) + 1 by omega, majorArcKernel_succ (by omega : 2 ≤ d + 2) u, ih]
    have hfac : (d + 1 + 1).factorial = (d + 2) * (d + 1).factorial := by
      rw [show d + 1 + 1 = (d + 1) + 1 by omega, Nat.factorial_succ]
    have hd2_ne : ((d + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (((d + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, Nat.cast_mul, show d + 1 + 1 = (d + 1) + 1 by omega, pow_succ]
    field_simp [hd2_ne, hfac_ne, Complex.exp_ne_zero]
    ring

/-- **Fourier--Laplace major-arc kernel integral**: for every integer $k \ge 2$,
$\int_{-\infty}^{\infty} \frac{e^{-ik\Theta}}{(1 - i\Theta)^k}\, d\Theta =
\frac{2\pi k^{k-1}}{e^k \, \Gamma(k)}$. -/
theorem integral_majorArc_kernel {k : ℕ} (hk : 2 ≤ k) :
    (∫ Θ : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (Θ : ℂ)) /
      (1 - Complex.I * (Θ : ℂ)) ^ k) =
      ((2 * Real.pi * (k : ℝ) ^ (k - 1)) / (Real.exp (k : ℝ) * Real.Gamma (k : ℝ)) : ℂ) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  have hk_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  change majorArcKernel (d + 2) ((d + 2 : ℕ) : ℝ) = _
  rw [majorArcKernel_eq_closed_form d hk_pos]
  have hgamma : Real.Gamma ((d + 2 : ℕ) : ℝ) = ((d + 1).factorial : ℝ) := by
    rw [show ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [show d + 2 - 1 = d + 1 by omega, hgamma]
  push_cast
  ring

/-! ### Ramanujan trigonometric-sum Dirichlet series at even integers -/

/-- Coprime root-of-unity expansion of Ramanujan's sum on $\{1, \dots, q\}$: for $q \ge 1$ and
$n \in \mathbb{N}$,
$c_q(n) = \sum_{p \in \{1, \dots, q\},\, \gcd(p, q) = 1} e^{2\pi i n p / q}$. -/
theorem intRamanujanSum_eq_sum_Icc_coprime_cexp {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (ZMod.intRamanujanSum q (n : ℤ) : ℂ) =
      ∑ p ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p : ℂ) / (q : ℂ)) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hfilter : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    rw [hfilter, Finset.sum_singleton, ZMod.intRamanujanSum_one_left, Int.cast_one]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((1 : ℕ) : ℂ) / ((1 : ℕ) : ℂ) =
        ((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  · have _ : NeZero q := ⟨by omega⟩
    rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_coprime]
    have hset : (Finset.range q).filter (Nat.Coprime · q) =
        (Finset.Icc 1 q).filter (Nat.Coprime · q) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      refine ⟨fun ⟨hpq, hcop⟩ ↦ ⟨⟨?_, by omega⟩, hcop⟩, fun ⟨⟨hp1, hpq⟩, hcop⟩ ↦ ⟨?_, hcop⟩⟩
      · rcases eq_or_ne p 0 with rfl | hp0
        · rw [Nat.coprime_zero_left] at hcop; omega
        · omega
      · rcases eq_or_lt_of_le hpq with rfl | hlt
        · rw [Nat.coprime_self] at hcop; omega
        · exact hlt
    rw [hset]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Int.cast_natCast (R := ZMod q) p, ← Int.cast_mul, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring

/-- Conjugate-symmetric coprime exponential expansion of Ramanujan's sum on $\{1, \dots, q\}$:
for $q \ge 1$ and $n \in \mathbb{N}$,
$c_q(n) = \sum_{p \in \{1, \dots, q\},\, \gcd(p, q) = 1} e^{-2\pi i n p / q}$. -/
theorem intRamanujanSum_eq_sum_Icc_coprime_cexp_neg {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (ZMod.intRamanujanSum q (n : ℤ) : ℂ) =
      ∑ p ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p : ℂ) / (q : ℂ)) := by
  have hconj := congrArg (starRingEnd ℂ) (intRamanujanSum_eq_sum_Icc_coprime_cexp hq n)
  rw [map_intCast, map_sum] at hconj
  refine hconj.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

/-- **Ramanujan trigonometric-sum Dirichlet series** at $2k$: for integers $k \ge 1$ and $n \ge 1$,
$\sum_{q=1}^\infty \frac{c_q(n)}{q^{2k}} = \frac{\sigma_{-2k+1}(n)}{\zeta(2k)}$. -/
theorem hasSum_ramanujanSum_div_pow_two_mul {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun q : ℕ+ ↦ (ZMod.intRamanujanSum (q : ℕ) (n : ℤ) : ℝ) / ((q : ℕ) : ℝ) ^ (2 * k))
      (realSigma (-(2 * (k : ℝ)) + 1) n / realZeta (2 * (k : ℝ))) := by
  have ha : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_real : 1 < 2 * (k : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hs : 1 < (((2 * (k : ℝ) : ℝ) : ℂ)).re := by simpa using hs_real
  have hc := ZMod.hasSum_ramanujanSum_div_cpow_left ha hs
  have hsigma : ArithmeticFunction.complexSigma (1 - ((2 * (k : ℝ) : ℝ) : ℂ)) (n : ℤ).natAbs =
      (realSigma (-(2 * (k : ℝ)) + 1) n : ℂ) := by
    rw [Int.natAbs_natCast, ArithmeticFunction.complexSigma_apply, realSigma_def,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (1 : ℂ) - ((2 * (k : ℝ) : ℝ) : ℂ) = ((-(2 * (k : ℝ)) + 1 : ℝ) : ℂ) by
      push_cast; ring,
      show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (Nat.cast_nonneg d)]
  have hzeta : riemannZeta ((2 * (k : ℝ) : ℝ) : ℂ) = (realZeta (2 * (k : ℝ)) : ℂ) :=
    (ofReal_realZeta hs_real).symm
  rw [hsigma, hzeta, ← Complex.ofReal_div] at hc
  refine Complex.hasSum_ofReal.mp (hc.congr_fun fun q ↦ ?_)
  have _ : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  rw [ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
  have hpow : ((q : ℕ) : ℂ) ^ ((2 * (k : ℝ) : ℝ) : ℂ) = (((q : ℕ) : ℝ) ^ (2 * k) : ℂ) := by
    rw [show ((2 * (k : ℝ) : ℝ) : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
    push_cast
    rfl
  rw [hpow]
  push_cast
  rfl

/-- Infinite-series (`∑'`) form of Ramanujan's trigonometric-sum Dirichlet series at $2k$ for
$k \ge 1$ and $n \ge 1$. -/
theorem tsum_ramanujanSum_div_pow_two_mul {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑' q : ℕ+, (ZMod.intRamanujanSum (q : ℕ) (n : ℤ) : ℝ) / ((q : ℕ) : ℝ) ^ (2 * k)) =
      realSigma (-(2 * (k : ℝ)) + 1) n / realZeta (2 * (k : ℝ)) :=
  (hasSum_ramanujanSum_div_pow_two_mul hk hn).tsum_eq

/-- Exact $k = 1$ Ramanujan-series identity $\alpha(n, 1) = \zeta(2) \sum_{q=1}^\infty c_q(n) / q^2$
for $n \ge 1$. -/
theorem alpha_one_eq_realZeta_two_mul_tsum_ramanujanSum {n : ℕ} (hn : 1 ≤ n) :
    alpha n 1 =
      realZeta 2 * ∑' q : ℕ+, (ZMod.intRamanujanSum (q : ℕ) (n : ℤ) : ℝ) / ((q : ℕ) : ℝ) ^ 2 := by
  have htsum := tsum_ramanujanSum_div_pow_two_mul (k := 1) le_rfl hn
  simp only [mul_one, Nat.cast_one] at htsum
  rw [htsum, show -(2 : ℝ) + 1 = -1 by ring, realSigma_neg_one hn, ← alpha_one hn,
    mul_div_cancel₀ _ (realZeta_ne_zero one_lt_two)]

end Papers.arxiv_2601_18599
