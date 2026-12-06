module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25950.Bump
public import Papers.arxiv_2607_25950.WeakKoopman

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.CountablyCompact
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Fourier/Parseval Kernel Analysis, Bump Cosine Moments, and Gram Nullspace

This module formalizes the Fourier/Parseval test-function kernel analysis, polynomial bump cosine
moments $C_m$, quadratic high-frequency decay, smoothed periodic correlation $\bar{\psi}(t)$,
Fourier uniqueness and finite-band zero rigidity, a smooth compactly supported $L^2$ counterexample
to the unrestricted infinite-zeros claim, and the continuous-time Gram-matrix nullspace
characterization from Section 2.1 of Christopher W. Curtis and David M. Bortz, *Weak-form Extended
Dynamic Mode Decomposition* (`arXiv:2607.25950v1`):

1. **Bump cosine moments and Fourier-mode pairing**: cosine moments `wedmdCosineMoment`
   ($C_m = \int_{-1}^1 \cos(\pi m r \tau / t_f)\,(1 - \tau^2)^p\,d\tau$), index parity, strict
   positivity at $m = 0$ for $0 \le p$, exact complex-exponential and `AddCircle` Fourier-monomial
   pairings against `wedmdTestFunc`, closed-form $p = 1$ evaluation and exact zero locus
   $\tan(\pi m r / t_f) = \pi m r / t_f$ for $m \ne 0$, and low-frequency strict positivity when
   $r / t_f = 1 / M$ and $|m| < M / 2$.
2. **Quadratic $O(1/m^2)$ decay, Parseval $\ell^2(\mathbb{Z})$ identity, and smoothed correlation**:
   explicit $O(1 / m^2)$ bound on `wedmdCosineMoment` for all real $p \ge 1$, square
   summability $\sum_{m \in \mathbb{Z}} C_m^2 < \infty$, orthonormal $L^2([0, t_f])$ Fourier
   coefficients `wedmdFourierCoeff` ($\hat{g}_m = \sqrt{t_f}\,\mathrm{fourierCoeffOn}\;g\;m$) with
   Parseval norm-square identity, absolute summability of $(\hat{g}_m C_m)_{m \in \mathbb{Z}}$, and
   the continuous $t_f$-periodic smoothed correlation `wedmdFourierSmoothed` ($\bar{\psi}(t)$)
   satisfying $\int_0^{t_f} g(t)\,\psi_{p,r,c}(t)\,dt = \bar{\psi}(c)$ for every
   $g \in L^2([0, t_f])$ and $c \in [r/2, t_f - r/2]$.
3. **Fourier uniqueness, finite-band zero rigidity, $L^2$ counterexample, and Gram nullspace**:
   exact Fourier coefficients of $\bar{\psi}$, equivalence between identical vanishing of
   $\bar{\psi}$ on $[0, t_f]$ (or on a dense subset) and $\hat{g}_m C_m = 0$ for all $m \in
   \mathbb{Z}$, real-analytic identity-principle rigidity when $\hat{g}$ has finite support and
   $\bar{\psi}$ has infinitely many zeros on $[0, t_f]$, a smooth $C^1$ compactly supported
   counterexample in $L^2([0, t_f])$ refuting the unrestricted infinite-zeros assertion, and the
   continuous-time Gram nullspace characterizations for `wedmdGramMatrix`.

## Main declarations

- `wedmdCosineMoment`, `wedmdCosineMoment_neg`, `wedmdCosineMoment_zero_eq`,
  `wedmdCosineMoment_zero_pos`, `integral_fourierMode_mul_wedmdTestFunc`,
  `integral_fourier_mul_wedmdTestFunc`.
- `wedmdCosineMoment_one_zero`, `wedmdCosineMoment_one_eq`, `wedmdCosineMoment_one_eq_zero_iff`,
  `wedmdCosineMoment_pos_of_abs_freq_le_pi_div_two`, `wedmdCosineMoment_pos_of_abs_lt_half`,
  `wedmdCosineMoment_ne_zero_of_abs_lt_half`.
- `abs_wedmdCosineMoment_le_div_sq`, `summable_sq_wedmdCosineMoment`, `wedmdFourierCoeff`,
  `wedmdFourierCoeff_eq_integral`, `hasSum_norm_sq_wedmdFourierCoeff`,
  `summable_norm_sq_wedmdFourierCoeff`, `tsum_norm_sq_wedmdFourierCoeff`,
  `summable_norm_wedmdFourierCoeff_mul_cosineMoment`.
- `wedmdFourierSmoothed`, `continuous_wedmdFourierSmoothed`, `periodic_wedmdFourierSmoothed`,
  `integral_mul_wedmdTestFunc_eq_wedmdFourierSmoothed`.
- `fourierCoeffOn_wedmdFourierSmoothed`, `eqOn_zero_wedmdFourierSmoothed_iff`,
  `wedmdFourierCoeff_mul_cosineMoment_eq_zero_of_dense`,
  `finiteBand_wedmdFourierSmoothed_infinite_zeros`,
  `wedmdFourierSmoothed_infinite_zeros_counterexample`, `wedmdGramMatrix_mulVec_eq_zero_iff`,
  `wedmdGramMatrix_testFunc_mulVec_eq_zero_iff`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.1, cosine moments $C_m$ and Fourier-mode test-function pairing (ll. 231–237):
  `wedmdCosineMoment`, `wedmdCosineMoment_neg`, `wedmdCosineMoment_zero_eq`,
  `wedmdCosineMoment_zero_pos`, `integral_fourierMode_mul_wedmdTestFunc`,
  `integral_fourier_mul_wedmdTestFunc`.
- Section 2.1, $p = 1$ zero condition $\tan(\pi m r / t_f) = \pi m r / t_f$ and low-frequency
  nonvanishing for $r / t_f = 1 / M$, $|m| < M / 2$ (ll. 244–249):
  `wedmdCosineMoment_one_zero`, `wedmdCosineMoment_one_zero_ne_zero`,
  `wedmdCosineMoment_one_eq`, `wedmdCosineMoment_one_eq_zero_iff`,
  `wedmdCosineMoment_pos_of_abs_freq_le_pi_div_two`,
  `wedmdCosineMoment_pos_of_abs_lt_half`, `wedmdCosineMoment_ne_zero_of_abs_lt_half`.
- Section 2.1, Parseval expansion, absolute summability of $\hat{g}_m C_m$ for $p \ge 1$, and
  continuous $t_f$-periodic smoothed correlation $\bar{\psi}(t)$ (ll. 230–242):
  `abs_wedmdCosineMoment_le_div_sq`, `summable_sq_wedmdCosineMoment`, `wedmdFourierCoeff`,
  `wedmdFourierCoeff_eq_integral`, `hasSum_norm_sq_wedmdFourierCoeff`,
  `summable_norm_sq_wedmdFourierCoeff`, `tsum_norm_sq_wedmdFourierCoeff`,
  `summable_norm_wedmdFourierCoeff_mul_cosineMoment`, `wedmdFourierSmoothed`,
  `continuous_wedmdFourierSmoothed`, `periodic_wedmdFourierSmoothed`,
  `integral_mul_wedmdTestFunc_eq_wedmdFourierSmoothed`.
- Section 2.1, zero locus of $\bar{\psi}(t)$ on $[0, t_f]$ and continuous-time Gram nullspace
  $G w = 0$ (ll. 242, 250–254): `fourierCoeffOn_wedmdFourierSmoothed`,
  `eqOn_zero_wedmdFourierSmoothed_iff`, `wedmdFourierCoeff_mul_cosineMoment_eq_zero_of_dense`,
  `finiteBand_wedmdFourierSmoothed_infinite_zeros`,
  `wedmdFourierSmoothed_infinite_zeros_counterexample`,
  `wedmdGramMatrix_mulVec_eq_zero_iff`, `wedmdGramMatrix_testFunc_mulVec_eq_zero_iff`.

## Formalization Notes

- In `arXiv:2607.25950v1`, Section 2.1 (p. 5, ll. 232, 240), the summation lower limit is written
  typographically as $\sum_{m-\infty}^{\infty}$ for $\sum_{m=-\infty}^{\infty}$.
- In `arXiv:2607.25950v1`, Section 2.1 (p. 5, l. 242), the prose states that for $g \in
  L^2([0, t_f])$ and $p \ge 1$, having $\bar{\psi}(t)$ possess infinitely many zeros on $[0, t_f]$
  "is only possible if $\hat{g}_m C_m = 0$ for all $m \in \mathbb{Z}$." Because $\bar{\psi}(c) =
  \int_0^{t_f} g(t)\,\psi_{p,r,c}(t)\,dt$ on $[r/2, t_f - r/2]$ and $\psi_{p,r,c}$ is compactly
  supported rather than real-analytic, a nonzero smooth function $g \in L^2([0, t_f])$ supported in
  a proper subinterval of $(0, t_f)$ produces an entire subinterval of zeros of $\bar{\psi}$ while
  $\hat{g}_0 C_0 \ne 0$ (`wedmdFourierSmoothed_infinite_zeros_counterexample`). The conclusion
  $\hat{g}_m C_m = 0$ for all $m \in \mathbb{Z}$ holds when $\bar{\psi}$ vanishes on a dense subset
  of $[0, t_f]$ (`wedmdFourierCoeff_mul_cosineMoment_eq_zero_of_dense`) or when $g$ has finitely
  many nonzero Fourier modes so that $\bar{\psi}$ is real-analytic
  (`finiteBand_wedmdFourierSmoothed_infinite_zeros`).
-/

public section

namespace Papers.arxiv_2607_25950

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Matrix Real Topology

/-! ### 1. Bump cosine moments $C_m$, Fourier-mode pairing, $p = 1$ zeros, and low-frequency sign -/

section CosineMoments

/-- Polynomial bump cosine moment
$C_m = \int_{-1}^1 \cos(\pi m r \tau / t_f)\,(1 - \tau^2)^p\,d\tau$ governing the $m$-th Fourier
mode response of the rescaled WEDMD test function $\psi_{p,r,c}$ on $[0, t_f]$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdCosineMoment (tf r p : ℝ) (m : ℤ) : ℝ :=
  ∫ τ in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * r * τ / tf) * (1 - τ ^ 2) ^ p

theorem wedmdCosineMoment_def (tf r p : ℝ) (m : ℤ) :
    wedmdCosineMoment tf r p m =
      ∫ τ in (-1 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * r * τ / tf) * (1 - τ ^ 2) ^ p := by rfl

@[simp, grind =]
theorem wedmdCosineMoment_neg (tf r p : ℝ) (m : ℤ) :
    wedmdCosineMoment tf r p (-m) = wedmdCosineMoment tf r p m := by
  rw [wedmdCosineMoment_def, wedmdCosineMoment_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [Int.cast_neg, show Real.pi * -(m : ℝ) * r * τ / tf = -(Real.pi * (m : ℝ) * r * τ / tf) by
    ring, Real.cos_neg]

/-- At frequency $m = 0$, the bump cosine moment equals the reference bump mass
$\int_{-1}^1 \tilde{\psi}_p(\tau)\,d\tau$. -/
theorem wedmdCosineMoment_zero_eq (tf r p : ℝ) :
    wedmdCosineMoment tf r p 0 = ∫ τ in (-1 : ℝ)..1, wedmdRefBump p τ := by
  rw [wedmdCosineMoment_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
  rw [Int.cast_zero, mul_zero, zero_mul, zero_mul, zero_div, Real.cos_zero, one_mul,
    wedmdRefBump_of_mem_Icc hτ]

/-- For $0 \le p$, the zero-frequency cosine moment $C_0$ is strictly positive. -/
theorem wedmdCosineMoment_zero_pos (tf r : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    0 < wedmdCosineMoment tf r p 0 := by
  rw [wedmdCosineMoment_zero_eq]
  exact integral_wedmdRefBump_pos hp

private lemma integral_odd_on_symm {f : ℝ → ℝ} (hodd : ∀ τ : ℝ, f (-τ) = -f τ) :
    ∫ τ in (-1 : ℝ)..1, f τ = 0 := by
  have hcomp : ∫ τ in (-1 : ℝ)..1, f (-τ) = ∫ τ in (-1 : ℝ)..1, f τ := by
    simp [intervalIntegral.integral_comp_neg]
  have hneg : ∫ τ in (-1 : ℝ)..1, f (-τ) = -∫ τ in (-1 : ℝ)..1, f τ := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

private lemma continuousOn_one_sub_sq_rpow {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun τ : ℝ ↦ (1 - τ ^ 2) ^ p) (Set.Icc (-1 : ℝ) 1) :=
  (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun _ _ ↦ Or.inr hp

/-- **Exact complex-exponential pairing with a rescaled bump test function.** Whenever $0 < r$,
$0 < p$, and $[c - r/2, c + r/2] \subseteq [0, t_f]$ (so in particular $0 < r \le t_f$),
$\int_0^{t_f} e^{2\pi i m t / t_f}\,\psi_{p,r,c}(t)\,dt =
\frac{r}{2}\,C_m\,e^{2\pi i m c / t_f}$. -/
theorem integral_fourierMode_mul_wedmdTestFunc {tf r p c : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2) (m : ℤ) :
    ∫ t in (0 : ℝ)..tf,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * t / tf) * (wedmdTestFunc p r c t : ℂ) =
      ((r / 2 : ℝ) : ℂ) * (wedmdCosineMoment tf r p m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * c / tf) := by
  let eMode : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * t / tf)
  have he_cont : Continuous eMode := by
    dsimp only [eMode]
    fun_prop
  have hsmul : (fun t : ℝ ↦ eMode t * (wedmdTestFunc p r c t : ℂ)) =
      fun t : ℝ ↦ (wedmdTestFunc p r c t) • eMode t := by
    ext t; rw [Complex.real_smul, mul_comm]
  rw [hsmul, integral_wedmdTestFunc_smul_eq hp hr hc_lo hc_hi he_cont.continuousOn]
  let ω : ℝ := Real.pi * (m : ℝ) * r / tf
  have hexp_split : ∀ τ : ℝ, eMode (c + r / 2 * τ) =
      eMode c * ((Real.cos (ω * τ) : ℂ) + (Real.sin (ω * τ) : ℂ) * Complex.I) := by
    intro τ
    dsimp only [eMode, ω]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * ((c + r / 2 * τ : ℝ) : ℂ) /
          (tf : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (c : ℂ) / (tf : ℂ)) +
          (((Real.pi * (m : ℝ) * r / tf * τ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcongr : ∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • eMode (c + r / 2 * τ) =
      eMode c * ∫ τ in (-1 : ℝ)..1,
        ((Real.cos (ω * τ) * (1 - τ ^ 2) ^ p : ℝ) : ℂ) +
          ((Real.sin (ω * τ) * (1 - τ ^ 2) ^ p : ℝ) : ℂ) * Complex.I := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    rw [hexp_split τ, wedmdRefBump_of_mem_Icc hτ, Complex.real_smul]
    push_cast; ring
  have hcos_int : IntervalIntegrable
      (fun τ : ℝ ↦ ((Real.cos (ω * τ) * (1 - τ ^ 2) ^ p : ℝ) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp_continuousOn
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_one_sub_sq_rpow hp.le))).intervalIntegrable_of_Icc (by norm_num)
  have hsin_int : IntervalIntegrable
      (fun τ : ℝ ↦ ((Real.sin (ω * τ) * (1 - τ ^ 2) ^ p : ℝ) : ℂ) * Complex.I) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_one_sub_sq_rpow hp.le))).mul continuousOn_const).intervalIntegrable_of_Icc
          (by norm_num)
  have hsin_zero : ∫ τ in (-1 : ℝ)..1, Real.sin (ω * τ) * (1 - τ ^ 2) ^ p = 0 :=
    integral_odd_on_symm fun τ ↦ by rw [mul_neg, Real.sin_neg, neg_sq, neg_mul]
  have hcos_eq : ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p =
      wedmdCosineMoment tf r p m := by
    rw [wedmdCosineMoment_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 2; dsimp only [ω]; ring
  rw [hcongr, intervalIntegral.integral_add hcos_int hsin_int,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, hsin_zero, ofReal_zero, zero_mul, add_zero,
    hcos_eq, Complex.real_smul]
  dsimp only [eMode]
  ring

/-- **`AddCircle` Fourier-monomial pairing with a rescaled bump test function.** Companion form of
`integral_fourierMode_mul_wedmdTestFunc` expressed via `fourier m` on `AddCircle tf`. -/
theorem integral_fourier_mul_wedmdTestFunc {tf r p c : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2) (m : ℤ) :
    ∫ t in (0 : ℝ)..tf,
        (fourier m (t : AddCircle tf) : ℂ) * (wedmdTestFunc p r c t : ℂ) =
      ((r / 2 : ℝ) : ℂ) * (wedmdCosineMoment tf r p m : ℂ) *
        (fourier m (c : AddCircle tf) : ℂ) := by
  have hmode : ∀ x : ℝ, (fourier m (x : AddCircle tf) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * x / tf) := by
    intro x; rw [fourier_coe_apply]; simp
  simp_rw [hmode]
  exact integral_fourierMode_mul_wedmdTestFunc hr hp hc_lo hc_hi m

/-- At exponent $p = 1$ and frequency $m = 0$, the cosine moment evaluates to $4/3$. -/
theorem wedmdCosineMoment_one_zero (tf r : ℝ) :
    wedmdCosineMoment tf r 1 0 = 4 / 3 := by
  have heq : EqOn
      (fun τ : ℝ ↦ Real.cos (Real.pi * ((0 : ℤ) : ℝ) * r * τ / tf) * (1 - τ ^ 2) ^ (1 : ℝ))
      (fun τ : ℝ ↦ 1 - τ ^ 2) (Set.uIcc (-1) 1) := fun τ _ ↦ by simp
  rw [wedmdCosineMoment_def, intervalIntegral.integral_congr heq]
  have hderiv : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - τ ^ 2) τ := by
    intro τ _
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (τ ^ 2) τ := by
      simpa using ((hasDerivAt_pow 3 τ).div_const 3).congr_deriv (by ring)
    exact (hasDerivAt_id τ).sub hp3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub (continuous_pow 2)).intervalIntegrable (-1) 1)]
  norm_num

/-- At exponent $p = 1$, the zero-frequency cosine moment $C_0 = 4/3$ is nonzero. -/
theorem wedmdCosineMoment_one_zero_ne_zero (tf r : ℝ) :
    wedmdCosineMoment tf r 1 0 ≠ 0 := by
  rw [wedmdCosineMoment_one_zero]; norm_num

private lemma integral_cos_mul_one_sub_sq {ω : ℝ} (hω : ω ≠ 0) :
    ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) =
      4 * (Real.sin ω - ω * Real.cos ω) / ω ^ 3 := by
  let F : ℝ → ℝ := fun τ ↦
    (((1 - τ ^ 2) * ω ^ 2 + 2) * Real.sin (ω * τ) - 2 * ω * τ * Real.cos (ω * τ)) / ω ^ 3
  have hF : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.cos (ω * τ) * (1 - τ ^ 2)) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * τ) * ω) τ :=
      (Real.hasDerivAt_sin (ω * τ)).comp τ hlin
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * τ) * ω) τ :=
      (Real.hasDerivAt_cos (ω * τ)).comp τ hlin
    have hpoly : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * ω ^ 2 + 2) (-2 * τ * ω ^ 2) τ := by
      have hq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * τ) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_pow 2 τ)).congr_deriv (by ring)
      exact ((hq.mul_const (ω ^ 2)).add (hasDerivAt_const τ (2 : ℝ))).congr_deriv (by ring)
    have hterm2 : HasDerivAt (fun x : ℝ ↦ 2 * ω * x * Real.cos (ω * x))
        (2 * ω * Real.cos (ω * τ) + 2 * ω * τ * (-Real.sin (ω * τ) * ω)) τ := by
      have hl2 : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * ω)
      exact (hl2.mul hcos).congr_deriv (by ring)
    refine (((hpoly.mul hsin).sub hterm2).div_const (ω ^ 3)).congr_deriv ?_
    field_simp [hω]; ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.cos (ω * τ) * (1 - τ ^ 2)) volume (-1) 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub (continuous_pow 2))).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg]
  ring

/-- **Closed-form $p = 1$ cosine moment for $m \ne 0$.** Letting $\omega = \pi m r / t_f \ne 0$,
$C_m = 4(\sin\omega - \omega\cos\omega) / \omega^3$. -/
theorem wedmdCosineMoment_one_eq {tf r : ℝ} (htf : 0 < tf) (hr : 0 < r) {m : ℤ} (hm : m ≠ 0) :
    wedmdCosineMoment tf r 1 m =
      4 * (Real.sin (Real.pi * (m : ℝ) * r / tf) -
        (Real.pi * (m : ℝ) * r / tf) * Real.cos (Real.pi * (m : ℝ) * r / tf)) /
        (Real.pi * (m : ℝ) * r / tf) ^ 3 := by
  let ω : ℝ := Real.pi * (m : ℝ) * r / tf
  have hω : ω ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm)) hr.ne') htf.ne'
  have heq : wedmdCosineMoment tf r 1 m = ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) := by
    rw [wedmdCosineMoment_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [Real.rpow_one]; congr 2; dsimp only [ω]; ring
  rw [heq, integral_cos_mul_one_sub_sq hω]

/-- **Exact $p = 1$ zero characterization for $m \ne 0$.** When $0 < t_f$, $0 < r$, and $m \ne 0$,
$C_m = 0$ if and only if $\tan(\pi m r / t_f) = \pi m r / t_f$ (with $\cos(\pi m r / t_f) \ne 0$
automatically enforced on both sides). -/
theorem wedmdCosineMoment_one_eq_zero_iff {tf r : ℝ} (htf : 0 < tf) (hr : 0 < r)
    {m : ℤ} (hm : m ≠ 0) :
    wedmdCosineMoment tf r 1 m = 0 ↔
      Real.tan (Real.pi * (m : ℝ) * r / tf) = Real.pi * (m : ℝ) * r / tf := by
  let ω : ℝ := Real.pi * (m : ℝ) * r / tf
  have hω : ω ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm)) hr.ne') htf.ne'
  have hω3 : ω ^ 3 ≠ 0 := pow_ne_zero 3 hω
  rw [wedmdCosineMoment_one_eq htf hr hm]
  change 4 * (Real.sin ω - ω * Real.cos ω) / ω ^ 3 = 0 ↔ Real.tan ω = ω
  rw [div_eq_zero_iff, or_iff_left hω3, mul_eq_zero, or_iff_right (by norm_num : (4 : ℝ) ≠ 0),
    sub_eq_zero]
  refine ⟨fun hsin ↦ ?_, fun htan ↦ ?_⟩
  · have hcos : Real.cos ω ≠ 0 := by
      intro hcos0
      have hsin0 : Real.sin ω = 0 := by rw [hsin, hcos0, mul_zero]
      have hsq := Real.sin_sq_add_cos_sq ω
      rw [hsin0, hcos0] at hsq
      norm_num at hsq
    rw [Real.tan_eq_sin_div_cos, hsin, mul_div_cancel_right₀ ω hcos]
  · rw [Real.tan_eq_sin_div_cos] at htan
    have hcos : Real.cos ω ≠ 0 := by
      intro hcos0
      rw [hcos0, div_zero] at htan
      exact hω htan.symm
    exact (div_eq_iff hcos).mp htan

/-- **Low-frequency strict positivity of $C_m$.** Whenever $0 < t_f$, $0 \le p$, and the
dimensionless frequency satisfies $|\pi m r / t_f| \le \pi / 2$, the cosine moment $C_m$ is strictly
positive. -/
theorem wedmdCosineMoment_pos_of_abs_freq_le_pi_div_two {tf r p : ℝ} (_htf : 0 < tf) (hp : 0 ≤ p)
    {m : ℤ} (hfreq : |Real.pi * (m : ℝ) * r / tf| ≤ Real.pi / 2) :
    0 < wedmdCosineMoment tf r p m := by
  let ω : ℝ := Real.pi * (m : ℝ) * r / tf
  have hcont : ContinuousOn (fun τ : ℝ ↦ Real.cos (ω * τ) * (1 - τ ^ 2) ^ p) (Set.Icc (-1) 1) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_one_sub_sq_rpow hp)
  have hnonneg : ∀ τ ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ Real.cos (ω * τ) * (1 - τ ^ 2) ^ p := by
    intro τ hτ
    have hτ_abs : |τ| ≤ 1 := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    have hωτ : |ω * τ| ≤ Real.pi / 2 := by
      calc |ω * τ| = |ω| * |τ| := abs_mul ω τ
        _ ≤ (Real.pi / 2) * 1 := mul_le_mul hfreq hτ_abs (abs_nonneg τ) (by positivity)
        _ = Real.pi / 2 := mul_one _
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp hωτ))
      (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) p)
  have hpos0 : 0 < Real.cos (ω * 0) * (1 - (0 : ℝ) ^ 2) ^ p := by simp
  have heq : wedmdCosineMoment tf r p m =
      ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p := by
    rw [wedmdCosineMoment_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 2; dsimp only [ω]; ring
  rw [heq]
  exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont hnonneg
    ⟨0, by norm_num, hpos0⟩

/-- **Low-frequency positivity under rational support ratio $r / t_f = 1 / M$.** For $0 < t_f$,
$0 \le p$, $M \in \mathbb{N}$ with $1 < M$, $r / t_f = 1 / M$, and $|m| < M / 2$, the cosine
moment $C_m$ is strictly positive. -/
theorem wedmdCosineMoment_pos_of_abs_lt_half {tf r p : ℝ} (htf : 0 < tf) (hp : 0 ≤ p)
    {M : ℕ} (hM : 1 < M) (hr : r / tf = 1 / (M : ℝ)) {m : ℤ} (hm : |(m : ℝ)| < (M : ℝ) / 2) :
    0 < wedmdCosineMoment tf r p m := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_one.trans hM)
  have hrt : r = tf / (M : ℝ) := by
    rw [← div_mul_cancel₀ r htf.ne', hr, one_div_mul_eq_div]
  refine wedmdCosineMoment_pos_of_abs_freq_le_pi_div_two htf hp ?_
  have hfreq_eq : Real.pi * (m : ℝ) * r / tf = Real.pi * (m : ℝ) / (M : ℝ) := by
    rw [hrt]; field_simp [htf.ne', hM_pos.ne']
  rw [hfreq_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hM_pos,
    div_le_iff₀ hM_pos]
  nlinarith [Real.pi_pos]

/-- **Low-frequency nonvanishing under $r / t_f = 1 / M$.** Under the hypotheses of
`wedmdCosineMoment_pos_of_abs_lt_half`, $C_m \ne 0$. -/
theorem wedmdCosineMoment_ne_zero_of_abs_lt_half {tf r p : ℝ} (htf : 0 < tf) (hp : 0 ≤ p)
    {M : ℕ} (hM : 1 < M) (hr : r / tf = 1 / (M : ℝ)) {m : ℤ} (hm : |(m : ℝ)| < (M : ℝ) / 2) :
    wedmdCosineMoment tf r p m ≠ 0 :=
  (wedmdCosineMoment_pos_of_abs_lt_half htf hp hM hr hm).ne'

end CosineMoments

/-! ### 2. Quadratic $O(1/m^2)$ decay, Parseval $\ell^2(\mathbb{Z})$ norm, and $\bar{\psi}$ -/

section QuadraticDecayAndParseval

private lemma abs_integral_cos_mul_one_sub_sq_le_two {p : ℝ} (hp : 0 ≤ p) (ω : ℝ) :
    |∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p| ≤ 2 := by
  have hnorm : ∀ τ ∈ Set.Ioc (-1 : ℝ) 1, ‖Real.cos (ω * τ) * (1 - τ ^ 2) ^ p‖ ≤ (1 : ℝ) := by
    intro τ hτ
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Real.cos (ω * τ)| ≤ 1 := Real.abs_cos_le_one (ω * τ)
    have h2 : |(1 - τ ^ 2) ^ p| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) p)]
      exact Real.rpow_le_one (by nlinarith [hτ.1, hτ.2]) (by nlinarith [sq_nonneg τ]) hp
    nlinarith [abs_nonneg (Real.cos (ω * τ)), abs_nonneg ((1 - τ ^ 2) ^ p)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := 1) fun τ hτ ↦ hnorm τ (Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hτ)
  rw [Real.norm_eq_abs] at hle
  norm_num at hle
  exact hle

private lemma first_ibp_cosineMoment {p ω : ℝ} (hp : 1 < p) (hω : ω ≠ 0) :
    ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p =
      (4 * p / ω) * ∫ τ in (0 : ℝ)..1, Real.sin (ω * τ) * (τ * (1 - τ ^ 2) ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let u : ℝ → ℝ := fun τ ↦ (1 - τ ^ 2) ^ p
  let u' : ℝ → ℝ := fun τ ↦ -2 * p * τ * (1 - τ ^ 2) ^ (p - 1)
  let v : ℝ → ℝ := fun τ ↦ Real.sin (ω * τ) / ω
  let v' : ℝ → ℝ := fun τ ↦ Real.cos (ω * τ)
  have hu : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (u' τ) τ := by
    intro τ _
    have hq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * τ) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_pow 2 τ)).congr_deriv (by ring)
    exact (hq.rpow_const (Or.inr hp.le)).congr_deriv (by dsimp only [u']; ring)
  have hv : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v (v' τ) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    exact (((Real.hasDerivAt_sin (ω * τ)).comp τ hlin).div_const ω).congr_deriv
      (by dsimp only [v']; field_simp [hω])
  have hu'_cont : ContinuousOn u' (Set.Icc (-1) 1) :=
    (continuousOn_const.mul continuousOn_id).mul (continuousOn_one_sub_sq_rpow hp1.le)
  have hv'_cont : Continuous v' := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable_of_Icc (by norm_num)) (hv'_cont.intervalIntegrable (-1) 1)
  have hu1 : u 1 = 0 := by dsimp only [u]; simp [Real.zero_rpow hp0.ne']
  have hun1 : u (-1) = 0 := by dsimp only [u]; simp [Real.zero_rpow hp0.ne']
  have hcomm : ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p =
      ∫ τ in (-1 : ℝ)..1, u τ * v' τ :=
    intervalIntegral.integral_congr fun τ _ ↦ mul_comm _ _
  rw [hcomm, hibp, hu1, hun1, zero_mul, zero_mul, sub_self, zero_sub]
  let gEven : ℝ → ℝ := fun τ ↦ Real.sin (ω * τ) * (τ * (1 - τ ^ 2) ^ (p - 1))
  have hg_cont : ContinuousOn gEven (Set.Icc (-1) 1) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_id.mul (continuousOn_one_sub_sq_rpow hp1.le))
  have hrewrite : -∫ τ in (-1 : ℝ)..1, u' τ * v τ =
      (2 * p / ω) * ∫ τ in (-1 : ℝ)..1, gEven τ := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [u', v, gEven]; ring
  have heven_split : ∫ τ in (-1 : ℝ)..1, gEven τ = 2 * ∫ τ in (0 : ℝ)..1, gEven τ := by
    have hint1 : IntervalIntegrable gEven volume (-1) 0 :=
      (hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num)
    have hint2 : IntervalIntegrable gEven volume 0 1 :=
      (hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hsymm : ∫ τ in (-1 : ℝ)..0, gEven τ = ∫ τ in (0 : ℝ)..1, gEven τ := by
      have hc : ∫ τ in (-1 : ℝ)..0, gEven (-τ) = ∫ τ in (0 : ℝ)..1, gEven τ := by
        simp [intervalIntegral.integral_comp_neg]
      rw [← hc]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [gEven]
      rw [mul_neg, Real.sin_neg, neg_sq]; ring
    rw [hsymm, two_mul]
  rw [hrewrite, heven_split]
  dsimp only [gEven]; ring

private lemma abs_integral_sin_mul_weight_le {p ω : ℝ} (hp : 1 < p) (hω : ω ≠ 0) :
    |∫ τ in (0 : ℝ)..1, Real.sin (ω * τ) * (τ * (1 - τ ^ 2) ^ (p - 1))| ≤ 2 / |ω| := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let w : ℝ → ℝ := fun τ ↦ τ * (1 - τ ^ 2) ^ (p - 1)
  let w' : ℝ → ℝ := fun τ ↦ (1 - (2 * p - 1) * τ ^ 2) * (1 - τ ^ 2) ^ (p - 2)
  let S : ℝ → ℝ := fun τ ↦ -Real.cos (ω * τ) / ω
  have h2p1 : 1 < 2 * p - 1 := by linarith
  have h2p1_pos : 0 < 2 * p - 1 := zero_lt_one.trans h2p1
  have hsqrt_gt : 1 < Real.sqrt (2 * p - 1) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one h2p1
  let τ₀ : ℝ := 1 / Real.sqrt (2 * p - 1)
  have hτ₀_pos : 0 < τ₀ := one_div_pos.mpr (zero_lt_one.trans hsqrt_gt)
  have hτ₀_lt : τ₀ < 1 := (div_lt_one (zero_lt_one.trans hsqrt_gt)).mpr hsqrt_gt
  have hτ₀_sq : (2 * p - 1) * τ₀ ^ 2 = 1 := by
    dsimp only [τ₀]; rw [div_pow, one_pow, Real.sq_sqrt h2p1_pos.le, mul_div_cancel₀ _ h2p1_pos.ne']
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    continuousOn_id.mul ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const
      fun _ _ ↦ Or.inr hp1.le)
  have hf_cont : ContinuousOn (fun τ : ℝ ↦ Real.sin (ω * τ) * w τ) (Set.Icc 0 1) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul hw_cont
  have hw_le_one : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |w τ| ≤ 1 := by
    intro τ hτ
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg hτ.1,
      abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) (p - 1))]
    have hrp : (1 - τ ^ 2) ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one (by nlinarith [hτ.1, hτ.2]) (by nlinarith [sq_nonneg τ]) hp1.le
    nlinarith [hτ.2, Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2] : 0 ≤ 1 - τ ^ 2) (p - 1)]
  have hS_bound : ∀ τ : ℝ, |S τ| ≤ 1 / |ω| := by
    intro τ; dsimp only [S]
    rw [abs_div, abs_neg]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one (ω * τ)) (abs_nonneg ω)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := max τ₀ (1 - ε / 2)
  have hτ₀_le_δ : τ₀ ≤ δ := le_max_left _ _
  have hδ_pos : 0 < δ := hτ₀_pos.trans_le hτ₀_le_δ
  have hδ_lt_one : δ < 1 := max_lt hτ₀_lt (by linarith)
  have h1_sub_δ : 1 - δ ≤ ε := by
    have h2 : 1 - ε / 2 ≤ δ := le_max_right _ _
    linarith
  have hint_0δ : IntervalIntegrable (fun τ : ℝ ↦ Real.sin (ω * τ) * w τ) volume 0 δ :=
    (hf_cont.mono (Set.Icc_subset_Icc_right hδ_lt_one.le)).intervalIntegrable_of_Icc hδ_pos.le
  have hint_δ1 : IntervalIntegrable (fun τ : ℝ ↦ Real.sin (ω * τ) * w τ) volume δ 1 :=
    (hf_cont.mono (Set.Icc_subset_Icc_left hδ_pos.le)).intervalIntegrable_of_Icc hδ_lt_one.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δ1]
  have htail : |∫ τ in δ..1, Real.sin (ω * τ) * w τ| ≤ ε := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := 1) (C := 1)
      fun τ hτ ↦ by
        rw [Set.uIoc_of_le hδ_lt_one.le] at hτ
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one (ω * τ))
          (hw_le_one τ ⟨hδ_pos.le.trans hτ.1.le, hτ.2⟩) (abs_nonneg (w τ))
          zero_le_one).trans_eq (one_mul 1)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_lt_one), one_mul] at hb
    exact hb.trans h1_sub_δ
  have hw_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) δ, HasDerivAt w (w' τ) τ := by
    intro τ hτ
    have hpos_base : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2, hδ_lt_one]
    have hq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * τ) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_pow 2 τ)).congr_deriv (by ring)
    have hrp : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (p - 1))
        ((1 - τ ^ 2) ^ (p - 2) * ((p - 1) * (-2 * τ))) τ :=
      (hq.rpow_const (Or.inl hpos_base.ne')).congr_deriv
        (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
    have hprod := (hasDerivAt_id τ).mul hrp
    refine hprod.congr_deriv ?_
    have hrpow_split : (1 - τ ^ 2) ^ (p - 1) = (1 - τ ^ 2) * (1 - τ ^ 2) ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos_base, Real.rpow_one]
    dsimp only [w', id_eq]
    rw [one_mul, hrpow_split]; ring
  have hw'_cont : ContinuousOn w' (Set.Icc 0 δ) := by
    refine ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2)))).mul ?_
    exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun τ hτ ↦
      Or.inl (by simp only [Pi.sub_apply]; nlinarith [hτ.1, hτ.2, hδ_lt_one])
  have hS_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt S (Real.sin (ω * τ)) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    exact ((((Real.hasDerivAt_cos (ω * τ)).comp τ hlin).neg).div_const ω).congr_deriv
      (by field_simp [hω])
  have hibp2 : ∫ τ in (0 : ℝ)..δ, Real.sin (ω * τ) * w τ =
      S δ * w δ - ∫ τ in (0 : ℝ)..δ, S τ * w' τ := by
    have hcomm : ∫ τ in (0 : ℝ)..δ, Real.sin (ω * τ) * w τ =
        ∫ τ in (0 : ℝ)..δ, w τ * Real.sin (ω * τ) :=
      intervalIntegral.integral_congr fun τ _ ↦ mul_comm _ _
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun τ hτ ↦ hw_deriv τ (Set.uIcc_of_le hδ_pos.le ▸ hτ)) hS_deriv
      (hw'_cont.intervalIntegrable_of_Icc hδ_pos.le)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 δ)
    have hw0 : w 0 = 0 := by dsimp only [w]; simp
    have hcomm2 : ∫ τ in (0 : ℝ)..δ, w' τ * S τ = ∫ τ in (0 : ℝ)..δ, S τ * w' τ :=
      intervalIntegral.integral_congr fun τ _ ↦ mul_comm _ _
    rw [hcomm, h, hw0, zero_mul, sub_zero, mul_comm (w δ) (S δ), hcomm2]
  have hS_cont : Continuous S :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg).div_const ω
  have hSw'_cont : ContinuousOn (fun τ : ℝ ↦ S τ * w' τ) (Set.Icc 0 δ) :=
    hS_cont.continuousOn.mul hw'_cont
  have hsplit_τ₀ : ∫ τ in (0 : ℝ)..δ, S τ * w' τ =
      (∫ τ in (0 : ℝ)..τ₀, S τ * w' τ) + (∫ τ in τ₀..δ, S τ * w' τ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hSw'_cont.mono (Set.Icc_subset_Icc_right hτ₀_le_δ)).intervalIntegrable_of_Icc hτ₀_pos.le)
      ((hSw'_cont.mono (Set.Icc_subset_Icc_left hτ₀_pos.le)).intervalIntegrable_of_Icc
        hτ₀_le_δ)).symm
  have hpart1 : |∫ τ in (0 : ℝ)..τ₀, S τ * w' τ| ≤ (1 / |ω|) * w τ₀ := by
    have hw'_nonneg : ∀ τ ∈ Set.Icc (0 : ℝ) τ₀, 0 ≤ w' τ := by
      intro τ hτ; dsimp only [w']
      have hsq_le : (2 * p - 1) * τ ^ 2 ≤ 1 := by
        calc (2 * p - 1) * τ ^ 2 ≤ (2 * p - 1) * τ₀ ^ 2 :=
              mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hτ.1]) hτ.2) h2p1_pos.le
          _ = 1 := hτ₀_sq
      exact mul_nonneg (by linarith)
        (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2, hτ₀_lt]) (p - 2))
    have hftc1 : ∫ τ in (0 : ℝ)..τ₀, w' τ = w τ₀ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hw_deriv τ ⟨(Set.uIcc_of_le hτ₀_pos.le ▸ hτ).1,
          (Set.uIcc_of_le hτ₀_pos.le ▸ hτ).2.trans hτ₀_le_δ⟩)
        ((hw'_cont.mono (Set.Icc_subset_Icc_right hτ₀_le_δ)).intervalIntegrable_of_Icc hτ₀_pos.le)
      have hw0 : w 0 = 0 := by dsimp only [w]; simp
      linarith
    have hle : ‖∫ τ in (0 : ℝ)..τ₀, S τ * w' τ‖ ≤ ∫ τ in (0 : ℝ)..τ₀, (1 / |ω|) * w' τ :=
      intervalIntegral.norm_integral_le_of_norm_le hτ₀_pos.le
        (ae_of_all _ fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw'_nonneg τ ⟨hτ.1.le, hτ.2⟩)]
          exact mul_le_mul_of_nonneg_right (hS_bound τ) (hw'_nonneg τ ⟨hτ.1.le, hτ.2⟩))
        (((hw'_cont.mono (Set.Icc_subset_Icc_right hτ₀_le_δ)).intervalIntegrable_of_Icc
          hτ₀_pos.le).const_mul (1 / |ω|))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hftc1] at hle
    exact hle
  have hpart2 : |∫ τ in τ₀..δ, S τ * w' τ| ≤ (1 / |ω|) * (w τ₀ - w δ) := by
    have hw'_nonpos : ∀ τ ∈ Set.Icc τ₀ δ, 0 ≤ -w' τ := by
      intro τ hτ; dsimp only [w']
      have hsq_ge : 1 ≤ (2 * p - 1) * τ ^ 2 := by
        calc 1 = (2 * p - 1) * τ₀ ^ 2 := hτ₀_sq.symm
          _ ≤ (2 * p - 1) * τ ^ 2 :=
              mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hτ₀_pos, hτ.1]) hτ.1) h2p1_pos.le
      have hrp : 0 ≤ (1 - τ ^ 2) ^ (p - 2) :=
        Real.rpow_nonneg (by nlinarith [hτ₀_pos, hτ.1, hτ.2, hδ_lt_one]) (p - 2)
      nlinarith
    have hftc2 : ∫ τ in τ₀..δ, (-w' τ) = w τ₀ - w δ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hw_deriv τ ⟨hτ₀_pos.le.trans (Set.uIcc_of_le hτ₀_le_δ ▸ hτ).1,
          (Set.uIcc_of_le hτ₀_le_δ ▸ hτ).2⟩)
        ((hw'_cont.mono (Set.Icc_subset_Icc_left hτ₀_pos.le)).intervalIntegrable_of_Icc hτ₀_le_δ)
      rw [intervalIntegral.integral_neg, h]; ring
    have hle : ‖∫ τ in τ₀..δ, S τ * w' τ‖ ≤ ∫ τ in τ₀..δ, (1 / |ω|) * (-w' τ) :=
      intervalIntegral.norm_integral_le_of_norm_le hτ₀_le_δ
        (ae_of_all _ fun τ hτ ↦ by
          have hnn := hw'_nonpos τ ⟨hτ.1.le, hτ.2⟩
          have habs_w' : |w' τ| = -w' τ := by rw [← abs_neg, abs_of_nonneg hnn]
          rw [Real.norm_eq_abs, abs_mul, habs_w']
          exact mul_le_mul_of_nonneg_right (hS_bound τ) hnn)
        ((((hw'_cont.mono (Set.Icc_subset_Icc_left hτ₀_pos.le)).neg).intervalIntegrable_of_Icc
          hτ₀_le_δ).const_mul (1 / |ω|))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hftc2] at hle
    exact hle
  have hwδ_nonneg : 0 ≤ w δ :=
    mul_nonneg hδ_pos.le (Real.rpow_nonneg (by nlinarith [hδ_pos, hδ_lt_one]) (p - 1))
  have hwτ₀_le : w τ₀ ≤ 1 := (le_abs_self (w τ₀)).trans (hw_le_one τ₀ ⟨hτ₀_pos.le, hτ₀_lt.le⟩)
  have hbnd_δ : |S δ * w δ| ≤ (1 / |ω|) * w δ := by
    rw [abs_mul, abs_of_nonneg hwδ_nonneg]
    exact mul_le_mul_of_nonneg_right (hS_bound δ) hwδ_nonneg
  have hmain_0δ : |∫ τ in (0 : ℝ)..δ, Real.sin (ω * τ) * w τ| ≤ 2 / |ω| := by
    rw [hibp2, hsplit_τ₀]
    have htri1 := abs_sub (S δ * w δ)
      ((∫ τ in (0 : ℝ)..τ₀, S τ * w' τ) + (∫ τ in τ₀..δ, S τ * w' τ))
    have htri2 := abs_add_le (∫ τ in (0 : ℝ)..τ₀, S τ * w' τ) (∫ τ in τ₀..δ, S τ * w' τ)
    have hpos_inv : 0 ≤ 1 / |ω| := by positivity
    calc |S δ * w δ - ((∫ τ in (0 : ℝ)..τ₀, S τ * w' τ) + (∫ τ in τ₀..δ, S τ * w' τ))|
        ≤ |S δ * w δ| + (|∫ τ in (0 : ℝ)..τ₀, S τ * w' τ| + |∫ τ in τ₀..δ, S τ * w' τ|) := by
          linarith [htri1, htri2]
      _ ≤ (1 / |ω|) * w δ + ((1 / |ω|) * w τ₀ + (1 / |ω|) * (w τ₀ - w δ)) :=
          add_le_add hbnd_δ (add_le_add hpart1 hpart2)
      _ = (1 / |ω|) * (2 * w τ₀) := by ring
      _ ≤ (1 / |ω|) * 2 := mul_le_mul_of_nonneg_left (by linarith) hpos_inv
      _ = 2 / |ω| := by ring
  exact (abs_add_le _ _).trans (add_le_add hmain_0δ htail)

private lemma abs_integral_cos_mul_one_sub_sq_rpow_le {p ω : ℝ} (hp : 1 ≤ p) (hω : ω ≠ 0) :
    |∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p| ≤ 16 * p / ω ^ 2 := by
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · by_cases hle1 : |ω| ≤ 1
    · have h2 := abs_integral_cos_mul_one_sub_sq_le_two zero_le_one ω
      have hsq : ω ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ω]
      have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      calc |∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ (1 : ℝ)|
          ≤ 2 := h2
        _ ≤ 16 * (1 : ℝ) / ω ^ 2 := by rw [le_div_iff₀ hω2_pos]; linarith
    · push Not at hle1
      have heq : ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ (1 : ℝ) =
          ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) :=
        intervalIntegral.integral_congr fun τ _ ↦ by rw [Real.rpow_one]
      rw [heq, integral_cos_mul_one_sub_sq hω, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      have hnum : |Real.sin ω - ω * Real.cos ω| ≤ 2 * |ω| := by
        have htri := abs_sub (Real.sin ω) (ω * Real.cos ω)
        rw [abs_mul] at htri
        have h1 : |Real.sin ω| ≤ 1 := Real.abs_sin_le_one ω
        have h2 : |ω| * |Real.cos ω| ≤ |ω| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ω) hω_pos.le
        linarith
      calc 4 * |Real.sin ω - ω * Real.cos ω| / |ω| ^ 3
          ≤ 4 * (2 * |ω|) / |ω| ^ 3 := by gcongr
        _ = 8 / ω ^ 2 := by
            rw [show |ω| ^ 3 = |ω| * |ω| ^ 2 by ring, sq_abs]
            field_simp [hω_pos.ne']; ring
        _ ≤ 16 * (1 : ℝ) / ω ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (sq_pos_of_ne_zero hω).le
  · rw [first_ibp_cosineMoment hp_gt hω, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 4 * p)]
    calc 4 * p / |ω| * |∫ τ in (0 : ℝ)..1, Real.sin (ω * τ) * (τ * (1 - τ ^ 2) ^ (p - 1))|
        ≤ 4 * p / |ω| * (2 / |ω|) :=
          mul_le_mul_of_nonneg_left (abs_integral_sin_mul_weight_le hp_gt hω) (by positivity)
      _ = 8 * p / ω ^ 2 := by rw [← sq_abs]; ring
      _ ≤ 16 * p / ω ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_pos_of_ne_zero hω).le

/-- **Quadratic $O(1 / m^2)$ decay of the bump cosine moments for $p \ge 1$.** Whenever $0 < t_f$,
$0 < r$, $1 \le p$, and $m \ne 0$,
$|C_m| \le \frac{16 p t_f^2}{\pi^2 r^2} \cdot \frac{1}{m^2}$. -/
theorem abs_wedmdCosineMoment_le_div_sq {tf r p : ℝ} (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {m : ℤ} (hm : m ≠ 0) :
    |wedmdCosineMoment tf r p m| ≤ (16 * p * tf ^ 2 / (Real.pi ^ 2 * r ^ 2)) / (m : ℝ) ^ 2 := by
  let ω : ℝ := Real.pi * (m : ℝ) * r / tf
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hω : ω ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hm_ne) hr.ne') htf.ne'
  have heq : wedmdCosineMoment tf r p m =
      ∫ τ in (-1 : ℝ)..1, Real.cos (ω * τ) * (1 - τ ^ 2) ^ p := by
    rw [wedmdCosineMoment_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 2; dsimp only [ω]; ring
  rw [heq]
  refine (abs_integral_cos_mul_one_sub_sq_rpow_le hp hω).trans_eq ?_
  dsimp only [ω]
  field_simp [Real.pi_ne_zero, hm_ne, hr.ne', htf.ne']

/-- **Square summability of the bump cosine moments for $p \ge 1$.** Whenever $0 < t_f$, $0 < r$,
and $1 \le p$, the sequence $(C_m^2)_{m \in \mathbb{Z}}$ is summable. -/
theorem summable_sq_wedmdCosineMoment {tf r p : ℝ} (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p) :
    Summable (fun m : ℤ ↦ (wedmdCosineMoment tf r p m) ^ 2) := by
  let K : ℝ := 16 * p * tf ^ 2 / (Real.pi ^ 2 * r ^ 2)
  have hp4 : Summable (fun m : ℤ ↦ K ^ 2 * (1 / (m : ℝ) ^ 4)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 4)).mul_left (K ^ 2)
  have h0 : Summable (fun m : ℤ ↦ if m = 0 then (wedmdCosineMoment tf r p 0) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right (Finset.notMem_singleton.mp hm)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) (hp4.add h0)
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm, add_zero, ← sq_abs]
    have hb := abs_wedmdCosineMoment_le_div_sq htf hr hp hm
    calc |wedmdCosineMoment tf r p m| ^ 2
        ≤ (K / (m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = K ^ 2 * (1 / (m : ℝ) ^ 4) := by ring

/-- Orthonormal $L^2([0, t_f])$ Fourier coefficient
$\hat{g}_m = \sqrt{t_f}\,\mathrm{fourierCoeffOn}\;g\;m =
\frac{1}{\sqrt{t_f}} \int_0^{t_f} e^{-2\pi i m t / t_f}\,g(t)\,dt$ for $0 < t_f$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdFourierCoeff {tf : ℝ} (htf : 0 < tf) (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  (Real.sqrt tf : ℂ) * fourierCoeffOn htf g m

theorem wedmdFourierCoeff_def {tf : ℝ} (htf : 0 < tf) (g : ℝ → ℂ) (m : ℤ) :
    wedmdFourierCoeff htf g m = (Real.sqrt tf : ℂ) * fourierCoeffOn htf g m := by rfl

/-- Explicit $[0, t_f]$ interval-integral formula for `wedmdFourierCoeff`. -/
theorem wedmdFourierCoeff_eq_integral {tf : ℝ} (htf : 0 < tf) (g : ℝ → ℂ) (m : ℤ) :
    wedmdFourierCoeff htf g m =
      ((1 / Real.sqrt tf : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..tf,
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * t / tf) * g t := by
  have hsqrt : Real.sqrt tf * (1 / tf) = 1 / Real.sqrt tf := by
    have hs_pos : 0 < Real.sqrt tf := Real.sqrt_pos.mpr htf
    field_simp [htf.ne', hs_pos.ne']
    exact Real.sq_sqrt htf.le
  rw [wedmdFourierCoeff_def, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul,
    ← mul_assoc, ← ofReal_mul, hsqrt]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]
  congr 2; push_cast; ring

/-- **Parseval `HasSum` identity for `wedmdFourierCoeff` on $L^2([0, t_f])$.** For $0 < t_f$ and
$g \in L^2([0, t_f])$,
$\sum_{m \in \mathbb{Z}} \|\hat{g}_m\|^2 = \int_{[0, t_f]} \|g(t)\|^2\,dt$. -/
theorem hasSum_norm_sq_wedmdFourierCoeff {tf : ℝ} (htf : 0 < tf) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    HasSum (fun m : ℤ ↦ ‖wedmdFourierCoeff htf g m‖ ^ 2)
      (∫ t in Set.Icc 0 tf, ‖g t‖ ^ 2) := by
  have hg_Ioc : MemLp g 2 (volume.restrict (Set.Ioc 0 tf)) := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hp := (hasSum_sq_fourierCoeffOn htf hg_Ioc).mul_left tf
  have hterm : (fun m : ℤ ↦ tf * ‖fourierCoeffOn htf g m‖ ^ 2) =
      fun m : ℤ ↦ ‖wedmdFourierCoeff htf g m‖ ^ 2 := by
    ext m
    rw [wedmdFourierCoeff_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg tf), mul_pow, Real.sq_sqrt htf.le]
  have hrhs : tf * ((tf - 0)⁻¹ • ∫ t in (0 : ℝ)..tf, ‖g t‖ ^ 2) =
      ∫ t in Set.Icc 0 tf, ‖g t‖ ^ 2 := by
    rw [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ htf.ne', one_mul,
      intervalIntegral.integral_of_le htf.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rwa [hterm, hrhs] at hp

/-- **Square summability of `wedmdFourierCoeff` for $g \in L^2([0, t_f])$.** -/
theorem summable_norm_sq_wedmdFourierCoeff {tf : ℝ} (htf : 0 < tf) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    Summable (fun m : ℤ ↦ ‖wedmdFourierCoeff htf g m‖ ^ 2) :=
  (hasSum_norm_sq_wedmdFourierCoeff htf hg).summable

/-- **Parseval norm-square identity for `wedmdFourierCoeff` on $L^2([0, t_f])$.** -/
theorem tsum_norm_sq_wedmdFourierCoeff {tf : ℝ} (htf : 0 < tf) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    ∑' m : ℤ, ‖wedmdFourierCoeff htf g m‖ ^ 2 = ∫ t in Set.Icc 0 tf, ‖g t‖ ^ 2 :=
  (hasSum_norm_sq_wedmdFourierCoeff htf hg).tsum_eq

/-- **Absolute summability of $(\hat{g}_m C_m)_{m \in \mathbb{Z}}$ for $p \ge 1$ and
$g \in L^2([0, t_f])$.** -/
theorem summable_norm_wedmdFourierCoeff_mul_cosineMoment {tf r p : ℝ} (htf : 0 < tf) (hr : 0 < r)
    (hp : 1 ≤ p) {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    Summable (fun m : ℤ ↦ ‖wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ)‖) := by
  have hg_sum := summable_norm_sq_wedmdFourierCoeff htf hg
  have hc_sum := summable_sq_wedmdCosineMoment htf hr hp
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((hg_sum.add hc_sum).div_const 2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : 0 ≤ (‖wedmdFourierCoeff htf g m‖ - |wedmdCosineMoment tf r p m|) ^ 2 := sq_nonneg _
  have habs_sq : |wedmdCosineMoment tf r p m| ^ 2 = (wedmdCosineMoment tf r p m) ^ 2 := sq_abs _
  linarith

/-- Smoothed $t_f$-periodic Fourier correlation
$\bar{\psi}(t) = \frac{r}{2\sqrt{t_f}} \sum_{m \in \mathbb{Z}} \hat{g}_m C_m e^{2\pi i m t / t_f}$
representing the test-function inner product $\int_0^{t_f} g(\tau)\,\psi_{p,r,t}(\tau)\,d\tau$ on
$[r / 2, t_f - r / 2]$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdFourierSmoothed {tf : ℝ} (htf : 0 < tf) (r p : ℝ) (g : ℝ → ℂ)
    (t : ℝ) : ℂ :=
  ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) *
    ∑' m : ℤ, wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * t / tf)

theorem wedmdFourierSmoothed_def {tf : ℝ} (htf : 0 < tf) (r p : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    wedmdFourierSmoothed htf r p g t =
      ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) *
        ∑' m : ℤ, wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * t / tf) := by rfl

private lemma exp_fourier_eq_fourier_coe (tf : ℝ) (m : ℤ) (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * t / tf) =
      (fourier m (t : AddCircle tf) : ℂ) := by
  rw [fourier_coe_apply]; simp

private lemma norm_exp_fourier_eq_one (tf : ℝ) (m : ℤ) (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * t / tf)‖ = 1 := by
  rw [exp_fourier_eq_fourier_coe, fourier_apply, Circle.norm_coe]

/-- **Continuity of $\bar{\psi}(t)$ on $\mathbb{R}$.** For $0 < t_f$, $0 < r$, $1 \le p$, and
$g \in L^2([0, t_f])$, `wedmdFourierSmoothed htf r p g` is continuous everywhere on $\mathbb{R}$. -/
theorem continuous_wedmdFourierSmoothed {tf r p : ℝ} (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    Continuous (wedmdFourierSmoothed htf r p g) := by
  rw [funext (wedmdFourierSmoothed_def htf r p g)]
  refine continuous_const.mul (continuous_tsum (fun m ↦ ?_)
    (summable_norm_wedmdFourierCoeff_mul_cosineMoment htf hr hp hg) fun m t ↦ ?_)
  · fun_prop
  · rw [norm_mul, norm_exp_fourier_eq_one, mul_one]

/-- **$t_f$-periodicity of $\bar{\psi}(t)$.** For $0 < t_f$, `wedmdFourierSmoothed htf r p g` is
periodic with period $t_f$. -/
theorem periodic_wedmdFourierSmoothed {tf : ℝ} (htf : 0 < tf) (r p : ℝ) (g : ℝ → ℂ) :
    Function.Periodic (wedmdFourierSmoothed htf r p g) tf := by
  intro t
  rw [wedmdFourierSmoothed_def, wedmdFourierSmoothed_def]
  congr 1; apply tsum_congr; intro m
  congr 1
  rw [exp_fourier_eq_fourier_coe, exp_fourier_eq_fourier_coe, AddCircle.coe_add_period]

/-- **Exact Parseval test-function pairing.** For $0 < t_f$, $0 < r$, $1 \le p$,
$c \in [r/2, t_f - r/2]$, and $g \in L^2([0, t_f])$,
$\int_0^{t_f} g(t)\,\psi_{p,r,c}(t)\,dt = \bar{\psi}(c)$. -/
theorem integral_mul_wedmdTestFunc_eq_wedmdFourierSmoothed {tf r p c : ℝ}
    (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    ∫ t in (0 : ℝ)..tf, g t * (wedmdTestFunc p r c t : ℂ) =
      wedmdFourierSmoothed htf r p g c := by
  have : Fact (0 < tf) := ⟨htf⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg_Ioc : MemLp g 2 (volume.restrict (Set.Ioc 0 (0 + tf))) := by
    rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hg
  let ψC : ℝ → ℂ := fun t ↦ (wedmdTestFunc p r c t : ℂ)
  have hψ_cont : Continuous ψC :=
    Complex.continuous_ofReal.comp (continuous_wedmdTestFunc hp0 r hr c)
  have hψ_Ioc : MemLp ψC 2 (volume.restrict (Set.Ioc 0 (0 + tf))) :=
    (hψ_cont.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self).mono_exponent le_top
  have hG : MemLp (AddCircle.liftIoc tf 0 g) 2 (AddCircle.haarAddCircle (T := tf)) :=
    hg_Ioc.memLp_liftIoc.haarAddCircle
  have hΨ : MemLp (AddCircle.liftIoc tf 0 ψC) 2 (AddCircle.haarAddCircle (T := tf)) :=
    hψ_Ioc.memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 2 (AddCircle.haarAddCircle (T := tf)) := hG.toLp
  let Ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := tf)) := hΨ.toLp
  have hconj_lift : ∀ x : AddCircle tf,
      conj (AddCircle.liftIoc tf 0 ψC x) = AddCircle.liftIoc tf 0 ψC x := by
    intro x
    simp only [AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply, ψC, conj_ofReal]
  have hinner_eq : ∫ t in (0 : ℝ)..tf, g t * ψC t = (tf : ℂ) * @inner ℂ _ _ Ψ G := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : AddCircle tf ↦ @inner ℂ _ _ (Ψ x) (G x)) =ᵐ[AddCircle.haarAddCircle]
        fun x : AddCircle tf ↦ AddCircle.liftIoc tf 0 ψC x * AddCircle.liftIoc tf 0 g x := by
      filter_upwards [hΨ.coeFn_toLp, hG.coeFn_toLp] with x hΨx hGx
      rw [RCLike.inner_apply', hΨx, hGx, hconj_lift]
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage tf 0, zero_add, Complex.real_smul, ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr htf.ne'), one_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le htf.le] at ht
    have ht' : t ∈ Set.Ioc 0 (0 + tf) := by rwa [zero_add]
    rw [AddCircle.liftIoc_coe_apply ht', AddCircle.liftIoc_coe_apply ht', mul_comm]
  have hmode_G : ∀ m : ℤ, @inner ℂ _ _ (fourierBasis (T := tf) m) G = fourierCoeffOn htf g m := by
    intro m
    rw [← fourierBasis.repr_apply_apply G m, fourierBasis_repr,
      fourierCoeff_congr_ae hG.coeFn_toLp, fourierCoeffOn_eq_integral,
      fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le htf.le] at ht
    have ht' : t ∈ Set.Ioc 0 (0 + tf) := by rwa [zero_add]
    rw [AddCircle.liftIoc_coe_apply ht']
  have hmode_Ψ : ∀ m : ℤ, @inner ℂ _ _ Ψ (fourierBasis (T := tf) m) =
      ((tf⁻¹ : ℝ) : ℂ) * (((r / 2 : ℝ) : ℂ) * (wedmdCosineMoment tf r p m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * c / tf)) := by
    intro m
    rw [MeasureTheory.L2.inner_def, coe_fourierBasis]
    have hae : (fun x : AddCircle tf ↦ @inner ℂ _ _ (Ψ x) (fourierLp (T := tf) 2 m x))
        =ᵐ[AddCircle.haarAddCircle]
        fun x : AddCircle tf ↦ AddCircle.liftIoc tf 0 ψC x * fourier m x := by
      filter_upwards [hΨ.coeFn_toLp, coeFn_fourierLp (T := tf) 2 m] with x hΨx hfx
      rw [RCLike.inner_apply', hΨx, hfx, hconj_lift]
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage tf 0, zero_add, Complex.real_smul]
    congr 1
    calc ∫ t in (0 : ℝ)..tf, AddCircle.liftIoc tf 0 ψC (t : AddCircle tf) *
            fourier m (t : AddCircle tf)
        = ∫ t in (0 : ℝ)..tf, (fourier m (t : AddCircle tf) : ℂ) * ψC t := by
            refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
            rw [Set.uIoc_of_le htf.le] at ht
            have ht' : t ∈ Set.Ioc 0 (0 + tf) := by rwa [zero_add]
            rw [AddCircle.liftIoc_coe_apply ht', mul_comm]
      _ = ((r / 2 : ℝ) : ℂ) * (wedmdCosineMoment tf r p m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * c / tf) := by
            rw [integral_fourier_mul_wedmdTestFunc hr hp0 hc_lo hc_hi m,
              exp_fourier_eq_fourier_coe]
  rw [hinner_eq, ← fourierBasis.tsum_inner_mul_inner Ψ G, ← tsum_mul_left,
    wedmdFourierSmoothed_def, ← tsum_mul_left]
  apply tsum_congr; intro m
  rw [hmode_Ψ m, hmode_G m, wedmdFourierCoeff_def]
  have hscalar : (tf : ℂ) * ((tf⁻¹ : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) =
      ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) * (Real.sqrt tf : ℂ) := by
    have hs_pos : 0 < Real.sqrt tf := Real.sqrt_pos.mpr htf
    have hreal : tf * tf⁻¹ * (r / 2) = r / (2 * Real.sqrt tf) * Real.sqrt tf := by
      field_simp [htf.ne', hs_pos.ne']
    exact_mod_cast hreal
  calc (tf : ℂ) * (((tf⁻¹ : ℝ) : ℂ) * (((r / 2 : ℝ) : ℂ) * (wedmdCosineMoment tf r p m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * c / tf)) * fourierCoeffOn htf g m)
      = ((tf : ℂ) * ((tf⁻¹ : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ)) * (fourierCoeffOn htf g m *
          (wedmdCosineMoment tf r p m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * c / tf)) := by ring
    _ = ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) * (((Real.sqrt tf : ℂ) * fourierCoeffOn htf g m) *
          (wedmdCosineMoment tf r p m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * c / tf)) := by rw [hscalar]; ring

end QuadraticDecayAndParseval

/-! ### 3. Fourier uniqueness, finite-band zero rigidity, $L^2$ counterexample, and Gram kernel -/

section UniquenessAndGramNullspace

/-- **Fourier coefficients of $\bar{\psi}$ on $[0, t_f]$.** For $0 < t_f$, $0 < r$, $1 \le p$, and
$g \in L^2([0, t_f])$, the $m$-th Fourier coefficient of `wedmdFourierSmoothed htf r p g` on
$[0, t_f]$ equals $\frac{r}{2\sqrt{t_f}} \hat{g}_m C_m$. -/
theorem fourierCoeffOn_wedmdFourierSmoothed {tf r p : ℝ}
    (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) (m : ℤ) :
    fourierCoeffOn htf (wedmdFourierSmoothed htf r p g) m =
      ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) * wedmdFourierCoeff htf g m *
        (wedmdCosineMoment tf r p m : ℂ) := by
  have : Fact (0 < tf) := ⟨htf⟩
  let coeff : ℤ → ℂ := fun k ↦
    ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) * wedmdFourierCoeff htf g k *
      (wedmdCosineMoment tf r p k : ℂ)
  have hsum_coeff : Summable (fun k : ℤ ↦ ‖coeff k‖) := by
    have hbase := (summable_norm_wedmdFourierCoeff_mul_cosineMoment htf hr hp hg).mul_left
      ‖((r / (2 * Real.sqrt tf) : ℝ) : ℂ)‖
    refine hbase.congr fun k ↦ ?_
    dsimp only [coeff]
    rw [mul_assoc, ← norm_mul]
  have hsum_C : Summable (fun k : ℤ ↦ coeff k • fourier (T := tf) k) :=
    .of_norm <| hsum_coeff.congr fun k ↦ by rw [norm_smul, fourier_norm, mul_one]
  let F : C(AddCircle tf, ℂ) := ∑' k : ℤ, coeff k • fourier (T := tf) k
  have hF_eval : ∀ t : ℝ, F (t : AddCircle tf) = wedmdFourierSmoothed htf r p g t := by
    intro t
    have hev : F (t : AddCircle tf) =
        ∑' k : ℤ, (coeff k • fourier (T := tf) k) (t : AddCircle tf) :=
      (ContinuousMap.evalCLM ℂ (t : AddCircle tf)).map_tsum hsum_C
    rw [hev, wedmdFourierSmoothed_def, ← tsum_mul_left]
    apply tsum_congr; intro k
    simp only [ContinuousMap.smul_apply, smul_eq_mul, coeff, exp_fourier_eq_fourier_coe]
    ring
  let L : C(AddCircle tf, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (fourierBasis (T := tf) m)).comp
      (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := tf)) ℂ)
  have hL_apply : ∀ f : C(AddCircle tf, ℂ), L f = fourierCoeff f m := by
    intro f
    dsimp only [L]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ← fourierBasis.repr_apply_apply _ m, fourierBasis_repr, fourierCoeff_toLp]
  have hF_coeff : fourierCoeff F m = coeff m := by
    rw [← hL_apply F, L.map_tsum hsum_C]
    have hsingle : (fun k : ℤ ↦ L (coeff k • fourier (T := tf) k)) =
        fun k : ℤ ↦ if k = m then coeff m else 0 := by
      ext k
      rw [map_smul, hL_apply, smul_eq_mul, fourierCoeff_fourier, Pi.single_apply]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm, Ne.symm hkm]
    rw [hsingle, tsum_ite_eq]
  have hF_on : fourierCoeff F m = fourierCoeffOn htf (wedmdFourierSmoothed htf r p g) m := by
    rw [fourierCoeff_eq_intervalIntegral F m 0, fourierCoeffOn_eq_integral, zero_add, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply, hF_eval]
  exact hF_on.symm.trans hF_coeff

/-- **Fourier uniqueness characterization of $\bar{\psi} \equiv 0$ on $[0, t_f]$.** For $0 < t_f$,
$0 < r$, $1 \le p$, and $g \in L^2([0, t_f])$, $\bar{\psi}$ vanishes everywhere on $[0, t_f]$ if
and only if $\hat{g}_m C_m = 0$ for every $m \in \mathbb{Z}$. -/
theorem eqOn_zero_wedmdFourierSmoothed_iff {tf r p : ℝ}
    (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf))) :
    (∀ t ∈ Set.Icc 0 tf, wedmdFourierSmoothed htf r p g t = 0) ↔
      ∀ m : ℤ, wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ) = 0 := by
  refine ⟨fun hzero m ↦ ?_, fun hmodes t _ ↦ ?_⟩
  · have hae : wedmdFourierSmoothed htf r p g =ᵐ[volume.restrict (Set.Ioc 0 tf)] (0 : ℝ → ℂ) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hzero t (Set.Ioc_subset_Icc_self ht)
    have hc0 : fourierCoeffOn htf (wedmdFourierSmoothed htf r p g) m = 0 := by
      rw [fourierCoeffOn_congr_ae htf hae, fourierCoeffOn_eq_integral]
      simp
    rw [fourierCoeffOn_wedmdFourierSmoothed htf hr hp hg m, mul_assoc] at hc0
    have hfac : ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (div_ne_zero hr.ne' (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr htf).ne'))
    exact (mul_eq_zero.mp hc0).resolve_left hfac
  · rw [wedmdFourierSmoothed_def]
    simp_rw [hmodes, zero_mul, tsum_zero, mul_zero]

/-- **Dense-subset zero criterion for $\bar{\psi}$.** If $D \subseteq [0, t_f]$ is dense in
$[0, t_f]$ (`Set.Icc 0 tf ⊆ closure D`) and $\bar{\psi}$ vanishes on $D$, then
$\hat{g}_m C_m = 0$ for every $m \in \mathbb{Z}$. -/
theorem wedmdFourierCoeff_mul_cosineMoment_eq_zero_of_dense {tf r p : ℝ}
    (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf)))
    {D : Set ℝ} (hD_dense : Set.Icc 0 tf ⊆ closure D)
    (hD_zero : ∀ t ∈ D, wedmdFourierSmoothed htf r p g t = 0) :
    ∀ m : ℤ, wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ) = 0 := by
  rw [← eqOn_zero_wedmdFourierSmoothed_iff htf hr hp hg]
  have hclosed : IsClosed {t : ℝ | wedmdFourierSmoothed htf r p g t = 0} :=
    isClosed_eq (continuous_wedmdFourierSmoothed htf hr hp hg) continuous_const
  have hcl : closure D ⊆ {t : ℝ | wedmdFourierSmoothed htf r p g t = 0} :=
    closure_minimal hD_zero hclosed
  exact fun t ht ↦ hcl (hD_dense ht)

private lemma analyticAt_finsetSum_cexp (tf : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (z : ℂ) :
    AnalyticAt ℂ
      (fun w : ℂ ↦ ∑ m ∈ S, a m * Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * w / tf)) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert m s hms ih =>
      have hterm : AnalyticAt ℂ
          (fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * w / tf)) z := by
        have hlin : AnalyticAt ℂ
            (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (m : ℝ) * w / tf) z :=
          ((analyticAt_const (v := (2 * Real.pi * Complex.I * (m : ℝ) / tf : ℂ))).mul
            analyticAt_id).congr
              (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply, id_eq]; ring)
        exact analyticAt_const.mul hlin.cexp
      have hsum := hterm.add ih
      exact hsum.congr (Eventually.of_forall fun w ↦ by
        simp only [Pi.add_apply, Finset.sum_insert hms])

/-- **Finite-band infinite-zeros rigidity theorem for $\bar{\psi}$.** When $g \in L^2([0, t_f])$
has finitely many nonzero Fourier modes (`{m : ℤ | wedmdFourierCoeff htf g m ≠ 0}.Finite`),
$\bar{\psi}$ is a trigonometric polynomial and hence real-analytic on $\mathbb{R}$; if $\bar{\psi}$
has infinitely many zeros in $[0, t_f]$, then $\hat{g}_m C_m = 0$ for all $m \in \mathbb{Z}$. -/
theorem finiteBand_wedmdFourierSmoothed_infinite_zeros {tf r p : ℝ}
    (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 tf)))
    (hband : {m : ℤ | wedmdFourierCoeff htf g m ≠ 0}.Finite)
    (hzeros : {t ∈ Set.Icc 0 tf | wedmdFourierSmoothed htf r p g t = 0}.Infinite) :
    ∀ m : ℤ, wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ) = 0 := by
  let S : Finset ℤ := hband.toFinset
  let a : ℤ → ℂ := fun m ↦ wedmdFourierCoeff htf g m * (wedmdCosineMoment tf r p m : ℂ)
  let H : ℂ → ℂ := fun z ↦
    ((r / (2 * Real.sqrt tf) : ℝ) : ℂ) *
      ∑ m ∈ S, a m * Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * z / tf)
  have h_eq_H : ∀ t : ℝ, wedmdFourierSmoothed htf r p g t = H (t : ℂ) := by
    intro t
    rw [wedmdFourierSmoothed_def]
    dsimp only [H, a]
    congr 1
    refine tsum_eq_sum fun m hm ↦ ?_
    have hg0 : wedmdFourierCoeff htf g m = 0 := by
      by_contra hne
      exact hm (hband.mem_toFinset.mpr hne)
    rw [hg0, zero_mul, zero_mul]
  have han : AnalyticOnNhd ℝ (wedmdFourierSmoothed htf r p g) Set.univ := by
    intro t _
    have hH : AnalyticAt ℂ H (t : ℂ) :=
      analyticAt_const.mul (analyticAt_finsetSum_cexp tf S a (t : ℂ))
    have hR : AnalyticAt ℝ (fun x : ℝ ↦ H (Complex.ofRealCLM x)) t :=
      (hH.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
    exact hR.congr (Eventually.of_forall fun x ↦ (h_eq_H x).symm)
  let Z : Set ℝ := {t ∈ Set.Icc 0 tf | wedmdFourierSmoothed htf r p g t = 0}
  obtain ⟨t₀, _, hacc⟩ :=
    isCompact_Icc.isCountablyCompact.exists_accPt_of_infinite (B := Z) (fun _ ht ↦ ht.1) hzeros
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, wedmdFourierSmoothed htf r p g t = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ ht ↦ ht.2
  have huniv := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ t₀) hfreq
  exact (eqOn_zero_wedmdFourierSmoothed_iff htf hr hp hg).mp fun t _ ↦ huniv (Set.mem_univ t)

/-- **Smooth $C^1$ compactly supported $L^2$ counterexample to unrestricted infinite-zero
rigidity.** Taking $t_f = 4$, $r = 1$, $p = 2 > 1$, and $g(t) = \psi_{2, 1/2, 1/2}(t)$ (supported
on $[1/4, 3/4] \subseteq [0, 4]$):
1. $\psi_{2, 1/2, 1/2} \in C^1(\mathbb{R})$ and $g \in L^2([0, 4])$;
2. $\bar{\psi}(c) = 0$ for every $c \in [3/2, 7/2] \subseteq [0, 4]$;
3. `{t ∈ Set.Icc 0 4 | wedmdFourierSmoothed ... g t = 0}` is infinite;
4. yet $\hat{g}_0 C_0 \ne 0$. -/
theorem wedmdFourierSmoothed_infinite_zeros_counterexample :
    let htf : (0 : ℝ) < 4 := by norm_num
    let g : ℝ → ℂ := fun t ↦ (wedmdTestFunc 2 (1 / 2) (1 / 2) t : ℂ)
    ContDiff ℝ 1 (wedmdTestFunc 2 (1 / 2) (1 / 2)) ∧
      MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 4)) ∧
      (∀ c ∈ Set.Icc (3 / 2 : ℝ) (7 / 2), wedmdFourierSmoothed htf 1 2 g c = 0) ∧
      {t ∈ Set.Icc (0 : ℝ) 4 | wedmdFourierSmoothed htf 1 2 g t = 0}.Infinite ∧
      wedmdFourierCoeff htf g 0 * (wedmdCosineMoment 4 1 2 0 : ℂ) ≠ 0 := by
  dsimp only
  let htf : (0 : ℝ) < 4 := by norm_num
  let g : ℝ → ℂ := fun t ↦ (wedmdTestFunc 2 (1 / 2) (1 / 2) t : ℂ)
  have hc1 : ContDiff ℝ 1 (wedmdTestFunc 2 (1 / 2) (1 / 2)) :=
    contDiff_one_wedmdTestFunc (by norm_num : (1 : ℝ) < 2) (1 / 2) (by norm_num) (1 / 2)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_wedmdTestFunc (by norm_num : (0 : ℝ) < 2) (1 / 2) (by norm_num) (1 / 2))
  have hg_L2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 4)) :=
    (hg_cont.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
      Subset.rfl).mono_exponent le_top
  have hvanish : ∀ c ∈ Set.Icc (3 / 2 : ℝ) (7 / 2), wedmdFourierSmoothed htf 1 2 g c = 0 := by
    intro c hc
    rw [← integral_mul_wedmdTestFunc_eq_wedmdFourierSmoothed htf (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith [hc.1]) (by linarith [hc.2]) hg_L2]
    have hprod_zero : ∀ t : ℝ, g t * (wedmdTestFunc 2 1 c t : ℂ) = 0 := by
      intro t
      by_cases ht : t ≤ 3 / 4
      · have hnot : t ∉ Set.Icc (c - 1 / 2) (c + 1 / 2) := fun hm ↦ by linarith [hc.1, hm.1]
        rw [wedmdTestFunc_eq_zero_of_notMem_Icc (by norm_num : (0 : ℝ) < 1) hnot,
          ofReal_zero, mul_zero]
      · have hnot : t ∉ Set.Icc ((1 / 2 : ℝ) - (1 / 2) / 2) ((1 / 2 : ℝ) + (1 / 2) / 2) :=
          fun hm ↦ ht (by linarith [hm.2])
        dsimp only [g]
        rw [wedmdTestFunc_eq_zero_of_notMem_Icc (by norm_num : (0 : ℝ) < 1 / 2) hnot,
          ofReal_zero, zero_mul]
    simp_rw [hprod_zero, intervalIntegral.integral_zero]
  have hinf : {t ∈ Set.Icc (0 : ℝ) 4 | wedmdFourierSmoothed htf 1 2 g t = 0}.Infinite := by
    refine (Set.Icc_infinite (by norm_num : (3 / 2 : ℝ) < 7 / 2)).mono ?_
    exact fun c hc ↦ ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hvanish c hc⟩
  have hg0_ne : wedmdFourierCoeff htf g 0 ≠ 0 := by
    rw [wedmdFourierCoeff_eq_integral]
    have hexp0 : ∫ t in (0 : ℝ)..4,
        Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℤ) : ℝ) * (t : ℂ) / ((4 : ℝ) : ℂ)) * g t =
          ((∫ t in (0 : ℝ)..4, wedmdTestFunc 2 (1 / 2) (1 / 2) t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [g]; simp
    have hmass_eq : ∫ t in (0 : ℝ)..4, wedmdTestFunc 2 (1 / 2) (1 / 2) t =
        (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, wedmdRefBump 2 τ := by
      have hsm := integral_wedmdTestFunc_smul_eq (h := fun _ : ℝ ↦ (1 : ℝ))
        (p := 2) (r := 1 / 2) (c := 1 / 2) (tf := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) continuousOn_const
      simp only [smul_eq_mul, mul_one] at hsm
      exact hsm.trans (by ring)
    have hmass_pos : 0 < ∫ t in (0 : ℝ)..4, wedmdTestFunc 2 (1 / 2) (1 / 2) t := by
      rw [hmass_eq]
      exact mul_pos (by norm_num) (integral_wedmdRefBump_pos (by norm_num : (0 : ℝ) ≤ 2))
    rw [hexp0]
    exact mul_ne_zero (ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr htf).ne'))
      (ofReal_ne_zero.mpr hmass_pos.ne')
  have hc0_ne : (wedmdCosineMoment 4 1 2 0 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (wedmdCosineMoment_zero_pos 4 1 (by norm_num : (0 : ℝ) ≤ 2)).ne'
  exact ⟨hc1, hg_L2, hvanish, hinf, mul_ne_zero hg0_ne hc0_ne⟩

/-- **Continuous-time WEDMD Gram-matrix nullspace characterization.** For a finite dictionary
$\theta$ that is continuous along $y$ on $[0, t_f]$ and continuous test functions $\psi_k$ on
$[0, t_f]$, a weight vector $w$ lies in $\ker(G)$ (`wedmdGramMatrix tf ψ θ y *ᵥ w = 0`) if and only
if $\int_0^{t_f} \psi_k(t) \sum_l w_l \theta_l(y(t))\,dt = 0$ for every $k$. -/
theorem wedmdGramMatrix_mulVec_eq_zero_iff {E κ η 𝕜 : Type*} [Fintype η] [RCLike 𝕜]
    {tf : ℝ} {ψ : κ → ℝ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (htf : 0 ≤ tf) (hθ : ContinuousOn (fun t ↦ θ (y t)) (Set.Icc 0 tf))
    (hψ : ∀ k : κ, ContinuousOn (ψ k) (Set.Icc 0 tf)) (w : η → 𝕜) :
    wedmdGramMatrix tf ψ θ y *ᵥ w = 0 ↔
      ∀ k : κ, ∫ t in (0 : ℝ)..tf, (ψ k t) • ∑ l : η, w l * θ (y t) l = 0 := by
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.zero_apply, wedmdGramMatrix_mulVec_apply htf hθ (hψ k) w]

/-- **Fourier-smoothed Gram nullspace characterization for rescaled bump test functions.** For
$0 < t_f$, $0 < r$, $1 \le p$, centers $c_k \in [r/2, t_f - r/2]$, and a continuous complex
dictionary trajectory $t \mapsto \theta(y(t))$ on $[0, t_f]$, $G w = 0$ holds if and only if the
smoothed Fourier correlation $\bar{\psi}$ of $t \mapsto \sum_l w_l \theta_l(y(t))$ vanishes at
every center $c_k$. -/
theorem wedmdGramMatrix_testFunc_mulVec_eq_zero_iff {E κ η : Type*} [Fintype η]
    {tf r p : ℝ} (htf : 0 < tf) (hr : 0 < r) (hp : 1 ≤ p)
    {c : κ → ℝ} (hc_lo : ∀ k : κ, r / 2 ≤ c k) (hc_hi : ∀ k : κ, c k ≤ tf - r / 2)
    {θ : E → η → ℂ} {y : ℝ → E} (hθ : ContinuousOn (fun t ↦ θ (y t)) (Set.Icc 0 tf))
    (w : η → ℂ) :
    wedmdGramMatrix tf (fun k ↦ wedmdTestFunc p r (c k)) θ y *ᵥ w = 0 ↔
      ∀ k : κ, wedmdFourierSmoothed htf r p (fun t ↦ ∑ l : η, w l * θ (y t) l) (c k) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg_cont : ContinuousOn (fun t ↦ ∑ l : η, w l * θ (y t) l) (Set.Icc 0 tf) :=
    continuousOn_finsetSum Finset.univ fun l _ ↦
      continuousOn_const.mul ((continuous_apply l).comp_continuousOn hθ)
  have hg_L2 : MemLp (fun t ↦ ∑ l : η, w l * θ (y t) l) 2 (volume.restrict (Set.Icc 0 tf)) :=
    (hg_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
      Subset.rfl).mono_exponent le_top
  rw [wedmdGramMatrix_mulVec_eq_zero_iff htf.le hθ
    (fun k ↦ (continuous_wedmdTestFunc hp0 r hr (c k)).continuousOn) w]
  refine forall_congr' fun k ↦ ?_
  rw [← integral_mul_wedmdTestFunc_eq_wedmdFourierSmoothed htf hr hp (hc_lo k) (hc_hi k) hg_L2]
  have hcomm : ∫ t in (0 : ℝ)..tf,
        (wedmdTestFunc p r (c k) t) • ∑ l : η, w l * θ (y t) l =
      ∫ t in (0 : ℝ)..tf,
        (∑ l : η, w l * θ (y t) l) * (wedmdTestFunc p r (c k) t : ℂ) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [Complex.real_smul, mul_comm]
  rw [hcomm]

end UniquenessAndGramNullspace

end Papers.arxiv_2607_25950
