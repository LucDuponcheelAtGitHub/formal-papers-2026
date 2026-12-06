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
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Monotonicity Threshold and Breakdown of Logarithmic Convexity

Formalization of Sections 4 and 5 of Artatrana Suna and Prasanta Kumar Ray,
*"Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions"*
(`arXiv:2607.01268v1`), under standard Lean axioms:

1. **Exponent parameter**: $\alpha(\lambda, n) = \frac{1}{\lambda} - n - 1$ (`alphaParam`) and
   its sign trichotomy across $\lambda = \frac{1}{n + 1}$.
2. **Exact monotonicity threshold**: first derivative formula (`deriv_degNormRemainder`,
   `hasDerivAt_degNormRemainder`), strict monotonicity on $(-1/\lambda, \infty)$ for
   $\lambda \in (0, \frac{1}{n+1})$ (`strictMonoOn_degNormRemainder_of_lt`), constant unit
   value at $\lambda = \frac{1}{n+1}$ (`degNormRemainder_eq_one_of_eq`), strict antitonicity for
   $\lambda > \frac{1}{n+1}$ (`strictAntiOn_degNormRemainder_of_gt`), and the bundled threshold
   theorem (`monotonicity_threshold`).
3. **Logarithmic second derivative and convexity**: $L(u) = (\ln f)''(u)$ (`logSecondDeriv`,
   `iteratedDeriv_two_log_comp_degNormRemainder_eq`), global and local logarithmic convexity
   predicates (`IsGloballyLogConvexOn`, `IsGloballyLogConcaveOn`, `IsLocallyLogConvexAt`), and
   equivalence with `ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ f)`
   (`convexOn_log_iff_isGloballyLogConvexOn_Ioi`, `strictConcaveOn_log_of_logSecondDeriv_neg_Ioi`).
4. **Phase transitions in logarithmic convexity**: second derivative formula
   (`iteratedDeriv_two_degNormRemainder_eq`), strict logarithmic concavity on $(0, \infty)$ for
   $\lambda \in [\frac{1}{n+2}, \frac{1}{n+1})$ (`logSecondDeriv_neg_of_mem_Ico`,
   `strictConcaveOn_log_of_mem_Ico`), logarithmic affinity at $\lambda = \frac{1}{n+1}$
   (`logSecondDeriv_eq_zero_of_eq`), and origin obstruction for
   $\lambda \in (\frac{n+1}{n^2+4n+5}, \frac{1}{n+2})$ (`logSecondDeriv_degNormRemainder_zero`,
   `logSecondDeriv_zero_neg_iff`, `logSecondDeriv_zero_neg_of_mem_Ioo`).
5. **Asymptotic factorization and global failure**: dominated-convergence limit
   (`asymptoticIntegral`, `betaLimitConst`, `tendsto_asymptoticIntegral_div`,
   `asymptoticIntegral_isEquivalent`), asymptotic limit $u^2 L(u) \to -\alpha < 0$ as
   $u \to \infty$ (`tendsto_sq_mul_logSecondDeriv_atTop`, `eventually_logSecondDeriv_neg_atTop`),
   and failure of global logarithmic convexity on $(0, \infty)$ throughout $(0, \frac{1}{n+1})$
   (`not_isGloballyLogConvexOn_Ioi`, `not_convexOn_log_degNormRemainder_Ioi`).

## Main declarations

* `alphaParam`, `alphaParam_def`, `alphaParam_pos_of_lt`, `alphaParam_eq_zero_of_eq`,
  `alphaParam_neg_of_gt`.
* `deriv_degNormRemainder`, `hasDerivAt_degNormRemainder`, `strictMonoOn_degNormRemainder_of_lt`,
  `degNormRemainder_eq_one_of_eq`, `strictAntiOn_degNormRemainder_of_gt`, `monotonicity_threshold`.
* `logSecondDeriv`, `logSecondDeriv_def`, `iteratedDeriv_two_log_comp_degNormRemainder_eq`,
  `IsGloballyLogConvexOn`, `isGloballyLogConvexOn_def`, `IsGloballyLogConcaveOn`,
  `isGloballyLogConcaveOn_def`, `IsLocallyLogConvexAt`, `isLocallyLogConvexAt_def`,
  `convexOn_log_iff_isGloballyLogConvexOn_Ioi`, `strictConcaveOn_log_of_logSecondDeriv_neg_Ioi`.
* `iteratedDeriv_two_degNormRemainder_eq`, `logSecondDeriv_neg_of_mem_Ico`,
  `strictConcaveOn_log_of_mem_Ico`, `isGloballyLogConcaveOn_of_mem_Ico`,
  `logSecondDeriv_eq_zero_of_eq`, `logSecondDeriv_degNormRemainder_zero`,
  `logSecondDeriv_zero_neg_iff`, `logSecondDeriv_zero_neg_of_mem_Ioo`,
  `not_isLocallyLogConvexAt_zero_of_mem_Ioo`, `log_convex_failure`.
* `asymptoticIntegral`, `asymptoticIntegral_def`, `betaLimitConst`, `betaLimitConst_def`,
  `betaLimitConst_pos`, `tendsto_asymptoticIntegral_div`, `asymptoticIntegral_isEquivalent`.
* `tendsto_sq_mul_logSecondDeriv_atTop`, `eventually_logSecondDeriv_neg_atTop`,
  `not_isGloballyLogConvexOn_Ioi`, `not_convexOn_log_degNormRemainder_Ioi`.

## Source correspondence

* `normalized_remainder_of_degenerate_exponential.tex`
  (`arXiv:2607.01268v1`, Sections 4–5):
  - Section 4, `\label{thm:monotonicity-threshold}`: `alphaParam`, `deriv_degNormRemainder`,
    `hasDerivAt_degNormRemainder`, `strictMonoOn_degNormRemainder_of_lt`,
    `degNormRemainder_eq_one_of_eq`, `strictAntiOn_degNormRemainder_of_gt`,
    `monotonicity_threshold`.
  - Section 5, Logarithmic second derivative: `logSecondDeriv`,
    `iteratedDeriv_two_log_comp_degNormRemainder_eq`, `IsGloballyLogConvexOn`,
    `IsGloballyLogConcaveOn`, `IsLocallyLogConvexAt`,
    `convexOn_log_iff_isGloballyLogConvexOn_Ioi`, `strictConcaveOn_log_of_logSecondDeriv_neg_Ioi`.
  - Section 5, `\label{thm:log-convex-failure}`: `iteratedDeriv_two_degNormRemainder_eq`,
    `logSecondDeriv_neg_of_mem_Ico`, `strictConcaveOn_log_of_mem_Ico`,
    `logSecondDeriv_eq_zero_of_eq`, `logSecondDeriv_degNormRemainder_zero`,
    `logSecondDeriv_zero_neg_iff`, `logSecondDeriv_zero_neg_of_mem_Ioo`, `log_convex_failure`.
  - Section 5, `\label{lem:asymptotic-factor}`: `asymptoticIntegral`, `betaLimitConst`,
    `betaLimitConst_pos`, `tendsto_asymptoticIntegral_div`, `asymptoticIntegral_isEquivalent`.
  - Section 5, `\label{cor:unified-log-concave}`:
    `tendsto_sq_mul_logSecondDeriv_atTop`, `eventually_logSecondDeriv_neg_atTop`,
    `not_isGloballyLogConvexOn_Ioi`, `not_convexOn_log_degNormRemainder_Ioi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01268

open Filter MeasureTheory Set Topology
open scoped Asymptotics ContDiff Interval Nat Topology

/-! ### Exponent Parameter and Algebraic Helpers -/

/-- The exponent parameter $\alpha(\lambda, n) = \frac{1}{\lambda} - n - 1$ for
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
noncomputable def alphaParam (lam : ℝ) (n : ℕ) : ℝ :=
  1 / lam - n - 1

/-- Definitional formula for `alphaParam`. -/
theorem alphaParam_def (lam : ℝ) (n : ℕ) :
    alphaParam lam n = 1 / lam - n - 1 :=
  rfl

/-- Strict positivity $\alpha(\lambda, n) > 0$ when $0 < \lambda < \frac{1}{n + 1}$. -/
theorem alphaParam_pos_of_lt {lam : ℝ} {n : ℕ} (hlam : 0 < lam)
    (hlt : lam < 1 / (n + 1 : ℝ)) : 0 < alphaParam lam n := by
  rw [alphaParam_def, sub_sub, sub_pos]
  have h1 : lam * (n + 1 : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp hlt
  exact (lt_div_iff₀ hlam).mpr (by linarith)

/-- Vanishing $\alpha(\lambda, n) = 0$ at the threshold $\lambda = \frac{1}{n + 1}$. -/
theorem alphaParam_eq_zero_of_eq {lam : ℝ} {n : ℕ}
    (heq : lam = 1 / (n + 1 : ℝ)) : alphaParam lam n = 0 := by
  rw [alphaParam_def, heq, one_div_one_div]
  ring

/-- Strict negativity $\alpha(\lambda, n) < 0$ when $\frac{1}{n + 1} < \lambda$. -/
theorem alphaParam_neg_of_gt {lam : ℝ} {n : ℕ}
    (hgt : 1 / (n + 1 : ℝ) < lam) : alphaParam lam n < 0 := by
  have hlam : 0 < lam := lt_trans (by positivity) hgt
  rw [alphaParam_def, sub_sub, sub_neg]
  have h1 : 1 < lam * (n + 1 : ℝ) := (div_lt_iff₀ (by positivity)).mp hgt
  exact (div_lt_iff₀ hlam).mpr (by linarith)

private lemma one_sub_succ_mul_pos {lam : ℝ} {n : ℕ} (hlt : lam < 1 / (n + 1 : ℝ)) :
    0 < 1 - (n + 1 : ℝ) * lam := by
  have h1 : lam * (n + 1 : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp hlt
  linarith

private lemma one_sub_succ_mul_neg {lam : ℝ} {n : ℕ} (hgt : 1 / (n + 1 : ℝ) < lam) :
    1 - (n + 1 : ℝ) * lam < 0 := by
  have h1 : 1 < lam * (n + 1 : ℝ) := (div_lt_iff₀ (by positivity)).mp hgt
  linarith

private lemma alphaParam_mul_eq {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    alphaParam lam n * lam = 1 - (n + 1 : ℝ) * lam := by
  rw [alphaParam_def]
  field_simp [hlam]
  ring

private lemma alphaParam_sub_one_mul_eq {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    (alphaParam lam n - 1) * lam = 1 - (n + 2 : ℝ) * lam := by
  rw [alphaParam_def]
  field_simp [hlam]
  ring

/-! ### Section 4: Monotonicity and Its Threshold -/

/-- Closed-form first derivative of $T_{n,\lambda}[e_\lambda](u)$ on $(-1/\lambda, \infty)$ for
$\lambda > 0$:
$$\frac{\mathrm{d}}{\mathrm{d}u} T_{n,\lambda}[e_\lambda](u) =
(n + 1)\bigl(1 - (n + 1)\lambda\bigr)
\int_0^1 v (1 - v)^n (1 + \lambda u v)^{\alpha(\lambda, n) - 1}\,\mathrm{d}v.$$ -/
theorem deriv_degNormRemainder {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {u : ℝ}
    (hu : -1 / lam < u) :
    deriv (degNormRemainder n lam) u =
      (n + 1 : ℝ) * (1 - (n + 1 : ℝ) * lam) *
        ∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 1) := by
  rw [← iteratedDeriv_one, iteratedDeriv_degNormRemainder n 1 hlam hu]
  simp only [descPochhammer_one, Polynomial.eval_X, pow_one]
  have hcongr :
      (∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1 - (1 : ℕ))) =
        ∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 1) := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [alphaParam_def]
    simp
  rw [hcongr, ← alphaParam_def, mul_assoc, mul_assoc, ← mul_assoc (alphaParam lam n) lam,
    alphaParam_mul_eq hlam.ne' n, mul_assoc]

/-- Pointwise differentiability `HasDerivAt` of $T_{n,\lambda}[e_\lambda]$ at every
$u \in (-1/\lambda, \infty)$ for $\lambda > 0$. -/
theorem hasDerivAt_degNormRemainder {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {u : ℝ}
    (hu : -1 / lam < u) :
    HasDerivAt (degNormRemainder n lam)
      ((n + 1 : ℝ) * (1 - (n + 1 : ℝ) * lam) *
        ∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 1)) u := by
  rw [← deriv_degNormRemainder hlam n hu]
  have hdiff : DifferentiableAt ℝ (degNormRemainder n lam) u :=
    ((contDiffOn_degNormRemainder n hlam u hu).differentiableWithinAt (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hu)
  exact hdiff.hasDerivAt

/-- In the sub-threshold regime $0 < \lambda < \frac{1}{n + 1}$, the normalized remainder
$T_{n,\lambda}[e_\lambda]$ is strictly increasing on $(-1/\lambda, \infty)$. -/
theorem strictMonoOn_degNormRemainder_of_lt {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) :
    StrictMonoOn (degNormRemainder n lam) (Set.Ioi (-1 / lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (contDiffOn_degNormRemainder n hlam).continuousOn fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [deriv_degNormRemainder hlam n hu]
  have hint :
      0 < ∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 1) := by
    simpa using integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu 1 n (alphaParam lam n - 1)
  exact mul_pos (mul_pos (by positivity) (one_sub_succ_mul_pos hlt)) hint

/-- At the critical threshold $\lambda = \frac{1}{n + 1}$, $T_{n,\lambda}[e_\lambda](u) = 1$
identically for all $u \in \mathbb{R}$. -/
theorem degNormRemainder_eq_one_of_eq {lam : ℝ} {n : ℕ}
    (heq : lam = 1 / (n + 1 : ℝ)) (u : ℝ) :
    degNormRemainder n lam u = 1 := by
  rw [degNormRemainder_def]
  have hexp : 1 / lam - n - 1 = 0 := by
    rw [← alphaParam_def]
    exact alphaParam_eq_zero_of_eq heq
  have hcongr :
      (∫ v in (0 : ℝ)..1, (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)) =
        ∫ v in (0 : ℝ)..1, v ^ 0 * (1 - v) ^ n := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [hexp, Real.rpow_zero, pow_zero, one_mul, mul_one]
  rw [hcongr, integral_pow_mul_one_sub_pow 0 n]
  rw [zero_add, Nat.factorial_zero, Nat.factorial_succ]
  push_cast
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hn]

/-- In the super-threshold regime $\lambda > \frac{1}{n + 1}$, the normalized remainder
$T_{n,\lambda}[e_\lambda]$ is strictly decreasing on $(-1/\lambda, \infty)$. -/
theorem strictAntiOn_degNormRemainder_of_gt {lam : ℝ} {n : ℕ}
    (hgt : 1 / (n + 1 : ℝ) < lam) :
    StrictAntiOn (degNormRemainder n lam) (Set.Ioi (-1 / lam)) := by
  have hlam : 0 < lam := lt_trans (by positivity) hgt
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (contDiffOn_degNormRemainder n hlam).continuousOn fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [deriv_degNormRemainder hlam n hu]
  have hint :
      0 < ∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 1) := by
    simpa using integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu 1 n (alphaParam lam n - 1)
  have hpre : (n + 1 : ℝ) * (1 - (n + 1 : ℝ) * lam) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (one_sub_succ_mul_neg hgt)
  exact mul_neg_of_neg_of_pos hpre hint

/-- Exact monotonicity threshold classification for $T_{n,\lambda}[e_\lambda]$ across
$\lambda = \frac{1}{n + 1}$. -/
theorem monotonicity_threshold {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (lam < 1 / (n + 1 : ℝ) →
      StrictMonoOn (degNormRemainder n lam) (Set.Ioi (-1 / lam))) ∧
    (lam = 1 / (n + 1 : ℝ) → ∀ u : ℝ, degNormRemainder n lam u = 1) ∧
    (1 / (n + 1 : ℝ) < lam →
      StrictAntiOn (degNormRemainder n lam) (Set.Ioi (-1 / lam))) :=
  ⟨strictMonoOn_degNormRemainder_of_lt hlam,
    degNormRemainder_eq_one_of_eq,
    strictAntiOn_degNormRemainder_of_gt⟩

/-! ### Section 5: Logarithmic Second Derivative and Convexity Equivalences -/

/-- The logarithmic second derivative
$L(u) = \frac{f''(u) f(u) - [f'(u)]^2}{[f(u)]^2}$ of a function $f : \mathbb{R} \to \mathbb{R}$
at $u \in \mathbb{R}$. -/
noncomputable def logSecondDeriv (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (iteratedDeriv 2 f u * f u - (deriv f u) ^ 2) / (f u) ^ 2

/-- Definitional formula for `logSecondDeriv`. -/
theorem logSecondDeriv_def (f : ℝ → ℝ) (u : ℝ) :
    logSecondDeriv f u = (iteratedDeriv 2 f u * f u - (deriv f u) ^ 2) / (f u) ^ 2 :=
  rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is globally logarithmically convex on $I$ if
$L(u) \ge 0$ for all $u \in I$. -/
def IsGloballyLogConvexOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, 0 ≤ logSecondDeriv f u

/-- Definitional characterization of `IsGloballyLogConvexOn`. -/
theorem isGloballyLogConvexOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsGloballyLogConvexOn f I ↔ ∀ u ∈ I, 0 ≤ logSecondDeriv f u :=
  Iff.rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is globally logarithmically concave on $I$ if
$L(u) \le 0$ for all $u \in I$. -/
def IsGloballyLogConcaveOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, logSecondDeriv f u ≤ 0

/-- Definitional characterization of `IsGloballyLogConcaveOn`. -/
theorem isGloballyLogConcaveOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsGloballyLogConcaveOn f I ↔ ∀ u ∈ I, logSecondDeriv f u ≤ 0 :=
  Iff.rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is locally logarithmically convex at $u_0$ if
$L(u_0) \ge 0$. -/
def IsLocallyLogConvexAt (f : ℝ → ℝ) (u₀ : ℝ) : Prop :=
  0 ≤ logSecondDeriv f u₀

/-- Definitional characterization of `IsLocallyLogConvexAt`. -/
theorem isLocallyLogConvexAt_def (f : ℝ → ℝ) (u₀ : ℝ) :
    IsLocallyLogConvexAt f u₀ ↔ 0 ≤ logSecondDeriv f u₀ :=
  Iff.rfl

private lemma contDiffOn_log_comp_degNormRemainder {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.log (degNormRemainder n lam t)) (Set.Ioi (-1 / lam)) :=
  (contDiffOn_degNormRemainder n hlam).log fun _ ht ↦ (degNormRemainder_pos n hlam ht).ne'

private lemma differentiableAt_degNormRemainder {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {u : ℝ}
    (hu : -1 / lam < u) : DifferentiableAt ℝ (degNormRemainder n lam) u :=
  ((contDiffOn_degNormRemainder n hlam u hu).differentiableWithinAt (by simp)).differentiableAt
    (isOpen_Ioi.mem_nhds hu)

private lemma differentiableAt_deriv_degNormRemainder {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {u : ℝ}
    (hu : -1 / lam < u) : DifferentiableAt ℝ (deriv (degNormRemainder n lam)) u := by
  have hcd := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp
    (contDiffOn_degNormRemainder n hlam)).2
  exact ((hcd u hu).differentiableWithinAt (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hu)

private lemma mem_Ioi_neg_inv_of_pos {lam u : ℝ} (hlam : 0 < lam) (hu : u ∈ Set.Ioi 0) :
    -1 / lam < u :=
  lt_trans (div_neg_of_neg_of_pos (by norm_num) hlam) hu

/-- Second derivative identity
$$\frac{\mathrm{d}^2}{\mathrm{d}u^2} \ln T_{n,\lambda}[e_\lambda](u) =
L(u) = \frac{f''(u) f(u) - [f'(u)]^2}{[f(u)]^2}$$
for $\lambda > 0$ and $u \in (-1/\lambda, \infty)$. -/
theorem iteratedDeriv_two_log_comp_degNormRemainder_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {u : ℝ}
    (hu : -1 / lam < u) :
    iteratedDeriv 2 (fun t ↦ Real.log (degNormRemainder n lam t)) u =
      logSecondDeriv (degNormRemainder n lam) u := by
  let f := degNormRemainder n lam
  have hev : deriv (fun t ↦ Real.log (f t)) =ᶠ[𝓝 u] deriv f / f := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact deriv.log (differentiableAt_degNormRemainder hlam n ht)
      (degNormRemainder_pos n hlam ht).ne'
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq,
    deriv_div (differentiableAt_deriv_degNormRemainder hlam n hu)
      (differentiableAt_degNormRemainder hlam n hu) (degNormRemainder_pos n hlam hu).ne',
    logSecondDeriv_def, iteratedDeriv_succ', iteratedDeriv_one]
  ring

/-- Equivalence between convexity of $\ln T_{n,\lambda}[e_\lambda]$ on $(0, \infty)$ and
nonnegativity of `logSecondDeriv` on $(0, \infty)$ for $\lambda > 0$. -/
theorem convexOn_log_iff_isGloballyLogConvexOn_Ioi {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ConvexOn ℝ (Set.Ioi 0) (fun u ↦ Real.log (degNormRemainder n lam u)) ↔
      IsGloballyLogConvexOn (degNormRemainder n lam) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (degNormRemainder n lam u)
  have hcd : ContDiffOn ℝ ∞ g (Set.Ioi (-1 / lam)) :=
    contDiffOn_log_comp_degNormRemainder hlam n
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-1 / lam) := fun u hu ↦ mem_Ioi_neg_inv_of_pos hlam hu
  have hg_diff : DifferentiableOn ℝ g (Set.Ioi 0) :=
    (hcd.differentiableOn (by simp)).mono hsub
  have hdg_cd : ContDiffOn ℝ ∞ (deriv g) (Set.Ioi (-1 / lam)) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hcd).2
  have hdg_diff : DifferentiableOn ℝ (deriv g) (Set.Ioi 0) :=
    (hdg_cd.differentiableOn (by simp)).mono hsub
  constructor
  · intro hconv u hu
    have hu_dom : -1 / lam < u := mem_Ioi_neg_inv_of_pos hlam hu
    rw [← iteratedDeriv_two_log_comp_degNormRemainder_eq hlam n hu_dom, iteratedDeriv_succ',
      iteratedDeriv_one, ← derivWithin_of_isOpen isOpen_Ioi hu]
    exact (hconv.monotoneOn_deriv fun x hx ↦
      (hg_diff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).derivWithin_nonneg
  · intro hglc
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hg_diff.continuousOn
      (by simpa [interior_Ioi] using hg_diff) (by simpa [interior_Ioi] using hdg_diff) ?_
    intro u hu
    rw [interior_Ioi] at hu
    have hu_dom : -1 / lam < u := mem_Ioi_neg_inv_of_pos hlam hu
    change 0 ≤ deriv (deriv g) u
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ',
      iteratedDeriv_two_log_comp_degNormRemainder_eq hlam n hu_dom]
    exact hglc u hu

/-- Strict negativity of `logSecondDeriv` on $(0, \infty)$ implies strict concavity of
$\ln T_{n,\lambda}[e_\lambda]$ on $(0, \infty)$ for $\lambda > 0$. -/
theorem strictConcaveOn_log_of_logSecondDeriv_neg_Ioi {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (hneg : ∀ u ∈ Set.Ioi 0, logSecondDeriv (degNormRemainder n lam) u < 0) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun u ↦ Real.log (degNormRemainder n lam u)) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (degNormRemainder n lam u)
  have hcd : ContDiffOn ℝ ∞ g (Set.Ioi (-1 / lam)) :=
    contDiffOn_log_comp_degNormRemainder hlam n
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-1 / lam) := fun u hu ↦ mem_Ioi_neg_inv_of_pos hlam hu
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) (hcd.continuousOn.mono hsub) ?_
  intro u hu
  rw [interior_Ioi] at hu
  have hu_dom : -1 / lam < u := mem_Ioi_neg_inv_of_pos hlam hu
  change deriv (deriv g) u < 0
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ',
    iteratedDeriv_two_log_comp_degNormRemainder_eq hlam n hu_dom]
  exact hneg u hu

/-! ### Section 5: Phase Transitions in Logarithmic Convexity -/

/-- Closed-form second derivative of $T_{n,\lambda}[e_\lambda](u)$ on $(-1/\lambda, \infty)$ for
$\lambda > 0$:
$$T_{n,\lambda}''[e_\lambda](u) =
(n + 1)\bigl(1 - (n + 1)\lambda\bigr)\bigl(1 - (n + 2)\lambda\bigr)
\int_0^1 v^2 (1 - v)^n (1 + \lambda u v)^{\alpha(\lambda, n) - 2}\,\mathrm{d}v.$$ -/
theorem iteratedDeriv_two_degNormRemainder_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {u : ℝ}
    (hu : -1 / lam < u) :
    iteratedDeriv 2 (degNormRemainder n lam) u =
      (n + 1 : ℝ) * (1 - (n + 1 : ℝ) * lam) * (1 - (n + 2 : ℝ) * lam) *
        ∫ v in (0 : ℝ)..1,
          v ^ 2 * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 2) := by
  rw [iteratedDeriv_degNormRemainder n 2 hlam hu]
  have hpoch :
      (descPochhammer ℝ 2).eval (1 / lam - n - 1) * lam ^ 2 =
        (1 - (n + 1 : ℝ) * lam) * (1 - (n + 2 : ℝ) * lam) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one,
      Polynomial.eval_X, Nat.cast_one, ← alphaParam_def]
    calc
      alphaParam lam n * (alphaParam lam n - 1) * lam ^ 2
          = (alphaParam lam n * lam) * ((alphaParam lam n - 1) * lam) := by ring
      _ = (1 - (n + 1 : ℝ) * lam) * (1 - (n + 2 : ℝ) * lam) := by
          rw [alphaParam_mul_eq hlam.ne' n, alphaParam_sub_one_mul_eq hlam.ne' n]
  have hcongr :
      (∫ v in (0 : ℝ)..1,
          v ^ 2 * (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1 - (2 : ℕ))) =
        ∫ v in (0 : ℝ)..1,
          v ^ 2 * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 2) := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [alphaParam_def]
    simp
  rw [hcongr, mul_assoc (n + 1 : ℝ), hpoch]
  ring

/-- In the regime $\frac{1}{n + 2} \le \lambda < \frac{1}{n + 1}$, the logarithmic second
derivative satisfies $L(u) < 0$ for all $u \in (0, \infty)$. -/
theorem logSecondDeriv_neg_of_mem_Ico {lam : ℝ} {n : ℕ}
    (hle : 1 / (n + 2 : ℝ) ≤ lam) (hlt : lam < 1 / (n + 1 : ℝ)) :
    ∀ u ∈ Set.Ioi 0, logSecondDeriv (degNormRemainder n lam) u < 0 := by
  intro u hu
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hle
  have hu_dom : -1 / lam < u := mem_Ioi_neg_inv_of_pos hlam hu
  have hf_pos : 0 < degNormRemainder n lam u := degNormRemainder_pos n hlam hu_dom
  have hP : 0 < 1 - (n + 1 : ℝ) * lam := one_sub_succ_mul_pos hlt
  have hQ : 1 - (n + 2 : ℝ) * lam ≤ 0 := by
    have h1 : 1 ≤ lam * (n + 2 : ℝ) := (div_le_iff₀ (by positivity)).mp hle
    linarith
  have hd1_pos : 0 < deriv (degNormRemainder n lam) u := by
    rw [deriv_degNormRemainder hlam n hu_dom]
    have hint :
        0 < ∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 1) := by
      simpa using integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu_dom 1 n (alphaParam lam n - 1)
    exact mul_pos (mul_pos (by positivity) hP) hint
  have hd2_nonpos : iteratedDeriv 2 (degNormRemainder n lam) u ≤ 0 := by
    rw [iteratedDeriv_two_degNormRemainder_eq hlam n hu_dom]
    have hint :
        0 < ∫ v in (0 : ℝ)..1,
          v ^ 2 * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - 2) :=
      integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu_dom 2 n (alphaParam lam n - 2)
    have hpre : (n + 1 : ℝ) * (1 - (n + 1 : ℝ) * lam) * (1 - (n + 2 : ℝ) * lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (by positivity) hP).le hQ
    exact mul_nonpos_of_nonpos_of_nonneg hpre hint.le
  rw [logSecondDeriv_def]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hf_pos)
  have hprod : iteratedDeriv 2 (degNormRemainder n lam) u * degNormRemainder n lam u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hd2_nonpos hf_pos.le
  have hsq : 0 < (deriv (degNormRemainder n lam) u) ^ 2 := sq_pos_of_pos hd1_pos
  linarith

/-- In the regime $\frac{1}{n + 2} \le \lambda < \frac{1}{n + 1}$, $\ln T_{n,\lambda}[e_\lambda]$
is strictly concave on $(0, \infty)$. -/
theorem strictConcaveOn_log_of_mem_Ico {lam : ℝ} {n : ℕ}
    (hle : 1 / (n + 2 : ℝ) ≤ lam) (hlt : lam < 1 / (n + 1 : ℝ)) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun u ↦ Real.log (degNormRemainder n lam u)) :=
  strictConcaveOn_log_of_logSecondDeriv_neg_Ioi (lt_of_lt_of_le (by positivity) hle) n
    (logSecondDeriv_neg_of_mem_Ico hle hlt)

/-- In the regime $\frac{1}{n + 2} \le \lambda < \frac{1}{n + 1}$, $T_{n,\lambda}[e_\lambda]$
is globally logarithmically concave on $(0, \infty)$. -/
theorem isGloballyLogConcaveOn_of_mem_Ico {lam : ℝ} {n : ℕ}
    (hle : 1 / (n + 2 : ℝ) ≤ lam) (hlt : lam < 1 / (n + 1 : ℝ)) :
    IsGloballyLogConcaveOn (degNormRemainder n lam) (Set.Ioi 0) :=
  fun u hu ↦ (logSecondDeriv_neg_of_mem_Ico hle hlt u hu).le

/-- At $\lambda = \frac{1}{n + 1}$, the logarithmic second derivative vanishes identically:
$L(u) = 0$ for all $u \in \mathbb{R}$. -/
theorem logSecondDeriv_eq_zero_of_eq {lam : ℝ} {n : ℕ}
    (heq : lam = 1 / (n + 1 : ℝ)) :
    ∀ u : ℝ, logSecondDeriv (degNormRemainder n lam) u = 0 := by
  intro u
  have hfn : degNormRemainder n lam = fun _ ↦ (1 : ℝ) :=
    funext (degNormRemainder_eq_one_of_eq heq)
  rw [logSecondDeriv_def, hfn, iteratedDeriv_const, deriv_const]
  simp

/-- Closed-form origin value of the logarithmic second derivative for $\lambda > 0$:
$$L(0) = \frac{\bigl(1 - (n + 1)\lambda\bigr)\bigl((n + 1) - (n^2 + 4n + 5)\lambda\bigr)}
{(n + 2)^2 (n + 3)}.$$ -/
theorem logSecondDeriv_degNormRemainder_zero {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    logSecondDeriv (degNormRemainder n lam) 0 =
      (1 - (n + 1 : ℝ) * lam) * ((n + 1 : ℝ) - ((n : ℝ) ^ 2 + 4 * n + 5) * lam) /
        ((n + 2 : ℝ) ^ 2 * (n + 3 : ℝ)) := by
  have hu0 : -1 / lam < (0 : ℝ) := div_neg_of_neg_of_pos (by norm_num) hlam
  have hfn : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
  have hderiv1 : deriv (degNormRemainder n lam) 0 = (1 - (n + 1 : ℝ) * lam) / (n + 2 : ℝ) := by
    rw [deriv_degNormRemainder hlam n hu0]
    have hcongr :
        (∫ v in (0 : ℝ)..1, v * (1 - v) ^ n * (1 + lam * 0 * v) ^ (alphaParam lam n - 1)) =
          ∫ v in (0 : ℝ)..1, v ^ 1 * (1 - v) ^ n := by
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp
    rw [hcongr, integral_pow_mul_one_sub_pow 1 n]
    have hfac : (((1 + n + 1)! : ℕ) : ℝ) = (n + 2 : ℝ) * (n + 1 : ℝ) * (n ! : ℝ) := by
      rw [show 1 + n + 1 = n + 2 from by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul]
    field_simp [hn1, hn2, hfn]
  have hderiv2 :
      iteratedDeriv 2 (degNormRemainder n lam) 0 =
        2 * (1 - (n + 1 : ℝ) * lam) * (1 - (n + 2 : ℝ) * lam) /
          ((n + 2 : ℝ) * (n + 3 : ℝ)) := by
    rw [iteratedDeriv_two_degNormRemainder_eq hlam n hu0]
    have hcongr :
        (∫ v in (0 : ℝ)..1,
            v ^ 2 * (1 - v) ^ n * (1 + lam * 0 * v) ^ (alphaParam lam n - 2)) =
          ∫ v in (0 : ℝ)..1, v ^ 2 * (1 - v) ^ n := by
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp
    rw [hcongr, integral_pow_mul_one_sub_pow 2 n]
    have hfac :
        (((2 + n + 1)! : ℕ) : ℝ) = (n + 3 : ℝ) * (n + 2 : ℝ) * (n + 1 : ℝ) * (n ! : ℝ) := by
      rw [show 2 + n + 1 = n + 3 from by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    simp only [show (2 ! : ℝ) = 2 by norm_num]
    field_simp [hn1, hn2, hn3, hfn]
  rw [logSecondDeriv_def, degNormRemainder_zero, hderiv1, hderiv2]
  field_simp [hn2, hn3]
  ring

/-- Sharp characterization of $L(0) < 0$ in the increasing regime $0 < \lambda < \frac{1}{n + 1}$:
$L(0) < 0 \iff \frac{n + 1}{n^2 + 4n + 5} < \lambda$. -/
theorem logSecondDeriv_zero_neg_iff {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) :
    logSecondDeriv (degNormRemainder n lam) 0 < 0 ↔
      (n + 1 : ℝ) / ((n : ℝ) ^ 2 + 4 * n + 5) < lam := by
  rw [logSecondDeriv_degNormRemainder_zero hlam n]
  have hden : 0 < (n + 2 : ℝ) ^ 2 * (n + 3 : ℝ) := by positivity
  have hP : 0 < 1 - (n + 1 : ℝ) * lam := one_sub_succ_mul_pos hlt
  have hqden : 0 < (n : ℝ) ^ 2 + 4 * n + 5 := by positivity
  rw [div_neg_iff]
  simp only [hden, hden.not_gt, and_false, and_true, false_or]
  have hmul :
      (1 - (n + 1 : ℝ) * lam) * ((n + 1 : ℝ) - ((n : ℝ) ^ 2 + 4 * n + 5) * lam) < 0 ↔
        (n + 1 : ℝ) - ((n : ℝ) ^ 2 + 4 * n + 5) * lam < 0 := by
    constructor
    · intro h
      by_contra! hge
      exact h.not_ge (mul_nonneg hP.le hge)
    · intro h
      exact mul_neg_of_pos_of_neg hP h
  rw [hmul, sub_neg, div_lt_iff₀ hqden, mul_comm lam]

/-- Local failure of logarithmic convexity at the origin: $L(0) < 0$ whenever
$\frac{n + 1}{n^2 + 4n + 5} < \lambda < \frac{1}{n + 2}$. -/
theorem logSecondDeriv_zero_neg_of_mem_Ioo {lam : ℝ} {n : ℕ}
    (hgt : (n + 1 : ℝ) / ((n : ℝ) ^ 2 + 4 * n + 5) < lam)
    (hlt : lam < 1 / (n + 2 : ℝ)) :
    logSecondDeriv (degNormRemainder n lam) 0 < 0 := by
  have hlam : 0 < lam := lt_trans (by positivity) hgt
  have hlt1 : lam < 1 / (n + 1 : ℝ) :=
    lt_trans hlt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  exact (logSecondDeriv_zero_neg_iff hlam hlt1).mpr hgt

/-- Failure of `IsLocallyLogConvexAt` at $u_0 = 0$ for
$\frac{n + 1}{n^2 + 4n + 5} < \lambda < \frac{1}{n + 2}$. -/
theorem not_isLocallyLogConvexAt_zero_of_mem_Ioo {lam : ℝ} {n : ℕ}
    (hgt : (n + 1 : ℝ) / ((n : ℝ) ^ 2 + 4 * n + 5) < lam)
    (hlt : lam < 1 / (n + 2 : ℝ)) :
    ¬ IsLocallyLogConvexAt (degNormRemainder n lam) 0 := by
  rw [isLocallyLogConvexAt_def, not_le]
  exact logSecondDeriv_zero_neg_of_mem_Ioo hgt hlt

/-- Phase transitions in logarithmic convexity across the intervals
$[\frac{1}{n+2}, \frac{1}{n+1})$, $\{\frac{1}{n+1}\}$, and
$(\frac{n+1}{n^2+4n+5}, \frac{1}{n+2})$. -/
theorem log_convex_failure (n : ℕ) (lam : ℝ) :
    (1 / (n + 2 : ℝ) ≤ lam → lam < 1 / (n + 1 : ℝ) →
      (∀ u ∈ Set.Ioi 0, logSecondDeriv (degNormRemainder n lam) u < 0) ∧
        StrictConcaveOn ℝ (Set.Ioi 0) (fun u ↦ Real.log (degNormRemainder n lam u))) ∧
    (lam = 1 / (n + 1 : ℝ) →
      (∀ u : ℝ, degNormRemainder n lam u = 1) ∧
        ∀ u : ℝ, logSecondDeriv (degNormRemainder n lam) u = 0) ∧
    ((n + 1 : ℝ) / ((n : ℝ) ^ 2 + 4 * n + 5) < lam → lam < 1 / (n + 2 : ℝ) →
      logSecondDeriv (degNormRemainder n lam) 0 < 0) :=
  ⟨fun hle hlt ↦ ⟨logSecondDeriv_neg_of_mem_Ico hle hlt, strictConcaveOn_log_of_mem_Ico hle hlt⟩,
    fun heq ↦ ⟨degNormRemainder_eq_one_of_eq heq, logSecondDeriv_eq_zero_of_eq heq⟩,
    fun hgt hlt ↦ logSecondDeriv_zero_neg_of_mem_Ioo hgt hlt⟩

/-! ### Section 5: Asymptotic Factorization and Global Failure -/

/-- The parametric Beta-type integral
$I_j(u) = \int_0^1 v^j (1 - v)^n (1 + \lambda u v)^{\alpha(\lambda, n) - j}\,\mathrm{d}v$
for $n, j \in \mathbb{N}$ and $\lambda, u \in \mathbb{R}$. -/
noncomputable def asymptoticIntegral (n j : ℕ) (lam u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ j * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - j)

/-- Definitional formula for `asymptoticIntegral`. -/
theorem asymptoticIntegral_def (n j : ℕ) (lam u : ℝ) :
    asymptoticIntegral n j lam u =
      ∫ v in (0 : ℝ)..1, v ^ j * (1 - v) ^ n * (1 + lam * u * v) ^ (alphaParam lam n - j) :=
  rfl

/-- The limiting Euler Beta constant $G_n = B(n + 1, \alpha(\lambda, n) + 1)$. -/
noncomputable def betaLimitConst (n : ℕ) (lam : ℝ) : ℝ :=
  ProbabilityTheory.beta (n + 1 : ℝ) (alphaParam lam n + 1)

/-- Definitional formula for `betaLimitConst`. -/
theorem betaLimitConst_def (n : ℕ) (lam : ℝ) :
    betaLimitConst n lam = ProbabilityTheory.beta (n + 1 : ℝ) (alphaParam lam n + 1) :=
  rfl

/-- Strict positivity $G_n = B(n + 1, \alpha(\lambda, n) + 1) > 0$ when
$0 < \lambda < \frac{1}{n + 1}$. -/
theorem betaLimitConst_pos {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) : 0 < betaLimitConst n lam := by
  rw [betaLimitConst_def]
  exact ProbabilityTheory.beta_pos (by positivity) (by linarith [alphaParam_pos_of_lt hlam hlt])

private lemma uniform_domination_asymptotic {α : ℝ} (hα : 0 < α) (j : ℕ) {w r : ℝ}
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - w) ^ j * (1 - r * w) ^ (α - j) ≤ 1 := by
  have h1w_nonneg : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have h1w_le : 1 - w ≤ 1 := by linarith
  have hrw_lt_w : r * w < w := mul_lt_of_lt_one_left hw0 hr1
  have h1rw_pos : 0 < 1 - r * w := by linarith
  have h1rw_le : 1 - r * w ≤ 1 := by nlinarith
  rcases le_total 0 (α - j) with hpos | hneg
  · calc
      (1 - w) ^ j * (1 - r * w) ^ (α - j)
          ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ h1w_nonneg h1w_le)
          (Real.rpow_le_one h1rw_pos.le h1rw_le hpos)
          (Real.rpow_nonneg h1rw_pos.le _) zero_le_one
      _ = 1 := one_mul 1
  · rcases eq_or_lt_of_le hw1 with rfl | hw_lt
    · have hj_ne : j ≠ 0 := by
        rintro rfl
        simp only [CharP.cast_eq_zero, sub_zero] at hneg
        linarith
      simp [hj_ne]
    · have h1w_pos : 0 < 1 - w := sub_pos.mpr hw_lt
      have hrpow : (1 - r * w) ^ (α - j) ≤ (1 - w) ^ (α - j) :=
        Real.rpow_le_rpow_of_nonpos h1w_pos (by linarith) hneg
      calc
        (1 - w) ^ j * (1 - r * w) ^ (α - j)
            ≤ (1 - w) ^ j * (1 - w) ^ (α - j) :=
          mul_le_mul_of_nonneg_left hrpow (pow_nonneg h1w_nonneg j)
        _ = (1 - w) ^ (j : ℝ) * (1 - w) ^ (α - j) := by rw [Real.rpow_natCast]
        _ = (1 - w) ^ ((j : ℝ) + (α - j)) := (Real.rpow_add h1w_pos _ _).symm
        _ = (1 - w) ^ α := by ring_nf
        _ ≤ 1 := Real.rpow_le_one h1w_nonneg h1w_le hα.le

private lemma tendsto_mul_div_one_add_mul {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun u ↦ lam * u / (1 + lam * u)) Filter.atTop (nhds 1) := by
  have hlu : Filter.Tendsto (fun u ↦ lam * u) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hlam tendsto_id
  have hinv : Filter.Tendsto (fun u ↦ (lam * u)⁻¹ + 1) Filter.atTop (nhds (0 + 1)) :=
    (tendsto_inv_atTop_zero.comp hlu).add tendsto_const_nhds
  rw [zero_add] at hinv
  have hdiv : Filter.Tendsto (fun u ↦ 1 / ((lam * u)⁻¹ + 1)) Filter.atTop (nhds (1 / 1)) :=
    tendsto_const_nhds.div hinv one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hlu_pos : 0 < lam * u := mul_pos hlam hu
  field_simp [hlu_pos.ne']

/-- Convergence of the rescaled integral
$$\lim_{u \to \infty} \frac{I_j(u)}{(1 + \lambda u)^{\alpha(\lambda, n) - j}} =
B(n + 1, \alpha(\lambda, n) + 1)$$
for $0 < \lambda < \frac{1}{n + 1}$ and $j \in \mathbb{N}$. -/
theorem tendsto_asymptoticIntegral_div {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) (j : ℕ) :
    Filter.Tendsto
      (fun u ↦ asymptoticIntegral n j lam u / (1 + lam * u) ^ (alphaParam lam n - j))
      Filter.atTop (nhds (betaLimitConst n lam)) := by
  set α : ℝ := alphaParam lam n
  have hα : 0 < α := alphaParam_pos_of_lt hlam hlt
  let F : ℝ → ℝ → ℝ := fun u w ↦
    (1 - w) ^ j * w ^ n * (1 - (lam * u / (1 + lam * u)) * w) ^ (α - j)
  have h_eq :
      ∀ᶠ u in Filter.atTop,
        asymptoticIntegral n j lam u / (1 + lam * u) ^ (α - j) =
          ∫ w in (0 : ℝ)..1, F u w := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [asymptoticIntegral_def]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ v ^ j * (1 - v) ^ n * (1 + lam * u * v) ^ (α - j)) 1 (a := 0) (b := 1)
    simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
    rw [← hsub, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hw
    have h1lu_pos : 0 < 1 + lam * u := by positivity
    have hr_lt : lam * u / (1 + lam * u) < 1 := (div_lt_one h1lu_pos).mpr (by linarith)
    have h1rw_nonneg : 0 ≤ 1 - (lam * u / (1 + lam * u)) * w := by
      have h1 : (lam * u / (1 + lam * u)) * w ≤ 1 * 1 :=
        mul_le_mul hr_lt.le hw.2 hw.1 zero_le_one
      linarith
    have hfac :
        1 + lam * u * (1 - w) = (1 + lam * u) * (1 - (lam * u / (1 + lam * u)) * w) := by
      field_simp [h1lu_pos.ne']
      ring
    rw [hfac, Real.mul_rpow h1lu_pos.le h1rw_nonneg]
    have hp_ne : (1 + lam * u) ^ (α - j) ≠ 0 := (Real.rpow_pos_of_pos h1lu_pos _).ne'
    dsimp [F]
    field_simp [hp_ne]
  have h_lim_int :
      Filter.Tendsto (fun u ↦ ∫ w in (0 : ℝ)..1, F u w) Filter.atTop
        (nhds (∫ w in (0 : ℝ)..1, w ^ n * (1 - w) ^ α)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ w ^ n) ?_ ?_ ((continuous_pow n).intervalIntegrable 0 1) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have h1lu_pos : 0 < 1 + lam * u := by positivity
      have hr_lt : lam * u / (1 + lam * u) < 1 := (div_lt_one h1lu_pos).mpr (by linarith)
      have hcont : ContinuousOn (F u) (Set.Icc 0 1) := by
        refine ContinuousOn.mul (by fun_prop) ?_
        refine ContinuousOn.rpow_const (by fun_prop) fun w hw ↦ Or.inl ?_
        have h1 : (lam * u / (1 + lam * u)) * w ≤ lam * u / (1 + lam * u) :=
          mul_le_of_le_one_right (by positivity) hw.2
        linarith
      exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_set
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).subset)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      filter_upwards with w hw
      rw [Set.uIoc_of_le zero_le_one] at hw
      have h1lu_pos : 0 < 1 + lam * u := by positivity
      set r : ℝ := lam * u / (1 + lam * u)
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := (div_lt_one h1lu_pos).mpr (by linarith)
      have h1rw_pos : 0 < 1 - r * w := by
        have h1 : r * w ≤ r := mul_le_of_le_one_right hr0 hw.2
        linarith
      have hFu_nonneg : 0 ≤ F u w :=
        mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hw.2) j) (pow_nonneg hw.1.le n))
          (Real.rpow_pos_of_pos h1rw_pos _).le
      rw [Real.norm_of_nonneg hFu_nonneg]
      calc
        F u w = w ^ n * ((1 - w) ^ j * (1 - r * w) ^ (α - j)) := by dsimp [F]; ring
        _ ≤ w ^ n * 1 :=
          mul_le_mul_of_nonneg_left
            (uniform_domination_asymptotic hα j hw.1 hw.2 hr0 hr1) (pow_nonneg hw.1.le n)
        _ = w ^ n := mul_one _
    · filter_upwards with w hw
      rw [Set.uIoc_of_le zero_le_one] at hw
      have hr_lim : Filter.Tendsto (fun u ↦ lam * u / (1 + lam * u)) Filter.atTop (nhds 1) :=
        tendsto_mul_div_one_add_mul hlam
      rcases eq_or_lt_of_le hw.2 with rfl | hw1
      · simp only [sub_self, Real.zero_rpow hα.ne', mul_zero]
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp only [F, pow_zero, one_mul, mul_one, Nat.cast_zero, sub_zero]
          have h1r :
              Filter.Tendsto (fun u ↦ 1 - lam * u / (1 + lam * u)) Filter.atTop (nhds 0) := by
            simpa using hr_lim.const_sub 1
          have hrpow :
              Filter.Tendsto (fun u ↦ (1 - lam * u / (1 + lam * u)) ^ α) Filter.atTop
                (nhds ((0 : ℝ) ^ α)) :=
            (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp h1r
          simpa [Real.zero_rpow hα.ne'] using hrpow
        · simp [F, hj_pos.ne']
      · have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
        have h1rw_lim :
            Filter.Tendsto (fun u ↦ 1 - (lam * u / (1 + lam * u)) * w) Filter.atTop
              (nhds (1 - 1 * w)) :=
          tendsto_const_nhds.sub (hr_lim.mul tendsto_const_nhds)
        rw [one_mul] at h1rw_lim
        have hrpow_lim :
            Filter.Tendsto (fun u ↦ (1 - (lam * u / (1 + lam * u)) * w) ^ (α - j))
              Filter.atTop (nhds ((1 - w) ^ (α - j))) :=
          h1rw_lim.rpow_const (Or.inl h1w_pos.ne')
        have hprod_lim :
            Filter.Tendsto (fun u ↦ F u w) Filter.atTop
              (nhds ((1 - w) ^ j * w ^ n * (1 - w) ^ (α - j))) :=
          tendsto_const_nhds.mul hrpow_lim
        have htarget : (1 - w) ^ j * w ^ n * (1 - w) ^ (α - j) = w ^ n * (1 - w) ^ α := by
          calc
            (1 - w) ^ j * w ^ n * (1 - w) ^ (α - j)
                = w ^ n * ((1 - w) ^ (j : ℝ) * (1 - w) ^ (α - j)) := by
                  rw [Real.rpow_natCast]
                  ring
            _ = w ^ n * (1 - w) ^ ((j : ℝ) + (α - j)) := by rw [Real.rpow_add h1w_pos]
            _ = w ^ n * (1 - w) ^ α := by ring_nf
        rwa [htarget] at hprod_lim
  have hbeta : ∫ w in (0 : ℝ)..1, w ^ n * (1 - w) ^ α = betaLimitConst n lam := by
    rw [betaLimitConst_def, ← TauCeti.integral_rpow_mul_one_sub_rpow
      (by positivity : (0 : ℝ) < n + 1) (by linarith : (0 : ℝ) < α + 1)]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hw
    have hexp1 : ((n + 1 : ℝ) - 1) = (n : ℝ) := by ring
    have hexp2 : (α + 1 - 1) = α := by ring
    rw [hexp1, hexp2, Real.rpow_natCast]
  rw [hbeta] at h_lim_int
  exact h_lim_int.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Asymptotic equivalence $I_j(u) \sim G_n (1 + \lambda u)^{\alpha(\lambda, n) - j}$ as
$u \to \infty$ for $0 < \lambda < \frac{1}{n + 1}$ and $j \in \mathbb{N}$. -/
theorem asymptoticIntegral_isEquivalent {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) (j : ℕ) :
    (asymptoticIntegral n j lam) ~[Filter.atTop]
      (fun u ↦ betaLimitConst n lam * (1 + lam * u) ^ (alphaParam lam n - j)) := by
  have hc_pos : 0 < betaLimitConst n lam := betaLimitConst_pos hlam hlt
  have hdiv := (tendsto_asymptoticIntegral_div hlam hlt j).div_const (betaLimitConst n lam)
  rw [div_self hc_pos.ne'] at hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine hdiv.congr fun u ↦ ?_
  simp [div_div, mul_comm]

/-! ### Section 5: Asymptotic Limit and Global Failure of Logarithmic Convexity -/

/-- Exact asymptotic limit
$$\lim_{u \to \infty} u^2 L(u) = -\alpha(\lambda, n) < 0$$
for every $\lambda \in (0, \frac{1}{n + 1})$. -/
theorem tendsto_sq_mul_logSecondDeriv_atTop {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) :
    Filter.Tendsto (fun u ↦ u ^ 2 * logSecondDeriv (degNormRemainder n lam) u)
      Filter.atTop (nhds (-alphaParam lam n)) := by
  set α : ℝ := alphaParam lam n
  have hα : 0 < α := alphaParam_pos_of_lt hlam hlt
  set G : ℝ := betaLimitConst n lam
  have hG : 0 < G := betaLimitConst_pos hlam hlt
  let q : ℕ → ℝ → ℝ := fun j u ↦
    asymptoticIntegral n j lam u / (1 + lam * u) ^ (α - j)
  have hq0 : Filter.Tendsto (q 0) Filter.atTop (nhds G) :=
    tendsto_asymptoticIntegral_div hlam hlt 0
  have hq1 : Filter.Tendsto (q 1) Filter.atTop (nhds G) :=
    tendsto_asymptoticIntegral_div hlam hlt 1
  have hq2 : Filter.Tendsto (q 2) Filter.atTop (nhds G) :=
    tendsto_asymptoticIntegral_div hlam hlt 2
  have hr : Filter.Tendsto (fun u ↦ lam * u / (1 + lam * u)) Filter.atTop (nhds 1) :=
    tendsto_mul_div_one_add_mul hlam
  let rhs : ℝ → ℝ := fun u ↦
    (lam * u / (1 + lam * u)) ^ 2 *
      ((α * (α - 1) * q 2 u * q 0 u - α ^ 2 * (q 1 u) ^ 2) / (q 0 u) ^ 2)
  have hrhs : Filter.Tendsto rhs Filter.atTop (nhds (-α)) := by
    have hlim :
        Filter.Tendsto rhs Filter.atTop
          (nhds (1 ^ 2 * ((α * (α - 1) * G * G - α ^ 2 * G ^ 2) / G ^ 2))) :=
      (hr.pow 2).mul
        (((((tendsto_const_nhds.mul hq2).mul hq0).sub
          (tendsto_const_nhds.mul (hq1.pow 2)))).div (hq0.pow 2) (sq_pos_of_pos hG).ne')
    have hval : 1 ^ 2 * ((α * (α - 1) * G * G - α ^ 2 * G ^ 2) / G ^ 2) = -α := by
      field_simp [hG.ne']
      ring
    rwa [hval] at hlim
  refine hrhs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hu_dom : -1 / lam < u := mem_Ioi_neg_inv_of_pos hlam hu
  have h1lu_pos : 0 < 1 + lam * u := by positivity
  set P : ℝ := (1 + lam * u) ^ α
  have hP_pos : 0 < P := Real.rpow_pos_of_pos h1lu_pos α
  have hI0_pos : 0 < asymptoticIntegral n 0 lam u := by
    rw [asymptoticIntegral_def]
    simpa using integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu_dom 0 n α
  have hq0_ne : q 0 u ≠ 0 := by
    dsimp [q]
    rw [Nat.cast_zero, sub_zero]
    exact (div_pos hI0_pos hP_pos).ne'
  have hI0 : asymptoticIntegral n 0 lam u = q 0 u * P := by
    dsimp [q, P]
    rw [Nat.cast_zero, sub_zero, div_mul_cancel₀ _ hP_pos.ne']
  have hI1 : asymptoticIntegral n 1 lam u = q 1 u * (P / (1 + lam * u)) := by
    dsimp [q, P]
    rw [Nat.cast_one, Real.rpow_sub h1lu_pos, Real.rpow_one,
      div_mul_cancel₀ _ (div_pos hP_pos h1lu_pos).ne']
  have hI2 : asymptoticIntegral n 2 lam u = q 2 u * (P / (1 + lam * u) ^ 2) := by
    dsimp [q, P]
    rw [Real.rpow_sub h1lu_pos, Real.rpow_two,
      div_mul_cancel₀ _ (div_pos hP_pos (sq_pos_of_pos h1lu_pos)).ne']
  have hf0 : degNormRemainder n lam u = (n + 1 : ℝ) * asymptoticIntegral n 0 lam u := by
    rw [degNormRemainder_def, asymptoticIntegral_def]
    refine congrArg ((n + 1 : ℝ) * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    rw [pow_zero, one_mul, Nat.cast_zero, sub_zero, alphaParam_def]
  have hf1 :
      deriv (degNormRemainder n lam) u =
        (n + 1 : ℝ) * (α * lam) * asymptoticIntegral n 1 lam u := by
    rw [deriv_degNormRemainder hlam n hu_dom, asymptoticIntegral_def,
      ← alphaParam_mul_eq hlam.ne' n]
    refine congrArg ((n + 1 : ℝ) * (α * lam) * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    rw [pow_one, Nat.cast_one]
  have hf2 :
      iteratedDeriv 2 (degNormRemainder n lam) u =
        (n + 1 : ℝ) * (α * (α - 1) * lam ^ 2) * asymptoticIntegral n 2 lam u := by
    rw [iteratedDeriv_two_degNormRemainder_eq hlam n hu_dom, asymptoticIntegral_def,
      ← alphaParam_mul_eq hlam.ne' n, ← alphaParam_sub_one_mul_eq hlam.ne' n]
    have hpre :
        (n + 1 : ℝ) * (α * lam) * ((α - 1) * lam) =
          (n + 1 : ℝ) * (α * (α - 1) * lam ^ 2) := by ring
    rw [hpre]
    refine congrArg ((n + 1 : ℝ) * (α * (α - 1) * lam ^ 2) * ·)
      (intervalIntegral.integral_congr fun v _ ↦ ?_)
    simp
  rw [logSecondDeriv_def, hf0, hf1, hf2, hI0, hI1, hI2]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  dsimp [rhs]
  field_simp [hn1, hP_pos.ne', h1lu_pos.ne', hq0_ne]

/-- Strict negativity of the limiting value $-\alpha(\lambda, n) < 0$ for
$0 < \lambda < \frac{1}{n + 1}$. -/
theorem neg_alphaParam_neg_of_lt {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) : -alphaParam lam n < 0 :=
  neg_lt_zero.mpr (alphaParam_pos_of_lt hlam hlt)

/-- Eventual strict negativity of the logarithmic second derivative $L(u) < 0$ as
$u \to \infty$ for every $\lambda \in (0, \frac{1}{n + 1})$. -/
theorem eventually_logSecondDeriv_neg_atTop {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) :
    ∀ᶠ u in Filter.atTop, logSecondDeriv (degNormRemainder n lam) u < 0 := by
  have hneg : ∀ᶠ u in Filter.atTop, u ^ 2 * logSecondDeriv (degNormRemainder n lam) u < 0 :=
    (tendsto_sq_mul_logSecondDeriv_atTop hlam hlt).eventually
      (gt_mem_nhds (neg_alphaParam_neg_of_lt hlam hlt))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with u hu hprod
  exact neg_of_mul_neg_right hprod (sq_pos_of_pos hu).le

/-- Failure of global logarithmic convexity on $(0, \infty)$ for every
$\lambda \in (0, \frac{1}{n + 1})$. -/
theorem not_isGloballyLogConvexOn_Ioi {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) :
    ¬ IsGloballyLogConvexOn (degNormRemainder n lam) (Set.Ioi 0) := by
  intro hglc
  obtain ⟨u, hu, hneg⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_logSecondDeriv_neg_atTop hlam hlt)).exists
  exact hneg.not_ge (hglc u hu)

/-- Non-convexity of $\ln T_{n,\lambda}[e_\lambda]$ on $(0, \infty)$ for every
$\lambda \in (0, \frac{1}{n + 1})$. -/
theorem not_convexOn_log_degNormRemainder_Ioi {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hlt : lam < 1 / (n + 1 : ℝ)) :
    ¬ ConvexOn ℝ (Set.Ioi 0) (fun u ↦ Real.log (degNormRemainder n lam u)) := by
  rw [convexOn_log_iff_isGloballyLogConvexOn_Ioi hlam n]
  exact not_isGloballyLogConvexOn_Ioi hlam hlt

end Papers.arxiv_2607_01268
