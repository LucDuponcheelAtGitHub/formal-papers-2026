module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Scarlatti, "Second order mixed
   moment inequalities based on Gram matrices", arXiv:2606.21636,
   https://arxiv.org/abs/2606.21636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_21636.CramerRao

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Distributions.Binomial

/-!
# Clipped Binomial Estimator and $N = 4$ Cramér–Rao Bound

This module formalizes the Binomial statistical model and clipped sample-proportion example in
Section 3 (Equation 18) of Sergio Scarlatti, *"Second order mixed moment inequalities based on
Gram matrices"* (`arXiv:2606.21636v1`, June 2026):

* Canonical Binomial model $X \sim \mathrm{Bin}(m, p)$ (`ProbabilityTheory.binomial`), score
  $U_p(k) = \frac{k - m p}{p(1 - p)}$, and Fisher information $I(p) = \frac{m}{p(1 - p)}$.
* Clipped estimator $T_\varepsilon(X) = \min\{1 - \varepsilon, \max\{\varepsilon, X / m\}\}$
  for $0 < \varepsilon < 1/2$, its bias $b_\varepsilon(p)$, and $B = 1 + b_\varepsilon'(p)$.
* Equation (18): $N = 4$ auxiliary Cramér–Rao lower bound with $H = (1, T^2)^T$,
  $$E_p[A_{p,\varepsilon}^2] \ge \mathrm{LB}_{\mathrm{Walker}} +
  \frac{(I C_\varepsilon - B D)^2}{I^2 v - I D^2}.$$
* Strict non-degeneracy $I v > D^2$ for $m \ge 2$ (as $T^2$ is not an affine function of $U_p$)
  and exact degeneracy $I \mathrm{Var}_p(T) = (\mathrm{Cov}_p(U_p, T))^2$ for $H = (1, T)^T$.

## Main declarations

* `binomMeasure`, `binomPMFReal`, `binomMeanEst`, `binomScore`, `clippedBinomEst`,
  `clippedBinomBias`: Binomial model and clipped estimator definitions.
* `hasDerivAt_binomPMFReal`, `scoreAt_binomPMFReal`: score identity $U_p = \partial_p \log f_p$.
* `binomial_meanEst_expectation`, `binomial_meanEst_variance`, `binomial_score_expectation`,
  `binomial_fisherInfo`: exact first/second moments and Fisher information $I = \frac{m}{p(1-p)}$.
* `hasDerivAt_clippedBinomBias`, `binomial_clipped_err_mul_score`: $1 + b_\varepsilon'(p) =
  E_p[A_{p,\varepsilon} U_p]$.
* `binomial_clipped_four_dim_bound`: Equation (18).
* `binomial_sq_nondegenerate_of_two_le`: strict inequality $I v > D^2$ for $m \ge 2$.
* `binomial_linear_degenerate`: equality $I \mathrm{Var}_p(T) = (\mathrm{Cov}_p(U_p, T))^2$ for
  $H = (1, T)^T$.

## Source correspondence

* Section 3, Binomial example, Equation (18) (`Sesca_Gram_CR.tex`, lines 403–419).
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace Papers.arxiv_2606_21636

section BinomialDefinitions

/-- Parameter `p ∈ (0, 1)` bundled into Mathlib's `unitInterval`. -/
@[nolint defsWithUnderscore]
def binomProb (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : unitInterval :=
  ⟨p, hp0.le, hp1.le⟩

/-- Canonical Binomial distribution $\mathrm{Bin}(m, p)$ on $\mathbb{N}$ via Mathlib's
`ProbabilityTheory.binomial`. -/
@[nolint defsWithUnderscore]
noncomputable def binomMeasure (m : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : Measure ℕ :=
  ProbabilityTheory.binomial m (binomProb p hp0 hp1)

/-- Binomial probability mass function $f_p(k) = \binom{m}{k} p^k (1 - p)^{m - k}$. -/
@[nolint defsWithUnderscore]
def binomPMFReal (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

/-- Unbiased sample-mean estimator $T(k) = k / m$. -/
@[nolint defsWithUnderscore]
noncomputable def binomMeanEst (m : ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) / (m : ℝ)

/-- Binomial score function $U_p(k) = \frac{k - m p}{p(1 - p)}$. -/
@[nolint defsWithUnderscore]
noncomputable def binomScore (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - (m : ℝ) * p) / (p * (1 - p))

/-- Clipping function $t_\varepsilon(x) = \min\{1 - \varepsilon, \max\{\varepsilon, x\}\}$. -/
@[nolint defsWithUnderscore]
def clippedFn (eps x : ℝ) : ℝ :=
  min (1 - eps) (max eps x)

/-- Clipped estimator $T_\varepsilon(k) = \min\{1 - \varepsilon, \max\{\varepsilon, k/m\}\}$. -/
@[nolint defsWithUnderscore]
noncomputable def clippedBinomEst (m : ℕ) (eps : ℝ) (k : ℕ) : ℝ :=
  clippedFn eps (binomMeanEst m k)

/-- Bias $b_\varepsilon(p) = E_p[T_\varepsilon] - p$ written as a finite polynomial sum over
$0 \le k \le m$. -/
@[nolint defsWithUnderscore]
noncomputable def clippedBinomBias (m : ℕ) (eps p : ℝ) : ℝ :=
  (∑ k ∈ Finset.Iic m, binomPMFReal m p k * clippedBinomEst m eps k) - p

end BinomialDefinitions

section BinomialCalculusAndMoments

lemma binomPMFReal_pos {m k : ℕ} (hk : k ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binomPMFReal m p k := by
  have h1 : 0 < 1 - p := sub_pos.mpr hp1
  have hc : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  unfold binomPMFReal
  positivity

/-- Differentiating the Binomial PMF $f_p(k) = \binom{m}{k} p^k (1 - p)^{m - k}$ with respect to
$p \in (0, 1)$ yields $f_p(k) \cdot \frac{k - m p}{p(1 - p)}$. -/
theorem hasDerivAt_binomPMFReal (m k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun ϑ ↦ binomPMFReal m ϑ k) (binomPMFReal m p k * binomScore m p k) p := by
  have h1 : HasDerivAt (fun ϑ ↦ ϑ ^ k) ((k : ℝ) * p ^ (k - 1)) p := hasDerivAt_pow k p
  have h2_inner : HasDerivAt (fun ϑ : ℝ ↦ 1 - ϑ) (-1) p :=
    (hasDerivAt_id p).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun ϑ ↦ (1 - ϑ) ^ (m - k))
      (((m - k : ℕ) : ℝ) * (1 - p) ^ (m - k - 1) * (-1)) p :=
    h2_inner.pow (m - k)
  have hprod := (h1.const_mul (m.choose k : ℝ)).mul h2
  have hfn : ((fun y ↦ (m.choose k : ℝ) * y ^ k) * fun ϑ ↦ (1 - ϑ) ^ (m - k)) =
      fun ϑ ↦ binomPMFReal m ϑ k := rfl
  rw [hfn] at hprod
  convert hprod using 1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpow1 : (k : ℝ) * p ^ (k - 1) * p = (k : ℝ) * p ^ k := by
    cases k with
    | zero => simp
    | succ j => simp [pow_succ, mul_assoc]
  have hpow2 : ((m - k : ℕ) : ℝ) * (1 - p) ^ (m - k - 1) * (1 - p) =
      ((m - k : ℕ) : ℝ) * (1 - p) ^ (m - k) := by
    cases hmk : m - k with
    | zero => simp
    | succ j => simp [pow_succ, mul_assoc]
  by_cases hkm : k ≤ m
  · have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
    unfold binomPMFReal binomScore
    field_simp [hp0.ne', h1p.ne']
    calc (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - p * (m : ℝ))
        = (m.choose k : ℝ) * ((k : ℝ) * p ^ k) * ((1 - p) ^ (m - k) * (1 - p)) -
            (m.choose k : ℝ) * (p ^ k * p) * (((m : ℝ) - (k : ℝ)) * (1 - p) ^ (m - k)) := by
          ring
      _ = (m.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1) * p) * ((1 - p) ^ (m - k) * (1 - p)) -
            (m.choose k : ℝ) * (p ^ k * p) *
              (((m - k : ℕ) : ℝ) * (1 - p) ^ (m - k - 1) * (1 - p)) := by
          rw [hpow1, ← hcast, hpow2]
      _ = (m.choose k : ℝ) * p * (1 - p) *
            ((1 - p) ^ (m - k) * (k : ℝ) * p ^ (k - 1) +
              -(p ^ k * ((m - k : ℕ) : ℝ) * (1 - p) ^ (m - k - 1))) := by
          ring
  · have hch : m.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)
    simp [binomPMFReal, hch]

theorem scoreAt_binomPMFReal {m k : ℕ} (hk : k ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    scoreAt (binomPMFReal m) p k = binomScore m p k := by
  rw [scoreAt_def, (hasDerivAt_binomPMFReal m k hp0 hp1).deriv,
    mul_div_cancel_left₀ _ (binomPMFReal_pos hk hp0 hp1).ne']

lemma integral_binomMeasure (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g : ℕ → ℝ) :
    ∫ k, g k ∂(binomMeasure m p hp0 hp1) =
      ∑ k ∈ Finset.Iic m, binomPMFReal m p k * g k := by
  rw [binomMeasure, integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [binomPMFReal, binomProb, smul_eq_mul]

/-- First raw moment of $\mathrm{Bin}(m, p)$: $\sum_{k=0}^m f_p(k) k = m p$. -/
theorem binomial_sum_first_moment (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ) = (m : ℝ) * p := by
  have hpoly : ∀ x : ℝ,
      (∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * x ^ k * (1 - p) ^ (m - k)) =
        (x + (1 - p)) ^ m := by
    intro x
    rw [← Nat.range_succ_eq_Iic, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hd1 : HasDerivAt
      (fun x ↦ ∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * x ^ k * (1 - p) ^ (m - k))
      (∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (m - k)) p := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_pow k p).const_mul (m.choose k : ℝ)).mul_const ((1 - p) ^ (m - k))
  have hd2 : HasDerivAt (fun x ↦ (x + (1 - p)) ^ m)
      ((m : ℝ) * (p + (1 - p)) ^ (m - 1) * 1) p :=
    ((hasDerivAt_id p).add_const (1 - p)).pow m
  have heq_deriv :
      (∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (m - k)) =
        (m : ℝ) * (p + (1 - p)) ^ (m - 1) * 1 :=
    (hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (hpoly x).symm)).unique hd2
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow, mul_one, mul_one] at heq_deriv
  calc ∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ)
      = (∑ k ∈ Finset.Iic m,
          (m.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (m - k)) * p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : (k : ℝ) * p ^ (k - 1) * p = (k : ℝ) * p ^ k := by
          cases k with
          | zero => simp
          | succ j => simp [pow_succ, mul_assoc]
        unfold binomPMFReal
        calc (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * (k : ℝ)
            = (m.choose k : ℝ) * ((k : ℝ) * p ^ k) * (1 - p) ^ (m - k) := by ring
          _ = (m.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1) * p) * (1 - p) ^ (m - k) := by rw [hpow]
          _ = (m.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (m - k) * p := by ring
    _ = (m : ℝ) * p := by rw [heq_deriv]

/-- Second raw moment of $\mathrm{Bin}(m, p)$:
$\sum_{k=0}^m f_p(k) k^2 = m p + m (m - 1) p^2$. -/
theorem binomial_sum_second_moment (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ) ^ 2 =
      (m : ℝ) * p + (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
  have hpoly : ∀ x : ℝ,
      (∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - p) ^ (m - k)) =
        (m : ℝ) * (x + (1 - p)) ^ (m - 1) := by
    intro x
    have hd1 : HasDerivAt
        (fun t ↦ ∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * t ^ k * (1 - p) ^ (m - k))
        (∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - p) ^ (m - k)) x := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact ((hasDerivAt_pow k x).const_mul (m.choose k : ℝ)).mul_const ((1 - p) ^ (m - k))
    have hd2 : HasDerivAt ((fun t ↦ t + (1 - p)) ^ m)
        ((m : ℝ) * (x + (1 - p)) ^ (m - 1) * 1) x :=
      ((hasDerivAt_id x).add_const (1 - p)).pow m
    rw [mul_one] at hd2
    have hfun : (fun t ↦ ∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * t ^ k * (1 - p) ^ (m - k)) =
        fun t ↦ (t + (1 - p)) ^ m := by
      ext t
      rw [← Nat.range_succ_eq_Iic, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact (hd1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (congrFun hfun t).symm)).unique hd2
  have hd_lhs : HasDerivAt
      (fun x ↦ ∑ k ∈ Finset.Iic m, (m.choose k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - p) ^ (m - k))
      (∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * p ^ (k - 2))) *
          (1 - p) ^ (m - k)) p := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_pow (k - 1) p).const_mul (k : ℝ)).const_mul (m.choose k : ℝ)).mul_const
      ((1 - p) ^ (m - k))
  have hd_rhs : HasDerivAt (fun x ↦ (m : ℝ) * (x + (1 - p)) ^ (m - 1))
      ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * (p + (1 - p)) ^ (m - 2) * 1)) p :=
    (((hasDerivAt_id p).add_const (1 - p)).pow (m - 1)).const_mul (m : ℝ)
  rw [mul_one] at hd_rhs
  have h_falling :
      (∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * p ^ (k - 2))) * (1 - p) ^ (m - k)) =
        (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (p + (1 - p)) ^ (m - 2)) :=
    (hd_lhs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (hpoly x).symm)).unique
      hd_rhs
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow, mul_one] at h_falling
  have h_ff_sum : ∑ k ∈ Finset.Iic m, binomPMFReal m p k * ((k : ℝ) * ((k : ℝ) - 1)) =
      (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
    have h_term : ∑ k ∈ Finset.Iic m, binomPMFReal m p k * ((k : ℝ) * ((k : ℝ) - 1)) =
        (∑ k ∈ Finset.Iic m,
          (m.choose k : ℝ) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * p ^ (k - 2))) *
            (1 - p) ^ (m - k)) * p ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp [binomPMFReal]
      | succ j =>
        cases j with
        | zero => simp [binomPMFReal]
        | succ r =>
          simp only [binomPMFReal, Nat.add_sub_cancel]
          push_cast
          have hpow : p ^ r * p ^ 2 = p ^ (r + 1 + 1) := by ring
          calc (m.choose (r + 1 + 1) : ℝ) * p ^ (r + 1 + 1) * (1 - p) ^ (m - (r + 1 + 1)) *
                ((r + 1 + 1 : ℝ) * (r + 1 + 1 - 1))
              = (m.choose (r + 1 + 1) : ℝ) * ((r + 1 + 1 : ℝ) * ((r + 1 : ℝ) * (p ^ r * p ^ 2))) *
                  (1 - p) ^ (m - (r + 1 + 1)) := by rw [hpow]; ring
            _ = (m.choose (r + 1 + 1) : ℝ) * ((r + 1 + 1 : ℝ) * ((r + 1 : ℝ) * p ^ r)) *
                  (1 - p) ^ (m - (r + 1 + 1)) * p ^ 2 := by ring
    rw [h_term, h_falling]
    cases m with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have h_decomp : ∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ) ^ 2 =
      (∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ)) +
        (∑ k ∈ Finset.Iic m, binomPMFReal m p k * ((k : ℝ) * ((k : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h_decomp, binomial_sum_first_moment, h_ff_sum]

lemma binomial_sum_one (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic m, binomPMFReal m p k = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  have h := add_pow p (1 - p) m
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow] at h
  calc ∑ k ∈ Finset.range (m + 1), binomPMFReal m p k
      = ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        unfold binomPMFReal
        ring
    _ = 1 := h.symm

/-- Expectation of $T = X / m$ under $\mathrm{Bin}(m, p)$ ($m \ge 1$) is $p$. -/
theorem binomial_meanEst_expectation {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ k, binomMeanEst m k ∂(binomMeasure m p hp0 hp1) = p := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_binomMeasure]
  have heq : ∑ k ∈ Finset.Iic m, binomPMFReal m p k * binomMeanEst m k =
      (∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ)) / (m : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [binomMeanEst, mul_div_assoc]
  rw [heq, binomial_sum_first_moment, mul_div_cancel_left₀ _ hm0]

/-- Variance of $T = X / m$ under $\mathrm{Bin}(m, p)$ ($m \ge 1$) is $p (1 - p) / m$. -/
theorem binomial_meanEst_variance {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Var[binomMeanEst m; binomMeasure m p hp0 hp1] = p * (1 - p) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : IsProbabilityMeasure (binomMeasure m p hp0 hp1) :=
    ProbabilityTheory.isProbabilityMeasure_binomial
  have hmem : MemLp (binomMeanEst m) 2 (binomMeasure m p hp0 hp1) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_binomial _)
  rw [variance_eq_sub hmem, binomial_meanEst_expectation hm hp0 hp1, integral_binomMeasure]
  have h2 : ∑ k ∈ Finset.Iic m, binomPMFReal m p k * (binomMeanEst m ^ 2) k =
      (∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [binomMeanEst, Pi.pow_apply, div_pow, mul_div_assoc]
  rw [h2, binomial_sum_second_moment]
  field_simp [hm0]
  ring

/-- Expectation of the Binomial score $U_p$ is $0$. -/
theorem binomial_score_expectation (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ k, binomScore m p k ∂(binomMeasure m p hp0 hp1) = 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [integral_binomMeasure]
  have heq : ∑ k ∈ Finset.Iic m, binomPMFReal m p k * binomScore m p k =
      ((∑ k ∈ Finset.Iic m, binomPMFReal m p k * (k : ℝ)) -
        (m : ℝ) * p * (∑ k ∈ Finset.Iic m, binomPMFReal m p k)) / (p * (1 - p)) := by
    rw [sub_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold binomScore
    ring
  rw [heq, binomial_sum_first_moment, binomial_sum_one]
  ring

/-- Fisher information of $\mathrm{Bin}(m, p)$ is $I(p) = E_p[U_p^2] = \frac{m}{p(1 - p)}$. -/
theorem binomial_fisherInfo {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ k, (binomScore m p k) ^ 2 ∂(binomMeasure m p hp0 hp1)) = (m : ℝ) / (p * (1 - p)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h_pt : ∀ k : ℕ, binomScore m p k = ((m : ℝ) / (p * (1 - p))) * (binomMeanEst m k - p) := by
    intro k
    unfold binomScore binomMeanEst
    field_simp [hm0, hp0.ne', h1p.ne']
  have : IsProbabilityMeasure (binomMeasure m p hp0 hp1) :=
    ProbabilityTheory.isProbabilityMeasure_binomial
  have hmem : MemLp (binomMeanEst m) 2 (binomMeasure m p hp0 hp1) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_binomial _)
  have hvar : ∫ k, (binomMeanEst m k - p) ^ 2 ∂(binomMeasure m p hp0 hp1) =
      p * (1 - p) / (m : ℝ) := by
    have hv := variance_eq_integral hmem.aemeasurable
    rw [binomial_meanEst_expectation hm hp0 hp1] at hv
    linarith [binomial_meanEst_variance hm hp0 hp1]
  have hfun : (fun k ↦ (binomScore m p k) ^ 2) =
      fun k ↦ ((m : ℝ) / (p * (1 - p))) ^ 2 * (binomMeanEst m k - p) ^ 2 := by
    ext k
    rw [h_pt k]
    ring
  rw [hfun, integral_const_mul, hvar]
  field_simp [hm0, hp0.ne', h1p.ne']

/-- Derivative of the clipped estimator's bias $b_\varepsilon(p)$ with respect to $p \in (0, 1)$,
yielding $E_p[A_{p,\varepsilon} U_p] = 1 + b_\varepsilon'(p)$. -/
theorem hasDerivAt_clippedBinomBias (m : ℕ) (eps : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (clippedBinomBias m eps)
      ((∑ k ∈ Finset.Iic m, binomPMFReal m p k * binomScore m p k * clippedBinomEst m eps k) - 1)
      p := by
  have hsum : HasDerivAt
      (fun ϑ ↦ ∑ k ∈ Finset.Iic m, binomPMFReal m ϑ k * clippedBinomEst m eps k)
      (∑ k ∈ Finset.Iic m, binomPMFReal m p k * binomScore m p k * clippedBinomEst m eps k) p := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hasDerivAt_binomPMFReal m k hp0 hp1).mul_const (clippedBinomEst m eps k)
  exact hsum.sub (hasDerivAt_id p)

theorem binomial_clipped_err_mul_score (m : ℕ) (eps : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ k, estError (clippedBinomEst m eps) p k * binomScore m p k ∂(binomMeasure m p hp0 hp1) =
      1 + deriv (clippedBinomBias m eps) p := by
  have hd := (hasDerivAt_clippedBinomBias m eps hp0 hp1).deriv
  rw [integral_binomMeasure]
  have h_expand : ∑ k ∈ Finset.Iic m,
      binomPMFReal m p k * (estError (clippedBinomEst m eps) p k * binomScore m p k) =
      (∑ k ∈ Finset.Iic m, binomPMFReal m p k * binomScore m p k * clippedBinomEst m eps k) -
        p * (∑ k ∈ Finset.Iic m, binomPMFReal m p k * binomScore m p k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [estError_apply]
    ring
  have hU0 := binomial_score_expectation m hp0 hp1
  rw [integral_binomMeasure] at hU0
  rw [h_expand, hU0, mul_zero, sub_zero, hd]
  ring

end BinomialCalculusAndMoments

section ClippedBinomialFourDimBound

private lemma fin2_symm_quad (v w : Fin 2 → ℝ) (s a b d : ℝ) :
    v ⬝ᵥ (s • Matrix.of fun r c : Fin 2 ↦
      if r = c then (if r = 0 then a else d) else b) *ᵥ w =
      s * (v 0 * (a * w 0 + b * w 1) + v 1 * (b * w 0 + d * w 1)) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
  ring

/-- **Equation (18)**: for $X \sim \mathrm{Bin}(m, p)$ ($m \ge 1$, $0 < p < 1$),
clipped estimator $T_\varepsilon(X) = \min\{1 - \varepsilon, \max\{\varepsilon, X / m\}\}$,
Fisher information $I = \frac{m}{p(1 - p)}$, $v = \mathrm{Var}_p(T^2)$,
$C_\varepsilon = \mathrm{Cov}_p(A_{p,\varepsilon}, T^2)$, $D = \mathrm{Cov}_p(U_p, T^2)$, and
$B = 1 + b_\varepsilon'(p)$, whenever $I v > D^2$,
$$E_p[A_{p,\varepsilon}^2] \ge \mathrm{LB}_{\mathrm{Walker}} +
\frac{(I C_\varepsilon - B D)^2}{I^2 v - I D^2}.$$ -/
theorem binomial_clipped_four_dim_bound {m : ℕ} (hm : 1 ≤ m) {p eps : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (h_nondeg :
      let P_p := binomMeasure m p hp0 hp1
      let fisherI := (m : ℝ) / (p * (1 - p))
      let v := Var[fun k ↦ (binomMeanEst m k) ^ 2; P_p]
      let D := cov[binomScore m p, fun k ↦ (binomMeanEst m k) ^ 2; P_p]
      0 < fisherI * v - D ^ 2) :
    let P_p := binomMeasure m p hp0 hp1
    let P : ℝ → Measure ℕ := fun _ ↦ P_p
    let fisherI := (m : ℝ) / (p * (1 - p))
    let v := Var[fun k ↦ (binomMeanEst m k) ^ 2; P_p]
    let C_eps := cov[estError (clippedBinomEst m eps) p, fun k ↦ (binomMeanEst m k) ^ 2; P_p]
    let D := cov[binomScore m p, fun k ↦ (binomMeanEst m k) ^ 2; P_p]
    let B := 1 + deriv (clippedBinomBias m eps) p
    walkerLowerBound (clippedBinomBias m eps p) (deriv (clippedBinomBias m eps) p) fisherI +
      (fisherI * C_eps - B * D) ^ 2 / (fisherI ^ 2 * v - fisherI * D ^ 2) ≤
      estMSE P (clippedBinomEst m eps) p := by
  intro P_p P fisherI v C_eps D B
  have : IsProbabilityMeasure P_p := ProbabilityTheory.isProbabilityMeasure_binomial
  have h_mem : ∀ g : ℕ → ℝ, MemLp g 2 P_p := fun g ↦
    (memLp_two_iff_integrable_sq (measurable_of_countable g).aestronglyMeasurable).mpr
      (integrable_binomial _)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hI_pos : 0 < fisherI := by positivity
  have hv_pos : 0 < v := by
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    nlinarith
  let A_fn := estError (clippedBinomEst m eps) p
  let T2_fn : ℕ → ℝ := fun k ↦ (binomMeanEst m k) ^ 2
  let H : Fin 2 → ℕ → ℝ := ![fun _ ↦ (1 : ℝ), T2_fn]
  have hbias_eq : estBias P (clippedBinomEst m eps) p = clippedBinomBias m eps p := by
    rw [estBias_def, integral_binomMeasure, clippedBinomBias]
    have hsub : ∀ k, binomPMFReal m p k * estError (clippedBinomEst m eps) p k =
        binomPMFReal m p k * clippedBinomEst m eps k - binomPMFReal m p k * p := fun k ↦ by
      simp only [estError_apply]; ring
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, binomial_sum_one, one_mul]
  let b := clippedBinomBias m eps p
  let μ2 := ∫ k, T2_fn k ∂P_p
  let μ4 := ∫ k, T2_fn k ^ 2 ∂P_p
  have hv_eq : μ4 - μ2 ^ 2 = v := by
    have hv := variance_eq_sub (h_mem T2_fn)
    dsimp [v, μ4, μ2, T2_fn] at hv ⊢
    linarith
  have hC_eq : (∫ k, A_fn k * T2_fn k ∂P_p) = C_eps + b * μ2 := by
    have hc := covariance_eq_sub (h_mem A_fn) (h_mem T2_fn)
    have hb_int : (∫ k, A_fn k ∂P_p) = b := hbias_eq
    dsimp [C_eps, A_fn, T2_fn, μ2, P] at hc hb_int ⊢
    rw [hb_int] at hc
    linarith
  have hU0 : (∫ k, binomScore m p k ∂P_p) = 0 := binomial_score_expectation m hp0 hp1
  have hD_eq : (∫ k, binomScore m p k * T2_fn k ∂P_p) = D := by
    have hd := covariance_eq_sub (h_mem (binomScore m p)) (h_mem T2_fn)
    rw [hU0, zero_mul, sub_zero] at hd
    exact hd.symm
  have hI_eq : fisherInfoFromScore P (binomScore m) p = fisherI :=
    binomial_fisherInfo hm hp0 hp1
  have hM00 : auxGramMatrix P H p 0 0 = 1 := by
    simp [auxGramMatrix_apply, H, probReal_univ]
  have hM01 : auxGramMatrix P H p 0 1 = μ2 := by
    simp [auxGramMatrix_apply, H, μ2]; rfl
  have hM10 : auxGramMatrix P H p 1 0 = μ2 := by
    simp [auxGramMatrix_apply, H, μ2]; rfl
  have hM11 : auxGramMatrix P H p 1 1 = μ4 := by
    simp [auxGramMatrix_apply, H, μ4, sq]; rfl
  have hM_inv : (auxGramMatrix P H p)⁻¹ =
      v⁻¹ • Matrix.of fun r s : Fin 2 ↦
        if r = s then (if r = 0 then μ4 else 1) else -μ2 := by
    have hmul : (auxGramMatrix P H p) *
        (v⁻¹ • Matrix.of fun r s : Fin 2 ↦
          if r = s then (if r = 0 then μ4 else 1) else -μ2) = 1 := by
      ext r s
      rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases r <;> fin_cases s <;>
        simp only [Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one,
          one_ne_zero, smul_eq_mul, hM00, hM01, hM10, hM11]
      · have : v⁻¹ * (1 * μ4 + μ2 * -μ2) = v⁻¹ * (μ4 - μ2 ^ 2) := by ring
        rw [this, hv_eq, inv_mul_cancel₀ hv_pos.ne']
      · ring
      · ring
      · have : v⁻¹ * (μ2 * -μ2 + μ4 * 1) = v⁻¹ * (μ4 - μ2 ^ 2) := by ring
        rw [this, hv_eq, inv_mul_cancel₀ hv_pos.ne']
    exact Matrix.inv_eq_right_inv hmul
  have hM_posDef : (auxGramMatrix P H p).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext r s
      fin_cases r <;> fin_cases s <;>
        simp [auxGramMatrix_apply, H, mul_comm]
    · simp only [star_trivial]
      have h_quad : x ⬝ᵥ (auxGramMatrix P H p) *ᵥ x =
          ∫ k, (x 0 * H 0 k + x 1 * H 1 k) ^ 2 ∂P_p := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, auxGramMatrix_apply]
        have h_expand : ∀ k, (x 0 * H 0 k + x 1 * H 1 k) ^ 2 =
            x 0 * (H 0 k * H 0 k * x 0 + H 0 k * H 1 k * x 1) +
              x 1 * (H 1 k * H 0 k * x 0 + H 1 k * H 1 k * x 1) := fun k ↦ by ring
        simp_rw [h_expand]
        rw [integral_add ((integrable_binomial _).const_mul _)
            ((integrable_binomial _).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_add ((integrable_binomial _).mul_const _) ((integrable_binomial _).mul_const _),
          integral_add ((integrable_binomial _).mul_const _) ((integrable_binomial _).mul_const _),
          integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
      rw [h_quad]
      have h_nn : 0 ≤ ∫ k, (x 0 * H 0 k + x 1 * H 1 k) ^ 2 ∂P_p :=
        integral_nonneg fun k ↦ sq_nonneg _
      refine lt_of_le_of_ne' h_nn fun hzero ↦ hx ?_
      have hae0 : (fun k ↦ (x 0 * H 0 k + x 1 * H 1 k) ^ 2) =ᵐ[P_p] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun k ↦ sq_nonneg _) (integrable_binomial _)).mp hzero
      have hk0 : (x 0 * H 0 0 + x 1 * H 1 0) ^ 2 = 0 := by
        have hmem0 : P_p {0} ≠ 0 := by
          dsimp only [P_p]
          rw [binomMeasure, binomial_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          simpa [binomPMFReal, binomProb] using binomPMFReal_pos (Nat.zero_le m) hp0 hp1
        by_contra hne
        have hsub : ({0} : Set ℕ) ⊆ {k | (x 0 * H 0 k + x 1 * H 1 k) ^ 2 ≠ 0} := by
          intro k hk
          rw [Set.mem_singleton_iff] at hk
          subst hk
          exact hne
        exact hmem0 (measure_mono_null hsub hae0)
      have hk1 : (x 0 * H 0 1 + x 1 * H 1 1) ^ 2 = 0 := by
        have hmem1 : P_p {1} ≠ 0 := by
          dsimp only [P_p]
          rw [binomMeasure, binomial_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          simpa [binomPMFReal, binomProb] using binomPMFReal_pos hm hp0 hp1
        by_contra hne
        have hsub : ({1} : Set ℕ) ⊆ {k | (x 0 * H 0 k + x 1 * H 1 k) ^ 2 ≠ 0} := by
          intro k hk
          rw [Set.mem_singleton_iff] at hk
          subst hk
          exact hne
        exact hmem1 (measure_mono_null hsub hae0)
      have hlin0 : x 0 + x 1 * 0 = 0 := by
        have h0 := sq_eq_zero_iff.mp hk0
        simpa [H, T2_fn, binomMeanEst] using h0
      have hlin1 : x 0 + x 1 * ((1 : ℝ) / (m : ℝ)) ^ 2 = 0 := by
        have h1 := sq_eq_zero_iff.mp hk1
        simpa [H, T2_fn, binomMeanEst] using h1
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by
        have hm2_ne : (((1 : ℝ) / (m : ℝ)) ^ 2) ≠ 0 := by positivity
        rw [hx0, zero_add, mul_eq_zero] at hlin1
        exact hlin1.resolve_right hm2_ne
      ext r
      fin_cases r <;> simp [hx0, hx1]
  have ha0 : auxCrossErr P (clippedBinomEst m eps) H p 0 = b := by
    have : auxCrossErr P (clippedBinomEst m eps) H p 0 = estBias P (clippedBinomEst m eps) p := by
      simp [auxCrossErr_apply, estBias_def, H]
    rw [this, hbias_eq]
  have ha1 : auxCrossErr P (clippedBinomEst m eps) H p 1 = C_eps + b * μ2 := by
    have : auxCrossErr P (clippedBinomEst m eps) H p 1 = ∫ k, A_fn k * T2_fn k ∂P_p := by
      simp [auxCrossErr_apply, H, A_fn, P]
    rw [this, hC_eq]
  have hu0 : auxCrossScore P (binomScore m) H p 0 = 0 := by
    have : auxCrossScore P (binomScore m) H p 0 = ∫ k, binomScore m p k ∂P_p := by
      simp [auxCrossScore_apply, H, P]
    rw [this, hU0]
  have hu1 : auxCrossScore P (binomScore m) H p 1 = D := by
    have : auxCrossScore P (binomScore m) H p 1 = ∫ k, binomScore m p k * T2_fn k ∂P_p := by
      simp [auxCrossScore_apply, H, P]
    rw [this, hD_eq]
  have haM_inv_a :
      auxCrossErr P (clippedBinomEst m eps) H p ⬝ᵥ
        (auxGramMatrix P H p)⁻¹ *ᵥ auxCrossErr P (clippedBinomEst m eps) H p =
        b ^ 2 + C_eps ^ 2 / v := by
    rw [hM_inv, fin2_symm_quad, ha0, ha1]
    have hμ4 : μ4 = v + μ2 ^ 2 := by linarith [hv_eq]
    rw [hμ4]
    field_simp [hv_pos.ne']
    ring
  have haM_inv_u :
      auxCrossErr P (clippedBinomEst m eps) H p ⬝ᵥ
        (auxGramMatrix P H p)⁻¹ *ᵥ auxCrossScore P (binomScore m) H p =
        C_eps * D / v := by
    rw [hM_inv, fin2_symm_quad, ha0, ha1, hu0, hu1]
    field_simp [hv_pos.ne']
    ring
  have huM_inv_u :
      auxCrossScore P (binomScore m) H p ⬝ᵥ
        (auxGramMatrix P H p)⁻¹ *ᵥ auxCrossScore P (binomScore m) H p =
        D ^ 2 / v := by
    rw [hM_inv, fin2_symm_quad, hu0, hu1]
    field_simp [hv_pos.ne']
    ring
  have h_schur : 0 < fisherInfoFromScore P (binomScore m) p -
      auxCrossScore P (binomScore m) H p ⬝ᵥ
        (auxGramMatrix P H p)⁻¹ *ᵥ auxCrossScore P (binomScore m) H p := by
    rw [hI_eq, huM_inv_u]
    have heq : fisherI - D ^ 2 / v = (fisherI * v - D ^ 2) / v := by
      field_simp [hv_pos.ne']
    rw [heq]
    exact div_pos h_nondeg hv_pos
  have h14 := generalized_aux_cramer_rao_bound
    (h_mem _) (h_mem _) (fun r ↦ h_mem _) hM_posDef
    (binomial_clipped_err_mul_score m eps hp0 hp1) h_schur
  rw [generalCRLowerBound_def, haM_inv_a, haM_inv_u, huM_inv_u, hI_eq] at h14
  rw [walkerLowerBound_def]
  have h_id : b ^ 2 + C_eps ^ 2 / v + (B - C_eps * D / v) ^ 2 / (fisherI - D ^ 2 / v) =
      b ^ 2 + B ^ 2 / fisherI +
        (fisherI * C_eps - B * D) ^ 2 / (fisherI ^ 2 * v - fisherI * D ^ 2) := by
    set Δ := fisherI * v - D ^ 2
    have hΔ : Δ ≠ 0 := by
      dsimp only [Δ, fisherI, v, D, P_p] at h_nondeg ⊢
      exact h_nondeg.ne'
    have hden1 : fisherI - D ^ 2 / v = Δ / v := by
      rw [sub_div, mul_div_cancel_right₀ _ hv_pos.ne']
    have hden2 : fisherI ^ 2 * v - fisherI * D ^ 2 = fisherI * Δ := by
      dsimp only [Δ]; ring
    have hnum1 : B - C_eps * D / v = (v * B - C_eps * D) / v := by
      rw [sub_div, mul_div_cancel_left₀ _ hv_pos.ne']
    have hterm1 : (B - C_eps * D / v) ^ 2 / (fisherI - D ^ 2 / v) =
        (v * B - C_eps * D) ^ 2 / (v * Δ) := by
      rw [hnum1, hden1, div_pow, div_div, sq v, mul_assoc v v, mul_div_cancel₀ _ hv_pos.ne']
    have hC_frac : C_eps ^ 2 / v = C_eps ^ 2 * Δ / (v * Δ) :=
      (mul_div_mul_right (C_eps ^ 2) v hΔ).symm
    have hB_frac : B ^ 2 / fisherI = B ^ 2 * Δ / (fisherI * Δ) :=
      (mul_div_mul_right (B ^ 2) fisherI hΔ).symm
    have hlhs_num : C_eps ^ 2 * Δ + (v * B - C_eps * D) ^ 2 =
        v * (fisherI * C_eps ^ 2 - 2 * B * C_eps * D + v * B ^ 2) := by
      dsimp only [Δ]; ring
    have hrhs_num : B ^ 2 * Δ + (fisherI * C_eps - B * D) ^ 2 =
        fisherI * (fisherI * C_eps ^ 2 - 2 * B * C_eps * D + v * B ^ 2) := by
      dsimp only [Δ]; ring
    rw [hterm1, hden2, add_assoc (b ^ 2), hC_frac, ← add_div, hlhs_num,
      mul_div_mul_left _ _ hv_pos.ne', add_assoc (b ^ 2), hB_frac, ← add_div, hrhs_num,
      mul_div_mul_left _ _ hI_pos.ne']
  dsimp [B, b] at h_id h14 ⊢
  linarith

/-- **Non-degeneracy for $m \ge 2$** (`Sesca_Gram_CR.tex`, line 418): when $m \ge 2$ and
$0 < p < 1$, $T^2 = (X / m)^2$ is a non-degenerate quadratic polynomial in $X$ and therefore not
an affine function of the linear score $U_p$; consequently $I v > D^2$ (and $v > 0$), so
Equation (18) strictly improves over Walker's lower bound whenever $I C_\varepsilon \ne B D$. -/
theorem binomial_sq_nondegenerate_of_two_le {m : ℕ} (hm : 2 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    let P_p := binomMeasure m p hp0 hp1
    let fisherI := (m : ℝ) / (p * (1 - p))
    let v := Var[fun k ↦ (binomMeanEst m k) ^ 2; P_p]
    let D := cov[binomScore m p, fun k ↦ (binomMeanEst m k) ^ 2; P_p]
    0 < fisherI * v - D ^ 2 ∧ 0 < v := by
  intro P_p fisherI v D
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hI_pos : 0 < fisherI := by positivity
  have : IsProbabilityMeasure P_p := ProbabilityTheory.isProbabilityMeasure_binomial
  have h_mem : ∀ g : ℕ → ℝ, MemLp g 2 P_p := fun g ↦
    (memLp_two_iff_integrable_sq (measurable_of_countable g).aestronglyMeasurable).mpr
      (integrable_binomial _)
  let T2 : ℕ → ℝ := fun k ↦ (binomMeanEst m k) ^ 2
  let μ2 := ∫ k, T2 k ∂P_p
  let W : ℕ → ℝ := fun k ↦ (T2 k - μ2) - (D / fisherI) * binomScore m p k
  have hW_sq : ∫ k, (W k) ^ 2 ∂P_p = (fisherI * v - D ^ 2) / fisherI := by
    have h_expand : ∀ k, (W k) ^ 2 =
        (T2 k - μ2) ^ 2 - 2 * (D / fisherI) * ((T2 k - μ2) * binomScore m p k) +
          (D / fisherI) ^ 2 * (binomScore m p k) ^ 2 := fun k ↦ by dsimp [W]; ring
    simp_rw [h_expand]
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul]
    · have hv_int : ∫ k, (T2 k - μ2) ^ 2 ∂P_p = v := by
        have hv := variance_eq_integral (h_mem T2).aemeasurable
        dsimp [v, μ2, T2] at hv ⊢
        linarith
      have hcov_int : ∫ k, (T2 k - μ2) * binomScore m p k ∂P_p = D := by
        have hc : cov[binomScore m p, T2; P_p] =
            ∫ k, (binomScore m p k - ∫ j, binomScore m p j ∂P_p) * (T2 k - μ2) ∂P_p := rfl
        rw [binomial_score_expectation m hp0 hp1] at hc
        dsimp [D, μ2, T2] at hc ⊢
        have hcomm : (fun k ↦ (T2 k - ∫ j, T2 j ∂P_p) * binomScore m p k) =
            fun k ↦ (binomScore m p k - 0) * (T2 k - ∫ j, T2 j ∂P_p) := by
          ext k; ring
        rw [hcomm, ← hc]
      have hI_int : ∫ k, (binomScore m p k) ^ 2 ∂P_p = fisherI :=
        binomial_fisherInfo hm1 hp0 hp1
      rw [hv_int, hcov_int, hI_int]
      field_simp [hI_pos.ne']
      ring
    · exact integrable_binomial _
    · exact (integrable_binomial _).const_mul _
    · exact (integrable_binomial _).sub ((integrable_binomial _).const_mul _)
    · exact (integrable_binomial _).const_mul _
  have hW_pos : 0 < ∫ k, (W k) ^ 2 ∂P_p := by
    rw [integral_binomMeasure]
    have h_not_all_zero : ¬ (W 0 = 0 ∧ W 1 = 0 ∧ W 2 = 0) := by
      rintro ⟨hW0, hW1, hW2⟩
      have h0 : W 0 = 0 := hW0
      have h1 : W 1 = 0 := hW1
      have h2 : W 2 = 0 := hW2
      simp only [W, T2, binomMeanEst, binomScore, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        at h0 h1 h2
      have hdiff2 : W 2 - 2 * W 1 + W 0 = 0 := by linarith
      simp only [W, T2, binomMeanEst, binomScore, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        at hdiff2
      ring_nf at hdiff2
      have h2m_pos : 0 < (m : ℝ)⁻¹ ^ 2 * 2 := by positivity
      linarith
    have h_nn : ∀ k ∈ Finset.Iic m, 0 ≤ binomPMFReal m p k * (W k) ^ 2 := fun k _ ↦
      mul_nonneg (by unfold binomPMFReal; positivity) (sq_nonneg _)
    by_cases h0 : W 0 ≠ 0
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum h_nn (Finset.mem_Iic.mpr (Nat.zero_le m)))
      exact mul_pos (binomPMFReal_pos (Nat.zero_le m) hp0 hp1) (sq_pos_of_ne_zero h0)
    by_cases h1 : W 1 ≠ 0
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum h_nn (Finset.mem_Iic.mpr hm1))
      exact mul_pos (binomPMFReal_pos hm1 hp0 hp1) (sq_pos_of_ne_zero h1)
    by_cases h2 : W 2 ≠ 0
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum h_nn (Finset.mem_Iic.mpr hm))
      exact mul_pos (binomPMFReal_pos hm hp0 hp1) (sq_pos_of_ne_zero h2)
    push Not at h0 h1 h2
    exact False.elim (h_not_all_zero ⟨h0, h1, h2⟩)
  have hIvD : 0 < fisherI * v - D ^ 2 := by
    rw [hW_sq, div_pos_iff_of_pos_right hI_pos] at hW_pos
    exact hW_pos
  have hv_pos : 0 < v := by
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    nlinarith
  exact ⟨hIvD, hv_pos⟩

/-- **Degeneracy for $H = (1, T)^T$** (`Sesca_Gram_CR.tex`, line 418): because $T$ is an affine
function of the Binomial score $U_p = \frac{m}{p(1 - p)} (T - p)$, choosing $H = (1, T)^T$ yields
$I \cdot \mathrm{Var}_p(T) = (\mathrm{Cov}_p(U_p, T))^2$. -/
theorem binomial_linear_degenerate {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P_p := binomMeasure m p hp0 hp1
    let fisherI := (m : ℝ) / (p * (1 - p))
    let vT := Var[binomMeanEst m; P_p]
    let DT := cov[binomScore m p, binomMeanEst m; P_p]
    fisherI * vT = DT ^ 2 := by
  intro P_p fisherI vT DT
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have : IsProbabilityMeasure P_p := ProbabilityTheory.isProbabilityMeasure_binomial
  have h_mem : MemLp (binomMeanEst m) 2 P_p :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_binomial _)
  have h_score_fn : binomScore m p = fun k ↦ fisherI * binomMeanEst m k + (-fisherI * p) := by
    ext k
    unfold binomScore binomMeanEst
    dsimp [fisherI]
    field_simp [hm0, hp0.ne', h1p.ne']
    ring
  have hDT : DT = fisherI * vT := by
    have hc : DT =
        cov[fun k ↦ fisherI * binomMeanEst m k + (-fisherI * p), binomMeanEst m; P_p] := by
      rw [← h_score_fn]
    dsimp only [P_p, binomMeasure] at hc ⊢
    rw [hc, covariance_add_const_left (integrable_binomial _)]
    have hsmul : (fun k ↦ fisherI * binomMeanEst m k) = fisherI • binomMeanEst m := rfl
    rw [hsmul, covariance_smul_left]
    exact congrArg (fisherI * ·) (covariance_self h_mem.aemeasurable)
  have hvT : vT = p * (1 - p) / (m : ℝ) := binomial_meanEst_variance hm hp0 hp1
  rw [hDT, hvT]
  dsimp [fisherI]
  field_simp [hm0, hp0.ne', h1p.ne']

end ClippedBinomialFourDimBound

end Papers.arxiv_2606_21636
