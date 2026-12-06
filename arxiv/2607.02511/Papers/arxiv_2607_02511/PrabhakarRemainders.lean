module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02511.PrabhakarQuotients
public import Papers.arxiv_2607_02511.Truncation
import PaperLib.Analysis.SpecialFunctions.Polygamma

/-!
# Fox–Wright Coefficient Log-Concavity and Prabhakar Remainder Turán Inequalities

This module formalizes the second half of Subsection 3.3 of
`arXiv:2607.02511` in Lean with standard axioms: log-concavity of Fox–Wright coefficients and
Turán inequalities for four-parameter Prabhakar
remainders $R_n(z)$ together with sharpness of $\gamma \ge 1$ at $q = 1$.

## Main declarations

* `Papers.arxiv_2607_02511.foxWrightCoeff`,
  `Papers.arxiv_2607_02511.foxWrightCoeff_logConcave`: Fox–Wright coefficient log-concavity
  (Lemma 3.4).
* `Papers.arxiv_2607_02511.prabhakarFourRemainder`,
  `Papers.arxiv_2607_02511.prabhakarFourRemainder_turan`,
  `Papers.arxiv_2607_02511.prabhakarFourRemainder_sharp_of_q_eq_one`: remainder Turán
  inequalities and sharpness of $\gamma \ge 1$ at $q = 1$ (Theorem 3.5).

## Source correspondence

* Subsection 3.3: Lemma 3.4 (`foxWrightCoeff_logConcave`) and Theorem 3.5
  (`prabhakarFourRemainder_turan`, `prabhakarFourRemainder_sharp_of_q_eq_one`).

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Log-Concavity of Fox–Wright Coefficients -/

/-- One-numerator, one-denominator Fox–Wright series coefficient
$u_k = \frac{\Gamma(a + A k)}{k!\,\Gamma(b + B k)}$ for $k \in \mathbb{N}$. -/
@[nolint defsWithUnderscore]
noncomputable def foxWrightCoeff (a A b B : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (a + A * k) / ((k.factorial : ℝ) * Real.Gamma (b + B * k))

/-- Unfolding identity for `foxWrightCoeff`. -/
theorem foxWrightCoeff_def (a A b B : ℝ) (k : ℕ) :
    foxWrightCoeff a A b B k =
      Real.Gamma (a + A * k) / ((k.factorial : ℝ) * Real.Gamma (b + B * k)) := by
  unfold foxWrightCoeff; rfl

/-- Evaluation simp lemma for `foxWrightCoeff`. -/
@[simp, grind =]
theorem foxWrightCoeff_apply (a A b B : ℝ) (k : ℕ) :
    foxWrightCoeff a A b B k =
      Real.Gamma (a + A * k) / ((k.factorial : ℝ) * Real.Gamma (b + B * k)) :=
  foxWrightCoeff_def a A b B k

/-- Strict positivity of `foxWrightCoeff` for $a, b > 0$ and $A, B \ge 0$. -/
theorem foxWrightCoeff_pos {a A b B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (k : ℕ) : 0 < foxWrightCoeff a A b B k := by
  rw [foxWrightCoeff_apply]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos (by positivity)))

private noncomputable def logGammaSecondDiff (c s : ℝ) (k : ℕ) : ℝ :=
  Real.log (Real.Gamma (c + s * ((k + 2 : ℕ) : ℝ))) +
    Real.log (Real.Gamma (c + s * (k : ℝ))) -
    2 * Real.log (Real.Gamma (c + s * ((k + 1 : ℕ) : ℝ)))

private lemma continuousOn_digamma_Ioi : ContinuousOn Real.digamma (Set.Ioi 0) := by
  simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn

private lemma intervalIntegrable_mul_digamma {a₀ h : ℝ} (ha₀ : 0 < a₀) (hh : 0 ≤ h) :
    IntervalIntegrable (fun u : ℝ ↦ h * Real.digamma (a₀ + u * h)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_const.mul (continuousOn_digamma_Ioi.comp (by fun_prop) fun u hu ↦ by
    change 0 < a₀ + u * h; nlinarith [hu.1])

private lemma intervalIntegrable_mul_polygamma_one {a₀ h : ℝ} (ha₀ : 0 < a₀) (hh : 0 ≤ h) :
    IntervalIntegrable (fun v : ℝ ↦ h * Real.polygamma 1 (a₀ + v * h)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_const.mul ((Real.contDiffOn_polygamma_Ioi 1).continuousOn.comp (by fun_prop)
    fun v hv ↦ by change 0 < a₀ + v * h; nlinarith [hv.1])

private lemma log_Gamma_add_sub_eq_integral {a₀ h : ℝ} (ha₀ : 0 < a₀) (hh : 0 ≤ h) :
    Real.log (Real.Gamma (a₀ + h)) - Real.log (Real.Gamma a₀) =
      ∫ u in (0 : ℝ)..1, h * Real.digamma (a₀ + u * h) := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (a₀ + t * h)))
        (h * Real.digamma (a₀ + u * h)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hpos : 0 < a₀ + u * h := by nlinarith [hu.1]
    have h1 := (Real.hasDerivAt_log_Gamma fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp u (((hasDerivAt_id' u).mul_const h).const_add a₀)
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_mul_digamma ha₀ hh)]
  simp

private lemma digamma_add_sub_eq_integral {a₀ h : ℝ} (ha₀ : 0 < a₀) (hh : 0 ≤ h) :
    Real.digamma (a₀ + h) - Real.digamma a₀ =
      ∫ v in (0 : ℝ)..1, h * Real.polygamma 1 (a₀ + v * h) := by
  have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.digamma (a₀ + t * h))
        (h * Real.polygamma 1 (a₀ + v * h)) v := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hpos : 0 < a₀ + v * h := by nlinarith [hv.1]
    have hdig_diff : HasDerivAt Real.digamma (Real.polygamma 1 (a₀ + v * h)) (a₀ + v * h) := by
      have hd0 : DifferentiableAt ℝ Real.digamma (a₀ + v * h) := by
        have h0 := ((Real.contDiffOn_polygamma_Ioi 0).differentiableOn (by simp) (a₀ + v * h)
          hpos).differentiableAt (isOpen_Ioi.mem_nhds hpos)
        simpa [funext Real.polygamma_zero] using h0
      rw [Real.polygamma_one]
      exact hd0.hasDerivAt
    exact (hdig_diff.comp v (((hasDerivAt_id' v).mul_const h).const_add a₀)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_mul_polygamma_one ha₀ hh)]
  simp

private lemma logGammaSecondDiff_eq_double_integral {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (k : ℕ) :
    logGammaSecondDiff c s k =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, s ^ 2 * Real.polygamma 1 (c + s * (k + u + v)) := by
  have h1 : Real.log (Real.Gamma (c + s * ((k + 2 : ℕ) : ℝ))) -
      Real.log (Real.Gamma (c + s * ((k + 1 : ℕ) : ℝ))) =
      ∫ u in (0 : ℝ)..1, s * Real.digamma (c + s * ((k + 1 : ℕ) : ℝ) + u * s) := by
    rw [show c + s * ((k + 2 : ℕ) : ℝ) = c + s * ((k + 1 : ℕ) : ℝ) + s by push_cast; ring]
    exact log_Gamma_add_sub_eq_integral (by positivity) hs
  have h2 : Real.log (Real.Gamma (c + s * ((k + 1 : ℕ) : ℝ))) -
      Real.log (Real.Gamma (c + s * (k : ℝ))) =
      ∫ u in (0 : ℝ)..1, s * Real.digamma (c + s * (k : ℝ) + u * s) := by
    rw [show c + s * ((k + 1 : ℕ) : ℝ) = c + s * (k : ℝ) + s by push_cast; ring]
    exact log_Gamma_add_sub_eq_integral (by positivity) hs
  have hdiff_int : logGammaSecondDiff c s k =
      ∫ u in (0 : ℝ)..1,
        (s * Real.digamma (c + s * ((k + 1 : ℕ) : ℝ) + u * s) -
          s * Real.digamma (c + s * (k : ℝ) + u * s)) := by
    have hsub_eq : logGammaSecondDiff c s k =
        (Real.log (Real.Gamma (c + s * ((k + 2 : ℕ) : ℝ))) -
          Real.log (Real.Gamma (c + s * ((k + 1 : ℕ) : ℝ)))) -
        (Real.log (Real.Gamma (c + s * ((k + 1 : ℕ) : ℝ))) -
          Real.log (Real.Gamma (c + s * (k : ℝ)))) := by
      dsimp only [logGammaSecondDiff]; ring
    rw [hsub_eq, h1, h2, ← intervalIntegral.integral_sub
      (intervalIntegrable_mul_digamma (by positivity) hs)
      (intervalIntegrable_mul_digamma (by positivity) hs)]
  rw [hdiff_int]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hbase : 0 < c + s * (k : ℝ) + u * s := by nlinarith [hu.1]
  have hshift_eq : c + s * ((k + 1 : ℕ) : ℝ) + u * s = (c + s * (k : ℝ) + u * s) + s := by
    push_cast; ring
  calc s * Real.digamma (c + s * ((k + 1 : ℕ) : ℝ) + u * s) -
        s * Real.digamma (c + s * (k : ℝ) + u * s)
      = s * (Real.digamma ((c + s * (k : ℝ) + u * s) + s) -
          Real.digamma (c + s * (k : ℝ) + u * s)) := by rw [hshift_eq]; ring
    _ = s * ∫ v in (0 : ℝ)..1, s * Real.polygamma 1 ((c + s * (k : ℝ) + u * s) + v * s) := by
          rw [digamma_add_sub_eq_integral hbase hs]
    _ = ∫ v in (0 : ℝ)..1, s ^ 2 * Real.polygamma 1 (c + s * (k + u + v)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          have harg : (c + s * (k : ℝ) + u * s) + v * s = c + s * (k + u + v) := by ring
          rw [harg]; ring

private lemma sq_mul_polygamma_one_le_polygamma_one {a A t : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1)
    (haA : A ≤ a) (ht : 0 ≤ t) :
    A ^ 2 * Real.polygamma 1 (a + A * t) ≤ Real.polygamma 1 (1 + 1 * t) := by
  have hx1 : 0 < a + A * t := by nlinarith
  have hx2 : 0 < 1 + 1 * t := by linarith
  have hs1 := (Real.hasSum_polygamma_of_pos (le_refl 1) hx1).mul_left (A ^ 2)
  have hs2 := Real.hasSum_polygamma_of_pos (le_refl 1) hx2
  rw [← hs1.tsum_eq, ← hs2.tsum_eq]
  refine hs1.summable.tsum_le_tsum (fun m ↦ ?_) hs2.summable
  simp only [Nat.reduceAdd, neg_one_sq, one_mul, Nat.factorial_one, Nat.cast_one]
  have hden1_pos : 0 < a + A * t + (m : ℝ) := by positivity
  have hden2_pos : 0 < 1 + t + (m : ℝ) := by positivity
  have hscaled : A ^ 2 * (1 / (a + A * t + (m : ℝ)) ^ 2) =
      1 / (a / A + t + (m : ℝ) / A) ^ 2 := by
    field_simp [hA0.ne', hden1_pos.ne']
  rw [hscaled]
  have ha_div : 1 ≤ a / A := (one_le_div hA0).mpr haA
  have hm_div : (m : ℝ) ≤ (m : ℝ) / A := le_div_self (Nat.cast_nonneg m) hA0 hA1
  have hden_le : 1 + t + (m : ℝ) ≤ a / A + t + (m : ℝ) / A := by linarith
  exact one_div_le_one_div_of_le (sq_pos_of_pos hden2_pos) (sq_le_sq' (by linarith) hden_le)

private lemma logGammaSecondDiff_nonneg {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ logGammaSecondDiff c s k := by
  rw [logGammaSecondDiff_eq_double_integral hc hs k]
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun v hv ↦ ?_
  have hpos : 0 < c + s * ((k : ℝ) + u + v) := by nlinarith [hu.1, hv.1, Nat.cast_nonneg (α := ℝ) k]
  have hpg : 0 ≤ Real.polygamma 1 (c + s * ((k : ℝ) + u + v)) := by
    simpa using (Real.neg_one_pow_mul_polygamma_pos (le_refl 1) hpos).le
  positivity

private lemma intervalIntegrable_inner_polygamma_one {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (k : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ ∫ v in (0 : ℝ)..1, s ^ 2 * Real.polygamma 1 (c + s * ((k : ℝ) + u + v)))
      volume 0 1 := by
  have heq : EqOn
      (fun u : ℝ ↦ ∫ v in (0 : ℝ)..1, s ^ 2 * Real.polygamma 1 (c + s * ((k : ℝ) + u + v)))
      (fun u : ℝ ↦ s * (Real.digamma (c + s * ((k : ℝ) + u) + s) -
        Real.digamma (c + s * ((k : ℝ) + u)))) (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hbase : 0 < c + s * ((k : ℝ) + u) := by nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
    dsimp only
    rw [digamma_add_sub_eq_integral hbase hs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have harg : c + s * ((k : ℝ) + u) + v * s = c + s * ((k : ℝ) + u + v) := by ring
    rw [harg]; ring
  refine (ContinuousOn.intervalIntegrable ?_).congr (heq.symm.mono Set.uIoc_subset_uIcc)
  rw [Set.uIcc_of_le zero_le_one]
  refine continuousOn_const.mul ((continuousOn_digamma_Ioi.comp (by fun_prop) fun u hu ↦ ?_).sub
    (continuousOn_digamma_Ioi.comp (by fun_prop) fun u hu ↦ ?_))
  · change 0 < c + s * ((k : ℝ) + u) + s; nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
  · change 0 < c + s * ((k : ℝ) + u); nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) k]

private lemma intervalIntegrable_sq_mul_polygamma_one {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable
      (fun v : ℝ ↦ s ^ 2 * Real.polygamma 1 (c + s * ((k : ℝ) + u + v))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_const.mul ((Real.contDiffOn_polygamma_Ioi 1).continuousOn.comp (by fun_prop)
    fun v hv ↦ by
      change 0 < c + s * ((k : ℝ) + u + v); nlinarith [hv.1, Nat.cast_nonneg (α := ℝ) k])

private lemma logGammaSecondDiff_le_one_one {a A : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1) (haA : A ≤ a)
    (k : ℕ) :
    logGammaSecondDiff a A k ≤ logGammaSecondDiff 1 1 k := by
  have ha : 0 < a := hA0.trans_le haA
  rw [logGammaSecondDiff_eq_double_integral ha hA0.le k,
    logGammaSecondDiff_eq_double_integral zero_lt_one zero_le_one k]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_inner_polygamma_one ha hA0.le k)
    (intervalIntegrable_inner_polygamma_one zero_lt_one zero_le_one k) fun u hu ↦ ?_
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_sq_mul_polygamma_one ha hA0.le k hu.1)
    (intervalIntegrable_sq_mul_polygamma_one zero_lt_one zero_le_one k hu.1) fun v hv ↦ ?_
  rw [one_pow, one_mul]
  exact sq_mul_polygamma_one_le_polygamma_one hA0 hA1 haA
    (by linarith [hu.1, hv.1, Nat.cast_nonneg (α := ℝ) k])

/-- Lemma 3.4: for $0 < A \le 1$, $a \ge A$, and
$b, B > 0$, the Fox–Wright coefficient sequence
$u_k = \frac{\Gamma(a + A k)}{k!\,\Gamma(b + B k)}$ is log-concave. -/
theorem foxWrightCoeff_logConcave {a A b B : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1) (haA : A ≤ a)
    (hb : 0 < b) (hB : 0 < B) (k : ℕ) :
    foxWrightCoeff a A b B k * foxWrightCoeff a A b B (k + 2) ≤
      (foxWrightCoeff a A b B (k + 1)) ^ 2 := by
  have ha : 0 < a := hA0.trans_le haA
  have hlog_u : ∀ n : ℕ, Real.log (foxWrightCoeff a A b B n) =
      Real.log (Real.Gamma (a + A * n)) - Real.log (Real.Gamma (1 + 1 * (n : ℝ))) -
        Real.log (Real.Gamma (b + B * n)) := by
    intro n
    have hfac : (n.factorial : ℝ) = Real.Gamma (1 + 1 * (n : ℝ)) := by
      rw [one_mul, add_comm, Real.Gamma_nat_eq_factorial n]
    rw [foxWrightCoeff_apply, hfac,
      Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne'
        (mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by positivity))).ne',
      Real.log_mul (Real.Gamma_pos_of_pos (by positivity)).ne'
        (Real.Gamma_pos_of_pos (by positivity)).ne']
    ring
  have hdecomp : Real.log (foxWrightCoeff a A b B (k + 2)) +
      Real.log (foxWrightCoeff a A b B k) -
      2 * Real.log (foxWrightCoeff a A b B (k + 1)) =
      logGammaSecondDiff a A k - logGammaSecondDiff 1 1 k - logGammaSecondDiff b B k := by
    rw [hlog_u (k + 2), hlog_u k, hlog_u (k + 1)]
    dsimp only [logGammaSecondDiff]
    ring
  have hle1 := logGammaSecondDiff_le_one_one hA0 hA1 haA k
  have hle2 := logGammaSecondDiff_nonneg hb hB.le k
  have hlog_ineq : Real.log (foxWrightCoeff a A b B k * foxWrightCoeff a A b B (k + 2)) ≤
      Real.log ((foxWrightCoeff a A b B (k + 1)) ^ 2) := by
    have hk0 := foxWrightCoeff_pos ha hA0.le hb hB.le k
    have hk1 := foxWrightCoeff_pos ha hA0.le hb hB.le (k + 1)
    have hk2 := foxWrightCoeff_pos ha hA0.le hb hB.le (k + 2)
    rw [Real.log_mul hk0.ne' hk2.ne', Real.log_pow, Nat.cast_ofNat]
    linarith
  exact (Real.log_le_log_iff
    (mul_pos (foxWrightCoeff_pos ha hA0.le hb hB.le k)
      (foxWrightCoeff_pos ha hA0.le hb hB.le (k + 2)))
    (sq_pos_of_pos (foxWrightCoeff_pos ha hA0.le hb hB.le (k + 1)))).mp hlog_ineq

/-! ### 2. Remainder Turán Inequalities and $q = 1$ Sharpness -/

/-- Upper remainder $R_n(z) = E_{\alpha,\beta}^{\gamma,q,n}(z) = \sum_{k \ge n + 1} a_k z^k$
of the four-parameter Prabhakar series. -/
@[nolint defsWithUnderscore]
noncomputable def prabhakarFourRemainder (α β γ q z : ℝ) (n : ℕ) : ℝ :=
  discreteTailSum (fun k ↦ prabhakarFourCoeff α β γ q k * z ^ k) (n + 1)

/-- Unfolding identity for `prabhakarFourRemainder`. -/
theorem prabhakarFourRemainder_def (α β γ q z : ℝ) (n : ℕ) :
    prabhakarFourRemainder α β γ q z n =
      discreteTailSum (fun k ↦ prabhakarFourCoeff α β γ q k * z ^ k) (n + 1) := by
  unfold prabhakarFourRemainder; rfl

/-- Theorem 3.5: for $\alpha, \beta, z > 0$, $0 < q \le 1$,
and $\gamma \ge q$, the remainders $R_n(z) = \sum_{k \ge n + 1} a_k z^k$ satisfy the Turán-type
inequality $R_n(z) R_{n+2}(z) \le R_{n+1}(z)^2$ for every $n \in \mathbb{N}$. -/
theorem prabhakarFourRemainder_turan {α β γ q z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hz : 0 < z)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hqγ : q ≤ γ) (n : ℕ) :
    prabhakarFourRemainder α β γ q z n * prabhakarFourRemainder α β γ q z (n + 2) ≤
      (prabhakarFourRemainder α β γ q z (n + 1)) ^ 2 := by
  have hγ : 0 < γ := hq0.trans_le hqγ
  have hq_ub : q < 1 + α := by linarith
  let u : ℕ → ℝ := fun k ↦ prabhakarFourCoeff α β γ q k * z ^ k
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦
    mul_pos (prabhakarFourCoeff_pos hα hβ hγ hq0.le k) (pow_pos hz k)
  have hu_sum : Summable u := summable_prabhakarFour_term hα hβ hγ hq0.le hq_ub.le (Or.inl hq_ub)
  have hlc : ∀ k : ℕ, u k * u (k + 2) ≤ u (k + 1) ^ 2 := by
    intro k
    have hfw := foxWrightCoeff_logConcave hq0 hq1 hqγ hβ hα k
    have hcoeff : ∀ m : ℕ, prabhakarFourCoeff α β γ q m =
        (Real.Gamma γ)⁻¹ * foxWrightCoeff γ q β α m := fun m ↦ by
      rw [prabhakarFourCoeff_apply, foxWrightCoeff_apply, add_comm (α * (m : ℝ)) β]
      ring
    have h1 : u k * u (k + 2) =
        ((Real.Gamma γ)⁻¹ * z ^ (k + 1)) ^ 2 *
          (foxWrightCoeff γ q β α k * foxWrightCoeff γ q β α (k + 2)) := by
      dsimp only [u]; rw [hcoeff k, hcoeff (k + 2)]; ring
    have h2 : u (k + 1) ^ 2 =
        ((Real.Gamma γ)⁻¹ * z ^ (k + 1)) ^ 2 * (foxWrightCoeff γ q β α (k + 1)) ^ 2 := by
      dsimp only [u]; rw [hcoeff (k + 1)]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hfw (sq_nonneg _)
  exact discreteTailSum_mul_le_sq_of_logConcave hu_pos hu_sum hlc (n + 1)

private lemma prabhakarFourCoeff_one_one_one {α γ : ℝ} (hγ : 0 < γ) :
    prabhakarFourCoeff α 1 γ 1 1 = γ / Real.Gamma (α + 1) := by
  rw [prabhakarFourCoeff_apply, one_mul, Nat.cast_one, mul_one,
    Real.Gamma_add_one hγ.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hγ).ne']
  norm_num

private lemma prabhakarFourCoeff_one_one_two {α γ : ℝ} (hγ : 0 < γ) :
    prabhakarFourCoeff α 1 γ 1 2 = (γ * (γ + 1)) / (2 * Real.Gamma (2 * α + 1)) := by
  rw [prabhakarFourCoeff_apply, one_mul]
  have hgam : Real.Gamma (γ + (2 : ℕ)) / Real.Gamma γ = γ * (γ + 1) := by
    rw [show γ + ((2 : ℕ) : ℝ) = (γ + 1) + 1 by norm_num; ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hγ.ne']
    field_simp [(Real.Gamma_pos_of_pos hγ).ne']
  rw [hgam]; norm_num; rw [mul_comm α 2]

private lemma prabhakarFourCoeff_one_one_three {α γ : ℝ} (hγ : 0 < γ) :
    prabhakarFourCoeff α 1 γ 1 3 =
      (γ * (γ + 1) * (γ + 2)) / (6 * Real.Gamma (3 * α + 1)) := by
  rw [prabhakarFourCoeff_apply, one_mul]
  have hgam : Real.Gamma (γ + (3 : ℕ)) / Real.Gamma γ = γ * (γ + 1) * (γ + 2) := by
    rw [show γ + ((3 : ℕ) : ℝ) = (γ + 2) + 1 by norm_num; ring, Real.Gamma_add_one (by linarith),
      show γ + 2 = (γ + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hγ.ne']
    field_simp [(Real.Gamma_pos_of_pos hγ).ne']
  rw [hgam]; norm_num; rw [mul_comm α 3]

private lemma tendsto_shifted_prabhakarFour_series {α β γ q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hq0 : 0 ≤ q) (hq : q < 1 + α) (j : ℕ) :
    Tendsto (fun z : ℝ ↦ ∑' k : ℕ, prabhakarFourCoeff α β γ q (k + j) * z ^ k)
      (𝓝 0) (𝓝 (prabhakarFourCoeff α β γ q j)) := by
  have hsum_one : Summable (prabhakarFourCoeff α β γ q) :=
    (summable_prabhakarFour_term hα hβ hγ hq0 hq.le (Or.inl hq) (z := 1)).congr fun k ↦ by simp
  have hsum_j : Summable (fun k : ℕ ↦ prabhakarFourCoeff α β γ q (k + j + 1)) :=
    hsum_one.comp_injective fun a b hab ↦ by omega
  set Mj : ℝ := ∑' k : ℕ, prabhakarFourCoeff α β γ q (k + j + 1)
  have hterm_le : ∀ {z : ℝ}, |z| < 1 → ∀ m k : ℕ,
      |prabhakarFourCoeff α β γ q m * z ^ k| ≤ prabhakarFourCoeff α β γ q m := fun hz m k ↦ by
    rw [abs_mul, abs_pow, abs_of_pos (prabhakarFourCoeff_pos hα hβ hγ hq0 m)]
    exact mul_le_of_le_one_right (prabhakarFourCoeff_pos hα hβ hγ hq0 m).le
      (pow_le_one₀ (abs_nonneg _) hz.le)
  have hbound : ∀ᶠ z : ℝ in 𝓝 0,
      |(∑' k : ℕ, prabhakarFourCoeff α β γ q (k + j) * z ^ k) - prabhakarFourCoeff α β γ q j| ≤
        (Mj + 1) * |z| := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    have hsum_z : Summable (fun k : ℕ ↦ prabhakarFourCoeff α β γ q (k + j) * z ^ k) :=
      (hsum_one.comp_injective (add_left_injective j)).of_norm_bounded fun k ↦ hterm_le hz _ k
    have htail_sum : Summable (fun k : ℕ ↦ prabhakarFourCoeff α β γ q (k + j + 1) * z ^ k) :=
      hsum_j.of_norm_bounded fun k ↦ hterm_le hz _ k
    have hsplit : (∑' k : ℕ, prabhakarFourCoeff α β γ q (k + j) * z ^ k) =
        prabhakarFourCoeff α β γ q j +
          z * ∑' k : ℕ, prabhakarFourCoeff α β γ q (k + j + 1) * z ^ k := by
      rw [hsum_z.tsum_eq_zero_add, zero_add, pow_zero, mul_one, ← tsum_mul_left]
      refine congrArg (prabhakarFourCoeff α β γ q j + ·) (tsum_congr fun k ↦ ?_)
      rw [show k + 1 + j = k + j + 1 by omega, pow_succ']; ring
    have htail_le : |∑' k : ℕ, prabhakarFourCoeff α β γ q (k + j + 1) * z ^ k| ≤ Mj :=
      (norm_tsum_le_tsum_norm htail_sum.norm).trans
        (htail_sum.norm.tsum_le_tsum (fun k ↦ hterm_le hz _ k) hsum_j)
    rw [hsplit, add_sub_cancel_left, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right htail_le (abs_nonneg z)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg z))
  have hlim0 : Tendsto (fun z : ℝ ↦ (Mj + 1) * |z|) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Mj + 1)).mul (continuous_abs.tendsto (0 : ℝ))
    simpa only [abs_zero, mul_zero] using h
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (by simpa [Real.dist_eq] using hbound) hlim0

/-- Sharpness in Theorem 3.5: for $q = 1$ and any
$0 < \gamma < 1$, there exist $\alpha > 0$, $\beta > 0$, and $\delta > 0$ such that
$R_1(z)^2 < R_0(z) R_2(z)$ for every $z \in (0, \delta)$. -/
theorem prabhakarFourRemainder_sharp_of_q_eq_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ α > 0, ∃ β > 0, ∃ δ > 0, ∀ z ∈ Set.Ioo (0 : ℝ) δ,
      (prabhakarFourRemainder α β γ 1 z 1) ^ 2 <
        prabhakarFourRemainder α β γ 1 z 0 * prabhakarFourRemainder α β γ 1 z 2 := by
  let g : ℝ → ℝ := fun α ↦
    (γ + 2) * (Real.Gamma (2 * α + 1)) ^ 2 -
      (3 / 2 : ℝ) * (γ + 1) * Real.Gamma (α + 1) * Real.Gamma (3 * α + 1)
  have hg_cont : ContinuousAt g 0 := by
    have hgam1 : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hc1 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (2 * α + 1)) 0 :=
      hgam1.comp_of_eq (by fun_prop) (by norm_num)
    have hc2 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α + 1)) 0 :=
      hgam1.comp_of_eq (by fun_prop) (by norm_num)
    have hc3 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (3 * α + 1)) 0 :=
      hgam1.comp_of_eq (by fun_prop) (by norm_num)
    exact (continuousAt_const.mul (hc1.pow 2)).sub (((continuousAt_const.mul hc2).mul hc3))
  have hg0 : 0 < g 0 := by
    dsimp only [g]; simp only [mul_zero, zero_add, Real.Gamma_one, one_pow, mul_one]; linarith
  obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.continuousAt_iff.mp hg_cont ((g 0) / 2) (half_pos hg0)
  set α : ℝ := ε / 2
  have hα : 0 < α := half_pos hε_pos
  have hgα : 0 < g α := by
    have hdist : |g α - g 0| < g 0 / 2 := by
      have hlt : dist α 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hα]; dsimp only [α]; linarith
      simpa only [Real.dist_eq] using hε_mem hlt
    linarith [(abs_lt.mp hdist).1]
  have hc_gap : 0 < prabhakarFourCoeff α 1 γ 1 1 * prabhakarFourCoeff α 1 γ 1 3 -
      (prabhakarFourCoeff α 1 γ 1 2) ^ 2 := by
    have hc1 := prabhakarFourCoeff_one_one_one (α := α) hγ0
    have hc2 := prabhakarFourCoeff_one_one_two (α := α) hγ0
    have hc3 := prabhakarFourCoeff_one_one_three (α := α) hγ0
    have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG3 : 0 < Real.Gamma (3 * α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hid : prabhakarFourCoeff α 1 γ 1 1 * prabhakarFourCoeff α 1 γ 1 3 -
        (prabhakarFourCoeff α 1 γ 1 2) ^ 2 =
        (γ ^ 2 * (γ + 1) / (6 * Real.Gamma (α + 1) * Real.Gamma (3 * α + 1) *
          (Real.Gamma (2 * α + 1)) ^ 2)) * g α := by
      dsimp only [g]; rw [hc1, hc2, hc3]; field_simp [hG1.ne', hG2.ne', hG3.ne']; ring
    rw [hid]; exact mul_pos (by positivity) hgα
  let S : ℕ → ℝ → ℝ := fun j z ↦ ∑' k : ℕ, prabhakarFourCoeff α 1 γ 1 (k + j) * z ^ k
  have hS_tendsto : ∀ j : ℕ, Tendsto (S j) (𝓝 0) (𝓝 (prabhakarFourCoeff α 1 γ 1 j)) := fun j ↦
    tendsto_shifted_prabhakarFour_series hα zero_lt_one hγ0 zero_le_one (by linarith) j
  have hlim_gap : Tendsto (fun z : ℝ ↦ S 1 z * S 3 z - (S 2 z) ^ 2) (𝓝 0)
      (𝓝 (prabhakarFourCoeff α 1 γ 1 1 * prabhakarFourCoeff α 1 γ 1 3 -
        (prabhakarFourCoeff α 1 γ 1 2) ^ 2)) :=
    ((hS_tendsto 1).mul (hS_tendsto 3)).sub ((hS_tendsto 2).pow 2)
  have hev_pos : ∀ᶠ z : ℝ in 𝓝 0, 0 < S 1 z * S 3 z - (S 2 z) ^ 2 :=
    hlim_gap.eventually (Ioi_mem_nhds hc_gap)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_pos
  refine ⟨α, hα, 1, zero_lt_one, δ, hδ_pos, fun z hz ↦ ?_⟩
  have hR_factor : ∀ j : ℕ, prabhakarFourRemainder α 1 γ 1 z j = z ^ (j + 1) * S (j + 1) z := by
    intro j
    rw [prabhakarFourRemainder_def, discreteTailSum_eq_tsum_add]
    dsimp only [S]; rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show j + 1 + k = k + (j + 1) by omega, pow_add]; ring
  have hS_pos : 0 < S 1 z * S 3 z - (S 2 z) ^ 2 := by
    refine hδ ?_; rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hz.2
  have hdiff_eq : prabhakarFourRemainder α 1 γ 1 z 0 * prabhakarFourRemainder α 1 γ 1 z 2 -
      (prabhakarFourRemainder α 1 γ 1 z 1) ^ 2 =
      z ^ 4 * (S 1 z * S 3 z - (S 2 z) ^ 2) := by
    rw [hR_factor 0, hR_factor 1, hR_factor 2]; ring
  have hprod_pos : 0 < z ^ 4 * (S 1 z * S 3 z - (S 2 z) ^ 2) :=
    mul_pos (pow_pos hz.1 4) hS_pos
  linarith

end Papers.arxiv_2607_02511
