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

public import Papers.arxiv_2607_02511.HypergeometricQuotients
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Local Monotonicity Threshold in the Zero-Balanced Gauss Quotient

This module formalizes Subsection 3.4 (Theorem 3.6)
of `arXiv:2607.02511` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_02511.zeroBalancedGaussQuotient`,
  `Papers.arxiv_2607_02511.bariczWeightRatio`:
  the zero-balanced Gauss contiguous quotient
  $R(x) = {}_2F_1(a + 1, b + 1; a + b + 1; x) / {}_2F_1(a, b; a + b; x)$ and its hypergeometric
  weight ratio $\ell(n) = (1 + n/a)(1 + n/b) / (1 + n/(a + b))$.
* `Papers.arxiv_2607_02511.strictMonoOn_bariczWeightRatio`,
  `Papers.arxiv_2607_02511.zeroBalancedGaussQuotient_eq_integral`:
  strict monotonicity of $\ell(n)$ and its expectation representation
  $R(x) = \mathbb{E}_{P_x}[\ell(N)]$ under the induced zero-balanced Gauss law
  $P_x(n) \propto w_n(b)\,x^n$.
* `Papers.arxiv_2607_02511.deriv_bariczWeightRatio_eq`,
  `Papers.arxiv_2607_02511.deriv_zeroBalancedGaussQuotient_eq_add_covariance`,
  `Papers.arxiv_2607_02511.covariance_bariczWeightRatio_pos`:
  covariance-plus-expectation decomposition
  $\partial_b R(x) = \mathbb{E}_{P_x}[\partial_b \ell(N)] + \mathrm{Cov}_{P_x}(\ell(N), K_b(N))$
  with $\mathbb{E}_{P_x}[\partial_b \ell(N)] \le 0$ and $\mathrm{Cov}_{P_x}(\ell(N), K_b(N)) > 0$.
* `Papers.arxiv_2607_02511.hasDerivAt_deriv_zeroBalancedGaussQuotient_zero`,
  `Papers.arxiv_2607_02511.baricz_threshold_failure`:
  leading-order derivative $\partial_x \partial_b R(0) = \frac{a(b^2 - a(a + 1))}{(a + b)^2
  (a + b + 1)^2}$ and local failure of Baricz's conjectured inequality $\partial_b R(x) < 0$ for
  all sufficiently small $x > 0$ whenever $b > \sqrt{a(a + 1)}$.

## Source correspondence

* Subsection 3.4, Theorem:
  `zeroBalancedGaussQuotient`, `bariczWeightRatio`,
  `deriv_zeroBalancedGaussQuotient_eq_add_covariance`,
  `hasDerivAt_deriv_zeroBalancedGaussQuotient_zero`, `baricz_threshold_failure`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Zero-Balanced Gauss Quotient and Weight Ratio -/

/-- Zero-balanced Gauss contiguous quotient
$R(x) = {}_2F_1(a + 1, b + 1; a + b + 1; x) / {}_2F_1(a, b; a + b; x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zeroBalancedGaussQuotient (a b x : ℝ) : ℝ :=
  ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) x /
    ordinaryHypergeometric a b (a + b) x

/-- Unfolding identity for `zeroBalancedGaussQuotient`. -/
theorem zeroBalancedGaussQuotient_def (a b x : ℝ) :
    zeroBalancedGaussQuotient a b x =
      ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) x /
        ordinaryHypergeometric a b (a + b) x :=
  rfl

/-- Evaluation simp lemma for `zeroBalancedGaussQuotient`. -/
@[simp, grind =]
theorem zeroBalancedGaussQuotient_apply (a b x : ℝ) :
    zeroBalancedGaussQuotient a b x =
      ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) x /
        ordinaryHypergeometric a b (a + b) x :=
  rfl

/-- Contiguous weight ratio $\ell(n) = (1 + n/a)(1 + n/b) / (1 + n/(a + b))$ on $\mathbb{N}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bariczWeightRatio (a b : ℝ) (n : ℕ) : ℝ :=
  (1 + (n : ℝ) / a) * (1 + (n : ℝ) / b) / (1 + (n : ℝ) / (a + b))

/-- Unfolding identity for `bariczWeightRatio`. -/
theorem bariczWeightRatio_def (a b : ℝ) (n : ℕ) :
    bariczWeightRatio a b n =
      (1 + (n : ℝ) / a) * (1 + (n : ℝ) / b) / (1 + (n : ℝ) / (a + b)) :=
  rfl

/-- Evaluation simp lemma for `bariczWeightRatio`. -/
@[simp, grind =]
theorem bariczWeightRatio_apply (a b : ℝ) (n : ℕ) :
    bariczWeightRatio a b n =
      (1 + (n : ℝ) / a) * (1 + (n : ℝ) / b) / (1 + (n : ℝ) / (a + b)) :=
  rfl

/-- At $n = 0$, `bariczWeightRatio a b 0 = 1`. -/
theorem bariczWeightRatio_zero (a b : ℝ) : bariczWeightRatio a b 0 = 1 := by
  simp

/-- Cleared-denominator rational form of `bariczWeightRatio` for $a, b, a + b \ne 0$. -/
theorem bariczWeightRatio_eq_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (n : ℕ) :
    bariczWeightRatio a b n = ((a + n) * (b + n) * (a + b)) / (a * b * (a + b + n)) := by
  rw [bariczWeightRatio_def]
  by_cases habn : a + b + (n : ℝ) = 0
  · have h1 : 1 + (n : ℝ) / (a + b) = 0 := by field_simp [hab]; linear_combination habn
    rw [h1, habn, mul_zero, div_zero, div_zero]
  · field_simp [ha, hb, hab, habn]

/-- Positivity of `bariczWeightRatio a b n` for $a, b > 0$. -/
theorem bariczWeightRatio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < bariczWeightRatio a b n := by
  rw [bariczWeightRatio_def]
  have h1 : 0 < 1 + (n : ℝ) / a := by positivity
  have h2 : 0 < 1 + (n : ℝ) / b := by positivity
  have h3 : 0 < 1 + (n : ℝ) / (a + b) := by positivity
  exact div_pos (mul_pos h1 h2) h3

/-- For $a, b > 0$, $n \mapsto \ell(n)$ is strictly increasing on $\mathbb{N}$. -/
theorem strictMonoOn_bariczWeightRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (bariczWeightRatio a b) Set.univ := by
  have hab : 0 < a + b := add_pos ha hb
  have hstrict : StrictMono (bariczWeightRatio a b) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [bariczWeightRatio_eq_div ha.ne' hb.ne' hab.ne' n,
      bariczWeightRatio_eq_div ha.ne' hb.ne' hab.ne' (n + 1)]
    have hd0 : 0 < a * b * (a + b + (n : ℝ)) := by positivity
    have hd1 : 0 < a * b * (a + b + ((n + 1 : ℕ) : ℝ)) := by positivity
    rw [div_lt_div_iff₀ hd0 hd1]
    push_cast
    have hdiff : ((a + ((n : ℝ) + 1)) * (b + ((n : ℝ) + 1)) * (a + b)) *
          (a * b * (a + b + (n : ℝ))) -
        ((a + (n : ℝ)) * (b + (n : ℝ)) * (a + b)) *
          (a * b * (a + b + ((n : ℝ) + 1))) =
        a * b * (a + b) * (a ^ 2 + a * b + b ^ 2 +
          (a + b) * (2 * (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1)) := by
      ring
    have hpos : 0 < a * b * (a + b) * (a ^ 2 + a * b + b ^ 2 +
        (a + b) * (2 * (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1)) := by positivity
    linarith
  exact hstrict.strictMonoOn Set.univ

/-- Parameter derivative of `bariczWeightRatio a t n` at $t = b > 0$ for $a > 0$:
$\partial_b \ell(n) = -\frac{n(a + n)(a + 2b + n)}{b^2(a + b + n)^2}$. -/
theorem hasDerivAt_bariczWeightRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    HasDerivAt (fun t ↦ bariczWeightRatio a t n)
      (-((n : ℝ) * (a + n) * (a + 2 * b + n)) / (b ^ 2 * (a + b + n) ^ 2)) b := by
  have hev : (fun t ↦ bariczWeightRatio a t n) =ᶠ[𝓝 b]
      fun t ↦ ((a + (n : ℝ)) * (t + (n : ℝ)) * (a + t)) / (a * t * (a + t + (n : ℝ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hb] with t ht
    exact bariczWeightRatio_eq_div ha.ne' ht.ne' (add_pos ha ht).ne' n
  let num : ℝ → ℝ := fun t ↦ (a + (n : ℝ)) * (t + (n : ℝ)) * (a + t)
  let den : ℝ → ℝ := fun t ↦ a * t * (a + t + (n : ℝ))
  have hnum : HasDerivAt num
      (((a + (n : ℝ)) * 1) * (a + b) + ((a + (n : ℝ)) * (b + (n : ℝ))) * 1) b := by
    have hd1 : HasDerivAt (fun t ↦ (a + (n : ℝ)) * (t + (n : ℝ))) ((a + (n : ℝ)) * 1) b :=
      ((hasDerivAt_id' b).add_const (n : ℝ)).const_mul (a + (n : ℝ))
    have hd2 : HasDerivAt (fun t ↦ a + t) 1 b := by
      simpa using (hasDerivAt_id' b).const_add a
    exact hd1.fun_mul hd2
  have hden : HasDerivAt den
      ((a * 1) * (a + b + (n : ℝ)) + (a * b) * 1) b := by
    have hd1 : HasDerivAt (fun t ↦ a * t) (a * 1) b := (hasDerivAt_id' b).const_mul a
    have hd2 : HasDerivAt (fun t ↦ a + t + (n : ℝ)) 1 b := by
      simpa using ((hasDerivAt_id' b).const_add a).add_const (n : ℝ)
    exact hd1.fun_mul hd2
  have hden_ne : den b ≠ 0 := by dsimp [den]; positivity
  have hquot := (hnum.fun_div hden hden_ne).congr_of_eventuallyEq hev
  refine hquot.congr_deriv ?_
  dsimp [num, den]
  have habn_ne : a + b + (n : ℝ) ≠ 0 := by positivity
  field_simp [ha.ne', hb.ne', habn_ne]
  ring

/-- Derivative value $\partial_b \ell(n)$ at $b > 0$. -/
theorem deriv_bariczWeightRatio_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    deriv (fun t ↦ bariczWeightRatio a t n) b =
      -((n : ℝ) * (a + n) * (a + 2 * b + n)) / (b ^ 2 * (a + b + n) ^ 2) :=
  (hasDerivAt_bariczWeightRatio ha hb n).deriv

/-- Nonpositivity $\partial_b \ell(n) \le 0$ for $a, b > 0$. -/
theorem deriv_bariczWeightRatio_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    deriv (fun t ↦ bariczWeightRatio a t n) b ≤ 0 := by
  rw [deriv_bariczWeightRatio_eq ha hb n, neg_div]
  exact neg_nonpos.mpr (by positivity)

/-! ### 2. Induced Zero-Balanced Gauss Law and Expectation Representation -/

private lemma generalizedCoeff_eq_mul_pow {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : ℝ) (n : ℕ) :
    Hypergeometric.generalizedCoeff a b x n =
      Hypergeometric.generalizedCoeff a b 1 n * x ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    one_pow, mul_one]
  ring

private lemma forall_fin_one_pos {x : ℝ} (hx : 0 < x) :
    ∀ j : Fin 1, 0 < (![x] : Fin 1 → ℝ) j :=
  fun j ↦ by fin_cases j; exact hx

private lemma forall_fin_two_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ i : Fin 2, 0 < (![x, y] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> assumption

private noncomputable def bariczWeight (a b x : ℝ) (n : ℕ) : ℝ :=
  Hypergeometric.generalizedCoeff ![a, b] ![a + b] x n

private lemma bariczWeight_eq_poch (a b x : ℝ) (n : ℕ) :
    bariczWeight a b x n =
      ((ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ)) *
        ((ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval (a + b))⁻¹) := by
  rw [bariczWeight, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma bariczWeight_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (n : ℕ) :
    0 < bariczWeight a b x n :=
  generalizedCoeff_pos (forall_fin_two_pos ha hb) (forall_fin_one_pos (add_pos ha hb)) hx n

private lemma tsum_bariczWeight_eq (a b x : ℝ) :
    ∑' n : ℕ, bariczWeight a b x n = ordinaryHypergeometric a b (a + b) x := by
  rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_def]
  rfl

private lemma ascPochhammer_succ_param_mul (t : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (t + 1) * t = (ascPochhammer ℝ n).eval t * (t + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    calc ((ascPochhammer ℝ k).eval (t + 1) * (t + 1 + (k : ℝ))) * t
        = ((ascPochhammer ℝ k).eval (t + 1) * t) * (t + 1 + (k : ℝ)) := by ring
      _ = ((ascPochhammer ℝ k).eval t * (t + (k : ℝ))) * (t + 1 + (k : ℝ)) := by rw [ih]
      _ = (ascPochhammer ℝ k).eval t * (t + (k : ℝ)) * (t + ((k + 1 : ℕ) : ℝ)) := by
          push_cast; ring

private lemma ascPochhammer_eval_ne_zero_of_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (ascPochhammer ℝ n).eval t ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (by positivity)

private lemma contDiffOn_ascPochhammer_local (n : ℕ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ (ascPochhammer ℝ n).eval t) Set.univ := by
  induction n with
  | zero => simp [contDiffOn_const]
  | succ k ih =>
    simp only [ascPochhammer_succ_eval]
    exact ih.mul (contDiffOn_id.add contDiffOn_const)

private lemma ascPochhammer_eval_pos_local {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval t := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_mono_local {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (n : ℕ) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_eval_pos_local (hu.trans_le huv) k).le

private lemma bariczWeightRatio_mul_bariczWeight {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    bariczWeightRatio a b n * bariczWeight a b x n =
      Hypergeometric.generalizedCoeff ![a + 1, b + 1] ![a + b + 1] x n := by
  have hab : 0 < a + b := add_pos ha hb
  rw [bariczWeightRatio_eq_div ha.ne' hb.ne' hab.ne' n, bariczWeight,
    Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha1 := ascPochhammer_succ_param_mul a n
  have hb1 := ascPochhammer_succ_param_mul b n
  have hab1 := ascPochhammer_succ_param_mul (a + b) n
  have hpa := ascPochhammer_eval_ne_zero_of_pos ha n
  have hpb := ascPochhammer_eval_ne_zero_of_pos hb n
  have hpab := ascPochhammer_eval_ne_zero_of_pos hab n
  have hpab1 := ascPochhammer_eval_ne_zero_of_pos (by linarith : 0 < a + b + 1) n
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have habn_ne : a + b + (n : ℝ) ≠ 0 := by positivity
  field_simp [ha.ne', hb.ne', hab.ne', habn_ne, hpa, hpb, hpab, hpab1, hn_ne]
  calc (a + (n : ℝ)) * (b + (n : ℝ)) * (a + b) * (ascPochhammer ℝ n).eval a *
        (ascPochhammer ℝ n).eval b * x ^ n * (ascPochhammer ℝ n).eval (a + b + 1)
      = ((ascPochhammer ℝ n).eval a * (a + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval b * (b + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (a + b + 1) * (a + b)) * x ^ n := by ring
    _ = ((ascPochhammer ℝ n).eval (a + 1) * a) *
          ((ascPochhammer ℝ n).eval (b + 1) * b) *
          ((ascPochhammer ℝ n).eval (a + b) * (a + b + (n : ℝ))) * x ^ n := by
          rw [← ha1, ← hb1, hab1]
    _ = a * b * (a + b + (n : ℝ)) * x ^ n * (ascPochhammer ℝ n).eval (a + b) *
          (ascPochhammer ℝ n).eval (a + 1) * (ascPochhammer ℝ n).eval (b + 1) := by ring

/-- Expectation representation of the zero-balanced Gauss quotient (§3.4):
$R(x) = \mathbb{E}_{P_x}[\ell(N)]$ where $P_x(n) \propto w_n(b)\,x^n$. -/
theorem zeroBalancedGaussQuotient_eq_integral {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let P := oneParamLaw Measure.count Set.univ
      (fun t n ↦ Hypergeometric.generalizedCoeff ![a, t] ![a + t] x n) b
    zeroBalancedGaussQuotient a b x = ∫ n, bariczWeightRatio a b n ∂P := by
  dsimp only
  have hconv : HypergeomConverges 2 1 x := Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hx1⟩⟩
  have hsum_den : Summable (fun n : ℕ ↦ bariczWeight a b x n) :=
    summable_generalized_of_converges ![a, b] (forall_fin_one_pos (add_pos ha hb)) hconv
  have hden_pos : 0 < ordinaryHypergeometric a b (a + b) x := by
    rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
    exact generalized_pos (forall_fin_two_pos ha hb)
      (forall_fin_one_pos (add_pos ha hb)) hx0.le hconv
  have hnum_eq : ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) x =
      ∑' n : ℕ, bariczWeightRatio a b n * bariczWeight a b x n := by
    rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      Hypergeometric.generalized_def]
    exact tsum_congr fun n ↦ (bariczWeightRatio_mul_bariczWeight ha hb n).symm
  have hint_den : IntegrableOn (bariczWeight a b x) Set.univ Measure.count :=
    (integrable_count_iff.mpr (summable_norm_iff.mpr hsum_den)).integrableOn
  have htsum_eq : ∑' n : ℕ, bariczWeightRatio a b n * bariczWeight a b x n =
      ∫ n in Set.univ, bariczWeightRatio a b n * bariczWeight a b x n ∂Measure.count :=
    (weightIntegral_count_univ
      (fun _ _ n ↦ bariczWeightRatio a b n * bariczWeight a b x n) 0 0).symm
  rw [oneParamLaw_def]
  change zeroBalancedGaussQuotient a b x =
    ∫ n, bariczWeightRatio a b n ∂(inducedLaw Measure.count Set.univ
      (fun t _ n ↦ bariczWeight a t x n) b 0)
  rw [integral_inducedLaw (w := fun t _ n ↦ bariczWeight a t x n) MeasurableSet.univ
      hint_den.aestronglyMeasurable (fun n _ ↦ (bariczWeight_pos ha hb hx0 n).le)
      (by rw [weightIntegral_count_univ, tsum_bariczWeight_eq]; exact hden_pos.le),
    weightIntegral_count_univ, tsum_bariczWeight_eq, ← htsum_eq,
    zeroBalancedGaussQuotient_def, hnum_eq, div_eq_inv_mul]

/-! ### 3. Covariance-Plus-Expectation Decomposition of $\partial_b R(x)$ -/

private lemma hasDerivAt_bariczWeight {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun s ↦ bariczWeight a s x n)
      ((hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n) * bariczWeight a t x n) t := by
  have hat : 0 < a + t := add_pos ha ht
  have hd1 := hasDerivAt_ascPochhammer ht n
  have hd2 : HasDerivAt (fun s ↦ ((ascPochhammer ℝ n).eval (a + s))⁻¹)
      (((ascPochhammer ℝ n).eval (a + t))⁻¹ * (-hypergeomUpperKernel (a + t) n)) t := by
    simpa [Function.comp_def, hypergeomLowerKernel_eq_neg_upper] using
      (hasDerivAt_inv_ascPochhammer hat n).comp t ((hasDerivAt_id' t).const_add a)
  rw [show (fun s ↦ bariczWeight a s x n) =
    fun s ↦ ((ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ)) *
      ((ascPochhammer ℝ n).eval s * ((ascPochhammer ℝ n).eval (a + s))⁻¹) from
    funext fun s ↦ bariczWeight_eq_poch a s x n]
  refine ((hd1.fun_mul hd2).const_mul _).congr_deriv ?_
  rw [bariczWeight_eq_poch a t x n]
  ring

private lemma oneParamKernel_bariczWeight_eq {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : 0 < x)
    (n : ℕ) :
    oneParamKernel (fun s k ↦ bariczWeight a s x k) t n =
      hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n := by
  rw [oneParamKernel_def]
  exact ((hasDerivAt_bariczWeight ha ht n).log (bariczWeight_pos ha ht hx n).ne').deriv.trans
    (mul_div_cancel_right₀ _ (bariczWeight_pos ha ht hx n).ne')

private lemma strictMonoOn_bariczKernel {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    StrictMonoOn (fun n : ℕ ↦ hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n)
      Set.univ := by
  have hstrict :
      StrictMono (fun n : ℕ ↦ hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [hypergeomUpperKernel_eq_sum_inv ht n, hypergeomUpperKernel_eq_sum_inv (add_pos ha ht) n,
      hypergeomUpperKernel_eq_sum_inv ht (n + 1),
      hypergeomUpperKernel_eq_sum_inv (add_pos ha ht) (n + 1),
      Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [one_div_lt_one_div_of_lt (show 0 < t + (n : ℝ) by positivity)
      (show t + (n : ℝ) < a + t + (n : ℝ) by linarith)]
  exact hstrict.strictMonoOn Set.univ

private lemma exists_nat_mul_pow_le_unit {x r : ℝ} (hx : 0 < x) (hxr : x < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n : ℝ) * x ^ n ≤ C * r ^ n := by
  let q := x / r
  have hq0 : 0 ≤ q := div_nonneg hx.le (hx.trans hxr).le
  have hq1 : q < 1 := (div_lt_one (hx.trans hxr)).mpr hxr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - q))
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, Nat.cast_zero] at hm; linarith [one_div_pos.mpr h1q]
  have hm1 : 1 ≤ (m : ℝ) * (1 - q) := by linarith [(div_lt_iff₀ h1q).mp hm]
  have hq_bd : ∀ n : ℕ, (n : ℝ) * q ^ n ≤ (m : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rcases lt_or_ge k m with hlt | hge
      · calc ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) ≤ (m : ℝ) * 1 :=
              mul_le_mul (by exact_mod_cast hlt) (pow_le_one₀ hq0 hq1.le)
                (pow_nonneg hq0 _) (Nat.cast_nonneg m)
          _ = (m : ℝ) := mul_one _
      · have hk1 : 1 ≤ (k : ℝ) * (1 - q) :=
          hm1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) h1q.le)
        have hstep : ((k + 1 : ℕ) : ℝ) * q ≤ (k : ℝ) := by
          push_cast; have : q ≤ 1 := hq1.le; nlinarith
        calc ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) = (((k + 1 : ℕ) : ℝ) * q) * q ^ k := by
              rw [pow_succ', mul_assoc]
          _ ≤ (k : ℝ) * q ^ k := mul_le_mul_of_nonneg_right hstep (pow_nonneg hq0 k)
          _ ≤ (m : ℝ) := ih
  refine ⟨(m : ℝ), by exact_mod_cast Nat.succ_le_of_lt hm_pos, fun n ↦ ?_⟩
  have hqn := hq_bd n; dsimp [q] at hqn
  rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (hx.trans hxr) n)] at hqn

private lemma bariczKernel_abs_le {a u t : ℝ} (ha : 0 < a) (hu : 0 < u) (hut : u ≤ t) (n : ℕ) :
    |hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n| ≤ (2 / u) * (n : ℝ) := by
  have ht_pos : 0 < t := hu.trans_le hut
  have hk1 : 0 ≤ hypergeomUpperKernel t n := by
    rw [hypergeomUpperKernel_eq_sum_inv ht_pos n]; exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hk2 : 0 ≤ hypergeomUpperKernel (a + t) n := by
    rw [hypergeomUpperKernel_eq_sum_inv (add_pos ha ht_pos) n]
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hle1 : hypergeomUpperKernel t n ≤ (n : ℝ) / u := by
    rw [hypergeomUpperKernel_eq_sum_inv ht_pos n]
    calc ∑ k ∈ Finset.range n, 1 / (t + k)
        ≤ ∑ _k ∈ Finset.range n, (1 / u) :=
          Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le hu
            (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = (n : ℝ) / u := by simp [div_eq_mul_inv]
  have hle2 : hypergeomUpperKernel (a + t) n ≤ (n : ℝ) / u := by
    rw [hypergeomUpperKernel_eq_sum_inv (add_pos ha ht_pos) n]
    calc ∑ k ∈ Finset.range n, 1 / (a + t + k)
        ≤ ∑ _k ∈ Finset.range n, (1 / u) :=
          Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le hu
            (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = (n : ℝ) / u := by simp [div_eq_mul_inv]
  have h2eq : (2 / u) * (n : ℝ) = (n : ℝ) / u + (n : ℝ) / u := by ring
  rw [abs_le]
  constructor <;> linarith

private lemma bariczWeightRatio_le_on_Icc {a u v t : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : t ∈ Set.Icc u v) (n : ℕ) :
    bariczWeightRatio a t n ≤
      ((a + 1) * (v + 1) * (a + v) / (a * u * (a + u))) * ((n : ℝ) + 1) := by
  have ht_pos : 0 < t := hu.trans_le ht.1
  have hv_pos : 0 < v := ht_pos.trans_le ht.2
  rw [bariczWeightRatio_eq_div ha.ne' ht_pos.ne' (add_pos ha ht_pos).ne' n]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : (a + (n : ℝ)) * (t + (n : ℝ)) * (a + t) ≤
      (a + 1) * (t + 1) * ((n : ℝ) + 1) * (a + t + (n : ℝ)) := by
    have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdiff : (a + 1) * (t + 1) * ((n : ℝ) + 1) * (a + t + (n : ℝ)) -
        (a + (n : ℝ)) * (t + (n : ℝ)) * (a + t) =
        (a * t + 1) * (n : ℝ) ^ 2 +
          (a * t * (a + t + 1) + 2 * (a + t) + 1) * (n : ℝ) +
          ((a + t) ^ 2 + (a + t)) := by ring
    have hpos : 0 ≤ (a * t + 1) * (n : ℝ) ^ 2 +
        (a * t * (a + t + 1) + 2 * (a + t) + 1) * (n : ℝ) +
        ((a + t) ^ 2 + (a + t)) := by positivity
    linarith
  have hmul1 : (a + 1) * (t + 1) * ((n : ℝ) + 1) * (a + t + (n : ℝ)) ≤
      (a + 1) * (v + 1) * ((n : ℝ) + 1) * (a + t + (n : ℝ)) := by
    have hle : t + 1 ≤ v + 1 := by linarith [ht.2]
    gcongr
  have h_prod_le : (a + (n : ℝ)) * (t + (n : ℝ)) * (a + t) * (u * (a + u)) ≤
      ((a + 1) * (v + 1) * ((n : ℝ) + 1) * (a + t + (n : ℝ))) * (t * (a + v)) := by
    have hu_t : u ≤ t := ht.1
    have hau_av : a + u ≤ a + v := by linarith [ht.1, ht.2]
    exact mul_le_mul (hpoly.trans hmul1) (mul_le_mul hu_t hau_av (add_pos ha hu).le ht_pos.le)
      (by positivity) (by positivity)
  calc (a + (n : ℝ)) * (t + (n : ℝ)) * (a + t) * (a * u * (a + u))
      = a * ((a + (n : ℝ)) * (t + (n : ℝ)) * (a + t) * (u * (a + u))) := by ring
    _ ≤ a * (((a + 1) * (v + 1) * ((n : ℝ) + 1) * (a + t + (n : ℝ))) * (t * (a + v))) :=
        mul_le_mul_of_nonneg_left h_prod_le ha.le
    _ = (a + 1) * (v + 1) * (a + v) * ((n : ℝ) + 1) * (a * t * (a + t + (n : ℝ))) := by ring

private lemma bariczWeight_regularity_and_domination {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x)
    (hx1 : x < 1) :
    HasParamRegularity Measure.count Set.univ (Set.Ioi 0) (fun t n ↦ bariczWeight a t x n) ∧
      HasDerivDomination Measure.count Set.univ (Set.Ioi 0)
        (fun t n ↦ bariczWeightRatio a t n * bariczWeight a t x n) := by
  let r := (x + 1) / 2
  have hxr : x < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  let r₁ := (x + r) / 2
  have hxr₁ : x < r₁ := by dsimp [r₁]; linarith
  have hr₁r : r₁ < r := by dsimp [r₁]; linarith
  let r₂ := (r₁ + r) / 2
  have hr₁r₂ : r₁ < r₂ := by dsimp [r₂]; linarith
  have hr₂r : r₂ < r := by dsimp [r₂]; linarith
  have hconv_r : HypergeomConverges 2 1 r := Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hr1⟩⟩
  have hsum_maj : ∀ u v : ℝ, 0 < u → 0 < v →
      Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n) :=
    fun u v hu _ ↦ summable_generalized_of_converges ![a, v]
      (forall_fin_one_pos (add_pos ha hu)) hconv_r
  have hbd_w : ∀ {u v t : ℝ}, 0 < u → t ∈ Set.Icc u v → ∀ n : ℕ,
      bariczWeight a t x n ≤ Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by
    intro u v t hu ht n
    have ht_pos : 0 < t := hu.trans_le ht.1
    rw [bariczWeight_eq_poch a t x n, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := ascPochhammer_eval_mono_local ht_pos ht.2 n
    have h2 : ((ascPochhammer ℝ n).eval (a + t))⁻¹ ≤ ((ascPochhammer ℝ n).eval (a + u))⁻¹ :=
      inv_anti₀ (ascPochhammer_eval_pos_local (add_pos ha hu) n)
        (ascPochhammer_eval_mono_local (add_pos ha hu) (by linarith [ht.1]) n)
    have hbase : 0 ≤ (ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ) := by
      have := ascPochhammer_eval_pos_local ha n
      positivity
    calc ((ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ)) *
          ((ascPochhammer ℝ n).eval t * ((ascPochhammer ℝ n).eval (a + t))⁻¹)
        ≤ ((ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ)) *
            ((ascPochhammer ℝ n).eval v * ((ascPochhammer ℝ n).eval (a + u))⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2
              (inv_nonneg.mpr (ascPochhammer_eval_pos_local (add_pos ha ht_pos) n).le)
              (ascPochhammer_eval_pos_local (ht_pos.trans_le ht.2) n).le) hbase
      _ = (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval v * x ^ n /
            ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (a + u)) := by ring
  have hw : HasParamRegularity Measure.count Set.univ (Set.Ioi 0)
      (fun t n ↦ bariczWeight a t x n) := by
    refine ⟨fun t ht n _ ↦ bariczWeight_pos ha ht hx0 n, fun n _ ↦ ?_, fun t ht ↦ ?_,
      fun u v huv hsub ↦ ?_⟩
    · have heq : EqOn (fun t ↦ Real.log (bariczWeight a t x n))
          (fun t ↦ Real.log ((ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ)) +
            Real.log ((ascPochhammer ℝ n).eval t) -
            Real.log ((ascPochhammer ℝ n).eval (a + t))) (Set.Ioi 0) := by
        intro t ht
        have hp0 : 0 < (ascPochhammer ℝ n).eval a * x ^ n / (n.factorial : ℝ) := by
          have := ascPochhammer_eval_pos_local ha n
          positivity
        have hp1 : 0 < (ascPochhammer ℝ n).eval t := ascPochhammer_eval_pos_local ht n
        have hp2 : 0 < (ascPochhammer ℝ n).eval (a + t) :=
          ascPochhammer_eval_pos_local (add_pos ha ht) n
        dsimp only
        rw [bariczWeight_eq_poch a t x n, ← mul_assoc,
          Real.log_mul (mul_pos hp0 hp1).ne' (inv_ne_zero hp2.ne'),
          Real.log_inv, Real.log_mul hp0.ne' hp1.ne']; ring
      have hp1 : ContDiffOn ℝ 1 (fun t ↦ Real.log ((ascPochhammer ℝ n).eval t)) (Set.Ioi 0) :=
        Real.contDiffOn_log.comp
          (((contDiffOn_ascPochhammer_local n).of_le one_le_two).mono (Set.subset_univ _))
          fun t ht ↦ ascPochhammer_eval_ne_zero_of_pos ht n
      have hp2 : ContDiffOn ℝ 1 (fun t ↦ Real.log ((ascPochhammer ℝ n).eval (a + t)))
          (Set.Ioi 0) :=
        hp1.comp (contDiffOn_const.add contDiffOn_id) fun t ht ↦ add_pos ha ht
      exact ((contDiffOn_const.add hp1).sub hp2).congr heq
    · have hsum := summable_generalized_of_converges ![a, t]
        (forall_fin_one_pos (add_pos ha ht))
        (Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hx1⟩⟩)
      exact (integrable_count_iff.mpr (summable_norm_iff.mpr hsum)).integrableOn
    · have hu : 0 < u := hsub ⟨le_rfl, huv⟩
      have hv : 0 < v := hu.trans_le huv
      obtain ⟨C, _, hC⟩ := exists_nat_mul_pow_le_unit hx0 hxr
      refine ⟨fun n ↦ (2 * C / u) * Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n,
        (integrable_count_iff.mpr (summable_norm_iff.mpr
          ((hsum_maj u v hu hv).mul_left _))).integrableOn,
        ae_of_all _ fun n t ht ↦ ?_⟩
      have ht_pos : 0 < t := hu.trans_le ht.1
      rw [(hasDerivAt_bariczWeight ha ht_pos n).deriv, abs_mul,
        abs_of_pos (bariczWeight_pos ha ht_pos hx0 n)]
      have hw_x_r : Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n * (n : ℝ) ≤
          C * Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n := by
        rw [generalizedCoeff_eq_mul_pow ![a, v] ![a + u] x n,
          generalizedCoeff_eq_mul_pow ![a, v] ![a + u] r n]
        have h0 : 0 ≤ Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n :=
          (generalizedCoeff_pos (forall_fin_two_pos ha hv)
            (forall_fin_one_pos (add_pos ha hu)) zero_lt_one n).le
        calc _ = Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n * ((n : ℝ) * x ^ n) := by ring
          _ ≤ Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n * (C * r ^ n) :=
              mul_le_mul_of_nonneg_left (hC n) h0
          _ = C * (Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n * r ^ n) := by ring
      calc |hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n| * bariczWeight a t x n
          ≤ ((2 / u) * (n : ℝ)) * Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n :=
            mul_le_mul (bariczKernel_abs_le ha hu ht.1 n) (hbd_w hu ht n)
              (bariczWeight_pos ha ht_pos hx0 n).le (by positivity)
        _ = (2 / u) * (Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n * (n : ℝ)) := by ring
        _ ≤ (2 / u) * (C * Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n) :=
            mul_le_mul_of_nonneg_left hw_x_r (by positivity)
        _ = (2 * C / u) * Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n := by ring
  refine ⟨hw, ⟨fun n _ ↦ ?_, fun t ht ↦ ?_, fun u v huv hsub ↦ ?_⟩⟩
  · have heq : EqOn (fun t ↦ bariczWeightRatio a t n * bariczWeight a t x n)
        (fun t ↦ Hypergeometric.generalizedCoeff ![a + 1, t + 1] ![a + t + 1] x n)
        (Set.Ioi 0) := fun t ht ↦ bariczWeightRatio_mul_bariczWeight ha ht n
    have hpoly : ContDiffOn ℝ 1
        (fun t ↦ Hypergeometric.generalizedCoeff ![a + 1, t + 1] ![a + t + 1] x n)
        (Set.Ioi 0) := by
      rw [show (fun t ↦ Hypergeometric.generalizedCoeff ![a + 1, t + 1] ![a + t + 1] x n) =
          fun t ↦ ((ascPochhammer ℝ n).eval (a + 1) * x ^ n / (n.factorial : ℝ)) *
            ((ascPochhammer ℝ n).eval (t + 1) / (ascPochhammer ℝ n).eval (a + t + 1)) from
          funext fun t ↦ by
            rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
      refine contDiffOn_const.mul (ContDiffOn.div ?_ ?_ fun t ht ↦
        ascPochhammer_eval_ne_zero_of_pos (by linarith [Set.mem_Ioi.mp ht]) n)
      · exact ((contDiffOn_ascPochhammer_local n).of_le one_le_two).comp
          (contDiffOn_id.add contDiffOn_const) fun _ _ ↦ trivial
      · exact ((contDiffOn_ascPochhammer_local n).of_le one_le_two).comp
          ((contDiffOn_const.add contDiffOn_id).add contDiffOn_const) fun _ _ ↦ trivial
    exact hpoly.congr heq
  · have hsum := summable_generalized_of_converges ![a + 1, t + 1]
      (forall_fin_one_pos (by linarith [Set.mem_Ioi.mp ht] : 0 < a + t + 1))
      (Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hx1⟩⟩)
    have hcongr : (fun n ↦ bariczWeightRatio a t n * bariczWeight a t x n) =
        fun n ↦ Hypergeometric.generalizedCoeff ![a + 1, t + 1] ![a + t + 1] x n :=
      funext fun n ↦ bariczWeightRatio_mul_bariczWeight ha ht n
    rw [hcongr]; exact (integrable_count_iff.mpr (summable_norm_iff.mpr hsum)).integrableOn
  · have hu : 0 < u := hsub ⟨le_rfl, huv⟩
    have hv : 0 < v := hu.trans_le huv
    obtain ⟨C₁, hC₁_ge, hC₁⟩ := exists_nat_mul_pow_le_unit hx0 hxr₁
    obtain ⟨C₂, hC₂_ge, hC₂⟩ := exists_nat_mul_pow_le_unit (hx0.trans hxr₁) hr₁r₂
    obtain ⟨C₃, hC₃_ge, hC₃⟩ := exists_nat_mul_pow_le_unit ((hx0.trans hxr₁).trans hr₁r₂) hr₂r
    let A_const : ℝ := (a + 1) * (a + 2 * v + 1) / (u ^ 2 * (a + u) ^ 2) +
      2 * ((a + 1) * (v + 1) * (a + v)) / (a * u ^ 2 * (a + u))
    let K_maj : ℝ := 8 * A_const * C₁ * C₂ * C₃
    refine ⟨fun n ↦ K_maj * Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n,
      (integrable_count_iff.mpr (summable_norm_iff.mpr
        ((hsum_maj u v hu hv).mul_left _))).integrableOn,
      ae_of_all _ fun n t ht ↦ ?_⟩
    have ht_pos : 0 < t := hu.trans_le ht.1
    have hcoeff_nn : 0 ≤ Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n :=
      (generalizedCoeff_pos (forall_fin_two_pos ha hv)
        (forall_fin_one_pos (add_pos ha hu)) hx0 n).le
    rw [((hasDerivAt_bariczWeightRatio ha ht_pos n).fun_mul
      (hasDerivAt_bariczWeight ha ht_pos n)).deriv]
    have h1_abs : |(-((n : ℝ) * (a + n) * (a + 2 * t + n)) / (t ^ 2 * (a + t + n) ^ 2)) *
        bariczWeight a t x n| ≤
        ((a + 1) * (a + 2 * v + 1) / (u ^ 2 * (a + u) ^ 2)) * ((n : ℝ) + 1) ^ 3 *
          Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by
      rw [abs_mul, abs_of_pos (bariczWeight_pos ha ht_pos hx0 n), abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * (a + n) * (a + 2 * t + n)),
        abs_of_pos (by positivity : 0 < t ^ 2 * (a + t + n) ^ 2)]
      have hnum_le : (n : ℝ) * (a + n) * (a + 2 * t + n) ≤
          (a + 1) * (a + 2 * v + 1) * ((n : ℝ) + 1) ^ 3 := by
        have h_n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have h_an : a + (n : ℝ) ≤ (a + 1) * ((n : ℝ) + 1) := by
          have : 0 ≤ a * (n : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg n); nlinarith
        have h_atn : a + 2 * t + (n : ℝ) ≤ (a + 2 * v + 1) * ((n : ℝ) + 1) := by
          have hnn : 0 ≤ (a + 2 * v) * (n : ℝ) :=
            mul_nonneg (by positivity) (Nat.cast_nonneg n)
          nlinarith [ht.2]
        calc (n : ℝ) * (a + n) * (a + 2 * t + n)
            ≤ ((n : ℝ) + 1) * ((a + 1) * ((n : ℝ) + 1)) * ((a + 2 * v + 1) * ((n : ℝ) + 1)) :=
              mul_le_mul (mul_le_mul h_n h_an (by positivity) (by positivity)) h_atn
                (by positivity) (by positivity)
          _ = (a + 1) * (a + 2 * v + 1) * ((n : ℝ) + 1) ^ 3 := by ring
      have hden_ge : u ^ 2 * (a + u) ^ 2 ≤ t ^ 2 * (a + t + n) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hu.le ht.1 2)
          (pow_le_pow_left₀ (add_pos ha hu).le (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]) 2)
          (sq_nonneg _) (sq_nonneg _)
      calc _ ≤ ((a + 1) * (a + 2 * v + 1) * ((n : ℝ) + 1) ^ 3 / (u ^ 2 * (a + u) ^ 2)) *
              Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n :=
            mul_le_mul (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge)
              (hbd_w hu ht n) (bariczWeight_pos ha ht_pos hx0 n).le (by positivity)
        _ = ((a + 1) * (a + 2 * v + 1) / (u ^ 2 * (a + u) ^ 2)) * ((n : ℝ) + 1) ^ 3 *
              Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by ring
    have h2_abs : |bariczWeightRatio a t n *
        ((hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n) * bariczWeight a t x n)| ≤
        (2 * ((a + 1) * (v + 1) * (a + v)) / (a * u ^ 2 * (a + u))) * ((n : ℝ) + 1) ^ 3 *
          Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by
      rw [abs_mul, abs_mul, abs_of_pos (bariczWeightRatio_pos ha ht_pos n),
        abs_of_pos (bariczWeight_pos ha ht_pos hx0 n)]
      have hk_le : |hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n| ≤
          (2 / u) * ((n : ℝ) + 1) :=
        (bariczKernel_abs_le ha hu ht.1 n).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h1_le_n1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq_le : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) :=
        le_mul_of_one_le_right (sq_nonneg _) h1_le_n1
      calc bariczWeightRatio a t n *
            (|hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n| * bariczWeight a t x n)
          ≤ (((a + 1) * (v + 1) * (a + v) / (a * u * (a + u))) * ((n : ℝ) + 1)) *
              (((2 / u) * ((n : ℝ) + 1)) *
                Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n) :=
            mul_le_mul (bariczWeightRatio_le_on_Icc ha hu ht n)
              (mul_le_mul hk_le (hbd_w hu ht n)
                (bariczWeight_pos ha ht_pos hx0 n).le (by positivity))
              (mul_nonneg (abs_nonneg _) (bariczWeight_pos ha ht_pos hx0 n).le) (by positivity)
        _ = (2 * ((a + 1) * (v + 1) * (a + v)) / (a * u ^ 2 * (a + u))) * ((n : ℝ) + 1) ^ 2 *
              Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by
            field_simp [ha.ne', hu.ne', (add_pos ha hu).ne']
        _ ≤ (2 * ((a + 1) * (v + 1) * (a + v)) / (a * u ^ 2 * (a + u))) *
              (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1)) *
              Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hcoeff_nn
        _ = (2 * ((a + 1) * (v + 1) * (a + v)) / (a * u ^ 2 * (a + u))) * ((n : ℝ) + 1) ^ 3 *
              Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by ring
    have hcube4 : ((n : ℝ) + 1) ^ 3 ≤ 4 * ((n : ℝ) ^ 3 + 1) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : 0 ≤ ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) := by positivity
      linarith [show 4 * ((n : ℝ) ^ 3 + 1) - ((n : ℝ) + 1) ^ 3 =
        3 * (((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) by ring]
    have hn3 : (n : ℝ) ^ 3 * x ^ n ≤ C₁ * C₂ * C₃ * r ^ n := by
      calc (n : ℝ) ^ 3 * x ^ n = (n : ℝ) * ((n : ℝ) * ((n : ℝ) * x ^ n)) := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) * (C₁ * r₁ ^ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hC₁ n) (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
        _ = C₁ * ((n : ℝ) * ((n : ℝ) * r₁ ^ n)) := by ring
        _ ≤ C₁ * ((n : ℝ) * (C₂ * r₂ ^ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hC₂ n) (Nat.cast_nonneg n)) (by positivity)
        _ = C₁ * C₂ * ((n : ℝ) * r₂ ^ n) := by ring
        _ ≤ C₁ * C₂ * (C₃ * r ^ n) := mul_le_mul_of_nonneg_left (hC₃ n) (by positivity)
        _ = C₁ * C₂ * C₃ * r ^ n := by ring
    have h1_le : 1 * x ^ n ≤ C₁ * C₂ * C₃ * r ^ n := by
      have hx_le : x ^ n ≤ r ^ n := pow_le_pow_left₀ hx0.le hxr.le n
      have hC12 : 1 ≤ C₁ * C₂ := one_le_mul_of_one_le_of_one_le hC₁_ge hC₂_ge
      have hC_ge : 1 ≤ C₁ * C₂ * C₃ := one_le_mul_of_one_le_of_one_le hC12 hC₃_ge
      calc 1 * x ^ n ≤ (C₁ * C₂ * C₃) * r ^ n :=
            mul_le_mul hC_ge hx_le (pow_nonneg hx0.le n) (by linarith)
        _ = C₁ * C₂ * C₃ * r ^ n := by ring
    have hcube_exact : ((n : ℝ) + 1) ^ 3 * x ^ n ≤ 8 * (C₁ * C₂ * C₃ * r ^ n) := by
      calc ((n : ℝ) + 1) ^ 3 * x ^ n
          ≤ (4 * ((n : ℝ) ^ 3 + 1)) * x ^ n :=
            mul_le_mul_of_nonneg_right hcube4 (pow_nonneg hx0.le n)
        _ = 4 * ((n : ℝ) ^ 3 * x ^ n + 1 * x ^ n) := by ring
        _ ≤ 4 * (C₁ * C₂ * C₃ * r ^ n + C₁ * C₂ * C₃ * r ^ n) := by linarith
        _ = 8 * (C₁ * C₂ * C₃ * r ^ n) := by ring
    have hA_nn : 0 ≤ A_const := by dsimp [A_const]; positivity
    have hsum_abs : |(-((n : ℝ) * (a + n) * (a + 2 * t + n)) / (t ^ 2 * (a + t + n) ^ 2)) *
        bariczWeight a t x n +
        bariczWeightRatio a t n *
          ((hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n) * bariczWeight a t x n)| ≤
        A_const * ((n : ℝ) + 1) ^ 3 * Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n := by
      have htri := abs_add_le
        ((-((n : ℝ) * (a + n) * (a + 2 * t + n)) / (t ^ 2 * (a + t + n) ^ 2)) *
          bariczWeight a t x n)
        (bariczWeightRatio a t n *
          ((hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n) * bariczWeight a t x n))
      have hsum_le : |(-((n : ℝ) * (a + n) * (a + 2 * t + n)) / (t ^ 2 * (a + t + n) ^ 2)) *
            bariczWeight a t x n| +
          |bariczWeightRatio a t n *
            ((hypergeomUpperKernel t n - hypergeomUpperKernel (a + t) n) * bariczWeight a t x n)| ≤
          A_const * ((n : ℝ) + 1) ^ 3 * Hypergeometric.generalizedCoeff ![a, v] ![a + u] x n :=
        (add_le_add h1_abs h2_abs).trans_eq (by dsimp [A_const]; ring)
      exact htri.trans hsum_le
    have h0_nn : 0 ≤ Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n :=
      (generalizedCoeff_pos (forall_fin_two_pos ha hv)
        (forall_fin_one_pos (add_pos ha hu)) zero_lt_one n).le
    calc _ ≤ A_const * ((n : ℝ) + 1) ^ 3 *
            (Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n * x ^ n) := by
          rw [← generalizedCoeff_eq_mul_pow]; exact hsum_abs
      _ = A_const * Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n *
            (((n : ℝ) + 1) ^ 3 * x ^ n) := by ring
      _ ≤ A_const * Hypergeometric.generalizedCoeff ![a, v] ![a + u] 1 n *
            (8 * (C₁ * C₂ * C₃ * r ^ n)) :=
          mul_le_mul_of_nonneg_left hcube_exact (mul_nonneg hA_nn h0_nn)
      _ = K_maj * Hypergeometric.generalizedCoeff ![a, v] ![a + u] r n := by
          rw [generalizedCoeff_eq_mul_pow ![a, v] ![a + u] r n]
          dsimp [K_maj]; ring

private lemma bariczWeight_integrable_deriv_ratio {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Integrable (fun n ↦ deriv (fun t ↦ bariczWeightRatio a t n) b)
      (oneParamLaw Measure.count Set.univ
        (fun t n ↦ Hypergeometric.generalizedCoeff ![a, t] ![a + t] x n) b) := by
  obtain ⟨hw, _⟩ := bariczWeight_regularity_and_domination ha hx0 hx1
  let w : ℝ → ℝ → ℕ → ℝ := fun t _ n ↦ bariczWeight a t x n
  have hΦ_pos : 0 < weightIntegral Measure.count Set.univ w b 0 :=
    weightIntegral_pos MeasurableSet.univ (by simp) (hw.integrableOn b hb) (hw.pos b hb)
  refine (integrable_inducedLaw_iff MeasurableSet.univ hΦ_pos
    (fun n _ ↦ (hw.pos b hb n trivial).le)
    (hw.integrableOn b hb).aestronglyMeasurable).mpr ?_
  let r := (x + 1) / 2
  have hxr : x < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hC⟩ := exists_nat_mul_pow_le_unit hx0 hxr
  have hsum_r : Summable (fun n : ℕ ↦ bariczWeight a b r n) :=
    summable_generalized_of_converges ![a, b] (forall_fin_one_pos (add_pos ha hb))
      (Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hr1⟩⟩)
  refine (integrable_count_iff.mpr ?_).integrableOn
  refine (hsum_r.mul_left ((2 / b ^ 2) * C)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bariczWeight_pos ha hb hx0 n),
    deriv_bariczWeightRatio_eq ha hb n, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * (a + n) * (a + 2 * b + n)),
    abs_of_pos (by positivity : 0 < b ^ 2 * (a + b + n) ^ 2)]
  have hnum_le : (a + (n : ℝ)) * (a + 2 * b + (n : ℝ)) ≤ 2 * (a + b + (n : ℝ)) ^ 2 := by
    have h1 : a + (n : ℝ) ≤ a + b + (n : ℝ) := by linarith
    have h2 : a + 2 * b + (n : ℝ) ≤ 2 * (a + b + (n : ℝ)) := by linarith
    calc (a + (n : ℝ)) * (a + 2 * b + (n : ℝ))
        ≤ (a + b + (n : ℝ)) * (2 * (a + b + (n : ℝ))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * (a + b + (n : ℝ)) ^ 2 := by ring
  have hrat_le : (n : ℝ) * (a + n) * (a + 2 * b + n) / (b ^ 2 * (a + b + n) ^ 2) ≤
      (2 / b ^ 2) * (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (n : ℝ) * (a + n) * (a + 2 * b + n) = (n : ℝ) * ((a + n) * (a + 2 * b + n)) := by ring
      _ ≤ (n : ℝ) * (2 * (a + b + n) ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg n)
      _ = (2 / b ^ 2) * (n : ℝ) * (b ^ 2 * (a + b + n) ^ 2) := by field_simp [hb.ne']
  have hw_x_r : bariczWeight a b x n * (n : ℝ) ≤ C * bariczWeight a b r n := by
    simp only [bariczWeight]
    rw [generalizedCoeff_eq_mul_pow ![a, b] ![a + b] x n,
      generalizedCoeff_eq_mul_pow ![a, b] ![a + b] r n]
    have h0 : 0 ≤ Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n :=
      (generalizedCoeff_pos (forall_fin_two_pos ha hb)
        (forall_fin_one_pos (add_pos ha hb)) zero_lt_one n).le
    calc _ = Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n * ((n : ℝ) * x ^ n) := by ring
      _ ≤ Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left (hC n) h0
      _ = C * (Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n * r ^ n) := by ring
  calc (n : ℝ) * (a + n) * (a + 2 * b + n) / (b ^ 2 * (a + b + n) ^ 2) * bariczWeight a b x n
      ≤ ((2 / b ^ 2) * (n : ℝ)) * bariczWeight a b x n :=
        mul_le_mul_of_nonneg_right hrat_le (bariczWeight_pos ha hb hx0 n).le
    _ = (2 / b ^ 2) * (bariczWeight a b x n * (n : ℝ)) := by ring
    _ ≤ (2 / b ^ 2) * (C * bariczWeight a b r n) :=
        mul_le_mul_of_nonneg_left hw_x_r (by positivity)
    _ = (2 / b ^ 2) * C * bariczWeight a b r n := by ring

/-- Covariance-plus-expectation decomposition of $\partial_b R(x)$ (§3.4):
$\partial_b R(x) = \mathbb{E}_{P_x}[\partial_b \ell(N)] + \mathrm{Cov}_{P_x}(\ell(N), K_b(N))$. -/
theorem deriv_zeroBalancedGaussQuotient_eq_add_covariance {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let P := oneParamLaw Measure.count Set.univ
      (fun t n ↦ Hypergeometric.generalizedCoeff ![a, t] ![a + t] x n) b
    deriv (fun t ↦ zeroBalancedGaussQuotient a t x) b =
      (∫ n, deriv (fun t ↦ bariczWeightRatio a t n) b ∂P) +
        cov[bariczWeightRatio a b,
          fun n ↦ hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n; P] := by
  dsimp only
  obtain ⟨hw, hhw⟩ := bariczWeight_regularity_and_domination ha hx0 hx1
  let w : ℝ → ℝ → ℕ → ℝ := fun t _ n ↦ bariczWeight a t x n
  have hΦ_pos : 0 < weightIntegral Measure.count Set.univ w b 0 :=
    weightIntegral_pos MeasurableSet.univ (by simp) (hw.integrableOn b hb) (hw.pos b hb)
  have hh_int : Integrable (bariczWeightRatio a b) (inducedLaw Measure.count Set.univ w b 0) :=
    (integrable_inducedLaw_iff MeasurableSet.univ hΦ_pos
      (fun n _ ↦ (hw.pos b hb n trivial).le) (hw.integrableOn b hb).aestronglyMeasurable).mpr
      (hhw.integrableOn b hb)
  have hdh_int : Integrable (fun n ↦ deriv (fun t ↦ bariczWeightRatio a t n) b)
      (inducedLaw Measure.count Set.univ w b 0) :=
    bariczWeight_integrable_deriv_ratio ha hb hx0 hx1
  have hres := deriv_integral_inducedLaw_eq_add_covariance MeasurableSet.univ (by simp)
    isOpen_Ioi hw hhw hb (fun n _ ↦ (hasDerivAt_bariczWeightRatio ha hb n).differentiableAt)
    hh_int hdh_int
  have hev :
      (fun t ↦ ∫ n, bariczWeightRatio a t n ∂(inducedLaw Measure.count Set.univ w t 0)) =ᶠ[𝓝 b]
      fun t ↦ zeroBalancedGaussQuotient a t x := by
    filter_upwards [isOpen_Ioi.mem_nhds hb] with t ht
    exact (zeroBalancedGaussQuotient_eq_integral ha ht hx0 hx1).symm
  have hker : lambdaKernel w b 0 =
      fun n ↦ hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n :=
    funext (oneParamKernel_bariczWeight_eq ha hb hx0)
  change deriv (fun t ↦ ∫ n, bariczWeightRatio a t n ∂(inducedLaw Measure.count Set.univ w t 0))
      b = (∫ n, deriv (fun t ↦ bariczWeightRatio a t n) b
        ∂(inducedLaw Measure.count Set.univ w b 0)) +
      cov[bariczWeightRatio a b, lambdaKernel w b 0; inducedLaw Measure.count Set.univ w b 0]
    at hres
  rw [hev.deriv_eq, hker] at hres
  exact hres

/-- Strict negativity of the expected weight-ratio derivative
$\mathbb{E}_{P_x}[\partial_b \ell(N)] < 0$ for $a, b > 0$ and $0 < x < 1$ (§3.4). -/
theorem integral_deriv_bariczWeightRatio_nonpos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let P := oneParamLaw Measure.count Set.univ
      (fun t n ↦ Hypergeometric.generalizedCoeff ![a, t] ![a + t] x n) b
    IsProbabilityMeasure P ∧ (∫ n, deriv (fun t ↦ bariczWeightRatio a t n) b ∂P) < 0 := by
  dsimp only
  obtain ⟨hw, _⟩ := bariczWeight_regularity_and_domination ha hx0 hx1
  let w : ℝ → ℝ → ℕ → ℝ := fun t _ n ↦ bariczWeight a t x n
  have hΦ_pos : 0 < weightIntegral Measure.count Set.univ w b 0 :=
    weightIntegral_pos MeasurableSet.univ (by simp) (hw.integrableOn b hb) (hw.pos b hb)
  have hprob : IsProbabilityMeasure (inducedLaw Measure.count Set.univ w b 0) :=
    isProbabilityMeasure_inducedLaw MeasurableSet.univ (hw.integrableOn b hb) hΦ_pos
      (fun n _ ↦ (hw.pos b hb n trivial).le)
  have hdh_int : Integrable (fun n ↦ deriv (fun t ↦ bariczWeightRatio a t n) b)
      (inducedLaw Measure.count Set.univ w b 0) :=
    bariczWeight_integrable_deriv_ratio ha hb hx0 hx1
  let g : ℕ → ℝ := fun n ↦ -deriv (fun t ↦ bariczWeightRatio a t n) b
  have hg_nn : 0 ≤ g := fun n ↦ neg_nonneg.mpr (deriv_bariczWeightRatio_nonpos ha hb n)
  have hg_int_nn : 0 ≤ ∫ n, g n ∂(inducedLaw Measure.count Set.univ w b 0) := integral_nonneg hg_nn
  have hg_ne : (∫ n, g n ∂(inducedLaw Measure.count Set.univ w b 0)) ≠ 0 := by
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg hg_nn hdh_int.neg).mp h0
    have hnull : (inducedLaw Measure.count Set.univ w b 0) {n | g n ≠ 0} = 0 := ae_iff.mp hae
    have hg1 : g 1 ≠ 0 := by
      dsimp only [g]
      rw [deriv_bariczWeightRatio_eq ha hb 1, neg_div, neg_neg]
      positivity
    have h1_supp : 1 ∈ (inducedLaw Measure.count Set.univ w b 0).support :=
      mem_support_inducedLaw_count trivial hΦ_pos (bariczWeight_pos ha hb hx0 1)
    have h1_pos : 0 < (inducedLaw Measure.count Set.univ w b 0) ({1} : Set ℕ) :=
      (Measure.mem_support_iff_forall 1).mp h1_supp {1} (isOpen_discrete _ |>.mem_nhds rfl)
    have hsub : ({1} : Set ℕ) ⊆ {n | g n ≠ 0} := fun n hn ↦ by rwa [mem_singleton_iff.mp hn]
    exact h1_pos.ne' (measure_mono_null hsub hnull)
  have hg_pos : 0 < ∫ n, g n ∂(inducedLaw Measure.count Set.univ w b 0) :=
    lt_of_le_of_ne hg_int_nn hg_ne.symm
  have hP_eq : oneParamLaw Measure.count Set.univ
      (fun t n ↦ Hypergeometric.generalizedCoeff ![a, t] ![a + t] x n) b =
      inducedLaw Measure.count Set.univ w b 0 := by
    rw [oneParamLaw_def]; rfl
  rw [hP_eq]
  refine ⟨hprob, ?_⟩
  have hneg : -(∫ n, deriv (fun t ↦ bariczWeightRatio a t n) b
      ∂(inducedLaw Measure.count Set.univ w b 0)) =
      ∫ n, g n ∂(inducedLaw Measure.count Set.univ w b 0) :=
    (integral_neg (fun n ↦ deriv (fun t ↦ bariczWeightRatio a t n) b)).symm
  linarith [hg_pos, hneg]

/-- Strict positivity of the covariance term $\mathrm{Cov}_{P_x}(\ell(N), K_b(N)) > 0$ for
$a, b > 0$ and $0 < x < 1$ (§3.4). -/
theorem covariance_bariczWeightRatio_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let P := oneParamLaw Measure.count Set.univ
      (fun t n ↦ Hypergeometric.generalizedCoeff ![a, t] ![a + t] x n) b
    0 < cov[bariczWeightRatio a b,
      fun n ↦ hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n; P] := by
  dsimp only
  obtain ⟨hw, hhw⟩ := bariczWeight_regularity_and_domination ha hx0 hx1
  let w : ℝ → ℝ → ℕ → ℝ := fun t _ n ↦ bariczWeight a t x n
  rw [oneParamLaw_def]
  change 0 < cov[bariczWeightRatio a b,
    fun n ↦ hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n;
    inducedLaw Measure.count Set.univ w b 0]
  have hΦ_pos : 0 < weightIntegral Measure.count Set.univ w b 0 :=
    weightIntegral_pos MeasurableSet.univ (by simp) (hw.integrableOn b hb) (hw.pos b hb)
  have : IsProbabilityMeasure (inducedLaw Measure.count Set.univ w b 0) :=
    isProbabilityMeasure_inducedLaw MeasurableSet.univ (hw.integrableOn b hb) hΦ_pos
      (fun n _ ↦ (hw.pos b hb n trivial).le)
  have hh_int : Integrable (bariczWeightRatio a b) (inducedLaw Measure.count Set.univ w b 0) :=
    (integrable_inducedLaw_iff MeasurableSet.univ hΦ_pos
      (fun n _ ↦ (hw.pos b hb n trivial).le) (hw.integrableOn b hb).aestronglyMeasurable).mpr
      (hhw.integrableOn b hb)
  have hK_int : Integrable (lambdaKernel w b 0) (inducedLaw Measure.count Set.univ w b 0) :=
    integrable_lambdaKernel_inducedLaw MeasurableSet.univ (by simp) isOpen_Ioi hw hb
  have hker : lambdaKernel w b 0 =
      fun n ↦ hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n :=
    funext (oneParamKernel_bariczWeight_eq ha hb hx0)
  rw [hker] at hK_int
  have hprod_int : Integrable
      (fun n ↦ bariczWeightRatio a b n *
        (hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n))
      (inducedLaw Measure.count Set.univ w b 0) := by
    refine (integrable_inducedLaw_iff MeasurableSet.univ hΦ_pos
      (fun n _ ↦ (hw.pos b hb n trivial).le)
      (hw.integrableOn b hb).aestronglyMeasurable).mpr ?_
    let r := (x + 1) / 2
    have hxr : x < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    let r₁ := (x + r) / 2
    have hxr₁ : x < r₁ := by dsimp [r₁]; linarith
    have hr₁r : r₁ < r := by dsimp [r₁]; linarith
    obtain ⟨C₁, hC₁_ge, hC₁⟩ := exists_nat_mul_pow_le_unit hx0 hxr₁
    obtain ⟨C₂, hC₂_ge, hC₂⟩ := exists_nat_mul_pow_le_unit (hx0.trans hxr₁) hr₁r
    let B := ((a + 1) * (b + 1) * (a + b) / (a * b * (a + b))) * (2 / b)
    have hsum_r : Summable (fun n : ℕ ↦ bariczWeight a b r n) :=
      summable_generalized_of_converges ![a, b] (forall_fin_one_pos (add_pos ha hb))
        (Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hr1⟩⟩)
    refine (integrable_count_iff.mpr ?_).integrableOn
    refine (hsum_r.mul_left (4 * B * C₁ * C₂)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bariczWeightRatio_pos ha hb n),
      abs_of_pos (bariczWeight_pos ha hb hx0 n)]
    have hrat := bariczWeightRatio_le_on_Icc ha hb (Set.left_mem_Icc.mpr le_rfl) n
    have hk := (bariczKernel_abs_le ha hb le_rfl n).trans
      (mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) (by positivity))
    have hquad : ((n : ℝ) + 1) ^ 2 ≤ 2 * ((n : ℝ) ^ 2 + 1) := by
      have : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _; nlinarith
    have hquad_pow : ((n : ℝ) + 1) ^ 2 * x ^ n ≤ 4 * (C₁ * C₂ * r ^ n) := by
      have hn2 : (n : ℝ) ^ 2 * x ^ n ≤ C₁ * C₂ * r ^ n := by
        calc (n : ℝ) ^ 2 * x ^ n = (n : ℝ) * ((n : ℝ) * x ^ n) := by ring
          _ ≤ (n : ℝ) * (C₁ * r₁ ^ n) :=
              mul_le_mul_of_nonneg_left (hC₁ n) (Nat.cast_nonneg n)
          _ = C₁ * ((n : ℝ) * r₁ ^ n) := by ring
          _ ≤ C₁ * (C₂ * r ^ n) := mul_le_mul_of_nonneg_left (hC₂ n) (by positivity)
          _ = C₁ * C₂ * r ^ n := by ring
      have h1_le : 1 * x ^ n ≤ C₁ * C₂ * r ^ n := by
        have hx_le : x ^ n ≤ r ^ n := pow_le_pow_left₀ hx0.le hxr.le n
        have hC_ge : 1 ≤ C₁ * C₂ := one_le_mul_of_one_le_of_one_le hC₁_ge hC₂_ge
        calc 1 * x ^ n ≤ (C₁ * C₂) * r ^ n :=
              mul_le_mul hC_ge hx_le (pow_nonneg hx0.le n) (by linarith)
          _ = C₁ * C₂ * r ^ n := by ring
      calc ((n : ℝ) + 1) ^ 2 * x ^ n ≤ (2 * ((n : ℝ) ^ 2 + 1)) * x ^ n :=
            mul_le_mul_of_nonneg_right hquad (pow_nonneg hx0.le n)
        _ = 2 * ((n : ℝ) ^ 2 * x ^ n + 1 * x ^ n) := by ring
        _ ≤ 2 * (C₁ * C₂ * r ^ n + C₁ * C₂ * r ^ n) := by linarith
        _ = 4 * (C₁ * C₂ * r ^ n) := by ring
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have h0_nn : 0 ≤ Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n :=
      (generalizedCoeff_pos (forall_fin_two_pos ha hb)
        (forall_fin_one_pos (add_pos ha hb)) zero_lt_one n).le
    calc bariczWeightRatio a b n *
          |hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n| * bariczWeight a b x n
        ≤ (B * ((n : ℝ) + 1) ^ 2) * bariczWeight a b x n := by
          have : bariczWeightRatio a b n *
              |hypergeomUpperKernel b n - hypergeomUpperKernel (a + b) n| ≤
              B * ((n : ℝ) + 1) ^ 2 := by
            calc _ ≤ (((a + 1) * (b + 1) * (a + b) / (a * b * (a + b))) * ((n : ℝ) + 1)) *
                    ((2 / b) * ((n : ℝ) + 1)) :=
                  mul_le_mul hrat hk (abs_nonneg _) (by positivity)
              _ = B * ((n : ℝ) + 1) ^ 2 := by dsimp [B]; ring
          exact mul_le_mul_of_nonneg_right this (bariczWeight_pos ha hb hx0 n).le
      _ = B * Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n *
            (((n : ℝ) + 1) ^ 2 * x ^ n) := by
          rw [bariczWeight, generalizedCoeff_eq_mul_pow ![a, b] ![a + b] x n]; ring
      _ ≤ B * Hypergeometric.generalizedCoeff ![a, b] ![a + b] 1 n *
            (4 * (C₁ * C₂ * r ^ n)) :=
          mul_le_mul_of_nonneg_left hquad_pow (mul_nonneg hB_nn h0_nn)
      _ = 4 * B * C₁ * C₂ * bariczWeight a b r n := by
          rw [bariczWeight, generalizedCoeff_eq_mul_pow ![a, b] ![a + b] r n]; ring
  have hsupp : (inducedLaw Measure.count Set.univ w b 0).support.Nontrivial :=
    ⟨0, mem_support_inducedLaw_count trivial hΦ_pos (hw.pos b hb 0 trivial),
      1, mem_support_inducedLaw_count trivial hΦ_pos (hw.pos b hb 1 trivial), Nat.zero_ne_one⟩
  have hcov := chebyshev_covariance_pos MeasurableSet.univ
    (inducedLaw_compl_eq_zero MeasurableSet.univ w b 0)
    hh_int hK_int hprod_int (Or.inl (strictMonoOn_bariczWeightRatio ha hb))
    (Or.inl (strictMonoOn_bariczKernel ha hb)) hsupp
  rw [monotonicitySignOn_of_strictMonoOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
      (strictMonoOn_bariczWeightRatio ha hb),
    monotonicitySignOn_of_strictMonoOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
      (strictMonoOn_bariczKernel ha hb),
    one_mul, one_mul] at hcov
  exact hcov

/-! ### 4. Leading-Order Expansion at $x = 0$ and Failure of Baricz's Conjecture -/

private lemma hasDerivAt_gauss_shift_coeff {u v s₁ t : ℝ} (_hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (hs₁ : 0 ≤ s₁) (n : ℕ) :
    HasDerivAt (fun s ↦ Hypergeometric.generalizedCoeff ![u, s + s₁] ![v + s] 1 n)
      ((hypergeomUpperKernel (t + s₁) n - hypergeomUpperKernel (v + t) n) *
        Hypergeometric.generalizedCoeff ![u, t + s₁] ![v + t] 1 n) t := by
  have hts : 0 < t + s₁ := by linarith
  have hvt : 0 < v + t := by linarith
  have hrew : ∀ s : ℝ, Hypergeometric.generalizedCoeff ![u, s + s₁] ![v + s] 1 n =
      ((ascPochhammer ℝ n).eval u / (n.factorial : ℝ)) *
        ((ascPochhammer ℝ n).eval (s + s₁) * ((ascPochhammer ℝ n).eval (v + s))⁻¹) := fun s ↦ by
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]; ring
  rw [funext hrew, hrew t]
  have hd1 : HasDerivAt (fun s ↦ (ascPochhammer ℝ n).eval (s + s₁))
      ((ascPochhammer ℝ n).eval (t + s₁) * hypergeomUpperKernel (t + s₁) n) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_ascPochhammer hts n).comp t ((hasDerivAt_id' t).add_const s₁)
  have hd2 : HasDerivAt (fun s ↦ ((ascPochhammer ℝ n).eval (v + s))⁻¹)
      (((ascPochhammer ℝ n).eval (v + t))⁻¹ * (-hypergeomUpperKernel (v + t) n)) t := by
    simpa [Function.comp_def, hypergeomLowerKernel_eq_neg_upper] using
      (hasDerivAt_inv_ascPochhammer hvt n).comp t ((hasDerivAt_id' t).const_add v)
  refine ((hd1.fun_mul hd2).const_mul
    ((ascPochhammer ℝ n).eval u / (n.factorial : ℝ))).congr_deriv ?_
  ring

private lemma gauss_shift_coeff_le {u v s₁ u₀ v₀ t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu₀ : 0 < u₀) (hs₁ : 0 ≤ s₁) (ht : t ∈ Set.Icc u₀ v₀) (n : ℕ) :
    0 ≤ Hypergeometric.generalizedCoeff ![u, t + s₁] ![v + t] 1 n ∧
      Hypergeometric.generalizedCoeff ![u, t + s₁] ![v + t] 1 n ≤
        Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] 1 n := by
  have ht_pos : 0 < t := hu₀.trans_le ht.1
  have h0 : 0 ≤ Hypergeometric.generalizedCoeff ![u, t + s₁] ![v + t] 1 n :=
    (generalizedCoeff_pos (forall_fin_two_pos hu (add_pos_of_pos_of_nonneg ht_pos hs₁))
      (forall_fin_one_pos (add_pos hv ht_pos)) zero_lt_one n).le
  refine ⟨h0, ?_⟩
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  have h1 := ascPochhammer_eval_mono_local (by linarith : 0 < t + s₁)
    (by linarith [ht.2] : t + s₁ ≤ v₀ + s₁) n
  have h2 : ((ascPochhammer ℝ n).eval (v + t))⁻¹ ≤ ((ascPochhammer ℝ n).eval (v + u₀))⁻¹ :=
    inv_anti₀ (ascPochhammer_eval_pos_local (by linarith) n)
      (ascPochhammer_eval_mono_local (by linarith) (by linarith [ht.1]) n)
  have hbase : 0 ≤ (ascPochhammer ℝ n).eval u / (n.factorial : ℝ) := by
    have := ascPochhammer_eval_pos_local hu n
    positivity
  calc (ascPochhammer ℝ n).eval u * (ascPochhammer ℝ n).eval (t + s₁) /
        ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (v + t))
      = ((ascPochhammer ℝ n).eval u / (n.factorial : ℝ)) *
          ((ascPochhammer ℝ n).eval (t + s₁) * ((ascPochhammer ℝ n).eval (v + t))⁻¹) := by ring
    _ ≤ ((ascPochhammer ℝ n).eval u / (n.factorial : ℝ)) *
          ((ascPochhammer ℝ n).eval (v₀ + s₁) * ((ascPochhammer ℝ n).eval (v + u₀))⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2
            (inv_nonneg.mpr (ascPochhammer_eval_pos_local (add_pos hv ht_pos) n).le)
            (ascPochhammer_eval_pos_local (by linarith [ht.1, ht.2] : 0 < v₀ + s₁) n).le) hbase
    _ = (ascPochhammer ℝ n).eval u * (ascPochhammer ℝ n).eval (v₀ + s₁) /
          ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (v + u₀)) := by ring

private lemma gauss_shift_ker_le {u₀ v₀ s₁ v t : ℝ} (hu₀ : 0 < u₀) (hs₁ : 0 ≤ s₁) (hv : 0 < v)
    (ht : t ∈ Set.Icc u₀ v₀) (n : ℕ) :
    |hypergeomUpperKernel (t + s₁) n - hypergeomUpperKernel (v + t) n| ≤ (2 / u₀) * (n : ℝ) := by
  have hle : ∀ {s : ℝ}, u₀ ≤ s →
      0 ≤ hypergeomUpperKernel s n ∧ hypergeomUpperKernel s n ≤ (n : ℝ) / u₀ := by
    intro s hs
    rw [hypergeomUpperKernel_eq_sum_inv (hu₀.trans_le hs) n]
    refine ⟨Finset.sum_nonneg fun k _ ↦ by have := (hu₀.trans_le hs).le; positivity, ?_⟩
    calc ∑ k ∈ Finset.range n, 1 / (s + k)
        ≤ ∑ _k ∈ Finset.range n, (1 / u₀) :=
          Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le hu₀
            (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = (n : ℝ) / u₀ := by simp [div_eq_mul_inv]
  obtain ⟨_, h1b⟩ := hle (by linarith [ht.1] : u₀ ≤ t + s₁)
  obtain ⟨_, h2b⟩ := hle (by linarith [ht.1] : u₀ ≤ v + t)
  have h2eq : (2 / u₀) * (n : ℝ) = (n : ℝ) / u₀ + (n : ℝ) / u₀ := by ring
  rw [abs_le]
  constructor <;> linarith

private lemma gauss_shift_tail_props {u v s₁ b : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b)
    (hs₁ : 0 ≤ s₁) :
    (∀ x ∈ Metric.ball (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun t ↦ ordinaryHypergeometric u (t + s₁) (v + t) x) b) ∧
    HasDerivAt (fun x ↦ deriv (fun t ↦ ordinaryHypergeometric u (t + s₁) (v + t) x) b)
      (u * (v - s₁) / (v + b) ^ 2) 0 := by
  let coeff : ℝ → ℕ → ℝ := fun t n ↦ Hypergeometric.generalizedCoeff ![u, t + s₁] ![v + t] 1 n
  let tail : ℝ → ℝ → ℝ := fun t x ↦ ∑' m : ℕ, coeff t (m + 2) * x ^ m
  let u₀ := b / 2
  let v₀ := b + 1
  have hu₀ : 0 < u₀ := half_pos hb
  have hv₀ : 0 < v₀ := by dsimp [v₀]; linarith
  let maj1 : ℕ → ℝ := fun n ↦ Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] 1 n
  have ha_pos_maj : ∀ i : Fin 2, 0 < (![u, v₀ + s₁] : Fin 2 → ℝ) i :=
    forall_fin_two_pos hu (by dsimp [v₀]; linarith)
  have hb_pos_maj : ∀ j : Fin 1, 0 < (![v + u₀] : Fin 1 → ℝ) j :=
    forall_fin_one_pos (by dsimp [u₀]; linarith)
  have hmaj1_nn : ∀ n : ℕ, 0 ≤ maj1 n := fun n ↦
    (generalizedCoeff_pos ha_pos_maj hb_pos_maj zero_lt_one n).le
  have hmaj34_nn : ∀ n : ℕ,
      0 ≤ Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) n := fun n ↦
    (generalizedCoeff_pos ha_pos_maj hb_pos_maj (by norm_num : (0 : ℝ) < 3 / 4) n).le
  obtain ⟨C, _, hC⟩ := exists_nat_mul_pow_le_unit (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  have hC_nn : 0 ≤ C := by
    have hC0 := hC 0
    have hp0 : (3 / 4 : ℝ) ^ 0 = 1 := pow_zero _
    linarith
  let M : ℕ → ℝ := fun m ↦ (4 + 8 / u₀) * C *
    Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)
  have hM_nn : ∀ m : ℕ, 0 ≤ M m := fun m ↦
    mul_nonneg (mul_nonneg (by positivity) hC_nn) (hmaj34_nn (m + 2))
  have hM_sum : Summable M := by
    have hs := summable_generalized_of_converges ![u, v₀ + s₁] hb_pos_maj
      (x := (3 / 4 : ℝ)) (Or.inr ⟨rfl, by norm_num⟩)
    exact ((summable_nat_add_iff 2).mpr hs).mul_left _
  let δ : ℝ := min (b / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hb) (by norm_num)
  have hball_sub : Metric.ball b δ ⊆ Set.Icc u₀ v₀ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have h1 : δ ≤ b / 2 := min_le_left _ _
    have h2 : δ ≤ 1 / 2 := min_le_right _ _
    dsimp [u₀, v₀]; constructor <;> linarith
  have hb_mem_Icc : b ∈ Set.Icc u₀ v₀ := hball_sub (Metric.mem_ball_self hδ)
  have htail_props : ∀ x ∈ Metric.ball (0 : ℝ) (1 / 2),
      HasDerivAt (fun t ↦ tail t x) (∑' m : ℕ, deriv (fun s ↦ coeff s (m + 2)) b * x ^ m) b ∧
      |deriv (fun t ↦ tail t x) b| ≤ ∑' m : ℕ, M m := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    have hpow_le : ∀ m : ℕ, |x| ^ m ≤ (1 / 2 : ℝ) ^ m := fun m ↦
      pow_le_pow_left₀ (abs_nonneg x) hx.le m
    have hmaj_scale : ∀ (m : ℕ) {c : ℝ}, 0 ≤ c →
        ((m + 2 : ℕ) : ℝ) * c * (1 / 2 : ℝ) ^ m ≤ 4 * C * (c * (3 / 4 : ℝ) ^ (m + 2)) := by
      intro m c hc_nn
      have hpow4 : (1 / 2 : ℝ) ^ m = 4 * (1 / 2 : ℝ) ^ (m + 2) := by rw [pow_add]; norm_num; ring
      have hmul_le : c * (((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) ≤
          c * (C * (3 / 4 : ℝ) ^ (m + 2)) := mul_le_mul_of_nonneg_left (hC (m + 2)) hc_nn
      calc ((m + 2 : ℕ) : ℝ) * c * (1 / 2 : ℝ) ^ m
          = 4 * (c * (((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 2))) := by rw [hpow4]; ring
        _ ≤ 4 * (c * (C * (3 / 4 : ℝ) ^ (m + 2))) := mul_le_mul_of_nonneg_left hmul_le (by norm_num)
        _ = 4 * C * (c * (3 / 4 : ℝ) ^ (m + 2)) := by ring
    have hscale_maj : ∀ m : ℕ, ((m + 2 : ℕ) : ℝ) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m ≤
        4 * C * Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2) := by
      intro m
      calc ((m + 2 : ℕ) : ℝ) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m
          ≤ 4 * C * (maj1 (m + 2) * (3 / 4 : ℝ) ^ (m + 2)) := hmaj_scale m (hmaj1_nn (m + 2))
        _ = 4 * C * Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2) := by
            rw [← generalizedCoeff_eq_mul_pow ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)]
    have hderiv_maj : ∀ {t : ℝ}, t ∈ Set.Icc u₀ v₀ → ∀ m : ℕ,
        ‖deriv (fun s ↦ coeff s (m + 2)) t * x ^ m‖ ≤ M m := by
      intro t htIcc m
      have ht_pos : 0 < t := hu₀.trans_le htIcc.1
      have hbd := gauss_shift_coeff_le hu hv hu₀ hs₁ htIcc (m + 2)
      have hker := gauss_shift_ker_le hu₀ hs₁ hv htIcc (m + 2)
      rw [(hasDerivAt_gauss_shift_coeff hu hv ht_pos hs₁ (m + 2)).deriv, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_pow, abs_of_nonneg hbd.1]
      have hstep : |hypergeomUpperKernel (t + s₁) (m + 2) - hypergeomUpperKernel (v + t) (m + 2)| *
          coeff t (m + 2) * |x| ^ m ≤
          (2 / u₀) * (((m + 2 : ℕ) : ℝ) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m) := by
        calc _ ≤ ((2 / u₀) * ((m + 2 : ℕ) : ℝ)) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul (mul_le_mul hker hbd.2 hbd.1 (by positivity))
                (hpow_le m) (pow_nonneg (abs_nonneg x) m)
                (mul_nonneg (by positivity) (hmaj1_nn (m + 2)))
          _ = (2 / u₀) * (((m + 2 : ℕ) : ℝ) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m) := by ring
      have hterm_nn : 0 ≤ C *
          Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2) :=
        mul_nonneg hC_nn (hmaj34_nn (m + 2))
      calc _ ≤ (2 / u₀) * (4 * C *
              Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)) :=
            hstep.trans (mul_le_mul_of_nonneg_left (hscale_maj m) (by positivity))
        _ = (8 / u₀) * (C *
              Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)) := by ring
        _ ≤ (4 + 8 / u₀) * (C *
              Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) hterm_nn
        _ = M m := by dsimp [M]; ring
    have hbound0 : Summable fun m : ℕ ↦ ‖coeff b (m + 2) * x ^ m‖ := by
      refine hM_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hbd := gauss_shift_coeff_le hu hv hu₀ hs₁ hb_mem_Icc (m + 2)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hbd.1]
      have h1_le : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      have hstep : coeff b (m + 2) * |x| ^ m ≤
          ((m + 2 : ℕ) : ℝ) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m := by
        calc coeff b (m + 2) * |x| ^ m
            ≤ maj1 (m + 2) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul hbd.2 (hpow_le m) (pow_nonneg (abs_nonneg x) m) (hmaj1_nn (m + 2))
          _ ≤ ((m + 2 : ℕ) : ℝ) * maj1 (m + 2) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_left (hmaj1_nn (m + 2)) h1_le) (by positivity)
      have hterm_nn : 0 ≤ C *
          Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2) :=
        mul_nonneg hC_nn (hmaj34_nn (m + 2))
      calc coeff b (m + 2) * |x| ^ m
          ≤ 4 * C * Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2) :=
            hstep.trans (hscale_maj m)
        _ = 4 * (C * Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)) :=
            by ring
        _ ≤ (4 + 8 / u₀) *
              (C * Hypergeometric.generalizedCoeff ![u, v₀ + s₁] ![v + u₀] (3 / 4) (m + 2)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hterm_nn
        _ = M m := by dsimp [M]; ring
    have hf_deriv : ∀ m : ℕ, ∀ t ∈ Metric.ball b δ,
        HasDerivAt (fun s ↦ coeff s (m + 2) * x ^ m)
          (deriv (fun s ↦ coeff s (m + 2)) t * x ^ m) t := fun m t ht ↦
      (hasDerivAt_gauss_shift_coeff hu hv (hu₀.trans_le (hball_sub ht).1) hs₁
        (m + 2)).differentiableAt.hasDerivAt.mul_const (x ^ m)
    have hhas := hasDerivAt_tsum_of_isPreconnected (u := M) hM_sum Metric.isOpen_ball
      (convex_ball b δ).isPreconnected hf_deriv (fun m t ht ↦ hderiv_maj (hball_sub ht) m)
      (Metric.mem_ball_self hδ) hbound0.of_norm (Metric.mem_ball_self hδ)
    refine ⟨hhas, ?_⟩
    rw [hhas.deriv]
    have hsum_term : Summable (fun m : ℕ ↦ ‖deriv (fun s ↦ coeff s (m + 2)) b * x ^ m‖) :=
      hM_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hderiv_maj hb_mem_Icc)
    exact (norm_tsum_le_tsum_norm hsum_term).trans
      (hsum_term.tsum_le_tsum (hderiv_maj hb_mem_Icc) hM_sum)
  have hsplit_deriv : ∀ x ∈ Metric.ball (0 : ℝ) (1 / 2),
      HasDerivAt (fun t ↦ ordinaryHypergeometric u (t + s₁) (v + t) x)
        ((u * (v - s₁) / (v + b) ^ 2) * x + x ^ 2 * deriv (fun s ↦ tail s x) b) b := by
    intro x hx
    have hx_abs : |x| < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hev : (fun t ↦ ordinaryHypergeometric u (t + s₁) (v + t) x) =ᶠ[𝓝 b]
        fun t ↦ 1 + (u * (t + s₁) / (v + t)) * x + x ^ 2 * tail t x := by
      filter_upwards [isOpen_Ioi.mem_nhds hb] with t ht
      have hsum := summable_generalized_of_converges ![u, t + s₁]
        (forall_fin_one_pos (add_pos hv ht)) (Or.inr ⟨rfl, hx_abs.trans (by norm_num)⟩)
      rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
        Hypergeometric.generalized_def, ← hsum.sum_add_tsum_nat_add 2,
        Finset.sum_range_succ, Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero]
      have hc1 : Hypergeometric.generalizedCoeff ![u, t + s₁] ![v + t] x 1 =
          (u * (t + s₁) / (v + t)) * x := by
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_one, Polynomial.eval_X,
          pow_one, Nat.factorial_one, Nat.cast_one, one_mul]; ring
      rw [hc1]; congr 1
      dsimp [tail, coeff]; rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [generalizedCoeff_eq_mul_pow ![u, t + s₁] ![v + t] x (m + 2), pow_add]; ring
    have hd_lin : HasDerivAt (fun t ↦ (u * (t + s₁) / (v + t)) * x)
        ((u * (v - s₁) / (v + b) ^ 2) * x) b := by
      have hnum : HasDerivAt (fun t ↦ u * (t + s₁)) (u * 1) b :=
        ((hasDerivAt_id' b).add_const s₁).const_mul u
      have hden : HasDerivAt (fun t ↦ v + t) 1 b := by simpa using (hasDerivAt_id' b).const_add v
      refine ((hnum.fun_div hden (by positivity)).mul_const x).congr_deriv ?_
      field_simp [(show v + b ≠ 0 by positivity)]; ring
    have hd_quad : HasDerivAt (fun t ↦ x ^ 2 * tail t x)
        (x ^ 2 * deriv (fun s ↦ tail s x) b) b := by
      rw [(htail_props x hx).1.deriv]
      exact (htail_props x hx).1.const_mul (x ^ 2)
    simpa [zero_add] using
      (((hasDerivAt_const b (1 : ℝ)).fun_add hd_lin).fun_add hd_quad).congr_of_eventuallyEq hev
  refine ⟨fun x hx ↦ (hsplit_deriv x hx).differentiableAt, ?_⟩
  let S_M := ∑' m : ℕ, M m
  have hSM_nn : 0 ≤ S_M := tsum_nonneg hM_nn
  let rem : ℝ → ℝ := fun x ↦ x * deriv (fun s ↦ tail s x) b
  have hrem_cont : ContinuousAt rem 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / (S_M + 1)), lt_min (by norm_num) (by positivity), fun {x} hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]
    have hx1 : |x| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < ε / (S_M + 1) := lt_of_lt_of_le hx (min_le_right _ _)
    have htail_bd := (htail_props x (by simpa [Metric.mem_ball, dist_zero_right] using hx1)).2
    have hrem0 : rem 0 = 0 := by dsimp [rem]; simp
    rw [hrem0, sub_zero]
    dsimp [rem]
    rw [abs_mul]
    calc |x| * |deriv (fun s ↦ tail s x) b|
        ≤ |x| * S_M := mul_le_mul_of_nonneg_left htail_bd (abs_nonneg x)
      _ ≤ |x| * (S_M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
      _ < (ε / (S_M + 1)) * (S_M + 1) := mul_lt_mul_of_pos_right hx2 (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hquad_deriv : HasDerivAt (fun x ↦ x ^ 2 * deriv (fun s ↦ tail s x) b) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : EqOn rem (slope (fun x ↦ x ^ 2 * deriv (fun s ↦ tail s x) b) 0) ({0}ᶜ) := by
      intro x hx
      dsimp [rem]
      rw [slope_def_field, zero_pow two_ne_zero, zero_mul, sub_zero, sub_zero, sq, mul_assoc,
        mul_div_cancel_left₀ _ hx]
    have hlim : Tendsto rem (𝓝[≠] 0) (𝓝 0) := by
      have h0 : rem 0 = 0 := by dsimp [rem]; simp
      have hlim0 : Tendsto rem (𝓝[≠] 0) (𝓝 (rem 0)) :=
        hrem_cont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at hlim0
    exact hlim.congr' (eventuallyEq_nhdsWithin_of_eqOn hslope)
  have hev_deriv : (fun x ↦ deriv (fun t ↦ ordinaryHypergeometric u (t + s₁) (v + t) x) b) =ᶠ[𝓝 0]
      fun x ↦ (u * (v - s₁) / (v + b) ^ 2) * x + x ^ 2 * deriv (fun s ↦ tail s x) b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact (hsplit_deriv x hx).deriv
  simpa using
    (((hasDerivAt_id' (0 : ℝ)).const_mul (u * (v - s₁) / (v + b) ^ 2)).fun_add
      hquad_deriv).congr_of_eventuallyEq hev_deriv

private lemma ordinaryHypergeometric_zero_real (u v w : ℝ) :
    ordinaryHypergeometric u v w (0 : ℝ) = 1 := by
  rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric (K := ℝ) u v w (0 : ℝ)]
  exact Hypergeometric.generalized_zero (![u, v] : Fin 2 → ℝ) (![w] : Fin 1 → ℝ)

/-- Leading-order derivative $\partial_x \partial_b R(0)$ of the zero-balanced Gauss quotient
at $x = 0$ (§3.4):
$\partial_x \partial_b R(0) = \frac{a(b^2 - a(a + 1))}{(a + b)^2(a + b + 1)^2}$. -/
theorem hasDerivAt_deriv_zeroBalancedGaussQuotient_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ deriv (fun t ↦ zeroBalancedGaussQuotient a t x) b)
      (a * (b ^ 2 - a * (a + 1)) / ((a + b) ^ 2 * (a + b + 1) ^ 2)) 0 := by
  have hab : 0 < a + b := add_pos ha hb
  have hab1 : 0 < a + b + 1 := by linarith
  obtain ⟨hdiff_den, hd_den⟩ := gauss_shift_tail_props ha ha hb le_rfl
  obtain ⟨hdiff_num, hd_num⟩ :=
    gauss_shift_tail_props (by linarith : 0 < a + 1) (by linarith : 0 < a + 1) hb zero_le_one
  have hnum_eq : ∀ t x : ℝ,
      ordinaryHypergeometric (a + 1) (t + 1) ((a + 1) + t) x =
        ordinaryHypergeometric (a + 1) (t + 1) (a + t + 1) x := fun t x ↦ by
    congr 1; ring
  have hden_eq : ∀ t x : ℝ,
      ordinaryHypergeometric a (t + 0) (a + t) x = ordinaryHypergeometric a t (a + t) x :=
    fun t x ↦ by simp
  simp_rw [hnum_eq, hden_eq] at hdiff_num hd_num hdiff_den hd_den
  have hden_x0 : HasDerivAt (fun x ↦ ordinaryHypergeometric a b (a + b) x)
      (a * b / (a + b)) 0 := by
    simpa [mul_one, div_one] using
      hasDerivAt_ordinaryHypergeometric (a := a) (b := b) (c := a + b) (z := (0 : ℝ))
        (fun n : ℕ ↦ by positivity) (by norm_num)
  have hnum_x0 : HasDerivAt (fun x ↦ ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) x)
      ((a + 1) * (b + 1) / (a + b + 1)) 0 := by
    simpa [mul_one, div_one] using
      hasDerivAt_ordinaryHypergeometric (a := a + 1) (b := b + 1) (c := a + b + 1) (z := (0 : ℝ))
        (fun n : ℕ ↦ by positivity) (by norm_num)
  have hg0 : ordinaryHypergeometric a b (a + b) (0 : ℝ) = 1 :=
    ordinaryHypergeometric_zero_real _ _ _
  have hf0 : ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) (0 : ℝ) = 1 :=
    ordinaryHypergeometric_zero_real _ _ _
  have hg_ne : ∀ᶠ x in 𝓝 (0 : ℝ), ordinaryHypergeometric a b (a + b) x ≠ 0 :=
    hden_x0.continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)
  have hev_quot : (fun x ↦ deriv (fun t ↦ zeroBalancedGaussQuotient a t x) b) =ᶠ[𝓝 0]
      fun x ↦
        (deriv (fun t ↦ ordinaryHypergeometric (a + 1) (t + 1) (a + t + 1) x) b *
            ordinaryHypergeometric a b (a + b) x -
          ordinaryHypergeometric (a + 1) (b + 1) (a + b + 1) x *
            deriv (fun t ↦ ordinaryHypergeometric a t (a + t) x) b) /
          (ordinaryHypergeometric a b (a + b) x) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2), hg_ne]
      with x hx hgx
    have hdq := ((hdiff_num x hx).hasDerivAt.fun_div (hdiff_den x hx).hasDerivAt hgx).deriv
    simpa [zeroBalancedGaussQuotient_def] using hdq
  have hd_prod1 := hd_num.fun_mul hden_x0
  have hd_prod2 := hnum_x0.fun_mul hd_den
  have hd_sq := hden_x0.pow 2
  have hval_num0 :
      deriv (fun t ↦ ordinaryHypergeometric (a + 1) (t + 1) (a + t + 1) (0 : ℝ)) b = 0 := by
    have : (fun t ↦ ordinaryHypergeometric (a + 1) (t + 1) (a + t + 1) (0 : ℝ)) =
        fun _ ↦ (1 : ℝ) := funext fun t ↦ ordinaryHypergeometric_zero_real _ _ _
    rw [this]; exact deriv_const b (1 : ℝ)
  have hval_den0 : deriv (fun t ↦ ordinaryHypergeometric a t (a + t) (0 : ℝ)) b = 0 := by
    have : (fun t ↦ ordinaryHypergeometric a t (a + t) (0 : ℝ)) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ ordinaryHypergeometric_zero_real _ _ _
    rw [this]; exact deriv_const b (1 : ℝ)
  have htot :=
    ((hd_prod1.fun_sub hd_prod2).fun_div hd_sq
      (by dsimp only [Pi.pow_apply]; rw [hg0]; norm_num)).congr_of_eventuallyEq hev_quot
  refine htot.congr_deriv ?_
  have hsq0 : ((fun x ↦ ordinaryHypergeometric a b (a + b) x) ^ 2) (0 : ℝ) = 1 := by
    dsimp only [Pi.pow_apply]; rw [hg0, one_pow]
  rw [hval_num0, hval_den0, hg0, hf0, hsq0]
  have hrhs : (a + 1) * (a + 1 - 1) / (a + 1 + b) ^ 2 = a * (a + 1) / (a + b + 1) ^ 2 := by
    congr 1 <;> ring
  rw [hrhs]
  field_simp [hab.ne', hab1.ne']
  ring

/-- Local failure of Baricz's conjectured inequality (Theorem 3.6, §3.4):
for every $a > 0$ and $b > \sqrt{a(a + 1)}$, one has $\partial_b R(x) > 0$ for all sufficiently
small $x > 0$. -/
theorem baricz_threshold_failure {a b : ℝ} (ha : 0 < a) (hb : Real.sqrt (a * (a + 1)) < b) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < deriv (fun t ↦ zeroBalancedGaussQuotient a t x) b := by
  have hb_pos : 0 < b := lt_of_le_of_lt (Real.sqrt_nonneg _) hb
  have hsq : a * (a + 1) < b ^ 2 := (Real.sqrt_lt' hb_pos).mp hb
  have hnum_pos : 0 < b ^ 2 - a * (a + 1) := by linarith
  let L := a * (b ^ 2 - a * (a + 1)) / ((a + b) ^ 2 * (a + b + 1) ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  let Q' : ℝ → ℝ := fun x ↦ deriv (fun t ↦ zeroBalancedGaussQuotient a t x) b
  have hQ0 : Q' 0 = 0 := by
    have : (fun t ↦ zeroBalancedGaussQuotient a t (0 : ℝ)) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
      rw [zeroBalancedGaussQuotient_def, ordinaryHypergeometric_zero_real,
        ordinaryHypergeometric_zero_real, div_one]
    change deriv (fun t ↦ zeroBalancedGaussQuotient a t (0 : ℝ)) b = 0
    rw [this, deriv_const]
  have hsl : Tendsto (fun x : ℝ ↦ x⁻¹ * Q' x) (𝓝[>] 0) (𝓝 L) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_deriv_zeroBalancedGaussQuotient_zero ha hb_pos)).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    refine h0.congr fun x ↦ ?_
    change slope Q' 0 x = x⁻¹ * Q' x
    rw [slope_def_field, hQ0, sub_zero, sub_zero, inv_mul_eq_div]
  have hpos_slope : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x⁻¹ * Q' x :=
    hsl.eventually (isOpen_Ioi.mem_nhds hL)
  filter_upwards [self_mem_nhdsWithin, hpos_slope] with x hx hxq
  have : 0 < x * (x⁻¹ * Q' x) := mul_pos hx hxq
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hx), one_mul] at this

end Papers.arxiv_2607_02511
