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

public import Papers.arxiv_2607_02511.TwoKernelSignRule

/-!
# Positive Power Series Regularity and Argument-Parameter Sign Rules

This module formalizes the positive power-series specialization
$\Phi(x, \theta) = \sum_{n \ge 0} c_n(\theta)\, x^n$ ($c_n(\theta) > 0$, $x > 0$) of the
probabilistic sign-rule framework in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_02511.powerSeriesWeight`, `Papers.arxiv_2607_02511.powerSeriesSum`:
  positive power-series weight $w_{x, \theta}(n) = c_n(\theta)\, x^n$ and series sum $\Phi(x,
  \theta) = \sum_{n \ge 0} c_n(\theta)\, x^n$.
* `Papers.arxiv_2607_02511.lambdaKernel_powerSeries_eq_div`,
  `Papers.arxiv_2607_02511.strictMonoOn_lambdaKernel_powerSeries`,
  `Papers.arxiv_2607_02511.monotonicitySign_lambdaKernel_powerSeries`:
  universal increasing $x$-kernel $K_x(n) = n / x$ with monotonicity direction $\varepsilon_K = +1$.
* `Papers.arxiv_2607_02511.hasParamRegularity_and_domination_powerSeries_arg`,
  `Papers.arxiv_2607_02511.hasParamRegularity_powerSeries_param`,
  `Papers.arxiv_2607_02511.hasMixedRegularity_powerSeries`:
  first-order and mixed regularity constructors on any open convergence domain.
* `Papers.arxiv_2607_02511.powerSeries_quotient_sign_rule`,
  `Papers.arxiv_2607_02511.powerSeries_mixed_sign_rule`,
  `Papers.arxiv_2607_02511.powerSeries_mixed_sign_rule_symm`,
  `Papers.arxiv_2607_02511.powerSeries_mixed_sign_rule_strict`,
  `Papers.arxiv_2607_02511.powerSeries_determinant_logSupermodular`,
  `Papers.arxiv_2607_02511.powerSeries_determinant_logSubmodular`:
  one-kernel quotient monotonicity and Corollary 2.21 for positive
  power series.

## Source correspondence

* Subsection 2.3, Corollary 2.21:
  `lambdaKernel_powerSeries_eq_div`, `powerSeries_mixed_sign_rule`,
  `powerSeries_mixed_sign_rule_symm`, `powerSeries_mixed_sign_rule_strict`,
  `powerSeries_determinant_logSupermodular`, `powerSeries_determinant_logSubmodular`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

section PowerSeriesWeights

/-- Weight function $w_{x, \theta}(n) = c_n(\theta)\, x^n$ of a parameter-dependent power series
on $\mathbb{N}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def powerSeriesWeight (c : ℝ → ℕ → ℝ) (x θ : ℝ) (n : ℕ) : ℝ :=
  c θ n * x ^ n

/-- Unfolding identity for `powerSeriesWeight`. -/
theorem powerSeriesWeight_def (c : ℝ → ℕ → ℝ) (x θ : ℝ) (n : ℕ) :
    powerSeriesWeight c x θ n = c θ n * x ^ n :=
  rfl

/-- Evaluation simp lemma for `powerSeriesWeight`. -/
@[simp, grind =]
theorem powerSeriesWeight_apply (c : ℝ → ℕ → ℝ) (x θ : ℝ) (n : ℕ) :
    powerSeriesWeight c x θ n = c θ n * x ^ n :=
  rfl

/-- Positive power series $\Phi(x, \theta) = \sum_{n \ge 0} c_n(\theta)\, x^n$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def powerSeriesSum (c : ℝ → ℕ → ℝ) (x θ : ℝ) : ℝ :=
  ∑' n : ℕ, c θ n * x ^ n

/-- Unfolding identity for `powerSeriesSum`. -/
theorem powerSeriesSum_def (c : ℝ → ℕ → ℝ) (x θ : ℝ) :
    powerSeriesSum c x θ = ∑' n : ℕ, c θ n * x ^ n :=
  rfl

/-- Bridge expressing `powerSeriesSum` as `weightIntegral` with respect to counting measure on
$\mathbb{N}$. -/
theorem powerSeriesSum_eq_weightIntegral (c : ℝ → ℕ → ℝ) (x θ : ℝ) :
    powerSeriesSum c x θ = weightIntegral Measure.count Set.univ (powerSeriesWeight c) x θ :=
  (weightIntegral_count_univ (powerSeriesWeight c) x θ).symm

/-- For $c_n(\theta) > 0$ and $x > 0$, the argument kernel of a power series is
$K_x(n) = \partial_x \log (c_n(\theta) x^n) = n / x$, independent of $\theta$. -/
theorem lambdaKernel_powerSeries_eq_div {c : ℝ → ℕ → ℝ} {x θ : ℝ} {n : ℕ}
    (hc : 0 < c θ n) (hx : 0 < x) :
    lambdaKernel (powerSeriesWeight c) x θ n = (n : ℝ) / x := by
  rw [lambdaKernel_def]
  have hlog : (fun r ↦ Real.log (powerSeriesWeight c r θ n)) =ᶠ[𝓝 x]
      fun r ↦ Real.log (c θ n) + (n : ℝ) * Real.log r := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with r hr
    rw [powerSeriesWeight_apply, Real.log_mul hc.ne' (pow_pos hr n).ne', Real.log_pow]
  have hd : HasDerivAt (fun r ↦ Real.log (c θ n) + (n : ℝ) * Real.log r) ((n : ℝ) / x) x := by
    simpa only [zero_add, div_eq_mul_inv] using
      (hasDerivAt_const x (Real.log (c θ n))).fun_add
        ((Real.hasDerivAt_log hx.ne').const_mul (n : ℝ))
  exact (hd.congr_of_eventuallyEq hlog).deriv

/-- For $c_n(\theta) > 0$ and $x > 0$, the power-series argument kernel $n \mapsto K_x(n)$ is
strictly increasing on $\mathbb{N}$. -/
theorem strictMonoOn_lambdaKernel_powerSeries {c : ℝ → ℕ → ℝ} {x θ : ℝ}
    (hc : ∀ n : ℕ, 0 < c θ n) (hx : 0 < x) :
    StrictMonoOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ := by
  intro m _ n _ hmn
  rw [lambdaKernel_powerSeries_eq_div (hc m) hx, lambdaKernel_powerSeries_eq_div (hc n) hx]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hmn) hx

/-- For $c_n(\theta) > 0$ and $x > 0$, the power-series argument kernel has monotonicity sign
$\varepsilon_K = +1$. -/
theorem monotonicitySign_lambdaKernel_powerSeries {c : ℝ → ℕ → ℝ} {x θ : ℝ}
    (hc : ∀ n : ℕ, 0 < c θ n) (hx : 0 < x) :
    monotonicitySignOn Set.univ (lambdaKernel (powerSeriesWeight c) x θ) = 1 :=
  monotonicitySignOn_of_strictMonoOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
    (strictMonoOn_lambdaKernel_powerSeries hc hx)

/-- For $c_n(\theta_1) > 0$, $c_n(\theta_2) > 0$, and $x > 0$, the power-series weight ratio
reduces to $c_n(\theta_1) / c_n(\theta_2)$. -/
theorem weightRatio_powerSeries_eq_div {c : ℝ → ℕ → ℝ} {x θ₁ θ₂ : ℝ} (hx : 0 < x) (n : ℕ) :
    weightRatio (powerSeriesWeight c) x θ₁ θ₂ n = c θ₁ n / c θ₂ n := by
  rw [weightRatio_apply, powerSeriesWeight_apply, powerSeriesWeight_apply]
  exact mul_div_mul_right (c θ₁ n) (c θ₂ n) (pow_pos hx n).ne'

private theorem exists_const_mul_pow_le {b r : ℝ} (hb : 0 ≤ b) (hbr : b < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) * b ^ n ≤ C * r ^ n := by
  have hr : 0 < r := lt_of_le_of_lt hb hbr
  let q := b / r
  have hq0 : 0 ≤ q := div_nonneg hb hr.le
  have hq1 : q < 1 := (div_lt_one hr).mpr hbr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - q))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, Nat.cast_zero] at hm
    linarith [one_div_pos.mpr h1q]
  have hm1 : 1 ≤ (m : ℝ) * (1 - q) := by
    have hlt := (div_lt_iff₀ h1q).mp hm
    linarith
  have hq_bound : ∀ n : ℕ, (n : ℝ) * q ^ n ≤ (m : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ k ih =>
      rcases lt_or_ge k m with hlt | hge
      · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt
        calc
          ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) ≤ (m : ℝ) * 1 :=
            mul_le_mul hk1 (pow_le_one₀ hq0 hq1.le) (pow_nonneg hq0 _) (Nat.cast_nonneg m)
          _ = (m : ℝ) := mul_one _
      · have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hge
        have hk1 : 1 ≤ (k : ℝ) * (1 - q) :=
          hm1.trans (mul_le_mul_of_nonneg_right hmk h1q.le)
        have hstep : ((k + 1 : ℕ) : ℝ) * q ≤ (k : ℝ) := by
          push_cast
          have : q ≤ 1 := hq1.le
          nlinarith
        calc
          ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) = (((k + 1 : ℕ) : ℝ) * q) * q ^ k := by
            rw [pow_succ', mul_assoc]
          _ ≤ (k : ℝ) * q ^ k := mul_le_mul_of_nonneg_right hstep (pow_nonneg hq0 k)
          _ ≤ (m : ℝ) := ih
  refine ⟨(m : ℝ), Nat.cast_pos.mpr hm_pos, fun n ↦ ?_⟩
  have hqn := hq_bound n
  dsimp [q] at hqn
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hr n)] at hqn
  exact hqn

private theorem summable_count_of_real_summable {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun n : ℕ ↦ ‖f n‖) :=
  summable_norm_iff.mpr hf

private theorem integrableOn_count_univ_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    IntegrableOn f Set.univ Measure.count :=
  (integrable_count_iff.mpr (summable_count_of_real_summable hf)).integrableOn

/-- First-order and kernel-domination regularity in the argument $x \in X \subseteq (0, \infty)$ for
a positive power series $\sum_{n \ge 0} c_n x^n$ whenever $X$ is open and each point of $X$ is
strictly dominated by a convergence point $r \in X$. -/
theorem hasParamRegularity_and_domination_powerSeries_arg {c : ℕ → ℝ} (hc_pos : ∀ n : ℕ, 0 < c n)
    {X : Set ℝ} (hX : IsOpen X) (hX_pos : X ⊆ Set.Ioi 0)
    (hsum : ∀ x ∈ X, Summable (fun n : ℕ ↦ c n * x ^ n))
    (hdom_pt : ∀ b ∈ X, ∃ r ∈ X, b < r) :
    HasParamRegularity Measure.count Set.univ X (fun x n ↦ c n * x ^ n) ∧
      HasDerivDomination Measure.count Set.univ X
        (fun x n ↦ oneParamKernel (fun y k ↦ c k * y ^ k) x n * (c n * x ^ n)) := by
  have hK_eq : ∀ {x : ℝ}, x ∈ X → ∀ n : ℕ,
      oneParamKernel (fun y k ↦ c k * y ^ k) x n = (n : ℝ) / x := by
    intro x hx n
    exact lambdaKernel_powerSeries_eq_div (c := fun _ ↦ c) (θ := 0) (hc_pos n) (hX_pos hx)
  have hw : HasParamRegularity Measure.count Set.univ X (fun x n ↦ c n * x ^ n) := by
    refine ⟨fun x hx n _ ↦ mul_pos (hc_pos n) (pow_pos (hX_pos hx) n), fun n _ ↦ ?_,
      fun x hx ↦ integrableOn_count_univ_of_summable (hsum x hx), fun a b hab hsub ↦ ?_⟩
    · have heq : EqOn (fun x : ℝ ↦ Real.log (c n * x ^ n))
          (fun x : ℝ ↦ Real.log (c n) + (n : ℝ) * Real.log x) X := fun x hx ↦ by
        dsimp only
        rw [Real.log_mul (hc_pos n).ne' (pow_pos (hX_pos hx) n).ne', Real.log_pow]
      exact (contDiffOn_const.add
        (contDiffOn_const.mul (Real.contDiffOn_log.mono fun x hx ↦ (hX_pos hx).ne'))).congr heq
    · have ha_pos : 0 < a := hX_pos (hsub ⟨le_rfl, hab⟩)
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      obtain ⟨r, hrX, hbr⟩ := hdom_pt b (hsub ⟨hab, le_rfl⟩)
      obtain ⟨C, hC_pos, hC_bd⟩ := exists_const_mul_pow_le hb_pos.le hbr
      refine ⟨fun n : ℕ ↦ (C / a) * (c n * r ^ n),
        integrableOn_count_univ_of_summable ((hsum r hrX).mul_left _),
        ae_of_all _ fun n x hx ↦ ?_⟩
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hd : deriv (fun y : ℝ ↦ c n * y ^ n) x = ((n : ℝ) / x) * (c n * x ^ n) := by
        rw [deriv_oneParamWeight_eq_oneParamKernel_mul (w := fun y k ↦ c k * y ^ k)
          (mul_pos (hc_pos n) (pow_pos hx_pos n))
          ((differentiableAt_id.pow n).const_mul (c n)), hK_eq (hsub hx) n]
      rw [hd, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hx_pos.le),
        abs_of_pos (mul_pos (hc_pos n) (pow_pos hx_pos n))]
      have h1 : (n : ℝ) / x ≤ (n : ℝ) / a :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) ha_pos hx.1
      have h2 : x ^ n ≤ b ^ n := pow_le_pow_left₀ hx_pos.le hx.2 n
      calc
        ((n : ℝ) / x) * (c n * x ^ n) ≤ ((n : ℝ) / a) * (c n * b ^ n) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (hc_pos n).le)
            (mul_nonneg (hc_pos n).le (pow_nonneg hx_pos.le n))
            (div_nonneg (Nat.cast_nonneg n) ha_pos.le)
        _ = (c n / a) * ((n : ℝ) * b ^ n) := by ring
        _ ≤ (c n / a) * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left (hC_bd n) (div_nonneg (hc_pos n).le ha_pos.le)
        _ = (C / a) * (c n * r ^ n) := by ring
  refine ⟨hw, fun n _ ↦ ?_, fun x hx ↦ ?_, fun a b hab hsub ↦ ?_⟩
  · have heq : EqOn (fun y : ℝ ↦ oneParamKernel (fun z k ↦ c k * z ^ k) y n * (c n * y ^ n))
        (fun y : ℝ ↦ ((n : ℝ) / y) * (c n * y ^ n)) X := fun y hy ↦ by
      dsimp only
      rw [hK_eq hy n]
    have hinv : ContDiffOn ℝ 1 (fun y : ℝ ↦ (n : ℝ) / y) X := by
      simpa [div_eq_mul_inv] using
        contDiffOn_const.mul (contDiffOn_id.inv fun y hy ↦ (hX_pos hy).ne')
    exact (hinv.mul (contDiffOn_const.mul (contDiffOn_id.pow n))).congr heq
  · exact (hw.hasDerivAt_weightIntegral MeasurableSet.univ hX hx).1.congr_fun
      (fun n _ ↦ deriv_oneParamWeight_eq_oneParamKernel_mul (w := fun y k ↦ c k * y ^ k)
        (mul_pos (hc_pos n) (pow_pos (hX_pos hx) n))
        ((differentiableAt_id.pow n).const_mul (c n))) MeasurableSet.univ
  · have ha_pos : 0 < a := hX_pos (hsub ⟨le_rfl, hab⟩)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    obtain ⟨r₁, hr₁X, hbr₁⟩ := hdom_pt b (hsub ⟨hab, le_rfl⟩)
    obtain ⟨r₂, hr₂X, hr₁r₂⟩ := hdom_pt r₁ hr₁X
    obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ := exists_const_mul_pow_le hb_pos.le hbr₁
    obtain ⟨C₂, hC₂_pos, hC₂_bd⟩ := exists_const_mul_pow_le (hb_pos.trans hbr₁).le hr₁r₂
    refine ⟨fun n : ℕ ↦ (C₁ * C₂ / a ^ 2) * (c n * r₂ ^ n),
      integrableOn_count_univ_of_summable ((hsum r₂ hr₂X).mul_left _),
      ae_of_all _ fun n x hx ↦ ?_⟩
    have hxX : x ∈ X := hsub hx
    have hx_pos : 0 < x := hX_pos hxX
    have hev : (fun y : ℝ ↦ oneParamKernel (fun z k ↦ c k * z ^ k) y n * (c n * y ^ n)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ((n : ℝ) / y) * (c n * y ^ n) := by
      filter_upwards [hX.mem_nhds hxX] with y hy
      rw [hK_eq hy n]
    have hd_fn : HasDerivAt (fun y : ℝ ↦ ((n : ℝ) / y) * (c n * y ^ n))
        ((-(n : ℝ) / x ^ 2) * (c n * x ^ n) +
          ((n : ℝ) / x) * (c n * ((n : ℝ) * x ^ (n - 1)))) x := by
      have hd1 : HasDerivAt (fun y : ℝ ↦ (n : ℝ) / y) (-(n : ℝ) / x ^ 2) x := by
        simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hx_pos.ne').const_mul (n : ℝ)
      have hd2 : HasDerivAt (fun y : ℝ ↦ c n * y ^ n) (c n * ((n : ℝ) * x ^ (n - 1))) x :=
        (hasDerivAt_pow n x).const_mul (c n)
      exact hd1.mul hd2
    have hval : deriv (fun y : ℝ ↦ oneParamKernel (fun z k ↦ c k * z ^ k) y n * (c n * y ^ n)) x =
        ((n : ℝ) ^ 2 - (n : ℝ)) / x ^ 2 * (c n * x ^ n) := by
      rw [hev.deriv_eq, hd_fn.deriv]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one, pow_succ', Nat.cast_succ]
        field_simp [hx_pos.ne']
        ring
    rw [hval, abs_mul, abs_of_pos (mul_pos (hc_pos n) (pow_pos hx_pos n))]
    have hnum_abs : |((n : ℝ) ^ 2 - (n : ℝ)) / x ^ 2| ≤ (n : ℝ) ^ 2 / a ^ 2 := by
      have hn_le : |(n : ℝ) ^ 2 - (n : ℝ)| ≤ (n : ℝ) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsq_ge : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          cases n with
          | zero => simp
          | succ k =>
            have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr hsq_ge)]
        linarith
      rw [abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
      exact (div_le_div_of_nonneg_right hn_le (sq_nonneg x)).trans
        (div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (sq_pos_of_pos ha_pos)
          (pow_le_pow_left₀ ha_pos.le hx.1 2))
    have hx_pow : x ^ n ≤ b ^ n := pow_le_pow_left₀ hx_pos.le hx.2 n
    calc
      |((n : ℝ) ^ 2 - (n : ℝ)) / x ^ 2| * (c n * x ^ n)
          ≤ ((n : ℝ) ^ 2 / a ^ 2) * (c n * b ^ n) :=
        mul_le_mul hnum_abs (mul_le_mul_of_nonneg_left hx_pow (hc_pos n).le)
          (mul_nonneg (hc_pos n).le (pow_nonneg hx_pos.le n))
          (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (c n / a ^ 2) * ((n : ℝ) * ((n : ℝ) * b ^ n)) := by ring
      _ ≤ (c n / a ^ 2) * ((n : ℝ) * (C₁ * r₁ ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₁_bd n) (Nat.cast_nonneg n))
          (div_nonneg (hc_pos n).le (sq_nonneg a))
      _ = (C₁ * c n / a ^ 2) * ((n : ℝ) * r₁ ^ n) := by ring
      _ ≤ (C₁ * c n / a ^ 2) * (C₂ * r₂ ^ n) :=
        mul_le_mul_of_nonneg_left (hC₂_bd n)
          (div_nonneg (mul_nonneg hC₁_pos.le (hc_pos n).le) (sq_nonneg a))
      _ = (C₁ * C₂ / a ^ 2) * (c n * r₂ ^ n) := by ring

/-- First-order parameter regularity in $\theta \in \Theta$ for a positive power series
$\sum_{n \ge 0} c_n(\theta)\, x^n$ on an open parameter set $\Theta \subseteq \mathbb{R}$ when
$\theta \mapsto \log c_n(\theta)$ is $C^1$ and compact $\theta$-intervals admit summable majorants
against $x^n$. -/
theorem hasParamRegularity_powerSeries_param {c : ℝ → ℕ → ℝ} {Θ : Set ℝ} (hΘ : IsOpen Θ) {x : ℝ}
    (hx : 0 < x) (hc_pos : ∀ θ ∈ Θ, ∀ n : ℕ, 0 < c θ n)
    (hc_log : ∀ n : ℕ, ContDiffOn ℝ 1 (fun θ ↦ Real.log (c θ n)) Θ)
    (hsum : ∀ θ ∈ Θ, Summable (fun n : ℕ ↦ c θ n * x ^ n))
    (hmaj : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Θ →
      ∃ B : ℕ → ℝ, Summable (fun n : ℕ ↦ B n * x ^ n) ∧
        ∀ n : ℕ, ∀ θ ∈ Set.Icc a b, |deriv (fun s ↦ c s n) θ| ≤ B n) :
    HasParamRegularity Measure.count Set.univ Θ (fun θ n ↦ powerSeriesWeight c x θ n) := by
  refine ⟨fun θ hθ n _ ↦ mul_pos (hc_pos θ hθ n) (pow_pos hx n), fun n _ ↦ ?_,
    fun θ hθ ↦ integrableOn_count_univ_of_summable (hsum θ hθ), fun a b hab hsub ↦ ?_⟩
  · have heq : EqOn (fun θ ↦ Real.log (powerSeriesWeight c x θ n))
        (fun θ ↦ Real.log (c θ n) + Real.log (x ^ n)) Θ := fun θ hθ ↦ by
      dsimp only
      rw [powerSeriesWeight_apply, Real.log_mul (hc_pos θ hθ n).ne' (pow_pos hx n).ne']
    exact ((hc_log n).add contDiffOn_const).congr heq
  · obtain ⟨B, hB_sum, hB_bd⟩ := hmaj a b hab hsub
    refine ⟨fun n : ℕ ↦ B n * x ^ n, integrableOn_count_univ_of_summable hB_sum,
      ae_of_all _ fun n θ hθ ↦ ?_⟩
    have hcd : ContDiffOn ℝ 1 (fun s ↦ c s n) Θ := by
      have heq : EqOn (fun s ↦ c s n) (fun s ↦ Real.exp (Real.log (c s n))) Θ :=
        fun s hs ↦ (Real.exp_log (hc_pos s hs n)).symm
      exact (hc_log n).exp.congr heq
    have hθΘ : θ ∈ Θ := hsub hθ
    have hdiff : DifferentiableAt ℝ (fun s ↦ c s n) θ :=
      ((hcd.differentiableOn one_ne_zero θ hθΘ).differentiableAt (hΘ.mem_nhds hθΘ))
    have hd : deriv (fun s ↦ powerSeriesWeight c x s n) θ =
        deriv (fun s ↦ c s n) θ * x ^ n := by
      change deriv (fun s ↦ c s n * x ^ n) θ = deriv (fun s ↦ c s n) θ * x ^ n
      exact (hdiff.hasDerivAt.mul_const (x ^ n)).deriv
    rw [hd, abs_mul, abs_of_pos (pow_pos hx n)]
    exact mul_le_mul_of_nonneg_right (hB_bd n θ hθ) (pow_nonneg hx.le n)

/-- Mixed $(x, \theta)$ regularity constructor for a positive power series
$\sum_{n \ge 0} c_n(\theta)\, x^n$ on open domains $X \subseteq (0, \infty)$ and
$\Theta \subseteq \mathbb{R}$. -/
theorem hasMixedRegularity_powerSeries {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ} (hX : IsOpen X)
    (hX_pos : X ⊆ Set.Ioi 0) (hΘ : IsOpen Θ)
    (hc_pos : ∀ θ ∈ Θ, ∀ n : ℕ, 0 < c θ n)
    (hc_log : ∀ n : ℕ, ContDiffOn ℝ 2 (fun θ ↦ Real.log (c θ n)) Θ)
    (hsum : ∀ x ∈ X, ∀ θ ∈ Θ, Summable (fun n : ℕ ↦ c θ n * x ^ n))
    (hdom_pt : ∀ b ∈ X, ∃ r ∈ X, b < r)
    (hmaj : ∀ a₂ b₂ : ℝ, a₂ ≤ b₂ → Set.Icc a₂ b₂ ⊆ Θ → ∀ r ∈ X,
      ∃ B₀ B₁ : ℕ → ℝ, Summable (fun n : ℕ ↦ B₀ n * r ^ n) ∧
        Summable (fun n : ℕ ↦ B₁ n * r ^ n) ∧
        ∀ n : ℕ, ∀ θ ∈ Set.Icc a₂ b₂, c θ n ≤ B₀ n ∧ |deriv (fun s ↦ c s n) θ| ≤ B₁ n) :
    HasMixedRegularity Measure.count Set.univ X Θ (powerSeriesWeight c) where
  pos x hx θ hθ n _ := mul_pos (hc_pos θ hθ n) (pow_pos (hX_pos hx) n)
  regularity_lambda θ hθ :=
    (hasParamRegularity_and_domination_powerSeries_arg (hc_pos θ hθ) hX hX_pos
      (fun x hx ↦ hsum x hx θ hθ) hdom_pt).1
  regularity_theta x hx :=
    hasParamRegularity_powerSeries_param hΘ (hX_pos hx) hc_pos
      (fun n ↦ (hc_log n).of_le one_le_two) (fun θ hθ ↦ hsum x hx θ hθ)
      (fun a₂ b₂ hab hsub ↦ by
        obtain ⟨_, B₁, _, hB₁_sum, hB₁_bd⟩ := hmaj a₂ b₂ hab hsub x hx
        exact ⟨B₁, hB₁_sum, fun n θ hθ ↦ (hB₁_bd n θ hθ).2⟩)
  contDiffOn_log n _ := by
    have heq : EqOn (Function.uncurry fun x θ ↦ Real.log (powerSeriesWeight c x θ n))
        (fun p : ℝ × ℝ ↦ Real.log (c p.2 n) + (n : ℝ) * Real.log p.1) (X ×ˢ Θ) := fun p hp ↦ by
      change Real.log (c p.2 n * p.1 ^ n) = Real.log (c p.2 n) + (n : ℝ) * Real.log p.1
      rw [Real.log_mul (hc_pos p.2 hp.2 n).ne' (pow_pos (hX_pos hp.1) n).ne', Real.log_pow]
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Real.log (c p.2 n)) (X ×ˢ Θ) :=
      (hc_log n).comp contDiffOn_snd fun _ hp ↦ hp.2
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (n : ℝ) * Real.log p.1) (X ×ˢ Θ) :=
      contDiffOn_const.mul ((Real.contDiffOn_log.mono fun x hx ↦ (hX_pos hx).ne').comp
        contDiffOn_fst fun _ hp ↦ hp.1)
    exact (h1.add h2).congr heq
  exists_mixed_majorant a₁ b₁ a₂ b₂ hab₁ hab₂ hsub₁ hsub₂ := by
    have ha_pos : 0 < a₁ := hX_pos (hsub₁ ⟨le_rfl, hab₁⟩)
    have hb_pos : 0 < b₁ := lt_of_lt_of_le ha_pos hab₁
    obtain ⟨r, hrX, hbr⟩ := hdom_pt b₁ (hsub₁ ⟨hab₁, le_rfl⟩)
    obtain ⟨C, hC_pos, hC_bd⟩ := exists_const_mul_pow_le hb_pos.le hbr
    obtain ⟨_, B₁, _, hB₁_sum, hB₁_bd⟩ := hmaj a₂ b₂ hab₂ hsub₂ r hrX
    refine ⟨fun n : ℕ ↦ (C / a₁) * (B₁ n * r ^ n),
      integrableOn_count_univ_of_summable (hB₁_sum.mul_left _),
      ae_of_all _ fun n x hx θ hθ ↦ ?_⟩
    have hxX : x ∈ X := hsub₁ hx
    have hx_pos : 0 < x := hX_pos hxX
    have hθΘ : θ ∈ Θ := hsub₂ hθ
    have hcd_c : ContDiffOn ℝ 1 (fun s ↦ c s n) Θ := by
      have heq : EqOn (fun s ↦ c s n) (fun s ↦ Real.exp (Real.log (c s n))) Θ :=
        fun s hs ↦ (Real.exp_log (hc_pos s hs n)).symm
      exact ((hc_log n).of_le one_le_two).exp.congr heq
    have hd_c : DifferentiableAt ℝ (fun s ↦ c s n) θ :=
      ((hcd_c.differentiableOn one_ne_zero θ hθΘ).differentiableAt (hΘ.mem_nhds hθΘ))
    have hd_theta_ev : (fun r₁ : ℝ ↦ deriv (fun r₂ ↦ powerSeriesWeight c r₁ r₂ n) θ) =ᶠ[𝓝 x]
        fun r₁ ↦ deriv (fun r₂ ↦ c r₂ n) θ * r₁ ^ n := by
      filter_upwards [hX.mem_nhds hxX] with r₁ _
      change deriv (fun r₂ ↦ c r₂ n * r₁ ^ n) θ = deriv (fun r₂ ↦ c r₂ n) θ * r₁ ^ n
      exact (hd_c.hasDerivAt.mul_const (r₁ ^ n)).deriv
    have hmixed : deriv (fun r₁ ↦ deriv (fun r₂ ↦ powerSeriesWeight c r₁ r₂ n) θ) x =
        deriv (fun r₂ ↦ c r₂ n) θ * ((n : ℝ) * x ^ (n - 1)) := by
      rw [hd_theta_ev.deriv_eq]
      exact ((hasDerivAt_pow n x).const_mul (deriv (fun r₂ ↦ c r₂ n) θ)).deriv
    have hpow_eq : ((n : ℝ) * x ^ (n - 1)) * x = (n : ℝ) * x ^ n := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one, pow_succ']
        ring
    have hpow_le : (n : ℝ) * x ^ (n - 1) ≤ ((n : ℝ) * b₁ ^ n) / a₁ := by
      rw [le_div_iff₀ ha_pos]
      calc
        ((n : ℝ) * x ^ (n - 1)) * a₁ ≤ ((n : ℝ) * x ^ (n - 1)) * x :=
          mul_le_mul_of_nonneg_left hx.1
            (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx_pos.le (n - 1)))
        _ = (n : ℝ) * x ^ n := hpow_eq
        _ ≤ (n : ℝ) * b₁ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx.2 n) (Nat.cast_nonneg n)
    rw [hmixed, abs_mul, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx_pos.le (n - 1)))]
    calc
      |deriv (fun r₂ ↦ c r₂ n) θ| * ((n : ℝ) * x ^ (n - 1))
          ≤ B₁ n * (((n : ℝ) * b₁ ^ n) / a₁) :=
        mul_le_mul (hB₁_bd n θ hθ).2 hpow_le
          (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx_pos.le (n - 1)))
          ((abs_nonneg _).trans (hB₁_bd n θ hθ).2)
      _ = (B₁ n / a₁) * ((n : ℝ) * b₁ ^ n) := by ring
      _ ≤ (B₁ n / a₁) * (C * r ^ n) :=
        mul_le_mul_of_nonneg_left (hC_bd n)
          (div_nonneg ((abs_nonneg _).trans (hB₁_bd n θ hθ).2) ha_pos.le)
      _ = (C / a₁) * (B₁ n * r ^ n) := by ring

/-- One-kernel quotient sign rule for positive power series: if $n \mapsto c_n(\theta_1) /
c_n(\theta_2)$ is monotone on $\mathbb{N}$ with sign $\varepsilon_\ell$, then
$\varepsilon_\ell\,\partial_x (\Phi(x, \theta_1) / \Phi(x, \theta_2)) \ge 0$ for $x \in X$. -/
theorem powerSeries_quotient_sign_rule {c : ℝ → ℕ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (hX_pos : X ⊆ Set.Ioi 0) {θ₁ θ₂ : ℝ} (hc₁ : ∀ n : ℕ, 0 < c θ₁ n) (hc₂ : ∀ n : ℕ, 0 < c θ₂ n)
    (hsum₁ : ∀ x ∈ X, Summable (fun n : ℕ ↦ c θ₁ n * x ^ n))
    (hsum₂ : ∀ x ∈ X, Summable (fun n : ℕ ↦ c θ₂ n * x ^ n))
    (hdom_pt : ∀ b ∈ X, ∃ r ∈ X, b < r) {x : ℝ} (hx : x ∈ X)
    (hrat_mono : Monotone (fun n : ℕ ↦ c θ₁ n / c θ₂ n) ∨
      Antitone (fun n : ℕ ↦ c θ₁ n / c θ₂ n)) :
    0 ≤ monotonicitySign (fun n : ℕ ↦ c θ₁ n / c θ₂ n) *
      deriv (fun y ↦ powerSeriesSum c y θ₁ / powerSeriesSum c y θ₂) x := by
  have hx_pos : 0 < x := hX_pos hx
  have hw₁ := (hasParamRegularity_and_domination_powerSeries_arg hc₁ hX hX_pos hsum₁ hdom_pt).1
  have hw₂ := (hasParamRegularity_and_domination_powerSeries_arg hc₂ hX hX_pos hsum₂ hdom_pt).1
  have hk : ∀ n ∈ (Set.univ : Set ℕ),
      lambdaKernel (powerSeriesWeight c) x θ₁ n = lambdaKernel (powerSeriesWeight c) x θ₂ n :=
    fun n _ ↦ by rw [lambdaKernel_powerSeries_eq_div (hc₁ n) hx_pos,
      lambdaKernel_powerSeries_eq_div (hc₂ n) hx_pos]
  have hk_mono : MonotoneOn (lambdaKernel (powerSeriesWeight c) x θ₁) Set.univ ∨
      AntitoneOn (lambdaKernel (powerSeriesWeight c) x θ₁) Set.univ :=
    Or.inl (strictMonoOn_lambdaKernel_powerSeries hc₁ hx_pos).monotoneOn
  have hwr_eq : weightRatio (powerSeriesWeight c) x θ₁ θ₂ = fun n : ℕ ↦ c θ₁ n / c θ₂ n :=
    funext (weightRatio_powerSeries_eq_div hx_pos)
  have hl_mono : MonotoneOn (weightRatio (powerSeriesWeight c) x θ₁ θ₂) Set.univ ∨
      AntitoneOn (weightRatio (powerSeriesWeight c) x θ₁ θ₂) Set.univ := by
    rw [hwr_eq]
    exact hrat_mono.imp (fun h ↦ h.monotoneOn _) (fun h ↦ h.antitoneOn _)
  have hres := oneKernel_quotient_sign_rule MeasurableSet.univ (by simp) hX hw₁ hw₂ hx hk
    hk_mono hl_mono
  rw [monotonicitySign_def]
  rw [monotonicitySign_lambdaKernel_powerSeries hc₁ hx_pos, one_mul, hwr_eq] at hres
  simpa only [powerSeriesSum_eq_weightIntegral] using hres

/-- Corollary 2.21 ($\partial_\theta \partial_x$ order): for a
positive power series $\Phi(x, \theta) = \sum_{n \ge 0} c_n(\theta)\, x^n$ with $\theta$-kernel
$L_\theta(n) = \partial_\theta \log c_n(\theta)$ of monotonicity sign $\varepsilon_L$,
$\varepsilon_L\,\partial_\theta \partial_x \log \Phi(x, \theta) \ge 0$. -/
theorem powerSeries_mixed_sign_rule {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ} (hX : IsOpen X)
    (hX_pos : X ⊆ Set.Ioi 0) (hΘ : IsOpen Θ) (hw : HasMixedRegularity Measure.count Set.univ X Θ
      (powerSeriesWeight c)) {x θ : ℝ} (hx : x ∈ X) (hθ : θ ∈ Θ)
    (hl_mono : Monotone (thetaKernel (powerSeriesWeight c) x θ) ∨
      Antitone (thetaKernel (powerSeriesWeight c) x θ)) :
    0 ≤ monotonicitySign (thetaKernel (powerSeriesWeight c) x θ) *
      deriv (fun θ' ↦ deriv (fun x' ↦ Real.log (powerSeriesSum c x' θ')) x) θ := by
  have hx_pos : 0 < x := hX_pos hx
  have hc_pos : ∀ n : ℕ, 0 < c θ n := fun n ↦
    pos_of_mul_pos_left (hw.pos x hx θ hθ n trivial) (pow_nonneg hx_pos.le n)
  have hk_indep : ∀ θ' ∈ Θ, ∀ n ∈ (Set.univ : Set ℕ),
      lambdaKernel (powerSeriesWeight c) x θ' n = lambdaKernel (powerSeriesWeight c) x θ n := by
    intro θ' hθ' n _
    have hc' : 0 < c θ' n :=
      pos_of_mul_pos_left (hw.pos x hx θ' hθ' n trivial) (pow_nonneg hx_pos.le n)
    rw [lambdaKernel_powerSeries_eq_div hc' hx_pos,
      lambdaKernel_powerSeries_eq_div (hc_pos n) hx_pos]
  have hk_mono : MonotoneOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ ∨
      AntitoneOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ :=
    Or.inl (strictMonoOn_lambdaKernel_powerSeries hc_pos hx_pos).monotoneOn
  have hl_mono' : MonotoneOn (thetaKernel (powerSeriesWeight c) x θ) Set.univ ∨
      AntitoneOn (thetaKernel (powerSeriesWeight c) x θ) Set.univ :=
    hl_mono.imp (fun h ↦ h.monotoneOn _) (fun h ↦ h.antitoneOn _)
  have hres := twoKernel_sign_rule MeasurableSet.univ (by simp) hX hΘ hw hx hθ hk_indep
    hk_mono hl_mono'
  rw [monotonicitySign_def]
  rw [monotonicitySign_lambdaKernel_powerSeries hc_pos hx_pos, one_mul] at hres
  simpa only [powerSeriesSum_eq_weightIntegral] using hres

/-- Corollary 2.21 ($\partial_x \partial_\theta$ order):
$\varepsilon_L\,\partial_x \partial_\theta \log \Phi(x, \theta) \ge 0$. -/
theorem powerSeries_mixed_sign_rule_symm {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ} (hX : IsOpen X)
    (hX_pos : X ⊆ Set.Ioi 0) (hΘ : IsOpen Θ) (hw : HasMixedRegularity Measure.count Set.univ X Θ
      (powerSeriesWeight c)) {x θ : ℝ} (hx : x ∈ X) (hθ : θ ∈ Θ)
    (hl_mono : Monotone (thetaKernel (powerSeriesWeight c) x θ) ∨
      Antitone (thetaKernel (powerSeriesWeight c) x θ)) :
    0 ≤ monotonicitySign (thetaKernel (powerSeriesWeight c) x θ) *
      deriv (fun x' ↦ deriv (fun θ' ↦ Real.log (powerSeriesSum c x' θ')) θ) x := by
  have hx_pos : 0 < x := hX_pos hx
  have hc_pos : ∀ n : ℕ, 0 < c θ n := fun n ↦
    pos_of_mul_pos_left (hw.pos x hx θ hθ n trivial) (pow_nonneg hx_pos.le n)
  have hk_indep : ∀ x' ∈ X, ∀ θ' ∈ Θ, ∀ n ∈ (Set.univ : Set ℕ),
      lambdaKernel (powerSeriesWeight c) x' θ' n = lambdaKernel (powerSeriesWeight c) x' θ n := by
    intro x' hx' θ' hθ' n _
    have hx'_pos : 0 < x' := hX_pos hx'
    have hc' : 0 < c θ' n :=
      pos_of_mul_pos_left (hw.pos x' hx' θ' hθ' n trivial) (pow_nonneg hx'_pos.le n)
    have hc0 : 0 < c θ n :=
      pos_of_mul_pos_left (hw.pos x' hx' θ hθ n trivial) (pow_nonneg hx'_pos.le n)
    rw [lambdaKernel_powerSeries_eq_div hc' hx'_pos, lambdaKernel_powerSeries_eq_div hc0 hx'_pos]
  have hk_mono : MonotoneOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ ∨
      AntitoneOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ :=
    Or.inl (strictMonoOn_lambdaKernel_powerSeries hc_pos hx_pos).monotoneOn
  have hl_mono' : MonotoneOn (thetaKernel (powerSeriesWeight c) x θ) Set.univ ∨
      AntitoneOn (thetaKernel (powerSeriesWeight c) x θ) Set.univ :=
    hl_mono.imp (fun h ↦ h.monotoneOn _) (fun h ↦ h.antitoneOn _)
  have hres := twoKernel_sign_rule_symm MeasurableSet.univ (by simp) hX hΘ hw hx hθ hk_indep
    hk_mono hl_mono'
  rw [monotonicitySign_def]
  rw [monotonicitySign_lambdaKernel_powerSeries hc_pos hx_pos, one_mul] at hres
  simpa only [powerSeriesSum_eq_weightIntegral] using hres

/-- Strict Corollary 2.21: when $n \mapsto L_\theta(n)$ is strictly monotone or strictly antitone on
$\mathbb{N}$, $\varepsilon_L\,\partial_\theta \partial_x \log \Phi(x, \theta) > 0$. -/
theorem powerSeries_mixed_sign_rule_strict {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ} (hX : IsOpen X)
    (hX_pos : X ⊆ Set.Ioi 0) (hΘ : IsOpen Θ) (hw : HasMixedRegularity Measure.count Set.univ X Θ
      (powerSeriesWeight c)) {x θ : ℝ} (hx : x ∈ X) (hθ : θ ∈ Θ)
    (hl_strict : StrictMono (thetaKernel (powerSeriesWeight c) x θ) ∨
      StrictAnti (thetaKernel (powerSeriesWeight c) x θ)) :
    0 < monotonicitySign (thetaKernel (powerSeriesWeight c) x θ) *
      deriv (fun θ' ↦ deriv (fun x' ↦ Real.log (powerSeriesSum c x' θ')) x) θ := by
  have hx_pos : 0 < x := hX_pos hx
  have hc_pos : ∀ n : ℕ, 0 < c θ n := fun n ↦
    pos_of_mul_pos_left (hw.pos x hx θ hθ n trivial) (pow_nonneg hx_pos.le n)
  have hΦ := weightIntegral_pos MeasurableSet.univ (by simp)
    ((hw.regularity_lambda θ hθ).integrableOn x hx) (hw.pos x hx θ hθ)
  have hsupp : (inducedLaw Measure.count Set.univ (powerSeriesWeight c) x θ).support.Nontrivial :=
    ⟨0, mem_support_inducedLaw_count trivial hΦ (hw.pos x hx θ hθ 0 trivial),
      1, mem_support_inducedLaw_count trivial hΦ (hw.pos x hx θ hθ 1 trivial), Nat.zero_ne_one⟩
  have hk_indep : ∀ θ' ∈ Θ, ∀ n ∈ (Set.univ : Set ℕ),
      lambdaKernel (powerSeriesWeight c) x θ' n = lambdaKernel (powerSeriesWeight c) x θ n := by
    intro θ' hθ' n _
    have hc' : 0 < c θ' n :=
      pos_of_mul_pos_left (hw.pos x hx θ' hθ' n trivial) (pow_nonneg hx_pos.le n)
    rw [lambdaKernel_powerSeries_eq_div hc' hx_pos,
      lambdaKernel_powerSeries_eq_div (hc_pos n) hx_pos]
  have hres := twoKernel_sign_rule_strict MeasurableSet.univ (by simp) hX hΘ hw hx hθ hk_indep
    (Or.inl (strictMonoOn_lambdaKernel_powerSeries hc_pos hx_pos))
    (hl_strict.imp (fun h ↦ h.strictMonoOn _) (fun h ↦ h.strictAntiOn _)) hsupp
  rw [monotonicitySign_def]
  rw [monotonicitySign_lambdaKernel_powerSeries hc_pos hx_pos, one_mul] at hres
  simpa only [powerSeriesSum_eq_weightIntegral] using hres

private lemma powerSeries_coeff_pos_of_mixed {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ}
    (hX_pos : X ⊆ Set.Ioi 0) (hw : HasMixedRegularity Measure.count Set.univ X Θ
      (powerSeriesWeight c)) {x θ : ℝ} (hx : x ∈ X) (hθ : θ ∈ Θ) (n : ℕ) :
    0 < c θ n :=
  pos_of_mul_pos_left (hw.pos x hx θ hθ n trivial) (pow_nonneg (hX_pos hx).le n)

private lemma powerSeries_lambdaKernel_indep_all {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ}
    (hX_pos : X ⊆ Set.Ioi 0) (hw : HasMixedRegularity Measure.count Set.univ X Θ
      (powerSeriesWeight c)) {x θ₁ θ₂ : ℝ} (hx : x ∈ X) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (n : ℕ) :
    lambdaKernel (powerSeriesWeight c) x θ₁ n = lambdaKernel (powerSeriesWeight c) x θ₂ n := by
  have hx_pos : 0 < x := hX_pos hx
  rw [lambdaKernel_powerSeries_eq_div (powerSeries_coeff_pos_of_mixed hX_pos hw hx hθ₁ n) hx_pos,
    lambdaKernel_powerSeries_eq_div (powerSeries_coeff_pos_of_mixed hX_pos hw hx hθ₂ n) hx_pos]

private lemma powerSeries_lambdaKernel_mono_and_sign {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ}
    (hX_pos : X ⊆ Set.Ioi 0) (hw : HasMixedRegularity Measure.count Set.univ X Θ
      (powerSeriesWeight c)) {x θ : ℝ} (hx : x ∈ X) (hθ : θ ∈ Θ) :
    (MonotoneOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ ∨
      AntitoneOn (lambdaKernel (powerSeriesWeight c) x θ) Set.univ) ∧
    monotonicitySignOn Set.univ (lambdaKernel (powerSeriesWeight c) x θ) = 1 :=
  ⟨Or.inl (strictMonoOn_lambdaKernel_powerSeries
      (powerSeries_coeff_pos_of_mixed hX_pos hw hx hθ) (hX_pos hx)).monotoneOn,
    monotonicitySign_lambdaKernel_powerSeries
      (powerSeries_coeff_pos_of_mixed hX_pos hw hx hθ) (hX_pos hx)⟩

/-- Corollary 2.21 (log-supermodular determinantal form): when $L_\theta$ is nondecreasing in $n$,
$\Phi(x_1, \theta_2)\,\Phi(x_2, \theta_1) \le \Phi(x_2, \theta_2)\,\Phi(x_1, \theta_1)$ for
$x_1 \le x_2$ in $X$ and $\theta_1 \le \theta_2$ in $\Theta$. -/
theorem powerSeries_determinant_logSupermodular {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ} (hX : IsOpen X)
    (hXconv : Convex ℝ X) (hX_pos : X ⊆ Set.Ioi 0) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    (hw : HasMixedRegularity Measure.count Set.univ X Θ (powerSeriesWeight c))
    (hl_mono : ∀ x ∈ X, ∀ θ ∈ Θ, Monotone (thetaKernel (powerSeriesWeight c) x θ))
    {x₁ x₂ θ₁ θ₂ : ℝ} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hx_le : x₁ ≤ x₂) (hθ_le : θ₁ ≤ θ₂) :
    powerSeriesSum c x₁ θ₂ * powerSeriesSum c x₂ θ₁ ≤
      powerSeriesSum c x₂ θ₂ * powerSeriesSum c x₁ θ₁ := by
  have hdet :=
    twoKernel_determinant_logSupermodular MeasurableSet.univ (by simp) hX hXconv hΘ hΘconv hw
    (fun x hx θ₁' hθ₁' θ₂' hθ₂' n _ ↦
      powerSeries_lambdaKernel_indep_all hX_pos hw hx hθ₁' hθ₂' n)
    (fun x hx θ hθ ↦ (powerSeries_lambdaKernel_mono_and_sign hX_pos hw hx hθ).1)
    (fun x hx θ hθ ↦ Or.inl ((hl_mono x hx θ hθ).monotoneOn _))
    (fun x hx θ hθ ↦ by
      rw [(powerSeries_lambdaKernel_mono_and_sign hX_pos hw hx hθ).2, one_mul]
      rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn
        ((hl_mono x hx θ hθ).monotoneOn _) with
        h1 | ⟨h0, _⟩ <;> linarith)
    hx₁ hx₂ hθ₁ hθ₂ hx_le hθ_le
  simpa only [powerSeriesSum_eq_weightIntegral] using hdet

/-- Corollary 2.21 (log-submodular determinantal form): when $L_\theta$ is nonincreasing in $n$,
$\Phi(x_2, \theta_2)\,\Phi(x_1, \theta_1) \le \Phi(x_1, \theta_2)\,\Phi(x_2, \theta_1)$ for
$x_1 \le x_2$ in $X$ and $\theta_1 \le \theta_2$ in $\Theta$. -/
theorem powerSeries_determinant_logSubmodular {c : ℝ → ℕ → ℝ} {X Θ : Set ℝ} (hX : IsOpen X)
    (hXconv : Convex ℝ X) (hX_pos : X ⊆ Set.Ioi 0) (hΘ : IsOpen Θ) (hΘconv : Convex ℝ Θ)
    (hw : HasMixedRegularity Measure.count Set.univ X Θ (powerSeriesWeight c))
    (hl_anti : ∀ x ∈ X, ∀ θ ∈ Θ, Antitone (thetaKernel (powerSeriesWeight c) x θ))
    {x₁ x₂ θ₁ θ₂ : ℝ} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hx_le : x₁ ≤ x₂) (hθ_le : θ₁ ≤ θ₂) :
    powerSeriesSum c x₂ θ₂ * powerSeriesSum c x₁ θ₁ ≤
      powerSeriesSum c x₁ θ₂ * powerSeriesSum c x₂ θ₁ := by
  have hdet :=
    twoKernel_determinant_logSubmodular MeasurableSet.univ (by simp) hX hXconv hΘ hΘconv hw
    (fun x hx θ₁' hθ₁' θ₂' hθ₂' n _ ↦
      powerSeries_lambdaKernel_indep_all hX_pos hw hx hθ₁' hθ₂' n)
    (fun x hx θ hθ ↦ (powerSeries_lambdaKernel_mono_and_sign hX_pos hw hx hθ).1)
    (fun x hx θ hθ ↦ Or.inr ((hl_anti x hx θ hθ).antitoneOn _))
    (fun x hx θ hθ ↦ by
      rw [(powerSeries_lambdaKernel_mono_and_sign hX_pos hw hx hθ).2, one_mul]
      rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn
        ((hl_anti x hx θ hθ).antitoneOn _) with
        h1 | ⟨h0, _⟩ <;> linarith)
    hx₁ hx₂ hθ₁ hθ₂ hx_le hθ_le
  simpa only [powerSeriesSum_eq_weightIntegral] using hdet

end PowerSeriesWeights

end Papers.arxiv_2607_02511
