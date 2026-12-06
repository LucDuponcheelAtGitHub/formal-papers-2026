module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2607_01463.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth Inverse Expansion of Problem II Phase Success Probabilities

Smooth extension and uniform all-orders inverse expansion of the Problem II phase success
probability $S_N(x) = 1 - \prod_{r=0}^{d-1} \left(1 - \frac{x}{1 - r/N}\right)$ from the
Appendix (`\label{a1}`–`\label{a4}`) and Remark `rem:d3` of Doumas and Spektor (*Two Multi--Draw
Coupon Collector models with different retention rules*, `arXiv:2607.01463`).

## Main declarations

- **Expansion coefficients of $S_N(x)$**:
  `Papers.«arxiv-2607.01463».fullIISCoeffSucc`,
  `Papers.«arxiv-2607.01463».fullIISCoeff`,
  `Papers.«arxiv-2607.01463».fullIISCoeff_zero`,
  `Papers.«arxiv-2607.01463».fullIISCoeff_succ_zero`,
  `Papers.«arxiv-2607.01463».fullIISCoeff_succ_succ`,
  `Papers.«arxiv-2607.01463».fullIISCoeff_one_zero`,
  `Papers.«arxiv-2607.01463».fullIISCoeff_one_succ`,
  `Papers.«arxiv-2607.01463».fullIISCoeff_apply_zero`,
  `Papers.«arxiv-2607.01463».contDiff_fullIISCoeff`.
- **Smooth inverse coefficients and Hadamard remainders**:
  `Papers.«arxiv-2607.01463».smoothCutoff`,
  `Papers.«arxiv-2607.01463».s0Reg`,
  `Papers.«arxiv-2607.01463».fullIIBCoeff`,
  `Papers.«arxiv-2607.01463».fullIIBCoeff_zero`,
  `Papers.«arxiv-2607.01463».fullIIBCoeff_succ`,
  `Papers.«arxiv-2607.01463».fullIIBCoeff_zero_of_le`,
  `Papers.«arxiv-2607.01463».fullIIBCoeff_succ_of_le`,
  `Papers.«arxiv-2607.01463».contDiff_fullIIBCoeff`,
  `Papers.«arxiv-2607.01463».fullIIAlpha`,
  `Papers.«arxiv-2607.01463».fullIIAlpha_def`,
  `Papers.«arxiv-2607.01463».fullIIHCoeff`,
  `Papers.«arxiv-2607.01463».fullIIHCoeff_def`,
  `Papers.«arxiv-2607.01463».fullIIBCoeff_eq_fullIIAlpha_add_mul_fullIIHCoeff`,
  `Papers.«arxiv-2607.01463».fullIIHCoeff_eq_div`,
  `Papers.«arxiv-2607.01463».fullIIHCoeff_apply_zero`,
  `Papers.«arxiv-2607.01463».contDiff_fullIIHCoeff`,
  `Papers.«arxiv-2607.01463».fullIIAlpha_eq_invHarmCoeff_div`,
  `Papers.«arxiv-2607.01463».fullILambda_eq_fullIIAlpha`.
- **Constant-order expansion coefficients $u_j(d)$ and uniform inverse bound**:
  `Papers.«arxiv-2607.01463».fullIIUBernoulliSum`,
  `Papers.«arxiv-2607.01463».fullIIU`,
  `Papers.«arxiv-2607.01463».fullIIU_def`,
  `Papers.«arxiv-2607.01463».fullIIU_eq_sum_harmonicBernoulliCoeff`,
  `Papers.«arxiv-2607.01463».abs_inv_sN_sub_sum_le`.

## Source correspondence

- `d_CCP_03.tex`:
  - Appendix (`\label{a1}`–`\label{a4}`): smooth $N^{-1}$ expansion of $S_N(x)$ and $1 / S_N(x)$
    on $(0, 1]$, Hadamard decomposition $b_m(x; d) = \alpha_m(d) + x h_m(x; d)$, and uniform
    remainder bound (`fullIISCoeff`, `fullIIBCoeff`, `fullIIAlpha`, `fullIIHCoeff`,
    `abs_inv_sN_sub_sum_le`).
  - Section 3 & Remark `rem:d3` (`\label{thm:fullII}`, `\label{rem:d3}`): constant-order
    coefficients $u_j(d)$ (`fullIIU`) and identity $\lambda_m(d) = \alpha_{m+1}(d)$
    (`fullILambda_eq_fullIIAlpha`).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Nat Topology
namespace Papers.arxiv_2607_01463

/-! ### 1. Smooth Inverse Expansion Coefficients of $S_N(x)$ -/
/-- Auxiliary positive-order recursion for `fullIISCoeff`. -/
def fullIISCoeffSucc : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 0
  | m, d + 1, x => (1 - x) * fullIISCoeffSucc m d x + (d : ℝ) ^ (m + 1) * (1 - x) ^ d -
      x * ∑ k ∈ (Finset.Icc 1 m).attach, (d : ℝ) ^ k.1 * fullIISCoeffSucc (m - k.1) d x
termination_by m d _ => (m, d)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self d)
  · have hk := Finset.mem_Icc.mp k.2; exact Prod.Lex.left _ _ (by omega)
/-- Expansion coefficients $s_m(x; d)$ in the $N^{-1}$ expansion of $S_N(x)$. -/
def fullIISCoeff (d m : ℕ) (x : ℝ) : ℝ := match m with
  | 0 => ∑ k ∈ Finset.range d, (1 - x) ^ k
  | m' + 1 => fullIISCoeffSucc m' d x
/-- Zeroth expansion coefficient $s_0(x; d) = \sum_{k=0}^{d-1} (1 - x)^k$. -/
@[simp, grind =] theorem fullIISCoeff_zero (d : ℕ) (x : ℝ) :
    fullIISCoeff d 0 x = ∑ k ∈ Finset.range d, (1 - x) ^ k := rfl
/-- At `d = 0`, all positive-order coefficients $s_{m+1}(x; 0)$ vanish. -/
@[simp, grind =] theorem fullIISCoeff_succ_zero (m : ℕ) (x : ℝ) : fullIISCoeff 0 (m + 1) x = 0 := by
  simp [fullIISCoeff, fullIISCoeffSucc]
/-- Inductive step in `d` for positive-order coefficients $s_{m+1}(x; d + 1)$. -/
theorem fullIISCoeff_succ_succ (d m : ℕ) (x : ℝ) : fullIISCoeff (d + 1) (m + 1) x =
      (1 - x) * fullIISCoeff d (m + 1) x + (d : ℝ) ^ (m + 1) * (1 - x) ^ d -
        x * ∑ k ∈ Finset.Icc 1 m, (d : ℝ) ^ k * fullIISCoeff d (m + 1 - k) x := by
  change fullIISCoeffSucc m (d + 1) x = _
  rw [fullIISCoeffSucc, Finset.sum_attach (Finset.Icc 1 m)
    (fun k ↦ (d : ℝ) ^ k * fullIISCoeffSucc (m - k) d x)]
  refine congrArg (_ - x * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2; rw [show m + 1 - k = (m - k) + 1 by omega]; rfl
/-- At `d = 1`, `fullIISCoeff 1 0 x = 1`. -/
theorem fullIISCoeff_one_zero (x : ℝ) : fullIISCoeff 1 0 x = 1 := by simp
/-- At `d = 1`, all positive-order coefficients `fullIISCoeff 1 (m + 1) x` vanish. -/
@[simp, grind =] theorem fullIISCoeff_one_succ (m : ℕ) (x : ℝ) : fullIISCoeff 1 (m + 1) x = 0 := by
  rw [fullIISCoeff_succ_succ]; simp only [Nat.cast_zero, fullIISCoeff_succ_zero, mul_zero,
    zero_add, pow_zero, mul_one, zero_pow (Nat.succ_ne_zero m), zero_sub, neg_eq_zero]
  exact mul_eq_zero_of_right x (Finset.sum_eq_zero fun k hk ↦ by
    simp [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)])
/-- At `x = 0`, `fullIISCoeff d m 0` equals the power sum `powerSum d m`. -/
theorem fullIISCoeff_apply_zero (d m : ℕ) : fullIISCoeff d m 0 = powerSum d m := by
  cases m with | zero => simp [powerSum_def] | succ m => induction d with
    | zero => simp [powerSum_def]
    | succ d ih => rw [fullIISCoeff_succ_succ, ih]; simp [powerSum_def, Finset.sum_range_succ]
/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `fullIISCoeff d m` on `ℝ`. -/
theorem contDiff_fullIISCoeff (d m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fullIISCoeff d m) := by
  induction m using Nat.strong_induction_on generalizing d with | ind m ih => cases m with
    | zero => exact (funext (fullIISCoeff_zero d)) ▸ (by fun_prop)
    | succ m => induction d with
      | zero => exact (funext (fullIISCoeff_succ_zero m)) ▸ contDiff_const
      | succ d ihd =>
          rw [show fullIISCoeff (d + 1) (m + 1) = fun x ↦
              (1 - x) * fullIISCoeff d (m + 1) x + (d : ℝ) ^ (m + 1) * (1 - x) ^ d -
                x * ∑ k ∈ Finset.Icc 1 m, (d : ℝ) ^ k * fullIISCoeff d (m + 1 - k) x from
            funext (fullIISCoeff_succ_succ d m)]
          refine (((contDiff_const.sub contDiff_id).mul ihd).add
            (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow d))).sub
            (contDiff_id.mul (ContDiff.sum fun k hk ↦ ?_))
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          exact contDiff_const.mul (ih (m + 1 - k) (by omega) d)
/-- Smooth cutoff equal to `1` on `(-∞, 11/10]` and `0` on `[6/5, ∞)`. -/
def smoothCutoff (x : ℝ) : ℝ := Real.smoothTransition (12 - 10 * x)
/-- Smooth positive regularization of `fullIISCoeff d 0` on `ℝ` (`≥ 1 / 2` for `1 ≤ d`). -/
def s0Reg (d : ℕ) (x : ℝ) : ℝ := smoothCutoff x * fullIISCoeff d 0 x + (1 - smoothCutoff x)
private lemma contDiff_s0Reg (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (s0Reg d) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) smoothCutoff :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  exact (hc.mul (contDiff_fullIISCoeff d 0)).add (contDiff_const.sub hc)
private lemma s0Reg_eq_of_le {d : ℕ} {x : ℝ} (hx : x ≤ 11 / 10) :
    s0Reg d x = fullIISCoeff d 0 x := by
  simp [s0Reg, smoothCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 12 - 10 * x)]
private lemma one_half_le_s0Reg {d : ℕ} (hd : 1 ≤ d) (x : ℝ) : (1 / 2 : ℝ) ≤ s0Reg d x := by
  by_cases hx : x ≤ 6 / 5
  · have hs : (1 / 2 : ℝ) ≤ fullIISCoeff d 0 x := by
      by_cases hx1 : x ≤ 1
      · exact le_trans (by norm_num) (one_le_sum_one_sub_pow hd hx1)
      · push Not at hx1; have h := geom_sum_mul (1 - x) d
        rw [← fullIISCoeff_zero, show 1 - x - 1 = -x by ring] at h
        have hpow : (1 - x) ^ d ≤ 1 / 5 := (le_abs_self _).trans ((abs_pow (1 - x) d) ▸
          ((pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) d).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)).trans_eq (pow_one _))
        exact le_of_mul_le_mul_right (by linarith : (1 / 2 : ℝ) * x ≤ fullIISCoeff d 0 x * x)
          (by linarith)
    have h0 := Real.smoothTransition.nonneg (12 - 10 * x)
    have h1 := Real.smoothTransition.le_one (12 - 10 * x)
    dsimp only [s0Reg, smoothCutoff]; nlinarith
  · push Not at hx; rw [s0Reg, smoothCutoff,
      Real.smoothTransition.zero_of_nonpos (by linarith : 12 - 10 * x ≤ 0)]; norm_num
/-- Inverse series coefficients $b_m(x; d)$ of `(\label{a2})`, extended smoothly to `ℝ`. -/
def fullIIBCoeff (d : ℕ) : ℕ → ℝ → ℝ
  | 0, x => (s0Reg d x)⁻¹
  | m + 1, x => -(s0Reg d x)⁻¹ * ∑ j ∈ (Finset.Icc 1 (m + 1)).attach,
      fullIISCoeff d j.1 x * fullIIBCoeff d (m + 1 - j.1) x
termination_by m => m
decreasing_by have hj := Finset.mem_Icc.mp j.2; omega
/-- Zeroth inverse coefficient `fullIIBCoeff d 0 x = (s0Reg d x)⁻¹`. -/
theorem fullIIBCoeff_zero (d : ℕ) (x : ℝ) :
    fullIIBCoeff d 0 x = (s0Reg d x)⁻¹ := by rw [fullIIBCoeff]
/-- Recurrence for `fullIIBCoeff d (m + 1) x`. -/
theorem fullIIBCoeff_succ (d m : ℕ) (x : ℝ) : fullIIBCoeff d (m + 1) x =
    -(s0Reg d x)⁻¹ * ∑ j ∈ Finset.Icc 1 (m + 1),
      fullIISCoeff d j x * fullIIBCoeff d (m + 1 - j) x := by
  rw [fullIIBCoeff, Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun j ↦ fullIISCoeff d j x * fullIIBCoeff d (m + 1 - j) x)]
/-- On `x ≤ 11 / 10`, `fullIIBCoeff d 0 x = (fullIISCoeff d 0 x)⁻¹`. -/
theorem fullIIBCoeff_zero_of_le {d : ℕ} {x : ℝ} (hx : x ≤ 11 / 10) :
    fullIIBCoeff d 0 x = (fullIISCoeff d 0 x)⁻¹ := by rw [fullIIBCoeff_zero, s0Reg_eq_of_le hx]
/-- On `x ≤ 11 / 10`, `fullIIBCoeff d (m + 1)` satisfies `(\label{a2})`. -/
theorem fullIIBCoeff_succ_of_le {d : ℕ} (m : ℕ) {x : ℝ} (hx : x ≤ 11 / 10) :
    fullIIBCoeff d (m + 1) x = -(fullIISCoeff d 0 x)⁻¹ * ∑ j ∈ Finset.Icc 1 (m + 1),
      fullIISCoeff d j x * fullIIBCoeff d (m + 1 - j) x := by
  rw [fullIIBCoeff_succ, s0Reg_eq_of_le hx]
/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `fullIIBCoeff d m` on `ℝ` (`1 ≤ d`). -/
theorem contDiff_fullIIBCoeff {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fullIIBCoeff d m) := by
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (s0Reg d x)⁻¹) :=
    (contDiff_s0Reg d).inv fun x ↦ by linarith [one_half_le_s0Reg hd x]
  induction m using Nat.strong_induction_on with | ind m ih => cases m with
    | zero => exact (funext (fullIIBCoeff_zero d)) ▸ hinv
    | succ m =>
        rw [show fullIIBCoeff d (m + 1) = fun x ↦ -(s0Reg d x)⁻¹ * ∑ j ∈ Finset.Icc 1 (m + 1),
            fullIISCoeff d j x * fullIIBCoeff d (m + 1 - j) x from funext (fullIIBCoeff_succ d m)]
        refine hinv.neg.mul (ContDiff.sum fun j hj ↦ ?_)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact (contDiff_fullIISCoeff d j).mul (ih (m + 1 - j) (by omega))
/-- Boundary inverse coefficients $a_m(d) := b_m(0; d)$ of `(\label{a3})`. -/
def fullIIAlpha (d m : ℕ) : ℝ := fullIIBCoeff d m 0
/-- Definitional unfolding of `fullIIAlpha`. -/
theorem fullIIAlpha_def (d m : ℕ) : fullIIAlpha d m = fullIIBCoeff d m 0 := rfl
/-- Hadamard quotient functions $h_m(x; d) := \int_0^1 b_m'(t x; d)\,dt$ of `(\label{a4})`. -/
def fullIIHCoeff (d m : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, deriv (fullIIBCoeff d m) (t * x)
/-- Definitional unfolding of `fullIIHCoeff`. -/
theorem fullIIHCoeff_def (d m : ℕ) (x : ℝ) :
    fullIIHCoeff d m x = ∫ t in (0 : ℝ)..1, deriv (fullIIBCoeff d m) (t * x) := rfl
/-- Exact Hadamard decomposition `fullIIBCoeff d m x = fullIIAlpha d m + x * fullIIHCoeff d m x`. -/
theorem fullIIBCoeff_eq_fullIIAlpha_add_mul_fullIIHCoeff {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (x : ℝ) :
    fullIIBCoeff d m x = fullIIAlpha d m + x * fullIIHCoeff d m x := by
  by_cases hx : x = 0
  · subst hx; simp [fullIIAlpha_def]
  · have hb := contDiff_fullIIBCoeff hd m
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t : ℝ ↦ fullIIBCoeff d m (t * x))
      (f' := fun t : ℝ ↦ deriv (fullIIBCoeff d m) (t * x) * x)
      (fun t _ ↦ (((hb.differentiable (by decide)) (t * x)).hasDerivAt.comp t
        ((hasDerivAt_id t).mul_const x)).congr_deriv (by simp [mul_comm]))
      (((hb.continuous_deriv (by decide)).comp (by fun_prop)).mul
        continuous_const).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_mul_const, ← fullIIHCoeff_def] at hint
    simp only [one_mul, zero_mul, ← fullIIAlpha_def] at hint; linarith
/-- Quotient formula `fullIIHCoeff d m x = (fullIIBCoeff d m x - fullIIAlpha d m) / x` (`x ≠ 0`). -/
theorem fullIIHCoeff_eq_div {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    fullIIHCoeff d m x = (fullIIBCoeff d m x - fullIIAlpha d m) / x := by
  have h := fullIIBCoeff_eq_fullIIAlpha_add_mul_fullIIHCoeff hd m x; field_simp [hx]; linarith
/-- At `x = 0`, `fullIIHCoeff d m 0 = deriv (fullIIBCoeff d m) 0`. -/
theorem fullIIHCoeff_apply_zero (d m : ℕ) :
    fullIIHCoeff d m 0 = deriv (fullIIBCoeff d m) 0 := by simp [fullIIHCoeff_def]
private lemma hasDerivAt_integral_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ)
    (x₀ : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ k * iteratedDeriv (k + 1) g (t * x))
      (∫ t in (0 : ℝ)..1, t ^ (k + 1) * iteratedDeriv (k + 2) g (t * x₀)) x₀ := by
  have hc1 : Continuous (iteratedDeriv (k + 1) g) :=
    hg.continuous_iteratedDeriv (k + 1) (WithTop.coe_le_coe.mpr le_top)
  have hc2 : Continuous (iteratedDeriv (k + 2) g) :=
    hg.continuous_iteratedDeriv (k + 2) (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|x₀| + 1)) (b := |x₀| + 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  simpa only [intervalIntegral.integral_of_le zero_le_one] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun x t ↦ t ^ (k + 1) * iteratedDeriv (k + 2) g (t * x))
      (bound := fun _ ↦ max M 0)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun t : ℝ ↦
        t ^ k * iteratedDeriv (k + 1) g (t * x)).aestronglyMeasurable)
      (Continuous.integrableOn_Ioc (by fun_prop)) ((by fun_prop : Continuous fun t : ℝ ↦
        t ^ (k + 1) * iteratedDeriv (k + 2) g (t * x₀)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) x hx ↦ by
        have hx0 : |x - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        have htx : |t * x| ≤ |x₀| + 1 := by
          rw [abs_mul, abs_of_nonneg ht.1.le]; have htri := abs_add_le (x - x₀) x₀
          rw [sub_add_cancel] at htri; linarith [mul_le_of_le_one_left (abs_nonneg x) ht.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le (k + 1))]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
          ((Real.norm_eq_abs _ ▸ hM (t * x) (abs_le.mp htx)).trans (le_max_left _ _))))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max M 0))
      (Filter.Eventually.of_forall fun t x _ ↦ by
        have h2 := (hg.differentiable_iteratedDeriv (k + 1)
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (k + 1))) (t * x)).hasDerivAt
        rw [← iteratedDeriv_succ (n := k + 1)] at h2
        exact ((h2.comp x (by simpa using (hasDerivAt_id x).const_mul t)).const_mul
          (t ^ k)).congr_deriv (by rw [pow_succ]; ring))).2
private lemma contDiff_nat_integral_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (n k : ℕ), ContDiff ℝ n
      (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ k * iteratedDeriv (k + 1) g (t * x))
  | 0, k => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_integral_iteratedDeriv hg k x).continuousAt)
  | n + 1, k => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun x ↦ (hasDerivAt_integral_iteratedDeriv hg k x).differentiableAt, by simp,
        (funext fun x ↦ (hasDerivAt_integral_iteratedDeriv hg k x).deriv) ▸
          contDiff_nat_integral_iteratedDeriv hg n (k + 1)⟩
/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `fullIIHCoeff d m` on `ℝ` (`1 ≤ d`). -/
theorem contDiff_fullIIHCoeff {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fullIIHCoeff d m) := contDiff_infty.mpr fun n ↦
  (funext fun x ↦ by simp [fullIIHCoeff_def, iteratedDeriv_one] : fullIIHCoeff d m =
    fun x ↦ ∫ t in (0 : ℝ)..1, t ^ 0 * iteratedDeriv (0 + 1) (fullIIBCoeff d m) (t * x)) ▸
    contDiff_nat_integral_iteratedDeriv (contDiff_fullIIBCoeff hd m) n 0
/-- Relation `fullIIAlpha d m = invHarmCoeff d m / d` for `1 ≤ d` and all `m`. -/
theorem fullIIAlpha_eq_invHarmCoeff_div {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    fullIIAlpha d m = invHarmCoeff d m / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : fullIISCoeff d 0 0 = (d : ℝ) := by simp [fullIISCoeff_apply_zero, powerSum_def]
  induction m using Nat.strong_induction_on with | ind m ih => cases m with
    | zero => rw [fullIIAlpha_def, fullIIBCoeff_zero_of_le (by norm_num), hs0, invHarmCoeff_zero,
        one_div]
    | succ m =>
        rw [fullIIAlpha_def, fullIIBCoeff_succ_of_le m (by norm_num), hs0, invHarmCoeff_succ]
        have hsum : (∑ j ∈ Finset.Icc 1 (m + 1),
              fullIISCoeff d j 0 * fullIIBCoeff d (m + 1 - j) 0) =
            ∑ j ∈ Finset.Icc 1 (m + 1), sigmaRatio d j * invHarmCoeff d (m + 1 - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [fullIISCoeff_apply_zero, ← fullIIAlpha_def, ih (m + 1 - j) (by omega), sigmaRatio_def]
          field_simp [hd_ne]
        rw [hsum]; field_simp [hd_ne]
/-- Identity `\lambda_m(d) = \alpha_{m+1}(d)` of `\label{rem:d3}` (`1 ≤ d`). -/
theorem fullILambda_eq_fullIIAlpha {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    fullILambda d m = fullIIAlpha d (m + 1) := by
  rw [fullILambda_def, fullIIAlpha_eq_invHarmCoeff_div hd (m + 1)]
/-- Auxiliary Bernoulli-derivative sum appearing in `fullIIU`. -/
def fullIIUBernoulliSum (d j : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 ((j + 1) / 2), (_root_.bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) *
    (iteratedDeriv (2 * r - 1) (fullIIHCoeff d (j + 1 - 2 * r)) 1 -
      iteratedDeriv (2 * r - 1) (fullIIHCoeff d (j + 1 - 2 * r)) 0)
/-- Definitional unfolding of `fullIIUBernoulliSum`. -/
theorem fullIIUBernoulliSum_def (d j : ℕ) : fullIIUBernoulliSum d j =
    ∑ r ∈ Finset.Icc 1 ((j + 1) / 2), (_root_.bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) *
      (iteratedDeriv (2 * r - 1) (fullIIHCoeff d (j + 1 - 2 * r)) 1 -
        iteratedDeriv (2 * r - 1) (fullIIHCoeff d (j + 1 - 2 * r)) 0) := rfl
/-- Constant-order asymptotic expansion coefficients $u_j(d)$ of `\label{thm:fullII}`. -/
def fullIIU (d j : ℕ) : ℝ := Real.eulerMascheroniConstant * fullIIAlpha d (j + 1) +
    (∫ x in (0 : ℝ)..1, fullIIHCoeff d (j + 1) x) +
    (fullIIAlpha d j + fullIIHCoeff d j 1 - fullIIHCoeff d j 0) / 2 -
    (∑ r ∈ Finset.Icc 1 ((j + 1) / 2),
      (_root_.bernoulli (2 * r) : ℝ) / (2 * (r : ℝ)) * fullIIAlpha d (j + 1 - 2 * r)) +
    fullIIUBernoulliSum d j
/-- Definitional unfolding of `fullIIU`. -/
theorem fullIIU_def (d j : ℕ) : fullIIU d j = Real.eulerMascheroniConstant * fullIIAlpha d (j + 1) +
      (∫ x in (0 : ℝ)..1, fullIIHCoeff d (j + 1) x) +
      (fullIIAlpha d j + fullIIHCoeff d j 1 - fullIIHCoeff d j 0) / 2 -
      (∑ r ∈ Finset.Icc 1 ((j + 1) / 2),
        (_root_.bernoulli (2 * r) : ℝ) / (2 * (r : ℝ)) * fullIIAlpha d (j + 1 - 2 * r)) +
      fullIIUBernoulliSum d j := rfl
private lemma sum_Icc_half_eq_sum_range (M : ℕ) (g : ℕ → ℝ) : (∑ r ∈ Finset.Icc 1 (M / 2), g r) =
      ∑ s ∈ Finset.range (M + 1), if 2 ≤ s ∧ s % 2 = 0 then g (s / 2) else 0 := by
  symm; rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 (M / 2)).image (2 * ·))
    (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
    (fun s hs hnot ↦ by
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hs hnot
      exact ite_eq_right_iff.mpr fun ⟨h2, hmod⟩ ↦
        False.elim (hnot (s / 2) ⟨by omega, by omega⟩ (by omega))),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; have := (Finset.mem_Icc.mp hr).1
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
    Nat.mul_div_cancel_left _ (by decide)]
/-- Cauchy-product reformulation of `fullIIU d j` using `Real.harmonicBernoulliCoeff`. -/
theorem fullIIU_eq_sum_harmonicBernoulliCoeff (d j : ℕ) : fullIIU d j =
      (∑ s ∈ Finset.range (j + 2), Real.harmonicBernoulliCoeff s * fullIIAlpha d (j + 1 - s)) +
        (∫ x in (0 : ℝ)..1, fullIIHCoeff d (j + 1) x) +
        (fullIIHCoeff d j 1 - fullIIHCoeff d j 0) / 2 + fullIIUBernoulliSum d j := by
  rw [fullIIU_def, sum_Icc_half_eq_sum_range (j + 1), Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [show ¬(2 ≤ 1 ∧ 1 % 2 = 0) by decide,
    ↓reduceIte, add_zero, Nat.sub_zero, zero_add,
    Real.harmonicBernoulliCoeff_zero, Real.harmonicBernoulliCoeff_one,
    show j + 1 - 1 = j by omega]
  rw [ite_eq_right_iff.mpr (by omega), add_zero]
  have hsum_eq : (-(∑ x ∈ Finset.range j, if 2 ≤ x + 1 + 1 ∧ (x + 1 + 1) % 2 = 0 then
        (_root_.bernoulli (2 * ((x + 1 + 1) / 2)) : ℝ) / (2 * (((x + 1 + 1) / 2 : ℕ) : ℝ)) *
          fullIIAlpha d (j + 1 - 2 * ((x + 1 + 1) / 2)) else 0)) =
      ∑ k ∈ Finset.range j,
        Real.harmonicBernoulliCoeff (k + 1 + 1) * fullIIAlpha d (j + 1 - (k + 1 + 1)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : 2 ≤ k + k + 1 + 1 ∧ (k + k + 1 + 1) % 2 = 0 := ⟨by omega, by omega⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
        show 2 * ((k + k + 1 + 1) / 2) = 2 * (k + 1) by omega,
        show j + 1 - 2 * (k + 1) = j + 1 - (k + k + 1 + 1) by omega,
        show k + k + 1 + 1 = 2 * (k + 1) by omega,
        Real.harmonicBernoulliCoeff_two_mul_of_pos (by omega : 1 ≤ k + 1),
        Nat.mul_div_cancel_left (k + 1) (by decide)]
      ring
    · have hnot : ¬(2 ≤ 2 * k + 1 + 1 + 1 ∧ (2 * k + 1 + 1 + 1) % 2 = 0) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        Real.harmonicBernoulliCoeff_odd_of_three_le ⟨k + 1, by omega⟩ (by omega),
        neg_zero, zero_mul]
  rw [sub_eq_add_neg _ (∑ x ∈ Finset.range j, _), hsum_eq]; ring
/-! ### 2. Uniform All-Orders Inverse Expansion of $S_N(x)$ -/
private def prodFactor (d : ℕ) (x N : ℝ) : ℝ := ∏ r ∈ Finset.range d, (1 - x / (1 - (r : ℝ) / N))
private def truncProd (d L : ℕ) (x N : ℝ) : ℝ :=
  (1 - x) ^ d - x * ∑ m ∈ Finset.Icc 1 L, fullIISCoeff d m x * (N ^ m)⁻¹
private lemma exists_abs_bound_on_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hM x hx).trans (le_max_left _ _)
private noncomputable def smoothIccBound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) : ℝ :=
  Classical.choose (exists_abs_bound_on_Icc
    (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn)
private lemma smoothIccBound_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    0 ≤ smoothIccBound hf k := (Classical.choose_spec (exists_abs_bound_on_Icc
  (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn)).1
private lemma abs_iteratedDeriv_le_smoothIccBound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |iteratedDeriv k f x| ≤ smoothIccBound hf k :=
  (Classical.choose_spec (exists_abs_bound_on_Icc
    (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn)).2 x hx
private lemma abs_le_smoothIccBound_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |f x| ≤ smoothIccBound hf 0 := by
  simpa only [iteratedDeriv_zero] using abs_iteratedDeriv_le_smoothIccBound hf 0 hx
private lemma one_sub_one_sub_pow_eq (d : ℕ) (x : ℝ) :
    1 - (1 - x) ^ d = x * fullIISCoeff d 0 x := by
  rw [fullIISCoeff_zero]; have h := geom_sum_mul (1 - x) d; rw [show 1 - x - 1 = -x by ring] at h
  linarith
private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]
private lemma abs_sum_coeff_inv_pow_le (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (f m)) {N : ℝ} (hN1 : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∑ m ∈ S, f m x * (N ^ m)⁻¹| ≤ ∑ m ∈ S, smoothIccBound (hf m) 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (zero_lt_one.trans_le hN1) m))]
  exact (mul_le_mul (abs_le_smoothIccBound_zero (hf m) hx)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hN1 (n := m))) (by positivity)
    (smoothIccBound_nonneg _ 0)).trans_eq (mul_one _)
private lemma abs_tail_double_sum_le (S T : Finset ℕ) (f g Mf Mg : ℕ → ℝ) (L : ℕ) {N : ℝ}
    (hN1 : 1 ≤ N) (hf : ∀ m ∈ S, |f m| ≤ Mf m) (hg : ∀ k ∈ T, |g k| ≤ Mg k)
    (hMf : ∀ m ∈ S, 0 ≤ Mf m) (hMg : ∀ k ∈ T, 0 ≤ Mg k) :
    |∑ m ∈ S, ∑ k ∈ T, if L + 1 ≤ m + k then f m * g k * (N ^ (m + k))⁻¹ else 0| ≤
      (∑ m ∈ S, ∑ k ∈ T, Mf m * Mg k) * (N ^ (L + 1))⁻¹ := by
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1; rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_); split_ifs with hmk
  · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hN_pos (m + k)))]
    exact mul_le_mul (mul_le_mul (hf m hm) (hg k hk) (abs_nonneg _) (hMf m hm))
      (inv_anti₀ (pow_pos hN_pos (L + 1)) (pow_le_pow_right₀ hN1 hmk))
      (by positivity) (mul_nonneg (hMf m hm) (hMg k hk))
  · rw [abs_zero]; exact mul_nonneg (mul_nonneg (hMf m hm) (hMg k hk))
      (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hN1) _))
private lemma geom_sum_Icc_inv (d N : ℝ) (L : ℕ) : (1 - d / N) *
    (1 + ∑ k ∈ Finset.Icc 1 L, d ^ k * (N ^ k)⁻¹) = 1 - d ^ (L + 1) * (N ^ (L + 1))⁻¹ := by
  induction L with | zero => simp [div_eq_mul_inv] | succ L ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos L), ← add_assoc, mul_add, ih, div_eq_mul_inv,
      pow_succ, pow_succ, mul_inv]; ring
private lemma cauchy_prod_Icc_split (f g : ℕ → ℝ) (a L : ℕ) (N : ℝ) :
    (∑ m ∈ Finset.Icc a L, f m * (N ^ m)⁻¹) * (∑ k ∈ Finset.Icc a L, g k * (N ^ k)⁻¹) =
      (∑ n ∈ Finset.Icc a L, (∑ k ∈ Finset.Icc a (n - a), g k * f (n - k)) * (N ^ n)⁻¹) +
      ∑ m ∈ Finset.Icc a L, ∑ k ∈ Finset.Icc a L,
        if L + 1 ≤ m + k then g k * f m * (N ^ (m + k))⁻¹ else 0 := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun k _ ↦ (show f m * (N ^ m)⁻¹ * (g k * (N ^ k)⁻¹) =
      (if m + k ≤ L then g k * f m * (N ^ (m + k))⁻¹ else 0) +
      (if L + 1 ≤ m + k then g k * f m * (N ^ (m + k))⁻¹ else 0) by
      rw [pow_add, mul_inv]; split_ifs <;> first | omega | ring), Finset.sum_add_distrib]
  refine congrArg (· + _) ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma', Finset.sum_sigma',
    ← Finset.sum_filter_of_ne (p := fun q : Σ _ : ℕ, ℕ ↦ q.1 + q.2 ≤ L)
      (fun q _ hne ↦ by by_contra h; exact hne (ite_eq_right_iff.mpr fun h' ↦ absurd h' h))]
  refine Finset.sum_nbij' (fun q : Σ _ : ℕ, ℕ ↦ ⟨q.1 + q.2, q.2⟩)
    (fun r : Σ _ : ℕ, ℕ ↦ ⟨r.1 - r.2, r.2⟩)
    (fun q hq ↦ by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hr ⊢; omega)
    (fun _ _ ↦ Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun r hr ↦ by
      have hr' := Finset.mem_Icc.mp (Finset.mem_sigma.mp hr).2
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hq
      dsimp; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq.2 h), Nat.add_sub_cancel])
private lemma exists_truncProd_sub_prodFactor_bound (d L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 * d ≤ N → 1 ≤ N → ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      |truncProd d L x (N : ℝ) - prodFactor d x (N : ℝ)| ≤ C * |x| * ((N : ℝ) ^ (L + 1))⁻¹ := by
  induction d with
  | zero => refine ⟨0, le_rfl, fun {N} _ _ {x} _ ↦ ?_⟩
            have hsum : (∑ m ∈ Finset.Icc 1 L, fullIISCoeff 0 m x * ((N : ℝ) ^ m)⁻¹) = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                  ⟨m - 1, by have := (Finset.mem_Icc.mp hm).1; omega⟩
                simp [fullIISCoeff_succ_zero]
            simp [truncProd, prodFactor, hsum]
  | succ d ih =>
      obtain ⟨C₀, _, hC₀⟩ := ih
      let M_fun : ℕ → ℝ := fun m ↦ smoothIccBound (contDiff_fullIISCoeff d m) 0
      let K_A : ℝ := 1 + ∑ m ∈ Finset.Icc 1 L, M_fun m
      let K_cross : ℝ := ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 L, (d : ℝ) ^ k * M_fun m
      have hK_A_nn : 0 ≤ K_A :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun m _ ↦ smoothIccBound_nonneg _ 0)
      refine ⟨3 * C₀ + 2 * K_A * (d : ℝ) ^ (L + 1) + K_cross, by
        have : 0 ≤ K_cross := Finset.sum_nonneg fun m _ ↦
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (smoothIccBound_nonneg _ 0)
        positivity, ?_⟩
      intro N hdN hN1 x ⟨hx0, hx1⟩; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hden_ge : (1 / 2 : ℝ) ≤ 1 - (d : ℝ) / (N : ℝ) := by
        have : 2 * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ N)
        rw [le_sub_comm]; norm_num; rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
      have hden_pos : 0 < 1 - (d : ℝ) / (N : ℝ) := by linarith
      let A := prodFactor d x (N : ℝ); let Ahat := truncProd d L x (N : ℝ)
      let B := 1 - x / (1 - (d : ℝ) / (N : ℝ))
      let Bhat := (1 - x) - x * ∑ k ∈ Finset.Icc 1 L, (d : ℝ) ^ k * ((N : ℝ) ^ k)⁻¹
      have hB_abs : |B| ≤ 3 := by
        have : x / (1 - (d : ℝ) / (N : ℝ)) ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
        rw [abs_le]; constructor <;> dsimp only [B] <;> linarith [div_nonneg hx0 hden_pos.le]
      have hB_diff_abs : |Bhat - B| ≤ 2 * (d : ℝ) ^ (L + 1) * |x| * ((N : ℝ) ^ (L + 1))⁻¹ := by
        have hterm_nn : 0 ≤ (d : ℝ) ^ (L + 1) * ((N : ℝ) ^ (L + 1))⁻¹ := by positivity
        rw [show Bhat - B =
              x * ((d : ℝ) ^ (L + 1) * ((N : ℝ) ^ (L + 1))⁻¹ / (1 - (d : ℝ) / (N : ℝ))) by
            rw [mul_div_assoc', eq_div_iff_mul_eq hden_pos.ne']; dsimp only [Bhat, B]
            linear_combination
              mul_div_cancel₀ x hden_pos.ne' - x * geom_sum_Icc_inv (d : ℝ) (N : ℝ) L,
          abs_mul, abs_div, abs_of_pos hden_pos, abs_of_nonneg hterm_nn]
        have hdiv_le :
            (d : ℝ) ^ (L + 1) * ((N : ℝ) ^ (L + 1))⁻¹ / (1 - (d : ℝ) / (N : ℝ)) ≤
              2 * (d : ℝ) ^ (L + 1) * ((N : ℝ) ^ (L + 1))⁻¹ :=
          (div_le_iff₀ hden_pos).mpr (by nlinarith)
        exact (mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)).trans_eq (by ring)
      have hAhat_abs : |Ahat| ≤ K_A := ((abs_sub _ _).trans (add_le_add
        ((abs_pow _ d).trans_le
          (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)))
        ((abs_mul _ _).trans_le (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_sum_coeff_inv_pow_le _ _ (contDiff_fullIISCoeff d) hN_ge1 ⟨hx0, hx1⟩)
          (abs_nonneg _) zero_le_one)))).trans_eq (by dsimp only [K_A]; ring)
      have hcross_id : truncProd (d + 1) L x (N : ℝ) - Ahat * Bhat =
          -(x ^ 2 * ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 L, if L + 1 ≤ m + k then
              fullIISCoeff d m x * (d : ℝ) ^ k * ((N : ℝ) ^ (m + k))⁻¹ else 0) := by
        have hsum_d1 : (∑ n ∈ Finset.Icc 1 L, fullIISCoeff (d + 1) n x * ((N : ℝ) ^ n)⁻¹) =
            (∑ n ∈ Finset.Icc 1 L, fullIISCoeff d n x * ((N : ℝ) ^ n)⁻¹) +
            (∑ n ∈ Finset.Icc 1 L, (d : ℝ) ^ n * (1 - x) ^ d * ((N : ℝ) ^ n)⁻¹) +
            (∑ n ∈ Finset.Icc 1 L, (-x * fullIISCoeff d n x) * ((N : ℝ) ^ n)⁻¹) -
            x * ∑ n ∈ Finset.Icc 1 L,
              (∑ k ∈ Finset.Icc 1 (n - 1), (d : ℝ) ^ k * fullIISCoeff d (n - k) x) *
                ((N : ℝ) ^ n)⁻¹ := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
            ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := (Finset.mem_Icc.mp hn).1; omega⟩
          rw [fullIISCoeff_succ_succ, Nat.add_sub_cancel]; ring
        dsimp only [truncProd, Ahat, Bhat]
        rw [hsum_d1, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_add, mul_add,
          show (x * ∑ m ∈ Finset.Icc 1 L, fullIISCoeff d m x * ((N : ℝ) ^ m)⁻¹) *
            (x * ∑ k ∈ Finset.Icc 1 L, (d : ℝ) ^ k * ((N : ℝ) ^ k)⁻¹) =
            x ^ 2 * ((∑ m ∈ Finset.Icc 1 L, fullIISCoeff d m x * ((N : ℝ) ^ m)⁻¹) *
              (∑ k ∈ Finset.Icc 1 L, (d : ℝ) ^ k * ((N : ℝ) ^ k)⁻¹)) by ring,
          cauchy_prod_Icc_split (fun m ↦ fullIISCoeff d m x) (fun k ↦ (d : ℝ) ^ k) 1 L (N : ℝ),
          show (∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 L,
            if L + 1 ≤ m + k then (d : ℝ) ^ k * fullIISCoeff d m x * ((N : ℝ) ^ (m + k))⁻¹ else 0) =
            ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 L, if L + 1 ≤ m + k then
              fullIISCoeff d m x * (d : ℝ) ^ k * ((N : ℝ) ^ (m + k))⁻¹ else 0 from
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring,
          mul_add]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [show ∀ (A B C D E F1 F2 G H I J : ℝ),
              A - (B + C + D - E) - ((F1 - F2 - G) - (H - (I + J))) =
              (A - (F1 - F2)) + (G + H - B - C - D) + (E - I) - J by intros; ring,
          show (1 - x) ^ (d + 1) - ((1 - x) ^ d * 1 - (1 - x) ^ d * x) = 0 by ring,
          show (∑ n ∈ Finset.Icc 1 L, x * (x * ∑ k ∈ Finset.Icc 1 (n - 1),
              (d : ℝ) ^ k * fullIISCoeff d (n - k) x * ((N : ℝ) ^ n)⁻¹)) -
            (∑ n ∈ Finset.Icc 1 L, x ^ 2 * ∑ k ∈ Finset.Icc 1 (n - 1),
              (d : ℝ) ^ k * fullIISCoeff d (n - k) x * ((N : ℝ) ^ n)⁻¹) = 0 by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun n _ ↦ by ring,
          zero_add, add_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_zero (fun m _ ↦ by ring), zero_sub]
      have hcross_abs : |truncProd (d + 1) L x (N : ℝ) - Ahat * Bhat| ≤
          K_cross * |x| * ((N : ℝ) ^ (L + 1))⁻¹ := by
        rw [hcross_id, abs_neg, abs_mul, abs_sq, show K_cross =
          ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 L, M_fun m * (d : ℝ) ^ k from
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
        refine (mul_le_mul (by rw [abs_of_nonneg hx0]; nlinarith : x ^ 2 ≤ |x|)
          (abs_tail_double_sum_le (Finset.Icc 1 L) (Finset.Icc 1 L)
            (fun m ↦ fullIISCoeff d m x) (fun k ↦ (d : ℝ) ^ k) M_fun (fun k ↦ (d : ℝ) ^ k) L hN_ge1
            (fun m _ ↦ abs_le_smoothIccBound_zero _ ⟨hx0, hx1⟩)
            (fun k _ ↦ by rw [abs_of_nonneg (by positivity)])
            (fun _ _ ↦ smoothIccBound_nonneg _ 0) (fun _ _ ↦ by positivity))
          (abs_nonneg _) (abs_nonneg x)).trans_eq (by ring)
      rw [show truncProd (d + 1) L x (N : ℝ) - prodFactor (d + 1) x (N : ℝ) =
          (Ahat - A) * B + Ahat * (Bhat - B) + (truncProd (d + 1) L x (N : ℝ) - Ahat * Bhat) by
        dsimp only [A, Ahat, B, Bhat]; rw [prodFactor, Finset.prod_range_succ, ← prodFactor]; ring]
      have htri := abs_add3_le ((Ahat - A) * B) (Ahat * (Bhat - B))
        (truncProd (d + 1) L x (N : ℝ) - Ahat * Bhat)
      simp only [abs_mul] at htri; exact htri.trans ((add_le_add (add_le_add
        (mul_le_mul (hC₀ (by omega) hN1 ⟨hx0, hx1⟩) hB_abs (abs_nonneg _) (by positivity))
        (mul_le_mul hAhat_abs hB_diff_abs (abs_nonneg _) hK_A_nn)) hcross_abs).trans_eq (by ring))
private lemma abs_sN_sub_sum_le (d L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 * d ≤ N → 1 ≤ N → ∀ {x : ℝ}, 0 < x → x ≤ 1 →
      |(1 - prodFactor d x (N : ℝ)) / x -
          ∑ m ∈ Finset.range (L + 1), fullIISCoeff d m x * ((N : ℝ) ^ m)⁻¹| ≤
        C * ((N : ℝ) ^ (L + 1))⁻¹ := by
  obtain ⟨C, hC_nn, hC⟩ := exists_truncProd_sub_prodFactor_bound d L
  have hsum_eq : ∀ {N : ℕ} {x : ℝ},
      (∑ k ∈ Finset.range L, fullIISCoeff d (k + 1) x * ((N : ℝ) ^ (k + 1))⁻¹) =
        ∑ m ∈ Finset.Icc 1 L, fullIISCoeff d m x * ((N : ℝ) ^ m)⁻¹ := fun {N x} ↦
    Finset.sum_nbij' (fun m ↦ m + 1) (fun m ↦ m - 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun _ _ ↦ by omega) (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega) (fun _ _ ↦ rfl)
  refine ⟨C, hC_nn, @fun N hdN hN1 x hx0 hx1 ↦ ?_⟩; rw [show (1 - prodFactor d x (N : ℝ)) / x -
      ∑ m ∈ Finset.range (L + 1), fullIISCoeff d m x * ((N : ℝ) ^ m)⁻¹ =
      (truncProd d L x (N : ℝ) - prodFactor d x (N : ℝ)) / x by
    rw [Finset.sum_range_succ', pow_zero, inv_one, mul_one, hsum_eq, truncProd]
    field_simp [hx0.ne']; linarith [one_sub_one_sub_pow_eq d x],
    abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  have hbound := hC hdN hN1 ⟨hx0.le, hx1⟩; rw [abs_of_pos hx0] at hbound; linarith
private lemma prodFactor_lt_one {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) : prodFactor d x (N : ℝ) < 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let root : ℕ → ℝ := fun j ↦ 1 - (j : ℝ) / (N : ℝ)
  have hroot_pos : ∀ j < d, 0 < root j := fun j hj ↦ by
    dsimp only [root]; rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast (hj.trans_le hdN)
  by_cases hhit : ∃ j < d, x = root j
  · rcases hhit with ⟨j, hj, rfl⟩; dsimp only [prodFactor]
    linarith [Finset.prod_eq_zero (f := fun r ↦ 1 - root j / root r)
      (Finset.mem_range.mpr hj) (by rw [div_self (hroot_pos j hj).ne', sub_self])]
  · push Not at hhit
    by_cases hbelow : x ≤ root (d - 1)
    · have hnn : ∀ j ∈ Finset.range d, 0 ≤ 1 - x / root j := fun j hj ↦ by
        have := Finset.mem_range.mp hj; rw [sub_nonneg, div_le_one (hroot_pos j ‹_›)]
        exact hbelow.trans (by dsimp [root]; gcongr; exact_mod_cast (by omega : j ≤ d - 1))
      dsimp only [prodFactor]; rw [← Finset.mul_prod_erase (Finset.range d) (fun r ↦ 1 - x / root r)
        (Finset.mem_range.mpr hd)]
      have hmul := mul_le_of_le_one_right (hnn 0 (Finset.mem_range.mpr hd))
        (Finset.prod_le_one₀ (s := (Finset.range d).erase 0) (f := fun j ↦ 1 - x / root j)
          (fun j hj ↦ hnn j (Finset.erase_subset 0 (Finset.range d) hj))
          (fun j hj ↦ sub_le_self _ (div_nonneg hx0.le
            (hroot_pos j (Finset.mem_range.mp (Finset.erase_subset 0 (Finset.range d) hj))).le)))
      dsimp only [root] at hmul ⊢
      simp only [Nat.cast_zero, zero_div, sub_zero, div_one] at hmul ⊢; linarith
    · push Not at hbelow
      let below : Finset ℕ := (Finset.range d).filter (fun j ↦ root j < x)
      have hne : below.Nonempty :=
        ⟨d - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbelow⟩⟩
      let r : ℕ := below.min' hne - 1; have hmin := Finset.mem_filter.mp (Finset.min'_mem below hne)
      have hmin_lt : below.min' hne < d := Finset.mem_range.mp hmin.1
      have hmin_pos : 1 ≤ below.min' hne := by
        by_contra h0; have heq : below.min' hne = 0 := by omega
        have hgt := hmin.2; rw [heq] at hgt
        simp only [root, Nat.cast_zero, zero_div, sub_zero] at hgt; linarith
      have hr_lt : r + 1 < d := by dsimp only [r]; omega
      have hx_lt_r : x < root r := lt_of_le_of_ne (by
        by_contra hlt; push Not at hlt; have := Finset.min'_le below r
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [r]; omega), hlt⟩)
        dsimp only [r] at this; omega) (hhit r (by omega))
      have hx_gt_r1 : root (r + 1) < x :=
        (show r + 1 = below.min' hne by dsimp only [r]; omega) ▸ hmin.2
      refine (le_abs_self _).trans_lt ?_; dsimp only [prodFactor]
      rw [Finset.abs_prod, show Finset.range d = Finset.range (r + 1) ∪ Finset.Ico (r + 1) d by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
          Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hleft_le : (∏ j ∈ Finset.range (r + 1), |1 - x / root j|) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ by
          have hj_le : j ≤ r := by have := Finset.mem_range.mp hj; omega
          have hrj := hroot_pos j (by omega)
          have hpos : 0 ≤ 1 - x / root j := by
            rw [sub_nonneg, div_le_one hrj]
            have hrr : root r ≤ root j := by dsimp [root]; gcongr
            linarith
          rw [abs_of_nonneg hpos]; exact sub_le_self _ (div_nonneg hx0.le hrj.le)
      have habs_j : ∀ j ∈ Finset.Ico (r + 1) d,
          |1 - x / root j| = (x - root j) / root j := fun j hj ↦ by
        obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj; have hrj := hroot_pos j hjd
        have hneg : 1 - x / root j < 0 := by
          rw [sub_neg, one_lt_div hrj]
          have hrr : root j ≤ root (r + 1) := by dsimp [root]; gcongr
          linarith
        rw [abs_of_neg hneg]; field_simp [hrj.ne']; ring
      have hratio_j : ∀ j ∈ Finset.Ico (r + 1) d,
          (root r - root j) / root j = ((j : ℝ) - (r : ℝ)) / ((N : ℝ) - (j : ℝ)) := fun j hj ↦ by
        obtain ⟨_, hjd⟩ := Finset.mem_Ico.mp hj
        have hNj : (0 : ℝ) < (N : ℝ) - (j : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : j < N))
        dsimp only [root]; field_simp [hN_pos.ne', hNj.ne']; ring
      have hle_j : ∀ j ∈ Finset.Ico (r + 1) d,
          |1 - x / root j| ≤ ((j : ℝ) - (r : ℝ)) / ((N : ℝ) - (j : ℝ)) := fun j hj ↦ by
        obtain ⟨_, hjd⟩ := Finset.mem_Ico.mp hj; have hrj := hroot_pos j hjd
        rw [habs_j j hj, ← hratio_j j hj]; gcongr
      have hr1_mem : r + 1 ∈ Finset.Ico (r + 1) d := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hprod_lt : (∏ j ∈ Finset.Ico (r + 1) d, |1 - x / root j|) <
          ∏ j ∈ Finset.Ico (r + 1) d, ((j : ℝ) - (r : ℝ)) / ((N : ℝ) - (j : ℝ)) := by
        rw [← Finset.mul_prod_erase (Finset.Ico (r + 1) d) (fun j ↦ |1 - x / root j|) hr1_mem,
          ← Finset.mul_prod_erase (Finset.Ico (r + 1) d)
            (fun j ↦ ((j : ℝ) - (r : ℝ)) / ((N : ℝ) - (j : ℝ))) hr1_mem]
        refine (mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (s := (Finset.Ico (r + 1) d).erase (r + 1))
              (fun _ _ ↦ abs_nonneg _)
              (fun j hj ↦ hle_j j (Finset.erase_subset _ _ hj))) (abs_nonneg _)).trans_lt
          ((mul_lt_mul_iff_of_pos_right (Finset.prod_pos fun j hj ↦ by
              have := Finset.mem_Ico.mp (Finset.erase_subset _ _ hj)
              exact div_pos (sub_pos.mpr (by exact_mod_cast (by omega : r < j)))
                (sub_pos.mpr (by exact_mod_cast (by omega : j < N))))).mpr
            (by have hr1 := hroot_pos (r + 1) (by omega)
                rw [habs_j _ hr1_mem, ← hratio_j _ hr1_mem]; gcongr))
      have hnum_eq : (∏ j ∈ Finset.Ico (r + 1) d, ((j : ℝ) - (r : ℝ))) =
          ∏ j ∈ Finset.Ico (r + 1) d, ((d : ℝ) - (j : ℝ)) :=
        Finset.prod_nbij' (fun j : ℕ ↦ d + r - j) (fun j : ℕ ↦ d + r - j)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_Ico] at hj
            have hj_le : j ≤ d + r := by omega
            rw [Nat.cast_sub hj_le, Nat.cast_add]; ring)
      have hprod_le1 : (∏ j ∈ Finset.Ico (r + 1) d,
          ((j : ℝ) - (r : ℝ)) / ((N : ℝ) - (j : ℝ))) ≤ 1 := by
        rw [Finset.prod_div_distrib, div_le_one (Finset.prod_pos fun j hj ↦
              sub_pos.mpr (by exact_mod_cast (by have := Finset.mem_Ico.mp hj; omega : j < N))),
            hnum_eq]
        exact Finset.prod_le_prod₀ (s := Finset.Ico (r + 1) d)
          (fun j hj ↦ sub_nonneg.mpr (by exact_mod_cast
            (by have := Finset.mem_Ico.mp hj; omega : j ≤ d)))
          (fun j hj ↦ sub_le_sub_right
            (by exact_mod_cast (by have := Finset.mem_Ico.mp hj; omega : d ≤ N)) _)
      change (∏ j ∈ Finset.range (r + 1), |1 - x / root j|) *
        (∏ j ∈ Finset.Ico (r + 1) d, |1 - x / root j|) < 1
      exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hleft_le).trans_lt
        (hprod_lt.trans_le hprod_le1)
private lemma exists_sN_pos_lower_bound {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∃ m : ℝ, 0 < m ∧ ∀ {x : ℝ}, 0 < x → x ≤ 1 → m ≤ (1 - prodFactor d x (N : ℝ)) / x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); let a : ℝ := 1 / (2 * (N : ℝ))
  have ha0 : 0 < a := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, ⟨(div_le_one (by positivity)).mpr (by linarith), le_rfl⟩⟩
    (ContinuousOn.div (continuous_const.sub (show Continuous fun x : ℝ ↦
        ∏ r ∈ Finset.range d, (1 - x / (1 - (r : ℝ) / (N : ℝ))) by fun_prop)).continuousOn
      continuousOn_id fun x hx ↦ (ha0.trans_le hx.1).ne')
  have hx₀0 : 0 < x₀ := ha0.trans_le hx₀.1; refine ⟨min 1 ((1 - prodFactor d x₀ (N : ℝ)) / x₀),
    lt_min zero_lt_one (div_pos (sub_pos.mpr (prodFactor_lt_one hd hdN hx₀0 hx₀.2)) hx₀0),
    fun {x} hx0 hx1 ↦ ?_⟩
  by_cases hxa : a ≤ x
  · exact (min_le_right _ _).trans (hmin ⟨hxa, hx1⟩)
  · push Not at hxa; let fac : ℕ → ℝ := fun r ↦ 1 - x / (1 - (r : ℝ) / (N : ℝ))
    have hfac_bd : ∀ r ∈ Finset.range d, 0 ≤ fac r ∧ fac r ≤ 1 := fun r hr ↦ by
      have hden_ge : 1 / (N : ℝ) ≤ 1 - (r : ℝ) / (N : ℝ) := by
        have : (r : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast (by have := Finset.mem_range.mp hr; omega : r + 1 ≤ N)
        rw [le_sub_iff_add_le, ← add_div, div_le_one hN_pos]; linarith
      have hden_pos : 0 < 1 - (r : ℝ) / (N : ℝ) := lt_of_lt_of_le (by positivity) hden_ge
      have : x / (1 - (r : ℝ) / (N : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr (by
        dsimp [a] at hxa; linarith [show 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) by
          rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith])
      exact ⟨by dsimp [fac]; linarith,
        by dsimp [fac]; exact sub_le_self _ (div_nonneg hx0.le hden_pos.le)⟩
    have h0mem : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr hd
    have hmul := mul_le_of_le_one_right (hfac_bd 0 h0mem).1
      (Finset.prod_le_one₀ (s := (Finset.range d).erase 0) (f := fac)
        (fun r hr ↦ (hfac_bd r (Finset.erase_subset _ _ hr)).1)
        (fun r hr ↦ (hfac_bd r (Finset.erase_subset _ _ hr)).2))
    rw [Finset.mul_prod_erase (Finset.range d) fac h0mem] at hmul
    dsimp only [fac] at hmul; simp only [Nat.cast_zero, zero_div, sub_zero, div_one] at hmul
    exact (min_le_left _ _).trans ((le_div_iff₀ hx0).mpr (by dsimp [prodFactor]; linarith))
/-- Uniform all-orders inverse expansion bound (`\label{a1}`–`\label{a4}`) for fixed `d ≥ 1`. -/
theorem abs_inv_sN_sub_sum_le {d : ℕ} (hd : 1 ≤ d) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, d ≤ N → ∀ {x : ℝ}, 0 < x → x ≤ 1 →
      |(1 - ∏ r ∈ Finset.range d, (1 - x / (1 - (r : ℝ) / (N : ℝ))))⁻¹ - ∑ m ∈ Finset.range (L + 1),
            (fullIIAlpha d m / x + fullIIHCoeff d m x) * (N : ℝ) ^ (-(m : ℤ))| ≤
        C / (x * (N : ℝ) ^ (L + 1)) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := abs_sN_sub_sum_le d L; obtain ⟨C₀, _, hC₀⟩ := abs_sN_sub_sum_le d 0
  have hrange : ∀ M, Finset.range (M + 1) = Finset.Icc 0 M := fun M ↦ by ext; simp
  let K_B : ℝ := ∑ m ∈ Finset.Icc 0 L, smoothIccBound (contDiff_fullIIBCoeff hd m) 0
  let K_SB : ℝ := ∑ m ∈ Finset.Icc 0 L, ∑ k ∈ Finset.Icc 0 L,
    smoothIccBound (contDiff_fullIISCoeff d m) 0 * smoothIccBound (contDiff_fullIIBCoeff hd k) 0
  let C_large : ℝ := 2 * (K_SB + C₁ * K_B); let N₀ : ℕ := max (2 * d) (Nat.ceil (2 * C₀) + 1)
  let term_s : {N : ℕ // N ∈ Finset.Ico d N₀} → ℝ := fun N ↦
    ((Classical.choose (exists_sN_pos_lower_bound hd (Finset.mem_Ico.mp N.2).1))⁻¹ + K_B) *
      (N.1 : ℝ) ^ (L + 1)
  let C_small : ℝ := ∑ N ∈ (Finset.Ico d N₀).attach, term_s N
  have hKB_nn : 0 ≤ K_B := Finset.sum_nonneg fun m _ ↦ smoothIccBound_nonneg _ 0
  have hterm_nn : ∀ N, 0 ≤ term_s N := fun N ↦ mul_nonneg (add_nonneg (inv_nonneg.mpr
      (Classical.choose_spec (exists_sN_pos_lower_bound hd (Finset.mem_Ico.mp N.2).1)).1.le)
      hKB_nn) (pow_nonneg (Nat.cast_nonneg _) _)
  have hC_large_nn : 0 ≤ C_large := mul_nonneg zero_le_two (add_nonneg
    (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (smoothIccBound_nonneg _ 0) (smoothIccBound_nonneg _ 0))
    (mul_nonneg hC₁_nn hKB_nn))
  refine ⟨C_large + C_small, add_nonneg hC_large_nn (Finset.sum_nonneg fun N _ ↦ hterm_nn N),
    fun {N} hdN {x} hx0 hx1 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let invN : ℝ := ((N : ℝ) ^ (L + 1))⁻¹; let S_N : ℝ := (1 - prodFactor d x (N : ℝ)) / x
  let S_sum : ℝ := ∑ m ∈ Finset.Icc 0 L, fullIISCoeff d m x * ((N : ℝ) ^ m)⁻¹
  let B_sum : ℝ := ∑ m ∈ Finset.Icc 0 L, fullIIBCoeff d m x * ((N : ℝ) ^ m)⁻¹
  rw [show (∑ m ∈ Finset.range (L + 1),
        (fullIIAlpha d m / x + fullIIHCoeff d m x) * (N : ℝ) ^ (-(m : ℤ))) = B_sum / x by
      rw [hrange]; dsimp only [B_sum]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fullIIBCoeff_eq_fullIIAlpha_add_mul_fullIIHCoeff hd m x, zpow_neg, zpow_natCast]
      field_simp [hx0.ne'],
    show 1 - ∏ r ∈ Finset.range d, (1 - x / (1 - (r : ℝ) / (N : ℝ))) = x * S_N by
      dsimp only [S_N, prodFactor]; field_simp [hx0.ne'],
    mul_inv, mul_comm x⁻¹, ← div_eq_mul_inv, ← sub_div, abs_div, abs_of_pos hx0,
    div_le_div_iff₀ hx0 (mul_pos hx0 (pow_pos hN_pos (L + 1)))]
  suffices hmain : |S_N⁻¹ - B_sum| ≤ (C_large + C_small) * invN from
    (mul_le_mul_of_nonneg_right hmain (by positivity)).trans_eq
      (by dsimp only [invN]; field_simp [(pow_pos hN_pos (L + 1)).ne'])
  have hB_abs : |B_sum| ≤ K_B :=
    abs_sum_coeff_inv_pow_le _ _ (contDiff_fullIIBCoeff hd) hN_ge1 ⟨hx0.le, hx1⟩
  by_cases hN_large : N₀ ≤ N
  · have h2dN : 2 * d ≤ N := le_trans (le_max_left _ _) hN_large
    have hs0_ge1 : (1 : ℝ) ≤ fullIISCoeff d 0 x :=
      (fullIISCoeff_zero d x).symm ▸ one_le_sum_one_sub_pow hd hx1
    have hsN_half : (1 / 2 : ℝ) ≤ S_N := by
      have h0 := hC₀ h2dN (by omega) hx0 hx1
      simp only [zero_add, Finset.sum_range_one, pow_zero, inv_one, mul_one, pow_one] at h0
      have hle : ((Nat.ceil (2 * C₀) + 1 : ℕ) : ℝ) ≤ N :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) hN_large)
      push_cast at hle; have : C₀ * (N : ℝ)⁻¹ ≤ 1 / 2 := (div_eq_mul_inv C₀ (N : ℝ)).symm ▸
        (div_le_div_iff₀ hN_pos (by norm_num)).mpr (by linarith [Nat.le_ceil (2 * C₀)])
      rw [abs_le] at h0; dsimp only [S_N]; linarith [h0.1, hs0_ge1]
    have hs0_ne : fullIISCoeff d 0 x ≠ 0 := by linarith
    have hSB_id : S_sum * B_sum - 1 = ∑ m ∈ Finset.Icc 0 L, ∑ k ∈ Finset.Icc 0 L,
          if L + 1 ≤ m + k then fullIISCoeff d m x * fullIIBCoeff d k x * ((N : ℝ) ^ (m + k))⁻¹
          else 0 := by
      dsimp only [S_sum, B_sum]
      rw [cauchy_prod_Icc_split (fun m ↦ fullIISCoeff d m x) (fun k ↦ fullIIBCoeff d k x) 0 L,
        ← hrange, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ ↦ by
          have hinner : (∑ j ∈ Finset.Icc 1 (n + 1),
              fullIISCoeff d j x * fullIIBCoeff d (n + 1 - j) x) =
              ∑ k ∈ Finset.range (n + 1), fullIIBCoeff d k x * fullIISCoeff d (n + 1 - k) x :=
            Finset.sum_nbij' (fun j ↦ n + 1 - j) (fun k ↦ n + 1 - k)
              (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
              (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
              (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
              (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega)
              (fun j hj ↦ by
                have := Finset.mem_Icc.mp hj; rw [show n + 1 - (n + 1 - j) = j by omega, mul_comm])
          rw [Nat.sub_zero, ← hrange, Finset.sum_range_succ, Nat.sub_self, add_comm, ← hinner]
          have hrec := fullIIBCoeff_succ_of_le (d := d) n (x := x) (by linarith)
          rw [hrec]; field_simp [hs0_ne]; ring),
        zero_add]
      simp only [Nat.sub_zero, ← hrange, zero_add, Finset.sum_range_one, pow_zero, inv_one, mul_one]
      rw [fullIIBCoeff_zero_of_le (by linarith), inv_mul_cancel₀ hs0_ne, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hsN_pos : 0 < S_N := by linarith
    rw [show S_N⁻¹ - B_sum = (1 - S_N * B_sum) / S_N by
      rw [inv_eq_one_div]; field_simp [hsN_pos.ne'], abs_div, abs_of_pos hsN_pos, abs_sub_comm,
      div_le_iff₀ hsN_pos]
    refine (((show S_N * B_sum - 1 = (S_N - S_sum) * B_sum + (S_sum * B_sum - 1) by ring) ▸
      abs_add_le _ _).trans (add_le_add
        ((abs_mul _ _).trans_le (mul_le_mul ((hrange L ▸ hC₁ h2dN (by omega) hx0 hx1)) hB_abs
          (abs_nonneg _) (by positivity)))
        (hSB_id ▸ abs_tail_double_sum_le _ _ _ _ _ _ L hN_ge1
          (fun m _ ↦ abs_le_smoothIccBound_zero _ ⟨hx0.le, hx1⟩)
          (fun k _ ↦ abs_le_smoothIccBound_zero _ ⟨hx0.le, hx1⟩)
          (fun _ _ ↦ smoothIccBound_nonneg _ 0) (fun _ _ ↦ smoothIccBound_nonneg _ 0)))).trans
      ((by dsimp only [C_large]; nlinarith [inv_nonneg.mpr (pow_nonneg hN_pos.le (L + 1)),
          show 0 ≤ C_small from Finset.sum_nonneg fun N _ ↦ hterm_nn N] :
        C₁ * invN * K_B + K_SB * invN ≤ (C_large + C_small) * invN * (1 / 2)).trans
        (mul_le_mul_of_nonneg_left hsN_half (mul_nonneg
          (add_nonneg hC_large_nn (Finset.sum_nonneg fun N _ ↦ hterm_nn N))
          (by dsimp only [invN]; positivity))))
  · push Not at hN_large; have hmN := Classical.choose_spec (exists_sN_pos_lower_bound hd hdN)
    have hterm_le := Finset.single_le_sum (fun x _ ↦ hterm_nn x)
      (Finset.mem_attach _ ⟨N, Finset.mem_Ico.mpr ⟨hdN, hN_large⟩⟩); dsimp only [term_s] at hterm_le
    refine ((abs_sub S_N⁻¹ B_sum).trans (add_le_add
      ((abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hmN.1 (hmN.2 hx0 hx1)))).trans_le
        (inv_anti₀ hmN.1 (hmN.2 hx0 hx1))) hB_abs)).trans
      (((mul_le_mul_of_nonneg_right hterm_le (by dsimp [invN]; positivity)).trans_eq' (by
          dsimp only [invN]; rw [mul_assoc, mul_comm ((N : ℝ) ^ (L + 1)),
            inv_mul_cancel₀ (pow_pos hN_pos (L + 1)).ne', mul_one])).trans
        (mul_le_mul_of_nonneg_right (by linarith [hC_large_nn]) (by dsimp [invN]; positivity)))
end Papers.arxiv_2607_01463
