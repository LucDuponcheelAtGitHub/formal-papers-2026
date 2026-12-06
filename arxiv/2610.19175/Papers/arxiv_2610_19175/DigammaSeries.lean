/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2610_19175.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Digamma Series and Uniform Convergence Helpers for Voros's Formula

Unconditional complex-analytic helpers proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the Section 2 functional-equation expansion of
Artur Kawalec, *Even and Odd Integer Values of the Secondary Zeta Function* (`arXiv:2610.19175v1`):

* `analyticOnNhd_iteratedDeriv`, `differentiableAt_iteratedDeriv_of_analyticAt`,
  `iteratedDeriv_ofReal_comp`: analyticity and real-restriction iterated derivative lemmas.
* `iteratedDeriv_const_eq_zero`, `iteratedDeriv_inv_add_const`, `iteratedDeriv_inv_one_sub`:
  explicit iterated derivatives of constants and simple-pole terms.
* `analyticOnNhd_digamma`, `iteratedDeriv_digamma_div_two`, `iteratedDeriv_digamma_one_fourth`,
  `tsum_dirichletBeta`, `tsum_one_fourth_add_nat_cpow`: analyticity of `Complex.digamma` on
  $\mathrm{Re}(s) > 0$, uniform convergence of `Complex.GammaSeq` and its logarithmic derivative,
  and evaluation of $\psi^{(2m - 1)}(1/4)$ in terms of `riemannZeta (2 * m)` and
  `dirichletBeta (2 * m)`.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2610_19175

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
  intro h; have hre := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (k : ℕ) : z + (k : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma abs_re_sub_lt_of_norm_sub_lt {z c : ℂ} {r : ℝ} (h : ‖z - c‖ < r) :
    |z.re - c.re| < r :=
  (by simpa using Complex.abs_re_le_norm (z - c) : |z.re - c.re| ≤ ‖z - c‖).trans_lt h

/-- Analyticity on an open neighborhood is preserved by `iteratedDeriv`. -/
theorem analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa using hf
  | succ k ih => intro z hz; rw [iteratedDeriv_succ]; exact (ih z hz).deriv

/-- Every iterated complex derivative of an analytic function is complex-differentiable. -/
theorem differentiableAt_iteratedDeriv_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (k : ℕ) : DifferentiableAt ℂ (iteratedDeriv k f) z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  exact (analyticOnNhd_iteratedDeriv (fun w hw ↦ hball w hw) k z
    (Metric.mem_ball_self hr)).differentiableAt

/-- Iterated real derivative commutes with coercion `ℝ → ℂ`. -/
theorem iteratedDeriv_ofReal_comp {f : ℝ → ℝ}
    (hf : ∀ (j : ℕ) (t : ℝ), DifferentiableAt ℝ (iteratedDeriv j f) t) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ ((f t : ℝ) : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    exact ((hf k x).hasDerivAt.ofReal_comp).deriv

private lemma tendstoUniformlyOn_GammaSeq_ball :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ Complex.GammaSeq z n) Complex.Gamma
      atTop (Metric.ball (1 / 4 : ℂ) (1 / 8)) := by
  let w : ℝ → ℝ := fun x ↦ max (x ^ (-(7 : ℝ) / 8)) (x ^ (-(5 : ℝ) / 8))
  let F : ℕ → ℝ → ℝ := fun n x ↦
    |Real.exp (-x) - Set.indicator (Ioc 0 (n : ℝ)) (fun t ↦ (1 - t / n) ^ n) x| * w x
  have hw_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ w x :=
    fun x hx ↦ le_max_of_le_left (Real.rpow_nonneg hx.le _)
  have hw_meas : ContinuousOn w (Ioi 0) := ContinuousOn.sup (continuousOn_of_forall_continuousAt
    fun x hx ↦
      Real.continuousAt_rpow_const x _ (Or.inl (mem_Ioi.mp hx).ne'))
        (continuousOn_of_forall_continuousAt fun x hx ↦
      Real.continuousAt_rpow_const x _ (Or.inl (mem_Ioi.mp hx).ne'))
  have hw_int : IntegrableOn (fun x ↦ 2 * Real.exp (-x) * w x) (Ioi (0 : ℝ)) := by
    refine (((Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 8)).add
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 8))).const_mul 2).mono'
      ((continuous_const.mul continuous_id.neg.rexp).continuousOn.mul hw_meas
        |>.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ fun x (hx : 0 < x) ↦ ?_))
    have hw_le : w x ≤ x ^ ((1 / 8 : ℝ) - 1) + x ^ ((3 / 8 : ℝ) - 1) := by
      rw [show (1 / 8 : ℝ) - 1 = -(7 : ℝ) / 8 by norm_num,
        show (3 / 8 : ℝ) - 1 = -(5 : ℝ) / 8 by norm_num]
      exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _)) (le_add_of_nonneg_left
        (Real.rpow_nonneg hx.le _))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hw_nonneg x hx))]
    calc 2 * Real.exp (-x) * w x
        ≤ 2 * Real.exp (-x) * (x ^ ((1 / 8 : ℝ) - 1) + x ^ ((3 / 8 : ℝ) - 1)) := by gcongr
      _ = 2 * (Real.exp (-x) * x ^ ((1 / 8 : ℝ) - 1) +
            Real.exp (-x) * x ^ ((3 / 8 : ℝ) - 1)) := by ring
  have hF_dom : ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ‖F n x‖ ≤ 2 * Real.exp (-x) * w x :=
    by
    intro n; rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x (hx : 0 < x)
    have h_ind_le :
        |Set.indicator (Ioc 0 (n : ℝ)) (fun t ↦ (1 - t / n) ^ n) x| ≤ Real.exp (-x) := by
      by_cases hxn : x ≤ n
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩), abs_of_nonneg
          (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _)]
        exact Real.one_sub_div_pow_le_exp_neg hxn
      · rw [Set.indicator_of_notMem (fun h ↦ hxn (Set.mem_Ioc.mp h).2), abs_zero]
        exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hw_nonneg x hx))]
    calc |Real.exp (-x) - Set.indicator (Ioc 0 (n : ℝ)) (fun t ↦ (1 - t / n) ^ n) x| * w x
        ≤ (|Real.exp (-x)| +
            |Set.indicator (Ioc 0 (n : ℝ)) (fun t ↦ (1 - t / n) ^ n) x|) * w x := by
          gcongr; exact abs_sub _ _
      _ ≤ (Real.exp (-x) + Real.exp (-x)) * w x := by rw [abs_of_pos (Real.exp_pos _)]; gcongr
      _ = 2 * Real.exp (-x) * w x := by ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    ((continuous_id.neg.rexp.aestronglyMeasurable.sub (((by fun_prop : Continuous fun t : ℝ ↦ (1 -
      t / n) ^ n).aestronglyMeasurable).indicator
        measurableSet_Ioc)).norm).mul (hw_meas.aestronglyMeasurable measurableSet_Ioi)
  have h_int_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in Ioi (0 : ℝ), F n x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ)) (fun x ↦ 2 *
      Real.exp (-x) * w x) hF_meas hw_int hF_dom ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun x hx ↦ ?_))
    · simpa using h
    · have h_eq_ind : (fun n : ℕ ↦ (1 + (-x) / (n : ℝ)) ^ n) =ᶠ[atTop]
          fun n : ℕ ↦ Set.indicator (Ioc 0 (n : ℝ)) (fun t ↦ (1 - t / n) ^ n) x := by
        filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
        have hx_mem : x ∈ Ioc 0 (n : ℝ) := ⟨mem_Ioi.mp hx, Nat.ceil_le.mp hn⟩
        rw [Set.indicator_of_mem hx_mem, neg_div, ← sub_eq_add_neg]
      have ht := (Real.tendsto_one_add_div_pow_exp (-x)).congr' h_eq_ind
      simpa [F, sub_self, Real.norm_eq_abs] using ((tendsto_const_nhds (x := Real.exp (-x))).sub
        ht).norm.mul_const (w x)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [h_int_lim.eventually (gt_mem_nhds hε), eventually_ne_atTop 0] with n hn hn0 z hz
  have hz_re_bounds : 1 / 8 < z.re ∧ z.re < 3 / 8 := by
    have hlt := abs_re_sub_lt_of_norm_sub_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz : ‖z - 1 / 4‖ < 1 / 8)
    simp only [div_ofNat_re, one_re] at hlt; rw [abs_lt] at hlt; constructor <;> linarith
  have hz_pos : 0 < z.re := by linarith
  have h_app_meas : AEStronglyMeasurable (Set.indicator (Ioc 0 (n : ℝ)) fun x : ℝ ↦
        (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi |>.indicator measurableSet_Ioc
    intro x hx; have h1 : ContinuousAt (fun t : ℝ ↦ (((1 - t / n) ^ n : ℝ) : ℂ)) x := by fun_prop
    have h2 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (𝓝 x) (𝓝 ((x : ℂ) ^ (z - 1))) :=
      ((differentiableAt_id (𝕜 := ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr (mem_Ioi.mp
        hx))).continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto x)
    exact (h1.mul h2).continuousWithinAt
  have h_app_int : IntegrableOn (Set.indicator (Ioc 0 (n : ℝ)) fun x : ℝ ↦
        (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) (Ioi (0 : ℝ)) := by
    refine (Real.GammaIntegral_convergent hz_pos).mono' h_app_meas ((ae_restrict_iff'
      measurableSet_Ioi).mpr (ae_of_all _ fun x (hx : 0 < x) ↦ ?_))
    by_cases hxn : x ≤ n
    · have h1n : ‖(((1 - x / n) ^ n : ℝ) : ℂ)‖ = (1 - x / n) ^ n := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr
          (div_le_one_of_le₀ hxn (by positivity))) _)]
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩), norm_mul, h1n,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
      gcongr; exact Real.one_sub_div_pow_le_exp_neg hxn
    · rw [Set.indicator_of_notMem (fun h ↦ hxn (Set.mem_Ioc.mp h).2), norm_zero]; positivity
  have h_inter : Ioi (0 : ℝ) ∩ Ioc 0 (n : ℝ) = Ioc 0 (n : ℝ) :=
    inter_eq_right.mpr Ioc_subset_Ioi_self
  rw [dist_eq_norm, Complex.Gamma_eq_integral hz_pos,
    Complex.GammaSeq_eq_approx_Gamma_integral hz_pos hn0,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n), ← h_inter,
    ← MeasureTheory.setIntegral_indicator measurableSet_Ioc, Complex.GammaIntegral,
    ← MeasureTheory.integral_sub (Complex.GammaIntegral_convergent hz_pos) h_app_int]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt (lt_of_le_of_lt ?_ hn)
  refine MeasureTheory.setIntegral_mono_on ((Complex.GammaIntegral_convergent hz_pos).sub
    h_app_int).norm (hw_int.mono' (hF_meas n) (hF_dom n)) measurableSet_Ioi fun x (hx : 0 < x) ↦
    ?_
  have hx_pow_le : ‖(x : ℂ) ^ (z - 1)‖ ≤ w x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
    rcases le_or_gt x 1 with hx1 | hx1
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith
      [hz_re_bounds.1]))
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith
      [hz_re_bounds.2]))
  by_cases hxn : x ≤ n
  · have hx_mem : x ∈ Ioc 0 (n : ℝ) := ⟨hx, hxn⟩
    dsimp only [F]; rw [Set.indicator_of_mem hx_mem, ← sub_mul, norm_mul,
      Set.indicator_of_mem hx_mem, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul le_rfl hx_pow_le (norm_nonneg _) (abs_nonneg _)
  · have hx_nmem : x ∉ Ioc 0 (n : ℝ) := fun h ↦ hxn (Set.mem_Ioc.mp h).2
    dsimp only [F]; rw [Set.indicator_of_notMem hx_nmem, sub_zero, norm_mul,
      Set.indicator_of_notMem hx_nmem, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx_pow_le (abs_nonneg _)

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : TendstoLocallyUniformlyOn F f atTop U) (hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (F n) U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n z ↦ iteratedDeriv k (F n) z) (iteratedDeriv k f) atTop U :=
      by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    have hFn_k : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z ↦ iteratedDeriv k (F n) z) U := by
      filter_upwards [hF_diff] with n hn
      exact fun z hz ↦ (analyticOnNhd_iteratedDeriv (hn.analyticOnNhd hU) k z
        hz).differentiableWithinAt
    simpa [iteratedDeriv_succ, Function.comp_def] using ih.deriv hFn_k hU

/-- Every positive-order iterated derivative of a constant complex function is zero. -/
theorem iteratedDeriv_const_eq_zero (c : ℂ) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    iteratedDeriv k (fun _ : ℂ ↦ c) z = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rw [iteratedDeriv_succ']
  have h0 : ∀ (j : ℕ) (w : ℂ), iteratedDeriv j (deriv (fun _ : ℂ ↦ c)) w = 0 := by
    intro j; induction j with | zero => intro w; simp | succ j ih =>
      intro w; rw [iteratedDeriv_succ, funext ih, deriv_const]
  exact h0 r z

/-- Iterated complex derivative of $w \mapsto (w + a)^{-1}$ away from $-a$. -/
theorem iteratedDeriv_inv_add_const (a z : ℂ) (hz : z + a ≠ 0) (r : ℕ) :
    iteratedDeriv r (fun w : ℂ ↦ (w + a)⁻¹) z = (-1 : ℂ) ^ r * (r.factorial : ℂ) * ((z + a) ^ (r +
      1))⁻¹ := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun w : ℂ ↦ (w + a)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-1 : ℂ) ^ r * (r.factorial : ℂ) * ((w + a) ^ (r + 1))⁻¹ :=
      Filter.eventuallyEq_of_mem ((isOpen_ne.preimage (continuous_id.add
        continuous_const)).mem_nhds hz) ih
    rw [hev.deriv_eq]; have hd_pow : HasDerivAt (fun w : ℂ ↦ (w + a) ^ (r + 1)) (((r + 1 : ℕ) : ℂ)
      * (z + a) ^ r) z := by
      convert ((hasDerivAt_id' z).add_const a).pow (r + 1) using 1
      simp only [Nat.add_sub_cancel, mul_one]
    have hd_mul : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ r * (r.factorial : ℂ) * ((w + a) ^ (r +
      1))⁻¹) ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (-(((r + 1 : ℕ) : ℂ) * (z + a) ^ r) / ((z + a) ^
      (r + 1)) ^ 2)) z :=
      HasDerivAt.const_mul _ (hd_pow.inv (pow_ne_zero (r + 1) hz))
    rw [hd_mul.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp [hz]; ring

/-- Iterated complex derivative of $w \mapsto (1 - w)^{-1}$ away from $1$. -/
theorem iteratedDeriv_inv_one_sub (z : ℂ) (hz : 1 - z ≠ 0) (r : ℕ) :
    iteratedDeriv r (fun w : ℂ ↦ (1 - w)⁻¹) z = (r.factorial : ℂ) * ((1 - z) ^ (r + 1))⁻¹ := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun w : ℂ ↦ (1 - w)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (r.factorial : ℂ) * ((1 - w) ^ (r + 1))⁻¹ :=
      Filter.eventuallyEq_of_mem ((isOpen_ne.preimage (continuous_const.sub
        continuous_id)).mem_nhds hz) ih
    rw [hev.deriv_eq]; have hd_pow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (r + 1)) (((r + 1 : ℕ) : ℂ)
      * (1 - z) ^ r * (-1)) z := by
      convert ((hasDerivAt_id' z).const_sub 1).pow (r + 1) using 1; simp only [Nat.add_sub_cancel]
    have hd_mul : HasDerivAt (fun w : ℂ ↦ (r.factorial : ℂ) * ((1 - w) ^ (r + 1))⁻¹) ((r.factorial
      : ℂ) * (-(((r + 1 : ℕ) : ℂ) * (1 - z) ^ r * (-1)) / ((1 - z) ^ (r + 1)) ^ 2)) z :=
      HasDerivAt.const_mul _ (hd_pow.inv (pow_ne_zero (r + 1) hz))
    rw [hd_mul.deriv, Nat.factorial_succ, Nat.cast_mul]; field_simp [hz]; ring

private lemma differentiableAt_finset_prod_add_nat (m : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ k ∈ Finset.range m, (w + (k : ℂ))) z := by
  induction m with
  | zero => simp [differentiableAt_const]
  | succ m ih => simp_rw [Finset.prod_range_succ]; exact ih.mul (differentiableAt_id.add_const _)

private lemma logDeriv_GammaSeq_eq {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (fun w : ℂ ↦ Complex.GammaSeq w n) z =
      Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (z + k)⁻¹ := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac_c : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod_ne : (∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ add_nat_ne_zero_of_re_pos hz k
  have hpow_ne : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn_c]; exact Complex.exp_ne_zero _
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (n : ℂ) ^ w) ((n : ℂ) ^ z * Complex.log (n : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_cpow (Or.inl hn_c)
  have hprod_fn : (fun w : ℂ ↦ ∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) =
      ∏ k ∈ Finset.range (n + 1), fun w : ℂ ↦ w + (k : ℂ) := funext fun w ↦ by simp
  rw [show (fun w : ℂ ↦ Complex.GammaSeq w n) = fun w : ℂ ↦ ((n : ℂ) ^ w * (n.factorial : ℂ)) / (∏
    k ∈ Finset.range (n + 1), (w + (k : ℂ))) from rfl,
    logDeriv_fun_div (f := fun w : ℂ ↦ (n : ℂ) ^ w * (n.factorial : ℂ)) (g := fun w : ℂ ↦ ∏ k ∈
      Finset.range (n + 1), (w + (k : ℂ))) z (mul_ne_zero hpow_ne hfac_c) hprod_ne
      (hd_pow.differentiableAt.mul_const _) (differentiableAt_finset_prod_add_nat (n + 1) z),
    logDeriv_mul_const _ _ hfac_c, logDeriv_apply, hd_pow.deriv,
    mul_div_cancel_left₀ _ hpow_ne, hprod_fn,
    logDeriv_prod (s := Finset.range (n + 1)) (f := fun k w ↦ w + (k : ℂ)) (x := z) (fun k _ ↦
      add_nat_ne_zero_of_re_pos hz k) (fun k _ ↦ differentiableAt_id.add_const _)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [logDeriv_apply, deriv_add_const, deriv_id'', one_div]

/-- `Complex.digamma` is analytic on the open right half-plane
$\{w \in \mathbb{C} : \mathrm{Re}(w) > 0\}$. -/
theorem analyticOnNhd_digamma : AnalyticOnNhd ℂ Complex.digamma {w : ℂ | 0 < w.re} := by
  have h_an_G : AnalyticOnNhd ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ (Complex.differentiableAt_Gamma w
      (not_neg_nat_of_re_pos hw)).differentiableWithinAt) (isOpen_lt continuous_const
      Complex.continuous_re)
  intro w hw; rw [show Complex.digamma = fun u : ℂ ↦ deriv Complex.Gamma u / Complex.Gamma u from
    funext fun u ↦ by rw [Complex.digamma_def, logDeriv_apply]]
  exact (h_an_G w hw).deriv.div (h_an_G w hw) (Complex.Gamma_ne_zero (not_neg_nat_of_re_pos hw))

private lemma tendstoLocallyUniformlyOn_digammaApprox_ball : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (z + k)⁻¹)
      Complex.digamma atTop (Metric.ball (1 / 4 : ℂ) (1 / 8)) := by
  let U : Set ℂ := Metric.ball (1 / 4 : ℂ) (1 / 8); have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_re : ∀ z ∈ U, 0 < z.re := fun z hz ↦ by
    have hlt := abs_re_sub_lt_of_norm_sub_lt
      (by simpa [U, dist_eq_norm] using Metric.mem_ball.mp hz : ‖z - 1 / 4‖ < 1 / 8)
    simp only [div_ofNat_re, one_re] at hlt; rw [abs_lt] at hlt; linarith
  have hG_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z : ℂ ↦ Complex.GammaSeq z n) U := by
    filter_upwards [eventually_ne_atTop 0] with n hn z hz
    have hprod_ne : (∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ add_nat_ne_zero_of_re_pos (hU_re z hz) k
    have hd_pow : DifferentiableAt ℂ (fun w : ℂ ↦ (n : ℂ) ^ w) z :=
      ((hasDerivAt_id z).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))).differentiableAt
    exact ((hd_pow.mul_const _).div (differentiableAt_finset_prod_add_nat (n + 1) z)
      hprod_ne).differentiableWithinAt
  have hG_loc := tendstoUniformlyOn_GammaSeq_ball.tendstoLocallyUniformlyOn
  have hdG_loc := hG_loc.deriv hG_diff hU_open
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]; intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  have hG_cont : ContinuousOn Complex.Gamma K := fun z hz ↦
    (Complex.differentiableAt_Gamma z (not_neg_nat_of_re_pos (hU_re z (hKU
      hz)))).continuousAt.continuousWithinAt
  have hG_ne : ∀ z ∈ K, Complex.Gamma z ≠ 0 := fun z hz ↦
    Complex.Gamma_ne_zero (not_neg_nat_of_re_pos (hU_re z (hKU hz)))
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne hG_cont.norm
  have hc_pos : 0 < ‖Complex.Gamma z₀‖ := norm_pos_iff.mpr (hG_ne z₀ hz₀K)
  have hK_unif_G := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hG_loc K hKU hK
  have hK_unif_dG := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hdG_loc K hKU hK
  have hK_unif_log : TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ logDeriv (fun w ↦ Complex.GammaSeq
    w n) z)
      Complex.digamma atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hK_unif_G hK_unif_dG ⊢; intro ε hε
    let c : ℝ := ‖Complex.Gamma z₀‖
    obtain ⟨w₁, hw₁K, hw₁_max⟩ := hK.exists_isMaxOn hKne
      ((analyticOnNhd_digamma.mono (fun z hz ↦ hU_re z (hKU hz))).continuousOn.norm)
    let B : ℝ := ‖Complex.digamma w₁‖ + 1
    let R : ℝ := (ε / 2) * c / (2 * (1 + B))
    let δ : ℝ := min (c / 2) R
    have hδ : 0 < δ := by positivity
    filter_upwards [hK_unif_G δ hδ, hK_unif_dG δ hδ] with n hnG hndG z hzK
    have hGz_ge : c ≤ ‖Complex.Gamma z‖ := hz₀_min hzK
    have hGn_dist : ‖Complex.Gamma z - Complex.GammaSeq z n‖ < δ := by
      simpa [dist_eq_norm] using hnG z hzK
    have hdGn_dist : ‖deriv Complex.Gamma z - deriv (fun w ↦ Complex.GammaSeq w n) z‖ < δ := by
      simpa [dist_eq_norm] using hndG z hzK
    have hGn_ge : c / 2 ≤ ‖Complex.GammaSeq z n‖ := by
      have htri : ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma z - Complex.GammaSeq z n‖ +
          ‖Complex.GammaSeq z n‖ := by
        simpa using norm_add_le (Complex.Gamma z - Complex.GammaSeq z n) (Complex.GammaSeq z n)
      linarith [lt_of_lt_of_le hGn_dist (min_le_left _ _)]
    have hGn_ne : Complex.GammaSeq z n ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdiff_id : Complex.digamma z - logDeriv (fun w ↦ Complex.GammaSeq w n) z =
        ((deriv Complex.Gamma z - deriv (fun w ↦ Complex.GammaSeq w n) z) +
          Complex.digamma z * (Complex.GammaSeq z n - Complex.Gamma z)) /
          Complex.GammaSeq z n := by
      rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply]; field_simp [hG_ne z hzK, hGn_ne]
      ring
    rw [dist_eq_norm, hdiff_id, norm_div]
    have hmax : ‖Complex.digamma z‖ ≤ ‖Complex.digamma w₁‖ := hw₁_max hzK
    have hdig_le : ‖Complex.digamma z‖ ≤ B := by linarith
    have hnum_le : ‖(deriv Complex.Gamma z - deriv (fun w ↦ Complex.GammaSeq w n) z) +
          Complex.digamma z * (Complex.GammaSeq z n - Complex.Gamma z)‖ ≤ (1 + B) * R := by
      have h1 : ‖deriv Complex.Gamma z - deriv (fun w ↦ Complex.GammaSeq w n) z‖ ≤ R :=
        (lt_of_lt_of_le hdGn_dist (min_le_right _ _)).le
      have h2 : ‖Complex.GammaSeq z n - Complex.Gamma z‖ ≤ R := by
        rw [norm_sub_rev]; exact (lt_of_lt_of_le hGn_dist (min_le_right _ _)).le
      have htri := (norm_add_le (deriv Complex.Gamma z - deriv (fun w ↦ Complex.GammaSeq w n) z)
        (Complex.digamma z * (Complex.GammaSeq z n - Complex.Gamma z))).trans (by rw [norm_mul])
      nlinarith [norm_nonneg (Complex.digamma z),
        norm_nonneg (Complex.GammaSeq z n - Complex.Gamma z)]
    have hdiv_le : ‖(deriv Complex.Gamma z - deriv (fun w ↦ Complex.GammaSeq w n) z) +
          Complex.digamma z * (Complex.GammaSeq z n - Complex.Gamma z)‖ / ‖Complex.GammaSeq z n‖ ≤
        ((1 + B) * R) / (c / 2) := by gcongr
    have h_eq_half : ((1 + B) * R) / (c / 2) = ε / 2 := by
      dsimp only [R]; field_simp [hc_pos.ne', (by positivity : (1 + B) ≠ 0)]
      exact mul_inv_cancel₀ hc_pos.ne'
    linarith [half_lt_self hε]
  refine hK_unif_log.congr ?_
  filter_upwards [eventually_ne_atTop 0] with n hn z hz
  exact logDeriv_GammaSeq_eq hn (hU_re z (hKU hz))

private lemma summable_one_fourth_add_nat_cpow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k : ℕ ↦ (((1 / 4 : ℂ) + k) ^ p)⁻¹) := by
  rw [← summable_nat_add_iff 1]
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hreal : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) := (summable_nat_add_iff 1).mpr
    ((Real.summable_nat_rpow_inv.mpr hp_gt1).congr fun k ↦ by rw [Real.rpow_natCast])
  refine Summable.of_norm_bounded hreal fun k ↦ ?_
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ‖(1 / 4 : ℂ) + ((k + 1 : ℕ) : ℂ)‖ := by
    have hre := Complex.re_le_norm ((1 / 4 : ℂ) + ((k + 1 : ℕ) : ℂ))
    simp only [add_re, one_re, div_ofNat_re, natCast_re] at hre; linarith
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk_le p)

/-- Polygamma evaluation at $s = 1 / 4$:
$\psi^{(2m - 1)}(1/4) = (2m - 1)! \sum_{k=0}^\infty (k + 1/4)^{-2m}$ for $m \ge 1$. -/
theorem iteratedDeriv_digamma_one_fourth {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv (2 * m - 1) Complex.digamma (1 / 4) = ((2 * m - 1).factorial : ℂ) * ∑' k : ℕ,
      (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹ := by
  let U : Set ℂ := Metric.ball (1 / 4 : ℂ) (1 / 8)
  have hU_re : ∀ z ∈ U, 0 < z.re := fun z hz ↦ by
    have hlt := abs_re_sub_lt_of_norm_sub_lt
      (by simpa [U, dist_eq_norm] using Metric.mem_ball.mp hz : ‖z - 1 / 4‖ < 1 / 8)
    simp only [div_ofNat_re, one_re] at hlt; rw [abs_lt] at hlt; linarith
  let L : ℕ → ℂ → ℂ := fun n z ↦ Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (z + k)⁻¹
  have hL_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (L n) U := by
    filter_upwards [eventually_ne_atTop 0] with n _ z hz
    have hsum_d : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ k ∈ Finset.range (n + 1), (w + k)⁻¹) z :=
      DifferentiableAt.fun_sum fun k _ ↦
        ((differentiableAt_id (𝕜 := ℂ)).add_const (k : ℂ)).inv (add_nat_ne_zero_of_re_pos (hU_re z
          hz) k)
    exact ((differentiableAt_const _).sub hsum_d).differentiableWithinAt
  have h_lim_deriv : Tendsto (fun n : ℕ ↦ iteratedDeriv (2 * m - 1) (L n) (1 / 4))
      atTop (𝓝 (iteratedDeriv (2 * m - 1) Complex.digamma (1 / 4))) :=
    ((tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball
      tendstoLocallyUniformlyOn_digammaApprox_ball hL_diff (2 * m - 1)).tendsto_at
        (Metric.mem_ball_self (by norm_num)))
  have h_formula_n : ∀ n : ℕ, iteratedDeriv (2 * m - 1) (L n) (1 / 4) =
      ((2 * m - 1).factorial : ℂ) * ∑ k ∈ Finset.range (n + 1), (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹ :=
    fun n ↦ by
    have hr_add : (2 * m - 1) + 1 = 2 * m := by omega
    have h14_re : (0 : ℝ) < (1 / 4 : ℂ).re := by norm_num
    have h_diff_sum : ContDiffAt ℂ (2 * m - 1 : ℕ)
        (fun w : ℂ ↦ ∑ k ∈ Finset.range (n + 1), (w + k)⁻¹) (1 / 4) :=
      ContDiffAt.sum fun k _ ↦
        (contDiffAt_id.add contDiffAt_const).inv (add_nat_ne_zero_of_re_pos h14_re k)
    dsimp [L]
    rw [iteratedDeriv_fun_sub contDiffAt_const h_diff_sum,
      iteratedDeriv_const_eq_zero _ (by omega : 1 ≤ 2 * m - 1) (1 / 4), zero_sub,
      iteratedDeriv_fun_sum (f := fun (k : ℕ) (w : ℂ) ↦ (w + (k : ℂ))⁻¹) fun k _ ↦
        (contDiffAt_id.add contDiffAt_const).inv (add_nat_ne_zero_of_re_pos h14_re k)]
    have hsign : -((-1 : ℂ) ^ (2 * m - 1)) = 1 := by
      rw [← neg_one_mul, ← pow_succ', hr_add, pow_mul, neg_one_sq, one_pow]
    calc -(∑ k ∈ Finset.range (n + 1),
          iteratedDeriv (2 * m - 1) (fun w : ℂ ↦ (w + (k : ℂ))⁻¹) (1 / 4))
        = -(∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (2 * m - 1) * ((2 * m - 1).factorial : ℂ) *
          (((1 / 4 : ℂ) + k) ^ ((2 * m - 1) + 1))⁻¹) := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦
            iteratedDeriv_inv_add_const (k : ℂ) (1 / 4) (add_nat_ne_zero_of_re_pos h14_re k) (2 *
              m - 1)
      _ = (-((-1 : ℂ) ^ (2 * m - 1)) * ((2 * m - 1).factorial : ℂ)) *
            ∑ k ∈ Finset.range (n + 1), (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹ := by
          rw [hr_add, ← Finset.mul_sum]; ring
      _ = ((2 * m - 1).factorial : ℂ) *
            ∑ k ∈ Finset.range (n + 1), (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹ := by rw [hsign, one_mul]
  have hsum_14 := summable_one_fourth_add_nat_cpow (show 2 ≤ 2 * m by omega)
  have h_lim_rhs : Tendsto (fun n : ℕ ↦ ((2 * m - 1).factorial : ℂ) *
      ∑ k ∈ Finset.range (n + 1), (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹) atTop (𝓝 (((2 * m -
        1).factorial : ℂ) * ∑' k : ℕ, (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹)) :=
    (hsum_14.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
  have h_lim_lhs : Tendsto (fun n : ℕ ↦ ((2 * m - 1).factorial : ℂ) *
      ∑ k ∈ Finset.range (n + 1), (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹) atTop (𝓝 (iteratedDeriv (2 * m
        - 1) Complex.digamma (1 / 4))) := by
    convert h_lim_deriv using 1; ext n; exact (h_formula_n n).symm
  exact tendsto_nhds_unique h_lim_lhs h_lim_rhs

/-- For $\mathrm{Re}(s) > 1$, the Dirichlet beta function agrees with the alternating
odd-integer Dirichlet series $\sum_{n=0}^{\infty} (-1)^n / (2n + 1)^s$. -/
theorem tsum_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s) = dirichletBeta s := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hL : dirichletBeta s = LSeries (fun n : ℕ ↦ χ n) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  have hsum : Summable (LSeries.term (fun n : ℕ ↦ χ n) s) :=
    ZMod.LSeriesSummable_of_one_lt_re χ hs
  have hsum_even : Summable (fun k : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) s (2 * k)) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have hsum_odd : Summable (fun k : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) s (2 * k + 1)) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have heven : ∀ k : ℕ, LSeries.term (fun n : ℕ ↦ χ n) s (2 * k) = 0 := by
    intro k
    by_cases hk : 2 * k = 0
    · simp [hk]
    · rw [LSeries.term_of_ne_zero hk]
      have hχ0 : χ ((2 * k : ℕ) : ZMod 4) = 0 := by
        change ((ZMod.χ₄ (2 * k : ℕ) : ℤ) : ℂ) = 0
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        simp
      rw [hχ0, zero_div]
  have hodd : ∀ k : ℕ,
      LSeries.term (fun n : ℕ ↦ χ n) s (2 * k + 1) = (-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ) ^ s := by
    intro k
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _)]
    have hχ1 : χ ((2 * k + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ k := by
      change ((ZMod.χ₄ (2 * k + 1 : ℕ) : ℤ) : ℂ) = (-1 : ℂ) ^ k
      rw [ZMod.χ₄_eq_neg_one_pow (by omega)]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      push_cast
      rfl
    rw [show (2 * k).succ = 2 * k + 1 from rfl, hχ1]
  rw [hL, LSeries, ← _root_.tsum_even_add_odd hsum_even hsum_odd]
  simp_rw [heven, hodd, tsum_zero, zero_add]

/-- Evaluation of $\sum_{k=0}^\infty (k + 1/4)^{-2m}$ in terms of $\zeta(2m)$ and
`dirichletBeta (2 * m)` for $m \ge 1$. -/
theorem tsum_one_fourth_add_nat_cpow {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (((1 / 4 : ℂ) + k) ^ (2 * m))⁻¹) = (2 : ℂ) ^ (2 * m - 1) * (((2 : ℂ) ^ (2 * m) - 1)
      * riemannZeta (2 * m) + (2 : ℂ) ^ (2 * m) * dirichletBeta (2 * m)) := by
  let p : ℕ := 2 * m
  let oddTerm : ℕ → ℂ := fun k ↦ (((2 * k + 1 : ℕ) : ℂ) ^ p)⁻¹
  have hp_re : 1 < ((p : ℂ)).re := by simp only [natCast_re]; exact_mod_cast (show 1 < p by omega)
  have hsum_zeta : Summable (fun n : ℕ ↦ ((n : ℂ) ^ p)⁻¹) := by
    have hreal : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by exact_mod_cast (show 1 < p by omega) : (1 : ℝ) < (p :
        ℝ))).congr fun n ↦ by rw [Real.rpow_natCast]
    exact Summable.of_norm_bounded hreal fun n ↦ by rw [norm_inv, norm_pow, Complex.norm_natCast]
  have hsum_zeta_even : Summable (fun k : ℕ ↦ (((2 * k : ℕ) : ℂ) ^ p)⁻¹) :=
    hsum_zeta.comp_injective fun a b hab ↦ by omega
  have hsum_zeta_odd : Summable oddTerm := hsum_zeta.comp_injective fun a b hab ↦ by omega
  have hzeta_eq : riemannZeta (p : ℂ) = ∑' n : ℕ, ((n : ℂ) ^ p)⁻¹ := by
    rw [zeta_eq_tsum_one_div_nat_cpow hp_re]; exact tsum_congr fun n ↦ by rw [one_div,
      cpow_natCast]
  have heven_zeta : (∑' k : ℕ, (((2 * k : ℕ) : ℂ) ^ p)⁻¹) = ((2 : ℂ) ^ p)⁻¹ * riemannZeta (p : ℂ)
    := by
    rw [hzeta_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by push_cast; rw [mul_pow, mul_inv]
  have hodd_zeta : (∑' k : ℕ, oddTerm k) = (1 - ((2 : ℂ) ^ p)⁻¹) * riemannZeta (p : ℂ) := by
    have h1 := hzeta_eq
    rw [← _root_.tsum_even_add_odd hsum_zeta_even hsum_zeta_odd, heven_zeta] at h1
    linear_combination -h1
  have hodd_beta : dirichletBeta (p : ℂ) = ∑' k : ℕ, (-1 : ℂ) ^ k * oddTerm k := by
    rw [← tsum_dirichletBeta hp_re]
    refine tsum_congr fun k ↦ ?_
    dsimp only [oddTerm]
    rw [div_eq_mul_inv, cpow_natCast]
  have hsum_odd2 : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * oddTerm k) :=
    hsum_zeta_odd.norm.of_norm_bounded fun k ↦ by simp
  let c : ℕ → ℂ := fun k ↦ (1 + (-1 : ℂ) ^ k) * oddTerm k
  have hsum_comb : Summable c := (hsum_zeta_odd.add hsum_odd2).congr fun k ↦ by dsimp [c]; ring
  have hcomb_even_s : Summable (fun r : ℕ ↦ c (2 * r)) :=
    hsum_comb.comp_injective fun x y hxy ↦ by omega
  have hcomb_odd_s : Summable (fun r : ℕ ↦ c (2 * r + 1)) :=
    hsum_comb.comp_injective fun x y hxy ↦ by omega
  have hcomb_odd : (∑' r : ℕ, c (2 * r + 1)) = 0 := by simp [c, pow_add, pow_mul]
  have hcomb_even : (∑' r : ℕ, c (2 * r)) = 2 * ∑' r : ℕ, ((4 * (r : ℂ) + 1) ^ p)⁻¹ := by
    rw [← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    dsimp [c, oddTerm]; rw [pow_mul, neg_one_sq, one_pow]; push_cast; ring
  have h_4r1 : 2 * ∑' r : ℕ, ((4 * (r : ℂ) + 1) ^ p)⁻¹ =
      (1 - ((2 : ℂ) ^ p)⁻¹) * riemannZeta (p : ℂ) + dirichletBeta (p : ℂ) := by
    have h_ck : (∑' k : ℕ, c k) =
        (∑' k : ℕ, oddTerm k) + (∑' k : ℕ, (-1 : ℂ) ^ k * oddTerm k) := by
      rw [← hsum_zeta_odd.tsum_add hsum_odd2]; exact tsum_congr fun k ↦ by dsimp [c]; ring
    rw [← hcomb_even, ← add_zero (∑' r : ℕ, c (2 * r)), ← hcomb_odd,
      _root_.tsum_even_add_odd hcomb_even_s hcomb_odd_s, h_ck, hodd_zeta, hodd_beta]
  have h_14_eq : (∑' k : ℕ, (((1 / 4 : ℂ) + k) ^ p)⁻¹) = (4 : ℂ) ^ p * ∑' k : ℕ, ((4 * (k : ℂ) +
    1) ^ p)⁻¹ := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have h4 : (1 / 4 : ℂ) + (k : ℂ) = (4 * (k : ℂ) + 1) / 4 := by ring
    rw [h4, div_pow, inv_div, div_eq_mul_inv, mul_comm]
  have h4p : (4 : ℂ) ^ p = (2 : ℂ) ^ (2 * m - 1) * (2 : ℂ) ^ p * 2 := by
    rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow, ← pow_add, ← two_mul,
      show 2 * p = (2 * m - 1) + p + 1 by omega, pow_add, pow_add, pow_one]
  have h_eval : (2 : ℂ) ^ p * ((1 - ((2 : ℂ) ^ p)⁻¹) * riemannZeta (p : ℂ) +
      dirichletBeta (p : ℂ)) =
      ((2 : ℂ) ^ p - 1) * riemannZeta (p : ℂ) +
        (2 : ℂ) ^ p * dirichletBeta (p : ℂ) := by
    field_simp [pow_ne_zero p (two_ne_zero : (2 : ℂ) ≠ 0)]
  rw [h_14_eq, h4p, show (2 : ℂ) ^ (2 * m - 1) * (2 : ℂ) ^ p * 2 * ∑' k : ℕ, ((4 * (k : ℂ) + 1) ^
    p)⁻¹ = (2 : ℂ) ^ (2 * m - 1) * ((2 : ℂ) ^ p * (2 * ∑' k : ℕ, ((4 * (k : ℂ) + 1) ^ p)⁻¹)) by
    ring, h_4r1, h_eval]
  dsimp [p]; push_cast; rfl

/-- Iterated derivative of $z \mapsto \psi(z / 2)$ on $\mathrm{Re}(s) > 0$. -/
theorem iteratedDeriv_digamma_div_two (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv k (fun z : ℂ ↦ Complex.digamma (z / 2)) s =
      (1 / 2 : ℂ) ^ k * iteratedDeriv k Complex.digamma (s / 2) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun z : ℂ ↦ Complex.digamma (z / 2)) =ᶠ[𝓝 s]
        fun z : ℂ ↦ (1 / 2 : ℂ) ^ k * iteratedDeriv k Complex.digamma (z / 2) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
        fun z hz ↦ ih hz
    have hs2 : s / 2 ∈ {w : ℂ | 0 < w.re} := by
      change 0 < (s / 2).re; simp only [div_ofNat_re]; linarith
    have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k Complex.digamma) (s / 2) :=
      differentiableAt_iteratedDeriv_of_analyticAt (analyticOnNhd_digamma (s / 2) hs2) k
    have hd_half : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have hcomp : HasDerivAt (fun z : ℂ ↦ iteratedDeriv k Complex.digamma (z / 2)) ((1 / 2 : ℂ) •
      deriv (iteratedDeriv k Complex.digamma) (s / 2)) s := by
      simpa [Function.comp_def] using HasDerivAt.scomp s hdiff_k.hasDerivAt hd_half
    rw [hev.deriv_eq, (hcomp.const_mul ((1 / 2 : ℂ) ^ k)).deriv, smul_eq_mul, pow_succ']; ring

end Papers.arxiv_2610_19175
