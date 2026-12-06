module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.Convergence
public import Papers.arxiv_2604_04162.TransitionInfinitePoles
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.Complex.IsolatedSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Laplace Pairs and Fourier Transitions (`ex:periodic`)

This module formalizes Example `ex:periodic` (Section 5, L677–746) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):

1. **Meromorphic Laplace pair and Fourier residues (L681–710)**: for any bounded measurable
   $T$-periodic function $f : \mathbb{R} \to \mathbb{C}$ ($T > 0$),
   $F(s) = g(s) / (1 - e^{-s T})$ with $g(s) = \int_0^T e^{-s u} f(u)\,du$ is meromorphic on
   $\mathbb{C}$, analytic away from $s_n = 2\pi i n / T$ ($n \in \mathbb{Z}$), agrees with the
   half-line Laplace integrals on $\mathrm{Re}\,s > 0$ and $\mathrm{Re}\,s < 0$, forms an
   absolutely continuous Laplace pair `(periodicLeftFn f, periodicRightFn f)` with
   `periodicRightFn f - periodicLeftFn f = f`, and satisfies
   $\mathrm{Res}_{s = s_n} F(s) = \widehat{f}(n)$ (a simple pole whenever $\widehat{f}(n) \ne 0$).
2. **Summable Fourier coefficient case via `TransitionInfinitePoles` (L723–728)**: when
   $\sum_{n \in \mathbb{Z}} \|\widehat{f}(n)\| < \infty$, `periodicLaplace f T` coincides away
   from $\{s_n\}$ with `infinitePolesSeries p r a` (via `Equiv.intEquivNat`), yielding primitive
   convergence from `thm_infinitepoles`, almost-everywhere Fourier representation in general, and
   uniform convergence to `periodicRightFn f - periodicLeftFn f` when `Continuous f`.
3. **Non-absolutely convergent counterexample $f(t) = \mathrm{sgn}(\sin t)$ (L730–743)**:
   $F(s) = (1 - e^{-s \pi}) / (s(1 + e^{-s \pi}))$ off $s = 0$, odd Fourier coefficients
   $\widehat{f}(2k + 1) = 2 / (i \pi (2k + 1))$, vanishing even coefficients, failure of absolute
   summability, and $L^1$ Cesàro–Fejér convergence.
4. **General $L^1$ Cesàro convergence of the periodic transition formula (L743)**: for every
   bounded measurable $T$-periodic $f$, the Cesàro–Fejér averages of the residue exponential
   partial sums converge in $L^1(\mathrm{AddCircle}\ T)$ to `periodicRightFn f - periodicLeftFn f`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Example 5.2 (L678–744) and Eq. (23) (L713–718),
    including `tendsto_eLpNorm_circleCesaroMean_periodic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

/-! ### 1. Periodic Laplace Transform, Half-Line Cutoffs, and Fourier Residues (L681–710) -/

/-- The single-period Laplace integral $g(s) = \int_0^T e^{-s u} f(u)\,du$. -/
def periodicPeriodLaplace (f : ℝ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) * f u

/-- Function-level unfolding of `periodicPeriodLaplace`. -/
theorem periodicPeriodLaplace_def (f : ℝ → ℂ) (T : ℝ) :
    periodicPeriodLaplace f T =
      fun s : ℂ ↦ ∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) * f u := by
  unfold periodicPeriodLaplace; rfl

/-- Pointwise evaluation of `periodicPeriodLaplace`. -/
@[simp, grind =]
theorem periodicPeriodLaplace_apply (f : ℝ → ℂ) (T : ℝ) (s : ℂ) :
    periodicPeriodLaplace f T s =
      ∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) * f u := by
  unfold periodicPeriodLaplace; rfl

/-- The meromorphic Laplace transform $F(s) = g(s) / (1 - e^{-s T})$ of a $T$-periodic
function. -/
def periodicLaplace (f : ℝ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  periodicPeriodLaplace f T s / (1 - Complex.exp (-s * (T : ℂ)))

/-- Function-level unfolding of `periodicLaplace`. -/
theorem periodicLaplace_def (f : ℝ → ℂ) (T : ℝ) :
    periodicLaplace f T =
      fun s : ℂ ↦ periodicPeriodLaplace f T s / (1 - Complex.exp (-s * (T : ℂ))) := by
  unfold periodicLaplace; rfl

/-- Pointwise evaluation of `periodicLaplace`. -/
@[simp, grind =]
theorem periodicLaplace_apply (f : ℝ → ℂ) (T : ℝ) (s : ℂ) :
    periodicLaplace f T s =
      periodicPeriodLaplace f T s / (1 - Complex.exp (-s * (T : ℂ))) := by
  unfold periodicLaplace; rfl

/-- Right half-line cutoff $f_r(t) = f(t) H(t)$ supported on $[0, \infty)$. -/
def periodicRightFn (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then f t else 0

/-- Function-level unfolding of `periodicRightFn`. -/
theorem periodicRightFn_def (f : ℝ → ℂ) :
    periodicRightFn f = fun t : ℝ ↦ if 0 ≤ t then f t else 0 := by
  unfold periodicRightFn; rfl

/-- Pointwise evaluation of `periodicRightFn`. -/
@[simp, grind =]
theorem periodicRightFn_apply (f : ℝ → ℂ) (t : ℝ) :
    periodicRightFn f t = if 0 ≤ t then f t else 0 := by
  unfold periodicRightFn; rfl

/-- Left half-line cutoff $f_l(t) = f(t)(H(t) - 1)$ supported on $(-\infty, 0)$. -/
def periodicLeftFn (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t < 0 then -f t else 0

/-- Function-level unfolding of `periodicLeftFn`. -/
theorem periodicLeftFn_def (f : ℝ → ℂ) :
    periodicLeftFn f = fun t : ℝ ↦ if t < 0 then -f t else 0 := by
  unfold periodicLeftFn; rfl

/-- Pointwise evaluation of `periodicLeftFn`. -/
@[simp, grind =]
theorem periodicLeftFn_apply (f : ℝ → ℂ) (t : ℝ) :
    periodicLeftFn f t = if t < 0 then -f t else 0 := by
  unfold periodicLeftFn; rfl

/-- Pointwise transition decomposition $f_r(t) - f_l(t) = f(t)$. -/
theorem periodicRightFn_sub_periodicLeftFn (f : ℝ → ℂ) (t : ℝ) :
    periodicRightFn f t - periodicLeftFn f t = f t := by
  by_cases ht : 0 ≤ t
  · simp [periodicRightFn_apply, periodicLeftFn_apply, ht, not_lt.mpr ht]
  · simp [periodicRightFn_apply, periodicLeftFn_apply, ht, lt_of_not_ge ht]

/-- Function-level transition decomposition $f_r - f_l = f$. -/
theorem periodicRightFn_sub_periodicLeftFn_fun (f : ℝ → ℂ) :
    periodicRightFn f - periodicLeftFn f = f :=
  funext (periodicRightFn_sub_periodicLeftFn f)

private lemma periodicRightFn_eq_indicator (f : ℝ → ℂ) :
    periodicRightFn f = (Ici (0 : ℝ)).indicator f := by
  ext t; by_cases ht : 0 ≤ t <;> simp [periodicRightFn_apply, indicator, mem_Ici, ht]

private lemma periodicLeftFn_eq_indicator (f : ℝ → ℂ) :
    periodicLeftFn f = (Iio (0 : ℝ)).indicator (-f) := by
  ext t; by_cases ht : t < 0 <;> simp [periodicLeftFn_apply, indicator, mem_Iio, ht]

private lemma locallyIntegrable_of_bounded {f : ℝ → ℂ} (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) : LocallyIntegrable f volume := by
  obtain ⟨C, hC⟩ := hf_bdd
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have hconst : IntegrableOn (fun _ : ℝ ↦ max C 0) (Metric.ball x 1) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  refine hconst.integrable.mono' hf_meas.restrict (ae_of_all _ fun t ↦ ?_)
  exact (hC t).trans (le_max_left C 0)

/-- The single-period Laplace integral `periodicPeriodLaplace f T` is entire on $\mathbb{C}$. -/
theorem periodicPeriodLaplace_differentiable {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    (T : ℝ) : Differentiable ℂ (periodicPeriodLaplace f T) := by
  obtain ⟨C, hC⟩ := hf_bdd
  let C₀ : ℝ := max C 0
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_of_bounded ⟨C, hC⟩ hf_meas
  intro z
  let F : ℂ → ℝ → ℂ := fun s u ↦ Complex.exp (-s * (u : ℂ)) * f u
  let F' : ℂ → ℝ → ℂ := fun s u ↦ (-(u : ℂ)) * Complex.exp (-s * (u : ℂ)) * f u
  let B : ℝ := |T| * Real.exp ((‖z‖ + 1) * |T|) * C₀
  have hF_meas : ∀ᶠ s in 𝓝 z, AEStronglyMeasurable (F s) (volume.restrict (Ι 0 T)) :=
    Eventually.of_forall fun s ↦
      ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))).aestronglyMeasurable.mul
        hf_meas).restrict
  have hF_int : IntervalIntegrable (F z) volume 0 T := by
    have hloc_z : LocallyIntegrable (F z) volume := by
      simpa only [F, mul_comm] using
        hf_loc.continuous_mul (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)))
    exact (hloc_z.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι 0 T)) :=
    (((by fun_prop : Continuous fun u : ℝ ↦
        (-(u : ℂ)) * Complex.exp (-z * (u : ℂ))).aestronglyMeasurable).mul hf_meas).restrict
  have h_bound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) T → ∀ s ∈ Metric.ball z 1, ‖F' s u‖ ≤ B :=
    Eventually.of_forall fun u hu s hs ↦ by
      have hu_uIcc : u ∈ uIcc (0 : ℝ) T := uIoc_subset_uIcc hu
      have hu_abs : |u| ≤ |T| := by
        rw [abs_le]
        exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg T)) (neg_abs_le T)).trans hu_uIcc.1,
          hu_uIcc.2.trans (max_le (abs_nonneg T) (le_abs_self T))⟩
      have hs_norm : ‖s‖ ≤ ‖z‖ + 1 := by
        have hdist : ‖s - z‖ < 1 := mem_ball_iff_norm.mp hs
        calc ‖s‖ = ‖(s - z) + z‖ := by ring_nf
          _ ≤ ‖s - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 + ‖z‖ := by linarith
          _ = ‖z‖ + 1 := by ring
      have hre : (-s * (u : ℂ)).re ≤ (‖z‖ + 1) * |T| := by
        calc (-s * (u : ℂ)).re = -(s.re * u) := by simp
          _ ≤ |s.re * u| := neg_le_abs _
          _ = |s.re| * |u| := abs_mul _ _
          _ ≤ ‖s‖ * |u| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm s) (abs_nonneg u)
          _ ≤ (‖z‖ + 1) * |T| := mul_le_mul hs_norm hu_abs (abs_nonneg u) (by positivity)
      calc ‖F' s u‖ = |u| * Real.exp (-s * (u : ℂ)).re * ‖f u‖ := by
            simp [F', Complex.norm_exp, mul_assoc]
        _ ≤ |T| * Real.exp ((‖z‖ + 1) * |T|) * C₀ := by
            have hfu : ‖f u‖ ≤ C₀ := (hC u).trans (le_max_left C 0)
            gcongr
  have h_diff : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) T → ∀ s ∈ Metric.ball z 1,
      HasDerivAt (fun w : ℂ ↦ F w u) (F' s u) s :=
    Eventually.of_forall fun u _ s _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (u : ℂ)))
          (Complex.exp (-s * (u : ℂ)) * (-1 * (u : ℂ))) s :=
        (((hasDerivAt_id s).neg).mul_const (u : ℂ)).cexp
      refine (hd.mul_const (f u)).congr_deriv ?_
      dsimp only [F']; ring
  have hhas := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (Metric.ball_mem_nhds z one_pos) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2
  have hfun : periodicPeriodLaplace f T = fun s : ℂ ↦ ∫ u in (0 : ℝ)..T, F s u := rfl
  rw [hfun]
  exact hhas.differentiableAt

private lemma exp_neg_mul_period_eq_one_iff {T : ℝ} (hT : 0 < T) (s : ℂ) :
    Complex.exp (-s * (T : ℂ)) = 1 ↔
      ∃ n : ℤ, s = ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_eq_one_iff]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hk' : s = -((k : ℂ) * (2 * Real.pi * Complex.I) / (T : ℂ)) := by
      rw [← neg_div, eq_div_iff hT_ne]
      linear_combination -hk
    rw [hk']; push_cast; ring
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    push_cast; field_simp [hT_ne]

/-- `periodicLaplace f T` is complex analytic away from $\{2 \pi i n / T : n \in \mathbb{Z}\}$. -/
theorem analyticAt_periodicLaplace {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I) :
    AnalyticAt ℂ (periodicLaplace f T) s := by
  have hg : AnalyticAt ℂ (periodicPeriodLaplace f T) s :=
    (periodicPeriodLaplace_differentiable hf_bdd hf_meas T).differentiableOn.analyticOnNhd
      isOpen_univ s (mem_univ s)
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp (-z * (T : ℂ))) s := by fun_prop
  have hd_ne : 1 - Complex.exp (-s * (T : ℂ)) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (exp_neg_mul_period_eq_one_iff hT s).mp (sub_eq_zero.mp h0).symm
    exact hs n hn
  simpa only [periodicLaplace_def] using hg.fun_div hd hd_ne

/-- `periodicLaplace f T` is meromorphic on the entire complex plane $\mathbb{C}$. -/
theorem meromorphicOn_periodicLaplace {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    (T : ℝ) : MeromorphicOn (periodicLaplace f T) Set.univ := fun s _ ↦ by
  have hg : AnalyticAt ℂ (periodicPeriodLaplace f T) s :=
    (periodicPeriodLaplace_differentiable hf_bdd hf_meas T).differentiableOn.analyticOnNhd
      isOpen_univ s (mem_univ s)
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp (-z * (T : ℂ))) s := by fun_prop
  simpa only [periodicLaplace_def] using hg.meromorphicAt.fun_div hd.meromorphicAt

/-- Exponential Laplace integrability on $(0, \infty)$ for bounded measurable functions when
$\mathrm{Re}\,s > 0$. -/
theorem integrableOn_cexp_neg_mul_Ioi_of_bounded {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0) volume := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine Integrable.mono'
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul (max C 0))
    (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.mul hf_meas).restrict)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact (mul_le_mul_of_nonneg_left ((hC t).trans (le_max_left C 0))
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- Right-half-plane Laplace integral representation (`ex:periodic`, L687–702): for
$\mathrm{Re}\,s > 0$, $\int_0^{+\infty} e^{-s t} f(t)\,dt = g(s)/(1 - e^{-s T})$. -/
theorem integral_Ioi_cexp_neg_mul_periodic {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t) = periodicLaplace f T s := by
  let S : ℕ → Set ℝ := fun n ↦ Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ measurableSet_Ioc
  have hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [disjoint_iff_forall_ne]
    intro x hx y hy hxy
    have h1 : x ≤ ((m + 1 : ℕ) : ℝ) * T := hx.2
    have h2 : (n : ℝ) * T < y := hy.1
    have hmn_le : ((m + 1 : ℕ) : ℝ) * T ≤ (n : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hT.le
    linarith
  have hS_union : (⋃ n : ℕ, S n) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, S, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n, hn1, _⟩
      exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hT.le) hn1
    · intro ht
      have htT : 0 < t / T := div_pos ht hT
      have hceil_pos : 0 < Nat.ceil (t / T) := Nat.ceil_pos.mpr htT
      refine ⟨Nat.ceil (t / T) - 1, ?_, ?_⟩
      · have hlt : ((Nat.ceil (t / T) - 1 : ℕ) : ℝ) < t / T :=
          Nat.lt_ceil.mp (Nat.sub_lt hceil_pos one_pos)
        exact (lt_div_iff₀ hT).mp hlt
      · have hle : t / T ≤ ((Nat.ceil (t / T) - 1 + 1 : ℕ) : ℝ) := by
          rw [Nat.sub_add_cancel hceil_pos]
          exact Nat.le_ceil _
        exact (div_le_iff₀ hT).mp hle
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (⋃ n : ℕ, S n) volume :=
    hS_union ▸ integrableOn_cexp_neg_mul_Ioi_of_bounded hf_bdd hf_meas hs
  have hsum_int := MeasureTheory.hasSum_integral_iUnion hS_meas hS_disj hint
  rw [hS_union] at hsum_int
  have hterm : ∀ n : ℕ,
      (∫ t in S n, Complex.exp (-s * (t : ℂ)) * f t) =
        (Complex.exp (-s * (T : ℂ))) ^ n * periodicPeriodLaplace f T s := fun n ↦ by
    have hle : (n : ℝ) * T ≤ ((n + 1 : ℕ) : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hT.le
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * f u) ((n : ℝ) * T) (a := 0) (b := T)
    rw [zero_add] at hcomp
    rw [← intervalIntegral.integral_of_le hle,
      show ((n + 1 : ℕ) : ℝ) * T = T + (n : ℝ) * T by push_cast; ring, ← hcomp]
    have hcongr : (fun u : ℝ ↦ Complex.exp (-s * ((u + (n : ℝ) * T : ℝ) : ℂ)) *
        f (u + (n : ℝ) * T)) =
        fun u : ℝ ↦ (Complex.exp (-s * (T : ℂ))) ^ n * (Complex.exp (-s * (u : ℂ)) * f u) := by
      ext u
      rw [hf_per.nat_mul n u, ← Complex.exp_nat_mul]
      push_cast
      rw [← mul_assoc, ← Complex.exp_add]
      congr 1
      · congr 1; ring
    rw [hcongr, intervalIntegral.integral_const_mul, periodicPeriodLaplace_apply]
  have hnorm_lt : ‖Complex.exp (-s * (T : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Real.exp_lt_one_iff]
    nlinarith
  have hgeom : HasSum (fun n : ℕ ↦ (Complex.exp (-s * (T : ℂ))) ^ n * periodicPeriodLaplace f T s)
      ((1 - Complex.exp (-s * (T : ℂ)))⁻¹ * periodicPeriodLaplace f T s) :=
    (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_right _
  rw [hsum_int.unique (hgeom.congr_fun fun n ↦ hterm n), periodicLaplace_apply, div_eq_inv_mul]

/-- Exponential Laplace integrability on $(-\infty, 0]$ for bounded measurable functions when
$\mathrm{Re}\,s < 0$. -/
theorem integrableOn_cexp_neg_mul_Iic_of_bounded {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Iic 0) volume := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hIoi := integrableOn_cexp_neg_mul_Ioi_of_bounded (f := fun u : ℝ ↦ f (-u))
    (let ⟨C, hC⟩ := hf_bdd; ⟨C, fun u ↦ hC (-u)⟩)
    (hf_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
    (by simpa using neg_pos.mpr hs : 0 < (-s).re)
  have hcomp : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(-s) * ((-t : ℝ) : ℂ)) * f (-(-t)))
      (Iio 0) volume := by
    rw [← show (fun t : ℝ ↦ -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) from by ext t; simp]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hIoi
  exact (integrableOn_Iic_iff_integrableOn_Iio).mpr <|
    hcomp.congr_fun (fun t _ ↦ by simp [Complex.ofReal_neg, mul_neg, neg_mul]) measurableSet_Iio

/-- Left-half-plane Laplace integral representation (`ex:periodic`, L707): for
$\mathrm{Re}\,s < 0$, $-\int_{-\infty}^0 e^{-s t} f(t)\,dt = g(s)/(1 - e^{-s T})$. -/
theorem neg_integral_Iic_cexp_neg_mul_periodic {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) {s : ℂ} (hs : s.re < 0) :
    (-∫ t in Iic (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t) = periodicLaplace f T s := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have href : Function.Periodic (fun u : ℝ ↦ f (-u)) T := fun u ↦ by
    have h := hf_per (-u - T)
    rw [sub_add_cancel] at h
    simpa [neg_add_rev, add_comm, sub_eq_neg_add] using h.symm
  have hmeas_ref : AEStronglyMeasurable (fun u : ℝ ↦ f (-u)) volume :=
    hf_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hIoi := integral_Ioi_cexp_neg_mul_periodic hT href
    (let ⟨C, hC⟩ := hf_bdd; ⟨C, fun u ↦ hC (-u)⟩) hmeas_ref (s := -s)
    (by simpa using neg_pos.mpr hs)
  have hint_eq : (∫ t in Iic (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(-s) * (u : ℂ)) * f (-u) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
      show Iio (0 : ℝ) = (fun t : ℝ ↦ -t) ⁻¹' Ioi (0 : ℝ) from by ext t; simp,
      ← hmp.setIntegral_preimage_emb hemb (fun u : ℝ ↦ Complex.exp (-(-s) * (u : ℂ)) * f (-u))]
    exact setIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) fun t _ ↦ by
      simp [Complex.ofReal_neg, mul_neg, neg_mul]
  have hg_ref : periodicPeriodLaplace (fun u : ℝ ↦ f (-u)) T (-s) =
      Complex.exp (s * (T : ℂ)) * periodicPeriodLaplace f T s := by
    rw [periodicPeriodLaplace_apply, periodicPeriodLaplace_apply]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ Complex.exp (-(-s) * (x : ℂ)) * f (-x)) T (a := 0) (b := T)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hfv : f (-(T - v)) = f v := by
      have h := hf_per (v - T)
      rw [sub_add_cancel] at h
      simpa [neg_sub] using h.symm
    rw [hfv, ← mul_assoc, ← Complex.exp_add]
    congr 1; push_cast; congr 1; ring
  rw [hint_eq, hIoi, periodicLaplace_apply, periodicLaplace_apply, hg_ref]
  have h1_pos : 1 - Complex.exp (-(-s) * (T : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖Complex.exp (-(-s) * (T : ℂ))‖ = 1 := by rw [← sub_eq_zero.mp h0]; simp
    rw [Complex.norm_exp, show (-(-s) * (T : ℂ)).re = s.re * T by simp,
      Real.exp_eq_one_iff] at hnorm
    nlinarith
  have h1_neg : 1 - Complex.exp (-s * (T : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖Complex.exp (-s * (T : ℂ))‖ = 1 := by rw [← sub_eq_zero.mp h0]; simp
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Real.exp_eq_one_iff] at hnorm
    nlinarith
  have hmul : Complex.exp (s * (T : ℂ)) * Complex.exp (-(s * (T : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [show -(-s) * (T : ℂ) = s * (T : ℂ) by ring] at h1_pos ⊢
  rw [neg_mul] at h1_neg ⊢
  field_simp [h1_pos, h1_neg]
  linear_combination periodicPeriodLaplace f T s * hmul

private lemma tendsto_intervalIntegral_of_integrable {h : ℝ → ℂ} (hh : Integrable h volume) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, h t) (atBot ×ˢ atTop) (𝓝 (∫ t : ℝ, h t)) := by
  have htop := intervalIntegral_tendsto_integral_Ioi 0 hh.integrableOn tendsto_id
  have hbot := intervalIntegral_tendsto_integral_Iic 0 hh.integrableOn tendsto_id
  have hsplit : ∫ t : ℝ, h t = (∫ t in Iic (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), h t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ]
  rw [hsplit]
  refine ((hbot.comp tendsto_fst).add (htop.comp tendsto_snd)).congr fun p ↦ ?_
  exact intervalIntegral.integral_add_adjacent_intervals hh.intervalIntegrable hh.intervalIntegrable

/-- The half-line cutoffs `(periodicLeftFn f, periodicRightFn f)` form an absolutely continuous
Laplace pair for `periodicLaplace f T` on $\mathbb{C}$ with separatrix $\mathrm{Re}\,s = 0$
(`ex:periodic`, L707–710). -/
theorem isAbsContLaplacePair_periodicLaplace {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) :
    IsAbsContLaplacePair (periodicLaplace f T) (periodicLeftFn f) (periodicRightFn f) ⊥ 0 ⊤ := by
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_of_bounded hf_bdd hf_meas
  refine
    { hac := EReal.bot_lt_coe 0
      hcb := EReal.coe_lt_top 0
      meromorphicOn := fun s _ ↦ meromorphicOn_periodicLaplace hf_bdd hf_meas T s (mem_univ s)
      locInt_left := (periodicLeftFn_eq_indicator f) ▸ hf_loc.neg.indicator measurableSet_Iio
      locInt_right := (periodicRightFn_eq_indicator f) ▸ hf_loc.indicator measurableSet_Ici
      rep_left := fun s hs ↦ ?_
      rep_right := fun s hs ↦ ?_ }
  · have hs_neg : s.re < 0 := EReal.coe_lt_coe_iff.mp (mem_verticalStrip_iff _ _ _ |>.mp hs).2
    have hind : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * periodicLeftFn f t) =
        (Iio (0 : ℝ)).indicator (fun t : ℝ ↦ -(Complex.exp (-s * (t : ℂ)) * f t)) := by
      ext t; by_cases ht : t < 0 <;> simp [periodicLeftFn_apply, indicator, mem_Iio, ht]
    have hint : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * periodicLeftFn f t) volume :=
      (hind ▸ (integrable_indicator_iff measurableSet_Iio).mpr
        ((integrableOn_Iic_iff_integrableOn_Iio).mp
          (integrableOn_cexp_neg_mul_Iic_of_bounded hf_bdd hf_meas hs_neg)).neg)
    rw [(show periodicLaplace f T s =
        ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * periodicLeftFn f t by
      rw [hind, integral_indicator measurableSet_Iio, integral_neg,
        setIntegral_congr_set Iio_ae_eq_Iic,
        neg_integral_Iic_cexp_neg_mul_periodic hT hf_per hf_bdd hf_meas hs_neg])]
    exact tendsto_intervalIntegral_of_integrable hint
  · have hs_pos : 0 < s.re := EReal.coe_lt_coe_iff.mp (mem_verticalStrip_iff _ _ _ |>.mp hs).1
    have hind : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * periodicRightFn f t) =
        (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [periodicRightFn_apply, indicator, mem_Ici, ht]
    have hint : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * periodicRightFn f t)
        volume :=
      hind ▸ (integrable_indicator_iff measurableSet_Ici).mpr
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_cexp_neg_mul_Ioi_of_bounded hf_bdd hf_meas hs_pos))
    rw [(show periodicLaplace f T s =
        ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * periodicRightFn f t by
      rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_Ioi_cexp_neg_mul_periodic hT hf_per hf_bdd hf_meas hs_pos])]
    exact tendsto_intervalIntegral_of_integrable hint

/-- The $n$-th Fourier coefficient of the circle lift `hf_per.lift` equals
$T^{-1} g(2\pi i n / T)$. -/
theorem fourierCoeff_periodicLift_eq {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (n : ℤ) :
    fourierCoeff hf_per.lift n =
      (1 / (T : ℂ)) *
        periodicPeriodLaplace f T (((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I) := by
  rw [fourierCoeff_eq_intervalIntegral hf_per.lift n 0, zero_add,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, periodicPeriodLaplace_apply]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [smul_eq_mul, Function.Periodic.lift_coe, fourier_coe_apply]
  congr 2
  push_cast
  ring

private lemma periodicLaplace_laurent_at_pole {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    (n : ℤ) :
    let s₀ : ℂ := ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I
    let r₀ : ℂ := (1 / (T : ℂ)) * periodicPeriodLaplace f T s₀
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ s₀ ∧ φ s₀ = r₀ ∧
      (periodicLaplace f T =ᶠ[𝓝[≠] s₀] fun s : ℂ ↦ (s - s₀) ^ (-1 : ℤ) • φ s) := by
  intro s₀ r₀
  let g : ℂ → ℂ := periodicPeriodLaplace f T
  let d : ℂ → ℂ := fun s ↦ 1 - Complex.exp (-s * (T : ℂ))
  have hg : AnalyticAt ℂ g s₀ :=
    (periodicPeriodLaplace_differentiable hf_bdd hf_meas T).differentiableOn.analyticOnNhd
      isOpen_univ s₀ (mem_univ s₀)
  have hd : AnalyticAt ℂ d s₀ := by fun_prop
  have hexp0 : Complex.exp (-s₀ * (T : ℂ)) = 1 :=
    (exp_neg_mul_period_eq_one_iff hT s₀).mpr ⟨n, rfl⟩
  have hd0 : d s₀ = 0 := by dsimp only [d]; rw [hexp0, sub_self]
  have hd_deriv : HasDerivAt d (T : ℂ) s₀ := by
    have h1 : HasDerivAt (fun s : ℂ ↦ Complex.exp (-s * (T : ℂ)))
        (Complex.exp (-s₀ * (T : ℂ)) * (-1 * (T : ℂ))) s₀ :=
      (((hasDerivAt_id s₀).neg).mul_const (T : ℂ)).cexp
    refine ((hasDerivAt_const s₀ (1 : ℂ)).sub h1).congr_deriv ?_
    rw [hexp0]; ring
  let q : ℂ → ℂ := dslope d s₀
  have hq : AnalyticAt ℂ q s₀ := hd.dslope s₀
  have hq0 : q s₀ = (T : ℂ) := by dsimp only [q]; rw [dslope_same, hd_deriv.deriv]
  have hq_ne : q s₀ ≠ 0 := hq0 ▸ Complex.ofReal_ne_zero.mpr hT.ne'
  refine ⟨fun s ↦ g s / q s, hg.fun_div hq hq_ne, ?_, ?_⟩
  · dsimp only; rw [hq0]; dsimp only [r₀, g]; ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ s₀ := mem_compl_singleton_iff.mp hs
    have hd_eq : d s = (s - s₀) * q s := by
      dsimp only [q]
      rw [dslope_of_ne d hs_ne, slope_def_field, hd0, sub_zero,
        mul_div_cancel₀ _ (sub_ne_zero.mpr hs_ne)]
    rw [periodicLaplace_apply, show 1 - Complex.exp (-s * (T : ℂ)) = d s from rfl, hd_eq,
      zpow_neg_one, smul_eq_mul]
    dsimp only [g]
    field_simp

/-- **Fourier residue formula** (`ex:periodic`, L703–705): the residue of `periodicLaplace f T`
at $s_n = 2\pi i n / T$ equals the $n$-th Fourier coefficient $\widehat{f}(n)$ of $f$. -/
theorem residue_periodicLaplace_eq_fourierCoeff {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) (n : ℤ) :
    TauCeti.Contour.residue (periodicLaplace f T)
        (((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I) =
      fourierCoeff hf_per.lift n := by
  obtain ⟨φ, hφ_an, hφ0, heq⟩ := periodicLaplace_laurent_at_pole hT.out hf_bdd hf_meas n
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := (-1 : ℤ)) le_rfl hφ_an heq]
  simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedDeriv_zero, one_smul, hφ0, fourierCoeff_periodicLift_eq hf_per n]

/-- At each pole $s_n = 2\pi i n / T$, subtracting $\widehat{f}(n)/(s - s_n)$ from
`periodicLaplace f T` leaves a removable singularity. -/
theorem isRemovableSingularityAt_periodicLaplace_sub_simplePole {T : ℝ} [hT : Fact (0 < T)]
    {f : ℝ → ℂ} (hf_per : Function.Periodic f T)
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    (n : ℤ) :
    let s₀ : ℂ := ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I
    Complex.IsRemovableSingularityAt
      (fun s : ℂ ↦ periodicLaplace f T s - fourierCoeff hf_per.lift n / (s - s₀)) s₀ := by
  intro s₀
  obtain ⟨φ, hφ_an, hφ0, heq⟩ := periodicLaplace_laurent_at_pole hT.out hf_bdd hf_meas n
  refine ⟨dslope φ s₀, hφ_an.dslope s₀, ?_⟩
  filter_upwards [heq, self_mem_nhdsWithin] with s hs hs_ne
  have hs0 : s ≠ s₀ := mem_compl_singleton_iff.mp hs_ne
  rw [hs, zpow_neg_one, smul_eq_mul, fourierCoeff_periodicLift_eq hf_per n, ← hφ0,
    dslope_of_ne φ hs0, slope_def_field]
  dsimp only [s₀] at hs0 ⊢
  field_simp [sub_ne_zero.mpr hs0]

/-- Whenever $\widehat{f}(n) \ne 0$, $s_n = 2\pi i n / T$ is a simple pole of
`periodicLaplace f T` (`ex:periodic`, L703–705). -/
theorem isPoleOfOrderAt_periodicLaplace_of_fourierCoeff_ne_zero {T : ℝ} [hT : Fact (0 < T)]
    {f : ℝ → ℂ} (hf_per : Function.Periodic f T)
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf_meas : AEStronglyMeasurable f volume)
    {n : ℤ} (hn : fourierCoeff hf_per.lift n ≠ 0) :
    Complex.IsPoleOfOrderAt (periodicLaplace f T)
      (((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I) 1 := by
  let s₀ : ℂ := ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I
  obtain ⟨φ, hφ_an, hφ0, heq⟩ := periodicLaplace_laurent_at_pole hT.out hf_bdd hf_meas n
  rw [Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero]
  refine ⟨one_pos, meromorphicOn_periodicLaplace hf_bdd hf_meas T s₀ (mem_univ s₀),
    fourierCoeff hf_per.lift n, hn, ?_⟩
  have hlim : Tendsto φ (𝓝[≠] s₀) (𝓝 (fourierCoeff hf_per.lift n)) := by
    rw [fourierCoeff_periodicLift_eq hf_per n, ← hφ0]
    exact hφ_an.continuousAt.continuousWithinAt
  refine hlim.congr' ?_
  filter_upwards [heq, self_mem_nhdsWithin] with s hs hs_ne
  have hs0 : s ≠ s₀ := mem_compl_singleton_iff.mp hs_ne
  rw [hs, pow_one, zpow_neg_one, smul_eq_mul, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs0)]

/-! ### 2. Summable Fourier Coefficient Case via `TransitionInfinitePoles` (L723–728) -/

private lemma periodicLift_eq_liftIoc {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) : hf_per.lift = AddCircle.liftIoc T 0 f := by
  ext x
  let y := AddCircle.equivIoc T 0 x
  have hy_mem : y.1 ∈ Ioc (0 : ℝ) (0 + T) := y.2
  have hcoe : (y.1 : AddCircle T) = x := AddCircle.coe_equivIoc
  rw [← hcoe, Function.Periodic.lift_coe, AddCircle.liftIoc_coe_apply hy_mem]

/-- The circle lift `hf_per.lift` of any bounded measurable $T$-periodic function belongs to
$L^p(\mathrm{AddCircle}\ T)$ for every $p \in [1, \infty]$. -/
theorem memLp_periodicLift {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    MemLp hf_per.lift p AddCircle.haarAddCircle := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hmem_Ioc : MemLp f ∞ (volume.restrict (Ioc 0 (0 + T))) :=
    MemLp.of_bound hf_meas.restrict (max C 0) (ae_of_all _ fun t ↦ (hC t).trans (le_max_left C 0))
  have hmem_inf : MemLp hf_per.lift ∞ AddCircle.haarAddCircle := by
    rw [periodicLift_eq_liftIoc hf_per]
    exact hmem_Ioc.memLp_liftIoc.haarAddCircle
  exact hmem_inf.mono_exponent le_top

private lemma periodicLift_ae_eq_tsum_of_summable {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hsum : Summable fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖) :
    hf_per.lift =ᵐ[AddCircle.haarAddCircle]
      fun x : AddCircle T ↦ ∑' n : ℤ, fourier n x • fourierCoeff hf_per.lift n := by
  let g : AddCircle T → ℂ :=
    fun x ↦ ∑' n : ℤ, fourier n x • fourierCoeff hf_per.lift n
  have hg_cont : Continuous g := by
    refine continuous_tsum (u := fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖)
      (fun n ↦ (fourier n).continuous.smul continuous_const) hsum fun n x ↦ ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have hf_mem2 : MemLp hf_per.lift 2 AddCircle.haarAddCircle :=
    memLp_periodicLift hf_per hf_bdd hf_meas 2
  have hg_mem2 : MemLp g 2 AddCircle.haarAddCircle := by
    have hbd : ∃ C' : ℝ, ∀ x : AddCircle T, ‖g x‖ ≤ C' := by
      obtain ⟨x₀, -, hx₀⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.norm.continuousOn
      exact ⟨‖g x₀‖, fun x ↦ hx₀ (mem_univ x)⟩
    obtain ⟨C', hC'⟩ := hbd
    exact MemLp.of_bound hg_cont.aestronglyMeasurable C' (ae_of_all _ hC')
  let f₂ := hf_mem2.toLp hf_per.lift
  let g₂ := hg_mem2.toLp g
  have hf_coeff : fourierCoeff (⇑f₂) = fourierCoeff hf_per.lift :=
    fourierCoeff_congr_ae hf_mem2.coeFn_toLp
  have hg_coeff : fourierCoeff (⇑g₂) = fourierCoeff hf_per.lift := by
    rw [fourierCoeff_congr_ae hg_mem2.coeFn_toLp, fourierCoeff_tsum_fourier_smul hsum]
  have hf_sum := hasSum_fourier_series_L2 f₂
  have hg_sum := hasSum_fourier_series_L2 g₂
  rw [hf_coeff] at hf_sum
  rw [hg_coeff] at hg_sum
  have heq : f₂ = g₂ := hf_sum.unique hg_sum
  have hcoe : (f₂ : AddCircle T → ℂ) = (g₂ : AddCircle T → ℂ) :=
    congrArg (fun u : Lp ℂ 2 AddCircle.haarAddCircle ↦ (u : AddCircle T → ℂ)) heq
  exact hf_mem2.coeFn_toLp.symm.trans (hcoe ▸ hg_mem2.coeFn_toLp)

private lemma periodic_ae_eq_tsum_of_summable {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hsum : Summable fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖) :
    f =ᵐ[volume] fun t : ℝ ↦
      ∑' n : ℤ, fourierCoeff hf_per.lift n *
        Complex.exp (((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
  let g : AddCircle T → ℂ :=
    fun x ↦ ∑' n : ℤ, fourier n x • fourierCoeff hf_per.lift n
  have hae : hf_per.lift =ᵐ[AddCircle.haarAddCircle] g :=
    periodicLift_ae_eq_tsum_of_summable hf_per hf_bdd hf_meas hsum
  have hg_cont : Continuous g := by
    refine continuous_tsum (u := fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖)
      (fun n ↦ (fourier n).continuous.smul continuous_const) hsum fun n x ↦ ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have hint_zero : ∫ x : AddCircle T, ‖hf_per.lift x - g x‖ ∂AddCircle.haarAddCircle = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  have hunit : ∀ m : ℤ, ∀ᵐ t ∂volume, t ∈ Ioc ((m : ℝ) * T) ((m : ℝ) * T + T) →
      f t = g (t : AddCircle T) := fun m ↦ by
    have hint_m : (∫ t in Ioc ((m : ℝ) * T) ((m : ℝ) * T + T), ‖f t - g (t : AddCircle T)‖) =
        0 := by
      have hle : (m : ℝ) * T ≤ (m : ℝ) * T + T := le_add_of_nonneg_right hT.out.le
      have hcongr : (∫ t in ((m : ℝ) * T)..((m : ℝ) * T + T), ‖f t - g (t : AddCircle T)‖) =
          ∫ t in ((m : ℝ) * T)..((m : ℝ) * T + T),
            (fun x : AddCircle T ↦ ‖hf_per.lift x - g x‖) (t : AddCircle T) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only; rw [Function.Periodic.lift_coe]
      have hpre := AddCircle.intervalIntegral_preimage T ((m : ℝ) * T)
        (fun x : AddCircle T ↦ ‖hf_per.lift x - g x‖)
      have hhaar := AddCircle.integral_haarAddCircle (T := T)
        (f := fun x : AddCircle T ↦ ‖hf_per.lift x - g x‖)
      rw [hint_zero] at hhaar
      have hzero_vol : ∫ x : AddCircle T, ‖hf_per.lift x - g x‖ = 0 :=
        (smul_eq_zero_iff_right (inv_ne_zero hT.out.ne')).mp hhaar.symm
      rw [← intervalIntegral.integral_of_le hle, hcongr, hpre, hzero_vol]
    have hm_int : IntegrableOn (fun t : ℝ ↦ ‖f t - g (t : AddCircle T)‖)
        (Ioc ((m : ℝ) * T) ((m : ℝ) * T + T)) volume := by
      have hf_loc := locallyIntegrable_of_bounded hf_bdd hf_meas
      have hg_loc : LocallyIntegrable (fun t : ℝ ↦ g (t : AddCircle T)) volume :=
        (hg_cont.comp (AddCircle.continuous_mk' T)).locallyIntegrable
      have hsub_loc : LocallyIntegrable (fun t : ℝ ↦ f t - g (t : AddCircle T)) volume :=
        hf_loc.sub hg_loc
      exact ((hsub_loc.integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).norm
    have hae_m := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ norm_nonneg _) hm_int).mp hint_m
    have hae_m' : ∀ᵐ t ∂volume.restrict (Ioc ((m : ℝ) * T) ((m : ℝ) * T + T)),
        ‖f t - g (t : AddCircle T)‖ = 0 := hae_m
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_m'
    filter_upwards [hae_m'] with t ht hmem
    exact sub_eq_zero.mp (norm_eq_zero.mp (ht hmem))
  have hae_fg : f =ᵐ[volume] fun t : ℝ ↦ g (t : AddCircle T) := by
    filter_upwards [ae_all_iff.mpr hunit] with t ht
    have hcov : ∃ m : ℤ, t ∈ Ioc ((m : ℝ) * T) ((m : ℝ) * T + T) := by
      let m : ℤ := Int.ceil (t / T) - 1
      refine ⟨m, ?_, ?_⟩
      · have hlt : (m : ℝ) < t / T := Int.lt_ceil.mp (by dsimp [m]; omega)
        exact (lt_div_iff₀ hT.out).mp hlt
      · have hle : t / T ≤ ((m + 1 : ℤ) : ℝ) := by
          dsimp [m]; rw [sub_add_cancel]; exact Int.le_ceil (t / T)
        have hle' := (div_le_iff₀ hT.out).mp hle
        simpa [add_mul, one_mul] using hle'
    obtain ⟨m, hm⟩ := hcov
    exact ht m hm
  filter_upwards [hae_fg] with t ht
  rw [ht]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, mul_comm, fourier_coe_apply]
  congr 2; push_cast; ring

/-- When $f$ is bounded measurable $T$-periodic with $\sum_{n \in \mathbb{Z}} \|\widehat{f}(n)\|
< \infty$, `periodicLaplace f T` agrees away from $\{2\pi i n / T : n \in \mathbb{Z}\}$ with
`infinitePolesSeries p r a` indexed via `Equiv.intEquivNat`. -/
theorem periodicLaplace_eq_infinitePolesSeries_of_ne {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hsum : Summable fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖)
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I) :
    let p : ℕ → ℝ := fun k ↦ 2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T
    let r : ℕ → ℕ := fun _ ↦ 1
    let a : ℕ → ℕ → ℂ := fun k _ ↦ fourierCoeff hf_per.lift (Equiv.intEquivNat.symm k)
    periodicLaplace f T s = infinitePolesSeries p r a s := by
  intro p r a
  let sn : ℤ → ℂ := fun n ↦ ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I
  let term : ℤ → ℝ → ℂ := fun n u ↦
    fourierCoeff hf_per.lift n * (Complex.exp (-s * (u : ℂ)) * Complex.exp (sn n * (u : ℂ)))
  have hT_pos := hT.out
  have hae := periodic_ae_eq_tsum_of_summable hf_per hf_bdd hf_meas hsum
  have hper_int : periodicPeriodLaplace f T s =
      ∫ u in Ioc (0 : ℝ) T, ∑' n : ℤ, term n u := by
    rw [periodicPeriodLaplace_apply, intervalIntegral.integral_of_le hT_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae] with u hu _
    rw [hu, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [term, sn]; ring
  have hterm_int : ∀ n : ℤ, Integrable (term n) (volume.restrict (Ioc 0 T)) := fun n ↦
    (by fun_prop : Continuous (term n)).integrableOn_Ioc
  have hterm_norm : Summable fun n : ℤ ↦ ∫ u in Ioc (0 : ℝ) T, ‖term n u‖ := by
    let B : ℝ := T * Real.exp (|s.re| * T)
    refine (hsum.mul_right B).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    have hpt : ∀ u ∈ Ioc (0 : ℝ) T, ‖term n u‖ ≤ ‖fourierCoeff hf_per.lift n‖ *
        Real.exp (|s.re| * T) := fun u hu ↦ by
      have hre1 : (-s * (u : ℂ)).re ≤ |s.re| * T := by
        calc (-s * (u : ℂ)).re = -(s.re * u) := by simp
          _ ≤ |s.re * u| := neg_le_abs _
          _ = |s.re| * |u| := abs_mul _ _
          _ ≤ |s.re| * T := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩) (abs_nonneg _)
      have hre2 : (sn n * (u : ℂ)).re = 0 := by dsimp [sn]; simp [mul_assoc]
      calc ‖term n u‖ = ‖fourierCoeff hf_per.lift n‖ *
              (Real.exp (-s * (u : ℂ)).re * Real.exp (sn n * (u : ℂ)).re) := by
            simp [term, Complex.norm_exp]
        _ = ‖fourierCoeff hf_per.lift n‖ * Real.exp (-s * (u : ℂ)).re := by
            rw [hre2, Real.exp_zero, mul_one]
        _ ≤ ‖fourierCoeff hf_per.lift n‖ * Real.exp (|s.re| * T) := by
            gcongr
    refine (setIntegral_mono_on (hterm_int n).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hpt).trans_eq ?_
    simp [B, sub_zero, max_eq_left hT_pos.le, smul_eq_mul, mul_comm, mul_assoc]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_norm
  have hterm_val : ∀ n : ℤ, (∫ u in Ioc (0 : ℝ) T, term n u) =
      (1 - Complex.exp (-s * (T : ℂ))) * (fourierCoeff hf_per.lift n / (s - sn n)) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le hT_pos.le]
    have hfun : (fun u : ℝ ↦ term n u) =
        fun u : ℝ ↦ fourierCoeff hf_per.lift n * Complex.exp (-(s - sn n) * (u : ℂ)) := by
      ext u; dsimp [term]; rw [← Complex.exp_add]; congr 2; ring
    have hne : -(s - sn n) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr (hs n))
    have hexp_sn : Complex.exp (sn n * (T : ℂ)) = 1 := by
      rw [show sn n * (T : ℂ) = (n : ℤ) * (2 * Real.pi * Complex.I) by
        dsimp [sn]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne'],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_complex hne,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show -(s - sn n) * (T : ℂ) = -s * (T : ℂ) + sn n * (T : ℂ) by ring,
      Complex.exp_add, hexp_sn, mul_one]
    field_simp [sub_ne_zero.mpr (hs n)]
    ring
  have hd_ne : 1 - Complex.exp (-s * (T : ℂ)) ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := (exp_neg_mul_period_eq_one_iff hT_pos s).mp (sub_eq_zero.mp h0).symm
    exact hs n hn
  rw [periodicLaplace_apply, hper_int, ← hswap]
  simp_rw [hterm_val, tsum_mul_left, mul_div_cancel_left₀ _ hd_ne, infinitePolesSeries_apply]
  rw [← Equiv.tsum_eq Equiv.intEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  rw [polePrincipalPart_apply]
  simp [p, r, a, sn, Finset.Icc_self]

/-- **Infinite-pole primitive transition formula for periodic functions** (`ex:periodic`,
L723–728): when $\sum_{n \in \mathbb{Z}} \|\widehat{f}(n)\| < \infty$, the residue transition
series converges pointwise and uniformly on compact subsets of $\mathbb{R}$ to
$\int_0^t (f_r(u) - f_l(u))\,du$. -/
theorem thm_infinitepoles_periodic_primitive {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hsum : Summable fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖) :
    let p : ℕ → ℝ := fun k ↦ 2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T
    (∀ t : ℝ, HasSum (fun k : ℕ ↦ TauCeti.Contour.residue
        (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * periodicLaplace f T s / s)
        ((p k : ℂ) * Complex.I))
        (absContPrimitive (periodicRightFn f) t - absContPrimitive (periodicLeftFn f) t)) ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun N : ℕ ↦ fun t : ℝ ↦
        ∑ k ∈ Finset.range N, TauCeti.Contour.residue
          (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * periodicLaplace f T s / s)
          ((p k : ℂ) * Complex.I))
        (fun t : ℝ ↦
          absContPrimitive (periodicRightFn f) t - absContPrimitive (periodicLeftFn f) t)
        atTop K := by
  intro p
  let r : ℕ → ℕ := fun _ ↦ 1
  let a : ℕ → ℕ → ℂ := fun k _ ↦ fourierCoeff hf_per.lift (Equiv.intEquivNat.symm k)
  let F' : ℂ → ℂ := infinitePolesSeries p r a
  have hT_pos := hT.out
  have hp_inj : Function.Injective p := fun j k hjk ↦ by
    apply Equiv.intEquivNat.symm.injective
    dsimp only [p] at hjk
    field_simp [hT_pos.ne'] at hjk
    exact_mod_cast hjk
  have hp_disc : ∀ R : ℝ, {k : ℕ | |p k| ≤ R}.Finite := fun R ↦ by
    let M : ℤ := Int.ceil (R * T / (2 * Real.pi))
    have hsub : {k : ℕ | |p k| ≤ R} ⊆ Equiv.intEquivNat.symm ⁻¹' Icc (-M) M := by
      intro k hk
      simp only [mem_ofPred_eq, mem_preimage, mem_Icc, p] at hk ⊢
      have habs : |(Equiv.intEquivNat.symm k : ℝ)| ≤ R * T / (2 * Real.pi) := by
        rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hT_pos] at hk
        rw [le_div_iff₀ Real.two_pi_pos, mul_comm _ (2 * Real.pi)]
        exact (div_le_iff₀ hT_pos).mp hk
      have hM : R * T / (2 * Real.pi) ≤ (M : ℝ) := Int.le_ceil _
      have hle := abs_le.mp (habs.trans hM)
      exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    exact ((Set.finite_Icc (-M) M).preimage Equiv.intEquivNat.symm.injective.injOn).subset hsub
  have hconv : ∀ ε : ℝ, 0 < ε →
      Summable fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (r k), ‖a k j‖ / ε ^ j := fun ε _ ↦ by
    simp only [r, Finset.Icc_self, Finset.sum_singleton, pow_one, a]
    exact (hsum.comp_injective Equiv.intEquivNat.symm.injective).div_const ε
  have hEq_of_re_ne : ∀ s : ℂ, s.re ≠ 0 → periodicLaplace f T s = F' s := fun s hs ↦
    periodicLaplace_eq_infinitePolesSeries_of_ne hf_per hf_bdd hf_meas hsum fun n hn ↦ by
      have hre : s.re = 0 := by rw [hn]; simp
      exact hs hre
  have hLP_orig := isAbsContLaplacePair_periodicLaplace hT_pos hf_per hf_bdd hf_meas
  have hLP' : IsLaplacePair F' (absContPrimitive (periodicLeftFn f))
      (absContPrimitive (periodicRightFn f)) (-1 : EReal) 0 (1 : EReal) := by
    have hAC' : IsAbsContLaplacePair F' (periodicLeftFn f) (periodicRightFn f)
        (-1 : EReal) 0 (1 : EReal) :=
      { hac := EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 0)
        hcb := EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 1)
        meromorphicOn := fun s _ ↦ infinitePolesSeries_meromorphicOn hp_disc hconv s (mem_univ s)
        locInt_left := hLP_orig.locInt_left
        locInt_right := hLP_orig.locInt_right
        rep_left := fun s hs ↦ by
          have hs_mem : s ∈ verticalStrip ⊥ (0 : EReal) :=
            (mem_verticalStrip_iff _ _ _).2
              ⟨EReal.bot_lt_coe _, ((mem_verticalStrip_iff _ _ _).1 hs).2⟩
          have hs_ne : s.re ≠ 0 :=
            (EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs_mem).2).ne
          rw [← hEq_of_re_ne s hs_ne]
          exact hLP_orig.rep_left s hs_mem
        rep_right := fun s hs ↦ by
          have hs_mem : s ∈ verticalStrip (0 : EReal) ⊤ :=
            (mem_verticalStrip_iff _ _ _).2
              ⟨((mem_verticalStrip_iff _ _ _).1 hs).1, EReal.coe_lt_top _⟩
          have hs_ne : s.re ≠ 0 :=
            (EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs_mem).1).ne'
          rw [← hEq_of_re_ne s hs_ne]
          exact hLP_orig.rep_right s hs_mem }
    exact hAC'.toIsLaplacePair
  have hH_zero : (fun s : ℂ ↦ F' s - infinitePolesSeries p r a s) = fun _ ↦ 0 := by
    ext s; simp [F']
  have hH_diff : DifferentiableOn ℂ (fun s : ℂ ↦ F' s - infinitePolesSeries p r a s)
      (verticalStrip (-1 : EReal) (1 : EReal)) := by
    rw [hH_zero]; exact differentiableOn_const 0
  have hH_PL : SatisfiesPLCondition (fun s : ℂ ↦ F' s - infinitePolesSeries p r a s) (-1) 1 := by
    rw [hH_zero]
    exact
      { hab := by norm_num
        meromorphicOn := fun s _ ↦
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) s).meromorphicAt
        continuousOn_boundary := fun _ _ ↦ continuousWithinAt_const
        exists_bound := ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 1 / 2, by norm_num,
          by rw [show |(1 : ℝ) - (-1)| = 2 by norm_num]; linarith [Real.two_le_pi],
          fun _ _ _ _ ↦ by simp only [norm_zero, one_mul]; positivity⟩ }
  have hthm := thm_infinitepoles (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    hLP' hp_inj hp_disc hconv hH_diff hH_PL
  have hres_congr : ∀ (k : ℕ) (t : ℝ),
      TauCeti.Contour.residue
          (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F' s / s) ((p k : ℂ) * Complex.I) =
        TauCeti.Contour.residue
          (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * periodicLaplace f T s / s)
          ((p k : ℂ) * Complex.I) := fun k t ↦ by
    refine TauCeti.Contour.residue_congr_nhdsNE ?_
    have hr : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT_pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ((p k : ℂ) * Complex.I) hr),
      self_mem_nhdsWithin] with s hs hs_ne
    have hneq : ∀ n : ℤ, s ≠ ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I := by
      intro n hn
      rcases eq_or_ne n (Equiv.intEquivNat.symm k) with rfl | hmn
      · exact hs_ne hn
      · have hdist : 2 * Real.pi / T ≤ dist s ((p k : ℂ) * Complex.I) := by
          have him : |s.im - p k| =
              (2 * Real.pi / T) * |(n : ℝ) - (Equiv.intEquivNat.symm k : ℝ)| := by
            rw [hn]
            simp only [p, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
              Complex.I_im, mul_zero, mul_one, add_zero]
            rw [show 2 * Real.pi * (n : ℝ) / T -
                2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T =
              (2 * Real.pi / T) * ((n : ℝ) - (Equiv.intEquivNat.symm k : ℝ)) by ring,
              abs_mul, abs_of_pos hr]
          have h1 : (1 : ℝ) ≤ |(n : ℝ) - (Equiv.intEquivNat.symm k : ℝ)| := by
            rw [← Int.cast_sub, ← Int.cast_abs]
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
          have him_le : |s.im - p k| ≤ dist s ((p k : ℂ) * Complex.I) := by
            rw [dist_eq_norm]
            simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - (p k : ℂ) * Complex.I)
          calc 2 * Real.pi / T = (2 * Real.pi / T) * 1 := (mul_one _).symm
            _ ≤ (2 * Real.pi / T) * |(n : ℝ) - (Equiv.intEquivNat.symm k : ℝ)| :=
              mul_le_mul_of_nonneg_left h1 hr.le
            _ = |s.im - p k| := him.symm
            _ ≤ dist s ((p k : ℂ) * Complex.I) := him_le
        exact not_lt_of_ge hdist (Metric.mem_ball.mp hs)
    rw [periodicLaplace_eq_infinitePolesSeries_of_ne hf_per hf_bdd hf_meas hsum hneq]
  refine ⟨fun t ↦ ?_, fun K hK ↦ ?_⟩
  · simpa only [hres_congr] using hthm.1 t
  · simpa only [hres_congr] using hthm.2 K hK

/-- **Uniform Fourier transition convergence for continuous periodic functions** (`ex:periodic`,
L723–728): when $f$ is continuous and $\sum_{n \in \mathbb{Z}} \|\widehat{f}(n)\| < \infty$, the
residue exponential partial sums converge uniformly on $\mathbb{R}$ to $f_r - f_l = f$. -/
theorem tendstoUniformly_periodic_fourierTransition_of_continuous {T : ℝ} [hT : Fact (0 < T)]
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hsum : Summable fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖) :
    TendstoUniformly (fun N : ℕ ↦ fun t : ℝ ↦
      ∑ k ∈ Finset.range N,
        TauCeti.Contour.residue (periodicLaplace f T)
          ((2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T : ℝ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T : ℝ) : ℂ) *
            Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ periodicRightFn f t - periodicLeftFn f t) atTop := by
  have hT_pos := hT.out
  have hlift_cont : Continuous hf_per.lift := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff]
    simpa [Function.comp_def, Function.Periodic.lift_coe] using hf_cont
  let fc : C(AddCircle T, ℂ) := ⟨hf_per.lift, hlift_cont⟩
  have hfc_sum : Summable (fourierCoeff fc) := by
    change Summable (fourierCoeff hf_per.lift)
    exact Summable.of_norm hsum
  have hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C := by
    obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hlift_cont.norm.continuousOn
    refine ⟨‖hf_per.lift x₀‖, fun t ↦ ?_⟩
    rw [← Function.Periodic.lift_coe hf_per t]
    exact hx₀ (mem_univ _)
  have hmeas : AEStronglyMeasurable f volume := hf_cont.aestronglyMeasurable
  let term : ℕ → ℝ → ℂ := fun k t ↦
    TauCeti.Contour.residue (periodicLaplace f T)
      (((2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T : ℝ) : ℂ) *
        Complex.I * (t : ℂ))
  have hterm_eq : ∀ k t, term k t =
      fourierCoeff fc (Equiv.intEquivNat.symm k) •
        fourier (Equiv.intEquivNat.symm k) (t : AddCircle T) := fun k t ↦ by
    dsimp only [term, fc]
    rw [residue_periodicLaplace_eq_fourierCoeff hf_per hbdd hmeas, smul_eq_mul, fourier_coe_apply]
    congr 2; push_cast; ring
  have hpoint : ∀ t : ℝ, (∑' k : ℕ, term k t) = periodicRightFn f t - periodicLeftFn f t := by
    intro t
    have hhas : HasSum (fun n : ℤ ↦ fourierCoeff fc n • fourier n (t : AddCircle T))
        (fc (t : AddCircle T)) :=
      has_pointwise_sum_fourier_series_of_summable hfc_sum (t : AddCircle T)
    have hhas' : HasSum (fun k : ℕ ↦ term k t) (fc (t : AddCircle T)) :=
      ((Equiv.hasSum_iff Equiv.intEquivNat.symm).mpr hhas).congr_fun fun k ↦
        hterm_eq k t
    rw [hhas'.tsum_eq]
    change hf_per.lift (t : AddCircle T) = periodicRightFn f t - periodicLeftFn f t
    rw [Function.Periodic.lift_coe, periodicRightFn_sub_periodicLeftFn]
  have hnorm_sum : Summable fun k : ℕ ↦ ‖fourierCoeff hf_per.lift (Equiv.intEquivNat.symm k)‖ :=
    hsum.comp_injective Equiv.intEquivNat.symm.injective
  have hbound : ∀ k : ℕ, ∀ t : ℝ, ‖term k t‖ ≤
      ‖fourierCoeff hf_per.lift (Equiv.intEquivNat.symm k)‖ := fun k t ↦ by
    rw [hterm_eq k t, norm_smul, fourier_apply, Circle.norm_coe, mul_one]; rfl
  simpa only [funext hpoint] using tendstoUniformly_tsum_nat hnorm_sum hbound

/-- **Almost-everywhere Fourier transition formula** (`ex:periodic`, L723–728): for any bounded
measurable $T$-periodic function with $\sum_{n \in \mathbb{Z}} \|\widehat{f}(n)\| < \infty$, the
residue exponential series converges to $f_r(t) - f_l(t) = f(t)$ almost everywhere on $\mathbb{R}$.
-/
theorem periodic_ae_eq_residue_tsum_of_summable {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hsum : Summable fun n : ℤ ↦ ‖fourierCoeff hf_per.lift n‖) :
    (fun t : ℝ ↦ periodicRightFn f t - periodicLeftFn f t) =ᵐ[volume] fun t : ℝ ↦
      ∑' k : ℕ,
        TauCeti.Contour.residue (periodicLaplace f T)
          (((2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (Equiv.intEquivNat.symm k : ℝ) / T : ℝ) : ℂ) *
            Complex.I * (t : ℂ)) := by
  filter_upwards [periodic_ae_eq_tsum_of_summable hf_per hf_bdd hf_meas hsum] with t ht
  rw [periodicRightFn_sub_periodicLeftFn, ht, ← Equiv.tsum_eq Equiv.intEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  rw [residue_periodicLaplace_eq_fourierCoeff hf_per hf_bdd hf_meas]

/-! ### 3. Counterexample: $f(t) = \mathrm{sgn}(\sin t)$ (L730–743) -/

/-- The $2\pi$-periodic square wave $f(t) = \mathrm{sgn}(\sin t)$ (`ex:periodic`, L736). -/
def sgnSin (t : ℝ) : ℂ :=
  ((Real.sign (Real.sin t) : ℝ) : ℂ)

/-- Function-level unfolding of `sgnSin`. -/
theorem sgnSin_def : sgnSin = fun t : ℝ ↦ ((Real.sign (Real.sin t) : ℝ) : ℂ) := by
  unfold sgnSin; rfl

/-- Pointwise evaluation of `sgnSin`. -/
@[simp, grind =]
theorem sgnSin_apply (t : ℝ) : sgnSin t = ((Real.sign (Real.sin t) : ℝ) : ℂ) := by
  unfold sgnSin; rfl

/-- Half-period antisymmetry $\mathrm{sgn}(\sin(t + \pi)) = -\mathrm{sgn}(\sin t)$. -/
theorem sgnSin_add_pi (t : ℝ) : sgnSin (t + Real.pi) = -sgnSin t := by
  rw [sgnSin_apply, sgnSin_apply, Real.sin_add_pi, Real.sign_neg, Complex.ofReal_neg]

/-- $2\pi$-periodicity of `sgnSin`. -/
theorem periodic_sgnSin : Function.Periodic sgnSin (2 * Real.pi) := fun t ↦ by
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring, sgnSin_add_pi, sgnSin_add_pi,
    neg_neg]

private lemma norm_sgnSin_le_one (t : ℝ) : ‖sgnSin t‖ ≤ 1 := by
  rw [sgnSin_apply, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_trichotomy (Real.sin t) 0 with h | h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [h, Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

private lemma aestronglyMeasurable_sgnSin : AEStronglyMeasurable sgnSin volume := by
  have hm : Measurable fun t : ℝ ↦ Real.sign (Real.sin t) := by
    have hs : Measurable Real.sin := Real.continuous_sin.measurable
    have hsign : Measurable Real.sign := by
      have heq : Real.sign =
          fun x : ℝ ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
        ext x
        rcases lt_trichotomy x 0 with hx | hx | hx
        · simp [hx, not_lt.mpr hx.le, Real.sign_of_neg hx]
        · simp [hx, Real.sign_zero]
        · simp [hx, Real.sign_of_pos hx]
      rw [heq]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact hsign.comp hs
  exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable

private lemma periodicPeriodLaplace_sgnSin_zero :
    periodicPeriodLaplace sgnSin (2 * Real.pi) 0 = 0 := by
  rw [periodicPeriodLaplace_apply]
  have hloc : LocallyIntegrable (fun u : ℝ ↦ Complex.exp (-0 * (u : ℂ)) * sgnSin u) volume := by
    have heq : (fun u : ℝ ↦ Complex.exp (-0 * (u : ℂ)) * sgnSin u) = sgnSin := by
      ext u; simp
    rw [heq]
    exact locallyIntegrable_of_bounded ⟨1, norm_sgnSin_le_one⟩ aestronglyMeasurable_sgnSin
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable (a := 0) (b := Real.pi))
    ((hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (a := Real.pi) (b := 2 * Real.pi))
  have h2 : (∫ u in Real.pi..(2 * Real.pi), Complex.exp (-0 * (u : ℂ)) * sgnSin u) =
      -(∫ u in (0 : ℝ)..Real.pi, Complex.exp (-0 * (u : ℂ)) * sgnSin u) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Complex.exp (-0 * (u : ℂ)) * sgnSin u) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at hcomp
    rw [← hcomp]
    have hcongr : (fun u : ℝ ↦ Complex.exp (-0 * ((u + Real.pi : ℝ) : ℂ)) *
        sgnSin (u + Real.pi)) =
        fun u : ℝ ↦ -(Complex.exp (-0 * (u : ℂ)) * sgnSin u) := by
      ext u; rw [sgnSin_add_pi]; ring
    rw [hcongr, intervalIntegral.integral_neg]
  rw [← hsplit, h2, add_neg_cancel]

private lemma periodicPeriodLaplace_sgnSin_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    periodicPeriodLaplace sgnSin (2 * Real.pi) s =
      (1 - Complex.exp (-s * (Real.pi : ℂ))) ^ 2 / s := by
  have hloc : LocallyIntegrable (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * sgnSin u) volume :=
    (locallyIntegrable_of_bounded ⟨1, norm_sgnSin_le_one⟩
      aestronglyMeasurable_sgnSin).continuous_mul
      (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable (a := 0) (b := Real.pi))
    ((hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (a := Real.pi) (b := 2 * Real.pi))
  have h1 : (∫ u in (0 : ℝ)..Real.pi, Complex.exp (-s * (u : ℂ)) * sgnSin u) =
      (1 - Complex.exp (-s * (Real.pi : ℂ))) / s := by
    have hcongr : (∫ u in (0 : ℝ)..Real.pi, Complex.exp (-s * (u : ℂ)) * sgnSin u) =
        ∫ u in (0 : ℝ)..Real.pi, Complex.exp (-s * (u : ℂ)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun u hu ↦ ?_
      rw [sgnSin_apply, Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2),
        Complex.ofReal_one, mul_one]
    rw [hcongr, integral_exp_mul_complex (neg_ne_zero.mpr hs)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hs]; ring
  have h2 : (∫ u in Real.pi..(2 * Real.pi), Complex.exp (-s * (u : ℂ)) * sgnSin u) =
      -Complex.exp (-s * (Real.pi : ℂ)) * ((1 - Complex.exp (-s * (Real.pi : ℂ))) / s) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * sgnSin u) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at hcomp
    rw [← hcomp]
    have hcongr : (fun v : ℝ ↦ Complex.exp (-s * ((v + Real.pi : ℝ) : ℂ)) *
        sgnSin (v + Real.pi)) =
        fun v : ℝ ↦ (-Complex.exp (-s * (Real.pi : ℂ))) *
          (Complex.exp (-s * (v : ℂ)) * sgnSin v) := by
      ext v
      rw [sgnSin_add_pi, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, h1]
  rw [periodicPeriodLaplace_apply, ← hsplit, h1, h2]
  ring

/-- Closed-form Laplace transform (`ex:periodic`, L732): for $s \ne 0$ with
$1 + e^{-s \pi} \ne 0$,
`periodicLaplace sgnSin (2 * π) s = (1 - exp (-s * π)) / (s * (1 + exp (-s * π)))`. -/
theorem periodicLaplace_sgnSin {s : ℂ} (hs : s ≠ 0)
    (hden : 1 + Complex.exp (-s * (Real.pi : ℂ)) ≠ 0) :
    periodicLaplace sgnSin (2 * Real.pi) s =
      (1 - Complex.exp (-s * (Real.pi : ℂ))) /
        (s * (1 + Complex.exp (-s * (Real.pi : ℂ)))) := by
  rw [periodicLaplace_apply, periodicPeriodLaplace_sgnSin_of_ne_zero hs]
  have hden2 : 1 - Complex.exp (-s * ((2 * Real.pi : ℝ) : ℂ)) =
      (1 - Complex.exp (-s * (Real.pi : ℂ))) * (1 + Complex.exp (-s * (Real.pi : ℂ))) := by
    rw [show -s * ((2 * Real.pi : ℝ) : ℂ) = (-s * (Real.pi : ℂ)) + (-s * (Real.pi : ℂ)) by
      push_cast; ring, Complex.exp_add]
    ring
  rw [hden2]
  rw [neg_mul] at hden ⊢
  by_cases h1 : 1 - Complex.exp (-(s * (Real.pi : ℂ))) = 0
  · rw [h1]; simp
  · field_simp [hs, hden, h1]

/-- Vanishing of the even Fourier coefficients of `sgnSin`. -/
theorem fourierCoeff_sgnSin_even (k : ℤ) :
    @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
      periodic_sgnSin.lift (2 * k) = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [fourierCoeff_periodicLift_eq periodic_sgnSin (2 * k)]
  have harg : ((2 * Real.pi * ((2 * k : ℤ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      ((2 * k : ℤ) : ℂ) * Complex.I := by
    congr 1; exact_mod_cast (mul_div_cancel_left₀ _ Real.two_pi_pos.ne')
  rw [harg]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show ((2 * (0 : ℤ) : ℤ) : ℂ) * Complex.I = 0 by simp,
      periodicPeriodLaplace_sgnSin_zero, mul_zero]
  · have hs : ((2 * k : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
    rw [periodicPeriodLaplace_sgnSin_of_ne_zero hs]
    have hexp : Complex.exp (-(((2 * k : ℤ) : ℂ) * Complex.I) * (Real.pi : ℂ)) = 1 := by
      rw [show -(((2 * k : ℤ) : ℂ) * Complex.I) * (Real.pi : ℂ) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, sub_self, zero_pow two_ne_zero, zero_div, mul_zero]

/-- Exact odd-harmonic Fourier coefficients of `sgnSin` (`ex:periodic`, L740–742):
$\widehat{f}(2k + 1) = \frac{2}{i \pi (2k + 1)}$. -/
theorem fourierCoeff_sgnSin_odd (k : ℤ) :
    @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
      periodic_sgnSin.lift (2 * k + 1) =
      2 / (Complex.I * (Real.pi : ℂ) * (2 * (k : ℂ) + 1)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [fourierCoeff_periodicLift_eq periodic_sgnSin (2 * k + 1)]
  have harg : ((2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      ((2 * k + 1 : ℤ) : ℂ) * Complex.I := by
    congr 1; exact_mod_cast (mul_div_cancel_left₀ _ Real.two_pi_pos.ne')
  have hs : ((2 * k + 1 : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  rw [harg, periodicPeriodLaplace_sgnSin_of_ne_zero hs]
  have hexp : Complex.exp (-(((2 * k + 1 : ℤ) : ℂ) * Complex.I) * (Real.pi : ℂ)) = -1 := by
    rw [show -(((2 * k + 1 : ℤ) : ℂ) * Complex.I) * (Real.pi : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) by
      push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp]
  have hden1 : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hden2 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  push_cast
  field_simp [hden1, hden2, Complex.I_ne_zero]
  norm_num

/-- The Fourier coefficients of `sgnSin` are not absolutely summable (`ex:periodic`, L743). -/
theorem not_summable_norm_fourierCoeff_sgnSin :
    ¬ Summable (fun n : ℤ ↦
      ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
        periodic_sgnSin.lift n‖) := by
  intro hsum
  have hodd : Summable (fun k : ℕ ↦
      ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
        periodic_sgnSin.lift (2 * (k : ℤ) + 1)‖) :=
    hsum.comp_injective fun j k hjk ↦ by exact_mod_cast (by omega : (j : ℤ) = (k : ℤ))
  have hval : ∀ k : ℕ, ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
      periodic_sgnSin.lift (2 * (k : ℤ) + 1)‖ = 2 / (Real.pi * (2 * (k : ℝ) + 1)) := fun k ↦ by
    rw [fourierCoeff_sgnSin_odd (k : ℤ), norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show (2 * ((k : ℤ) : ℂ) + 1 : ℂ) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hval] at hodd
  have hcomp : Summable (fun k : ℕ ↦ Real.pi⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹) := by
    refine hodd.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk1 : (0 : ℝ) < (2 * (k : ℝ) + 1) / 2 := by positivity
    have hle : (2 * (k : ℝ) + 1) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    calc Real.pi⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹
        ≤ Real.pi⁻¹ * (((2 * (k : ℝ) + 1) / 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hk1 hle) (by positivity)
      _ = 2 / (Real.pi * (2 * (k : ℝ) + 1)) := by
          field_simp [Real.pi_ne_zero, hk_ne]
  have hinv : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
    simpa [inv_mul_cancel_left₀ (inv_ne_zero Real.pi_ne_zero)] using hcomp.mul_left Real.pi
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- The Cesàro–Fejér means of `sgnSin` converge to `periodic_sgnSin.lift` in
$L^1(\mathrm{AddCircle}\ (2\pi))$ (`ex:periodic`, L743). -/
theorem tendsto_eLpNorm_circleCesaroMean_sgnSin :
    Tendsto (fun N : ℕ ↦ eLpNorm
      (@AddCircle.circleCesaroMean (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ N periodic_sgnSin.lift -
        periodic_sgnSin.lift)
      1 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) atTop (𝓝 0) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact AddCircle.tendsto_eLpNorm_circleCesaroMean_sub le_rfl ENNReal.one_ne_top
    (memLp_periodicLift periodic_sgnSin ⟨1, norm_sgnSin_le_one⟩ aestronglyMeasurable_sgnSin 1)

/-! ### 4. General $L^1$ Cesàro Convergence of the Periodic Transition Formula (L743) -/

/-- **General $L^1$ Cesàro–Fejér convergence for bounded periodic functions** (`ex:periodic`,
L743): for any bounded measurable $T$-periodic $f$, the Cesàro–Fejér means converge to
`hf_per.lift` in $L^1(\mathrm{AddCircle}\ T)$. -/
theorem tendsto_eLpNorm_circleCesaroMean_periodic {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) :
    Tendsto (fun N : ℕ ↦
      eLpNorm (AddCircle.circleCesaroMean N hf_per.lift - hf_per.lift) 1 AddCircle.haarAddCircle)
      atTop (𝓝 0) :=
  AddCircle.tendsto_eLpNorm_circleCesaroMean_sub le_rfl ENNReal.one_ne_top
    (memLp_periodicLift hf_per hf_bdd hf_meas 1)

/-- The symmetric Fourier partial sum `AddCircle.circlePartialSum N hf_per.lift (t : AddCircle T)`
equals the residue exponential transition sum over `Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1)`. -/
theorem circlePartialSum_periodicLift_eq_residue_sum {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) (N : ℕ) (t : ℝ) :
    AddCircle.circlePartialSum N hf_per.lift (t : AddCircle T) =
      ∑ k ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1),
        TauCeti.Contour.residue (periodicLaplace f T)
          (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
  rw [AddCircle.circlePartialSum_apply,
    show Finset.Icc (-(N : ℤ)) (N : ℤ) = Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_comm, residue_periodicLaplace_eq_fourierCoeff hf_per hf_bdd hf_meas k,
    fourier_coe_apply]
  congr 2; push_cast; ring

/-- The symmetric residue exponential partial sum
$\sum_{k = -N}^{N} \mathrm{Res}_{s = s_k}(F) e^{2\pi i k t / T}$. -/
def periodicResiduePartialSum (f : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1),
    TauCeti.Contour.residue (periodicLaplace f T)
      (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * (t : ℂ))

/-- Function-level unfolding of `periodicResiduePartialSum`. -/
theorem periodicResiduePartialSum_def (f : ℝ → ℂ) (T : ℝ) (N : ℕ) :
    periodicResiduePartialSum f T N = fun t : ℝ ↦
      ∑ k ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1),
        TauCeti.Contour.residue (periodicLaplace f T)
          (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
  unfold periodicResiduePartialSum; rfl

/-- Pointwise evaluation of `periodicResiduePartialSum`. -/
@[simp, grind =]
theorem periodicResiduePartialSum_apply (f : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) :
    periodicResiduePartialSum f T N t =
      ∑ k ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1),
        TauCeti.Contour.residue (periodicLaplace f T)
          (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
  unfold periodicResiduePartialSum; rfl

/-- The $N$-th Cesàro–Fejér average of the residue exponential transition sums. -/
def periodicResidueCesaroMean (f : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.range N, periodicResiduePartialSum f T m t

/-- Function-level unfolding of `periodicResidueCesaroMean`. -/
theorem periodicResidueCesaroMean_def (f : ℝ → ℂ) (T : ℝ) (N : ℕ) :
    periodicResidueCesaroMean f T N = fun t : ℝ ↦
      ((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.range N, periodicResiduePartialSum f T m t := by
  unfold periodicResidueCesaroMean; rfl

/-- Pointwise evaluation of `periodicResidueCesaroMean`. -/
@[simp, grind =]
theorem periodicResidueCesaroMean_apply (f : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) :
    periodicResidueCesaroMean f T N t =
      ((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.range N, periodicResiduePartialSum f T m t := by
  unfold periodicResidueCesaroMean; rfl

/-- $T$-periodicity of `periodicResiduePartialSum f T N`. -/
theorem periodic_periodicResiduePartialSum (f : ℝ → ℂ) {T : ℝ} (hT : T ≠ 0) (N : ℕ) :
    Function.Periodic (periodicResiduePartialSum f T N) T := fun t ↦ by
  simp only [periodicResiduePartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [show (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * ((t + T : ℝ) : ℂ)) =
      (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * (t : ℂ)) +
        (k : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- $T$-periodicity of `periodicResidueCesaroMean f T N`. -/
theorem periodic_periodicResidueCesaroMean (f : ℝ → ℂ) {T : ℝ} (hT : T ≠ 0) (N : ℕ) :
    Function.Periodic (periodicResidueCesaroMean f T N) T := fun t ↦ by
  simp only [periodicResidueCesaroMean_apply]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ periodic_periodicResiduePartialSum f hT m t

/-- **General $L^1$ Cesàro convergence of the periodic residue transition formula** (`ex:periodic`,
L743): for every bounded measurable $T$-periodic $f$, the lifted Cesàro–Fejér averages of the
residue exponential sums converge in $L^1(\mathrm{AddCircle}\ T)$ to the lifted transition
difference `periodicRightFn f - periodicLeftFn f`. -/
theorem tendsto_eLpNorm_periodicResidueCesaroMean_sub_transition {T : ℝ} [hT : Fact (0 < T)]
    {f : ℝ → ℂ} (hf_per : Function.Periodic f T) (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) :
    have hf_diff_per :
        Function.Periodic (fun t : ℝ ↦ periodicRightFn f t - periodicLeftFn f t) T :=
      fun t ↦ by simp only [periodicRightFn_sub_periodicLeftFn]; exact hf_per t
    Tendsto (fun N : ℕ ↦ eLpNorm
      ((periodic_periodicResidueCesaroMean f hT.out.ne' N).lift - hf_diff_per.lift)
      1 AddCircle.haarAddCircle) atTop (𝓝 0) := by
  intro hf_diff_per
  have heq_diff : hf_diff_per.lift = hf_per.lift := by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change hf_diff_per.lift (t : AddCircle T) = hf_per.lift (t : AddCircle T)
    rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, periodicRightFn_sub_periodicLeftFn]
  have heq_mean : ∀ N : ℕ,
      (periodic_periodicResidueCesaroMean f hT.out.ne' N).lift =
        AddCircle.circleCesaroMean N hf_per.lift := fun N ↦ by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change (periodic_periodicResidueCesaroMean f hT.out.ne' N).lift (t : AddCircle T) =
      AddCircle.circleCesaroMean N hf_per.lift (t : AddCircle T)
    rw [Function.Periodic.lift_coe, periodicResidueCesaroMean_apply,
      AddCircle.circleCesaroMean_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact (circlePartialSum_periodicLift_eq_residue_sum hf_per hf_bdd hf_meas m t).symm
  simp_rw [heq_mean, heq_diff]
  exact tendsto_eLpNorm_circleCesaroMean_periodic hf_per hf_bdd hf_meas

end Papers.arxiv_2604_04162
