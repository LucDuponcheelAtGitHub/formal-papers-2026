/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.Defs
public import PaperLib.Analysis.ODE.ConstantDelay

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Disproof of Eventual Boundedness (`thm:eventual-boundedness`)

Formal disproof under standard Lean axioms of `\label{thm:eventual-boundedness}` in Carlo
Cattani's delayed generalized Lotka–Volterra paper (`arXiv:2606.20685`).

For the scalar ($n = 1$) delayed logistic system $\dot{x}(\tau) = x(\tau)(1 - x(\tau - \delta_0))$
with $\delta_0 = 2 p_0 e^{p_0}$ ($p_0 = 2\pi / (3\sqrt{3})$) and constant positive history
$\varphi \equiv 1/2$, Assumption `\label{ass:dissipativity}` holds with $b = m = (1)$, yet $x$
cannot stay below $1 + \varepsilon$ for small $\varepsilon > 0$. Assuming otherwise forces
$v := \log x \to 0$, produces slowly oscillating zeros $z_{k+1} > z_k + \delta_0$ with tail peak
$M_\ast = |v(z_m + \delta_0)| < \min(1/2, \sigma_0 / 256)$, and yields a contradiction via the
complex adjoint pairing against the unstable root $\lambda_0 = \sigma_0 + i \omega_0$ solving
$\lambda_0 + e^{-\lambda_0 \delta_0} = 0$.

## Main declarations

* `Papers.arxiv_2606_20685.not_eventual_boundedness_thm`
* `Papers.arxiv_2606_20685.not_thm_eventual_boundedness`

## References

* Carlo Cattani, *A Delayed Generalized Lotka–Volterra Model for Threshold Instability and
  Structural Recognition*, `arXiv:2606.20685`, Section 4.4 (`4_delayed.tex`),
  `\label{ass:dissipativity}` (L1190–1200) and `\label{thm:eventual-boundedness}` (L1202–1214).

## Formalization notes

* `\label{thm:eventual-boundedness}` (`4_delayed.tex:1202-1214`) is false as stated: diagonal
  dissipativity yields $\dot{x}_i \le x_i(b_i - m_i x_i(\tau - \delta_{ii}))$, which does not
  imply $\limsup_{\tau \to \infty} x_i(\tau) \le b_i / m_i$ when $\delta_{ii} > \pi / (2 b_i)$.
  See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`) and `PositivityEquilibria.lean`
  for the sharp bound $(b_i / m_i)\exp(b_i \delta_{ii}) + \varepsilon$.
-/

public section

namespace Papers.arxiv_2606_20685

open Filter Metric Set Topology

/-! ### 1. Concrete Delay, Characteristic Root, and Elementary Estimates -/

section CounterexampleParameters

private noncomputable def p₀ : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
private noncomputable def δ₀ : ℝ := 2 * p₀ * Real.exp p₀
private noncomputable def σ₀ : ℝ := (1 / 2 : ℝ) * Real.exp (-p₀)
private noncomputable def ω₀ : ℝ := (Real.sqrt 3 / 2) * Real.exp (-p₀)
private noncomputable def lam₀ : ℂ := (σ₀ : ℂ) + (ω₀ : ℂ) * Complex.I

private lemma one_lt_p₀ : 1 < p₀ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : 3 * Real.sqrt 3 < 6 := by nlinarith [Real.sqrt_nonneg 3]
  rw [p₀, one_lt_div (by positivity)]; linarith [Real.pi_gt_three]

private lemma p₀_lt_two : p₀ < 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : 4 < 3 * Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [p₀, div_lt_iff₀ (by positivity)]; linarith [Real.pi_lt_four]

private lemma five_lt_δ₀ : 5 < δ₀ := by
  have := Real.exp_one_gt_d9.trans (Real.exp_lt_exp.mpr one_lt_p₀)
  dsimp [δ₀]; nlinarith [one_lt_p₀]

private lemma δ₀_pos : 0 < δ₀ := by linarith [five_lt_δ₀]
private lemma σ₀_pos : 0 < σ₀ := by dsimp [σ₀]; positivity
private lemma ω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity

private lemma ω₀_lt_half : ω₀ < 1 / 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hexp : Real.exp (-p₀) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr one_lt_p₀))
  dsimp [ω₀]; nlinarith [Real.sqrt_nonneg 3, Real.exp_pos (-p₀)]

private lemma inv_eight_lt_exp_neg_p₀ : (1 / 8 : ℝ) < Real.exp (-p₀) := by
  have hexp1 := Real.exp_one_lt_d9
  have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hexp_p : Real.exp p₀ < 8 := by
    have hlt := Real.exp_lt_exp.mpr p₀_lt_two; rw [hexp2] at hlt; nlinarith [Real.exp_pos (1 : ℝ)]
  rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (Real.exp_pos p₀) hexp_p

private lemma σ₀_mul_δ₀ : σ₀ * δ₀ = p₀ := by
  have hexp : Real.exp (-p₀) * Real.exp p₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp [σ₀, δ₀]; linear_combination p₀ * hexp

private lemma ω₀_mul_δ₀ : ω₀ * δ₀ = 2 * Real.pi / 3 := by
  have hexp : Real.exp (-p₀) * Real.exp p₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  dsimp [ω₀, δ₀, p₀]
  calc (Real.sqrt 3 / 2 * Real.exp (-p₀)) * (2 * (2 * Real.pi / (3 * Real.sqrt 3)) * Real.exp p₀)
      = (Real.sqrt 3 / Real.sqrt 3) * (2 * Real.pi / 3) * (Real.exp (-p₀) * Real.exp p₀) := by
        ring
    _ = 2 * Real.pi / 3 := by rw [div_self hsqrt, hexp, one_mul, mul_one]

private lemma lam₀_charEq : lam₀ + Complex.exp (-lam₀ * (δ₀ : ℂ)) = 0 := by
  have harg : -lam₀ * (δ₀ : ℂ) =
      ((-p₀ : ℝ) : ℂ) + ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    dsimp [lam₀]; rw [neg_add, add_mul, neg_mul, neg_mul, ← Complex.ofReal_mul, σ₀_mul_δ₀,
      show ((ω₀ : ℂ) * Complex.I) * (δ₀ : ℂ) = ((ω₀ * δ₀ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ω₀_mul_δ₀]; push_cast; ring
  have hcos : Complex.cos ((-(2 * Real.pi / 3) : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; push_cast; ring
  have hsin : Complex.sin ((-(2 * Real.pi / 3) : ℝ) : ℂ) = ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, hcos, hsin]
  dsimp [lam₀, σ₀, ω₀]; apply Complex.ext <;> simp <;> ring

private lemma abs_one_sub_exp_le {y : ℝ} (hy : |y| ≤ 1) : |1 - Real.exp y| ≤ 2 * |y| := by
  rw [abs_sub_comm]; exact Real.abs_exp_sub_one_le hy

private lemma abs_one_add_sub_exp_le {y : ℝ} (hy : |y| ≤ 1) : |1 + y - Real.exp y| ≤ y ^ 2 := by
  rw [show 1 + y - Real.exp y = -(Real.exp y - 1 - y) by ring, abs_neg]
  exact Real.abs_exp_sub_one_sub_id_le hy

private lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hy0])
  rw [abs_of_nonneg hy0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hy0))] at h; linarith

private lemma one_sub_exp_ge_neg_half {y : ℝ} (hy0 : -1 / 2 ≤ y) (hy1 : y ≤ 0) :
    -y / 2 ≤ 1 - Real.exp y := by
  have hexp :=
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  have hquad : y + y ^ 2 ≤ y / 2 := by nlinarith
  linarith

private lemma mul_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hc : ∀ x ∈ Ioo a b, c ≤ f' x) : c * (b - a) ≤ f b - f a := by
  have hmono : MonotoneOn (fun x ↦ f x - c * x) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (hcont.sub (Continuous.continuousOn (by fun_prop)))
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact ((hd x hx).fun_sub ((hasDerivAt_id' x).const_mul c)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; linarith [hc x hx])
  linarith [hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]

private lemma sub_le_mul_sub_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hc : ∀ x ∈ Ioo a b, f' x ≤ c) : f b - f a ≤ c * (b - a) := by
  have h := mul_sub_le_of_hasDerivAt (-c) hab hcont.neg
    (fun x hx ↦ (hd x hx).fun_neg) (fun x hx ↦ by linarith [hc x hx])
  dsimp only [Pi.neg_apply] at h; linarith

private lemma abs_eq_of_sign_mul_nonneg {s x : ℝ} (hs : s = 1 ∨ s = -1) (h : 0 ≤ s * x) :
    |x| = s * x := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [← abs_of_nonneg h, abs_mul, hs_abs, one_mul]

end CounterexampleParameters

/-! ### 2. Scalar Delayed Logistic Solution, Positivity, and Log Transform -/

section DelayedLogisticModel

private noncomputable def r₁ : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def b₁ : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def m₁ : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
private noncomputable def δ₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ δ₀
private lemma isInteractionDelay_δ₁ : IsInteractionDelay δ₁ := fun _ _ ↦ δ₀_pos.le

private lemma maxDelay_δ₁ : maxDelay δ₁ = δ₀ := by
  rw [maxDelay_def, show Set.range (fun p : Fin 1 × Fin 1 ↦ δ₁ p.1 p.2) = {δ₀} by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff, δ₁]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(0, 0), hy.symm⟩⟩, csSup_singleton]

private noncomputable def φ₁ : HistorySpace δ₁ := ContinuousMap.const _ (fun _ ↦ 1 / 2)

private lemma φ₁_mem_posHistory : φ₁ ∈ PosHistory δ₁ := by
  rw [mem_posHistory_iff]; intro _ _; simp only [φ₁, ContinuousMap.const_apply]; norm_num

private lemma isDiagonallyDissipative_witness : IsDiagonallyDissipative r₁ A₁ δ₁ b₁ m₁ := by
  rw [isDiagonallyDissipative_iff]
  refine ⟨fun _ ↦ ⟨by norm_num [b₁], by norm_num [m₁]⟩, fun ϕ hϕ i ↦ ?_⟩
  rw [Fin.eq_zero i]; have := hϕ (-δ₀) 0
  simp only [r₁, A₁, δ₁, b₁, m₁, Matrix.of_apply, Fin.sum_univ_one]; linarith

private noncomputable def u₀ : ℝ → ℝ :=
  ODE.constantDelaySol δ₀ (fun _ u v ↦ u * (1 - v)) (fun _ ↦ 1 / 2)
private lemma hu₀_sol :
    ODE.IsGlobalConstantDelaySol δ₀ (fun _ u v ↦ u * (1 - v)) (fun _ ↦ 1 / 2) u₀ :=
  ODE.isGlobalConstantDelaySol_logistic δ₀_pos continuousOn_const
private lemma hu₀_ret :
    ODE.IsGlobalRetardedSol δ₀ (fun ϕ ↦ ϕ 0 * (1 - ϕ (-δ₀))) (fun _ ↦ 1 / 2) u₀ :=
  ODE.isGlobalRetardedSol_of_isGlobalConstantDelaySol δ₀_pos.le (by fun_prop) hu₀_sol
private noncomputable def x₀ : ℝ → Fin 1 → ℝ := fun t _ ↦ u₀ t

private lemma isGlobalDelayedLVSol_x₀ :
    IsGlobalDelayedLVSol r₁ A₁ δ₁ isInteractionDelay_δ₁ φ₁ x₀ := by
  rw [isGlobalDelayedLVSol_def, ODE.isGlobalRetardedSol_iff]
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [maxDelay_δ₁] at ht; ext i; simp only [x₀, extendHistory_const, φ₁, hu₀_sol.eqOn ht]
  · rw [maxDelay_δ₁]; exact continuousOn_pi.mpr fun _ ↦ hu₀_sol.continuousOn
  · rw [hasDerivWithinAt_pi]; intro i; rw [Fin.eq_zero i]
    have hL : (fun ϕ : ℝ → ℝ ↦ ϕ 0 * (1 - ϕ (-δ₀))) (ODE.historySegment u₀ t) =
        delayedLVField r₁ A₁ δ₁ (ODE.historySegment x₀ t) 0 := by
      simp only [ODE.historySegment_apply, add_zero, ← sub_eq_add_neg,
        delayedLVField_apply, r₁, A₁, δ₁, Matrix.of_apply, Fin.sum_univ_one, x₀]; ring
    simpa only [x₀, hL] using hu₀_ret.hasDerivWithinAt t ht

private lemma u₀_pos : ∀ t ≥ -δ₀, 0 < u₀ t := by
  intro t ht; by_cases ht0 : t ≤ 0
  · rw [hu₀_sol.eqOn ⟨ht, ht0⟩]; norm_num
  · let g : ℝ → ℝ := fun s ↦ 1 - u₀ (s - δ₀)
    have hg_cont : ContinuousOn g (Ici 0) := continuousOn_const.sub
      (hu₀_sol.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith)
    have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u₀ (g s • u₀ s) (Ici 0) s := fun s hs ↦ by
      have heq : g s • u₀ s = (fun ϕ ↦ ϕ 0 * (1 - ϕ (-δ₀))) (ODE.historySegment u₀ s) := by
        simp only [g, ODE.historySegment_apply, add_zero, ← sub_eq_add_neg, smul_eq_mul]; ring
      rw [heq]; exact hu₀_ret.hasDerivWithinAt s hs
    have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      hg_cont hderiv (mem_Ici.mpr le_rfl) (mem_Ici.mpr (not_le.mp ht0).le)
    rw [heq, smul_eq_mul, hu₀_sol.apply_zero δ₀_pos.le]
    exact mul_pos (Real.exp_pos _) (by norm_num)

private noncomputable def v₀ (t : ℝ) : ℝ := Real.log (u₀ t)
private lemma v₀_of_mem {t : ℝ} (ht : t ∈ Icc (-δ₀) 0) : v₀ t = Real.log (1 / 2) := by
  simp only [v₀, hu₀_sol.eqOn ht]
private lemma continuousOn_v₀ : ContinuousOn v₀ (Ici (-δ₀)) :=
  hu₀_sol.continuousOn.log fun t ht ↦ (u₀_pos t ht).ne'
private lemma continuousOn_v₀_Icc {a b : ℝ} (ha : -δ₀ ≤ a) : ContinuousOn v₀ (Icc a b) :=
  continuousOn_v₀.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))

private lemma hasDerivAt_v₀ {t : ℝ} (ht : 0 < t) :
    HasDerivAt v₀ (1 - Real.exp (v₀ (t - δ₀))) t := by
  have hu_pos := u₀_pos t (by linarith [δ₀_pos])
  have hsimp : (u₀ t * (1 - u₀ (t - δ₀))) / u₀ t = 1 - Real.exp (v₀ (t - δ₀)) := by
    rw [mul_div_cancel_left₀ _ hu_pos.ne', v₀, Real.exp_log (u₀_pos (t - δ₀) (by linarith))]
  exact hsimp ▸ (hu₀_sol.hasDerivAt ht).log hu_pos.ne'

private lemma v₀_on_Icc_zero_δ₀ {t : ℝ} (ht : t ∈ Icc 0 δ₀) : v₀ t = Real.log (1 / 2) + t / 2 := by
  have hc : ContinuousOn (fun s ↦ v₀ s - (Real.log (1 / 2) + s / 2)) (Icc 0 t) :=
    (continuousOn_v₀_Icc (by linarith [δ₀_pos])).sub (Continuous.continuousOn (by fun_prop))
  have hd : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ v₀ r - (Real.log (1 / 2) + r / 2)) 0 s := fun s hs ↦ by
    have hv := hasDerivAt_v₀ hs.1
    rw [v₀_of_mem ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩, Real.exp_log (by norm_num)] at hv
    have hl : HasDerivAt (fun r : ℝ ↦ Real.log (1 / 2) + r / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id' s).div_const 2).const_add (Real.log (1 / 2))
    exact (hv.fun_sub hl).congr_deriv (by ring)
  have h1 := mul_sub_le_of_hasDerivAt 0 ht.1 hc hd fun _ _ ↦ le_rfl
  have h2 := sub_le_mul_sub_of_hasDerivAt 0 ht.1 hc hd fun _ _ ↦ le_rfl
  have h0 : v₀ 0 = Real.log (1 / 2) := v₀_of_mem ⟨by linarith [δ₀_pos], le_rfl⟩; linarith

end DelayedLogisticModel

/-! ### 3. Eventual Upper Bound Forces Convergence to Zero -/

section ConvergenceToZero

private lemma v₀_tendsto_zero_of_eventually_le
    (hbound : ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ τ ≥ T, u₀ τ ≤ 1 + ε) :
    Tendsto v₀ atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  let ε : ℝ := min (η / (3 * δ₀)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hη (by linarith [δ₀_pos])) (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_η : ε + 2 * δ₀ * ε < η := by
    have h1 : (1 + 2 * δ₀) * ε ≤ (1 + 2 * δ₀) * (η / (3 * δ₀)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [δ₀_pos])
    have h2 : (1 + 2 * δ₀) * (η / (3 * δ₀)) < (3 * δ₀) * (η / (3 * δ₀)) :=
      mul_lt_mul_of_pos_right (by linarith [five_lt_δ₀]) (div_pos hη (by linarith [δ₀_pos]))
    rw [mul_div_cancel₀ η (by linarith [δ₀_pos])] at h2; nlinarith
  have hε_lt_η : ε < η := by linarith [mul_nonneg (by linarith [δ₀_pos] : 0 ≤ 2 * δ₀) hε_pos.le]
  obtain ⟨T, hT_pos, hT_le⟩ := hbound ε hε_pos
  have hv_upper : ∀ τ ≥ T, v₀ τ ≤ ε := fun τ hτ ↦ by
    have hlog := Real.log_le_log (u₀_pos τ (by linarith [hT_pos, δ₀_pos])) (hT_le τ hτ)
    dsimp [v₀]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)]
  have hz_ex : ∃ z ≥ T + δ₀, -ε < v₀ z := by
    by_contra hno; push Not at hno
    let κ : ℝ := 1 - Real.exp (-ε)
    have hκ_pos : 0 < κ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε_pos))
    let a : ℝ := T + 2 * δ₀; let b : ℝ := max a (a + (ε - v₀ a + 1) / κ)
    have hba : a ≤ b := le_max_left _ _
    have hdiff := mul_sub_le_of_hasDerivAt κ hba
      (continuousOn_v₀_Icc (by dsimp [a]; linarith [hT_pos, δ₀_pos]))
      (fun s hs ↦ hasDerivAt_v₀ (by dsimp [a] at hs; linarith [hs.1, hT_pos, δ₀_pos]))
      (fun s hs ↦ by
        have := Real.exp_le_exp.mpr (hno (s - δ₀) (by dsimp [a] at hs; linarith [hs.1]))
        change 1 - Real.exp (-ε) ≤ 1 - Real.exp (v₀ (s - δ₀)); linarith)
    have h2 : ε - v₀ a + 1 ≤ κ * (b - a) :=
      calc ε - v₀ a + 1 = κ * ((ε - v₀ a + 1) / κ) := by field_simp [hκ_pos.ne']
        _ ≤ κ * (b - a) := mul_le_mul_of_nonneg_left
          (by linarith [le_max_right a (a + (ε - v₀ a + 1) / κ)]) hκ_pos.le
    have hvb_le := hv_upper b (by dsimp [a] at hba; linarith [δ₀_pos]); linarith
  obtain ⟨z, hz_ge, hz_gt⟩ := hz_ex; refine ⟨z, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  refine ⟨?_, (hv_upper t (by linarith [hz_ge, δ₀_pos])).trans_lt hε_lt_η⟩
  suffices hlow : -ε - 2 * δ₀ * ε ≤ v₀ t by linarith
  by_contra ht_lt; push Not at ht_lt
  have hzt : z < t := lt_of_le_of_ne ht fun hEq ↦ by
    rw [← hEq] at ht_lt; linarith [mul_nonneg (by linarith [δ₀_pos] : 0 ≤ 2 * δ₀) hε_pos.le]
  let S : Set ℝ := {s ∈ Icc z t | -ε ≤ v₀ s}
  have hS_closed : IsClosed S :=
    (continuousOn_v₀_Icc (by linarith [hz_ge, hT_pos, δ₀_pos])).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨z, ⟨le_rfl, hzt.le⟩, hz_gt.le⟩ hS_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun hEq ↦ by
    have hv := ht₀_mem.2; rw [hEq] at hv
    linarith [mul_nonneg (by linarith [δ₀_pos] : 0 ≤ 2 * δ₀) hε_pos.le]
  have hlt_after : ∀ u ∈ Ioc t₀ t, v₀ u < -ε := fun u hu ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt hu.1 (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hu.1.le, hu.2⟩, hge⟩)
  have hvt₀_le : v₀ t₀ ≤ -ε :=
    le_of_tendsto ((continuousOn_v₀ t₀ (show -δ₀ ≤ t₀ by
        linarith [ht₀_mem.1.1, hz_ge, hT_pos, δ₀_pos])).mono fun s hs ↦ show -δ₀ ≤ s by
        linarith [mem_Ioi.mp hs, ht₀_mem.1.1, hz_ge, hT_pos, δ₀_pos]).tendsto
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT ht₀_lt) fun u hu ↦ (hlt_after u hu).le)
  have hvt₀_eq : v₀ t₀ = -ε := le_antisymm hvt₀_le ht₀_mem.2
  have hmvt_drop : ∀ b ∈ Icc t₀ t, b ≤ t₀ + δ₀ → -ε - 2 * δ₀ * ε ≤ v₀ b := fun b hb hbd ↦ by
    have hdiff := mul_sub_le_of_hasDerivAt (-2 * ε) hb.1
      (continuousOn_v₀_Icc (by linarith [ht₀_mem.1.1, hz_ge, hT_pos, δ₀_pos]))
      (fun s hs ↦ hasDerivAt_v₀ (by linarith [hs.1, ht₀_mem.1.1, hz_ge, hT_pos, δ₀_pos]))
      (fun s hs ↦ by
        have hv_del := hv_upper (s - δ₀) (by linarith [hs.1, ht₀_mem.1.1, hz_ge])
        have hexp := (Real.exp_le_exp.mpr hv_del).trans (exp_le_one_add_two_mul hε_pos.le
          (by linarith))
        linarith)
    have hmul : (-2 * ε) * δ₀ ≤ (-2 * ε) * (b - t₀) := by nlinarith [hb.1]
    have h1 : (-2 * ε) * δ₀ = -2 * δ₀ * ε := by ring
    linarith [(h1 ▸ hmul).trans hdiff, hvt₀_eq]
  by_cases hbt : t ≤ t₀ + δ₀
  · exact absurd (hmvt_drop t ⟨ht₀_lt.le, le_rfl⟩ hbt) (not_le_of_gt ht_lt)
  · have hδ_lt : t₀ + δ₀ < t := not_le.mp hbt
    have hmid := hmvt_drop (t₀ + δ₀) ⟨by linarith [δ₀_pos], hδ_lt.le⟩ le_rfl
    have hdiff2 := mul_sub_le_of_hasDerivAt 0 hδ_lt.le
      (continuousOn_v₀_Icc (by linarith [ht₀_mem.1.1, hz_ge, hT_pos, δ₀_pos]))
      (fun s hs ↦ hasDerivAt_v₀ (by linarith [hs.1, ht₀_mem.1.1, hz_ge, hT_pos, δ₀_pos]))
      (fun s hs ↦ by
        have hv_del := hlt_after (s - δ₀) ⟨by linarith [hs.1], by linarith [hs.2, δ₀_pos]⟩
        linarith [Real.exp_le_one_iff.mpr (by linarith : v₀ (s - δ₀) ≤ 0)])
    rw [zero_mul] at hdiff2; exact absurd (hmid.trans (by linarith)) (not_le_of_gt ht_lt)

end ConvergenceToZero

/-! ### 4. Slow Oscillation Zeros and Tail Amplitude Bound -/

section SlowOscillation

private lemma not_forall_gt_sign_mul_pos (hv_tend : Tendsto v₀ atTop (𝓝 0))
    {z s : ℝ} (hz : 0 ≤ z) (hs : s = 1 ∨ s = -1) (hpos : ∀ t > z, 0 < s * v₀ t) : False := by
  rcases hs with rfl | rfl
  · have hpos' : ∀ t > z, 0 < v₀ t := fun t ht ↦ by simpa using hpos t ht
    have hanti : AntitoneOn v₀ (Ici (z + δ₀)) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Ici (z + δ₀)) (continuousOn_v₀.mono (Ici_subset_Ici.mpr (by linarith [hz, δ₀_pos])))
      (fun u hu ↦ by
        have := mem_Ioi.mp (by rwa [interior_Ici] at hu)
        exact (hasDerivAt_v₀ (by linarith [hz, δ₀_pos])).hasDerivWithinAt)
      (fun u hu ↦ by
        have := mem_Ioi.mp (by rwa [interior_Ici] at hu)
        linarith [Real.add_one_le_exp (v₀ (u - δ₀)), hpos' (u - δ₀) (by linarith)])
    let t₁ : ℝ := z + 2 * δ₀; have ht₁_eq : t₁ = z + 2 * δ₀ := rfl
    have hdiff := sub_le_mul_sub_of_hasDerivAt (-v₀ t₁) (a := t₁) (b := t₁ + δ₀)
      (by linarith [δ₀_pos]) (continuousOn_v₀_Icc (by linarith [ht₁_eq, hz, δ₀_pos]))
      (fun u hu ↦ hasDerivAt_v₀ (by linarith [hu.1, ht₁_eq, hz, δ₀_pos]))
      (fun u hu ↦ by
        have hv_ge := hanti (a := u - δ₀) (b := t₁)
          (by simp only [mem_Ici]; linarith [hu.1, ht₁_eq])
          (by simp only [mem_Ici]; linarith [ht₁_eq, δ₀_pos]) (by linarith [hu.2, ht₁_eq])
        linarith [Real.add_one_le_exp (v₀ (u - δ₀)), hv_ge])
    rw [show t₁ + δ₀ - t₁ = δ₀ by ring] at hdiff
    nlinarith [five_lt_δ₀, hpos' t₁ (by linarith [ht₁_eq, δ₀_pos]),
      hpos' (t₁ + δ₀) (by linarith [ht₁_eq, δ₀_pos])]
  · have hneg' : ∀ t > z, v₀ t < 0 := fun t ht ↦ by linarith [hpos t ht]
    have hmono : MonotoneOn v₀ (Ici (z + δ₀)) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Ici (z + δ₀)) (continuousOn_v₀.mono (Ici_subset_Ici.mpr (by linarith [hz, δ₀_pos])))
      (fun u hu ↦ by
        have := mem_Ioi.mp (by rwa [interior_Ici] at hu)
        exact (hasDerivAt_v₀ (by linarith [hz, δ₀_pos])).hasDerivWithinAt)
      (fun u hu ↦ by
        have := mem_Ioi.mp (by rwa [interior_Ici] at hu)
        linarith [Real.exp_le_one_iff.mpr (hneg' (u - δ₀) (by linarith)).le])
    obtain ⟨T_half, hT_half⟩ := (Metric.tendsto_atTop.mp hv_tend) (1 / 2) (by norm_num)
    let t₁ : ℝ := max (z + δ₀) T_half; have ht₁_ge : z + δ₀ ≤ t₁ := le_max_left _ _
    have hvt₁_low : -1 / 2 ≤ v₀ t₁ := by
      have hd := hT_half t₁ (le_max_right _ _); rw [Real.dist_eq, sub_zero, abs_lt] at hd; linarith
    have hdiff := mul_sub_le_of_hasDerivAt (-v₀ (t₁ + δ₀) / 2) (a := t₁ + δ₀) (b := t₁ + 2 * δ₀)
      (by linarith [δ₀_pos]) (continuousOn_v₀_Icc (by linarith [ht₁_ge, hz, δ₀_pos]))
      (fun u hu ↦ hasDerivAt_v₀ (by linarith [hu.1, ht₁_ge, hz, δ₀_pos]))
      (fun u hu ↦ by
        have hv_low : -1 / 2 ≤ v₀ (u - δ₀) := hvt₁_low.trans
          (hmono ht₁_ge (ht₁_ge.trans (by linarith [hu.1])) (by linarith [hu.1]))
        have hv_up : v₀ (u - δ₀) ≤ v₀ (t₁ + δ₀) := hmono (ht₁_ge.trans (by linarith [hu.1]))
          (ht₁_ge.trans (by linarith [δ₀_pos])) (by linarith [hu.2])
        have hv_nonpos := (hneg' (u - δ₀) (by linarith [hu.1, ht₁_ge, δ₀_pos])).le
        linarith [one_sub_exp_ge_neg_half hv_low hv_nonpos])
    rw [show t₁ + 2 * δ₀ - (t₁ + δ₀) = δ₀ by ring] at hdiff
    nlinarith [five_lt_δ₀, hneg' (t₁ + δ₀) (by linarith [ht₁_ge, δ₀_pos]),
      hneg' (t₁ + 2 * δ₀) (by linarith [ht₁_ge, δ₀_pos])]

private def ZeroInv (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ v₀ p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∧ ∀ t ∈ Ico (p.1 - δ₀) p.1, p.2 * v₀ t < 0

private def StepRel (p q : ℝ × ℝ) : Prop :=
  p.1 + δ₀ < q.1 ∧ q.2 = -p.2 ∧ (∀ t ∈ Ioo p.1 q.1, 0 < p.2 * v₀ t) ∧
    (∀ t ∈ Icc p.1 q.1, |v₀ t| ≤ |v₀ (p.1 + δ₀)|)

private lemma zeroInv_init : ZeroInv (2 * Real.log 2, 1) := by
  have hz0_pos : 0 < 2 * Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hz0_lt : 2 * Real.log 2 < δ₀ := by
    have : Real.log 2 < 1 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact Real.exp_one_gt_two
    linarith [five_lt_δ₀]
  refine ⟨hz0_pos.le, ?_, Or.inl rfl, fun t ht ↦ ?_⟩
  · rw [v₀_on_Icc_zero_δ₀ ⟨hz0_pos.le, hz0_lt.le⟩, one_div, Real.log_inv]; ring
  · rw [one_mul]; by_cases ht0 : t ≤ 0
    · rw [v₀_of_mem ⟨by linarith [ht.1, hz0_pos], ht0⟩, one_div, Real.log_inv, neg_lt_zero]
      exact Real.log_pos (by norm_num)
    · rw [v₀_on_Icc_zero_δ₀ ⟨(not_le.mp ht0).le, ht.2.le.trans hz0_lt.le⟩, one_div, Real.log_inv]
      linarith [ht.2]

private lemma exists_next_zero (hv_tend : Tendsto v₀ atTop (𝓝 0)) {p : ℝ × ℝ}
    (hp : ZeroInv p) : ∃ q : ℝ × ℝ, ZeroInv q ∧ StepRel p q := by
  rcases p with ⟨z, s⟩; rcases hp with ⟨hz, hvz, hs, hpre⟩; dsimp only at hz hvz hs hpre
  have hfirst_mono : StrictMonoOn (fun t ↦ s * v₀ t) (Icc z (z + δ₀)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc z (z + δ₀))
      (continuousOn_const.mul (continuousOn_v₀_Icc (by linarith [δ₀_pos])))
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact ((hasDerivAt_v₀ (by linarith [hu.1])).const_mul s).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hdel := hpre (u - δ₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rcases hs with rfl | rfl <;> change 0 < _ * (1 - Real.exp (v₀ (u - δ₀)))
        · rw [one_mul] at hdel ⊢; linarith [Real.exp_lt_one_iff.mpr hdel]
        · linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < v₀ (u - δ₀))])
  have hfirst_pos : ∀ t ∈ Ioc z (z + δ₀), 0 < s * v₀ t := fun t ht ↦ by
    have hvz' : s * v₀ z = 0 := by simp [hvz]
    rw [← hvz']; exact hfirst_mono ⟨le_rfl, by linarith [δ₀_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  let Z : Set ℝ := {t ∈ Ici (z + δ₀) | v₀ t = 0}
  have ivt_zero : ∀ t ≥ z + δ₀, s * v₀ t ≤ 0 → ∃ c ∈ Icc (z + δ₀) t, v₀ c = 0 := fun t ht hle ↦ by
    have h0 := hfirst_pos (z + δ₀) ⟨by linarith [δ₀_pos], le_rfl⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' ht
      (continuousOn_const.mul (continuousOn_v₀_Icc (by linarith [δ₀_pos]))) ⟨hle, h0.le⟩
    refine ⟨c, hc_mem, ?_⟩; rcases mul_eq_zero.mp hc_eq with hsz | hvc
    · exfalso; rcases hs with rfl | rfl <;> norm_num at hsz
    · exact hvc
  have hZ_ne : Z.Nonempty := by
    by_contra hZ_empty; rw [Set.not_nonempty_iff_eq_empty] at hZ_empty
    exact not_forall_gt_sign_mul_pos hv_tend hz hs fun t ht ↦ by
      rcases le_or_gt t (z + δ₀) with hle | hgt
      · exact hfirst_pos t ⟨ht, hle⟩
      · by_contra hle; push Not at hle
        obtain ⟨c, hc_mem, hvc⟩ := ivt_zero t hgt.le hle
        have : c ∈ Z := ⟨hc_mem.1, hvc⟩; rw [hZ_empty] at this; exact this
  have hZ_closed : IsClosed Z :=
    (continuousOn_v₀.mono (Ici_subset_Ici.mpr (by linarith [δ₀_pos]))).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton
  have hZ_bdd : BddBelow Z := ⟨z + δ₀, fun _ h ↦ h.1⟩
  let z' : ℝ := sInf Z; have hz'_mem : z' ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hvz' : v₀ z' = 0 := hz'_mem.2
  have hz'_gt : z + δ₀ < z' := lt_of_le_of_ne hz'_mem.1 fun hEq ↦ by
    have h0 := hfirst_pos (z + δ₀) ⟨by linarith [δ₀_pos], le_rfl⟩
    rw [hEq, hvz', mul_zero] at h0; exact lt_irrefl 0 h0
  have hmid_pos : ∀ t ∈ Ioo z z', 0 < s * v₀ t := fun t ht ↦ by
    rcases le_or_gt t (z + δ₀) with hle | hgt
    · exact hfirst_pos t ⟨ht.1, hle⟩
    · by_contra hle; push Not at hle
      obtain ⟨c, hc_mem, hvc⟩ := ivt_zero t hgt.le hle
      exact not_le_of_gt (hc_mem.2.trans_lt ht.2) (csInf_le hZ_bdd ⟨hc_mem.1, hvc⟩)
  have htail_anti : AntitoneOn (fun r ↦ s * v₀ r) (Icc (z + δ₀) z') :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (z + δ₀) z')
      (continuousOn_const.mul (continuousOn_v₀_Icc (by linarith [δ₀_pos])))
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact ((hasDerivAt_v₀ (by linarith [hu.1, δ₀_pos])).const_mul s).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hdel := hmid_pos (u - δ₀) ⟨by linarith [hu.1], by linarith [hu.2, δ₀_pos]⟩
        rcases hs with rfl | rfl <;> change _ * (1 - Real.exp (v₀ (u - δ₀))) ≤ 0
        · rw [one_mul] at hdel ⊢; linarith [Real.one_lt_exp_iff.mpr hdel]
        · linarith [Real.exp_lt_one_iff.mpr (by linarith : v₀ (u - δ₀) < 0)])
  have hbd : ∀ t ∈ Icc z z', |v₀ t| ≤ |v₀ (z + δ₀)| := fun t ht ↦ by
    have h0_pos : 0 ≤ s * v₀ (z + δ₀) := (hfirst_pos (z + δ₀) ⟨by linarith [δ₀_pos], le_rfl⟩).le
    have h1 : 0 ≤ s * v₀ t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp [hvz]
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · simp [hvz']
        · exact (hmid_pos t ⟨hlt, hlt2⟩).le
    have h2 : s * v₀ t ≤ s * v₀ (z + δ₀) := by
      rcases le_or_gt t (z + δ₀) with hle | hgt
      · exact hfirst_mono.monotoneOn ⟨ht.1, hle⟩ ⟨by linarith [δ₀_pos], le_rfl⟩ hle
      · exact htail_anti ⟨le_rfl, hz'_gt.le⟩ ⟨hgt.le, ht.2⟩ hgt.le
    rw [abs_eq_of_sign_mul_nonneg hs h1, abs_eq_of_sign_mul_nonneg hs h0_pos]; exact h2
  refine ⟨(z', -s), ⟨by linarith [δ₀_pos], hvz', ?_, ?_⟩, ⟨hz'_gt, rfl, hmid_pos, hbd⟩⟩
  · rcases hs with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by ring)]
  · intro t ht; linarith [hmid_pos t ⟨by linarith [ht.1], ht.2⟩]

end SlowOscillation

/-! ### 5. Complex Adjoint Pairing and Final Contradiction -/

section AdjointContradiction

private noncomputable def adjointW (t : ℝ) : ℂ :=
  Complex.exp (-lam₀ * (t : ℂ)) * (v₀ t : ℂ) -
    ∫ s in (t - δ₀)..t, Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ)) * (v₀ s : ℂ)

private noncomputable def quadRem (t : ℝ) : ℝ := 1 + v₀ (t - δ₀) - Real.exp (v₀ (t - δ₀))

private lemma hasDerivAt_adjointW {t : ℝ} (ht : 0 < t) :
    HasDerivAt adjointW (Complex.exp (-lam₀ * (t : ℂ)) * (quadRem t : ℂ)) t := by
  let h : ℝ → ℂ := fun s ↦ Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ)) * (v₀ s : ℂ)
  have hh_cont : ContinuousOn h (Ici (-δ₀)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ))).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_v₀)
  have hh_ioi := hh_cont.mono Ioi_subset_Ici_self
  have hint_fn : ∀ a b : ℝ, -δ₀ ≤ a → a ≤ b →
      IntervalIntegrable h MeasureTheory.volume a b := fun a b ha hab ↦
    (hh_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab
  have hsplit : ∀ᶠ r in 𝓝 t,
      (∫ s in (r - δ₀)..r, h s) = (∫ s in (-δ₀)..r, h s) - (∫ s in (-δ₀)..(r - δ₀), h s) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr; have := mem_Ioi.mp hr
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (-δ₀) (r - δ₀) le_rfl (by linarith))
      (hint_fn (r - δ₀) r (by linarith) (by linarith [δ₀_pos])))
  have hd_left : HasDerivAt (fun r ↦ ∫ s in (-δ₀)..r, h s) (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_fn (-δ₀) t le_rfl (by linarith [δ₀_pos]))
      (hh_ioi.stronglyMeasurableAtFilter isOpen_Ioi t (show -δ₀ < t by linarith [δ₀_pos]))
      (hh_ioi.continuousAt (Ioi_mem_nhds (show -δ₀ < t by linarith [δ₀_pos])))
  have hd_right : HasDerivAt (fun r ↦ ∫ s in (-δ₀)..(r - δ₀), h s) (h (t - δ₀)) t := by
    have hd_u := intervalIntegral.integral_hasDerivAt_right
      (hint_fn (-δ₀) (t - δ₀) le_rfl (by linarith))
      (hh_ioi.stronglyMeasurableAtFilter isOpen_Ioi (t - δ₀) (show -δ₀ < t - δ₀ by linarith))
      (hh_ioi.continuousAt (Ioi_mem_nhds (show -δ₀ < t - δ₀ by linarith)))
    simpa only [Function.comp_def, one_smul] using hd_u.scomp t ((hasDerivAt_id' t).sub_const δ₀)
  have hd_exp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-lam₀ * (r : ℂ)))
      (Complex.exp (-lam₀ * (t : ℂ)) * (-lam₀)) t := by
    have hl : HasDerivAt (fun r : ℝ ↦ -lam₀ * (r : ℂ)) (-lam₀) t := by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (-lam₀)
    exact hl.cexp
  refine ((hd_exp.mul (hasDerivAt_v₀ ht).ofReal_comp).sub
    ((hd_left.sub hd_right).congr_of_eventuallyEq hsplit)).congr_deriv ?_
  have hht : h t = Complex.exp (-lam₀ * (t : ℂ)) * Complex.exp (-lam₀ * (δ₀ : ℂ)) * (v₀ t : ℂ) := by
    dsimp [h]; rw [show -lam₀ * ((t + δ₀ : ℝ) : ℂ) = -lam₀ * (t : ℂ) + -lam₀ * (δ₀ : ℂ) by
      push_cast; ring, Complex.exp_add]
  have hhdel : h (t - δ₀) = Complex.exp (-lam₀ * (t : ℂ)) * (v₀ (t - δ₀) : ℂ) := by
    dsimp [h]; congr 2; push_cast; ring
  have hchar : -lam₀ - Complex.exp (-lam₀ * (δ₀ : ℂ)) = 0 := by linear_combination -lam₀_charEq
  rw [hht, hhdel]; dsimp [quadRem]; push_cast
  linear_combination (Complex.exp (-lam₀ * (t : ℂ)) * (v₀ t : ℂ)) * hchar

private lemma norm_cexp_lam₀_mul_ofReal (r : ℝ) :
    ‖Complex.exp (lam₀ * (r : ℂ))‖ = Real.exp (σ₀ * r) := by
  rw [Complex.norm_exp]; congr 1; dsimp [lam₀]; simp

private lemma norm_cexp_neg_lam₀_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-lam₀ * (r : ℂ))‖ = Real.exp (-σ₀ * r) := by
  rw [Complex.norm_exp]; congr 1; dsimp [lam₀]; simp

private lemma adjointZ_upper {z_min t₁ M : ℝ} (hz_min : 0 ≤ z_min) (ht₁ : z_min + δ₀ ≤ t₁)
    (hM_pos : 0 < M) (hM_half : M < 1 / 2) (hM_σ : M < σ₀ / 256)
    (hv_bd : ∀ t ≥ z_min, |v₀ t| ≤ M) :
    ‖Complex.exp (lam₀ * (t₁ : ℂ)) * adjointW t₁‖ < M / 128 := by
  have htend_W :
      Tendsto (fun T : ℝ ↦ Real.exp (σ₀ * t₁) * (1 + δ₀) * M * Real.exp (-σ₀ * T)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun T : ℝ ↦ -σ₀ * T) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop σ₀_pos)
    simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg))
  obtain ⟨T, hT_large⟩ := (Metric.tendsto_atTop.mp htend_W) (M / 256) (by linarith)
  let T_max : ℝ := max T (t₁ + 1); have hT_ge : t₁ ≤ T_max := by linarith [le_max_right T (t₁ + 1)]
  have hWT_small : Real.exp (σ₀ * t₁) * (1 + δ₀) * M * Real.exp (-σ₀ * T_max) < M / 256 := by
    have hd := hT_large T_max (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by have := δ₀_pos; positivity)] at hd
  have hdel : ContinuousOn (fun r : ℝ ↦ v₀ (r - δ₀)) (Icc t₁ T_max) :=
    continuousOn_v₀.comp (continuous_id.sub continuous_const).continuousOn
      fun r hr ↦ show -δ₀ ≤ r - δ₀ by linarith [hr.1, ht₁, hz_min, δ₀_pos]
  have hftc : adjointW T_max - adjointW t₁ =
      ∫ r in t₁..T_max, Complex.exp (-lam₀ * (r : ℂ)) * (quadRem r : ℂ) := by
    have hcont : ContinuousOn
        (fun r : ℝ ↦ Complex.exp (-lam₀ * (r : ℂ)) * (quadRem r : ℂ)) (Icc t₁ T_max) :=
      ((by fun_prop : Continuous fun r : ℝ ↦ Complex.exp (-lam₀ * (r : ℂ))).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.add hdel).sub (Real.continuous_exp.comp_continuousOn hdel)))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ by
      rw [uIcc_of_le hT_ge] at hr
      exact hasDerivAt_adjointW (by linarith [hr.1, ht₁, hz_min, δ₀_pos]))
      (hcont.intervalIntegrable_of_Icc hT_ge)).symm
  have hZ₁_eq : Complex.exp (lam₀ * (t₁ : ℂ)) * adjointW t₁ =
      Complex.exp (lam₀ * (t₁ : ℂ)) * adjointW T_max -
        ∫ r in t₁..T_max, Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ)) * (quadRem r : ℂ) := by
    have hmul := congrArg (Complex.exp (lam₀ * (t₁ : ℂ)) * ·) hftc
    have hpull : Complex.exp (lam₀ * (t₁ : ℂ)) *
          ∫ r in t₁..T_max, Complex.exp (-lam₀ * (r : ℂ)) * (quadRem r : ℂ) =
        ∫ r in t₁..T_max, Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ)) * (quadRem r : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [mul_sub, hpull] at hmul; linear_combination -hmul
  have hWT_norm : ‖adjointW T_max‖ ≤ (1 + δ₀) * M * Real.exp (-σ₀ * T_max) := by
    have ht1 : ‖Complex.exp (-lam₀ * (T_max : ℂ)) * (v₀ T_max : ℂ)‖ ≤
        M * Real.exp (-σ₀ * T_max) := by
      rw [norm_mul, norm_cexp_neg_lam₀_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [hv_bd T_max (by linarith [δ₀_pos]), Real.exp_pos (-σ₀ * T_max)]
    have ht2 : ‖∫ s in (T_max - δ₀)..T_max,
          Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ)) * (v₀ s : ℂ)‖ ≤
        δ₀ * M * Real.exp (-σ₀ * T_max) := by
      have hcont_norm : ContinuousOn
          (fun s : ℝ ↦ ‖Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ)) * (v₀ s : ℂ)‖)
          (Icc (T_max - δ₀) T_max) :=
        (((by fun_prop : Continuous fun s : ℝ ↦
          Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ))).continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_v₀_Icc (by linarith [hz_min, δ₀_pos])))).norm
      have hle_pt : ∀ s ∈ Icc (T_max - δ₀) T_max,
          ‖Complex.exp (-lam₀ * ((s + δ₀ : ℝ) : ℂ)) * (v₀ s : ℂ)‖ ≤
            M * Real.exp (-σ₀ * T_max) := fun s hs ↦ by
        rw [norm_mul, norm_cexp_neg_lam₀_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
        have hexp : Real.exp (-σ₀ * (s + δ₀)) ≤ Real.exp (-σ₀ * T_max) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.1, σ₀_pos])
        calc Real.exp (-σ₀ * (s + δ₀)) * |v₀ s|
            ≤ Real.exp (-σ₀ * T_max) * M := mul_le_mul hexp
              (hv_bd s (by linarith [hs.1, ht₁, hT_ge])) (abs_nonneg _) (Real.exp_pos _).le
          _ = M * Real.exp (-σ₀ * T_max) := mul_comm _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith [δ₀_pos] : T_max - δ₀ ≤ T_max)
        (hcont_norm.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by linarith [δ₀_pos]))
        (intervalIntegrable_const (μ := MeasureTheory.volume)) hle_pt
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show T_max - (T_max - δ₀) = δ₀ by ring] at hmono
      exact (intervalIntegral.norm_integral_le_integral_norm
        (by linarith [δ₀_pos])).trans (hmono.trans_eq (by ring))
    exact (norm_sub_le _ _).trans (by linarith)
  have hterm1 : ‖Complex.exp (lam₀ * (t₁ : ℂ)) * adjointW T_max‖ < M / 256 := by
    rw [norm_mul, norm_cexp_lam₀_mul_ofReal]
    calc Real.exp (σ₀ * t₁) * ‖adjointW T_max‖
        ≤ Real.exp (σ₀ * t₁) * ((1 + δ₀) * M * Real.exp (-σ₀ * T_max)) :=
          mul_le_mul_of_nonneg_left hWT_norm (Real.exp_pos _).le
      _ = Real.exp (σ₀ * t₁) * (1 + δ₀) * M * Real.exp (-σ₀ * T_max) := by ring
      _ < M / 256 := hWT_small
  have hterm2 : ‖∫ r in t₁..T_max,
        Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ)) * (quadRem r : ℂ)‖ < M / 256 := by
    have hcont_norm : ContinuousOn
        (fun r : ℝ ↦ ‖Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ)) * (quadRem r : ℂ)‖)
        (Icc t₁ T_max) :=
      (((by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ))).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.add hdel).sub
          (Real.continuous_exp.comp_continuousOn hdel)))).norm
    have hle_pt : ∀ r ∈ Icc t₁ T_max,
        ‖Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ)) * (quadRem r : ℂ)‖ ≤
          M ^ 2 * Real.exp (σ₀ * (t₁ - r)) := fun r hr ↦ by
      rw [norm_mul, norm_cexp_lam₀_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
      have hvm := hv_bd (r - δ₀) (by linarith [hr.1, ht₁])
      have hq : |quadRem r| ≤ M ^ 2 := (abs_one_add_sub_exp_le
        (hvm.trans (by linarith [hM_half]))).trans
        (sq_le_sq' (by linarith [(abs_le.mp hvm).1]) (abs_le.mp hvm).2)
      calc Real.exp (σ₀ * (t₁ - r)) * |quadRem r|
          ≤ Real.exp (σ₀ * (t₁ - r)) * M ^ 2 := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
        _ = M ^ 2 * Real.exp (σ₀ * (t₁ - r)) := mul_comm _ _
    have hmono := intervalIntegral.integral_mono_on hT_ge
      (hcont_norm.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT_ge)
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) t₁ T_max) hle_pt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_exp : ∫ r in t₁..T_max, Real.exp (σ₀ * (t₁ - r)) =
        (1 - Real.exp (σ₀ * (t₁ - T_max))) / σ₀ := by
      have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ -Real.exp (σ₀ * (t₁ - r)) / σ₀)
        (f' := fun r ↦ Real.exp (σ₀ * (t₁ - r))) (a := t₁) (b := T_max)
        (fun r _ ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ σ₀ * (t₁ - x)) (-σ₀) r := by
            simpa using ((hasDerivAt_id' r).const_sub t₁).const_mul σ₀
          convert (hd1.exp.neg).div_const σ₀ using 1; field_simp [σ₀_pos.ne'])
        (Continuous.intervalIntegrable (by fun_prop) t₁ T_max)
      rw [hftc_exp, sub_self, mul_zero, Real.exp_zero]; ring
    have hint_le : ∫ r in t₁..T_max, Real.exp (σ₀ * (t₁ - r)) ≤ 1 / σ₀ := by
      rw [hint_exp]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (σ₀ * (t₁ - T_max))]) σ₀_pos.le
    have hM_sq : M ^ 2 * (1 / σ₀) < M / 256 := by
      have hdiv : M / σ₀ < 1 / 256 := (div_lt_iff₀ σ₀_pos).mpr (by linarith [hM_σ])
      calc M ^ 2 * (1 / σ₀) = M * (M / σ₀) := by ring
        _ < M * (1 / 256) := mul_lt_mul_of_pos_left hdiv hM_pos
        _ = M / 256 := by ring
    calc ‖∫ r in t₁..T_max, Complex.exp (lam₀ * ((t₁ - r : ℝ) : ℂ)) * (quadRem r : ℂ)‖
        ≤ M ^ 2 * ∫ r in t₁..T_max, Real.exp (σ₀ * (t₁ - r)) :=
          (intervalIntegral.norm_integral_le_integral_norm hT_ge).trans hmono
      _ ≤ M ^ 2 * (1 / σ₀) := mul_le_mul_of_nonneg_left hint_le (sq_nonneg M)
      _ < M / 256 := hM_sq
  rw [hZ₁_eq]; exact (norm_sub_le _ _).trans_lt (by linarith)

private lemma adjointZ_lower {z_min tStar t₁ sm M : ℝ} (hz_min : 0 ≤ z_min)
    (ht₁_eq : t₁ = tStar + 1 / 4) (htStar_ge : z_min + δ₀ ≤ tStar)
    (hs : sm = 1 ∨ sm = -1) (hM_pos : 0 < M)
    (hsm_pos : ∀ u ∈ Icc (t₁ - δ₀) t₁, 0 < sm * v₀ u)
    (hsm_plate : ∀ u ∈ Icc tStar t₁, M / 2 ≤ sm * v₀ u) :
    M / 128 ≤ ‖Complex.exp (lam₀ * (t₁ : ℂ)) * adjointW t₁‖ := by
  let Z₁ : ℂ := Complex.exp (lam₀ * (t₁ : ℂ)) * adjointW t₁
  have hZ₁_expr : Z₁ = (v₀ t₁ : ℂ) -
      ∫ r in (t₁ - δ₀)..t₁, Complex.exp (lam₀ * ((t₁ - r - δ₀ : ℝ) : ℂ)) * (v₀ r : ℂ) := by
    dsimp [Z₁, adjointW]; rw [mul_sub, ← mul_assoc, ← Complex.exp_add,
      show lam₀ * (t₁ : ℂ) + -lam₀ * (t₁ : ℂ) = 0 by ring, Complex.exp_zero, one_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hv_cont_seg := continuousOn_v₀_Icc (a := t₁ - δ₀) (b := t₁)
    (by linarith [ht₁_eq, htStar_ge, hz_min, δ₀_pos])
  have hint_Z₁ : IntervalIntegrable
      (fun r : ℝ ↦ Complex.exp (lam₀ * ((t₁ - r - δ₀ : ℝ) : ℂ)) * (v₀ r : ℂ))
      MeasureTheory.volume (t₁ - δ₀) t₁ :=
    (((by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (lam₀ * ((t₁ - r - δ₀ : ℝ) : ℂ))).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hv_cont_seg)).intervalIntegrable_of_Icc
        (by linarith [δ₀_pos])
  let I_func : ℝ → ℝ := fun r ↦
    Real.exp (-σ₀ * (r - (t₁ - δ₀))) * Real.sin (ω₀ * (r - (t₁ - δ₀))) * (sm * v₀ r)
  have him_eq : sm * Z₁.im = ∫ r in (t₁ - δ₀)..t₁, I_func r := by
    have him1 : Z₁.im = -(∫ r in (t₁ - δ₀)..t₁,
        Complex.imCLM (Complex.exp (lam₀ * ((t₁ - r - δ₀ : ℝ) : ℂ)) * (v₀ r : ℂ))) := by
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint_Z₁
      rw [hZ₁_expr, Complex.sub_im, Complex.ofReal_im, zero_sub, ← Complex.imCLM_apply, ← hcomm]
    rw [him1, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    have hexp_im : (Complex.exp (lam₀ * ((t₁ - r - δ₀ : ℝ) : ℂ))).im =
        -(Real.exp (-σ₀ * (r - (t₁ - δ₀))) * Real.sin (ω₀ * (r - (t₁ - δ₀)))) := by
      have harg : lam₀ * ((t₁ - r - δ₀ : ℝ) : ℂ) =
          ((σ₀ * (t₁ - r - δ₀) : ℝ) : ℂ) + ((ω₀ * (t₁ - r - δ₀) : ℝ) : ℂ) * Complex.I := by
        dsimp [lam₀]; push_cast; ring
      rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, zero_add, Complex.I_re, Complex.I_im, mul_one, mul_zero]
      rw [show σ₀ * (t₁ - r - δ₀) = -σ₀ * (r - (t₁ - δ₀)) by ring,
        show ω₀ * (t₁ - r - δ₀) = -(ω₀ * (r - (t₁ - δ₀))) by ring, Real.sin_neg]; ring
    rw [hexp_im]; dsimp [I_func]; ring
  have hcont_Ifunc : ContinuousOn I_func (Icc (t₁ - δ₀) t₁) :=
    ((by fun_prop : Continuous fun r : ℝ ↦
      Real.exp (-σ₀ * (r - (t₁ - δ₀))) * Real.sin (ω₀ * (r - (t₁ - δ₀)))).continuousOn).mul
      (continuousOn_const.mul hv_cont_seg)
  have hle1 : t₁ - δ₀ ≤ tStar := by linarith [ht₁_eq, five_lt_δ₀]
  have hle2 : tStar ≤ t₁ := by linarith [ht₁_eq]
  have hsplit_int : ∫ r in (t₁ - δ₀)..t₁, I_func r =
      (∫ r in (t₁ - δ₀)..tStar, I_func r) + ∫ r in tStar..t₁, I_func r :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_Ifunc.mono (Icc_subset_Icc_right hle2)).intervalIntegrable_of_Icc hle1)
      ((hcont_Ifunc.mono (Icc_subset_Icc_left hle1)).intervalIntegrable_of_Icc hle2)).symm
  have hnonneg_1 : 0 ≤ ∫ r in (t₁ - δ₀)..tStar, I_func r := by
    refine intervalIntegral.integral_nonneg hle1 fun r hr ↦ ?_
    have hθπ : ω₀ * (r - (t₁ - δ₀)) ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left (by linarith [hr.2, hle2] : r - (t₁ - δ₀) ≤ δ₀) ω₀_pos.le
      linarith [ω₀_mul_δ₀, Real.pi_pos]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ω₀_pos.le (sub_nonneg.mpr hr.1)) hθπ))
      (hsm_pos r ⟨hr.1, hr.2.trans hle2⟩).le
  have hge_2 : M / 128 ≤ ∫ r in tStar..t₁, I_func r := by
    have hpt : ∀ r ∈ Icc tStar t₁, M / 32 ≤ I_func r := fun r hr ↦ by
      have hexp_ge : 1 / 8 ≤ Real.exp (-σ₀ * (r - (t₁ - δ₀))) := by
        have := mul_le_mul_of_nonneg_left (by linarith [hr.2] : r - (t₁ - δ₀) ≤ δ₀) σ₀_pos.le
        exact inv_eight_lt_exp_neg_p₀.le.trans (Real.exp_le_exp.mpr (by linarith [σ₀_mul_δ₀]))
      have hsin_ge : 1 / 2 ≤ Real.sin (ω₀ * (r - (t₁ - δ₀))) := by
        have harg_le : ω₀ * (r - (t₁ - δ₀)) ≤ 2 * Real.pi / 3 := by
          have := mul_le_mul_of_nonneg_left (by linarith [hr.2] : r - (t₁ - δ₀) ≤ δ₀) ω₀_pos.le
          linarith [ω₀_mul_δ₀]
        have harg_ge : Real.pi / 2 ≤ ω₀ * (r - (t₁ - δ₀)) := by
          have := mul_le_mul_of_nonneg_left
            (by linarith [hr.1, ht₁_eq] : δ₀ - 1 / 4 ≤ r - (t₁ - δ₀)) ω₀_pos.le
          have : ω₀ * (δ₀ - 1 / 4) = 2 * Real.pi / 3 - ω₀ / 4 := by
            rw [mul_sub, ω₀_mul_δ₀]; ring
          linarith [Real.pi_gt_three, ω₀_lt_half]
        have hsin_mono := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 3)
          (by linarith : Real.pi - ω₀ * (r - (t₁ - δ₀)) ≤ Real.pi / 2) (by linarith)
        rw [Real.sin_pi_sub, Real.sin_pi_div_three] at hsin_mono
        have : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hprod1 := mul_le_mul hexp_ge hsin_ge (by norm_num) (Real.exp_pos _).le
      have hprod2 := mul_le_mul hprod1 (hsm_plate r hr) (by linarith [hM_pos])
        (mul_nonneg (Real.exp_pos _).le (by linarith [hsin_ge]))
      linarith
    have hmono := intervalIntegral.integral_mono_on hle2
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((hcont_Ifunc.mono (Icc_subset_Icc_left hle1)).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) hle2) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show t₁ - tStar = 1 / 4 by linarith [ht₁_eq]] at hmono
    linarith
  have hs_abs : |sm| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have him_abs : sm * Z₁.im ≤ |Z₁.im| :=
    calc sm * Z₁.im ≤ |sm * Z₁.im| := le_abs_self _
      _ = |sm| * |Z₁.im| := abs_mul _ _
      _ = |Z₁.im| := by rw [hs_abs, one_mul]
  exact ((by linarith [him_eq, hsplit_int] : M / 128 ≤ sm * Z₁.im).trans him_abs).trans
    (Complex.abs_im_le_norm Z₁)

private lemma false_of_v₀_tendsto_zero (hv_tend : Tendsto v₀ atTop (𝓝 0)) : False := by
  let seq : ℕ → {p : ℝ × ℝ // ZeroInv p} :=
    Nat.rec ⟨(2 * Real.log 2, 1), zeroInv_init⟩ fun _ cur ↦
      ⟨(exists_next_zero hv_tend cur.2).choose, (exists_next_zero hv_tend cur.2).choose_spec.1⟩
  have hstep : ∀ k : ℕ, StepRel (seq k).1 (seq (k + 1)).1 := fun k ↦
    (exists_next_zero hv_tend (seq k).2).choose_spec.2
  let z : ℕ → ℝ := fun k ↦ (seq k).1.1; let s : ℕ → ℝ := fun k ↦ (seq k).1.2
  have hz_nonneg : ∀ k : ℕ, 0 ≤ z k := fun k ↦ (seq k).2.1
  have hvz : ∀ k : ℕ, v₀ (z k) = 0 := fun k ↦ (seq k).2.2.1
  have hs_mem : ∀ k : ℕ, s k = 1 ∨ s k = -1 := fun k ↦ (seq k).2.2.2.1
  have hz_step : ∀ k : ℕ, z k + δ₀ < z (k + 1) := fun k ↦ (hstep k).1
  have hz_growth : ∀ k : ℕ, z 0 + (k : ℝ) * δ₀ ≤ z k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [ih, hz_step k]
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hv_tend) (min (1 / 2) (σ₀ / 256))
    (lt_min (by norm_num) (by linarith [σ₀_pos]))
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max T₀ 0 / δ₀)
  have hT₀_le : T₀ ≤ z k₀ := by
    have := (div_lt_iff₀ δ₀_pos).mp hk₀
    linarith [le_max_left T₀ 0, hz_growth k₀, hz_nonneg 0]
  let A : ℕ → ℝ := fun k ↦ |v₀ (z k + δ₀)|
  have hA_pos : ∀ k : ℕ, 0 < A k := fun k ↦ by
    have h0 := (hstep k).2.2.1 (z k + δ₀) ⟨by linarith [δ₀_pos], hz_step k⟩
    change 0 < s k * v₀ (z k + δ₀) at h0
    dsimp [A]; rwa [abs_eq_of_sign_mul_nonneg (hs_mem k) h0.le]
  have hz_tend : Tendsto (fun k : ℕ ↦ z k + δ₀) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨K, hK⟩ := exists_nat_gt ((B - z 0) / δ₀); refine ⟨K, fun k hk ↦ ?_⟩
    have hK' := (div_lt_iff₀ δ₀_pos).mp hK; have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [hz_growth k, δ₀_pos]
  have hA_tend : Tendsto A atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using
      continuous_abs.continuousAt.tendsto.comp (hv_tend.comp hz_tend)
  obtain ⟨k₁_raw, hk₁_raw⟩ := (Metric.tendsto_atTop.mp hA_tend) (A k₀) (hA_pos k₀)
  let k₁ : ℕ := max k₀ k₁_raw
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.Icc k₀ k₁) A
    ⟨k₀, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  have hm_ge : k₀ ≤ m := (Finset.mem_Icc.mp hm_mem).1
  have hA_le_m : ∀ k ≥ k₀, A k ≤ A m := fun k hk ↦ by
    by_cases hkk₁ : k ≤ k₁
    · exact hm_max k (Finset.mem_Icc.mpr ⟨hk, hkk₁⟩)
    · have hlt := hk₁_raw k (le_trans (le_max_right k₀ k₁_raw) (not_le.mp hkk₁).le)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hA_pos k)] at hlt
      exact hlt.le.trans (hm_max k₀ (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩))
  let M : ℝ := A m
  have hzm_ge : T₀ ≤ z m := by
    have aux : ∀ d : ℕ, z k₀ ≤ z (k₀ + d) := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih => rw [← add_assoc]; exact ih.trans (by linarith [hz_step (k₀ + d), δ₀_pos])
    exact hT₀_le.trans (by simpa only [Nat.add_sub_cancel' hm_ge] using aux (m - k₀))
  have hM_lt : M < min (1 / 2) (σ₀ / 256) := by
    have hdist := hT₀ (z m + δ₀) (by linarith [hzm_ge, δ₀_pos])
    rwa [Real.dist_eq, sub_zero] at hdist
  have hv_tail_bd : ∀ t ≥ z m, |v₀ t| ≤ M := fun t ht ↦ by
    have hex : ∃ d : ℕ, t ≤ z (m + d) := by
      obtain ⟨d, hd⟩ := exists_nat_gt ((t - z 0) / δ₀); refine ⟨d, ?_⟩
      have := (div_lt_iff₀ δ₀_pos).mp hd; have hgm := hz_growth (m + d)
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast at hgm; nlinarith [hm_nonneg, δ₀_pos]
    obtain ⟨d, hd⟩ := hex
    have harch : ∀ d : ℕ, t ≤ z (m + d) → ∃ k ≥ m, t ∈ Icc (z k) (z (k + 1)) := fun d hd_le ↦ by
      induction d with
      | zero =>
        simp only [Nat.add_zero] at hd_le; have hteq : t = z m := le_antisymm hd_le ht
        exact ⟨m, le_rfl, ⟨le_of_eq hteq.symm, hteq ▸ (by linarith [hz_step m, δ₀_pos])⟩⟩
      | succ d ih =>
        by_cases hle : t ≤ z (m + d)
        · exact ih hle
        · exact ⟨m + d, Nat.le_add_right m d, ⟨(not_le.mp hle).le, hd_le⟩⟩
    obtain ⟨k, hkm, htk⟩ := harch d hd
    exact ((hstep k).2.2.2 t htk).trans (hA_le_m k (hm_ge.trans hkm))
  let tStar : ℝ := z m + δ₀; let t₁ : ℝ := z m + δ₀ + 1 / 4
  have hplate : ∀ u ∈ Icc tStar t₁, M / 2 ≤ |v₀ u| := fun u hu ↦ by
    have hc := continuousOn_v₀_Icc (a := tStar) (b := u)
      (by dsimp [tStar]; linarith [hz_nonneg m, δ₀_pos])
    have hd : ∀ r ∈ Ioo tStar u, HasDerivAt v₀ (1 - Real.exp (v₀ (r - δ₀))) r := fun r hr ↦
      hasDerivAt_v₀ (by dsimp [tStar] at hr; linarith [hr.1, hz_nonneg m, δ₀_pos])
    have hbd : ∀ r ∈ Ioo tStar u, |1 - Real.exp (v₀ (r - δ₀))| ≤ 2 * M := fun r hr ↦ by
      have hvm := hv_tail_bd (r - δ₀) (by dsimp [tStar] at hr; linarith [hr.1])
      exact (abs_one_sub_exp_le (hvm.trans
        (by linarith [lt_of_lt_of_le hM_lt (min_le_left _ _)]))).trans (by linarith)
    have hup := sub_le_mul_sub_of_hasDerivAt (2 * M) hu.1 hc hd fun r hr ↦ (abs_le.mp (hbd r hr)).2
    have hlow := mul_sub_le_of_hasDerivAt (-(2 * M)) hu.1 hc hd fun r hr ↦ (abs_le.mp (hbd r hr)).1
    have hmul : 2 * M * (u - tStar) ≤ M / 2 := by
      dsimp [tStar, t₁] at hu ⊢; nlinarith [hu.2, hA_pos m]
    have hdiff_abs : |v₀ u - v₀ tStar| ≤ M / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrev := abs_sub_abs_le_abs_sub (v₀ tStar) (v₀ u)
    rw [abs_sub_comm (v₀ tStar) (v₀ u)] at hrev
    have htStar_M : |v₀ tStar| = M := rfl
    linarith
  have ht₁_lt_next : t₁ < z (m + 1) := by
    by_contra hle; have hnz := hplate (z (m + 1)) ⟨(hz_step m).le, not_lt.mp hle⟩
    rw [hvz (m + 1), abs_zero] at hnz; linarith [hA_pos m]
  have hsm_pos : ∀ u ∈ Icc (t₁ - δ₀) t₁, 0 < s m * v₀ u := fun u hu ↦
    (hstep m).2.2.1 u ⟨by dsimp [t₁] at hu; linarith [hu.1], hu.2.trans_lt ht₁_lt_next⟩
  have hsm_plate : ∀ u ∈ Icc tStar t₁, M / 2 ≤ s m * v₀ u := fun u hu ↦ by
    have hpos := hsm_pos u ⟨by dsimp [tStar, t₁] at hu ⊢; linarith [five_lt_δ₀, hu.1], hu.2⟩
    have habs : |v₀ u| = s m * v₀ u := abs_eq_of_sign_mul_nonneg (hs_mem m) hpos.le
    linarith [hplate u hu]
  have ht₁_ge : z m + δ₀ ≤ t₁ := by dsimp [t₁]; linarith
  have htStar_ge : z m + δ₀ ≤ tStar := by dsimp [tStar]; linarith
  have hup := adjointZ_upper (hz_nonneg m) ht₁_ge (hA_pos m)
    (lt_of_lt_of_le hM_lt (min_le_left _ _)) (lt_of_lt_of_le hM_lt (min_le_right _ _)) hv_tail_bd
  have hlow := adjointZ_lower (hz_nonneg m) (by dsimp [tStar, t₁]) htStar_ge
    (hs_mem m) (hA_pos m) hsm_pos hsm_plate
  linarith

end AdjointContradiction

/-! ### 6. Public Erratum Disproof Theorems (`thm:eventual-boundedness`) -/

/-- Explicit scalar counterexample refuting `\label{thm:eventual-boundedness}`:
for $n = 1$, $r = (1)$, $A = (-1)$, constant delay $\delta_0 = 2 p_0 e^{p_0}$ with
$p_0 = 2\pi / (3\sqrt{3})$, and strictly positive initial history $\varphi \equiv 1/2$, the
diagonal dissipativity assumption holds with $b = (1)$, $m = (1)$, yet there exists
$\varepsilon > 0$ such that the global solution exceeds $b_0 / m_0 + \varepsilon$ at arbitrarily
large times. -/
theorem not_eventual_boundedness_thm :
    ∃ (r b m : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (δ : Fin 1 → Fin 1 → ℝ) (hδ : IsInteractionDelay δ)
      (φ : HistorySpace δ) (x : ℝ → Fin 1 → ℝ),
      φ ∈ PosHistory δ ∧
      IsDiagonallyDissipative r A δ b m ∧
      IsGlobalDelayedLVSol r A δ hδ φ x ∧
      ∃ ε > (0 : ℝ), ∀ T > (0 : ℝ), ∃ τ ≥ T, ∃ i : Fin 1, b i / m i + ε < x τ i := by
  refine ⟨r₁, b₁, m₁, A₁, δ₁, isInteractionDelay_δ₁, φ₁, x₀,
    φ₁_mem_posHistory, isDiagonallyDissipative_witness, isGlobalDelayedLVSol_x₀, ?_⟩
  by_contra hnot; push Not at hnot
  have hbound : ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ τ ≥ T, u₀ τ ≤ 1 + ε := fun ε hε ↦ by
    obtain ⟨T, hT, hle⟩ := hnot ε hε
    exact ⟨T, hT, fun τ hτ ↦ by simpa only [b₁, m₁, x₀, div_one] using hle τ hτ 0⟩
  exact false_of_v₀_tendsto_zero (v₀_tendsto_zero_of_eventually_le hbound)

/-- Direct negation of the universal statement of `\label{thm:eventual-boundedness}` for the
delayed generalized Lotka–Volterra system. -/
theorem not_thm_eventual_boundedness :
    ¬ (∀ (n : ℕ) (r b m : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
        (δ : Fin n → Fin n → ℝ) (hδ : IsInteractionDelay δ)
        (φ : HistorySpace δ) (x : ℝ → Fin n → ℝ),
        φ ∈ PosHistory δ →
        IsDiagonallyDissipative r A δ b m →
        IsGlobalDelayedLVSol r A δ hδ φ x →
        ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ τ ≥ T, ∀ i : Fin n, x τ i ≤ b i / m i + ε) := by
  intro h
  obtain ⟨r, b, m, A, δ, hδ, φ, x, hφ, hdiss, hx, ε, hε, hgt⟩ := not_eventual_boundedness_thm
  obtain ⟨T, hT, hle⟩ := h 1 r b m A δ hδ φ x hφ hdiss hx ε hε
  obtain ⟨τ, hτ, i, hi⟩ := hgt T hT
  exact absurd (hle τ hτ i) (not_le_of_gt hi)

end Papers.arxiv_2606_20685
