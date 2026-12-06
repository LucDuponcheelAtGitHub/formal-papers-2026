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

public import Papers.arxiv_2606_20685.CommonDelay
public import Papers.arxiv_2606_20685.StabilityPrinciple
public import PaperLib.Analysis.ODE.DelayStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Critical Delays, Threshold Crossing, Numerical Scenarios, and Joint Non-Vacuity

Formalization of Sections 5.4–5.6 and Section 6 of Carlo Cattani's delayed generalized
Lotka–Volterra paper (`arXiv:2606.20685`, `4_delayed.tex`), proved under standard Lean axioms:

1. **Critical delay for a real negative mode (`\label{thm:critical-delay-real-negative}`,
   `\eqref{eq:scalar-negative-characteristic}`)**:
   - Sub-critical stability for $0 \le \delta < \pi / (2a)$.
   - Critical purely imaginary roots $\lambda = \pm i a$ at $\delta^\ast = \pi / (2a)$.
   - Implicit root-branch derivative $\mathrm{d}\lambda / \mathrm{d}\delta =
     -\lambda^2 / (1 + \lambda \delta)$ with positive crossing velocity
     $a^2 / (1 + a^2 (\delta^\ast)^2) > 0$, plus right-half-plane root entry via
     `ODE.exists_delay_root_re_pos_of_transverse_crossing`.
2. **Multidimensional sufficient condition**:
   - Modal ODE decoupling and characteristic determinant factorization for diagonalizable
     $B = \mathrm{diag}(x^\ast) A$ with eigenvalues $-a_k < 0$.
   - Local exponential/asymptotic stability for $0 \le \delta < \min_k \pi / (2 a_k)$ and
     Hopf-type stability boundary with transverse destabilization at $\delta = \pi / (2 a_k)$.
3. **Instability functional criteria**:
   - Eventual threshold safety $\Omega(x(\tau)) < \Theta$ under local asymptotic stability.
   - Linearized amplification and threshold crossing along unstable modes with
     $\nabla\Omega \cdot v \ne 0$, plus nonlinear instability (`¬ IsEquilibriumLyapunovStable`).
4. **Section 6 numerical scenarios and joint Section 3/4/5 non-vacuity witness**:
   - Exact algebraic verification of weights, threshold $\Theta = 0.25$, initial functional value
     $\Omega(0) = -0.03 < \Theta$, Scenario 1–4 parameter matrices/sign structures, Scenario 3
     linear interpolation $\tau^\ast \in (32.65, 32.66)$ and latent instability window
     $[\tau^\ast, \tau^\ast + 6)$, and a concrete non-degenerate 5-variable witness.

## Main declarations

* `Papers.arxiv_2606_20685.scalarNegModeChar`,
  `Papers.arxiv_2606_20685.forall_re_neg_scalarNegModeChar_of_lt`,
  `Papers.arxiv_2606_20685.scalarNegModeEquilibrium_asymptoticallyStable_of_lt`,
  `Papers.arxiv_2606_20685.scalarNegModeChar_at_critical_pos`,
  `Papers.arxiv_2606_20685.scalarNegModeChar_imag_root_on_Icc_iff`,
  `Papers.arxiv_2606_20685.hasDerivAt_implicit_scalarNegModeChar`,
  `Papers.arxiv_2606_20685.scalarNegModeChar_transverse_crossing`.
* `Papers.arxiv_2606_20685.linearized_commonDelay_modal_equiv`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_eq_zero_iff_of_diagonalizable`,
  `Papers.arxiv_2606_20685.multidimensional_critical_delay_stable`,
  `Papers.arxiv_2606_20685.multidimensional_critical_delay_hopf_boundary`.
* `Papers.arxiv_2606_20685.local_threshold_safety`,
  `Papers.arxiv_2606_20685.omegaGrad`,
  `Papers.arxiv_2606_20685.delay_threshold_crossing_linearized`,
  `Papers.arxiv_2606_20685.delay_threshold_crossing`.
* `Papers.arxiv_2606_20685.sec6InitOmega_eq`,
  `Papers.arxiv_2606_20685.scenario3_crossing_interp_bounds`,
  `Papers.arxiv_2606_20685.joint_sec3_4_5_nonempty_witness`.

## Source correspondence

* Source: `4_delayed.tex` (`arXiv:2606.20685`):
  - Section 5.4 (`\label{thm:critical-delay-real-negative}` L1728–1804,
    `\eqref{eq:scalar-negative-characteristic}` L1725, `\label{fig:root-crossing}` L1822–1847).
  - Section 5.5 (`\label{thm:multidimensional-critical-delay}` L1857–1893).
  - Section 5.6 (`\label{prop:local-threshold-safety}` L1942–1971,
    `\label{prop:delay-threshold-crossing}` L2020–2059).
  - Section 6 (`\Omega(0) = -0.03` L2139–2190, Scenarios 1–4 L2194–2485, Scenario 3
    interpolation L2362–2390).

## Formalization notes

No source discrepancies arise in Sections 5.4–5.6 or Section 6; see
`Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`) for the notes on
`\label{thm:eventual-boundedness}` and `\label{thm:common-delay-spectral}`.
-/

public section

namespace Papers.arxiv_2606_20685

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Critical Delay for a Real Negative Mode -/

section CriticalDelayRealNegative

/-- Scalar negative-mode characteristic function
$q_a(\delta, \lambda) = \lambda + a e^{-\lambda \delta}$ matching
`\eqref{eq:scalar-negative-characteristic}`. -/
@[expose]
noncomputable def scalarNegModeChar (a δ : ℝ) (lam : ℂ) : ℂ :=
  lam + (a : ℂ) * Complex.exp (-lam * (δ : ℂ))

/-- Definitional unfolding of `scalarNegModeChar`. -/
theorem scalarNegModeChar_def (a δ : ℝ) (lam : ℂ) :
    scalarNegModeChar a δ lam = lam + (a : ℂ) * Complex.exp (-lam * (δ : ℂ)) := rfl

/-- Reduction of `charDet` for the 1D equilibrium with $B = (-a)$ to `scalarNegModeChar`. -/
theorem charDet_scalarNegMode_eq (a δ : ℝ) (lam : ℂ) :
    charDet (Matrix.of fun _ _ : Fin 1 ↦ -a) (commonDelay (Fin 1) δ) (fun _ ↦ 1) lam =
      scalarNegModeChar a δ lam := by
  rw [charDet_def, Matrix.det_fin_one]
  simp [Matrix.sub_apply, Matrix.smul_apply, charMatrix_apply, commonDelay_apply,
    scalarNegModeChar_def, sub_neg_eq_add]

/-- Relation between `scalarNegModeChar` and `ODE.delayCharQuasipoly` for $x'(\tau) = -a x(\tau -
\delta)$. -/
theorem scalarNegModeChar_eq_neg_delayCharQuasipoly (a δ : ℝ) (lam : ℂ) :
    ODE.delayCharQuasipoly (0 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ : Fin 1 ↦ -a)
        δ lam =
      -scalarNegModeChar a δ lam := by
  rw [ODE.delayCharQuasipoly_def, Matrix.det_fin_one]
  simp only [ODE.delayCharMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_zero, zero_add, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one, Complex.ofReal_neg,
    scalarNegModeChar_def]
  ring

/-- **Sub-critical real negative mode**:
if $a > 0$ and $0 \le \delta < \pi / (2a)$, then every root $\lambda$ of
$\lambda + a e^{-\lambda\delta} = 0$ satisfies $\mathrm{Re}\,\lambda < 0$. -/
theorem forall_re_neg_scalarNegModeChar_of_lt {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 ≤ δ)
    (hδ_lt : δ < Real.pi / (2 * a)) :
    ∀ lam : ℂ, scalarNegModeChar a δ lam = 0 → lam.re < 0 := by
  intro lam hroot
  by_contra hge
  push Not at hge
  have hlam_eq : lam = -(a : ℂ) * Complex.exp (-lam * (δ : ℂ)) := by
    rw [scalarNegModeChar_def] at hroot
    linear_combination hroot
  have hnorm_lam : ‖lam‖ ≤ a := by
    have hexp_le : Real.exp (-lam.re * δ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) hδ0
    calc ‖lam‖ = ‖-(a : ℂ) * Complex.exp (-lam * (δ : ℂ))‖ := congrArg norm hlam_eq
      _ = |a| * Real.exp (-lam.re * δ) := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          simp [Complex.neg_re, Complex.mul_re]
      _ = a * Real.exp (-lam.re * δ) := by rw [abs_of_pos ha]
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hexp_le ha.le
      _ = a := mul_one a
  have him_le : |lam.im| ≤ a := (Complex.abs_im_le_norm lam).trans hnorm_lam
  have hang_lt : |lam.im * δ| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg hδ0]
    have had : a * δ < a * (Real.pi / (2 * a)) := mul_lt_mul_of_pos_left hδ_lt ha
    have hpi : a * (Real.pi / (2 * a)) = Real.pi / 2 := by field_simp [ha.ne']
    exact (mul_le_mul_of_nonneg_right him_le hδ0).trans_lt (hpi ▸ had)
  have hcos_pos : 0 < Real.cos (lam.im * δ) := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hang_lt
    exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have harg_re : (-lam * (δ : ℂ)).re = -lam.re * δ := by
    simp [Complex.neg_re, Complex.mul_re]
  have harg_im : (-lam * (δ : ℂ)).im = -(lam.im * δ) := by
    simp [Complex.neg_im, Complex.mul_im]
  have hre_eq : lam.re = -a * Real.exp (-lam.re * δ) * Real.cos (lam.im * δ) := by
    calc lam.re = (-(a : ℂ) * Complex.exp (-lam * (δ : ℂ))).re := congrArg Complex.re hlam_eq
      _ = -a * (Complex.exp (-lam * (δ : ℂ))).re := by
          simp [Complex.mul_re, Complex.neg_re]
      _ = -a * (Real.exp (-lam.re * δ) * Real.cos (-(lam.im * δ))) := by
          rw [Complex.exp_re, harg_re, harg_im]
      _ = -a * Real.exp (-lam.re * δ) * Real.cos (lam.im * δ) := by rw [Real.cos_neg]; ring
  have hre_neg : lam.re < 0 := by
    rw [hre_eq]
    have hneg : -a * Real.exp (-lam.re * δ) < 0 := by
      have : 0 < a * Real.exp (-lam.re * δ) := mul_pos ha (Real.exp_pos _)
      linarith
    exact mul_neg_of_neg_of_pos hneg hcos_pos
  linarith

/-- **Sub-critical 1D delayed Lotka–Volterra stability**: for $\dot{x}(\tau) =
x(\tau)(a - a x(\tau - \delta))$ ($a > 0$) with $0 \le \delta < \pi / (2a)$, the positive
equilibrium $x^\ast = (1)$ is locally exponentially and asymptotically stable. -/
theorem scalarNegModeEquilibrium_expStable_of_lt {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 ≤ δ)
    (hδ_lt : δ < Real.pi / (2 * a)) :
    IsEquilibriumExpStable (fun _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ -a)
      (commonDelay (Fin 1) δ) (isInteractionDelay_commonDelay hδ0) (fun _ ↦ 1) := by
  refine isEquilibriumExpStable_of_forall_charDet_re_neg (isInteractionDelay_commonDelay hδ0)
    (by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]) fun lam hlam ↦ ?_
  rw [charDet_scalarNegMode_eq] at hlam
  exact forall_re_neg_scalarNegModeChar_of_lt ha hδ0 hδ_lt lam hlam

/-- Asymptotic stability corollary for `scalarNegModeEquilibrium_expStable_of_lt`. -/
theorem scalarNegModeEquilibrium_asymptoticallyStable_of_lt {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 ≤ δ)
    (hδ_lt : δ < Real.pi / (2 * a)) :
    IsEquilibriumAsymptoticallyStable (fun _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ -a)
      (commonDelay (Fin 1) δ) (isInteractionDelay_commonDelay hδ0) (fun _ ↦ 1) :=
  isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable
    (scalarNegModeEquilibrium_expStable_of_lt ha hδ0 hδ_lt)

/-- **Critical delay purely imaginary root $+ia$**:
at $\delta^\ast = \pi / (2a)$, $\lambda = i a$ satisfies $\lambda + a e^{-\lambda \delta^\ast} =
0$. -/
theorem scalarNegModeChar_at_critical_pos {a : ℝ} (ha : 0 < a) :
    scalarNegModeChar a (Real.pi / (2 * a)) (Complex.I * (a : ℂ)) = 0 := by
  have harg : -(Complex.I * (a : ℂ)) * ((Real.pi / (2 * a) : ℝ) : ℂ) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    have hr : -(a * (Real.pi / (2 * a))) = -(Real.pi / 2) := by field_simp [ha.ne']
    rw [show -(Complex.I * (a : ℂ)) * ((Real.pi / (2 * a) : ℝ) : ℂ) =
      ((-(a * (Real.pi / (2 * a))) : ℝ) : ℂ) * Complex.I by push_cast; ring, hr]
  rw [scalarNegModeChar_def, harg, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one]
  ring

/-- **Critical delay purely imaginary root $-ia$**:
at $\delta^\ast = \pi / (2a)$, $\lambda = -i a$ satisfies $\lambda + a e^{-\lambda \delta^\ast}
= 0$. -/
theorem scalarNegModeChar_at_critical_neg {a : ℝ} (ha : 0 < a) :
    scalarNegModeChar a (Real.pi / (2 * a)) (-(Complex.I * (a : ℂ))) = 0 := by
  have harg : -(-(Complex.I * (a : ℂ))) * ((Real.pi / (2 * a) : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hr : a * (Real.pi / (2 * a)) = Real.pi / 2 := by field_simp [ha.ne']
    rw [show -(-(Complex.I * (a : ℂ))) * ((Real.pi / (2 * a) : ℝ) : ℂ) =
      ((a * (Real.pi / (2 * a)) : ℝ) : ℂ) * Complex.I by push_cast; ring, hr]
  rw [scalarNegModeChar_def, harg, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-- Separation of real and imaginary parts for purely imaginary roots $\lambda = i \omega$
(`4_delayed.tex:1752-1759`): $\lambda + a e^{-\lambda \delta} = 0$ iff $a \cos(\omega\delta) = 0$
and $\omega - a \sin(\omega\delta) = 0$. -/
theorem scalarNegModeChar_imag_root_iff_system (a δ ω : ℝ) :
    scalarNegModeChar a δ (Complex.I * (ω : ℂ)) = 0 ↔
      a * Real.cos (ω * δ) = 0 ∧ ω - a * Real.sin (ω * δ) = 0 := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (δ : ℂ)) =
      (Real.cos (ω * δ) : ℂ) - (Real.sin (ω * δ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (δ : ℂ) = ((-(ω * δ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [scalarNegModeChar_def, hexp]
  have hre_im : (Complex.I * (ω : ℂ) +
      (a : ℂ) * ((Real.cos (ω * δ) : ℂ) - (Real.sin (ω * δ) : ℂ) * Complex.I)).re =
      a * Real.cos (ω * δ) ∧
    (Complex.I * (ω : ℂ) +
      (a : ℂ) * ((Real.cos (ω * δ) : ℂ) - (Real.sin (ω * δ) : ℂ) * Complex.I)).im =
      ω - a * Real.sin (ω * δ) := by
    constructor <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring
  constructor
  · intro hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    rw [Complex.zero_re] at hre
    rw [Complex.zero_im] at him
    exact ⟨hre_im.1 ▸ hre, hre_im.2 ▸ him⟩
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · rw [Complex.zero_re]; exact hre_im.1.trans h1
    · rw [Complex.zero_im]; exact hre_im.2.trans h2

/-- Complete classification of purely imaginary roots on $0 \le \delta \le \pi / (2a)$:
$\lambda = i \omega$ solves $\lambda + a e^{-\lambda \delta} = 0$ iff $\delta = \pi / (2a)$ and
$\omega = \pm a$. -/
theorem scalarNegModeChar_imag_root_on_Icc_iff {a δ ω : ℝ} (ha : 0 < a) (hδ0 : 0 ≤ δ)
    (hδ_le : δ ≤ Real.pi / (2 * a)) :
    scalarNegModeChar a δ (Complex.I * (ω : ℂ)) = 0 ↔
      δ = Real.pi / (2 * a) ∧ (ω = a ∨ ω = -a) := by
  constructor
  · intro hz
    have hδ_eq : δ = Real.pi / (2 * a) := by
      rcases eq_or_lt_of_le hδ_le with h | hlt
      · exact h
      · exfalso
        have hlt_re := forall_re_neg_scalarNegModeChar_of_lt ha hδ0 hlt _ hz
        simp at hlt_re
    subst hδ_eq
    obtain ⟨hcos, hsin⟩ := (scalarNegModeChar_imag_root_iff_system a (Real.pi / (2 * a)) ω).mp hz
    have hcos0 : Real.cos (ω * (Real.pi / (2 * a))) = 0 :=
      (mul_eq_zero.mp hcos).resolve_left ha.ne'
    have hsq : ω ^ 2 = a ^ 2 := by
      have hω : ω = a * Real.sin (ω * (Real.pi / (2 * a))) := by linarith
      have hcs := Real.cos_sq_add_sin_sq (ω * (Real.pi / (2 * a)))
      rw [hcos0, sq, zero_mul, zero_add] at hcs
      calc ω ^ 2 = (a * Real.sin (ω * (Real.pi / (2 * a)))) ^ 2 := by conv_lhs => rw [hω]
        _ = a ^ 2 * Real.sin (ω * (Real.pi / (2 * a))) ^ 2 := mul_pow _ _ 2
        _ = a ^ 2 * 1 := by rw [hcs]
        _ = a ^ 2 := mul_one _
    exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hsq⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact scalarNegModeChar_at_critical_pos ha
    · simpa only [Complex.ofReal_neg, mul_neg] using scalarNegModeChar_at_critical_neg ha

/-- **Implicit-differentiation transversality formula (`4_delayed.tex:1778-1801`)**:
for any differentiable branch $\lambda(\delta)$ satisfying $\lambda(\delta) +
a e^{-\lambda(\delta)\delta} = 0$ near $\delta_0$ with $1 + \lambda(\delta_0)\delta_0 \ne 0$,
$\lambda'(\delta_0) = -\lambda(\delta_0)^2 / (1 + \lambda(\delta_0)\delta_0)$, and at
$(\delta^\ast, \pm i a)$ its real part equals $a^2 / (1 + a^2 (\delta^\ast)^2) > 0$. -/
theorem hasDerivAt_implicit_scalarNegModeChar {a δ₀ : ℝ} {lam : ℝ → ℂ}
    (hdiff : DifferentiableAt ℝ lam δ₀)
    (hroot : ∀ᶠ δ in 𝓝 δ₀, scalarNegModeChar a δ (lam δ) = 0)
    (hden : 1 + lam δ₀ * (δ₀ : ℂ) ≠ 0) :
    HasDerivAt lam (-(lam δ₀) ^ 2 / (1 + lam δ₀ * (δ₀ : ℂ))) δ₀ := by
  let L : ℂ := deriv lam δ₀
  have hL : HasDerivAt lam L δ₀ := hdiff.hasDerivAt
  have harg : HasDerivAt (fun δ : ℝ ↦ -lam δ * (δ : ℂ)) (-(L * (δ₀ : ℂ) + lam δ₀)) δ₀ := by
    have hid : HasDerivAt (fun δ : ℝ ↦ (δ : ℂ)) 1 δ₀ := Complex.ofRealCLM.hasDerivAt (x := δ₀)
    have hmul : HasDerivAt (fun δ : ℝ ↦ -(lam δ * (δ : ℂ))) (-(L * (δ₀ : ℂ) + lam δ₀ * 1)) δ₀ :=
      (hL.fun_mul hid).neg
    convert hmul using 1
    · ext δ; ring
    · ring
  have hexp : HasDerivAt (fun δ : ℝ ↦ Complex.exp (-lam δ * (δ : ℂ)))
      (Complex.exp (-lam δ₀ * (δ₀ : ℂ)) * (-(L * (δ₀ : ℂ) + lam δ₀))) δ₀ :=
    (Complex.hasDerivAt_exp (-lam δ₀ * (δ₀ : ℂ))).comp δ₀ harg
  have htot : HasDerivAt (fun δ ↦ scalarNegModeChar a δ (lam δ))
      (L + (a : ℂ) * (Complex.exp (-lam δ₀ * (δ₀ : ℂ)) * (-(L * (δ₀ : ℂ) + lam δ₀)))) δ₀ :=
    hL.add (hexp.const_mul (a : ℂ))
  have hzero : HasDerivAt (fun δ ↦ scalarNegModeChar a δ (lam δ)) 0 δ₀ :=
    (hasDerivAt_const δ₀ (0 : ℂ)).congr_of_eventuallyEq hroot
  have hderiv_eq := htot.unique hzero
  have hexp_eq : (a : ℂ) * Complex.exp (-lam δ₀ * (δ₀ : ℂ)) = -lam δ₀ := by
    have h0 := hroot.self_of_nhds
    rw [scalarNegModeChar_def] at h0
    linear_combination h0
  have hlin : L * (1 + lam δ₀ * (δ₀ : ℂ)) + lam δ₀ ^ 2 = 0 := by
    calc L * (1 + lam δ₀ * (δ₀ : ℂ)) + lam δ₀ ^ 2
        = L + (-lam δ₀) * (-(L * (δ₀ : ℂ) + lam δ₀)) := by ring
      _ = L + ((a : ℂ) * Complex.exp (-lam δ₀ * (δ₀ : ℂ))) *
            (-(L * (δ₀ : ℂ) + lam δ₀)) := by conv_rhs => rw [hexp_eq]
      _ = L + (a : ℂ) * (Complex.exp (-lam δ₀ * (δ₀ : ℂ)) * (-(L * (δ₀ : ℂ) + lam δ₀))) := by
          ring
      _ = 0 := hderiv_eq
  have hLeq : L = -(lam δ₀) ^ 2 / (1 + lam δ₀ * (δ₀ : ℂ)) := by
    field_simp [hden]
    linear_combination hlin
  exact hLeq ▸ hL

/-- Explicit positive crossing velocity formula at $\delta^\ast = \pi / (2a)$ and $\lambda =
\pm i a$: $\mathrm{Re}(-\lambda^2 / (1 + \lambda \delta^\ast)) =
a^2 / (1 + a^2 (\delta^\ast)^2) > 0$. -/
theorem re_transversal_velocity_critical_negMode {a : ℝ} (ha : 0 < a) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let δStar : ℝ := Real.pi / (2 * a)
    let z₀ : ℂ := ((s * a : ℝ) : ℂ) * Complex.I
    1 + z₀ * (δStar : ℂ) ≠ 0 ∧
      (-(z₀ ^ 2 / (1 + z₀ * (δStar : ℂ)))).re = a ^ 2 / (1 + a ^ 2 * δStar ^ 2) ∧
      0 < (-(z₀ ^ 2 / (1 + z₀ * (δStar : ℂ)))).re := by
  intro δStar z₀
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hden_val : 1 + z₀ * (δStar : ℂ) = 1 + ((s * a * δStar : ℝ) : ℂ) * Complex.I := by
    dsimp [z₀]; push_cast; ring
  have hden_ne : 1 + z₀ * (δStar : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hden_val] at hre
    simp at hre
  have hnormsq : Complex.normSq (1 + z₀ * (δStar : ℂ)) = 1 + a ^ 2 * δStar ^ 2 := by
    rw [hden_val, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, mul_one, zero_add]
    calc 1 + (s * a * δStar) * (s * a * δStar)
        = 1 + s ^ 2 * (a ^ 2 * δStar ^ 2) := by ring
      _ = 1 + a ^ 2 * δStar ^ 2 := by rw [hs_sq, one_mul]
  have hzsq : -(z₀ ^ 2) = ((a ^ 2 : ℝ) : ℂ) := by
    dsimp [z₀]
    calc -((((s * a : ℝ) : ℂ) * Complex.I) ^ 2)
        = -(((s * a : ℝ) : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = ((s * a : ℝ) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((s ^ 2 * a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = ((a ^ 2 : ℝ) : ℂ) := by rw [hs_sq, one_mul]
  have hre : (-(z₀ ^ 2 / (1 + z₀ * (δStar : ℂ)))).re = a ^ 2 / (1 + a ^ 2 * δStar ^ 2) := by
    have hmul_conj : (1 + z₀ * (δStar : ℂ)) * starRingEnd ℂ (1 + z₀ * (δStar : ℂ)) =
        ((1 + a ^ 2 * δStar ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, hnormsq]
    have hden_norm : ((1 + a ^ 2 * δStar ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hdiv_eq : -(z₀ ^ 2 / (1 + z₀ * (δStar : ℂ))) =
        (((a ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (1 + z₀ * (δStar : ℂ))) *
          (((1 + a ^ 2 * δStar ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← neg_div, hzsq, Complex.ofReal_inv]
      apply (mul_left_inj' hden_ne).mp
      calc (((a ^ 2 : ℝ) : ℂ) / (1 + z₀ * (δStar : ℂ))) * (1 + z₀ * (δStar : ℂ))
          = ((a ^ 2 : ℝ) : ℂ) := div_mul_cancel₀ _ hden_ne
        _ = ((a ^ 2 : ℝ) : ℂ) * (((1 + z₀ * (δStar : ℂ)) * starRingEnd ℂ (1 + z₀ * (δStar : ℂ))) *
              ((1 + a ^ 2 * δStar ^ 2 : ℝ) : ℂ)⁻¹) := by
            rw [hmul_conj, mul_inv_cancel₀ hden_norm, mul_one]
        _ = (((a ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (1 + z₀ * (δStar : ℂ))) *
              ((1 + a ^ 2 * δStar ^ 2 : ℝ) : ℂ)⁻¹ * (1 + z₀ * (δStar : ℂ)) := by ring
    have hconj_re : (starRingEnd ℂ (1 + ((s * a * δStar : ℝ) : ℂ) * Complex.I)).re = 1 := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [hdiv_eq, Complex.re_mul_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hden_val, hconj_re, mul_one, div_eq_mul_inv]
  exact ⟨hden_ne, hre, hre ▸ div_pos (sq_pos_of_pos ha) (by positivity)⟩

/-- **Transverse crossing and right-half-plane root emergence**: for every $\varepsilon > 0$,
there exists
$\delta \in (\pi / (2a), \pi / (2a) + \varepsilon)$ at which $\lambda + a e^{-\lambda\delta} = 0$
admits a root $\lambda$ with $\mathrm{Re}\,\lambda > 0$. -/
theorem scalarNegModeChar_transverse_crossing {a : ℝ} (ha : 0 < a) :
    ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (Real.pi / (2 * a)) (Real.pi / (2 * a) + ε),
      ∃ lam : ℂ, 0 < lam.re ∧ scalarNegModeChar a δ lam = 0 := by
  intro ε hε
  let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ -a
  let δStar : ℝ := Real.pi / (2 * a)
  let z₀ : ℂ := Complex.I * (a : ℂ)
  let dz : ℂ := -(1 + z₀ * (δStar : ℂ))
  let dτ : ℂ := -(z₀ ^ 2)
  have heq_fn : ∀ δ z, ODE.delayCharQuasipoly A0 B0 δ z = -scalarNegModeChar a δ z :=
    fun δ z ↦ scalarNegModeChar_eq_neg_delayCharQuasipoly a δ z
  have hq_zero : ODE.delayCharQuasipoly A0 B0 δStar z₀ = 0 := by
    rw [heq_fn, scalarNegModeChar_at_critical_pos ha, neg_zero]
  have hexp_z : (a : ℂ) * Complex.exp (-z₀ * (δStar : ℂ)) = -z₀ := by
    have h0 := scalarNegModeChar_at_critical_pos ha
    rw [scalarNegModeChar_def] at h0
    linear_combination h0
  have hq_z : HasDerivAt (ODE.delayCharQuasipoly A0 B0 δStar) dz z₀ := by
    have hfn : ODE.delayCharQuasipoly A0 B0 δStar =
        fun z : ℂ ↦ -(z + (a : ℂ) * Complex.exp (-z * (δStar : ℂ))) :=
      funext fun z ↦ heq_fn δStar z
    rw [hfn]
    have h_inner : HasDerivAt (fun z : ℂ ↦ -z * (δStar : ℂ)) (-1 * (δStar : ℂ)) z₀ :=
      (hasDerivAt_id z₀).neg.mul_const (δStar : ℂ)
    have h_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (δStar : ℂ)))
        (Complex.exp (-z₀ * (δStar : ℂ)) * (-1 * (δStar : ℂ))) z₀ :=
      (Complex.hasDerivAt_exp (-z₀ * (δStar : ℂ))).comp z₀ h_inner
    have hd := ((hasDerivAt_id z₀).add (h_exp.const_mul (a : ℂ))).neg
    refine hd.congr_deriv ?_
    calc -(1 + (a : ℂ) * (Complex.exp (-z₀ * (δStar : ℂ)) * (-1 * (δStar : ℂ))))
        = -(1 + ((a : ℂ) * Complex.exp (-z₀ * (δStar : ℂ))) * (-1 * (δStar : ℂ))) := by ring
      _ = -(1 + (-z₀) * (-1 * (δStar : ℂ))) := by rw [hexp_z]
      _ = dz := by dsimp [dz]; ring
  have hq_τ : HasDerivAt (fun δ ↦ ODE.delayCharQuasipoly A0 B0 δ z₀) dτ δStar := by
    have hfn : (fun δ : ℝ ↦ ODE.delayCharQuasipoly A0 B0 δ z₀) =
        fun δ : ℝ ↦ -(z₀ + (a : ℂ) * Complex.exp (-z₀ * (δ : ℂ))) :=
      funext fun δ ↦ heq_fn δ z₀
    rw [hfn]
    have h_inner : HasDerivAt (fun δ : ℝ ↦ -z₀ * (δ : ℂ)) (-z₀ * 1) δStar :=
      (Complex.ofRealCLM.hasDerivAt (x := δStar)).const_mul (-z₀)
    have h_exp : HasDerivAt (fun δ : ℝ ↦ Complex.exp (-z₀ * (δ : ℂ)))
        (Complex.exp (-z₀ * (δStar : ℂ)) * (-z₀ * 1)) δStar :=
      (Complex.hasDerivAt_exp (-z₀ * (δStar : ℂ))).comp δStar h_inner
    have hd := ((hasDerivAt_const δStar z₀).add (h_exp.const_mul (a : ℂ))).neg
    refine hd.congr_deriv ?_
    calc -(0 + (a : ℂ) * (Complex.exp (-z₀ * (δStar : ℂ)) * (-z₀ * 1)))
        = -(((a : ℂ) * Complex.exp (-z₀ * (δStar : ℂ))) * (-z₀)) := by ring
      _ = -((-z₀) * (-z₀)) := by rw [hexp_z]
      _ = dτ := by dsimp [dτ]; ring
  have hvel := re_transversal_velocity_critical_negMode ha 1 (Or.inl rfl)
  have hz₀_eq : (((1 * a : ℝ) : ℂ) * Complex.I) = z₀ := by simp [z₀, mul_comm]
  rw [hz₀_eq] at hvel
  have hdz_ne : dz ≠ 0 := neg_ne_zero.mpr hvel.1
  have hcross : 0 < (-(dτ / dz)).re := by
    have hquot : -(dτ / dz) = -(z₀ ^ 2 / (1 + z₀ * (δStar : ℂ))) := by
      dsimp [dτ, dz]; rw [neg_div_neg_eq]
    rw [hquot]
    exact hvel.2.2
  obtain ⟨δ, hδ_Ioo, lam, hlam_re, hlam_q⟩ :=
    ODE.exists_delay_root_re_pos_of_transverse_crossing hq_z hq_τ hq_zero hdz_ne hcross ε hε
  rw [heq_fn, neg_eq_zero] at hlam_q
  exact ⟨δ, hδ_Ioo, lam, hlam_re, hlam_q⟩

/-- Super-critical instability of the 1D logistic equilibrium $\dot{x} = x(a - a x(\tau - \delta))$
for delays $\delta > \pi / (2a)$ arbitrarily close to $\delta^\ast = \pi / (2a)$. -/
theorem scalarNegModeEquilibrium_unstable_beyond_critical {a : ℝ} (ha : 0 < a) :
    ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (Real.pi / (2 * a)) (Real.pi / (2 * a) + ε),
      ∃ hδ : IsInteractionDelay (commonDelay (Fin 1) δ),
        ¬ IsEquilibriumLyapunovStable (fun _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ -a)
          (commonDelay (Fin 1) δ) hδ (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨δ, hδ_Ioo, lam, hlam_re, hlam_q⟩ := scalarNegModeChar_transverse_crossing ha ε hε
  have hδ_nn : 0 ≤ δ := by
    have : 0 < Real.pi / (2 * a) := div_pos Real.pi_pos (by positivity)
    linarith [hδ_Ioo.1]
  have hδ : IsInteractionDelay (commonDelay (Fin 1) δ) := isInteractionDelay_commonDelay hδ_nn
  refine ⟨δ, hδ_Ioo, hδ, not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ
    (by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]) ⟨lam, ?_, hlam_re⟩⟩
  rw [charDet_scalarNegMode_eq]
  exact hlam_q

end CriticalDelayRealNegative

/-! ### 2. Multidimensional Critical-Delay Condition
-/

section MultidimensionalCriticalDelay

/-- **Modal decomposition (`4_delayed.tex:1878-1883`)**: if $P$ diagonalizes
$B = \mathrm{diag}(x^\ast) A$ as $P B P^{-1} = \mathrm{diag}(-a_k)$, then $u$ solves the
common-delay linearized system $\dot{u}(\tau) = B u(\tau - \delta)$ iff the modal coordinates
$y(\tau) = P u(\tau)$ satisfy the decoupled scalar equations $\dot{y}_k(\tau) = -a_k y_k(\tau -
\delta)$. -/
theorem linearized_commonDelay_modal_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ℝ) (xStar : ι → ℝ) {P : Matrix ι ι ℝ} (hP : IsUnit P)
    {a : ι → ℝ} (hdiag : P * (Matrix.diagonal xStar * A) * P⁻¹ = Matrix.diagonal (fun k ↦ -a k))
    (u : ℝ → ι → ℝ) (τ : ℝ) :
    HasDerivAt u ((Matrix.diagonal xStar * A) *ᵥ u (τ - δ)) τ ↔
      ∀ k : ι, HasDerivAt (fun t ↦ (P *ᵥ u t) k) (-a k * (P *ᵥ u (τ - δ)) k) τ := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let B : Matrix ι ι ℝ := Matrix.diagonal xStar * A
  let L_P : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  let L_Pinv : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.mulVecLin P⁻¹).toContinuousLinearMap
  have hPB : ∀ v : ι → ℝ, P *ᵥ (B *ᵥ v) = fun k ↦ -a k * (P *ᵥ v) k := fun v ↦ by
    calc P *ᵥ (B *ᵥ v)
        = (P * B) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (P * B * 1) *ᵥ v := by rw [Matrix.mul_one]
      _ = (P * B * (P⁻¹ * P)) *ᵥ v := by rw [Matrix.nonsing_inv_mul P hdetP]
      _ = ((P * B * P⁻¹) * P) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k ↦ -a k) *ᵥ (P *ᵥ v) := by rw [hdiag, Matrix.mulVec_mulVec]
      _ = fun k ↦ -a k * (P *ᵥ v) k := funext fun k ↦ Matrix.mulVec_diagonal _ _ k
  have hPinvP : ∀ v : ι → ℝ, P⁻¹ *ᵥ (P *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdetP, Matrix.one_mulVec]
  constructor
  · intro hu k
    have hcomp := L_P.hasFDerivAt.comp_hasDerivAt τ hu
    have hd := (hasDerivAt_pi.mp hcomp) k
    have hderiv_k : L_P (B *ᵥ u (τ - δ)) k = -a k * (P *ᵥ u (τ - δ)) k := by
      change (P *ᵥ (B *ᵥ u (τ - δ))) k = -a k * (P *ᵥ u (τ - δ)) k
      rw [hPB]
    exact hd.congr_deriv hderiv_k
  · intro hy
    have hvec : HasDerivAt (fun t ↦ P *ᵥ u t) (fun k ↦ -a k * (P *ᵥ u (τ - δ)) k) τ :=
      hasDerivAt_pi.mpr hy
    have hcomp := L_Pinv.hasFDerivAt.comp_hasDerivAt τ hvec
    have hfun : (⇑L_Pinv ∘ fun t ↦ P *ᵥ u t) = u := funext fun t ↦ hPinvP (u t)
    have hderiv_val : L_Pinv (fun k ↦ -a k * (P *ᵥ u (τ - δ)) k) = B *ᵥ u (τ - δ) := by
      dsimp [L_Pinv]
      rw [← hPB (u (τ - δ)), hPinvP (B *ᵥ u (τ - δ))]
    rwa [hfun, hderiv_val] at hcomp

/-- When $P B P^{-1} = \mathrm{diag}(-a_k)$ with $P$ invertible, the eigenvalues of $B$ over
$\mathbb{C}$ are precisely $\{-a_k : k \in \iota\}$ and the common-delay characteristic roots
are precisely the union of the scalar modal roots $\lambda + a_k e^{-\lambda\delta} = 0$. -/
theorem charDet_commonDelay_eq_zero_iff_of_diagonalizable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ℝ) (xStar : ι → ℝ) {P : Matrix ι ι ℝ} (hP : IsUnit P)
    {a : ι → ℝ} (hdiag : P * (Matrix.diagonal xStar * A) * P⁻¹ = Matrix.diagonal (fun k ↦ -a k)) :
    (∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ↔
        ∃ k : ι, ρ = (-a k : ℂ)) ∧
      (∀ lam : ℂ, charDet A (commonDelay ι δ) xStar lam = 0 ↔
        ∃ k : ι, scalarNegModeChar (a k) δ lam = 0) := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Pℂ : Matrix ι ι ℂ := P.map (algebraMap ℝ ℂ)
  let Pinvℂ : Matrix ι ι ℂ := P⁻¹.map (algebraMap ℝ ℂ)
  have hPPinv : Pℂ * Pinvℂ = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv P hdetP]
    exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
  have hdet_mul : Pℂ.det * Pinvℂ.det = 1 := by
    rw [← Matrix.det_mul, hPPinv, Matrix.det_one]
  have hdet_ne₁ : Pℂ.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  have hdet_ne₂ : Pinvℂ.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
  have heig : ∀ ρ : ℂ,
      Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ↔
        ∃ k : ι, ρ = (-a k : ℂ) := by
    intro ρ
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    have hmat_id : Matrix.scalar ι ρ - (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ) =
        ρ • (1 : Matrix ι ι ℂ) - (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hmat_id]
    have hconj : Pℂ * (ρ • (1 : Matrix ι ι ℂ) -
          (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ)) * Pinvℂ =
        ρ • (1 : Matrix ι ι ℂ) - Matrix.diagonal (fun k ↦ (-a k : ℂ)) := by
      have h1 : Pℂ * (ρ • (1 : Matrix ι ι ℂ)) * Pinvℂ = ρ • (1 : Matrix ι ι ℂ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPPinv]
      have h2 : Pℂ * ((Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ)) * Pinvℂ =
          Matrix.diagonal (fun k ↦ (-a k : ℂ)) := by
        calc Pℂ * ((Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ)) * Pinvℂ
            = (P * (Matrix.diagonal xStar * A) * P⁻¹).map (algebraMap ℝ ℂ) := by
              simp only [Pℂ, Pinvℂ, ← Matrix.map_mul, Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k ↦ -a k)).map (algebraMap ℝ ℂ) := by rw [hdiag]
          _ = Matrix.diagonal (fun k ↦ (-a k : ℂ)) := by
              ext i j
              simp only [Matrix.map_apply, Matrix.diagonal_apply, Complex.coe_algebraMap]
              split_ifs <;> simp
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    have hdet_eq : (Pℂ * (ρ • (1 : Matrix ι ι ℂ) -
          (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ)) * Pinvℂ).det =
        Pℂ.det * (ρ • (1 : Matrix ι ι ℂ) -
          (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ)).det * Pinvℂ.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    rw [hconj] at hdet_eq
    have hdiag_mat : ρ • (1 : Matrix ι ι ℂ) - Matrix.diagonal (fun k ↦ (-a k : ℂ)) =
        Matrix.diagonal (fun k ↦ ρ - (-a k : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [hdiag_mat, Matrix.det_diagonal] at hdet_eq
    constructor
    · intro hdet0
      rw [hdet0, mul_zero, zero_mul] at hdet_eq
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hdet_eq
      exact ⟨k, sub_eq_zero.mp hk⟩
    · rintro ⟨k, rfl⟩
      have hprod0 : (∏ j : ι, ((-a k : ℂ) - (-a j : ℂ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
      rw [hprod0] at hdet_eq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hdet_eq.symm).resolve_right hdet_ne₂)).resolve_left
        hdet_ne₁
  refine ⟨heig, fun lam ↦ ?_⟩
  rw [charDet_commonDelay_eq_zero_iff_exists_mul_exp]
  constructor
  · rintro ⟨ρ, hρ, hlam⟩
    obtain ⟨k, rfl⟩ := (heig ρ).mp hρ
    refine ⟨k, ?_⟩
    rw [scalarNegModeChar_def]
    have h1 : Complex.exp (lam * (δ : ℂ)) * Complex.exp (-lam * (δ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc lam + (a k : ℂ) * Complex.exp (-lam * (δ : ℂ))
        = lam + (-((-a k : ℂ))) * Complex.exp (-lam * (δ : ℂ)) := by ring
      _ = lam + (-(lam * Complex.exp (lam * (δ : ℂ)))) * Complex.exp (-lam * (δ : ℂ)) := by
          rw [hlam]
      _ = lam - lam * (Complex.exp (lam * (δ : ℂ)) * Complex.exp (-lam * (δ : ℂ))) := by ring
      _ = 0 := by rw [h1, mul_one, sub_self]
  · rintro ⟨k, hk⟩
    rw [scalarNegModeChar_def] at hk
    refine ⟨(-a k : ℂ), (heig _).mpr ⟨k, rfl⟩, ?_⟩
    have h1 : Complex.exp (-lam * (δ : ℂ)) * Complex.exp (lam * (δ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc lam * Complex.exp (lam * (δ : ℂ))
        = (lam + (a k : ℂ) * Complex.exp (-lam * (δ : ℂ)) -
            (a k : ℂ) * Complex.exp (-lam * (δ : ℂ))) * Complex.exp (lam * (δ : ℂ)) := by ring
      _ = -(a k : ℂ) * (Complex.exp (-lam * (δ : ℂ)) * Complex.exp (lam * (δ : ℂ))) := by
          rw [hk, zero_sub]; ring
      _ = (-a k : ℂ) := by rw [h1, mul_one]

/-- **Multidimensional critical delay stability**:
if $r + A x^\ast = 0$, $B = \mathrm{diag}(x^\ast) A$ is diagonalizable with real negative
eigenvalues $-a_k$ ($a_k > 0$), and $0 \le \delta < \min_k \frac{\pi}{2 a_k}$, then every
characteristic root has negative real part and $x^\ast$ is locally exponentially and asymptotically
stable. -/
theorem multidimensional_critical_delay_stable {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    {P : Matrix ι ι ℝ} (hP : IsUnit P) {a : ι → ℝ} (ha : ∀ k : ι, 0 < a k)
    (hdiag : P * (Matrix.diagonal xStar * A) * P⁻¹ = Matrix.diagonal (fun k ↦ -a k))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_lt : δ < Finset.univ.inf' Finset.univ_nonempty fun k ↦ Real.pi / (2 * a k)) :
    (∀ lam : ℂ, charDet A (commonDelay ι δ) xStar lam = 0 → lam.re < 0) ∧
      IsEquilibriumExpStable r A (commonDelay ι δ) (isInteractionDelay_commonDelay hδ0) xStar ∧
      IsEquilibriumAsymptoticallyStable r A (commonDelay ι δ)
        (isInteractionDelay_commonDelay hδ0) xStar := by
  have hroots : ∀ lam : ℂ, charDet A (commonDelay ι δ) xStar lam = 0 → lam.re < 0 := by
    intro lam hlam
    obtain ⟨k, hk⟩ :=
      ((charDet_commonDelay_eq_zero_iff_of_diagonalizable A δ xStar hP hdiag).2 lam).mp hlam
    have hlt_k : δ < Real.pi / (2 * a k) :=
      lt_of_lt_of_le hδ_lt (Finset.inf'_le (f := fun j ↦ Real.pi / (2 * a j)) (Finset.mem_univ k))
    exact forall_re_neg_scalarNegModeChar_of_lt (ha k) hδ0 hlt_k lam hk
  have hexp := isEquilibriumExpStable_of_forall_charDet_re_neg
    (isInteractionDelay_commonDelay hδ0) hr hroots
  exact ⟨hroots, hexp, isEquilibriumAsymptoticallyStable_of_isEquilibriumExpStable hexp⟩

/-- Interior-equilibrium wrapper for `multidimensional_critical_delay_stable`. -/
theorem multidimensional_critical_delay_stable_of_interior {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ}
    (hx : IsInteriorEquilibrium r A xStar) {P : Matrix ι ι ℝ} (hP : IsUnit P) {a : ι → ℝ}
    (ha : ∀ k : ι, 0 < a k)
    (hdiag : P * (Matrix.diagonal xStar * A) * P⁻¹ = Matrix.diagonal (fun k ↦ -a k))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_lt : δ < Finset.univ.inf' Finset.univ_nonempty fun k ↦ Real.pi / (2 * a k)) :
    IsEquilibriumAsymptoticallyStable r A (commonDelay ι δ)
      (isInteractionDelay_commonDelay hδ0) xStar :=
  (multidimensional_critical_delay_stable
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hP ha hdiag hδ0 hδ_lt).2.2

/-- **Hopf-type critical boundary**: if
$\delta = \pi / (2 a_k)$ for some real negative mode $-a_k$ of diagonalizable
$B = \mathrm{diag}(x^\ast) A$, then $\lambda = \pm i a_k$ are purely imaginary characteristic roots
and for every $\varepsilon > 0$ there exists $\delta' \in (\delta, \delta + \varepsilon)$ at
which an unstable root enters $\mathrm{Re}\,\lambda > 0$ and $x^\ast$ fails Lyapunov stability. -/
theorem multidimensional_critical_delay_hopf_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hr : r + A *ᵥ xStar = 0)
    {P : Matrix ι ι ℝ} (hP : IsUnit P) {a : ι → ℝ}
    (hdiag : P * (Matrix.diagonal xStar * A) * P⁻¹ = Matrix.diagonal (fun k ↦ -a k))
    (k : ι) (hk : 0 < a k) :
    let δ : ℝ := Real.pi / (2 * a k)
    charDet A (commonDelay ι δ) xStar (Complex.I * (a k : ℂ)) = 0 ∧
      charDet A (commonDelay ι δ) xStar (-(Complex.I * (a k : ℂ))) = 0 ∧
      ∀ ε > (0 : ℝ), ∃ δ' ∈ Ioo δ (δ + ε), ∃ hδ' : IsInteractionDelay (commonDelay ι δ'),
        (∃ lam : ℂ, 0 < lam.re ∧ charDet A (commonDelay ι δ') xStar lam = 0) ∧
        ¬ IsEquilibriumLyapunovStable r A (commonDelay ι δ') hδ' xStar := by
  intro δ
  refine ⟨?_, ?_, ?_⟩
  · exact ((charDet_commonDelay_eq_zero_iff_of_diagonalizable A δ xStar hP hdiag).2 _).mpr
      ⟨k, scalarNegModeChar_at_critical_pos hk⟩
  · exact ((charDet_commonDelay_eq_zero_iff_of_diagonalizable A δ xStar hP hdiag).2 _).mpr
      ⟨k, scalarNegModeChar_at_critical_neg hk⟩
  · intro ε hε
    obtain ⟨δ', hδ'_Ioo, lam, hlam_re, hlam_q⟩ :=
      scalarNegModeChar_transverse_crossing hk ε hε
    have hδ'_nn : 0 ≤ δ' := by
      have : 0 < δ := div_pos Real.pi_pos (by positivity)
      linarith [hδ'_Ioo.1]
    have hδ' : IsInteractionDelay (commonDelay ι δ') := isInteractionDelay_commonDelay hδ'_nn
    have hroot : charDet A (commonDelay ι δ') xStar lam = 0 :=
      ((charDet_commonDelay_eq_zero_iff_of_diagonalizable A δ' xStar hP hdiag).2 lam).mpr
        ⟨k, hlam_q⟩
    exact ⟨δ', hδ'_Ioo, hδ', ⟨lam, hlam_re, hroot⟩,
      not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ' hr ⟨lam, hroot, hlam_re⟩⟩

end MultidimensionalCriticalDelay

/-! ### 3. Instability Functional Safety and Threshold Crossing
(`prop:local-threshold-safety`, `prop:delay-threshold-crossing`) -/

section ThresholdFunctionalResults

/-- General continuous-functional version of `\label{prop:local-threshold-safety}`: if $x^\ast$
is locally asymptotically stable and $\Omega(x^\ast) < \Theta$ for a continuous functional
$\Omega$, there exist an open sub-threshold neighborhood $U$ of $x^\ast$ and $\eta_0 > 0$ such
that every initial history $\varphi$ within $\eta_0$ of $x^\ast$ has a global solution and every
global solution satisfies $x(\tau) \in U$ and $\Omega(x(\tau)) < \Theta$ eventually. -/
theorem local_threshold_safety_of_continuous {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {xStar : ι → ℝ}
    (hstab : IsEquilibriumAsymptoticallyStable r A δ hδ xStar)
    {Ω : (ι → ℝ) → ℝ} (hΩ : Continuous Ω) {Θ : ℝ} (hlt : Ω xStar < Θ) :
    ∃ U : Set (ι → ℝ), xStar ∈ U ∧ IsOpen U ∧ (∀ x ∈ U, Ω x < Θ) ∧
      ∃ η₀ > (0 : ℝ), ∀ φ : HistorySpace δ, ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
        (∃ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x) ∧
          ∀ x : ℝ → ι → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x →
            ∃ T ≥ (0 : ℝ), ∀ τ ≥ T, x τ ∈ U ∧ Ω (x τ) < Θ := by
  let U : Set (ι → ℝ) := Ω ⁻¹' Iio Θ
  have hU_open : IsOpen U := isOpen_Iio.preimage hΩ
  have hxStar_U : xStar ∈ U := hlt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open xStar hxStar_U
  obtain ⟨η₁, hη₁, hex_bd⟩ := hstab.1 ε hε
  obtain ⟨η₂, hη₂, htend⟩ := hstab.2
  refine ⟨U, hxStar_U, hU_open, fun _ hx ↦ hx, min η₁ η₂, lt_min hη₁ hη₂, fun φ hφ ↦ ?_⟩
  refine ⟨(hex_bd φ (hφ.trans_le (min_le_left _ _))).1, fun x hx ↦ ?_⟩
  have hlim : Tendsto x atTop (𝓝 xStar) := htend φ (hφ.trans_le (min_le_right _ _)) x hx
  have hev : ∀ᶠ τ : ℝ in atTop, x τ ∈ U := hlim.eventually (hU_open.mem_nhds hxStar_U)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T₀ 0, le_max_right _ _, fun τ hτ ↦ ?_⟩
  have hmem := hT₀ τ (le_trans (le_max_left _ _) hτ)
  exact ⟨hmem, hmem⟩

/-- **Local threshold safety**: if $x^\ast$ is locally
asymptotically stable for the five-variable system and $\Omega(x^\ast) < \Theta$, then there
exists an open sub-threshold neighborhood $U$ of $x^\ast$ and $\eta_0 > 0$ such that every
solution from $\|\varphi - x^\ast\| < \eta_0$ stays in $U$ and satisfies $\Omega(x(\tau)) <
\Theta$ for all sufficiently large $\tau$. -/
theorem local_threshold_safety {r : Fin 5 → ℝ} {A : Matrix (Fin 5) (Fin 5) ℝ}
    {δ : Fin 5 → Fin 5 → ℝ} (hδ : IsInteractionDelay δ) {xStar : Fin 5 → ℝ}
    (hstab : IsEquilibriumAsymptoticallyStable r A δ hδ xStar) {α β γ η μ Θ : ℝ}
    (hlt : instabilityFunctional α β γ η μ xStar < Θ) :
    ∃ U : Set (Fin 5 → ℝ), xStar ∈ U ∧ IsOpen U ∧
      (∀ x ∈ U, instabilityFunctional α β γ η μ x < Θ) ∧
      ∃ η₀ > (0 : ℝ), ∀ φ : HistorySpace δ, ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
        (∃ x : ℝ → Fin 5 → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x) ∧
          ∀ x : ℝ → Fin 5 → ℝ, IsGlobalDelayedLVSol r A δ hδ φ x →
            ∃ T ≥ (0 : ℝ), ∀ τ ≥ T,
              x τ ∈ U ∧ instabilityFunctional α β γ η μ (x τ) < Θ :=
  local_threshold_safety_of_continuous hδ hstab (continuous_instabilityFunctional α β γ η μ) hlt

/-- Gradient vector $\nabla\Omega = (\alpha, \beta, \gamma, -\eta, -\mu)$ of the structural
instability functional (`4_delayed.tex:2002-2005`). -/
@[expose]
def omegaGrad (α β γ η μ : ℝ) : Fin 5 → ℝ :=
  civState α β γ (-η) (-μ)

/-- Definitional unfolding of `omegaGrad`. -/
theorem omegaGrad_def (α β γ η μ : ℝ) : omegaGrad α β γ η μ = civState α β γ (-η) (-μ) := rfl

/-- Exact inner-product representation $\Omega(x) = \nabla\Omega \cdot x$. -/
theorem instabilityFunctional_eq_dotProduct (α β γ η μ : ℝ) (x : Fin 5 → ℝ) :
    instabilityFunctional α β γ η μ x = dotProduct (omegaGrad α β γ η μ) x := by
  simp only [instabilityFunctional_def, omegaGrad_def, dotProduct, Fin.sum_univ_five,
    civState_zero, civState_one, civState_two, civState_three, civState_four]
  ring

/-- **Linearized mode amplification for `\label{prop:delay-threshold-crossing}`**:
given an unstable characteristic root $\lambda$ ($\mathrm{Re}\,\lambda > 0$) with eigenvector $v$
satisfying $\sum_i (\nabla\Omega)_i v_i \ne 0$, for every perturbation tolerance $\eta_0 > 0$
there exist a real solution $u(\tau)$ of the linearized equation with initial history norm
$<\eta_0$ and a divergent time sequence $\tau_k \to \infty$ along which $\Omega(u(\tau_k)) \to
+\infty$ linearly in $\|u(\tau_k)\|$. -/
theorem delay_threshold_crossing_linearized {A : Matrix (Fin 5) (Fin 5) ℝ}
    {δ : Fin 5 → Fin 5 → ℝ} (hδ : IsInteractionDelay δ) {xStar : Fin 5 → ℝ} {lam : ℂ}
    (hre : 0 < lam.re) {v : Fin 5 → ℂ}
    (hker : (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - charMatrix A δ xStar lam) *ᵥ v = 0)
    {α β γ η μ : ℝ} (hproj : ∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * v i ≠ 0)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (u : ℝ → Fin 5 → ℝ) (seq : ℕ → ℝ) (c_proj : ℝ),
      0 < c_proj ∧
      (∀ τ : ℝ, HasDerivAt u (delayedLVLinearPathOp A δ xStar (ODE.historySegment u τ)) τ) ∧
      (∀ s ∈ Icc (-maxDelay δ) 0, ‖u s‖ < η₀) ∧
      Tendsto seq atTop atTop ∧
      (∀ k : ℕ, 0 ≤ seq k ∧
        c_proj * ‖u (seq k)‖ ≤ instabilityFunctional α β γ η μ (u (seq k))) ∧
      Tendsto (fun k ↦ instabilityFunctional α β γ η μ (u (seq k))) atTop atTop := by
  let L : ℂ := ∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * v i
  let w : Fin 5 → ℂ := starRingEnd ℂ L • v
  have hw_ker : (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - charMatrix A δ xStar lam) *ᵥ w = 0 := by
    rw [Matrix.mulVec_smul, hker, smul_zero]
  have hw_sol := (expMode_solves_iff_charMatrix_mulVec_eq_zero A δ xStar lam w).mpr hw_ker
  have hLw : (∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * w i) = ((‖L‖ ^ 2 : ℝ) : ℂ) := by
    calc (∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * w i)
        = starRingEnd ℂ L * ∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [w, Pi.smul_apply, smul_eq_mul]; ring
      _ = L * starRingEnd ℂ L := by dsimp [L]; ring
      _ = ((‖L‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
  let u₀ : ℝ → Fin 5 → ℝ := fun τ i ↦ (Complex.exp (lam * (τ : ℂ)) * w i).re
  let M_w : ℝ := ‖w‖ + 1
  have hMw_pos : 0 < M_w := by positivity
  let M_hist : ℝ := (M_w * Real.exp (lam.re * maxDelay δ)) + 1
  have hMhist_pos : 0 < M_hist := by positivity
  let s : ℝ := η₀ / (2 * M_hist)
  have hs_pos : 0 < s := div_pos hη₀ (by positivity)
  let u : ℝ → Fin 5 → ℝ := fun τ ↦ s • u₀ τ
  have hu₀_bd : ∀ τ : ℝ, ‖u₀ τ‖ ≤ ‖w‖ * Real.exp (lam.re * τ) := fun τ ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg w) (Real.exp_pos _).le)).mpr
      fun i ↦ ?_
    change |(Complex.exp (lam * (τ : ℂ)) * w i).re| ≤ ‖w‖ * Real.exp (lam.re * τ)
    have hexp_norm : ‖Complex.exp (lam * (τ : ℂ))‖ = Real.exp (lam.re * τ) := by
      rw [Complex.norm_exp]; simp
    calc |(Complex.exp (lam * (τ : ℂ)) * w i).re|
        ≤ ‖Complex.exp (lam * (τ : ℂ)) * w i‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.exp (lam * (τ : ℂ))‖ * ‖w i‖ := norm_mul _ _
      _ ≤ Real.exp (lam.re * τ) * ‖w‖ := by
          rw [hexp_norm]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (Real.exp_pos _).le
      _ = ‖w‖ * Real.exp (lam.re * τ) := mul_comm _ _
  have hu_deriv : ∀ τ : ℝ,
      HasDerivAt u (delayedLVLinearPathOp A δ xStar (ODE.historySegment u τ)) τ := by
    intro τ
    have hu₀_deriv : HasDerivAt u₀
        (delayedLVLinearPathOp A δ xStar (ODE.historySegment u₀ τ)) τ := by
      rw [hasDerivAt_pi]; intro i
      have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hw_sol τ i)
      refine hc.congr_deriv ?_
      simp [u₀, delayedLVLinearPathOp_apply, ODE.historySegment_apply, sub_eq_add_neg,
        Complex.re_sum]
    have hsm := hu₀_deriv.const_smul s
    refine hsm.congr_deriv ?_
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, delayedLVLinearPathOp_apply, ODE.historySegment_apply,
      u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hu_hist : ∀ t ∈ Icc (-maxDelay δ) 0, ‖u t‖ < η₀ := fun t ht ↦ by
    have hexp_le : Real.exp (lam.re * t) ≤ Real.exp (lam.re * maxDelay δ) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hre.le)
      linarith [ht.2, maxDelay_nonneg hδ]
    have hbd : ‖u₀ t‖ < M_hist := by
      calc ‖u₀ t‖ ≤ ‖w‖ * Real.exp (lam.re * t) := hu₀_bd t
        _ ≤ M_w * Real.exp (lam.re * maxDelay δ) :=
            mul_le_mul (by linarith [norm_nonneg w]) hexp_le (Real.exp_pos _).le hMw_pos.le
        _ < M_hist := by dsimp [M_hist]; linarith
    calc ‖u t‖ = s * ‖u₀ t‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      _ < s * M_hist := mul_lt_mul_of_pos_left hbd hs_pos
      _ = η₀ / 2 := by dsimp [s]; field_simp [hMhist_pos.ne']
      _ < η₀ := by linarith
  let T : ℝ := if lam.im = 0 then 1 else 2 * Real.pi / |lam.im|
  have hT_pos : 0 < T := by
    dsimp [T]
    split_ifs with him
    · exact zero_lt_one
    · exact div_pos (by positivity) (abs_pos.mpr him)
  let seq : ℕ → ℝ := fun k ↦ (k : ℝ) * T
  have hseq_top : Tendsto seq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos
  have hexp_seq : ∀ k : ℕ, Complex.exp (lam * (seq k : ℂ)) = (Real.exp (lam.re * seq k) : ℂ) := by
    intro k
    have hdecomp : lam * (seq k : ℂ) =
        (lam.re * seq k : ℝ) + ((lam.im * seq k : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]
    suffices hunit : Complex.exp (((lam.im * seq k : ℝ) : ℂ) * Complex.I) = 1 by
      rw [hunit, mul_one]
    dsimp [seq, T]
    split_ifs with him
    · simp [him]
    · rcases lt_or_gt_of_ne him with hneg | hpos
      · rw [abs_of_neg hneg]
        have hr : lam.im * ((k : ℝ) * (2 * Real.pi / -lam.im)) = -(k : ℝ) * (2 * Real.pi) := by
          field_simp [him]
        have harg : ((lam.im * ((k : ℝ) * (2 * Real.pi / -lam.im)) : ℝ) : ℂ) * Complex.I =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hr]; push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-k)
      · rw [abs_of_pos hpos]
        have hr : lam.im * ((k : ℝ) * (2 * Real.pi / lam.im)) = (k : ℝ) * (2 * Real.pi) := by
          field_simp [him]
        have harg : ((lam.im * ((k : ℝ) * (2 * Real.pi / lam.im)) : ℝ) : ℂ) * Complex.I =
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hr]; push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I k
  have homega_seq : ∀ k : ℕ,
      instabilityFunctional α β γ η μ (u (seq k)) = s * ‖L‖ ^ 2 * Real.exp (lam.re * seq k) := by
    intro k
    have hdot₀ : instabilityFunctional α β γ η μ (u₀ (seq k)) =
        ‖L‖ ^ 2 * Real.exp (lam.re * seq k) := by
      rw [instabilityFunctional_eq_dotProduct, dotProduct]
      have hre_sum : ∑ i : Fin 5, omegaGrad α β γ η μ i * u₀ (seq k) i =
          (∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) *
            (Complex.exp (lam * (seq k : ℂ)) * w i)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u₀, Complex.re_ofReal_mul]
      rw [hre_sum]
      have hfact : ∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) *
            (Complex.exp (lam * (seq k : ℂ)) * w i) =
          Complex.exp (lam * (seq k : ℂ)) * ∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * w i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hfact, hexp_seq k, hLw, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    dsimp [u]
    rw [instabilityFunctional_smul, hdot₀]
    ring
  have hL_pos : 0 < ‖L‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hproj)
  let c_proj : ℝ := ‖L‖ ^ 2 / M_w
  refine ⟨u, seq, c_proj, div_pos hL_pos hMw_pos, hu_deriv, hu_hist, hseq_top, ?_, ?_⟩
  · intro k
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hT_pos.le, ?_⟩
    have hu_k : ‖u (seq k)‖ ≤ s * M_w * Real.exp (lam.re * seq k) := by
      rw [show u (seq k) = s • u₀ (seq k) from rfl, norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖u₀ (seq k)‖ ≤ s * (‖w‖ * Real.exp (lam.re * seq k)) :=
            mul_le_mul_of_nonneg_left (hu₀_bd (seq k)) hs_pos.le
        _ ≤ s * (M_w * Real.exp (lam.re * seq k)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hs_pos.le
        _ = s * M_w * Real.exp (lam.re * seq k) := by ring
    rw [homega_seq k]
    calc c_proj * ‖u (seq k)‖
        ≤ (‖L‖ ^ 2 / M_w) * (s * M_w * Real.exp (lam.re * seq k)) :=
          mul_le_mul_of_nonneg_left hu_k (div_nonneg hL_pos.le hMw_pos.le)
      _ = s * ‖L‖ ^ 2 * Real.exp (lam.re * seq k) := by field_simp [hMw_pos.ne']
  · have hgrow : Tendsto (fun k : ℕ ↦ s * ‖L‖ ^ 2 * Real.exp (lam.re * seq k)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (hseq_top.const_mul_atTop hre)).const_mul_atTop
        (mul_pos hs_pos hL_pos)
    exact hgrow.congr (fun k ↦ (homega_seq k).symm)

/-- **Delay-induced threshold crossing**:
if $x^\ast$ satisfies $\Omega(x^\ast) < \Theta$ and the delayed linearization admits an unstable
mode $(\lambda, v)$ ($\mathrm{Re}\,\lambda > 0$) with nonzero projection on $\nabla\Omega$, then:
(1) $x^\ast$ is nonlinearly unstable (`¬ IsEquilibriumLyapunovStable`), and
(2) for every initial perturbation bound $\eta_0 > 0$, there exist an arbitrarily small linearized
solution $u$ and time $\tau \ge 0$ with $\Omega(x^\ast + u(\tau)) \ge \Theta + 1$, so that any
perturbed trajectory $x$ persisting within the first-order linear regime
$|\Omega(x(\tau) - x^\ast) - \Omega(u(\tau))| \le \frac{1}{2}\Omega(u(\tau))$ up to $\tau$
crosses $\Omega(x(\tau)) \ge \Theta$. -/
theorem delay_threshold_crossing {r : Fin 5 → ℝ} {A : Matrix (Fin 5) (Fin 5) ℝ}
    {δ : Fin 5 → Fin 5 → ℝ} (hδ : IsInteractionDelay δ) {xStar : Fin 5 → ℝ}
    (hr : r + A *ᵥ xStar = 0) {α β γ η μ Θ : ℝ}
    (hlt : instabilityFunctional α β γ η μ xStar < Θ) {lam : ℂ} (hre : 0 < lam.re)
    {v : Fin 5 → ℂ} (hv : v ≠ 0)
    (hker : (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - charMatrix A δ xStar lam) *ᵥ v = 0)
    (hproj : ∑ i : Fin 5, (omegaGrad α β γ η μ i : ℂ) * v i ≠ 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ¬ IsEquilibriumLyapunovStable r A δ hδ xStar ∧
      ∃ (u : ℝ → Fin 5 → ℝ) (τ : ℝ), 0 ≤ τ ∧
        (∀ s ∈ Icc (-maxDelay δ) 0, ‖u s‖ < η₀) ∧
        (∀ t : ℝ, HasDerivAt u (delayedLVLinearPathOp A δ xStar (ODE.historySegment u t)) t) ∧
        0 < instabilityFunctional α β γ η μ (u τ) ∧
        Θ + 1 ≤ instabilityFunctional α β γ η μ (xStar + u τ) ∧
        ∀ x : ℝ → Fin 5 → ℝ,
          |instabilityFunctional α β γ η μ (x τ - xStar) -
              instabilityFunctional α β γ η μ (u τ)| ≤
            (1 / 2 : ℝ) * instabilityFunctional α β γ η μ (u τ) →
          Θ ≤ instabilityFunctional α β γ η μ (x τ) := by
  have hroot : charDet A δ xStar lam = 0 :=
    (exists_expMode_iff_charDet_eq_zero A δ xStar lam).mp ⟨v, hv, hker⟩
  have hunstab := not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ hr ⟨lam, hroot, hre⟩
  obtain ⟨u, seq, _, _, hu_deriv, hu_hist, _, hseq_bd, htend⟩ :=
    delay_threshold_crossing_linearized hδ hre hker hproj hη₀
  have hbig : ∀ᶠ k in atTop, max 1 (2 * (Θ + 1 - instabilityFunctional α β γ η μ xStar)) ≤
      instabilityFunctional α β γ η μ (u (seq k)) :=
    htend.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨k, hk⟩ := hbig.exists
  have hk_pos : 0 < instabilityFunctional α β γ η μ (u (seq k)) :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hk)
  have hk_bd : 2 * (Θ + 1 - instabilityFunctional α β γ η μ xStar) ≤
      instabilityFunctional α β γ η μ (u (seq k)) := (le_max_right _ _).trans hk
  refine ⟨hunstab, u, seq k, (hseq_bd k).1, hu_hist, hu_deriv, hk_pos, ?_, fun x hlin ↦ ?_⟩
  · rw [instabilityFunctional_add]
    linarith
  · have hx_sub : instabilityFunctional α β γ η μ (x (seq k)) -
        instabilityFunctional α β γ η μ xStar =
        instabilityFunctional α β γ η μ (x (seq k) - xStar) := by
      calc instabilityFunctional α β γ η μ (x (seq k)) - instabilityFunctional α β γ η μ xStar
          = instabilityFunctional α β γ η μ (xStar + (x (seq k) - xStar)) -
              instabilityFunctional α β γ η μ xStar := by congr 2; abel
        _ = (instabilityFunctional α β γ η μ xStar +
              instabilityFunctional α β γ η μ (x (seq k) - xStar)) -
              instabilityFunctional α β γ η μ xStar := by rw [instabilityFunctional_add]
        _ = instabilityFunctional α β γ η μ (x (seq k) - xStar) := add_sub_cancel_left _ _
    have hlow := (abs_le.mp hlin).1
    linarith

end ThresholdFunctionalResults

/-! ### 4. Section 6 Numerical Scenarios and Joint Section 3/4/5 Non-Vacuity Witness -/

section NumericalScenariosAndWitness

/-- Section 6 weights $(\alpha, \beta, \gamma, \eta, \mu) = (0.35, 0.30, 0.35, 0.30, 0.25)$ and
threshold $\Theta = 0.25$. -/
@[expose]
noncomputable def sec6Omega (x : Fin 5 → ℝ) : ℝ :=
  instabilityFunctional (0.35 : ℝ) 0.30 0.35 0.30 0.25 x

/-- Section 6 initial state $(0.45, 0.35, 0.30, 0.70, 0.75)$ (`4_delayed.tex:2176-2181`). -/
@[expose]
def sec6InitState : Fin 5 → ℝ :=
  civState (0.45 : ℝ) 0.35 0.30 0.70 0.75

/-- Section 6 intrinsic growth rates $(0.03, 0.02, 0.025, 0.04, 0.035)$ (`tab:scenario1`). -/
@[expose]
def sec6Rates : Fin 5 → ℝ :=
  civState (0.03 : ℝ) 0.02 0.025 0.04 0.035

/-- Exact evaluation $\Omega(0) = -0.03 < \Theta = 0.25$ (`4_delayed.tex:2184-2190`). -/
theorem sec6InitOmega_eq :
    sec6Omega sec6InitState = (-0.03 : ℝ) ∧
      sec6InitState ∈ stableRegion (0.35 : ℝ) 0.30 0.35 0.30 0.25 0.25 := by
  have heq : sec6Omega sec6InitState = (-0.03 : ℝ) := by
    simp only [sec6Omega, sec6InitState, instabilityFunctional_civState]
    norm_num
  refine ⟨heq, fun i ↦ ?_, by dsimp only [sec6Omega] at heq; linarith⟩
  fin_cases i <;> simp [sec6InitState] <;> norm_num

/-- Scenario 3 linear interpolation estimate $\tau^\ast \approx 30 + \frac{0.25 - 0.228}{0.311 -
0.228} \cdot 10 \in (32.65, 32.66)$ and delayed recognition time $\tau^\ast + 6 \in
(38.65, 38.66)$ (`4_delayed.tex:2362-2390`). -/
theorem scenario3_crossing_interp_bounds :
    let tauEst : ℝ := 30 + ((0.25 : ℝ) - 0.228) / (0.311 - 0.228) * 10
    (32.65 : ℝ) < tauEst ∧ tauEst < 32.66 ∧
      (38.65 : ℝ) < tauEst + 6 ∧ tauEst + 6 < 38.66 ∧
      (0.25 : ℝ) < 0.451 := by
  intro tauEst
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> dsimp [tauEst] <;> norm_num

/-- Continuous Scenario 3 trajectory crossing and latent instability window: any continuous
trajectory $x$ with $\Omega(x(\tau)) < 0.25$ on $[0, 30]$, $\Omega(x(40)) = 0.311 \ge 0.25$, and
remaining above $0.25$ on $[\tau^\ast, \tau^\ast + 6)$ admits a first crossing $\tau^\ast \in
(30, 40]$ and exhibits `IsLatentInstabilityUniform` throughout $[\tau^\ast, \tau^\ast + 6)$. -/
theorem scenario3_latent_window_of_continuous {x : ℝ → Fin 5 → ℝ}
    (hx_cont : ContinuousOn (fun τ ↦ sec6Omega (x τ)) (Icc 0 40))
    (hx_sub : ∀ s ∈ Ico (0 : ℝ) 30, sec6Omega (x s) < 0.25)
    (hx30 : sec6Omega (x 30) = 0.228) (hx40 : sec6Omega (x 40) = 0.311) :
    ∃ τStar ∈ Ioc (30 : ℝ) 40,
      (∀ τ ∈ Ico (30 : ℝ) τStar, sec6Omega (x τ) < 0.25) ∧
      IsThresholdCrossing (fun τ ↦ sec6Omega (x τ)) 0.25 τStar ∧
      ∀ τ, τStar ≤ τ → τ < τStar + 6 → 0.25 ≤ sec6Omega (x τ) →
        IsLatentInstabilityUniform 0.35 0.30 0.35 0.30 0.25 0.25 6 x τ := by
  obtain ⟨τStar, hτStar_Ioc, hbefore30, hcross⟩ := exists_first_thresholdCrossing_of_continuous
    (Θ := (0.25 : ℝ)) (by norm_num : (30 : ℝ) < 40)
    (hx_cont.mono (Icc_subset_Icc_left (by norm_num)))
    (by linarith) (by linarith)
  refine ⟨τStar, hτStar_Ioc, hbefore30, hcross, fun τ hτ_ge hτ_lt hafter ↦ ?_⟩
  have hbefore_all : ∀ s ∈ Ico (0 : ℝ) τStar, sec6Omega (x s) < 0.25 := fun s hs ↦ by
    rcases lt_or_ge s 30 with hs30 | hs30
    · exact hx_sub s ⟨hs.1, hs30⟩
    · exact hbefore30 s ⟨hs30, hs.2⟩
  refine ⟨hafter, hbefore_all (τ - 6) ⟨by linarith [hτStar_Ioc.1, hτ_ge], by linarith⟩⟩

/-- Scenario 1–4 baseline civilizational matrix template parameterized by the scenario-specific
interaction magnitudes, matching `tab:scenario1` and Sections 6.1–6.4 (`4_delayed.tex:2200-2416`).
-/
@[expose]
def sec6ScenarioMatrix (aCH aCP aCR aHC aHR aHL aPC aPH aPR
    aRC aRH aRP aRL aLC aLH aLP aLR : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  civilizationalMatrix (-0.12) aCH aCP aCR aHC (-0.15) aHR aHL aPC aPH (-0.14) aPR
    aRC aRH aRP (-0.10) aRL aLC aLH aLP aLR (-0.11)

/-- Exact verification of Section 6 common delays ($\delta = 1, 8, 8, 10$), diagonal damping signs
($a_{ii} < 0$), and Scenario 1 off-diagonal baseline parameters (`4_delayed.tex:2208-2235`). -/
theorem sec6_scenario_parameters_valid (aRC aRH aRP aLC aLH aLP : ℝ) :
    IsInteractionDelay (commonDelay (Fin 5) 1) ∧
      IsInteractionDelay (commonDelay (Fin 5) 8) ∧
      IsInteractionDelay (commonDelay (Fin 5) 10) ∧
      (∀ i : Fin 5, 0 < sec6Rates i) ∧
      (∀ i : Fin 5,
        sec6ScenarioMatrix 0.06 0.04 0.05 0.05 0.04 0.06 0.06 0.06 0.08
          aRC aRH aRP 0.08 aLC aLH aLP 0.07 i i < 0) := by
  refine ⟨isInteractionDelay_commonDelay (by norm_num),
    isInteractionDelay_commonDelay (by norm_num),
    isInteractionDelay_commonDelay (by norm_num), fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [sec6Rates] <;> norm_num
  · fin_cases i
    · change (-0.12 : ℝ) < 0; norm_num
    · change (-0.15 : ℝ) < 0; norm_num
    · change (-0.14 : ℝ) < 0; norm_num
    · change (-0.10 : ℝ) < 0; norm_num
    · change (-0.11 : ℝ) < 0; norm_num

/-- **Joint Section 3/4/5 non-vacuity witness**: a concrete non-degenerate 5-variable DGLV
system ($r = (0.4, 0.4, 0.4, 0.8, 0.8)$, $A = -I_5$, equilibrium $x^\ast = (0.4, 0.4, 0.4, 0.8,
0.8)$) jointly satisfying:
(1) `IsInteriorEquilibrium` with $\Omega(x^\ast) = -0.04 < \Theta = 0.25$,
(2) `multidimensional_critical_delay_stable` and `local_threshold_safety` below the threshold at
    $\delta = 1 < \min_k \pi / (2 a_k) = \pi / 1.6$, and
(3) `multidimensional_critical_delay_hopf_boundary` at $\delta^\ast = \pi / 1.6$ together with an
    explicit nearby delay $\delta' > \delta^\ast$ satisfying every hypothesis of
    `delay_threshold_crossing` (unstable root with $\mathrm{Re}\,\lambda > 0$ and eigenvector
    $e_3$ having nonzero projection on $\nabla\Omega$). -/
theorem joint_sec3_4_5_nonempty_witness :
    let r : Fin 5 → ℝ := civState 0.4 0.4 0.4 0.8 0.8
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun _ ↦ -1
    let xStar : Fin 5 → ℝ := civState 0.4 0.4 0.4 0.8 0.8
    let δCrit : ℝ := Real.pi / (2 * 0.8)
    IsInteriorEquilibrium r A xStar ∧
      sec6Omega xStar = (-0.04 : ℝ) ∧
      sec6Omega xStar < 0.25 ∧
      (∀ (hδ1 : IsInteractionDelay (commonDelay (Fin 5) 1)),
        IsEquilibriumAsymptoticallyStable r A (commonDelay (Fin 5) 1) hδ1 xStar ∧
        ∃ U : Set (Fin 5 → ℝ), xStar ∈ U ∧ IsOpen U ∧ (∀ x ∈ U, sec6Omega x < 0.25) ∧
          ∃ η₀ > (0 : ℝ), ∀ φ : HistorySpace (commonDelay (Fin 5) 1),
            ‖φ - ContinuousMap.const _ xStar‖ < η₀ →
            ∃ x : ℝ → Fin 5 → ℝ, IsGlobalDelayedLVSol r A (commonDelay (Fin 5) 1) hδ1 φ x ∧
              ∃ T ≥ (0 : ℝ), ∀ τ ≥ T, x τ ∈ U ∧ sec6Omega (x τ) < 0.25) ∧
      (∃ δ' ∈ Ioo δCrit (δCrit + 1), ∃ hδ' : IsInteractionDelay (commonDelay (Fin 5) δ'),
        ∃ (lam : ℂ) (v : Fin 5 → ℂ),
          0 < lam.re ∧ v ≠ 0 ∧
          (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
            charMatrix A (commonDelay (Fin 5) δ') xStar lam) *ᵥ v = 0 ∧
          (∑ i : Fin 5, (omegaGrad 0.35 0.30 0.35 0.30 0.25 i : ℂ) * v i ≠ 0) ∧
          ¬ IsEquilibriumLyapunovStable r A (commonDelay (Fin 5) δ') hδ' xStar) := by
  intro r A xStar δCrit
  have hr : r + A *ᵥ xStar = 0 := by
    ext i
    simp [r, A, xStar]
  have hx_pos : ∀ i : Fin 5, 0 < xStar i := fun i ↦ by
    fin_cases i <;> simp [xStar] <;> norm_num
  have heq : IsInteriorEquilibrium r A xStar :=
    ⟨(isInteriorEquilibrium_iff_add_mulVec_eq_zero hx_pos).mpr hr, hx_pos⟩
  have homega : sec6Omega xStar = (-0.04 : ℝ) := by
    simp only [sec6Omega, xStar, instabilityFunctional_civState]
    norm_num
  have hdiag : (1 : Matrix (Fin 5) (Fin 5) ℝ) * (Matrix.diagonal xStar * A) * (1 : _ )⁻¹ =
      Matrix.diagonal fun k ↦ -xStar k := by
    rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp [A, Matrix.diagonal_apply, Matrix.mul_apply]
    split_ifs with hij
    · subst hij; ring
    · simp
  refine ⟨heq, homega, by linarith, fun hδ1 ↦ ?_, ?_⟩
  · have hlt_min : (1 : ℝ) < Finset.univ.inf' Finset.univ_nonempty
        fun k : Fin 5 ↦ Real.pi / (2 * xStar k) := by
      refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ ?_
      have hk_le : xStar k ≤ 0.8 := by fin_cases k <;> simp [xStar] <;> norm_num
      have hden : 2 * xStar k ≤ 1.6 := by linarith
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      calc (1 : ℝ) < 3 / 1.6 := by norm_num
        _ < Real.pi / 1.6 := div_lt_div_of_pos_right hpi3 (by norm_num)
        _ ≤ Real.pi / (2 * xStar k) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by linarith [hx_pos k]) hden
    have hstab := (multidimensional_critical_delay_stable hr isUnit_one hx_pos hdiag
      (by norm_num : (0 : ℝ) ≤ 1) hlt_min).2.2
    have hstab' : IsEquilibriumAsymptoticallyStable r A (commonDelay (Fin 5) 1) hδ1 xStar := hstab
    obtain ⟨U, hxU, hU_open, hU_lt, η₀, hη₀, hsafe⟩ :=
      local_threshold_safety hδ1 hstab' (by linarith [homega] : sec6Omega xStar < 0.25)
    refine ⟨hstab', U, hxU, hU_open, hU_lt, η₀, hη₀, fun φ hφ ↦ ?_⟩
    obtain ⟨⟨x, hx_sol⟩, hx_ev⟩ := hsafe φ hφ
    exact ⟨x, hx_sol, hx_ev x hx_sol⟩
  · have ha3 : xStar 3 = 0.8 := by simp [xStar]
    have hk3 : 0 < xStar 3 := hx_pos 3
    obtain ⟨δ', hδ'_Ioo, lam, hlam_re, hlam_q⟩ :=
      scalarNegModeChar_transverse_crossing hk3 1 zero_lt_one
    rw [ha3] at hδ'_Ioo hlam_q
    have hδ'_nn : 0 ≤ δ' := by
      have hpi : 0 < Real.pi / (2 * 0.8) := div_pos Real.pi_pos (by norm_num)
      linarith [hδ'_Ioo.1]
    have hδ' : IsInteractionDelay (commonDelay (Fin 5) δ') := isInteractionDelay_commonDelay hδ'_nn
    let v : Fin 5 → ℂ := Pi.single 3 (1 : ℂ)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h3 := congrFun h0 3
      simp [v] at h3
    have hker : (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        charMatrix A (commonDelay (Fin 5) δ') xStar lam) *ᵥ v = 0 := by
      ext i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        charMatrix_apply, commonDelay_apply, Pi.zero_apply]
      have hsum : (∑ j : Fin 5, (xStar i : ℂ) * (A i j : ℂ) *
          Complex.exp (-lam * (δ' : ℂ)) * v j) =
          (xStar i : ℂ) * (A i 3 : ℂ) * Complex.exp (-lam * (δ' : ℂ)) := by
        refine (Finset.sum_eq_single 3 (fun j _ hj ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ 3) h)).trans ?_
        · simp [v, Pi.single_eq_of_ne hj]
        · simp [v]
      rw [hsum]
      by_cases hi : i = 3
      · subst hi
        simp only [v, Pi.single_eq_same, mul_one, A, Matrix.diagonal_apply_eq,
          Complex.ofReal_neg, Complex.ofReal_one, ha3]
        rw [scalarNegModeChar_def] at hlam_q
        linear_combination hlam_q
      · simp [A, hi, v]
    have hproj : ∑ i : Fin 5, (omegaGrad 0.35 0.30 0.35 0.30 0.25 i : ℂ) * v i ≠ 0 := by
      simp only [v, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, omegaGrad_def, civState_three]
      norm_num
    have hroot : charDet A (commonDelay (Fin 5) δ') xStar lam = 0 :=
      (exists_expMode_iff_charDet_eq_zero A (commonDelay (Fin 5) δ') xStar lam).mp ⟨v, hv_ne, hker⟩
    exact ⟨δ', hδ'_Ioo, hδ', lam, v, hlam_re, hv_ne, hker, hproj,
      not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos hδ' hr ⟨lam, hroot, hlam_re⟩⟩

end NumericalScenariosAndWitness

end Papers.arxiv_2606_20685
