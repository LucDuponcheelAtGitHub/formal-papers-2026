module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Harmonic Potential Scattering Orbits and Velocity Regimes

Formalizes Section 4.1 of `arXiv:2608.13105v1` (`Tomography.tex`):
exact harmonic-oscillator trajectories on the unit disk under $U(\mathbf{x}) = \|\mathbf{x}\|^2$
and $\mathbf{F}(\mathbf{x}) = -2\mathbf{x}$, polar ellipse equation, exit time and angle
$\Phi(v, \alpha)$, the infinite-speed limit $\pi - 2\alpha$, all three velocity regimes
($0 < v < \sqrt{2}$, $v > \sqrt{2}$, $v = \sqrt{2}$), the tangential rim orbit at
$(\sqrt{2}, \pi/2)$, and the energy threshold.

## Formalization Notes

In `Tomography.tex:687`, the critical-speed ($v = \sqrt{2}$) paragraph states $\Phi \to 0$ as
$\alpha \to \pi/2^-$. In fact `harmonicExitAngle (Real.sqrt 2) α = Real.pi - α` on
`[0, Real.pi / 2)`, so $\Phi \to \pi/2$ (`erratum_harmonic_critical_limit_ne_zero`), whereas
$\Phi \to 0$ holds for every $v > \sqrt{2}$ (`harmonicExitAngle_highSpeed_tendsto`).
-/

public section

namespace Papers.arxiv_2608_13105

open Filter InnerProductSpace MeasureTheory Real Set Topology

section PotentialAndOrbits

/-- Harmonic potential $U(\mathbf{x}) = \|\mathbf{x}\|^2$ on $\mathbb{R}^2$. -/
noncomputable def harmonicPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2
theorem harmonicPotential_def :
    harmonicPotential = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem harmonicPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicPotential x = ‖x‖ ^ 2 := by rfl

/-- Harmonic restoring force $\mathbf{F}(\mathbf{x}) = -2\mathbf{x}$ on $\mathbb{R}^2$. -/
noncomputable def harmonicForce (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-2 : ℝ) • x
theorem harmonicForce_def :
    harmonicForce = fun x : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) • x := by rfl
@[simp, grind =] theorem harmonicForce_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicForce x = (-2 : ℝ) • x := by rfl

/-- The harmonic force satisfies $\mathbf{F}(\mathbf{x}) = -\nabla U(\mathbf{x})$. -/
theorem harmonicForce_eq_neg_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicForce x = -gradient harmonicPotential x := by
  have hg : HasGradientAt harmonicPotential ((2 : ℝ) • x) x := by
    simpa [harmonicPotential_def] using TauCeti.hasGradientAt_norm_sq_sub 0 x
  rw [hg.gradient, harmonicForce_apply, ← neg_smul]

/-- Energy condition (`Tomography.tex:692`):
$\frac{1}{2} m v^2 > U(1,0) - U(0,0)$ ($m = 1$) iff $v > \sqrt{2}$ ($v > 0$). -/
theorem harmonic_energy_condition_iff {v : ℝ} (hv : 0 < v) :
    (1 / 2 : ℝ) * 1 * v ^ 2 > harmonicPotential (unitNormal 0) - harmonicPotential 0 ↔
      Real.sqrt 2 < v := by
  rw [harmonicPotential_apply, harmonicPotential_apply, norm_unitNormal, norm_zero]; norm_num
  exact ⟨fun h ↦ (sqrt_lt' hv).mpr (by linarith), fun _ ↦ by
    have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [sqrt_nonneg 2]⟩

/-- Shooting orbit $\mathbf{x}(t)$ from $(1, 0)$ with speed $v$ at inward angle $\alpha$. -/
noncomputable def harmonicShootOrbit (v α t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun
    | 0 => cos (sqrt 2 * t) - (v * cos α / sqrt 2) * sin (sqrt 2 * t)
    | 1 => (v * sin α / sqrt 2) * sin (sqrt 2 * t)
theorem harmonicShootOrbit_def : harmonicShootOrbit = fun v α t : ℝ ↦ WithLp.toLp 2 fun
    | 0 => cos (sqrt 2 * t) - (v * cos α / sqrt 2) * sin (sqrt 2 * t)
    | 1 => (v * sin α / sqrt 2) * sin (sqrt 2 * t) := by rfl
@[simp, grind =] theorem harmonicShootOrbit_apply (v α t : ℝ) :
    harmonicShootOrbit v α t = WithLp.toLp 2 fun
      | 0 => cos (sqrt 2 * t) - (v * cos α / sqrt 2) * sin (sqrt 2 * t)
      | 1 => (v * sin α / sqrt 2) * sin (sqrt 2 * t) := by rfl
theorem harmonicShootOrbit_ofLp_zero (v α t : ℝ) : (harmonicShootOrbit v α t).ofLp 0 =
    cos (sqrt 2 * t) - (v * cos α / sqrt 2) * sin (sqrt 2 * t) := by rw [harmonicShootOrbit_apply]
theorem harmonicShootOrbit_ofLp_one (v α t : ℝ) :
    (harmonicShootOrbit v α t).ofLp 1 = (v * sin α / sqrt 2) * sin (sqrt 2 * t) := by
  rw [harmonicShootOrbit_apply]

/-- Velocity $\dot{\mathbf{x}}(t)$ along `harmonicShootOrbit`. -/
noncomputable def harmonicShootVelocity (v α t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun
    | 0 => -sqrt 2 * sin (sqrt 2 * t) - v * cos α * cos (sqrt 2 * t)
    | 1 => v * sin α * cos (sqrt 2 * t)
theorem harmonicShootVelocity_def : harmonicShootVelocity = fun v α t : ℝ ↦ WithLp.toLp 2 fun
    | 0 => -sqrt 2 * sin (sqrt 2 * t) - v * cos α * cos (sqrt 2 * t)
    | 1 => v * sin α * cos (sqrt 2 * t) := by rfl
@[simp, grind =] theorem harmonicShootVelocity_apply (v α t : ℝ) :
    harmonicShootVelocity v α t = WithLp.toLp 2 fun
      | 0 => -sqrt 2 * sin (sqrt 2 * t) - v * cos α * cos (sqrt 2 * t)
      | 1 => v * sin α * cos (sqrt 2 * t) := by rfl
theorem harmonicShootVelocity_ofLp_zero (v α t : ℝ) : (harmonicShootVelocity v α t).ofLp 0 =
    -sqrt 2 * sin (sqrt 2 * t) - v * cos α * cos (sqrt 2 * t) := by
  rw [harmonicShootVelocity_apply]
theorem harmonicShootVelocity_ofLp_one (v α t : ℝ) :
    (harmonicShootVelocity v α t).ofLp 1 = v * sin α * cos (sqrt 2 * t) := by
  rw [harmonicShootVelocity_apply]

private lemma euclid2_ext {a b : EuclideanSpace ℝ (Fin 2)}
    (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) : a = b := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma norm_sq_euclid2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma harmonicShootOrbit_eq_smul (v α t : ℝ) : harmonicShootOrbit v α t =
    (cos (sqrt 2 * t) - (v * cos α / sqrt 2) * sin (sqrt 2 * t)) • unitNormal 0 +
      ((v * sin α / sqrt 2) * sin (sqrt 2 * t)) • unitTangent 0 := by apply euclid2_ext <;> simp

private lemma harmonicShootVelocity_eq_smul (v α t : ℝ) : harmonicShootVelocity v α t =
    (-sqrt 2 * sin (sqrt 2 * t) - v * cos α * cos (sqrt 2 * t)) • unitNormal 0 +
      (v * sin α * cos (sqrt 2 * t)) • unitTangent 0 := by apply euclid2_ext <;> simp

/-- Initial position $\mathbf{x}(0) = (1, 0)$ of `harmonicShootOrbit`. -/
theorem harmonicShootOrbit_zero (v α : ℝ) : harmonicShootOrbit v α 0 = unitNormal 0 := by
  rw [harmonicShootOrbit_eq_smul]; simp

/-- Initial velocity $\dot{\mathbf{x}}(0) = (-v\cos\alpha, v\sin\alpha)$. -/
theorem harmonicShootVelocity_zero (v α : ℝ) : harmonicShootVelocity v α 0 =
    (-v * Real.cos α) • unitNormal 0 + (v * Real.sin α) • unitTangent 0 := by
  rw [harmonicShootVelocity_eq_smul]; simp [neg_mul]

/-- Initial speed $\|\dot{\mathbf{x}}(0)\| = |v|$. -/
theorem norm_harmonicShootVelocity_zero (v α : ℝ) : ‖harmonicShootVelocity v α 0‖ = |v| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg v)).mp ?_
  rw [norm_sq_euclid2, harmonicShootVelocity_ofLp_zero, harmonicShootVelocity_ofLp_one]
  simp only [mul_zero, sin_zero, cos_zero, zero_sub, mul_one, sq_abs]
  linear_combination v ^ 2 * sin_sq_add_cos_sq α

private lemma hasDerivAt_cos_sin_sqrt2 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cos (sqrt 2 * s)) (-sqrt 2 * sin (sqrt 2 * t)) t ∧
      HasDerivAt (fun s : ℝ ↦ sin (sqrt 2 * s)) (sqrt 2 * cos (sqrt 2 * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ sqrt 2 * s) (sqrt 2) t := by
    simpa using (hasDerivAt_id t).const_mul (sqrt 2)
  exact ⟨by simpa [Function.comp_def, mul_comm, mul_neg] using (hasDerivAt_cos _).comp t hlin,
    by simpa [Function.comp_def, mul_comm] using (hasDerivAt_sin _).comp t hlin⟩

/-- First-order derivative $\dot{\mathbf{x}}(t)$ of `harmonicShootOrbit`. -/
theorem hasDerivAt_harmonicShootOrbit (v α t : ℝ) :
    HasDerivAt (harmonicShootOrbit v α) (harmonicShootVelocity v α t) t := by
  obtain ⟨hcos, hsin⟩ := hasDerivAt_cos_sin_sqrt2 t; have hsq2 : sqrt 2 ≠ 0 := by positivity
  rw [show harmonicShootOrbit v α = _ from funext (harmonicShootOrbit_eq_smul v α),
    harmonicShootVelocity_eq_smul]
  exact (((hcos.sub (hsin.const_mul (v * cos α / sqrt 2))).congr_deriv
      (by field_simp [hsq2])).smul_const _).add
    (((hsin.const_mul (v * sin α / sqrt 2)).congr_deriv (by field_simp [hsq2])).smul_const _)

/-- Harmonic oscillator equation $\ddot{\mathbf{x}}(t) = \mathbf{F}(\mathbf{x}(t))$. -/
theorem hasDerivAt_harmonicShootVelocity (v α t : ℝ) :
    HasDerivAt (harmonicShootVelocity v α) (harmonicForce (harmonicShootOrbit v α t)) t := by
  obtain ⟨hcos, hsin⟩ := hasDerivAt_cos_sin_sqrt2 t
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num); have hsq2ne : sqrt 2 ≠ 0 := by positivity
  rw [show harmonicShootVelocity v α = _ from funext (harmonicShootVelocity_eq_smul v α),
    harmonicForce_apply, harmonicShootOrbit_eq_smul, smul_add, smul_smul, smul_smul]
  exact ((((hsin.const_mul (-sqrt 2)).sub (hcos.const_mul (v * cos α))).congr_deriv
      (by field_simp [hsq2ne]; rw [hsq2]; ring)).smul_const _).add
    (((hcos.const_mul (v * sin α)).congr_deriv
      (by field_simp [hsq2ne]; rw [hsq2]; ring)).smul_const _)

/-- Critical tangential launch $(v, \alpha) = (\sqrt{2}, \pi/2)$ stays on the unit circle. -/
theorem harmonicShootOrbit_critical_rim (t : ℝ) :
    ‖harmonicShootOrbit (Real.sqrt 2) (Real.pi / 2) t‖ = 1 := by
  have hsq : ‖harmonicShootOrbit (sqrt 2) (Real.pi / 2) t‖ ^ 2 = 1 := by
    rw [norm_sq_euclid2, harmonicShootOrbit_ofLp_zero, harmonicShootOrbit_ofLp_one,
      cos_pi_div_two, sin_pi_div_two, mul_zero, zero_div, zero_mul, sub_zero, mul_one,
      div_self (by positivity : sqrt 2 ≠ 0), one_mul]; exact cos_sq_add_sin_sq _
  have hnn : 0 ≤ ‖harmonicShootOrbit (sqrt 2) (Real.pi / 2) t‖ := norm_nonneg _
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-- Polar ellipse coefficient $A$ (`Tomography.tex:663`). -/
noncomputable def harmonicEllipseA (v α : ℝ) : ℝ := (1 / (2 * sin α ^ 2)) * (1 + 2 / v ^ 2)
theorem harmonicEllipseA_def :
    harmonicEllipseA = fun v α : ℝ ↦ (1 / (2 * sin α ^ 2)) * (1 + 2 / v ^ 2) := by rfl
@[simp, grind =] theorem harmonicEllipseA_apply (v α : ℝ) :
    harmonicEllipseA v α = (1 / (2 * sin α ^ 2)) * (1 + 2 / v ^ 2) := by rfl

/-- Polar ellipse coefficient $B$ (`Tomography.tex:664`). -/
noncomputable def harmonicEllipseB (v α : ℝ) : ℝ :=
  1 / 2 - (1 / (2 * sin α ^ 2)) * (cos α ^ 2 + 2 / v ^ 2)
theorem harmonicEllipseB_def : harmonicEllipseB = fun v α : ℝ ↦
    1 / 2 - (1 / (2 * sin α ^ 2)) * (cos α ^ 2 + 2 / v ^ 2) := by rfl
@[simp, grind =] theorem harmonicEllipseB_apply (v α : ℝ) : harmonicEllipseB v α =
    1 / 2 - (1 / (2 * sin α ^ 2)) * (cos α ^ 2 + 2 / v ^ 2) := by rfl

/-- Polar ellipse coefficient $C = \cot\alpha$ (`Tomography.tex:665`). -/
noncomputable def harmonicEllipseC (α : ℝ) : ℝ := cos α / sin α
theorem harmonicEllipseC_def : harmonicEllipseC = fun α : ℝ ↦ cos α / sin α := by rfl
@[simp, grind =] theorem harmonicEllipseC_apply (α : ℝ) :
    harmonicEllipseC α = cos α / sin α := by rfl

/-- Polar equation $r(\varphi)^{-2} = A + B\cos(2\varphi) + C\sin(2\varphi)$ along any harmonic
orbit (`Tomography.tex:659`). -/
theorem harmonicOrbit_polar_eq {v α t r φ : ℝ} (hv : v ≠ 0) (hα : Real.sin α ≠ 0) (hr : 0 < r)
    (horb : harmonicShootOrbit v α t = r • unitNormal φ) :
    1 / r ^ 2 = harmonicEllipseA v α + harmonicEllipseB v α * Real.cos (2 * φ) +
      harmonicEllipseC α * Real.sin (2 * φ) := by
  have hx0 : cos (sqrt 2 * t) - (v * cos α / sqrt 2) * sin (sqrt 2 * t) = r * cos φ := by
    simpa [harmonicShootOrbit_ofLp_zero, unitNormal_ofLp_zero] using congrArg (·.ofLp 0) horb
  have hy0 : (v * sin α / sqrt 2) * sin (sqrt 2 * t) = r * sin φ := by
    simpa [harmonicShootOrbit_ofLp_one, unitNormal_ofLp_one] using congrArg (·.ofLp 1) horb
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num); have hsq2ne : sqrt 2 ≠ 0 := by positivity
  have htrig : cos (sqrt 2 * t) ^ 2 + sin (sqrt 2 * t) ^ 2 = 1 := cos_sq_add_sin_sq _
  have hsin_t : sin (sqrt 2 * t) = sqrt 2 * r * sin φ / (v * sin α) := by
    field_simp [hv, hα, hsq2ne] at hy0 ⊢; linarith
  have hcos_t : cos (sqrt 2 * t) = r * (cos φ + cos α / sin α * sin φ) := by
    have : (v * cos α / sqrt 2) * sin (sqrt 2 * t) = r * (cos α / sin α * sin φ) := by
      rw [hsin_t]; field_simp [hv, hα, hsq2ne]
    linarith
  rw [hcos_t, hsin_t] at htrig
  rw [harmonicEllipseA_apply, harmonicEllipseB_apply, harmonicEllipseC_apply, cos_two_mul,
    sin_two_mul]
  field_simp [hv, hα, hr.ne', hsq2ne] at htrig ⊢; rw [hsq2] at htrig
  have h1 := sin_sq α; have h2 := sin_sq φ
  ring_nf at htrig ⊢; rw [h1] at htrig ⊢; rw [h2] at htrig; linear_combination -2 * htrig

end PotentialAndOrbits

section ExitAngleAndRegimes

/-- Exact first exit time $T(v, \alpha)$ from the unit disk (`Tomography.tex:671–675`). -/
noncomputable def harmonicExitTime (v α : ℝ) : ℝ :=
  if v ^ 2 = 2 then Real.pi / (2 * sqrt 2)
  else if 2 < v ^ 2 then arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2)) / sqrt 2
  else (Real.pi + arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2))) / sqrt 2
theorem harmonicExitTime_def : harmonicExitTime = fun v α : ℝ ↦
    if v ^ 2 = 2 then Real.pi / (2 * sqrt 2)
    else if 2 < v ^ 2 then arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2)) / sqrt 2
    else (Real.pi + arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2))) / sqrt 2 := by rfl
@[simp, grind =] theorem harmonicExitTime_apply (v α : ℝ) : harmonicExitTime v α =
    if v ^ 2 = 2 then Real.pi / (2 * sqrt 2)
    else if 2 < v ^ 2 then arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2)) / sqrt 2
    else (Real.pi + arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2))) / sqrt 2 := by rfl

/-- Exit polar angle $\Phi(v, \alpha) \in (0, \pi]$ of the orbit at $t = T(v, \alpha)$. -/
noncomputable def harmonicExitAngle (v α : ℝ) : ℝ :=
  arccos ((harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0)
theorem harmonicExitAngle_def : harmonicExitAngle = fun v α : ℝ ↦
    arccos ((harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0) := by rfl
@[simp, grind =] theorem harmonicExitAngle_apply (v α : ℝ) : harmonicExitAngle v α =
    arccos ((harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0) := by rfl

private lemma sq_lt_two_of_lt_sqrt {v : ℝ} (_ : 0 ≤ v) (_ : v < sqrt 2) : v ^ 2 < 2 := by
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]

private lemma two_lt_sq_of_sqrt_lt {v : ℝ} (_ : sqrt 2 < v) : 2 < v ^ 2 := by
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]

private noncomputable def harmonicDenom (v α : ℝ) : ℝ :=
  sqrt (v ^ 4 + 4 * v ^ 2 * cos (2 * α) + 4)

private lemma harmonicDenom_sq_eq (v α : ℝ) :
    (v ^ 2 - 2) ^ 2 + 8 * v ^ 2 * cos α ^ 2 = v ^ 4 + 4 * v ^ 2 * cos (2 * α) + 4 := by
  rw [cos_two_mul]; ring

private lemma harmonicDenom_pos {v α : ℝ} (hv : 0 < v) (_ : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    0 < harmonicDenom v α := by
  have := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  rw [harmonicDenom, ← harmonicDenom_sq_eq]; exact sqrt_pos.mpr (by positivity)

private lemma harmonicDenom_sq {v α : ℝ} :
    harmonicDenom v α ^ 2 = v ^ 4 + 4 * v ^ 2 * cos (2 * α) + 4 := by
  rw [harmonicDenom, sq_sqrt]; rw [← harmonicDenom_sq_eq]; positivity

/-- Rescaled exit time $\sqrt{2}\,T(v, \alpha) \in (0, \pi)$ for $v > 0, \alpha \in [0, \pi/2)$. -/
theorem sqrt_two_mul_harmonicExitTime_mem_Ioo {v α : ℝ} (hv : 0 < v) (_ : 0 ≤ α)
    (hα1 : α < Real.pi / 2) : Real.sqrt 2 * harmonicExitTime v α ∈ Set.Ioo 0 Real.pi := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hsq2 : (0 : ℝ) < sqrt 2 := by positivity
  rw [harmonicExitTime_apply]; split_ifs with h1 h2
  · rw [show sqrt 2 * (Real.pi / (2 * sqrt 2)) = Real.pi / 2 by field_simp [hsq2.ne']]
    exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  · rw [mul_div_cancel₀ _ hsq2.ne']
    exact ⟨arctan_pos.mpr (div_pos (by positivity) (sub_pos.mpr h2)),
      (arctan_lt_pi_div_two _).trans (half_lt_self Real.pi_pos)⟩
  · rw [mul_div_cancel₀ _ hsq2.ne']
    have hq : 2 * sqrt 2 * v * cos α / (v ^ 2 - 2) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h2) h1))
    exact ⟨by linarith [neg_pi_div_two_lt_arctan (2 * sqrt 2 * v * cos α / (v ^ 2 - 2))],
      by linarith [arctan_lt_zero.mpr hq]⟩

/-- Positivity of `harmonicExitTime v α` for $v > 0$, $\alpha \in [0, \pi/2)$. -/
theorem harmonicExitTime_pos {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    0 < harmonicExitTime v α :=
  pos_of_mul_pos_right (sqrt_two_mul_harmonicExitTime_mem_Ioo hv hα0 hα1).1 (by positivity)

private lemma sin_cos_harmonicExitTime {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) :
    sin (sqrt 2 * harmonicExitTime v α) = 2 * sqrt 2 * v * cos α / harmonicDenom v α ∧
      cos (sqrt 2 * harmonicExitTime v α) = (v ^ 2 - 2) / harmonicDenom v α := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hsq2 : (0 : ℝ) < sqrt 2 := by positivity
  have hDpos := harmonicDenom_pos hv hα0 hα1
  have hrad (h1 : v ^ 2 ≠ 2) : sqrt (1 + (2 * sqrt 2 * v * cos α / (v ^ 2 - 2)) ^ 2) =
      harmonicDenom v α / |v ^ 2 - 2| := by
    refine (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg hDpos.le (abs_nonneg _))).mp ?_
    rw [sq_sqrt (by positivity), div_pow, div_pow, harmonicDenom_sq, ← harmonicDenom_sq_eq, sq_abs]
    field_simp [sub_ne_zero.mpr h1]; rw [sq_sqrt (by norm_num)]; ring
  rw [harmonicExitTime_apply]; split_ifs with h1 h2
  · rw [show sqrt 2 * (Real.pi / (2 * sqrt 2)) = Real.pi / 2 by field_simp [hsq2.ne'],
      sin_pi_div_two, cos_pi_div_two, h1, sub_self, zero_div]
    have hD4 : harmonicDenom v α = 2 * sqrt 2 * v * cos α :=
      (sq_eq_sq₀ hDpos.le (by positivity)).mp <| by
        rw [harmonicDenom_sq, ← harmonicDenom_sq_eq, h1]
        ring_nf
        rw [sq_sqrt (by norm_num), h1]
        ring
    exact ⟨by rw [hD4, div_self (by positivity)], rfl⟩
  · have hr := hrad h1; rw [abs_of_pos (sub_pos.mpr h2)] at hr
    rw [mul_div_cancel₀ _ hsq2.ne', sin_arctan, cos_arctan, hr]
    constructor <;> field_simp [(sub_pos.mpr h2).ne', hDpos.ne']
  · have hlt : v ^ 2 - 2 < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h2) h1)
    have hr := hrad h1; rw [abs_of_neg hlt, neg_sub] at hr
    rw [mul_div_cancel₀ _ hsq2.ne', add_comm Real.pi _, sin_add_pi, cos_add_pi, sin_arctan,
      cos_arctan, hr]
    constructor <;> field_simp [hlt.ne', (sub_pos.mpr (by linarith : v ^ 2 < 2)).ne', hDpos.ne'] <;>
      ring

/-- Exit tangent identity $(v^2 - 2)\sin(\sqrt{2}\,T) = 2\sqrt{2}\,v\cos\alpha\cos(\sqrt{2}\,T)$. -/
theorem harmonicExitTime_tan_eq {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    (v ^ 2 - 2) * Real.sin (Real.sqrt 2 * harmonicExitTime v α) =
      2 * Real.sqrt 2 * v * Real.cos α * Real.cos (Real.sqrt 2 * harmonicExitTime v α) := by
  obtain ⟨hs, hc⟩ := sin_cos_harmonicExitTime hv hα0 hα1; rw [hs, hc]; ring

private lemma norm_sq_harmonicShootOrbit_sub_one (v α t : ℝ) :
    ‖harmonicShootOrbit v α t‖ ^ 2 - 1 = sin (sqrt 2 * t) *
      (((v ^ 2 - 2) / 2) * sin (sqrt 2 * t) - sqrt 2 * v * cos α * cos (sqrt 2 * t)) := by
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num); have hsq2ne : sqrt 2 ≠ 0 := by positivity
  have hcross : 2 * cos (sqrt 2 * t) * ((v * cos α / sqrt 2) * sin (sqrt 2 * t)) =
      sqrt 2 * v * cos α * cos (sqrt 2 * t) * sin (sqrt 2 * t) := by field_simp [hsq2ne]; rw [hsq2]
  rw [norm_sq_euclid2, harmonicShootOrbit_ofLp_zero, harmonicShootOrbit_ofLp_one, sub_sq, hcross]
  simp only [mul_pow, div_pow, hsq2]; ring_nf; rw [sin_sq (sqrt 2 * t), sin_sq α]; ring

/-- At exit time $t = T(v, \alpha)$, $\|\mathbf{x}(T)\| = 1$. -/
theorem harmonicShootOrbit_exit_norm_eq_one {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) : ‖harmonicShootOrbit v α (harmonicExitTime v α)‖ = 1 := by
  have heq := harmonicExitTime_tan_eq hv hα0 hα1
  have hsq : ‖harmonicShootOrbit v α (harmonicExitTime v α)‖ ^ 2 = 1 := by
    have hsub := norm_sq_harmonicShootOrbit_sub_one v α (harmonicExitTime v α)
    have hz : ((v ^ 2 - 2) / 2) * sin (sqrt 2 * harmonicExitTime v α) -
        sqrt 2 * v * cos α * cos (sqrt 2 * harmonicExitTime v α) = 0 := by linarith
    rw [hz, mul_zero] at hsub; linarith
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (harmonicShootOrbit v α (harmonicExitTime v α))])

/-- For $0 < t < T(v, \alpha)$, the particle stays strictly inside the unit disk. -/
theorem harmonicShootOrbit_exit_interior {v α t : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) (ht0 : 0 < t) (ht1 : t < harmonicExitTime v α) :
    ‖harmonicShootOrbit v α t‖ < 1 := by
  have hcosα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hTmem := sqrt_two_mul_harmonicExitTime_mem_Ioo hv hα0 hα1
  set s := sqrt 2 * t; set S := sqrt 2 * harmonicExitTime v α
  have hs0 : 0 < s := by positivity
  have hsT : s < S := mul_lt_mul_of_pos_left ht1 (by positivity)
  have hsin_pos : 0 < sin s := sin_pos_of_mem_Ioo ⟨hs0, hsT.trans hTmem.2⟩
  have hTsin_pos : 0 < sin S := sin_pos_of_mem_Ioo hTmem
  have hdiff : 0 < sin S * cos s - cos S * sin s := by
    rw [← sin_sub]; exact sin_pos_of_mem_Ioo ⟨sub_pos.mpr hsT, by linarith [hTmem.2, hs0]⟩
  have hmul : 0 < sqrt 2 * v * cos α * (sin S * cos s - cos S * sin s) :=
    mul_pos (by positivity) hdiff
  have hprod_eq : sin S * (((v ^ 2 - 2) / 2) * sin s - sqrt 2 * v * cos α * cos s) =
      -(sqrt 2 * v * cos α * (sin S * cos s - cos S * sin s)) := by
    linear_combination (1 / 2 : ℝ) * sin s * harmonicExitTime_tan_eq hv hα0 hα1
  have hneg : ((v ^ 2 - 2) / 2) * sin s - sqrt 2 * v * cos α * cos s < 0 :=
    (mul_neg_iff.mp (by linarith : sin S * _ < 0)).resolve_right (fun h ↦ by linarith) |>.2
  have hsq : ‖harmonicShootOrbit v α t‖ ^ 2 < 1 := by
    have hsub := norm_sq_harmonicShootOrbit_sub_one v α t
    nlinarith [mul_neg_of_pos_of_neg hsin_pos hneg]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hsq)

private lemma harmonicShootOrbit_exit_ofLp {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) :
    (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0 =
        (-v ^ 2 * cos (2 * α) - 2) / harmonicDenom v α ∧
      (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 =
        v ^ 2 * sin (2 * α) / harmonicDenom v α := by
  obtain ⟨hs, hc⟩ := sin_cos_harmonicExitTime hv hα0 hα1
  have hsq2ne : sqrt 2 ≠ 0 := by positivity
  have hDne := (harmonicDenom_pos hv hα0 hα1).ne'
  exact ⟨by rw [harmonicShootOrbit_ofLp_zero, hc, hs, cos_two_mul]; field_simp [hsq2ne, hDne]; ring,
    by rw [harmonicShootOrbit_ofLp_one, hs, sin_two_mul]; field_simp [hsq2ne, hDne]⟩

/-- Closed-form `arccos` formula for `harmonicExitAngle v α`. -/
theorem harmonicExitAngle_eq_arccos {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) : harmonicExitAngle v α = Real.arccos
      ((-v ^ 2 * Real.cos (2 * α) - 2) /
        Real.sqrt (v ^ 4 + 4 * v ^ 2 * Real.cos (2 * α) + 4)) := by
  rw [harmonicExitAngle_apply, (harmonicShootOrbit_exit_ofLp hv hα0 hα1).1, harmonicDenom]

/-- Exit position equals `unitNormal (harmonicExitAngle v α)`. -/
theorem harmonicShootOrbit_exit_eq_unitNormal {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) :
    harmonicShootOrbit v α (harmonicExitTime v α) = unitNormal (harmonicExitAngle v α) := by
  obtain ⟨_, hx1⟩ := harmonicShootOrbit_exit_ofLp hv hα0 hα1
  have hsq : (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0 ^ 2 +
      (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 ^ 2 = 1 := by
    rw [← norm_sq_euclid2, harmonicShootOrbit_exit_norm_eq_one hv hα0 hα1, one_pow]
  have hx1_sq : 0 ≤ (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 ^ 2 := sq_nonneg _
  have hx0_le : |(harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith
  have hx1_nonneg : 0 ≤ (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 := by
    rw [hx1]; have := harmonicDenom_pos hv hα0 hα1
    have := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : 2 * α ≤ Real.pi); positivity
  apply euclid2_ext
  · rw [unitNormal_ofLp_zero, harmonicExitAngle_apply]
    exact (cos_arccos (abs_le.mp hx0_le).1 (abs_le.mp hx0_le).2).symm
  · rw [unitNormal_ofLp_one, harmonicExitAngle_apply, sin_arccos,
      show 1 - (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0 ^ 2 =
        (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 ^ 2 by linarith, sqrt_sq hx1_nonneg]

/-- For $v > 0$ and $\alpha \in [0, \pi/2)$, `harmonicExitAngle v α` lies in $(0, \pi]$. -/
theorem harmonicExitAngle_mem_Ioc {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α)
    (hα1 : α < Real.pi / 2) : harmonicExitAngle v α ∈ Set.Ioc 0 Real.pi := by
  refine ⟨arccos_pos.mpr ?_, arccos_le_pi _⟩
  by_contra hge; push Not at hge
  have hsq : (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 0 ^ 2 +
      (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 ^ 2 = 1 := by
    rw [← norm_sq_euclid2, harmonicShootOrbit_exit_norm_eq_one hv hα0 hα1, one_pow]
  have hx1 : (harmonicShootOrbit v α (harmonicExitTime v α)).ofLp 1 = 0 := by nlinarith
  have hsin : sin (2 * α) = 0 := by
    have h := (harmonicShootOrbit_exit_ofLp hv hα0 hα1).2; rw [hx1] at h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right
      (harmonicDenom_pos hv hα0 hα1).ne')).resolve_left (by positivity)
  have hα0' : α = 0 := by_contra fun hne ↦ (sin_pos_of_pos_of_lt_pi
    (by linarith [lt_of_le_of_ne hα0 (Ne.symm hne)]) (by linarith)).ne' hsin
  have hx0' := (harmonicShootOrbit_exit_ofLp hv hα0 hα1).1
  rw [hα0', harmonicDenom, mul_zero, cos_zero, mul_one,
    show v ^ 4 + 4 * v ^ 2 * 1 + 4 = (v ^ 2 + 2) ^ 2 by ring, sqrt_sq (by positivity),
    show (-v ^ 2 - 2) / (v ^ 2 + 2) = -1 by field_simp [show v ^ 2 + 2 ≠ 0 by positivity]; ring]
    at hx0'
  rw [hα0'] at hge; linarith

/-- At $\alpha = 0$ (radial launch), the particle exits at $(-1, 0)$, so $\Phi(v, 0) = \pi$. -/
theorem harmonicExitAngle_zero {v : ℝ} (hv : 0 < v) : harmonicExitAngle v 0 = Real.pi := by
  rw [harmonicExitAngle_eq_arccos hv le_rfl (half_pos Real.pi_pos), mul_zero, cos_zero, mul_one,
    show v ^ 4 + 4 * v ^ 2 * 1 + 4 = (v ^ 2 + 2) ^ 2 by ring, sqrt_sq (by positivity),
    show (-v ^ 2 - 2) / (v ^ 2 + 2) = -1 by field_simp [show v ^ 2 + 2 ≠ 0 by positivity]; ring,
    arccos_neg_one]

/-- Exact tangent relation (`Tomography.tex:673`):
$\tan\Phi = \sin(2\alpha) / (-\cos(2\alpha) - 2/v^2)$. -/
theorem harmonicExitAngle_tan_eq {v α : ℝ} (hv : 0 < v) (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (hden : -Real.cos (2 * α) - 2 / v ^ 2 ≠ 0) :
    Real.tan (harmonicExitAngle v α) = Real.sin (2 * α) / (-Real.cos (2 * α) - 2 / v ^ 2) := by
  have horb := harmonicShootOrbit_exit_eq_unitNormal hv hα0 hα1
  obtain ⟨hx0, hx1⟩ := harmonicShootOrbit_exit_ofLp hv hα0 hα1
  have hcos : cos (harmonicExitAngle v α) = (-v ^ 2 * cos (2 * α) - 2) / harmonicDenom v α := by
    rw [← unitNormal_ofLp_zero, ← horb, hx0]
  have hsin : sin (harmonicExitAngle v α) = v ^ 2 * sin (2 * α) / harmonicDenom v α := by
    rw [← unitNormal_ofLp_one, ← horb, hx1]
  have hcos_ne : (-v ^ 2 * cos (2 * α) - 2) / harmonicDenom v α ≠ 0 := div_ne_zero
    (fun h0 ↦ hden <| by field_simp [hv.ne']; linarith) (harmonicDenom_pos hv hα0 hα1).ne'
  rw [tan_eq_sin_div_cos, hsin, hcos]
  field_simp [hv.ne', (harmonicDenom_pos hv hα0 hα1).ne', hden, hcos_ne]

/-- Infinite-speed limit $\lim_{v \to \infty} \Phi(v, \alpha) = \pi - 2\alpha$
(`Tomography.tex:675`). -/
theorem harmonicExitAngle_tendsto_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    Tendsto (fun v ↦ harmonicExitAngle v α) atTop (𝓝 (Real.pi - 2 * α)) := by
  have hinv (k : ℕ) (hk : k ≠ 0) : Tendsto (fun v : ℝ ↦ 1 / v ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)
  have hnum : Tendsto (fun v : ℝ ↦ -cos (2 * α) - 2 * (1 / v ^ 2)) atTop (𝓝 (-cos (2 * α))) := by
    simpa using tendsto_const_nhds.sub ((hinv 2 two_ne_zero).const_mul 2)
  have hden : Tendsto (fun v : ℝ ↦
      sqrt (1 + 4 * cos (2 * α) * (1 / v ^ 2) + 4 * (1 / v ^ 4))) atTop (𝓝 1) := by
    simpa using ((((hinv 2 two_ne_zero).const_mul (4 * cos (2 * α))).const_add 1).add
      ((hinv 4 (by norm_num)).const_mul 4)).sqrt
  have hcos_lim : Tendsto (fun v : ℝ ↦ (-v ^ 2 * cos (2 * α) - 2) /
      sqrt (v ^ 4 + 4 * v ^ 2 * cos (2 * α) + 4)) atTop (𝓝 (-cos (2 * α))) := by
    have hdiv : Tendsto (fun v : ℝ ↦ (-cos (2 * α) - 2 * (1 / v ^ 2)) /
        sqrt (1 + 4 * cos (2 * α) * (1 / v ^ 2) + 4 * (1 / v ^ 4))) atTop
        (𝓝 (-cos (2 * α))) := by
      simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
    have hsq_eq : sqrt (v ^ 4 + 4 * v ^ 2 * cos (2 * α) + 4) =
        v ^ 2 * sqrt (1 + 4 * cos (2 * α) * (1 / v ^ 2) + 4 * (1 / v ^ 4)) := by
      conv_rhs => lhs; rw [← sqrt_sq hv2.le]
      rw [← sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hv2.ne']
    rw [hsq_eq]; field_simp [hv2.ne']
  have harc : arccos (-cos (2 * α)) = Real.pi - 2 * α := by
    rw [← cos_pi_sub, arccos_cos (by linarith) (by linarith)]
  refine (harc ▸ continuous_arccos.continuousAt.tendsto.comp hcos_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  exact (harmonicExitAngle_eq_arccos hv hα0 hα1).symm

private noncomputable def exitCosFactor (v c : ℝ) : ℝ :=
  (-v ^ 2 * c - 2) / sqrt (v ^ 4 + 4 * v ^ 2 * c + 4)

private lemma neg_one_lt_cos_two_mul {α : ℝ} (hα : α ∈ Ico 0 (Real.pi / 2)) : -1 < cos (2 * α) := by
  rcases eq_or_lt_of_le hα.1 with rfl | _
  · simp
  · exact cos_pi ▸ strictAntiOn_cos ⟨by linarith, by linarith [hα.2]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [hα.2])

private lemma exitCosFactor_denom_pos {v c : ℝ} (hv : 0 < v) (hc : -1 < c) :
    0 < v ^ 4 + 4 * v ^ 2 * c + 4 := by
  have : (v ^ 2 - 2) ^ 2 + 4 * v ^ 2 * (1 + c) = v ^ 4 + 4 * v ^ 2 * c + 4 := by ring
  nlinarith [sq_nonneg (v ^ 2 - 2), mul_pos (sq_pos_of_pos hv) (show 0 < 1 + c by linarith)]

private lemma abs_exitCosFactor_le_one {v c : ℝ} (hv : 0 < v) (hc1 : -1 < c) (hc2 : c ≤ 1) :
    |exitCosFactor v c| ≤ 1 := by
  have hD := exitCosFactor_denom_pos hv hc1
  rw [← sq_le_one_iff_abs_le_one, exitCosFactor, div_pow, sq_sqrt hD.le, div_le_one hD]
  have h1c : c ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨hc1.le, hc2⟩
  have : (v ^ 4 + 4 * v ^ 2 * c + 4) - (-v ^ 2 * c - 2) ^ 2 = v ^ 4 * (1 - c ^ 2) := by ring
  linarith [mul_nonneg (pow_nonneg hv.le 4) (sub_nonneg.mpr h1c)]

private lemma continuousOn_exitCosFactor {v : ℝ} (hv : 0 < v) :
    ContinuousOn (exitCosFactor v) (Ioi (-1 : ℝ)) :=
  ContinuousOn.div (by fun_prop) (by fun_prop)
    fun _ hc ↦ (sqrt_pos.mpr (exitCosFactor_denom_pos hv hc)).ne'

private lemma harmonicExitAngle_tendsto_of_ne {v : ℝ} (hv : 0 < v) (hv2 : v ^ 2 ≠ 2) :
    Tendsto (harmonicExitAngle v) (𝓝[<] (Real.pi / 2)) (𝓝 (arccos (exitCosFactor v (-1)))) := by
  have hcont : Continuous fun α : ℝ ↦ arccos (exitCosFactor v (cos (2 * α))) :=
    continuous_arccos.comp <| Continuous.div (by fun_prop) (by fun_prop) fun α ↦ by
      refine (sqrt_pos.mpr ?_).ne'
      rw [show v ^ 4 + 4 * v ^ 2 * cos (2 * α) + 4 =
        (v ^ 2 - 2) ^ 2 + 4 * v ^ 2 * (1 + cos (2 * α)) by ring]
      have h1 : 0 ≤ 1 + cos (2 * α) := by linarith [neg_one_le_cos (2 * α)]
      have hpos : 0 < (v ^ 2 - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hv2); positivity
  have hval : arccos (exitCosFactor v (cos (2 * (Real.pi / 2)))) =
      arccos (exitCosFactor v (-1)) := by rw [show 2 * (Real.pi / 2) = Real.pi by ring, cos_pi]
  refine (hval ▸ hcont.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with α hα
  exact (harmonicExitAngle_eq_arccos hv hα.1.le hα.2).symm

private lemma hasDerivAt_exitCosFactor {v c : ℝ} (hv : 0 < v) (hc : -1 < c) :
    HasDerivAt (exitCosFactor v) (-v ^ 4 * (v ^ 2 + 2 * c) /
      ((v ^ 4 + 4 * v ^ 2 * c + 4) * sqrt (v ^ 4 + 4 * v ^ 2 * c + 4))) c := by
  have hDpos := exitCosFactor_denom_pos hv hc
  have hSpos : 0 < sqrt (v ^ 4 + 4 * v ^ 2 * c + 4) := sqrt_pos.mpr hDpos
  have hN : HasDerivAt (fun x : ℝ ↦ -v ^ 2 * x - 2) (-v ^ 2) c := by
    simpa using ((hasDerivAt_id c).const_mul (-v ^ 2)).sub_const 2
  have hD : HasDerivAt (fun x : ℝ ↦ v ^ 4 + 4 * v ^ 2 * x + 4) (4 * v ^ 2) c := by
    simpa using (((hasDerivAt_id c).const_mul (4 * v ^ 2)).const_add (v ^ 4)).add_const 4
  refine (hN.div (hD.sqrt hDpos.ne') hSpos.ne').congr_deriv ?_
  rw [sq_sqrt hDpos.le]; field_simp [hSpos.ne', hDpos.ne']
  rw [show v ^ 2 * (v ^ 2 + 4 * c) + 4 = v ^ 4 + 4 * v ^ 2 * c + 4 by ring, sq_sqrt hDpos.le]; ring

private lemma harmonicExitAngle_lt_of_cosFactor {v α₁ α₂ : ℝ} (hv : 0 < v)
    (hα₁ : α₁ ∈ Ico 0 (Real.pi / 2)) (hα₂ : α₂ ∈ Ico 0 (Real.pi / 2))
    (hlt : exitCosFactor v (cos (2 * α₂)) < exitCosFactor v (cos (2 * α₁))) :
    harmonicExitAngle v α₁ < harmonicExitAngle v α₂ := by
  rw [harmonicExitAngle_eq_arccos hv hα₁.1 hα₁.2, harmonicExitAngle_eq_arccos hv hα₂.1 hα₂.2]
  exact strictAntiOn_arccos
    (abs_le.mp (abs_exitCosFactor_le_one hv (neg_one_lt_cos_two_mul hα₂) (cos_le_one _)))
    (abs_le.mp (abs_exitCosFactor_le_one hv (neg_one_lt_cos_two_mul hα₁) (cos_le_one _))) hlt

private lemma continuousOn_harmonicExitAngle {v : ℝ} (hv : 0 < v) :
    ContinuousOn (harmonicExitAngle v) (Ico 0 (Real.pi / 2)) :=
  (continuous_arccos.continuousOn.comp ((continuousOn_exitCosFactor hv).comp
      (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      fun _ hα ↦ neg_one_lt_cos_two_mul hα) (mapsTo_univ _ _)).congr
    fun _ hα ↦ harmonicExitAngle_eq_arccos hv hα.1 hα.2

/-- In the low-speed regime $0 < v < \sqrt{2}$, $-\cos(2\alpha) - 2/v^2 < 0$ everywhere. -/
theorem harmonicLowSpeed_denom_neg {v : ℝ} (hv0 : 0 < v) (hv2 : v < Real.sqrt 2) (α : ℝ) :
    -Real.cos (2 * α) - 2 / v ^ 2 < 0 := by
  have : 1 < 2 / v ^ 2 := (one_lt_div (sq_pos_of_pos hv0)).mpr (sq_lt_two_of_lt_sqrt hv0.le hv2)
  linarith [neg_one_le_cos (2 * α)]

/-- Optimal injection angle $\alpha_*(v) = \frac{1}{2}\arccos(-v^2/2)$ ($0 < v < \sqrt{2}$). -/
noncomputable def harmonicLowSpeedMinAngle (v : ℝ) : ℝ := (1 / 2 : ℝ) * arccos (-v ^ 2 / 2)
theorem harmonicLowSpeedMinAngle_def :
    harmonicLowSpeedMinAngle = fun v : ℝ ↦ (1 / 2 : ℝ) * arccos (-v ^ 2 / 2) := by rfl
@[simp, grind =] theorem harmonicLowSpeedMinAngle_apply (v : ℝ) :
    harmonicLowSpeedMinAngle v = (1 / 2 : ℝ) * arccos (-v ^ 2 / 2) := by rfl

/-- Minimum exit angle $\Phi_{\min}(v) = \arccos(-\sqrt{4 - v^4}/2)$ (`Tomography.tex:681`). -/
noncomputable def harmonicLowSpeedMinPhi (v : ℝ) : ℝ := arccos (-sqrt (4 - v ^ 4) / 2)
theorem harmonicLowSpeedMinPhi_def :
    harmonicLowSpeedMinPhi = fun v : ℝ ↦ arccos (-sqrt (4 - v ^ 4) / 2) := by rfl
@[simp, grind =] theorem harmonicLowSpeedMinPhi_apply (v : ℝ) :
    harmonicLowSpeedMinPhi v = arccos (-sqrt (4 - v ^ 4) / 2) := by rfl

/-- For $0 < v < \sqrt{2}$, the minimizer $\alpha_*(v)$ lies in $(\pi/4, \pi/2)$. -/
theorem harmonicLowSpeedMinAngle_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv2 : v < Real.sqrt 2) :
    harmonicLowSpeedMinAngle v ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) := by
  have hvsq := sq_lt_two_of_lt_sqrt hv0.le hv2
  have ha1 : Real.pi / 2 < arccos (-v ^ 2 / 2) :=
    pi_div_two_lt_arccos.mpr (by have := sq_pos_of_pos hv0; linarith)
  have ha2 : arccos (-v ^ 2 / 2) < Real.pi := arccos_lt_pi.mpr (by linarith)
  rw [harmonicLowSpeedMinAngle_apply]; exact ⟨by linarith, by linarith⟩

private lemma exitCosFactor_strictAntiOn {v : ℝ} {D : Set ℝ} (hv : 0 < v) (hconv : Convex ℝ D)
    (hD : D ⊆ Ioi (-1 : ℝ)) (hpos : ∀ c ∈ interior D, 0 < v ^ 2 + 2 * c) :
    StrictAntiOn (exitCosFactor v) D := by
  refine strictAntiOn_of_deriv_neg hconv ((continuousOn_exitCosFactor hv).mono hD) fun c hc ↦ ?_
  have hc1 := hD (interior_subset hc); rw [(hasDerivAt_exitCosFactor hv hc1).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hv 4)) (hpos c hc))
    (mul_pos (exitCosFactor_denom_pos hv hc1) (sqrt_pos.mpr (exitCosFactor_denom_pos hv hc1)))

private lemma exitCosFactor_strictMonoOn {v : ℝ} {D : Set ℝ} (hv : 0 < v) (hconv : Convex ℝ D)
    (hD : D ⊆ Ioi (-1 : ℝ)) (hneg : ∀ c ∈ interior D, v ^ 2 + 2 * c < 0) :
    StrictMonoOn (exitCosFactor v) D := by
  refine strictMonoOn_of_deriv_pos hconv ((continuousOn_exitCosFactor hv).mono hD) fun c hc ↦ ?_
  have hc1 := hD (interior_subset hc); rw [(hasDerivAt_exitCosFactor hv hc1).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos hv 4)) (hneg c hc))
    (mul_pos (exitCosFactor_denom_pos hv hc1) (sqrt_pos.mpr (exitCosFactor_denom_pos hv hc1)))

private lemma cos_two_mul_minAngle {v : ℝ} (hv0 : 0 < v) (hv2 : v < sqrt 2) :
    cos (2 * harmonicLowSpeedMinAngle v) = -v ^ 2 / 2 := by
  have hvsq := sq_lt_two_of_lt_sqrt hv0.le hv2
  rw [harmonicLowSpeedMinAngle_apply,
    show 2 * ((1 / 2 : ℝ) * arccos (-v ^ 2 / 2)) = arccos (-v ^ 2 / 2) by ring]
  exact cos_arccos (by linarith) (by nlinarith [sq_nonneg v])

private lemma harmonicExitAngle_lowSpeed_strictAntiOn {v : ℝ} (hv0 : 0 < v) (hv2 : v < sqrt 2) :
    StrictAntiOn (harmonicExitAngle v) (Icc 0 (harmonicLowSpeedMinAngle v)) := by
  have hvsq := sq_lt_two_of_lt_sqrt hv0.le hv2
  have hmin := harmonicLowSpeedMinAngle_mem_Ioo hv0 hv2
  have hanti_f := exitCosFactor_strictAntiOn hv0 (convex_Icc (-v ^ 2 / 2) 1)
    (fun _ hc ↦ by rw [mem_Ioi]; linarith [hc.1, hvsq])
    fun c hc ↦ by rw [interior_Icc] at hc; linarith [hc.1]
  intro α₁ hα₁ α₂ hα₂ hlt
  have hcos : cos (2 * α₂) < cos (2 * α₁) := strictAntiOn_cos ⟨by linarith [hα₁.1],
    by linarith [hα₁.2, hmin.2]⟩ ⟨by linarith [hα₂.1], by linarith [hα₂.2, hmin.2]⟩ (by linarith)
  have hc₂ : -v ^ 2 / 2 ≤ cos (2 * α₂) := cos_two_mul_minAngle hv0 hv2 ▸
    strictAntiOn_cos.antitoneOn ⟨by linarith [hα₂.1], by linarith [hα₂.2, hmin.2]⟩
      ⟨by linarith [hmin.1, Real.pi_pos], by linarith [hmin.2]⟩ (by linarith [hα₂.2])
  exact harmonicExitAngle_lt_of_cosFactor hv0 ⟨hα₂.1, hα₂.2.trans_lt hmin.2⟩
    ⟨hα₁.1, hα₁.2.trans_lt hmin.2⟩ (hanti_f ⟨hc₂, cos_le_one _⟩
      ⟨hc₂.trans hcos.le, cos_le_one _⟩ hcos)

private lemma harmonicExitAngle_lowSpeed_strictMonoOn {v : ℝ} (hv0 : 0 < v) (hv2 : v < sqrt 2) :
    StrictMonoOn (harmonicExitAngle v) (Ico (harmonicLowSpeedMinAngle v) (Real.pi / 2)) := by
  have hmin := harmonicLowSpeedMinAngle_mem_Ioo hv0 hv2
  have hmono_f := exitCosFactor_strictMonoOn hv0 (convex_Ioc (-1 : ℝ) (-v ^ 2 / 2))
    (fun _ hc ↦ hc.1) fun c hc ↦ by rw [interior_Ioc] at hc; linarith [hc.2]
  intro α₁ hα₁ α₂ hα₂ hlt
  have hα₁0 : 0 ≤ α₁ := by linarith [hmin.1, Real.pi_pos, hα₁.1]
  have hα₂0 : 0 ≤ α₂ := by linarith [hmin.1, Real.pi_pos, hα₂.1]
  have hcos : cos (2 * α₂) < cos (2 * α₁) := strictAntiOn_cos
    ⟨by linarith, by linarith [hα₁.2]⟩ ⟨by linarith, by linarith [hα₂.2]⟩ (by linarith)
  have hc₁ : cos (2 * α₁) ≤ -v ^ 2 / 2 := cos_two_mul_minAngle hv0 hv2 ▸
    strictAntiOn_cos.antitoneOn ⟨by linarith [hmin.1, Real.pi_pos], by linarith [hmin.2]⟩
      ⟨by linarith, by linarith [hα₁.2]⟩ (by linarith [hα₁.1])
  exact harmonicExitAngle_lt_of_cosFactor hv0 ⟨hα₁0, hα₁.2⟩ ⟨hα₂0, hα₂.2⟩
    (hmono_f ⟨neg_one_lt_cos_two_mul ⟨hα₂0, hα₂.2⟩, hcos.le.trans hc₁⟩
      ⟨neg_one_lt_cos_two_mul ⟨hα₁0, hα₁.2⟩, hc₁⟩ hcos)

/-- Minimum theorem for low-speed harmonic scattering (`Tomography.tex:681`). -/
theorem harmonicExitAngle_lowSpeed_min {v : ℝ} (hv0 : 0 < v) (hv2 : v < Real.sqrt 2) :
    harmonicExitAngle v (harmonicLowSpeedMinAngle v) = harmonicLowSpeedMinPhi v ∧
      (∀ α ∈ Set.Ico 0 (Real.pi / 2), harmonicLowSpeedMinPhi v ≤ harmonicExitAngle v α) ∧
      (∀ α ∈ Set.Ico 0 (Real.pi / 2),
        harmonicExitAngle v α = harmonicLowSpeedMinPhi v → α = harmonicLowSpeedMinAngle v) := by
  have hvsq := sq_lt_two_of_lt_sqrt hv0.le hv2
  have hmin := harmonicLowSpeedMinAngle_mem_Ioo hv0 hv2
  have hαmin0 : 0 ≤ harmonicLowSpeedMinAngle v := by linarith [hmin.1, Real.pi_pos]
  have hval : harmonicExitAngle v (harmonicLowSpeedMinAngle v) = harmonicLowSpeedMinPhi v := by
    rw [harmonicExitAngle_eq_arccos hv0 hαmin0 hmin.2, harmonicLowSpeedMinPhi_apply,
      cos_two_mul_minAngle hv0 hv2]
    congr 1; have h4 : 0 < 4 - v ^ 4 := by nlinarith [sq_nonneg v]
    rw [show v ^ 4 + 4 * v ^ 2 * (-v ^ 2 / 2) + 4 = 4 - v ^ 4 by ring,
      show -v ^ 2 * (-v ^ 2 / 2) - 2 = -(4 - v ^ 4) / 2 by ring]
    field_simp [(sqrt_pos.mpr h4).ne']; nlinarith [sq_sqrt h4.le]
  have hanti := harmonicExitAngle_lowSpeed_strictAntiOn hv0 hv2
  have hmono := harmonicExitAngle_lowSpeed_strictMonoOn hv0 hv2
  refine ⟨hval, fun α hα ↦ ?_, fun α hα heq ↦ ?_⟩
  · rcases le_or_gt α (harmonicLowSpeedMinAngle v) with hle | hgt
    · exact hval ▸ hanti.antitoneOn ⟨hα.1, hle⟩ ⟨hαmin0, le_rfl⟩ hle
    · exact hval ▸ hmono.monotoneOn ⟨le_rfl, hmin.2⟩ ⟨hgt.le, hα.2⟩ hgt.le
  · rcases lt_trichotomy α (harmonicLowSpeedMinAngle v) with hlt | rfl | hgt
    · exact False.elim ((hanti ⟨hα.1, hlt.le⟩ ⟨hαmin0, le_rfl⟩ hlt).ne' (heq.trans hval.symm))
    · rfl
    · exact False.elim ((hmono ⟨le_rfl, hmin.2⟩ ⟨hgt.le, hα.2⟩ hgt).ne (hval.trans heq.symm))

private lemma harmonicExitAngle_lowSpeed_tendsto {v : ℝ} (hv0 : 0 < v) (hv2 : v < sqrt 2) :
    Tendsto (harmonicExitAngle v) (𝓝[<] (Real.pi / 2)) (𝓝 Real.pi) := by
  have hvsq := sq_lt_two_of_lt_sqrt hv0.le hv2
  have hval : arccos (exitCosFactor v (-1)) = Real.pi := by
    rw [exitCosFactor, show v ^ 4 + 4 * v ^ 2 * (-1) + 4 = (2 - v ^ 2) ^ 2 by ring,
      sqrt_sq (by linarith), show (-v ^ 2 * (-1) - 2) / (2 - v ^ 2) = -1 by
        field_simp [show 2 - v ^ 2 ≠ 0 by linarith]; ring, arccos_neg_one]
  exact hval ▸ harmonicExitAngle_tendsto_of_ne hv0 hvsq.ne

/-- Low-speed image (`Tomography.tex:681`):
for $0 < v < \sqrt{2}$, $\Phi(v, [0, \pi/2)) = [\Phi_{\min}(v), \pi]$. -/
theorem harmonicExitAngle_lowSpeed_image {v : ℝ} (hv0 : 0 < v) (hv2 : v < Real.sqrt 2) :
    harmonicExitAngle v '' Set.Ico 0 (Real.pi / 2) =
      Set.Icc (harmonicLowSpeedMinPhi v) Real.pi := by
  have hmin := harmonicLowSpeedMinAngle_mem_Ioo hv0 hv2
  obtain ⟨hval_min, hge, _⟩ := harmonicExitAngle_lowSpeed_min hv0 hv2
  ext Φ; constructor
  · rintro ⟨α, hα, rfl⟩; exact ⟨hge α hα, (harmonicExitAngle_mem_Ioc hv0 hα.1 hα.2).2⟩
  · intro hΦ
    have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := harmonicLowSpeedMinAngle v)
      (by linarith [hmin.1, Real.pi_pos])
      ((continuousOn_harmonicExitAngle hv0).mono (Icc_subset_Ico_right hmin.2))
    rw [harmonicExitAngle_zero hv0, hval_min] at hivt
    obtain ⟨α, hα, rfl⟩ := hivt hΦ; exact ⟨α, ⟨hα.1, hα.2.trans_lt hmin.2⟩, rfl⟩

/-- Low-speed two-to-one scattering (`Tomography.tex:681`):
every $\Phi \in (\Phi_{\min}(v), \pi)$ has exactly two preimages in $(0, \pi/2)$. -/
theorem harmonicExitAngle_lowSpeed_two_preimages {v Φ : ℝ} (hv0 : 0 < v) (hv2 : v < Real.sqrt 2)
    (hΦ1 : harmonicLowSpeedMinPhi v < Φ) (hΦ2 : Φ < Real.pi) :
    ∃ α₁ ∈ Set.Ioo 0 (harmonicLowSpeedMinAngle v),
      ∃ α₂ ∈ Set.Ioo (harmonicLowSpeedMinAngle v) (Real.pi / 2),
        harmonicExitAngle v α₁ = Φ ∧ harmonicExitAngle v α₂ = Φ ∧
        ∀ α ∈ Set.Ioo 0 (Real.pi / 2), harmonicExitAngle v α = Φ → α = α₁ ∨ α = α₂ := by
  have hmin := harmonicLowSpeedMinAngle_mem_Ioo hv0 hv2
  have hαmin0 : 0 ≤ harmonicLowSpeedMinAngle v := by linarith [hmin.1, Real.pi_pos]
  obtain ⟨hval_min, _, _⟩ := harmonicExitAngle_lowSpeed_min hv0 hv2
  have hanti := harmonicExitAngle_lowSpeed_strictAntiOn hv0 hv2
  have hmono := harmonicExitAngle_lowSpeed_strictMonoOn hv0 hv2
  have hivt1 := intermediate_value_Ioo' (a := (0 : ℝ)) (b := harmonicLowSpeedMinAngle v) hαmin0
    ((continuousOn_harmonicExitAngle hv0).mono (Icc_subset_Ico_right hmin.2))
  rw [harmonicExitAngle_zero hv0, hval_min] at hivt1
  obtain ⟨α₁, hα₁, hα₁_eq⟩ := hivt1 ⟨hΦ1, hΦ2⟩
  obtain ⟨b, hb_gt, hb_mem⟩ :=
    ((harmonicExitAngle_lowSpeed_tendsto hv0 hv2).eventually (lt_mem_nhds hΦ2)).and
      (Ioo_mem_nhdsLT hmin.2) |>.exists
  have hivt2 := intermediate_value_Ioo (a := harmonicLowSpeedMinAngle v) (b := b)
    (by linarith [hb_mem.1]) ((continuousOn_harmonicExitAngle hv0).mono
      fun _ hx ↦ ⟨hαmin0.trans hx.1, hx.2.trans_lt hb_mem.2⟩)
  rw [hval_min] at hivt2; obtain ⟨α₂, hα₂, hα₂_eq⟩ := hivt2 ⟨hΦ1, hb_gt⟩
  have hα₂_in : α₂ ∈ Ioo (harmonicLowSpeedMinAngle v) (Real.pi / 2) :=
    ⟨hα₂.1, hα₂.2.trans hb_mem.2⟩
  refine ⟨α₁, hα₁, α₂, hα₂_in, hα₁_eq, hα₂_eq, fun α hα hα_eq ↦ ?_⟩
  rcases lt_trichotomy α (harmonicLowSpeedMinAngle v) with hlt | heq | hgt
  · exact Or.inl (hanti.injOn ⟨hα.1.le, hlt.le⟩ ⟨hα₁.1.le, hα₁.2.le⟩ (hα_eq.trans hα₁_eq.symm))
  · exfalso; rw [heq, hval_min] at hα_eq; linarith
  · exact Or.inr (hmono.injOn ⟨hgt.le, hα.2⟩ ⟨hα₂_in.1.le, hα₂_in.2⟩ (hα_eq.trans hα₂_eq.symm))

/-- High-speed monotonicity ($v > \sqrt{2}$): $\Phi(v, \cdot)$ is strictly decreasing on
$[0, \pi/2)$ (`Tomography.tex:684`). -/
theorem harmonicExitAngle_highSpeed_strictAntiOn {v : ℝ} (hv : Real.sqrt 2 < v) :
    StrictAntiOn (harmonicExitAngle v) (Set.Ico 0 (Real.pi / 2)) := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < sqrt 2).trans hv
  have hvsq := two_lt_sq_of_sqrt_lt hv
  have hanti_f := exitCosFactor_strictAntiOn hv0 (convex_Ioc (-1 : ℝ) 1) (fun _ hc ↦ hc.1)
    fun c hc ↦ by rw [interior_Ioc] at hc; linarith [hc.1]
  intro α₁ hα₁ α₂ hα₂ hlt
  have hcos : cos (2 * α₂) < cos (2 * α₁) := strictAntiOn_cos
    ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩ ⟨by linarith [hα₂.1], by linarith [hα₂.2]⟩
    (by linarith)
  exact harmonicExitAngle_lt_of_cosFactor hv0 hα₂ hα₁
    (hanti_f ⟨neg_one_lt_cos_two_mul hα₂, cos_le_one _⟩
      ⟨neg_one_lt_cos_two_mul hα₁, cos_le_one _⟩ hcos)

/-- High-speed limit $\lim_{\alpha \to \pi/2^-} \Phi(v, \alpha) = 0$ for $v > \sqrt{2}$
(`Tomography.tex:684`). -/
theorem harmonicExitAngle_highSpeed_tendsto {v : ℝ} (hv : Real.sqrt 2 < v) :
    Tendsto (harmonicExitAngle v) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < sqrt 2).trans hv
  have hvsq := two_lt_sq_of_sqrt_lt hv
  have hval : arccos (exitCosFactor v (-1)) = 0 := by
    rw [exitCosFactor, show v ^ 4 + 4 * v ^ 2 * (-1) + 4 = (v ^ 2 - 2) ^ 2 by ring,
      sqrt_sq (by linarith), show (-v ^ 2 * (-1) - 2) / (v ^ 2 - 2) = 1 by
        field_simp [show v ^ 2 - 2 ≠ 0 by linarith], arccos_one]
  exact hval ▸ harmonicExitAngle_tendsto_of_ne hv0 hvsq.ne'

/-- High-speed image on $[0, \pi/2)$: for $v > \sqrt{2}$, $\Phi(v, [0, \pi/2)) = (0, \pi]$. -/
theorem harmonicExitAngle_highSpeed_image {v : ℝ} (hv : Real.sqrt 2 < v) :
    harmonicExitAngle v '' Set.Ico 0 (Real.pi / 2) = Set.Ioc 0 Real.pi := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < sqrt 2).trans hv
  ext Φ; constructor
  · rintro ⟨α, hα, rfl⟩; exact harmonicExitAngle_mem_Ioc hv0 hα.1 hα.2
  · intro hΦ
    obtain ⟨b, hb_lt, hb_mem⟩ :=
      ((harmonicExitAngle_highSpeed_tendsto hv).eventually (gt_mem_nhds hΦ.1)).and
        (Ioo_mem_nhdsLT (half_pos Real.pi_pos)) |>.exists
    have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := b) hb_mem.1.le
      ((continuousOn_harmonicExitAngle hv0).mono (Icc_subset_Ico_right hb_mem.2))
    rw [harmonicExitAngle_zero hv0] at hivt
    obtain ⟨α, hα, hα_eq⟩ := hivt ⟨hb_lt.le, hΦ.2⟩
    exact ⟨α, ⟨hα.1, hα.2.trans_lt hb_mem.2⟩, hα_eq⟩

/-- Odd-reflected exit angle $\tilde{\Phi}(v, \alpha) \in [0, 2\pi)$ on $[-\pi/2, \pi/2)$. -/
noncomputable def harmonicExitAngleExt (v α : ℝ) : ℝ :=
  if α = -(Real.pi / 2) then 0 else if 0 ≤ α then harmonicExitAngle v α
  else 2 * Real.pi - harmonicExitAngle v (-α)
theorem harmonicExitAngleExt_def : harmonicExitAngleExt = fun v α : ℝ ↦
    if α = -(Real.pi / 2) then 0 else if 0 ≤ α then harmonicExitAngle v α
    else 2 * Real.pi - harmonicExitAngle v (-α) := by rfl
@[simp, grind =] theorem harmonicExitAngleExt_apply (v α : ℝ) : harmonicExitAngleExt v α =
    if α = -(Real.pi / 2) then 0 else if 0 ≤ α then harmonicExitAngle v α
    else 2 * Real.pi - harmonicExitAngle v (-α) := by rfl

/-- High-speed full-circle bijection (`Tomography.tex:684`): for $v > \sqrt{2}$,
$\tilde{\Phi}(v, \cdot)$ maps $[-\pi/2, \pi/2)$ bijectively onto $[0, 2\pi)$. -/
theorem harmonicExitAngleExt_highSpeed_bijOn {v : ℝ} (hv : Real.sqrt 2 < v) :
    Set.BijOn (harmonicExitAngleExt v) (Set.Ico (-(Real.pi / 2)) (Real.pi / 2))
      (Set.Ico 0 (2 * Real.pi)) := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < sqrt 2).trans hv
  have hanti := harmonicExitAngle_highSpeed_strictAntiOn hv
  have hneg {a : ℝ} (ha1 : -(Real.pi / 2) < a) (ha2 : a < 0) :
      harmonicExitAngleExt v a = 2 * Real.pi - harmonicExitAngle v (-a) ∧
        harmonicExitAngleExt v a ∈ Ioo Real.pi (2 * Real.pi) := by
    have heq : harmonicExitAngleExt v a = 2 * Real.pi - harmonicExitAngle v (-a) := by
      simp [harmonicExitAngleExt_apply, ha1.ne', ha2.not_ge]
    have hlt_pi : harmonicExitAngle v (-a) < Real.pi := by
      rw [← harmonicExitAngle_zero hv0]
      exact hanti ⟨le_rfl, half_pos Real.pi_pos⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hpos := (harmonicExitAngle_mem_Ioc hv0 (α := -a)
      (by linarith) (by linarith)).1
    exact ⟨heq, by rw [heq]; exact ⟨by linarith, by linarith⟩⟩
  have hpos {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
      harmonicExitAngleExt v a = harmonicExitAngle v a ∧
        harmonicExitAngleExt v a ∈ Ioc 0 Real.pi := by
    have heq : harmonicExitAngleExt v a = harmonicExitAngle v a := by
      simp [harmonicExitAngleExt_apply, (by linarith [ha.1, Real.pi_pos] : a ≠ -(Real.pi / 2)),
        ha.1]
    exact ⟨heq, by rw [heq]; exact harmonicExitAngle_mem_Ioc hv0 ha.1 ha.2⟩
  refine ⟨fun α hα ↦ ?_, fun α₁ hα₁ α₂ hα₂ heq ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · simp [Real.pi_pos]
    · by_cases h2 : 0 ≤ α
      · exact ⟨(hpos ⟨h2, hα.2⟩).2.1.le, (hpos ⟨h2, hα.2⟩).2.2.trans_lt (by linarith [Real.pi_pos])⟩
      · have hm := (hneg hgt (not_le.mp h2)).2; exact ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩
  · have hmem {a : ℝ} (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
        0 < harmonicExitAngleExt v a := by
      by_cases h : 0 ≤ a
      · exact (hpos ⟨h, ha.2⟩).2.1
      · linarith [(hneg ha.1 (not_le.mp h)).2.1, Real.pi_pos]
    have h0 : harmonicExitAngleExt v (-(Real.pi / 2)) = 0 := by
      simp [harmonicExitAngleExt_apply]
    rcases eq_or_lt_of_le hα₁.1 with rfl | h1 <;> rcases eq_or_lt_of_le hα₂.1 with rfl | h2
    · rfl
    · rw [h0] at heq; exact absurd heq.symm (hmem ⟨h2, hα₂.2⟩).ne'
    · rw [h0] at heq; exact absurd heq (hmem ⟨h1, hα₁.2⟩).ne'
    · by_cases ha1 : 0 ≤ α₁ <;> by_cases ha2 : 0 ≤ α₂
      · exact hanti.injOn ⟨ha1, hα₁.2⟩ ⟨ha2, hα₂.2⟩
          (by rwa [← (hpos ⟨ha1, hα₁.2⟩).1, ← (hpos ⟨ha2, hα₂.2⟩).1])
      · exfalso; linarith [(hpos ⟨ha1, hα₁.2⟩).2.2, (hneg h2 (not_le.mp ha2)).2.1]
      · exfalso; linarith [(hneg h1 (not_le.mp ha1)).2.1, (hpos ⟨ha2, hα₂.2⟩).2.2]
      · rw [(hneg h1 (not_le.mp ha1)).1, (hneg h2 (not_le.mp ha2)).1] at heq
        linarith [hanti.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : harmonicExitAngle v (-α₁) = harmonicExitAngle v (-α₂))]
  · rcases eq_or_lt_of_le hΦ.1 with rfl | hΦpos
    · exact ⟨-(Real.pi / 2), ⟨le_rfl, by linarith [Real.pi_pos]⟩, by simp⟩
    · rcases le_or_gt Φ Real.pi with hΦle | hΦgt
      · have hmem : Φ ∈ harmonicExitAngle v '' Set.Ico 0 (Real.pi / 2) := by
          rw [harmonicExitAngle_highSpeed_image hv]; exact ⟨hΦpos, hΦle⟩
        obtain ⟨α, hα, rfl⟩ := hmem
        exact ⟨α, ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩, (hpos hα).1⟩
      · have hmem : 2 * Real.pi - Φ ∈ harmonicExitAngle v '' Set.Ico 0 (Real.pi / 2) := by
          rw [harmonicExitAngle_highSpeed_image hv]; exact ⟨by linarith [hΦ.2], by linarith⟩
        obtain ⟨β, hβ, hβeq⟩ := hmem
        have hβpos : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ by
          rw [← h, harmonicExitAngle_zero hv0] at hβeq; linarith
        refine ⟨-β, ⟨by linarith [hβ.2], by linarith [hβpos, Real.pi_pos]⟩, ?_⟩
        rw [(hneg (by linarith [hβ.2]) (by linarith)).1, neg_neg, hβeq]; ring

/-- Critical-speed exact exit angle (`v = √2`): $\Phi(\sqrt{2}, \alpha) = \pi - \alpha$
on $[0, \pi/2)$. -/
theorem harmonicExitAngle_critical_eq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    harmonicExitAngle (Real.sqrt 2) α = Real.pi - α := by
  have hv0 : (0 : ℝ) < sqrt 2 := by positivity
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq4 : sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
  rw [harmonicExitAngle_eq_arccos hv0 hα0 hα1, hsq4, hsq2, cos_two_mul,
    show 4 + 4 * 2 * (2 * cos α ^ 2 - 1) + 4 = (4 * cos α) ^ 2 by ring, sqrt_sq (by linarith),
    show -2 * (2 * cos α ^ 2 - 1) - 2 = -4 * cos α ^ 2 by ring,
    show -4 * cos α ^ 2 / (4 * cos α) = -cos α by field_simp [hcos.ne'],
    ← cos_pi_sub, arccos_cos (by linarith) (by linarith)]

/-- Critical-speed tangential limit: $\lim_{\alpha \to \pi/2^-} \Phi(\sqrt{2}, \alpha) = \pi/2$. -/
theorem harmonicExitAngle_critical_tendsto :
    Tendsto (harmonicExitAngle (Real.sqrt 2)) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) := by
  have hlim : Tendsto (fun α : ℝ ↦ Real.pi - α) (𝓝[<] (Real.pi / 2))
      (𝓝 (Real.pi - Real.pi / 2)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with α hα
  exact (harmonicExitAngle_critical_eq hα.1.le hα.2).symm

/-- **Erratum 2 (`Tomography.tex:687`)**: at $v = \sqrt{2}$, $\Phi$ does NOT converge to $0$ as
$\alpha \to \pi/2^-$. -/
theorem erratum_harmonic_critical_limit_ne_zero :
    ¬ Tendsto (harmonicExitAngle (Real.sqrt 2)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := fun hzero ↦ by
  have hpi : Real.pi / 2 = 0 := tendsto_nhds_unique harmonicExitAngle_critical_tendsto hzero
  linarith [Real.pi_pos]

end ExitAngleAndRegimes

end Papers.arxiv_2608_13105
