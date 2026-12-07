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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Constant Force Scattering in Finite-Speed Tomography

Formalization of Section 5 of `arXiv:2608.13105v1` (`Tomography.tex`) for a uniform force field
$\mathbf{F}(\mathbf{x}) = \mathbf{g}$ on $\mathbb{R}^2$.

## Source correspondence
- Section 5.1 (`Tomography.tex:841–878`): linear potential
  $U(\mathbf{x}) = -\mathbf{g}\cdot\mathbf{x}$, trajectory, quartic for $T^2$, discriminant
  factorization (`constForce_discriminant_factor`), exact $T$ and $\mathbf{J}_v(L)$, limit
  $\mathbf{J}_\infty(L)$.
- Section 5.2 (`Tomography.tex:879–899`): $v^{-2}$ expansion, $\mathbf{Q}$ and $\mathbf{P}$,
  discriminant positivity, and unit-disk critical velocity.

## Formalization Notes
1. Eq. (5.8) prints prefactor $\sqrt{2} v^2 / g$ with an extra factor $v / g$
   (`erratum_constForce_Jv_extra_factor`, repaired in `constForce_Jv_exact`).
2. Eq. (5.10) and its verification display have wrong signs on $\mathbf{y}_1$, $\mathbf{Q}$,
   and $O(v^{-2})$, and print $3g_\parallel^2 - g_\perp^2$ instead of $4g_\parallel^2 + g_\perp^2$
   at $O(v^{-4})$ (`erratum_constForce_pertY1_sign`, `erratum_constForce_pertQ_sign`,
   `erratum_constForce_series_coeffs`, `erratum_constForce_Jv_series_counterexample`).
3. Section 5.2 claims $\sqrt{2Lg}$ is the global unit-disk critical speed instead of $2\sqrt{g}$
   (`erratum_constForce_critical_velocity_counterexample`).
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter
open scoped Topology

section ConstantForcePotential

/-- Linear potential $U(\mathbf{x}) = -\langle \mathbf{g}, \mathbf{x} \rangle$. -/
noncomputable def constForcePotential (g x : EuclideanSpace ℝ (Fin 2)) : ℝ := -⟪g, x⟫_ℝ
theorem constForcePotential_def :
    constForcePotential = fun g x : EuclideanSpace ℝ (Fin 2) ↦ -⟪g, x⟫_ℝ := by rfl
@[simp, grind =] theorem constForcePotential_apply (g x : EuclideanSpace ℝ (Fin 2)) :
    constForcePotential g x = -⟪g, x⟫_ℝ := by rfl

/-- The linear potential `constForcePotential g` has gradient $-\mathbf{g}$ everywhere. -/
theorem hasGradientAt_constForcePotential (g x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (constForcePotential g) (-g) x := by
  have h := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-g)).hasFDerivAt (x := x)
  rw [show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-g) :
      EuclideanSpace ℝ (Fin 2) → ℝ) = constForcePotential g from funext fun y ↦ by
    simp [InnerProductSpace.toDual_apply_apply, constForcePotential_apply]] at h
  simpa using h.hasGradientAt

/-- Constant force recovery $\mathbf{g} = -\nabla U(\mathbf{x})$ from `constForcePotential`. -/
theorem constForcePotential_grad (g : EuclideanSpace ℝ (Fin 2)) :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ g) = fun x ↦ -gradient (constForcePotential g) x := by
  ext1 x; rw [(hasGradientAt_constForcePotential g x).gradient, neg_neg]

/-- Infinite-speed ray integral of a constant force field $\mathbf{g}$ equals $L\,\mathbf{g}$. -/
theorem constForce_infVectorRayIntegral (g x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    infVectorRayIntegral (fun _ ↦ g) x_in τ L = L • g := by
  rw [infVectorRayIntegral_apply, intervalIntegral.integral_const, sub_zero]

end ConstantForcePotential

section ConstantForceExact

/-- Exact trajectory $\mathbf{x}_{\mathrm{in}} + t\,\mathbf{v}_{\mathrm{in}} +
\frac{t^2}{2}\,\mathbf{g}$ in a uniform force field $\mathbf{g}$. -/
noncomputable def constForceTrajectory (x_in v_in g : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := x_in + t • v_in + (t ^ 2 / 2) • g
theorem constForceTrajectory_def :
    constForceTrajectory = fun x_in v_in g t ↦ x_in + t • v_in + (t ^ 2 / 2) • g := by rfl
@[simp, grind =] theorem constForceTrajectory_apply
    (x_in v_in g : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    constForceTrajectory x_in v_in g t = x_in + t • v_in + (t ^ 2 / 2) • g := by rfl

/-- Initial position $\mathbf{x}(0) = \mathbf{x}_{\mathrm{in}}$. -/
theorem constForceTrajectory_zero (x_in v_in g : EuclideanSpace ℝ (Fin 2)) :
    constForceTrajectory x_in v_in g 0 = x_in := by simp [constForceTrajectory_apply]

/-- First derivative $\dot{\mathbf{x}}(t) = \mathbf{v}_{\mathrm{in}} + t\,\mathbf{g}$. -/
theorem hasDerivAt_constForceTrajectory (x_in v_in g : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (constForceTrajectory x_in v_in g) (v_in + t • g) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x_in + s • v_in) v_in t := by
    simpa using ((hasDerivAt_id t).smul_const v_in).const_add x_in
  have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • g) (t • g) t :=
    (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).smul_const g
  exact h1.add h2

/-- Pointwise derivative value of `constForceTrajectory`. -/
theorem deriv_constForceTrajectory (x_in v_in g : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (constForceTrajectory x_in v_in g) t = v_in + t • g :=
  (hasDerivAt_constForceTrajectory x_in v_in g t).deriv

/-- Initial velocity $\dot{\mathbf{x}}(0) = \mathbf{v}_{\mathrm{in}}$. -/
theorem constForceTrajectory_deriv_zero (x_in v_in g : EuclideanSpace ℝ (Fin 2)) :
    deriv (constForceTrajectory x_in v_in g) 0 = v_in := by
  rw [deriv_constForceTrajectory, zero_smul, add_zero]

/-- Second derivative $\ddot{\mathbf{x}}(t) = \mathbf{g}$ of `constForceTrajectory`. -/
theorem hasDerivAt_deriv_constForceTrajectory (x_in v_in g : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (deriv (constForceTrajectory x_in v_in g)) g t := by
  rw [show deriv (constForceTrajectory x_in v_in g) = fun s : ℝ ↦ v_in + s • g from
    funext (deriv_constForceTrajectory x_in v_in g)]
  simpa using ((hasDerivAt_id t).smul_const g).const_add v_in

/-- Endpoint condition $\mathbf{x}(T) = \mathbf{x}_{\mathrm{in}} + L\,\boldsymbol{\tau}$ iff
$\mathbf{v}_{\mathrm{in}} = \frac{L}{T}\boldsymbol{\tau} - \frac{1}{2} T \mathbf{g}$. -/
theorem constForceTrajectory_eq_exit_iff {x_in v_in g τ : EuclideanSpace ℝ (Fin 2)} {L T : ℝ}
    (hT : T ≠ 0) : constForceTrajectory x_in v_in g T = x_in + L • τ ↔
      v_in = (L / T) • τ - (1 / 2 : ℝ) • (T • g) := by
  refine ⟨fun hx ↦ ?_, fun hv ↦ ?_⟩
  · rw [constForceTrajectory_apply, add_assoc] at hx
    have hm := congrArg (T⁻¹ • ·) (eq_sub_of_add_eq (add_left_cancel hx))
    rw [inv_smul_smul₀ hT, smul_sub, smul_smul, smul_smul] at hm
    rw [hm, ← div_eq_inv_mul, smul_smul]; congr 2; field_simp
  · rw [constForceTrajectory_apply, hv, smul_sub, smul_smul, smul_smul, smul_smul,
      show T * (L / T) = L by field_simp, show T * (1 / 2 : ℝ) * T = T ^ 2 / 2 by ring]; abel

/-- Initial speed identity $\|\mathbf{v}_{\mathrm{in}}\|^2 = \frac{L^2}{T^2} -
L \langle \mathbf{g}, \boldsymbol{\tau} \rangle + \frac{\|\mathbf{g}\|^2}{4} T^2$. -/
theorem constForce_speed_sq_eq {g τ : EuclideanSpace ℝ (Fin 2)} {L T : ℝ}
    (hT : T ≠ 0) (hτ : ‖τ‖ = 1) : ‖(L / T) • τ - (1 / 2 : ℝ) • (T • g)‖ ^ 2 =
      L ^ 2 / T ^ 2 - L * ⟪g, τ⟫_ℝ + (‖g‖ ^ 2 / 4) * T ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_smul, hτ, mul_one, inner_smul_left,
    inner_smul_right, inner_smul_right, RCLike.conj_to_real, real_inner_comm g τ, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, show |L / T| ^ 2 = L ^ 2 / T ^ 2 by rw [sq_abs, div_pow],
    show (|(1 / 2 : ℝ)| * (|T| * ‖g‖)) ^ 2 = (‖g‖ ^ 2 / 4) * T ^ 2 by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring,
    show 2 * (L / T * ((1 / 2 : ℝ) * (T * ⟪g, τ⟫_ℝ))) = L * ⟪g, τ⟫_ℝ by field_simp]

/-- Quartic $\frac{\|\mathbf{g}\|^2}{4} T^4 -
(v^2 + L \langle \mathbf{g}, \boldsymbol{\tau} \rangle) T^2 + L^2 = 0$. -/
theorem constForce_time_quartic {g τ : EuclideanSpace ℝ (Fin 2)} {L T v : ℝ}
    (hT : T ≠ 0) (hτ : ‖τ‖ = 1) (hv : ‖(L / T) • τ - (1 / 2 : ℝ) • (T • g)‖ = v) :
    (‖g‖ ^ 2 / 4) * T ^ 4 - (v ^ 2 + L * ⟪g, τ⟫_ℝ) * T ^ 2 + L ^ 2 = 0 := by
  have hm := congrArg (· * T ^ 2) (hv ▸ constForce_speed_sq_eq hT hτ); field_simp at hm; linarith

/-- Physical traversal time $T(\mathbf{g}, \boldsymbol{\tau}, L, v)$, reducing to $L/v$ at $0$. -/
noncomputable def constForceTime (g τ : EuclideanSpace ℝ (Fin 2)) (L v : ℝ) : ℝ := by
  classical exact if g = 0 then L / v else Real.sqrt ((2 / ‖g‖ ^ 2) *
    (v ^ 2 + L * ⟪g, τ⟫_ℝ - Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2)))
theorem constForceTime_def : constForceTime = fun g τ L v ↦ by
  classical exact if g = 0 then L / v else Real.sqrt ((2 / ‖g‖ ^ 2) * (v ^ 2 + L * ⟪g, τ⟫_ℝ -
    Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2))) := by rfl
@[simp, grind =] theorem constForceTime_apply (g τ : EuclideanSpace ℝ (Fin 2)) (L v : ℝ) :
    constForceTime g τ L v = by classical exact if g = 0 then L / v else Real.sqrt ((2 / ‖g‖ ^ 2)
      * (v ^ 2 + L * ⟪g, τ⟫_ℝ -
        Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2))) := by rfl

/-- Zero-force specialization `constForceTime 0 τ L v = L / v`. -/
theorem constForceTime_zero (τ : EuclideanSpace ℝ (Fin 2)) (L v : ℝ) :
    constForceTime 0 τ L v = L / v := by classical simp [constForceTime_apply]

/-- Nonzero-force evaluation of `constForceTime`. -/
theorem constForceTime_of_ne_zero {g τ : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) (L v : ℝ) :
    constForceTime g τ L v = Real.sqrt ((2 / ‖g‖ ^ 2) *
      (v ^ 2 + L * ⟪g, τ⟫_ℝ - Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2))) := by
  classical simp [constForceTime_apply, hg]

/-- Factorization of the constant-force traversal-time discriminant. -/
theorem constForce_discriminant_factor (g τ : EuclideanSpace ℝ (Fin 2)) (L v : ℝ) :
    (v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2 =
      (v ^ 2 - L * (‖g‖ - ⟪g, τ⟫_ℝ)) * (v ^ 2 + L * (‖g‖ + ⟪g, τ⟫_ℝ)) := by ring

/-- Positivity of $(v^2 + L \langle \mathbf{g}, \boldsymbol{\tau} \rangle)^2 - \|\mathbf{g}\|^2 L^2$
under $v^2 > L (\|\mathbf{g}\| - \langle \mathbf{g}, \boldsymbol{\tau} \rangle)$ ($L \ge 0$). -/
theorem constForce_discriminant_pos {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hL : 0 ≤ L) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    0 < (v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2 := by
  rw [constForce_discriminant_factor]
  exact mul_pos (sub_pos.mpr hcond) (by linarith [show 0 ≤ 2 * L * ‖g‖ by positivity])

/-- Strict positivity of `constForceTime` for $L > 0$, $v > 0$, and
$v^2 > L (\|\mathbf{g}\| - \langle \mathbf{g}, \boldsymbol{\tau} \rangle)$. -/
theorem constForceTime_pos {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    0 < constForceTime g τ L v := by
  by_cases hg : g = 0
  · subst hg; rw [constForceTime_zero]; exact div_pos hL hv
  · rw [constForceTime_of_ne_zero hg]
    have hA : 0 < v ^ 2 + L * ⟪g, τ⟫_ℝ := lt_trans (mul_pos hL (norm_pos_iff.mpr hg)) (by linarith)
    have hgL : 0 < ‖g‖ ^ 2 * L ^ 2 := by positivity [norm_pos_iff.mpr hg]
    exact Real.sqrt_pos.mpr (mul_pos (by positivity)
      (sub_pos.mpr ((Real.sqrt_lt' hA).mpr (by linarith))))

private lemma constForceTime_sq_of_ne_zero {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hg : g ≠ 0) (hL : 0 ≤ L) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    constForceTime g τ L v ^ 2 = (2 / ‖g‖ ^ 2) * (v ^ 2 + L * ⟪g, τ⟫_ℝ -
      Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2)) := by
  set A := v ^ 2 + L * ⟪g, τ⟫_ℝ; set S := Real.sqrt (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)
  have hdisc := constForce_discriminant_pos hL hcond; have hsq := Real.sq_sqrt hdisc.le
  have hprod : (A - S) * (A + S) = ‖g‖ ^ 2 * L ^ 2 := by linear_combination -hsq
  have hAS_pos : 0 < A + S :=
    add_pos (by linarith [mul_nonneg hL (norm_nonneg g)]) (Real.sqrt_pos.mpr hdisc)
  have hAS_nn : 0 ≤ A - S :=
    nonneg_of_mul_nonneg_left (by rw [hprod]; positivity) hAS_pos
  rw [constForceTime_of_ne_zero hg, Real.sq_sqrt (mul_nonneg (by positivity) hAS_nn)]

private lemma constForceTime_sq_rationalized {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hg : g ≠ 0) (hL : 0 ≤ L) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    constForceTime g τ L v ^ 2 = 2 * L ^ 2 / (v ^ 2 + L * ⟪g, τ⟫_ℝ +
      Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2)) := by
  set A := v ^ 2 + L * ⟪g, τ⟫_ℝ; set S := Real.sqrt (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)
  have hdisc := constForce_discriminant_pos hL hcond; have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hden : 0 < A + S := add_pos (by linarith [mul_nonneg hL hgn.le]) (Real.sqrt_pos.mpr hdisc)
  have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 hgn.ne'
  rw [constForceTime_sq_of_ne_zero hg hL hcond, eq_div_iff hden.ne', mul_assoc,
    show (A - S) * (A + S) = A ^ 2 - S ^ 2 by ring, Real.sq_sqrt hdisc.le]; field_simp; ring

/-- The squared traversal time `constForceTime g τ L v ^ 2` satisfies the quartic equation. -/
theorem constForceTime_sq_quartic {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hL : 0 ≤ L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    (‖g‖ ^ 2 / 4) * constForceTime g τ L v ^ 4 -
      (v ^ 2 + L * ⟪g, τ⟫_ℝ) * constForceTime g τ L v ^ 2 + L ^ 2 = 0 := by
  by_cases hg : g = 0
  · subst hg; rw [constForceTime_zero]; simp; field_simp; ring
  · have hdisc := constForce_discriminant_pos hL hcond
    have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hg).ne'
    have hm := congrArg (· * (‖g‖ ^ 2 / 2)) (constForceTime_sq_of_ne_zero hg hL hcond)
    field_simp at hm; have hsq := congrArg (· ^ 2) (show Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 -
      ‖g‖ ^ 2 * L ^ 2) = v ^ 2 + L * ⟪g, τ⟫_ℝ - (‖g‖ ^ 2 / 2) * constForceTime g τ L v ^ 2 by
      linarith); rw [Real.sq_sqrt hdisc.le] at hsq
    exact (mul_eq_zero.mp (show ‖g‖ ^ 2 * ((‖g‖ ^ 2 / 4) * constForceTime g τ L v ^ 4 -
      (v ^ 2 + L * ⟪g, τ⟫_ℝ) * constForceTime g τ L v ^ 2 + L ^ 2) = 0 by
      linear_combination -hsq)).resolve_left hg2

/-- The initial velocity reconstructed from `constForceTime` has exact magnitude $v$. -/
theorem constForceTime_initial_speed {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hτ : ‖τ‖ = 1) (hL : 0 < L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    ‖(L / constForceTime g τ L v) • τ - (1 / 2 : ℝ) • (constForceTime g τ L v • g)‖ = v := by
  have hTne : constForceTime g τ L v ≠ 0 := (constForceTime_pos hL hv hcond).ne'
  have h1 := congrArg (· * constForceTime g τ L v ^ 2)
    (constForce_speed_sq_eq (g := g) (L := L) hTne hτ)
  have hq := constForceTime_sq_quartic hL.le hv hcond; field_simp at h1
  exact (sq_eq_sq₀ (norm_nonneg _) hv.le).mp (mul_right_cancel₀ (pow_ne_zero 2 hTne) (by linarith))

private lemma constForceTime_eq_sqrt_two {g τ : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) (L v : ℝ) :
    constForceTime g τ L v = Real.sqrt 2 * Real.sqrt (v ^ 2 + L * ⟪g, τ⟫_ℝ -
      Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2)) / ‖g‖ := by
  rw [constForceTime_of_ne_zero hg, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
    Real.sqrt_sq (norm_nonneg g)]; ring

/-- Exact closed form of the boundary speed and finite-speed vector ray integral
$\mathbf{J}_v(L) = v T \mathbf{g}$ for $\mathbf{g} \ne \mathbf{0}$. -/
theorem constForce_Jv_exact {x_in v_in v_out g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hg : g ≠ 0) (hτ : ‖τ‖ = 1) (hL : 0 < L) (hv : 0 < v)
    (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2)
    (hx : constForceTrajectory x_in v_in g (constForceTime g τ L v) = x_in + L • τ)
    (hv_out : v_out = deriv (constForceTrajectory x_in v_in g) (constForceTime g τ L v)) :
    ‖v_in‖ = v ∧ vectorRayIntegral 1 v v_in v_out = (Real.sqrt 2 * v * Real.sqrt (v ^ 2 +
      L * ⟪g, τ⟫_ℝ - Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2)) / ‖g‖) • g := by
  refine ⟨(constForceTrajectory_eq_exit_iff (constForceTime_pos hL hv hcond).ne').mp hx ▸
    constForceTime_initial_speed hτ hL hv hcond, ?_⟩
  rw [hv_out, deriv_constForceTrajectory, vectorRayIntegral_apply, one_mul, add_sub_cancel_left,
    smul_smul, constForceTime_eq_sqrt_two hg]; congr 1; ring

private lemma constForce_v_mul_time_tendsto_atTop (g τ : EuclideanSpace ℝ (Fin 2)) {L : ℝ}
    (hL : 0 < L) : Tendsto (fun v : ℝ ↦ v * constForceTime g τ L v) atTop (𝓝 L) := by
  by_cases hg : g = 0
  · subst hg; refine (tendsto_const_nhds (x := L)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [constForceTime_zero]; field_simp [hv.ne']
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hv_tail : ∀ᶠ v in atTop, 0 < v ∧ L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 :=
      (eventually_gt_atTop (0 : ℝ)).and ((tendsto_pow_atTop two_ne_zero).eventually_gt_atTop _)
    have hpar : Tendsto (fun v : ℝ ↦ 1 + L * ⟪g, τ⟫_ℝ / v ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := L * ⟪g, τ⟫_ℝ)).div_atTop (tendsto_pow_atTop two_ne_zero))
    have h_rad : Tendsto (fun v : ℝ ↦
        (1 + L * ⟪g, τ⟫_ℝ / v ^ 2) ^ 2 - ‖g‖ ^ 2 * L ^ 2 / v ^ 4) atTop (𝓝 1) := by
      simpa using (hpar.pow 2).sub ((tendsto_const_nhds (x := ‖g‖ ^ 2 * L ^ 2)).div_atTop
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)))
    have hden : Tendsto (fun v : ℝ ↦ 1 + L * ⟪g, τ⟫_ℝ / v ^ 2 + Real.sqrt ((1 + L * ⟪g, τ⟫_ℝ /
        v ^ 2) ^ 2 - ‖g‖ ^ 2 * L ^ 2 / v ^ 4)) atTop (𝓝 2) := by
      simpa [one_add_one_eq_two] using hpar.add ((Real.continuous_sqrt.tendsto 1).comp h_rad)
    have hsq_t : Tendsto (fun v : ℝ ↦ (v * constForceTime g τ L v) ^ 2) atTop (𝓝 (L ^ 2)) := by
      have hdiv : Tendsto (fun v : ℝ ↦ 2 * L ^ 2 / (1 + L * ⟪g, τ⟫_ℝ / v ^ 2 +
          Real.sqrt ((1 + L * ⟪g, τ⟫_ℝ / v ^ 2) ^ 2 - ‖g‖ ^ 2 * L ^ 2 / v ^ 4)))
          atTop (𝓝 (2 * L ^ 2 / 2)) :=
        (tendsto_const_nhds (x := 2 * L ^ 2)).div hden two_ne_zero
      rw [show 2 * L ^ 2 / (2 : ℝ) = L ^ 2 by ring] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hv_tail] with v ⟨hvpos, hcond⟩
      set A := v ^ 2 + L * ⟪g, τ⟫_ℝ; set D := Real.sqrt (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)
      have hd2 : 0 < A + D := by
        linarith [mul_pos hL hgn, Real.sqrt_nonneg (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)]
      have hpull : Real.sqrt ((1 + L * ⟪g, τ⟫_ℝ / v ^ 2) ^ 2 - ‖g‖ ^ 2 * L ^ 2 / v ^ 4) =
          D / v ^ 2 := by
        rw [show (1 + L * ⟪g, τ⟫_ℝ / v ^ 2) ^ 2 - ‖g‖ ^ 2 * L ^ 2 / v ^ 4 =
            (A ^ 2 - ‖g‖ ^ 2 * L ^ 2) / (v ^ 2) ^ 2 by dsimp [A]; field_simp,
          Real.sqrt_div (constForce_discriminant_pos hL.le hcond).le, Real.sqrt_sq (sq_nonneg v)]
      rw [mul_pow, constForceTime_sq_rationalized hg hL.le hcond, hpull,
        show 1 + L * ⟪g, τ⟫_ℝ / v ^ 2 + D / v ^ 2 = (A + D) / v ^ 2 by dsimp [A]; field_simp]
      dsimp only [A, D] at hd2 ⊢; field_simp [hvpos.ne', hd2.ne']
    have hlim : Tendsto (fun v : ℝ ↦ Real.sqrt ((v * constForceTime g τ L v) ^ 2))
        atTop (𝓝 (Real.sqrt (L ^ 2))) :=
      (Real.continuous_sqrt.tendsto (L ^ 2)).comp hsq_t
    rw [Real.sqrt_sq hL.le] at hlim
    refine hlim.congr' ?_
    filter_upwards [hv_tail] with v ⟨hvpos, hcond⟩
    exact Real.sqrt_sq (mul_nonneg hvpos.le (constForceTime_pos hL hvpos hcond).le)

/-- Infinite-speed limit $\lim_{v \to \infty} \mathbf{J}_v(L) = L\,\mathbf{g}$. -/
theorem constForce_Jv_tendsto_atTop (g τ : EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun v : ℝ ↦
      let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
      vectorRayIntegral 1 v v_in (v_in + T • g)) atTop (𝓝 (L • g)) := by
  rw [show (fun v : ℝ ↦ let T := constForceTime g τ L v
      let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g); vectorRayIntegral 1 v v_in (v_in + T • g))
    = fun v : ℝ ↦ (v * constForceTime g τ L v) • g from funext fun v ↦ by
      simp only [vectorRayIntegral_apply, one_mul, add_sub_cancel_left, smul_smul]]
  exact (constForce_v_mul_time_tendsto_atTop g τ hL).smul_const g

/-- Relation between printed Eq. (5.8) and $\mathbf{J}_v(L)$ (factor $v / \|\mathbf{g}\|$). -/
theorem constForce_Jv_printed_eq_mul {x_in v_in v_out g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hg : g ≠ 0)
    (hv_out : v_out = deriv (constForceTrajectory x_in v_in g) (constForceTime g τ L v)) :
    ((Real.sqrt 2 * v ^ 2 / ‖g‖) * Real.sqrt (v ^ 2 + L * ⟪g, τ⟫_ℝ - Real.sqrt ((v ^ 2 +
      L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2))) • (‖g‖⁻¹ • g) =
      (v / ‖g‖) • vectorRayIntegral 1 v v_in v_out := by
  rw [hv_out, deriv_constForceTrajectory, vectorRayIntegral_apply, one_mul, add_sub_cancel_left,
    smul_smul, smul_smul, smul_smul, constForceTime_eq_sqrt_two hg]
  congr 1; have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg; field_simp

private lemma lp2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [sq_abs]
private lemma lp2_norm_eq_one {v : EuclideanSpace ℝ (Fin 2)}
    (h : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1) : ‖v‖ = 1 :=
  (sq_eq_one_iff.mp ((lp2_norm_sq v).trans h)).resolve_right (by linarith [norm_nonneg v])
private lemma lp2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma lp2_basis_facts :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (0 : ℝ) | 1 => 1
    e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₁⟫_ℝ = 1 ∧ ⟪e₂, e₂⟫_ℝ = 1 ∧
      ⟪e₁, e₂⟫_ℝ = 0 ∧ ⟪e₂, e₁⟫_ℝ = 0 := by
  intro e₁ e₂
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa [e₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h),
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa [e₂] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h),
    lp2_norm_eq_one (by norm_num [e₁]), lp2_norm_eq_one (by norm_num [e₂]),
    by rw [lp2_inner_eq]; norm_num [e₁], by rw [lp2_inner_eq]; norm_num [e₂],
    by rw [lp2_inner_eq]; norm_num [e₁, e₂], by rw [lp2_inner_eq]; norm_num [e₁, e₂]⟩

/-- Erratum witness: printed Eq. (5.8) disagrees with `vectorRayIntegral` (extra $v / g$). -/
theorem erratum_constForce_Jv_extra_factor :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let τ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let L : ℝ := 2; let v : ℝ := 2; let T : ℝ := constForceTime g τ L v
    let v_in : EuclideanSpace ℝ (Fin 2) := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    let v_out : EuclideanSpace ℝ (Fin 2) := deriv (constForceTrajectory 0 v_in g) T
    constForceTrajectory 0 v_in g T = 0 + L • τ ∧ ‖v_in‖ = v ∧ ((Real.sqrt 2 * v ^ 2 / ‖g‖) *
      Real.sqrt (v ^ 2 + L * ⟪g, τ⟫_ℝ - Real.sqrt ((v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 -
        ‖g‖ ^ 2 * L ^ 2))) • (‖g‖⁻¹ • g) ≠ vectorRayIntegral 1 v v_in v_out := by
  intro g τ L v T v_in v_out
  have hgne : g ≠ 0 := lp2_basis_facts.1
  have hgn : ‖g‖ = 1 := lp2_basis_facts.2.2.1
  have hgg : ⟪g, τ⟫_ℝ = 1 := lp2_basis_facts.2.2.2.2.1
  have hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 := by rw [hgn, hgg]; norm_num
  have hTpos := constForceTime_pos (by norm_num) (by norm_num) hcond
  refine ⟨(constForceTrajectory_eq_exit_iff hTpos.ne').mpr rfl,
    constForceTime_initial_speed hgn (by norm_num) (by norm_num) hcond, fun heq ↦ ?_⟩
  have hmul := constForce_Jv_printed_eq_mul (x_in := 0) (v_in := v_in) (v_out := v_out)
    (τ := τ) (L := L) (v := v) hgne rfl
  rw [hmul, hgn, show v / 1 = 2 by norm_num] at heq
  have h0 := sub_eq_zero.mpr heq
  rw [show (2 : ℝ) • vectorRayIntegral 1 v v_in v_out - vectorRayIntegral 1 v v_in v_out =
      vectorRayIntegral 1 v v_in v_out by module,
    show v_out = deriv (constForceTrajectory 0 v_in g) T from rfl,
    deriv_constForceTrajectory, vectorRayIntegral_apply, one_mul, add_sub_cancel_left,
    smul_smul] at h0
  exact smul_ne_zero (mul_pos (by norm_num) hTpos).ne' hgne h0

end ConstantForceExact

section ConstantForcePerturbative

/-- First-order deflection $\mathbf{y}_1(s/L) = \frac{1}{2} s(s - L)\,\mathbf{g}$ ($L \ne 0$). -/
theorem constForce_pertY1 (g x_in τ : EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : L ≠ 0) (s : ℝ) :
    pertY1 (fun _ ↦ g) x_in τ L 1 (s / L) = ((1 / 2 : ℝ) * s * (s - L)) • g := by
  rw [pertY1_apply, pertY1Source_def]; simp only [div_one]
  rw [pinnedGreenOp_const, smul_smul]; congr 1; field_simp

/-- Equivalent negated form $\mathbf{y}_1(s/L) = -\frac{1}{2} s(L - s)\,\mathbf{g}$. -/
theorem constForce_pertY1_neg_form (g x_in τ : EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : L ≠ 0)
    (s : ℝ) : pertY1 (fun _ ↦ g) x_in τ L 1 (s / L) = (-(1 / 2 : ℝ) * s * (L - s)) • g := by
  rw [constForce_pertY1 g x_in τ hL s]; congr 1; ring

/-- First-order time correction $T_1 = -\frac{L^2}{2} \langle \mathbf{g}, \boldsymbol{\tau}
\rangle$. -/
theorem constForce_pertT1 (g x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    pertT1 (fun _ ↦ g) x_in τ L 1 1 = -(L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ := by
  rw [pertT1_apply, pertY1Source_def, pertZeroOrderTime_apply]; simp only [div_one, Real.sqrt_one,
    mul_one, pinnedGreenOpDerivZero_const, inner_smul_right]
  rw [real_inner_comm τ g]
  by_cases hL : L = 0
  · subst hL; simp
  · rw [div_self hL, one_mul]; ring

/-- First-order ray functional $\mathbf{Q}[\mathbf{F}](L) = -\frac{L^2}{2}
\langle \mathbf{g}, \boldsymbol{\tau} \rangle\,\mathbf{g}$. -/
theorem constForce_pertQ (g x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    pertQ (fun _ ↦ g) x_in τ L 1 1 = (-(L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ) • g := by
  rw [pertQ_apply]; simp only [fderiv_const_apply, zero_apply, intervalIntegral.integral_zero,
    zero_add, div_one, Real.sqrt_one, one_mul, constForce_pertT1, constForce_infVectorRayIntegral,
    smul_smul]
  by_cases hL : L = 0
  · subst hL; simp
  · congr 1; field_simp

private lemma constForce_pertY2Source_eq (g x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    pertY2Source (fun _ ↦ g) x_in τ L 1 1 = fun _ : ℝ ↦ (-L ^ 3 * ⟪g, τ⟫_ℝ) • g := by
  ext1 η; rw [pertY2Source_apply, fderiv_const_apply, zero_apply, zero_add, div_one,
    pertZeroOrderTime_apply, div_one, Real.sqrt_one, mul_one, constForce_pertT1, smul_smul]
  by_cases hL : L = 0
  · subst hL; simp
  · congr 1; field_simp

/-- Second-order deflection $\mathbf{y}_2(\chi)$ ($m = \delta U = 1$). -/
theorem constForce_pertY2 (g x_in τ : EuclideanSpace ℝ (Fin 2)) (L χ : ℝ) :
    pertY2 (fun _ ↦ g) x_in τ L 1 1 χ = (-(L ^ 3 / 2 : ℝ) * ⟪g, τ⟫_ℝ * (χ ^ 2 - χ)) • g := by
  rw [pertY2_apply, constForce_pertY2Source_eq, pinnedGreenOp_const, smul_smul]; congr 1; ring

/-- Second-order traversal-time correction $T_2 = \frac{L^3}{8}
(4 \langle \mathbf{g}, \boldsymbol{\tau} \rangle^2 + \langle \mathbf{g}, \mathbf{n} \rangle^2)$.
-/
theorem constForce_pertT2 (g x_in τ n : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    pertT2 (fun _ ↦ g) x_in τ n L 1 1 = (L ^ 3 / 8 : ℝ) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2) := by
  rw [pertT2_apply, constForce_pertY2Source_eq, pertY1Source_def, pertZeroOrderTime_apply]
  simp only [div_one, Real.sqrt_one, mul_one, pinnedGreenOpDerivZero_const, inner_smul_right,
    inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm τ g]
  by_cases hL : L = 0
  · subst hL; simp
  · rw [div_self hL]; field_simp; ring

/-- Second-order ray functional $\mathbf{P}[\mathbf{F}](L) = \frac{L^3}{8}
(4 \langle \mathbf{g}, \boldsymbol{\tau} \rangle^2 + \langle \mathbf{g}, \mathbf{n} \rangle^2)
\,\mathbf{g}$. -/
theorem constForce_pertP (g x_in τ n : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    pertP (fun _ ↦ g) x_in τ n L 1 1 =
      ((L ^ 3 / 8 : ℝ) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) • g := by
  have hf2 : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 2) ↦ g) z = 0 := fun z ↦ by
    rw [show (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 2) ↦ g) =
        fun _ : EuclideanSpace ℝ (Fin 2) ↦
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) from
      funext fun w ↦ by rw [fderiv_const_apply]]
    simp
  rw [pertP_apply]
  simp only [fderiv_const_apply, hf2, zero_apply, smul_zero, add_zero,
    intervalIntegral.integral_zero, zero_add, div_one, Real.sqrt_one, one_mul, constForce_pertT2,
    constForce_infVectorRayIntegral, smul_smul]
  by_cases hL : L = 0
  · subst hL; simp
  · congr 1; field_simp

/-- Rescaled quartic identity $u^2 (1 + L g_\parallel / v^2) =
L^2 + \frac{\|\mathbf{g}\|^2}{4 v^4} u^4$ for $u = v\,T$. -/
theorem constForce_quartic_scaled {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hL : 0 ≤ L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    let u := v * constForceTime g τ L v
    u ^ 2 * (1 + L * ⟪g, τ⟫_ℝ / v ^ 2) = L ^ 2 + (‖g‖ ^ 2 / (4 * v ^ 4)) * u ^ 4 := by
  intro u; have hq := constForceTime_sq_quartic hL hv hcond
  have hv4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv.ne'; dsimp only [u]; field_simp; linarith [hq]

private lemma norm_sq_eq_inner_sq_add_inner_sq_cf {τ n g : EuclideanSpace ℝ (Fin 2)}
    (hτ : ‖τ‖ = 1) (hn : ‖n‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    ‖g‖ ^ 2 = ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2 := by
  have hτsq : τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2 = 1 := by rw [← lp2_norm_sq, hτ, one_pow]
  have hnsq : n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2 = 1 := by rw [← lp2_norm_sq, hn, one_pow]
  have hnt' : n.ofLp 0 * τ.ofLp 0 + n.ofLp 1 * τ.ofLp 1 = 0 := by rwa [lp2_inner_eq] at hnt
  rw [lp2_norm_sq, lp2_inner_eq, lp2_inner_eq]
  have hdet : (n.ofLp 0 * τ.ofLp 1 - n.ofLp 1 * τ.ofLp 0) ^ 2 = 1 := by
    linear_combination (τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2) * hnsq + hτsq -
      (n.ofLp 0 * τ.ofLp 0 + n.ofLp 1 * τ.ofLp 1) * hnt'
  linear_combination -(g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2) * hdet + (g.ofLp 0 * n.ofLp 0 + g.ofLp 1 *
    n.ofLp 1) ^ 2 * hτsq + (g.ofLp 0 * τ.ofLp 0 + g.ofLp 1 * τ.ofLp 1) ^ 2 * hnsq - 2 * (g.ofLp 0
    * n.ofLp 0 + g.ofLp 1 * n.ofLp 1) * (g.ofLp 0 * τ.ofLp 0 + g.ofLp 1 * τ.ofLp 1) * hnt'

private lemma quartic_remainder_bound {p q m w : ℝ} (hm_nn : 0 ≤ m) (hm_le : m ≤ 1 / 4)
    (hp_abs : |p| ≤ m) (hq_eq : q = m ^ 2) (hw_lo : 1 / 2 ≤ w) (hw2_hi : w ^ 2 ≤ 2)
    (hwq : w ^ 2 * (1 + p) = 1 + (q / 4) * w ^ 4) :
    |w - (1 - p / 2 + (3 * p ^ 2 + q) / 8)| ≤ 7 * m ^ 3 := by
  set wa := 1 - p / 2 + (3 * p ^ 2 + q) / 8; have hpb := abs_le.mp hp_abs
  have h1p_lo : 3 / 4 ≤ 1 + p := by linarith
  have hm3 : 0 ≤ m ^ 3 := pow_nonneg hm_nn 3; have hq_nn : 0 ≤ q := hq_eq ▸ sq_nonneg m
  have hw4_hi : w ^ 4 ≤ 4 := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring]; exact (pow_le_pow_left₀ (sq_nonneg w) hw2_hi 2).trans
      (by norm_num)
  have hw2_sub : |w ^ 2 - 1| ≤ 3 * m := by
    have h2 : (q / 4) * w ^ 4 ≤ m := by
      rw [hq_eq]
      have hm2 : m ^ 2 ≤ m := by nlinarith
      exact (mul_le_mul_of_nonneg_left hw4_hi (by positivity)).trans (by linarith)
    have hrhs : (1 + p) * |w ^ 2 - 1| ≤ 2 * m := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ 1 + p), ← abs_mul, show (1 + p) * (w ^ 2 - 1) =
        -p + (q / 4) * w ^ 4 by linarith]
      exact (abs_add_le _ _).trans (by
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (q / 4) * w ^ 4)]; linarith)
    linarith [mul_le_mul_of_nonneg_right h1p_lo (abs_nonneg (w ^ 2 - 1))]
  have hpiece1 : |(q / 4) * (w ^ 4 - 1)| ≤ 3 * m ^ 3 := by
    rw [show w ^ 4 - 1 = (w ^ 2 - 1) * (w ^ 2 + 1) by ring, abs_mul, abs_mul, abs_of_nonneg
      (by positivity : 0 ≤ q / 4), abs_of_nonneg (by linarith [sq_nonneg w] : 0 ≤ w ^ 2 + 1), hq_eq]
    have hb : (m ^ 2 / 4) * (|w ^ 2 - 1| * (w ^ 2 + 1)) ≤ (m ^ 2 / 4) * ((3 * m) * 3) := by
      gcongr; linarith
    linarith [show (m ^ 2 / 4) * ((3 * m) * 3) = (9 / 4 : ℝ) * m ^ 3 by ring]
  have hpiece2 : |wa ^ 2 * (1 + p) - (1 + q / 4)| ≤ 2 * m ^ 3 := by
    have hp2 : p ^ 2 ≤ m ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg p) hp_abs 2
    have hp3b := abs_le.mp (show |p ^ 3| ≤ m ^ 3 by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg p) hp_abs 3)
    have hpqb := abs_le.mp (show |p * q| ≤ m ^ 3 by
      rw [abs_mul, hq_eq, abs_of_nonneg (sq_nonneg m), show m ^ 3 = m * m ^ 2 by ring]; gcongr)
    have hm4 : m ^ 4 ≤ (1 / 4) * m ^ 3 := by rw [show m ^ 4 = m * m ^ 3 by ring]; gcongr
    have hp4 : p ^ 4 ≤ m ^ 4 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring,
      show m ^ 4 = (m ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg p) hp2 2
    have hp2q : p ^ 2 * q ≤ m ^ 4 := by rw [hq_eq, show m ^ 4 = m ^ 2 * m ^ 2 by ring]; gcongr
    have hsq3 : (3 * p ^ 2 + q) ^ 2 ≤ 16 * m ^ 4 := by
      rw [show (16 : ℝ) * m ^ 4 = (4 * m ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by rw [hq_eq]; linarith) 2
    have h5 := mul_le_mul (by linarith : 1 + p ≤ 5 / 4) hsq3 (sq_nonneg _) (by positivity)
    have h5nn : 0 ≤ (1 + p) * (3 * p ^ 2 + q) ^ 2 / 64 := by positivity
    have hp4nn : 0 ≤ p ^ 4 := by positivity
    have hp2qnn : 0 ≤ p ^ 2 * q := by positivity
    rw [show wa ^ 2 * (1 + p) - (1 + q / 4) = p ^ 3 * (5 / 8) + p * q * (1 / 8) + p ^ 4 * (-3 / 8)
      + p ^ 2 * q * (-1 / 8) + (1 + p) * (3 * p ^ 2 + q) ^ 2 / 64 by dsimp [wa]; ring, abs_le]
    constructor <;> linarith
  have htot : |w ^ 2 - wa ^ 2| * (1 + p) ≤ 5 * m ^ 3 := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ 1 + p), ← abs_mul, show (w ^ 2 - wa ^ 2) * (1 + p) =
      (q / 4) * (w ^ 4 - 1) - (wa ^ 2 * (1 + p) - (1 + q / 4)) by linear_combination hwq]
    exact abs_sub_le_iff.mpr ⟨by linarith [abs_le.mp hpiece1, abs_le.mp hpiece2],
      by linarith [abs_le.mp hpiece1, abs_le.mp hpiece2]⟩
  have hsq_b : |w ^ 2 - wa ^ 2| ≤ 7 * m ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right h1p_lo (abs_nonneg (w ^ 2 - wa ^ 2))]
  have hwa : 1 / 2 ≤ wa := by dsimp [wa]; linarith [sq_nonneg p]
  rw [show w ^ 2 - wa ^ 2 = (w - wa) * (w + wa) by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ w + wa)] at hsq_b
  linarith [le_mul_of_one_le_right (abs_nonneg (w - wa)) (by linarith : 1 ≤ w + wa)]

/-- Explicit $O(v^{-6})$ asymptotic error bound for $\mathbf{J}_v(L)$ ($4L\|\mathbf{g}\| \le v^2$).
-/
theorem constForce_Jv_series_bound {g τ n : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hτ : ‖τ‖ = 1) (hn : ‖n‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hL : 0 ≤ L) (hv : 0 < v) (hvel : 4 * L * ‖g‖ ≤ v ^ 2) :
    let T := constForceTime g τ L v
    let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g); let v_out := v_in + T • g
    ‖vectorRayIntegral 1 v v_in v_out - (L • g - ((L ^ 2 / (2 * v ^ 2)) * ⟪g, τ⟫_ℝ) • g +
      ((L ^ 3 / (8 * v ^ 4)) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) • g)‖ ≤
      7 * L ^ 4 * ‖g‖ ^ 4 / v ^ 6 := by
  intro T v_in v_out; by_cases hg : g = 0
  · subst hg; simp [v_out, v_in, vectorRayIntegral_apply]
  · by_cases hL0 : L = 0
    · subst hL0
      have hT0 : T = 0 := by
        simp [T, Real.sqrt_sq (sq_nonneg v)]
      simp [v_out, v_in, hT0, vectorRayIntegral_apply]
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
      have hcs : |⟪g, τ⟫_ℝ| ≤ ‖g‖ := by simpa [hτ] using abs_real_inner_le_norm g τ
      have hsub_le : ‖g‖ - ⟪g, τ⟫_ℝ ≤ 2 * ‖g‖ := by linarith [(abs_le.mp hcs).1]
      have hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hsub_le hL, mul_pos hLpos hgn]
      have hTpos := constForceTime_pos hLpos hv hcond
      set ε := 1 / v ^ 2; set p := L * ⟪g, τ⟫_ℝ * ε; set q := ‖g‖ ^ 2 * L ^ 2 * ε ^ 2
      set m := L * ‖g‖ * ε; set w := v * T / L
      have hm_le : m ≤ 1 / 4 := by
        dsimp [m, ε]; rw [mul_one_div, div_le_iff₀ (pow_pos hv 2)]; linarith
      have hp_abs : |p| ≤ m := by
        dsimp [p, m]
        rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_pos (by positivity : 0 < ε)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hL) (by positivity)
      have hq_eq : q = m ^ 2 := by dsimp [q, m]; ring
      have hdisc_lo : 1 / 2 ≤ (1 + p) ^ 2 - q := by
        have := (abs_le.mp hp_abs).1; have := (abs_le.mp hp_abs).2
        have : m ^ 2 ≤ 1 / 16 := by nlinarith
        nlinarith [hq_eq]
      have hw2_eq : w ^ 2 = 2 / (1 + p + Real.sqrt ((1 + p) ^ 2 - q)) := by
        dsimp [w, T]; rw [div_pow, mul_pow, constForceTime_sq_rationalized hg hL hcond]
        set A := v ^ 2 + L * ⟪g, τ⟫_ℝ; set D := Real.sqrt (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)
        have hpull : Real.sqrt ((1 + p) ^ 2 - q) = D / v ^ 2 := by rw [show (1 + p) ^ 2 - q =
          (A ^ 2 - ‖g‖ ^ 2 * L ^ 2) / (v ^ 2) ^ 2 by dsimp [A, p, q, ε]; field_simp,
          Real.sqrt_div (constForce_discriminant_pos hL hcond).le, Real.sqrt_sq (sq_nonneg v)]
        have h1p : 0 < 1 + p := by linarith [(abs_le.mp hp_abs).1]
        have hA : (1 + p) * v ^ 2 = A := by dsimp [A, p, ε]; field_simp
        have hd2 : 0 < A + D := by
          linarith [hA, mul_pos h1p (pow_pos hv 2), Real.sqrt_nonneg (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)]
        rw [hpull, show 1 + p + D / v ^ 2 = (A + D) / v ^ 2 by dsimp [A, p, ε]; field_simp]
        field_simp [hv.ne', hLpos.ne', hd2.ne']
      have hden_lo : 1 ≤ 1 + p + Real.sqrt ((1 + p) ^ 2 - q) := by
        have hsq_lo : (1 / 2 : ℝ) ≤ Real.sqrt ((1 + p) ^ 2 - q) :=
          Real.le_sqrt_of_sq_le (by linarith : (1 / 2 : ℝ) ^ 2 ≤ (1 + p) ^ 2 - q)
        linarith [(abs_le.mp hp_abs).1]
      have hden_hi : 1 + p + Real.sqrt ((1 + p) ^ 2 - q) ≤ 5 / 2 := by
        have hsq : Real.sqrt ((1 + p) ^ 2 - q) ≤ 1 + p := Real.sqrt_le_iff.mpr
          ⟨by linarith [(abs_le.mp hp_abs).1], by linarith [sq_nonneg m, hq_eq]⟩
        linarith [(abs_le.mp hp_abs).2]
      have hw2_hi : w ^ 2 ≤ 2 := by rw [hw2_eq, div_le_iff₀ (by linarith)]; linarith
      have hw_lo : 1 / 2 ≤ w := by
        have hw2_lo : 4 / 5 ≤ w ^ 2 := by rw [hw2_eq, le_div_iff₀ (by linarith)]; linarith
        have hw_nn : 0 ≤ w := div_nonneg (mul_nonneg hv.le hTpos.le) hL; nlinarith
      have hwq : w ^ 2 * (1 + p) = 1 + (q / 4) * w ^ 4 := by
        have hm := congrArg (· / L ^ 2) (constForce_quartic_scaled hL hv hcond)
        have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
        dsimp [w, p, q, ε] at hm ⊢; field_simp at hm ⊢; linarith
      have hrem := quartic_remainder_bound (by positivity) hm_le hp_abs hq_eq hw_lo hw2_hi hwq
      have hnorm_eq := norm_sq_eq_inner_sq_add_inner_sq_cf (g := g) hτ hn hnt
      have hvec_eq : vectorRayIntegral 1 v v_in v_out - (L • g - ((L ^ 2 / (2 * v ^ 2)) *
          ⟪g, τ⟫_ℝ) • g + ((L ^ 3 / (8 * v ^ 4)) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) • g) =
          (L * (w - (1 - p / 2 + (3 * p ^ 2 + q) / 8))) • g := by
        rw [show vectorRayIntegral 1 v v_in v_out = (v * T) • g by
          simp [v_out, v_in, vectorRayIntegral_apply, smul_smul], ← sub_smul, ← add_smul,
          ← sub_smul]; congr 1; rw [show 4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2 = 3 * ⟪g, τ⟫_ℝ ^ 2 +
          ‖g‖ ^ 2 by linarith]; dsimp [w, p, q, ε]; field_simp
      rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
      calc L * |w - (1 - p / 2 + (3 * p ^ 2 + q) / 8)| * ‖g‖ ≤ L * (7 * m ^ 3) * ‖g‖ := by gcongr
        _ = 7 * L ^ 4 * ‖g‖ ^ 4 / v ^ 6 := by dsimp [m, ε]; field_simp

/-- Uniform asymptotic $O(v^{-6})$ expansion of $\mathbf{J}_v(L)$ in powers of $v^{-2}$. -/
theorem constForce_Jv_series_expansion {g τ n : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hτ : ‖τ‖ = 1) (hn : ‖n‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∃ V₀ > 0, ∀ v : ℝ, V₀ ≤ v →
      let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
      ‖vectorRayIntegral 1 v v_in (v_in + T • g) - (L • g - ((L ^ 2 / (2 * v ^ 2)) * ⟪g, τ⟫_ℝ) • g +
        ((L ^ 3 / (8 * v ^ 4)) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) • g)‖ ≤ C / v ^ 6 := by
  refine ⟨7 * L ^ 4 * ‖g‖ ^ 4, by positivity, max 1 (2 * Real.sqrt (L * ‖g‖)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v hv ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) (le_trans (le_max_right _ _) hv) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hL (norm_nonneg g))] at hsq
  exact constForce_Jv_series_bound hτ hn hnt hL
    (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hv)) (by linarith)

/-- True $O(v^{-2})$ limit $\lim_{v\to\infty} v^2 (\mathbf{J}_v(L) - L\,\mathbf{g}) =
\mathbf{Q}[\mathbf{F}](L)$. -/
theorem constForce_Jv_order_two_tendsto {g τ n : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hτ : ‖τ‖ = 1) (hn : ‖n‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : 0 ≤ L) :
    Tendsto (fun v : ℝ ↦
      let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
      v ^ 2 • (vectorRayIntegral 1 v v_in (v_in + T • g) - L • g))
      atTop (𝓝 ((-(L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ) • g)) := by
  obtain ⟨C, _, V₀, hV₀, hbound⟩ := constForce_Jv_series_expansion (g := g) hτ hn hnt hL
  let c₂ := (-(L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ) • g
  let c₄ := ((L ^ 3 / 8 : ℝ) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) • g
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun v : ℝ ↦ C / v ^ 4 + 1 / v ^ 2 * ‖c₄‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using ((tendsto_const_nhds
      (x := C)).div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))).add (((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).mul_const ‖c₄‖))
  filter_upwards [eventually_ge_atTop V₀] with v hv
  have hvpos : 0 < v := lt_of_lt_of_le hV₀ hv; have hb := hbound v hv; dsimp only at hb ⊢
  let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
  let Jv := vectorRayIntegral 1 v v_in (v_in + T • g)
  rw [show v ^ 2 • (Jv - L • g) - c₂ = v ^ 2 • (Jv - (L • g - ((L ^ 2 / (2 * v ^ 2)) * ⟪g, τ⟫_ℝ)
      • g + ((L ^ 3 / (8 * v ^ 4)) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) • g)) + (1 / v ^ 2) • c₄
    by dsimp [c₂, c₄]; simp only [smul_sub, smul_add, smul_smul]; rw [show v ^ 2 * ((L ^ 2 / (2 *
      v ^ 2)) * ⟪g, τ⟫_ℝ) = (L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ by field_simp, show v ^ 2 * ((L ^ 3 / (8 *
      v ^ 4)) * (4 * ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) = (1 / v ^ 2) * ((L ^ 3 / 8 : ℝ) * (4 *
      ⟪g, τ⟫_ℝ ^ 2 + ⟪g, n⟫_ℝ ^ 2)) by field_simp]; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg v), Real.norm_of_nonneg (by positivity)]
  calc v ^ 2 * ‖Jv - _‖ + 1 / v ^ 2 * ‖c₄‖ ≤ v ^ 2 * (C / v ^ 6) + 1 / v ^ 2 * ‖c₄‖ := by gcongr
    _ = C / v ^ 4 + 1 / v ^ 2 * ‖c₄‖ := by field_simp

/-- True $O(v^{-4})$ limit when $g_\parallel = 0$:
$\lim_{v\to\infty} v^4 (\mathbf{J}_v(L) - L\,\mathbf{g}) = \mathbf{P}[\mathbf{F}](L)$. -/
theorem constForce_Jv_order_four_tendsto {g τ n : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hτ : ‖τ‖ = 1) (hn : ‖n‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hgt : ⟪g, τ⟫_ℝ = 0) (hL : 0 ≤ L) :
    Tendsto (fun v : ℝ ↦
      let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
      v ^ 4 • (vectorRayIntegral 1 v v_in (v_in + T • g) - L • g))
      atTop (𝓝 (((L ^ 3 / 8 : ℝ) * ⟪g, n⟫_ℝ ^ 2) • g)) := by
  obtain ⟨C, _, V₀, hV₀, hbound⟩ := constForce_Jv_series_expansion (g := g) hτ hn hnt hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun v : ℝ ↦ C / v ^ 2) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  filter_upwards [eventually_ge_atTop V₀] with v hv
  have hvpos : 0 < v := lt_of_lt_of_le hV₀ hv; have hb := hbound v hv; dsimp only at hb ⊢
  rw [hgt, mul_zero, zero_smul, sub_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hb
  let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
  let Jv := vectorRayIntegral 1 v v_in (v_in + T • g)
  rw [show v ^ 4 • (Jv - L • g) - ((L ^ 3 / 8 : ℝ) * ⟪g, n⟫_ℝ ^ 2) • g =
      v ^ 4 • (Jv - (L • g + ((L ^ 3 / (8 * v ^ 4)) * ⟪g, n⟫_ℝ ^ 2) • g)) by
    simp only [smul_sub, smul_add, smul_smul]; rw [show v ^ 4 * ((L ^ 3 / (8 * v ^ 4)) *
      ⟪g, n⟫_ℝ ^ 2) = (L ^ 3 / 8 : ℝ) * ⟪g, n⟫_ℝ ^ 2 by field_simp]; module,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hvpos.le 4)]
  calc v ^ 4 * ‖Jv - _‖ ≤ v ^ 4 * (C / v ^ 6) := by gcongr
    _ = C / v ^ 2 := by field_simp

/-- Erratum witness: `pertY1` has opposite sign to $\frac{1}{2} s(L - s)\,\mathbf{g}$. -/
theorem erratum_constForce_pertY1_sign {g x_in τ : EuclideanSpace ℝ (Fin 2)} {L s : ℝ}
    (hg : g ≠ 0) (hs : 0 < s) (hsL : s < L) :
    pertY1 (fun _ ↦ g) x_in τ L 1 (s / L) ≠ ((1 / 2 : ℝ) * s * (L - s)) • g := by
  rw [constForce_pertY1 g x_in τ (lt_trans hs hsL).ne' s]; intro heq
  have hdiff : (s * (L - s)) • g = 0 := by rw [show s * (L - s) = (1 / 2 : ℝ) * s * (L - s) -
    (1 / 2 : ℝ) * s * (s - L) by ring, sub_smul, heq, sub_self]
  exact hg ((smul_eq_zero.mp hdiff).resolve_left (mul_pos hs (sub_pos.mpr hsL)).ne')

/-- Erratum witness: `pertQ` has opposite sign to $\frac{L^2}{2} g_\parallel \mathbf{g}$. -/
theorem erratum_constForce_pertQ_sign {g x_in τ : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hgτ : ⟪g, τ⟫_ℝ ≠ 0) :
    pertQ (fun _ ↦ g) x_in τ L 1 1 ≠ ((L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ) • g := by
  rw [constForce_pertQ]; have hg : g ≠ 0 := by intro h0; subst h0; exact hgτ (inner_zero_left τ)
  intro heq; have hdiff : (L ^ 2 * ⟪g, τ⟫_ℝ) • g = 0 := by rw [show L ^ 2 * ⟪g, τ⟫_ℝ =
    (L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ - (-(L ^ 2 / 2 : ℝ) * ⟪g, τ⟫_ℝ) by ring, sub_smul, heq, sub_self]
  exact hg ((smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (pow_ne_zero 2 hL.ne') hgτ))

/-- Erratum witness: printed Eq. (5.10) coefficients disagree with `pertQ`, `pertP`, and
the asymptotic $O(v^{-2})$ and $O(v^{-4})$ limits of $\mathbf{J}_v(L)$. -/
theorem erratum_constForce_series_coeffs :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (0 : ℝ) | 1 => 1
    pertQ (fun _ ↦ e₁) 0 e₁ 2 1 1 ≠ (((2 : ℝ) ^ 2 / 2) * ⟪e₁, e₁⟫_ℝ) • e₁ ∧
      pertP (fun _ ↦ e₂) 0 e₁ e₂ 2 1 1 ≠
        (((2 : ℝ) ^ 3 / 8) * (3 * ⟪e₂, e₁⟫_ℝ ^ 2 - ⟪e₂, e₂⟫_ℝ ^ 2)) • e₂ ∧
      Tendsto (fun v : ℝ ↦
        let T := constForceTime e₁ e₁ 2 v; let v_in := (2 / T) • e₁ - (1 / 2 : ℝ) • (T • e₁)
        v ^ 2 • (vectorRayIntegral 1 v v_in (v_in + T • e₁) - (2 : ℝ) • e₁))
        atTop (𝓝 ((-2 : ℝ) • e₁)) ∧
      Tendsto (fun v : ℝ ↦
        let T := constForceTime e₂ e₁ 2 v; let v_in := (2 / T) • e₁ - (1 / 2 : ℝ) • (T • e₂)
        v ^ 4 • (vectorRayIntegral 1 v v_in (v_in + T • e₂) - (2 : ℝ) • e₂))
        atTop (𝓝 ((1 : ℝ) • e₂)) := by
  intro e₁ e₂
  have he₂ne : e₂ ≠ 0 := lp2_basis_facts.2.1
  have he₁n : ‖e₁‖ = 1 := lp2_basis_facts.2.2.1
  have he₂n : ‖e₂‖ = 1 := lp2_basis_facts.2.2.2.1
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := lp2_basis_facts.2.2.2.2.1
  have he₂₂ : ⟪e₂, e₂⟫_ℝ = 1 := lp2_basis_facts.2.2.2.2.2.1
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := lp2_basis_facts.2.2.2.2.2.2.2
  refine ⟨erratum_constForce_pertQ_sign (by norm_num) (by rw [he₁₁]; norm_num), ?_, ?_, ?_⟩
  · rw [constForce_pertP, he₂₁, he₂₂]; intro heq
    have hdiff : (2 : ℝ) • e₂ = 0 := by rw [show (2 : ℝ) = (2 ^ 3 / 8 : ℝ) * (4 * 0 ^ 2 + 1 ^ 2)
      - (2 ^ 3 / 8 : ℝ) * (3 * 0 ^ 2 - 1 ^ 2) by norm_num, sub_smul, heq, sub_self]
    exact he₂ne ((smul_eq_zero.mp hdiff).resolve_left two_ne_zero)
  · have ht := constForce_Jv_order_two_tendsto (g := e₁) (L := 2) he₁n he₂n he₂₁ (by norm_num)
    rwa [he₁₁, show -((2 : ℝ) ^ 2 / 2) * 1 = -2 by norm_num] at ht
  · have ht := constForce_Jv_order_four_tendsto (g := e₂) (L := 2) he₁n he₂n he₂₁ he₂₁
      (by norm_num); rwa [he₂₂, show ((2 : ℝ) ^ 3 / 8) * 1 ^ 2 = 1 by norm_num] at ht

/-- Erratum witness: at $v = 2$ and $L = 2$, printed Eq. (5.10) disagrees with
`vectorRayIntegral` in both the parallel ($O(v^{-2})$) and orthogonal ($O(v^{-4})$) cases. -/
theorem erratum_constForce_Jv_series_counterexample :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (0 : ℝ) | 1 => 1
    let L : ℝ := 2; let v : ℝ := 2; let T₁ : ℝ := constForceTime e₁ e₁ L v
    let v_in₁ : EuclideanSpace ℝ (Fin 2) := (L / T₁) • e₁ - (1 / 2 : ℝ) • (T₁ • e₁)
    let printed₁ : EuclideanSpace ℝ (Fin 2) := L • e₁ + ((L ^ 2 / (2 * v ^ 2)) * ⟪e₁, e₁⟫_ℝ) • e₁
      + ((L ^ 3 / (8 * v ^ 4)) * (3 * ⟪e₁, e₁⟫_ℝ ^ 2 - ⟪e₁, e₂⟫_ℝ ^ 2)) • e₁
    let T₂ : ℝ := constForceTime e₂ e₁ L v
    let v_in₂ : EuclideanSpace ℝ (Fin 2) := (L / T₂) • e₁ - (1 / 2 : ℝ) • (T₂ • e₂)
    let printed₂ : EuclideanSpace ℝ (Fin 2) := L • e₂ + ((L ^ 2 / (2 * v ^ 2)) * ⟪e₂, e₁⟫_ℝ) • e₂
      + ((L ^ 3 / (8 * v ^ 4)) * (3 * ⟪e₂, e₁⟫_ℝ ^ 2 - ⟪e₂, e₂⟫_ℝ ^ 2)) • e₂
    vectorRayIntegral 1 v v_in₁ (v_in₁ + T₁ • e₁) ≠ printed₁ ∧
      vectorRayIntegral 1 v v_in₂ (v_in₂ + T₂ • e₂) ≠ printed₂ := by
  intro e₁ e₂ L v T₁ v_in₁ printed₁ T₂ v_in₂ printed₂
  have he₁_ne : e₁ ≠ 0 := lp2_basis_facts.1
  have he₁n : ‖e₁‖ = 1 := lp2_basis_facts.2.2.1
  have he₂n : ‖e₂‖ = 1 := lp2_basis_facts.2.2.2.1
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := lp2_basis_facts.2.2.2.2.1
  have he₂₂ : ⟪e₂, e₂⟫_ℝ = 1 := lp2_basis_facts.2.2.2.2.2.1
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := lp2_basis_facts.2.2.2.2.2.2.1
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := lp2_basis_facts.2.2.2.2.2.2.2
  constructor
  · have hcond₁ : L * (‖e₁‖ - ⟪e₁, e₁⟫_ℝ) < v ^ 2 := by rw [he₁n, he₁₁]; norm_num
    have hT₁_pos := constForceTime_pos (by norm_num) (by norm_num) hcond₁
    have hT₁_sq : T₁ ^ 2 = 12 - 8 * Real.sqrt 2 := by
      dsimp [T₁]; rw [constForceTime_sq_of_ne_zero he₁_ne (by norm_num) hcond₁, he₁n, he₁₁,
        show (v ^ 2 + L * 1) ^ 2 - 1 ^ 2 * L ^ 2 = 32 by norm_num, show Real.sqrt 32 =
          4 * Real.sqrt 2 by rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]]; ring
    have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hJv₁ : ⟪vectorRayIntegral 1 v v_in₁ (v_in₁ + T₁ • e₁), e₁⟫_ℝ < 2 := by
      rw [vectorRayIntegral_apply, one_mul, add_sub_cancel_left, smul_smul, inner_smul_left,
        RCLike.conj_to_real, he₁₁, mul_one]
      have hsq : (v * T₁) ^ 2 < 2 ^ 2 := by rw [mul_pow, hT₁_sq]; dsimp [v]; linarith
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < v) hT₁_pos]
    have hpr₁ : (2 : ℝ) < ⟪printed₁, e₁⟫_ℝ := by
      dsimp [printed₁, L, v]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        he₁₁, he₁₂]
      norm_num
    intro heq; have := congrArg (⟪·, e₁⟫_ℝ) heq; linarith
  · have hcond₂ : L * (‖e₂‖ - ⟪e₂, e₁⟫_ℝ) < v ^ 2 := by rw [he₂n, he₂₁]; norm_num
    have hT₂_pos := constForceTime_pos (by norm_num) (by norm_num) hcond₂
    have hq₂ := constForce_quartic_scaled (g := e₂) (τ := e₁) (L := L) (v := v)
      (by norm_num) (by norm_num) hcond₂
    have hJv₂ : (2 : ℝ) < ⟪vectorRayIntegral 1 v v_in₂ (v_in₂ + T₂ • e₂), e₂⟫_ℝ := by
      rw [vectorRayIntegral_apply, one_mul, add_sub_cancel_left, smul_smul, inner_smul_left,
        RCLike.conj_to_real, he₂₂, mul_one]
      have hsq : 2 ^ 2 < (v * T₂) ^ 2 := by
        dsimp only [L, v] at hq₂ ⊢; rw [he₂₁, he₂n] at hq₂
        have : 0 < (1 / (4 * (2 : ℝ) ^ 4)) * (2 * T₂) ^ 4 := by positivity
        linarith
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < v) hT₂_pos]
    have hpr₂ : ⟪printed₂, e₂⟫_ℝ < 2 := by
      dsimp [printed₂, L, v]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        he₂₁, he₂₂]
      norm_num
    intro heq; have := congrArg (⟪·, e₂⟫_ℝ) heq; linarith

end ConstantForcePerturbative

section ConstantForceCriticalVelocity

/-- Equivalence of discriminant positivity with $v^2 > L (\|\mathbf{g}\| - \langle \mathbf{g},
\boldsymbol{\tau} \rangle)$ ($L \ge 0$, $v > 0$, $\|\boldsymbol{\tau}\| \le 1$). -/
theorem constForce_discriminant_pos_iff {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hL : 0 ≤ L) (hv : 0 < v) (hτ : ‖τ‖ ≤ 1) :
    0 < (v ^ 2 + L * ⟪g, τ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * L ^ 2 ↔ L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 := by
  refine ⟨fun hdisc ↦ ?_, constForce_discriminant_pos hL⟩
  rw [constForce_discriminant_factor] at hdisc
  have hcs : |⟪g, τ⟫_ℝ| ≤ ‖g‖ := (abs_real_inner_le_norm g τ).trans
    (by simpa using mul_le_mul_of_nonneg_left hτ (norm_nonneg g))
  have hsum : 0 ≤ ‖g‖ + ⟪g, τ⟫_ℝ := by linarith [(abs_le.mp hcs).1]
  exact sub_pos.mp (pos_of_mul_pos_left hdisc (by nlinarith [pow_pos hv 2, mul_nonneg hL hsum]))

/-- Surjectivity of `unitTangent` onto unit vectors in $\mathbb{R}^2$. -/
theorem exists_unitTangent_eq {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    ∃ θ : ℝ, unitTangent θ = w := by
  let z : ℂ := ⟨w.ofLp 1, -(w.ofLp 0)⟩
  have hznorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hwsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by rw [← lp2_norm_sq, hw, one_pow]
      dsimp [z]; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg z])
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨Complex.arg z, ?_⟩; ext i; fin_cases i
  · change (unitTangent (Complex.arg z)).ofLp 0 = w.ofLp 0
    rw [unitTangent_ofLp_zero, Complex.sin_arg, hznorm, div_one]; dsimp [z]; ring
  · change (unitTangent (Complex.arg z)).ofLp 1 = w.ofLp 1
    rw [unitTangent_ofLp_one, Complex.cos_arg hz_ne, hznorm, div_one]

/-- Fixed-length angular upper bound $L (\|\mathbf{g}\| - \langle \mathbf{g},
\boldsymbol{\tau}(\theta) \rangle) \le 2 L \|\mathbf{g}\|$ for $L \ge 0$. -/
theorem constForce_fixed_length_vel_le (g : EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : 0 ≤ L) (θ : ℝ) :
    L * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) ≤ 2 * L * ‖g‖ := by
  have hcs : |⟪g, unitTangent θ⟫_ℝ| ≤ ‖g‖ := by
    simpa [norm_unitTangent] using abs_real_inner_le_norm g (unitTangent θ)
  nlinarith [(abs_le.mp hcs).1]

/-- Attainment of the fixed-length bound at
$\boldsymbol{\tau}(\theta) = -\|\mathbf{g}\|^{-1}\mathbf{g}$. -/
theorem constForce_fixed_length_eq_of_unitTangent {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0)
    (L : ℝ) {θ : ℝ} (hθ : unitTangent θ = -(‖g‖⁻¹ • g)) :
    L * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) = 2 * L * ‖g‖ := by
  rw [hθ, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg; field_simp; ring

/-- Fixed-length critical-velocity squared: $\max_\theta L (\|\mathbf{g}\| -
\langle \mathbf{g}, \boldsymbol{\tau}(\theta) \rangle) = 2 L \|\mathbf{g}\|$
($L \ge 0$, $\mathbf{g} \ne \mathbf{0}$). -/
theorem constForce_fixed_length_max_vel {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) {L : ℝ}
    (hL : 0 ≤ L) : (∀ θ : ℝ, L * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) ≤ 2 * L * ‖g‖) ∧
      ∃ θ : ℝ, unitTangent θ = -(‖g‖⁻¹ • g) ∧
        L * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) = 2 * L * ‖g‖ := by
  refine ⟨constForce_fixed_length_vel_le g hL, ?_⟩
  obtain ⟨θ, hθ⟩ := exists_unitTangent_eq (w := -(‖g‖⁻¹ • g)) (by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)])
  exact ⟨θ, hθ, constForce_fixed_length_eq_of_unitTangent hg L hθ⟩

/-- Global unit-disk chord bound $L(\rho)(\|\mathbf{g}\| - \langle \mathbf{g},
\boldsymbol{\tau}(\theta) \rangle) \le 4 \|\mathbf{g}\|$. -/
theorem constForce_chord_vel_le (g : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ) :
    chordLength ρ * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) ≤ 4 * ‖g‖ := by
  have hL_nn : 0 ≤ chordLength ρ := by rw [chordLength_apply]; positivity
  have hsq : Real.sqrt (1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg ρ])
  have hL_le : chordLength ρ ≤ 2 := by rw [chordLength_apply]; linarith
  nlinarith [constForce_fixed_length_vel_le g hL_nn θ, norm_nonneg g]

/-- Global unit-disk critical-velocity squared: $\max_{|\rho| \le 1, \theta} L(\rho)
(\|\mathbf{g}\| - \langle \mathbf{g}, \boldsymbol{\tau}(\theta) \rangle) = 4 \|\mathbf{g}\|$. -/
theorem constForce_global_critical_velocity {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) :
    (∀ ρ θ : ℝ, |ρ| ≤ 1 → chordLength ρ * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) ≤ 4 * ‖g‖) ∧
      ∃ θ : ℝ, unitTangent θ = -(‖g‖⁻¹ • g) ∧
        chordLength 0 * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) = 4 * ‖g‖ := by
  refine ⟨fun ρ θ _ ↦ constForce_chord_vel_le g ρ θ, ?_⟩
  have hL0 : chordLength 0 = 2 := by simp [chordLength_apply]
  obtain ⟨_, θ, hθ, heq⟩ := constForce_fixed_length_max_vel hg (L := chordLength 0)
    (by rw [hL0]; norm_num); exact ⟨θ, hθ, by rw [heq, hL0]; ring⟩

/-- Speed threshold $v > 2 \sqrt{\|\mathbf{g}\|}$ guarantees uniform discriminant positivity. -/
theorem constForce_uniform_discriminant_pos
    {g : EuclideanSpace ℝ (Fin 2)} {v : ℝ} (hv : 2 * Real.sqrt ‖g‖ < v) (ρ θ : ℝ) :
    0 < (v ^ 2 + chordLength ρ * ⟪g, unitTangent θ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * chordLength ρ ^ 2 := by
  have hv2 : 4 * ‖g‖ < v ^ 2 := by
    have hsq := pow_lt_pow_left₀ hv (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg g)] at hsq; linarith
  exact constForce_discriminant_pos (by rw [chordLength_apply]; positivity)
    (lt_of_le_of_lt (constForce_chord_vel_le g ρ θ) hv2)

/-- Strict inequality $\sqrt{2 L \|\mathbf{g}\|} < 2 \sqrt{\|\mathbf{g}\|}$ for $0 < L < 2$ and
$\mathbf{g} \ne \mathbf{0}$. -/
theorem constForce_fixed_length_crit_lt_global {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0)
    {L : ℝ} (hL0 : 0 < L) (hL2 : L < 2) : Real.sqrt (2 * L * ‖g‖) < 2 * Real.sqrt ‖g‖ := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [show 2 * Real.sqrt ‖g‖ = Real.sqrt (4 * ‖g‖) by rw [show 4 * ‖g‖ = 2 ^ 2 * ‖g‖ by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Any nonzero $\mathbf{g}$ and speed $0 < v < 2 \sqrt{\|\mathbf{g}\|}$ fails the diameter
discriminant condition along $\boldsymbol{\tau}(\theta) = -\|\mathbf{g}\|^{-1}\mathbf{g}$. -/
theorem erratum_constForce_critical_velocity_general
    {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) {v : ℝ} (hv0 : 0 < v)
    (hv : v < 2 * Real.sqrt ‖g‖) : ∃ θ : ℝ, unitTangent θ = -(‖g‖⁻¹ • g) ∧
      ¬ (chordLength 0 * (‖g‖ - ⟪g, unitTangent θ⟫_ℝ) < v ^ 2) ∧
      (v ^ 2 + chordLength 0 * ⟪g, unitTangent θ⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * chordLength 0 ^ 2 < 0 := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  obtain ⟨_, θ, hθ, heq⟩ := constForce_global_critical_velocity hg
  have hv2 : v ^ 2 < 4 * ‖g‖ := by
    have hsq := pow_lt_pow_left₀ hv hv0.le (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hgn.le] at hsq; linarith
  have hgt : ⟪g, unitTangent θ⟫_ℝ = -‖g‖ := by
    rw [hθ, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
  refine ⟨θ, hθ, by rw [heq]; linarith, ?_⟩
  rw [show chordLength 0 = 2 by simp [chordLength_apply], hgt, show (v ^ 2 + 2 * -‖g‖) ^ 2 -
    ‖g‖ ^ 2 * 2 ^ 2 = v ^ 2 * (v ^ 2 - 4 * ‖g‖) by ring]
  exact mul_neg_of_pos_of_neg (pow_pos hv0 2) (by linarith)

/-- Concrete erratum witness: for $\mathbf{g} = (1, 0)$, $L(\sqrt{3}/2) = 1$, and $v = \sqrt{3}$,
$\sqrt{2 L \|\mathbf{g}\|} < v < 2 \sqrt{\|\mathbf{g}\|}$ yet the diameter discriminant is negative.
-/
theorem erratum_constForce_critical_velocity_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let ρ₁ : ℝ := Real.sqrt 3 / 2; let L : ℝ := chordLength ρ₁; let v : ℝ := Real.sqrt 3
    let ρ₀ : ℝ := 0; let θ₀ : ℝ := Real.pi / 2
    |ρ₁| ≤ 1 ∧ L = 1 ∧ ‖g‖ = 1 ∧ Real.sqrt (2 * L * ‖g‖) < v ∧ v < 2 * Real.sqrt ‖g‖ ∧
      unitTangent θ₀ = -(‖g‖⁻¹ • g) ∧ ¬ (chordLength ρ₀ * (‖g‖ - ⟪g, unitTangent θ₀⟫_ℝ) < v ^ 2) ∧
      (v ^ 2 + chordLength ρ₀ * ⟪g, unitTangent θ₀⟫_ℝ) ^ 2 - ‖g‖ ^ 2 * chordLength ρ₀ ^ 2 < 0 := by
  intro g ρ₁ L v ρ₀ θ₀
  have hgn : ‖g‖ = 1 := lp2_basis_facts.2.2.1
  have hρ₁_le : |ρ₁| ≤ 1 := by
    have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    dsimp [ρ₁]; rw [abs_le]; constructor <;> linarith
  have hL_eq : L = 1 := by
    dsimp [L, ρ₁]
    rw [chordLength_apply, div_pow, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) - 3 / 2 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hθ₀ : unitTangent θ₀ = -(‖g‖⁻¹ • g) := by
    rw [hgn, inv_one, one_smul]; ext i; fin_cases i
    · simp [g, θ₀]
    · simp [g, θ₀]
  have hgt : ⟪g, unitTangent θ₀⟫_ℝ = -1 := by
    rw [hθ₀, hgn, inv_one, one_smul, inner_neg_right, real_inner_self_eq_norm_sq, hgn]; norm_num
  have hL0 : chordLength ρ₀ = 2 := by simp [ρ₀, chordLength_apply]
  have hv2 : v ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt1 : Real.sqrt (2 * L * ‖g‖) < v := by
    rw [hL_eq, hgn]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : v < 2 * Real.sqrt ‖g‖ := by
    rw [hgn, Real.sqrt_one, mul_one]; dsimp [v]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hρ₁_le, hL_eq, hgn, hlt1, hlt2, hθ₀,
    by rw [hL0, hgn, hgt, hv2]; norm_num, by rw [hL0, hgn, hgt, hv2]; norm_num⟩

end ConstantForceCriticalVelocity

end Papers.arxiv_2608_13105
