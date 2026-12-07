module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, Luigi Roberti, "A note
   on the lower boundary condition for Ekman flows", arXiv:2607.29261 (v2),
   https://arxiv.org/abs/2607.29261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2607_29261.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reverse Ekman Spiral Under a Mid-Depth Stress-Free Boundary Condition

This module formalizes Section 2 (Theorem 1, `manuscript.tex:199-248`) of Puntini and Roberti
(`arXiv:2607.29261v2`), proving that imposing a stress-free condition $U'(-D) = 0$ at an
intermediate depth $-D \in (-H, 0)$ yields an unphysical "reverse Ekman spiral":

1. **Energy identity (`ekman_energy_identity`)**:
   $m(z) U'(z) \overline{U(z)} = \int_{-D}^z m(s) |U'(s)|^2\,\mathrm{d}s +
   \mathrm{i} f \int_{-D}^z \rho(s) |U(s)|^2\,\mathrm{d}s$ for all $z \in [-H, 0]$.
2. **Global nonvanishing (`ekman_ne_zero_of_wind_ne_zero`)**:
   Under non-zero wind stress $\boldsymbol{\tau} \neq 0$, $U(z) \neq 0$ everywhere on $[-H, 0]$.
3. **Radial speed profile (`ekman_radial_deriv_identity`, `ekman_radial_deriv_sign`,
   `theorem_1_speed_profile`)**:
   $|U(z)|$ is strictly increasing on $[-D, 0]$ (decreasing with depth $d = -z$ from $0$ to $D$),
   strictly decreasing on $[-H, -D]$ (increasing again with depth below $z = -D$), and attains
   its strict global minimum on $[-H, 0]$ at $z = -D$.
4. **Phase rotation and deflection angle (`ekman_polar_decomposition`,
   `ekman_phase_deriv_identity`, `ekman_phase_deriv_sign`,
   `theorem_1_angle_profile_northern_hemisphere`, `theorem_1_unoriented_angle_profile`)**:
   In the northern hemisphere ($f > 0$), the deflection angle between $\boldsymbol{\tau}$ and
   $U(z)$ increases with depth until $z = -D$, reaches its strict global maximum there, and
   decreases with depth for $z \in [-H, -D)$.
5. **Non-vacuity analytical witness (`exists_satisfiesMidDepthStressFreeBVP_nondegenerate`)**:
   Constructs the exact constant-viscosity, constant-density hyperbolic solution
   $U(z) = \frac{\boldsymbol{\tau}}{m_0 \kappa \sinh(\kappa D)} \cosh(\kappa(z + D))$.

## Source correspondence

- `manuscript.tex`, Section 2 (Eq. (11) at `manuscript.tex:199-205`, Theorem 1 at
  `manuscript.tex:207-209`, Eq. (12) at `manuscript.tex:212-216`, Eq. (14) at
  `manuscript.tex:222-224`, Eq. (15) at `manuscript.tex:226-228`, and Eq. (17) at
  `manuscript.tex:239-246`).
-/

public section

namespace Papers.arxiv_2607_29261

open Complex MeasureTheory Set intervalIntegral

private theorem hasDerivAt_conj_comp {U : ℝ → ℂ} {U' : ℂ} {z : ℝ} (hU : HasDerivAt U U' z) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (U s)) (starRingEnd ℂ U') z :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hU

private theorem mul_conj_ofReal_norm_sq (w : ℂ) :
    w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem re_integral_ofReal_mul_norm_sq {a b : ℝ} {g : ℝ → ℝ} {U : ℝ → ℂ} :
    Complex.re (∫ s in a..b, (g s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) =
      ∫ s in a..b, g s * ‖U s‖ ^ 2 := by
  have heq : (fun s ↦ (g s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) =
      (fun s ↦ ((g s * ‖U s‖ ^ 2 : ℝ) : ℂ)) := by
    ext s; push_cast; rfl
  rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_re]

private theorem im_integral_ofReal_mul_norm_sq {a b : ℝ} {g : ℝ → ℝ} {U : ℝ → ℂ} :
    Complex.im (∫ s in a..b, (g s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) = 0 := by
  have heq : (fun s ↦ (g s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) =
      (fun s ↦ ((g s * ‖U s‖ ^ 2 : ℝ) : ℂ)) := by
    ext s; push_cast; rfl
  rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- Energy identity (Section 2, Eq. (12), `manuscript.tex:212-216`) for the complex mid-depth
stress-free Ekman BVP: for all $z \in [-H, 0]$,
$$m(z) U'(z) \overline{U(z)} = \int_{-D}^z m(s) |U'(s)|^2\,\mathrm{d}s +
\mathrm{i} f \int_{-D}^z \rho(s) |U(s)|^2\,\mathrm{d}s.$$ -/
theorem ekman_energy_identity {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    {z : ℝ} (hz : z ∈ Icc (-H) 0) :
    (m z : ℂ) * deriv U z * starRingEnd ℂ (U z) =
      (∫ s in (-D)..z, (m s : ℂ) * ((‖deriv U s‖ ^ 2 : ℝ) : ℂ)) +
      I * (f : ℂ) * (∫ s in (-D)..z, (ρ s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) := by
  have hD_mem : -D ∈ Icc (-H) 0 := ⟨by linarith, by linarith⟩
  have hsub : uIcc (-D) z ⊆ Icc (-H) 0 := uIcc_subset_Icc hD_mem hz
  have hU_cont : ContinuousOn U (Icc (-H) 0) :=
    fun s hs ↦ (hU s hs).continuousAt.continuousWithinAt
  have hmU'_cont : ContinuousOn (fun s ↦ (m s : ℂ) * deriv U s) (Icc (-H) 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hm_cont).mul hU'_cont
  have hconj_cont : ContinuousOn (fun s ↦ starRingEnd ℂ (U s)) (Icc (-H) 0) :=
    Complex.conjCLE.continuous.comp_continuousOn hU_cont
  have hIoo_sub : Ioo (min (-D) z) (max (-D) z) ⊆ Ioo (-H) 0 :=
    Ioo_subset_Ioo (le_min (by linarith) hz.1) (max_le (by linarith) hz.2)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s ↦ (m s : ℂ) * deriv U s)
    (v := fun s ↦ starRingEnd ℂ (U s))
    (u' := fun s ↦ I * (f : ℂ) * (ρ s : ℂ) * U s)
    (v' := fun s ↦ starRingEnd ℂ (deriv U s))
    (hmU'_cont.mono hsub) (hconj_cont.mono hsub)
    (fun s hs ↦ hbvp.1.2 s (hIoo_sub hs))
    (fun s hs ↦ hasDerivAt_conj_comp (hU s (Ioo_subset_Icc_self.trans hsub hs)))
    (((Complex.continuous_ofReal.comp_continuousOn (hρ_cont.mono hsub)).const_mul
        (I * (f : ℂ))).mul (hU_cont.mono hsub)).intervalIntegrable
    (Complex.conjCLE.continuous.comp_continuousOn (hU'_cont.mono hsub)).intervalIntegrable
  have hbot : (m (-D) : ℂ) * deriv U (-D) * starRingEnd ℂ (U (-D)) = 0 := by
    rw [hbvp.2.2]
    ring
  have h1 : (∫ s in (-D)..z, (m s : ℂ) * deriv U s * starRingEnd ℂ (deriv U s)) =
      ∫ s in (-D)..z, (m s : ℂ) * ((‖deriv U s‖ ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_assoc, mul_conj_ofReal_norm_sq]
  have h2 : (∫ s in (-D)..z, I * (f : ℂ) * (ρ s : ℂ) * U s * starRingEnd ℂ (U s)) =
      I * (f : ℂ) * (∫ s in (-D)..z, (ρ s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    calc
      I * (f : ℂ) * (ρ s : ℂ) * U s * starRingEnd ℂ (U s)
          = I * (f : ℂ) * ((ρ s : ℂ) * (U s * starRingEnd ℂ (U s))) := by ring
      _ = I * (f : ℂ) * ((ρ s : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ)) := by
          rw [mul_conj_ofReal_norm_sq]
  rw [h1, h2, hbot, sub_zero] at hibp
  linear_combination -hibp

private theorem hasDerivAt_norm_sq_complex {U : ℝ → ℂ} {U' : ℂ} {z : ℝ}
    (hU : HasDerivAt U U' z) :
    HasDerivAt (fun s ↦ ‖U s‖ ^ 2) (2 * Complex.re (U' * starRingEnd ℂ (U z))) z := by
  have hre : HasDerivAt (fun s ↦ (U s).re) U'.re z :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hU
  have him : HasDerivAt (fun s ↦ (U s).im) U'.im z :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hU
  have hsum : HasDerivAt (fun s ↦ (U s).re ^ 2 + (U s).im ^ 2)
      (2 * (U z).re ^ (2 - 1) * U'.re + 2 * (U z).im ^ (2 - 1) * U'.im) z :=
    (hre.pow 2).add (him.pow 2)
  have heq : (fun s ↦ ‖U s‖ ^ 2) = (fun s ↦ (U s).re ^ 2 + (U s).im ^ 2) := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  convert hsum using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Derivative of the squared speed $z \mapsto |U(z)|^2$:
$\frac{\mathrm{d}}{\mathrm{d}z} |U(z)|^2 = 2 \mathrm{Re}\bigl(U'(z) \overline{U(z)}\bigr)$. -/
theorem ekman_radial_sq_deriv {U : ℝ → ℂ} {z : ℝ} (hU : HasDerivAt U (deriv U z) z) :
    HasDerivAt (fun s ↦ ‖U s‖ ^ 2) (2 * Complex.re (deriv U z * starRingEnd ℂ (U z))) z :=
  hasDerivAt_norm_sq_complex hU

/-- Derivative of the speed $z \mapsto |U(z)|$ at any point where $U(z) \neq 0$:
$\frac{\mathrm{d}}{\mathrm{d}z} |U(z)| =
\frac{\mathrm{Re}(U'(z) \overline{U(z)})}{|U(z)|}$. -/
theorem ekman_radial_deriv {U : ℝ → ℂ} {z : ℝ} (hU : HasDerivAt U (deriv U z) z)
    (hUz : U z ≠ 0) :
    HasDerivAt (fun s ↦ ‖U s‖) (Complex.re (deriv U z * starRingEnd ℂ (U z)) / ‖U z‖) z := by
  have hpos : 0 < ‖U z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hUz)
  have hsqrt := (hasDerivAt_norm_sq_complex hU).sqrt hpos.ne'
  have heq : (fun s ↦ Real.sqrt (‖U s‖ ^ 2)) = (fun s ↦ ‖U s‖) := by
    ext s
    exact Real.sqrt_sq (norm_nonneg (U s))
  rw [heq] at hsqrt
  convert hsqrt using 1
  rw [Real.sqrt_sq (norm_nonneg (U z))]
  field_simp [norm_ne_zero_iff.mpr hUz]

private theorem gronwall_zero_of_abs_deriv_le {H D C : ℝ} (hD : 0 < D) (hDH : D < H)
    {E E' : ℝ → ℝ} (hE_nonneg : ∀ z ∈ Icc (-H) 0, 0 ≤ E z)
    (hE_cont : ContinuousOn E (Icc (-H) 0))
    (hE_deriv : ∀ z ∈ Ioo (-H) 0, HasDerivAt E (E' z) z)
    (hE_bound : ∀ z ∈ Ioo (-H) 0, |E' z| ≤ C * E z)
    (hED : E (-D) = 0) :
    ∀ z ∈ Icc (-H) 0, E z = 0 := by
  have hright : ∀ z ∈ Icc (-D) 0, E z = 0 := by
    let g : ℝ → ℝ := fun s ↦ E s * Real.exp (-C * (s + D))
    have hg_cont : ContinuousOn g (Icc (-D) 0) :=
      (hE_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.add continuous_const))).continuousOn)
    have hg_deriv : ∀ s ∈ Ioo (-D) 0,
        HasDerivAt g ((E' s - C * E s) * Real.exp (-C * (s + D))) s := by
      intro s hs
      have hsH : s ∈ Ioo (-H) 0 := ⟨by linarith [hs.1], hs.2⟩
      have hexp : HasDerivAt (fun t ↦ Real.exp (-C * (t + D)))
          (Real.exp (-C * (s + D)) * (-C * 1)) s :=
        ((hasDerivAt_id s).add_const D).const_mul (-C) |>.exp
      convert (hE_deriv s hsH).mul hexp using 1
      ring
    have hg_anti : AntitoneOn g (Icc (-D) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-D) 0) hg_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hg_deriv s hs).deriv]
        have hsH : s ∈ Ioo (-H) 0 := ⟨by linarith [hs.1], hs.2⟩
        have hle : E' s ≤ C * E s := le_trans (le_abs_self _) (hE_bound s hsH)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le
    intro z hz
    have h1 : g z ≤ g (-D) := hg_anti ⟨le_rfl, by linarith⟩ hz hz.1
    have h2 : g (-D) = 0 := by simp [g, hED]
    have h3 : 0 ≤ g z :=
      mul_nonneg (hE_nonneg z ⟨by linarith [hz.1], hz.2⟩) (Real.exp_pos _).le
    have h4 : g z = 0 := le_antisymm (h1.trans_eq h2) h3
    exact (mul_eq_zero.mp h4).resolve_right (Real.exp_pos _).ne'
  have hleft : ∀ z ∈ Icc (-H) (-D), E z = 0 := by
    let g : ℝ → ℝ := fun s ↦ E s * Real.exp (C * (s + D))
    have hg_cont : ContinuousOn g (Icc (-H) (-D)) :=
      (hE_cont.mono (Icc_subset_Icc le_rfl (by linarith))).mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.add continuous_const))).continuousOn)
    have hg_deriv : ∀ s ∈ Ioo (-H) (-D),
        HasDerivAt g ((E' s + C * E s) * Real.exp (C * (s + D))) s := by
      intro s hs
      have hsH : s ∈ Ioo (-H) 0 := ⟨hs.1, by linarith [hs.2]⟩
      have hexp : HasDerivAt (fun t ↦ Real.exp (C * (t + D)))
          (Real.exp (C * (s + D)) * (C * 1)) s :=
        ((hasDerivAt_id s).add_const D).const_mul C |>.exp
      convert (hE_deriv s hsH).mul hexp using 1
      ring
    have hg_mono : MonotoneOn g (Icc (-H) (-D)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-H) (-D)) hg_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hg_deriv s hs).deriv]
        have hsH : s ∈ Ioo (-H) 0 := ⟨hs.1, by linarith [hs.2]⟩
        have hle : -(C * E s) ≤ E' s := neg_le_of_abs_le (hE_bound s hsH)
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
    intro z hz
    have h1 : g z ≤ g (-D) := hg_mono hz ⟨by linarith, le_rfl⟩ hz.2
    have h2 : g (-D) = 0 := by simp [g, hED]
    have h3 : 0 ≤ g z :=
      mul_nonneg (hE_nonneg z ⟨hz.1, by linarith [hz.2]⟩) (Real.exp_pos _).le
    have h4 : g z = 0 := le_antisymm (h1.trans_eq h2) h3
    exact (mul_eq_zero.mp h4).resolve_right (Real.exp_pos _).ne'
  intro z hz
  rcases le_total z (-D) with hle | hge
  · exact hleft z ⟨hz.1, hle⟩
  · exact hright z ⟨hge, hz.2⟩

private theorem ekman_unique_zero_at_neg_depth {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    (hUD : U (-D) = 0) :
    ∀ z ∈ Icc (-H) 0, U z = 0 ∧ (m z : ℂ) * deriv U z = 0 := by
  have hne_Icc : (Icc (-H) 0).Nonempty := ⟨0, ⟨by linarith, le_rfl⟩⟩
  obtain ⟨z_min, hz_min, hm_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hm_cont
  obtain ⟨z_max, hz_max, hρ_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hρ_cont
  have hm_min_pos : 0 < m z_min := hm_pos z_min hz_min
  have hρ_max_pos : 0 < ρ z_max := hρ_pos z_max hz_max
  let C : ℝ := 1 / m z_min + |f| * ρ z_max
  have hC_nonneg : 0 ≤ C := by positivity
  let W : ℝ → ℂ := fun z ↦ (m z : ℂ) * deriv U z
  let E : ℝ → ℝ := fun z ↦ ‖U z‖ ^ 2 + ‖W z‖ ^ 2
  let E' : ℝ → ℝ := fun z ↦
    2 * Complex.re (deriv U z * starRingEnd ℂ (U z)) +
    2 * Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))
  have hU_cont : ContinuousOn U (Icc (-H) 0) :=
    fun z hz ↦ (hU z hz).continuousAt.continuousWithinAt
  have hW_cont : ContinuousOn W (Icc (-H) 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hm_cont).mul hU'_cont
  have hE_cont : ContinuousOn E (Icc (-H) 0) :=
    (hU_cont.norm.pow 2).add (hW_cont.norm.pow 2)
  have hE_deriv : ∀ z ∈ Ioo (-H) 0, HasDerivAt E (E' z) z := by
    intro z hz
    have hz_Icc : z ∈ Icc (-H) 0 := Ioo_subset_Icc_self hz
    exact (hasDerivAt_norm_sq_complex (hU z hz_Icc)).add
      (hasDerivAt_norm_sq_complex (hbvp.1.2 z hz))
  have hE_bound : ∀ z ∈ Ioo (-H) 0, |E' z| ≤ C * E z := by
    intro z hz
    have hz_Icc : z ∈ Icc (-H) 0 := Ioo_subset_Icc_self hz
    have hmz : 0 < m z := hm_pos z hz_Icc
    have hW_eq : deriv U z = (1 / (m z : ℂ)) * W z := by
      simp only [W]
      have hm_ne : (m z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmz.ne'
      field_simp [hm_ne]
    have ht1 : |2 * Complex.re (deriv U z * starRingEnd ℂ (U z))| ≤
        (1 / m z) * E z := by
      have hre_le : |Complex.re (deriv U z * starRingEnd ℂ (U z))| ≤
          ‖deriv U z‖ * ‖U z‖ := by
        calc
          |Complex.re (deriv U z * starRingEnd ℂ (U z))|
              ≤ ‖deriv U z * starRingEnd ℂ (U z)‖ := Complex.abs_re_le_norm _
          _ = ‖deriv U z‖ * ‖U z‖ := by rw [norm_mul, Complex.norm_conj]
      have hU'_norm : ‖deriv U z‖ = (1 / m z) * ‖W z‖ := by
        rw [hW_eq, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hmz.le]
      have hamgm : 2 * (‖W z‖ * ‖U z‖) ≤ ‖U z‖ ^ 2 + ‖W z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖U z‖ - ‖W z‖)]
      calc
        |2 * Complex.re (deriv U z * starRingEnd ℂ (U z))|
            = 2 * |Complex.re (deriv U z * starRingEnd ℂ (U z))| := by
                rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (‖deriv U z‖ * ‖U z‖) := by gcongr
        _ = (1 / m z) * (2 * (‖W z‖ * ‖U z‖)) := by rw [hU'_norm]; ring
        _ ≤ (1 / m z) * (‖U z‖ ^ 2 + ‖W z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
    have ht2 : |2 * Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))| ≤
        (|f| * ρ z_max) * E z := by
      have hre_le : |Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))| ≤
          (|f| * ρ z_max) * (‖U z‖ * ‖W z‖) := by
        calc
          |Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))|
              ≤ ‖(I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z)‖ :=
                  Complex.abs_re_le_norm _
          _ = |f| * |ρ z| * (‖U z‖ * ‖W z‖) := by
                simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_conj]
                ring
          _ ≤ (|f| * ρ z_max) * (‖U z‖ * ‖W z‖) := by
                have hρ_abs : |ρ z| ≤ ρ z_max := by
                  rw [abs_of_pos (hρ_pos z hz_Icc)]
                  exact hρ_max hz_Icc
                gcongr
      have hamgm : 2 * (‖U z‖ * ‖W z‖) ≤ ‖U z‖ ^ 2 + ‖W z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖U z‖ - ‖W z‖)]
      calc
        |2 * Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))|
            = 2 * |Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))| := by
                rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * ((|f| * ρ z_max) * (‖U z‖ * ‖W z‖)) := by gcongr
        _ = (|f| * ρ z_max) * (2 * (‖U z‖ * ‖W z‖)) := by ring
        _ ≤ (|f| * ρ z_max) * (‖U z‖ ^ 2 + ‖W z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
    have hm_inv : 1 / m z ≤ 1 / m z_min :=
      one_div_le_one_div_of_le hm_min_pos (hm_min hz_Icc)
    have hE_nonneg : 0 ≤ E z := by positivity
    calc
      |E' z| ≤ |2 * Complex.re (deriv U z * starRingEnd ℂ (U z))| +
          |2 * Complex.re ((I * (f : ℂ) * (ρ z : ℂ) * U z) * starRingEnd ℂ (W z))| :=
            abs_add_le _ _
      _ ≤ (1 / m z) * E z + (|f| * ρ z_max) * E z := add_le_add ht1 ht2
      _ ≤ (1 / m z_min) * E z + (|f| * ρ z_max) * E z := by gcongr
      _ = C * E z := by simp only [C]; ring
  have hED : E (-D) = 0 := by
    simp [E, W, hUD, hbvp.2.2]
  have hE_zero := gronwall_zero_of_abs_deriv_le hD hDH
    (fun z _ ↦ by positivity) hE_cont hE_deriv hE_bound hED
  intro z hz
  have hEz : ‖U z‖ ^ 2 + ‖W z‖ ^ 2 = 0 := hE_zero z hz
  have hUz_sq : ‖U z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U z‖, sq_nonneg ‖W z‖]
  have hWz_sq : ‖W z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U z‖, sq_nonneg ‖W z‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hUz_sq), norm_eq_zero.mp (sq_eq_zero_iff.mp hWz_sq)⟩

/-- Nonvanishing of the complex velocity profile $U(z)$ everywhere on $[-H, 0]$ whenever the
surface wind stress $\boldsymbol{\tau} \neq 0$. -/
theorem ekman_ne_zero_of_wind_ne_zero {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (-H) 0) :
    U z₀ ≠ 0 := by
  intro hUz₀
  have hU_cont : ContinuousOn U (Icc (-H) 0) :=
    fun s hs ↦ (hU s hs).continuousAt.continuousWithinAt
  have hD_mem : -D ∈ Icc (-H) 0 := ⟨by linarith, by linarith⟩
  have henergy := ekman_energy_identity hD hDH hm_cont hρ_cont hbvp hU hU'_cont hz₀
  rw [hUz₀, map_zero, mul_zero] at henergy
  have hre := congr_arg Complex.re henergy
  simp only [zero_re, add_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at hre
  rw [re_integral_ofReal_mul_norm_sq, im_integral_ofReal_mul_norm_sq] at hre
  simp only [ofReal_im, neg_zero, zero_mul] at hre
  have hre0 : ∫ s in (-D)..z₀, m s * ‖deriv U s‖ ^ 2 = 0 := by linarith
  have hUD : U (-D) = 0 := by
    rcases lt_trichotomy (-D) z₀ with hlt | heq | hgt
    · have hderiv_zero : ∀ s ∈ Icc (-D) z₀, deriv U s = 0 := by
        intro s hs
        by_contra hne
        have hpos : 0 < ∫ t in (-D)..z₀, m t * ‖deriv U t‖ ^ 2 := by
          refine intervalIntegral.integral_pos hlt
            ((hm_cont.mono (Icc_subset_Icc hD_mem.1 hz₀.2)).mul
              ((hU'_cont.mono (Icc_subset_Icc hD_mem.1 hz₀.2)).norm.pow 2))
            (fun t ht ↦ mul_nonneg
              (hm_pos t (Icc_subset_Icc hD_mem.1 hz₀.2 (Ioc_subset_Icc_self ht))).le
              (sq_nonneg _))
            ⟨s, hs, mul_pos (hm_pos s (Icc_subset_Icc hD_mem.1 hz₀.2 hs))
              (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))⟩
        linarith
      have hint_U' : IntervalIntegrable (deriv U) volume (-D) z₀ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
        exact ((hU'_cont.mono (Icc_subset_Icc hD_mem.1 hz₀.2)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hftc : ∫ s in (-D)..z₀, deriv U s = U z₀ - U (-D) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
          (hU_cont.mono (Icc_subset_Icc hD_mem.1 hz₀.2))
          (fun s hs ↦ hU s (Icc_subset_Icc hD_mem.1 hz₀.2 (Ioo_subset_Icc_self hs)))
          hint_U'
      have hint0 : ∫ s in (-D)..z₀, deriv U s = 0 := by
        calc
          ∫ s in (-D)..z₀, deriv U s = ∫ _ in (-D)..z₀, (0 : ℂ) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le hlt.le] at hs; exact hderiv_zero s hs
          _ = 0 := intervalIntegral.integral_zero
      rw [hint0, hUz₀, zero_sub] at hftc
      exact neg_eq_zero.mp hftc.symm
    · rw [heq, hUz₀]
    · have hsym : ∫ s in z₀..(-D), m s * ‖deriv U s‖ ^ 2 = 0 := by
        rw [intervalIntegral.integral_symm, hre0, neg_zero]
      have hderiv_zero : ∀ s ∈ Icc z₀ (-D), deriv U s = 0 := by
        intro s hs
        by_contra hne
        have hpos : 0 < ∫ t in z₀..(-D), m t * ‖deriv U t‖ ^ 2 := by
          refine intervalIntegral.integral_pos hgt
            ((hm_cont.mono (Icc_subset_Icc hz₀.1 hD_mem.2)).mul
              ((hU'_cont.mono (Icc_subset_Icc hz₀.1 hD_mem.2)).norm.pow 2))
            (fun t ht ↦ mul_nonneg
              (hm_pos t (Icc_subset_Icc hz₀.1 hD_mem.2 (Ioc_subset_Icc_self ht))).le
              (sq_nonneg _))
            ⟨s, hs, mul_pos (hm_pos s (Icc_subset_Icc hz₀.1 hD_mem.2 hs))
              (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))⟩
        linarith
      have hint_U' : IntervalIntegrable (deriv U) volume z₀ (-D) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hgt.le]
        exact ((hU'_cont.mono (Icc_subset_Icc hz₀.1 hD_mem.2)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hftc : ∫ s in z₀..(-D), deriv U s = U (-D) - U z₀ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
          (hU_cont.mono (Icc_subset_Icc hz₀.1 hD_mem.2))
          (fun s hs ↦ hU s (Icc_subset_Icc hz₀.1 hD_mem.2 (Ioo_subset_Icc_self hs)))
          hint_U'
      have hint0 : ∫ s in z₀..(-D), deriv U s = 0 := by
        calc
          ∫ s in z₀..(-D), deriv U s = ∫ _ in z₀..(-D), (0 : ℂ) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le hgt.le] at hs; exact hderiv_zero s hs
          _ = 0 := intervalIntegral.integral_zero
      rw [hint0, hUz₀, sub_zero] at hftc
      exact hftc.symm
  have hzero := ekman_unique_zero_at_neg_depth hD hDH hm_pos hm_cont hρ_pos hρ_cont
    hbvp hU hU'_cont hUD
  have h0_mem : (0 : ℝ) ∈ Icc (-H) 0 := ⟨by linarith, le_rfl⟩
  have hmU'0 : (m 0 : ℂ) * deriv U 0 = 0 := (hzero 0 h0_mem).2
  exact hτ (hbvp.2.1.symm.trans hmU'0)

/-- Radial derivative identity (Section 2, Eq. (14), `manuscript.tex:222-224`):
for all $z \in [-H, 0]$,
$$m(z) \frac{\mathrm{d}}{\mathrm{d}z}|U(z)| \cdot |U(z)| =
\int_{-D}^z m(s) |U'(s)|^2\,\mathrm{d}s.$$ -/
theorem ekman_radial_deriv_identity {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    {z : ℝ} (hz : z ∈ Icc (-H) 0) :
    m z * deriv (fun s ↦ ‖U s‖) z * ‖U z‖ = ∫ s in (-D)..z, m s * ‖deriv U s‖ ^ 2 := by
  have hUz : U z ≠ 0 :=
    ekman_ne_zero_of_wind_ne_zero hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont hz
  have hnorm_ne : ‖U z‖ ≠ 0 := norm_ne_zero_iff.mpr hUz
  have hr' : deriv (fun s ↦ ‖U s‖) z = Complex.re (deriv U z * starRingEnd ℂ (U z)) / ‖U z‖ :=
    (ekman_radial_deriv (hU z hz) hUz).deriv
  have henergy := congr_arg Complex.re
    (ekman_energy_identity hD hDH hm_cont hρ_cont hbvp hU hU'_cont hz)
  rw [mul_assoc, mul_assoc] at henergy
  simp only [Complex.re_ofReal_mul, add_re, Complex.I_mul_re, Complex.im_ofReal_mul] at henergy
  rw [re_integral_ofReal_mul_norm_sq, im_integral_ofReal_mul_norm_sq] at henergy
  rw [hr']
  calc
    m z * (Complex.re (deriv U z * starRingEnd ℂ (U z)) / ‖U z‖) * ‖U z‖
        = m z * Complex.re (deriv U z * starRingEnd ℂ (U z)) := by field_simp [hnorm_ne]
    _ = ∫ s in (-D)..z, m s * ‖deriv U s‖ ^ 2 := by linarith

/-- Sign law for the radial speed derivative $r'(z) = \frac{\mathrm{d}}{\mathrm{d}z}|U(z)|$:
$r'(z) > 0$ for $z \in (-D, 0]$, $r'(-D) = 0$, and $r'(z) < 0$ for $z \in [-H, -D)$. -/
theorem ekman_radial_deriv_sign {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0)) :
    (∀ z ∈ Ioc (-D) 0, 0 < deriv (fun s ↦ ‖U s‖) z) ∧
    deriv (fun s ↦ ‖U s‖) (-D) = 0 ∧
    (∀ z ∈ Ico (-H) (-D), deriv (fun s ↦ ‖U s‖) z < 0) := by
  have hD_mem : -D ∈ Icc (-H) 0 := ⟨by linarith, by linarith⟩
  have hf : f ≠ 0 := by
    intro hf0
    have hle : -D ≤ (0 : ℝ) := by linarith
    have hmU'_cont : ContinuousOn (fun s ↦ (m s : ℂ) * deriv U s) (Icc (-D) 0) :=
      ((Complex.continuous_ofReal.comp_continuousOn hm_cont).mul hU'_cont).mono
        (Icc_subset_Icc hD_mem.1 le_rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hmU'_cont
      (fun s hs ↦ by
        have hs_Ioo : s ∈ Ioo (-H) 0 := ⟨by linarith [hs.1], hs.2⟩
        have hd := hbvp.1.2 s hs_Ioo
        simpa [hf0] using hd)
      (intervalIntegrable_const (c := (0 : ℂ)))
    rw [intervalIntegral.integral_zero, hbvp.2.1, hbvp.2.2, mul_zero, sub_zero] at hftc
    exact hτ hftc.symm
  have hne_all : ∀ z ∈ Icc (-H) 0, U z ≠ 0 := fun z hz ↦
    ekman_ne_zero_of_wind_ne_zero hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont hz
  have hex_nontriv : ∀ a b : ℝ, -H ≤ a → a < b → b ≤ 0 →
      ∃ c ∈ Icc a b, deriv U c ≠ 0 := by
    intro a b ha hab hb
    by_contra hall
    push Not at hall
    let c : ℝ := (a + b) / 2
    have hc_Ioo : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    have hc_IooH : c ∈ Ioo (-H) 0 := ⟨by linarith [hc_Ioo.1], by linarith [hc_Ioo.2]⟩
    have heq : EqOn (fun s ↦ (m s : ℂ) * deriv U s) (fun _ ↦ 0) (Ioo a b) := by
      intro s hs
      dsimp only
      rw [hall s (Ioo_subset_Icc_self hs), mul_zero]
    have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) (I * (f : ℂ) * (ρ c : ℂ) * U c) c :=
      (hbvp.1.2 c hc_IooH).congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hc_Ioo)).symm
    have hode := hd0.unique (hasDerivAt_const c (0 : ℂ))
    have hρc : (ρ c : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hρ_pos c (Ioo_subset_Icc_self hc_IooH)).ne'
    have hUc : U c ≠ 0 := hne_all c (Ioo_subset_Icc_self hc_IooH)
    have hf_c : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hf_c) hρc) hUc hode
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz_Icc : z ∈ Icc (-H) 0 := ⟨by linarith [hz.1], hz.2⟩
    obtain ⟨c, hc, hUc'⟩ := hex_nontriv (-D) z hD_mem.1 hz.1 hz.2
    have hpos_int : 0 < ∫ s in (-D)..z, m s * ‖deriv U s‖ ^ 2 := by
      refine intervalIntegral.integral_pos hz.1
        ((hm_cont.mono (Icc_subset_Icc hD_mem.1 hz.2)).mul
          ((hU'_cont.mono (Icc_subset_Icc hD_mem.1 hz.2)).norm.pow 2))
        (fun s hs ↦ mul_nonneg (hm_pos s (Icc_subset_Icc hD_mem.1 hz.2 (Ioc_subset_Icc_self hs))).le
          (sq_nonneg _))
        ⟨c, hc, mul_pos (hm_pos c (Icc_subset_Icc hD_mem.1 hz.2 hc))
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hUc'))⟩
    have hid := ekman_radial_deriv_identity hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hz_Icc
    have hprod_pos : 0 < m z * deriv (fun s ↦ ‖U s‖) z * ‖U z‖ := hid.symm ▸ hpos_int
    have hmz_pos : 0 < m z := hm_pos z hz_Icc
    have hUz_pos : 0 < ‖U z‖ := norm_pos_iff.mpr (hne_all z hz_Icc)
    nlinarith [mul_pos hmz_pos hUz_pos]
  · have hid := ekman_radial_deriv_identity hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hD_mem
    rw [intervalIntegral.integral_same] at hid
    have hmD_ne : m (-D) ≠ 0 := (hm_pos (-D) hD_mem).ne'
    have hUD_ne : ‖U (-D)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_all (-D) hD_mem)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right hUD_ne)).resolve_left hmD_ne
  · intro z hz
    have hz_Icc : z ∈ Icc (-H) 0 := ⟨hz.1, by linarith [hz.2]⟩
    obtain ⟨c, hc, hUc'⟩ := hex_nontriv z (-D) hz.1 hz.2 hD_mem.2
    have hpos_int : 0 < ∫ s in z..(-D), m s * ‖deriv U s‖ ^ 2 := by
      refine intervalIntegral.integral_pos hz.2
        ((hm_cont.mono (Icc_subset_Icc hz.1 hD_mem.2)).mul
          ((hU'_cont.mono (Icc_subset_Icc hz.1 hD_mem.2)).norm.pow 2))
        (fun s hs ↦ mul_nonneg (hm_pos s (Icc_subset_Icc hz.1 hD_mem.2 (Ioc_subset_Icc_self hs))).le
          (sq_nonneg _))
        ⟨c, hc, mul_pos (hm_pos c (Icc_subset_Icc hz.1 hD_mem.2 hc))
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hUc'))⟩
    have hid := ekman_radial_deriv_identity hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hz_Icc
    rw [intervalIntegral.integral_symm] at hid
    have hprod_neg : m z * deriv (fun s ↦ ‖U s‖) z * ‖U z‖ < 0 := by linarith
    have hmz_pos : 0 < m z := hm_pos z hz_Icc
    have hUz_pos : 0 < ‖U z‖ := norm_pos_iff.mpr (hne_all z hz_Icc)
    nlinarith [mul_pos hmz_pos hUz_pos]

/-- First half of Theorem 1 (Section 2, `manuscript.tex:207-209`): under a mid-depth stress-free
condition at $z = -D \in (-H, 0)$ with $\boldsymbol{\tau} \neq 0$, the speed $|U(z)|$ is
strictly increasing on $[-D, 0]$ (decreasing with depth until $z = -D$), strictly decreasing on
$[-H, -D]$ (increasing again with depth below $z = -D$), and attains its strict global minimum on
$[-H, 0]$ at $z = -D$. -/
theorem theorem_1_speed_profile {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0)) :
    StrictMonoOn (fun z ↦ ‖U z‖) (Icc (-D) 0) ∧
    StrictAntiOn (fun z ↦ ‖U z‖) (Icc (-H) (-D)) ∧
    (∀ z ∈ Icc (-H) 0, z ≠ -D → ‖U (-D)‖ < ‖U z‖) := by
  have hU_cont : ContinuousOn U (Icc (-H) 0) :=
    fun z hz ↦ (hU z hz).continuousAt.continuousWithinAt
  obtain ⟨hpos_right, _, hneg_left⟩ := ekman_radial_deriv_sign hD hDH hτ hm_pos hm_cont
    hρ_pos hρ_cont hbvp hU hU'_cont
  have hmono : StrictMonoOn (fun z ↦ ‖U z‖) (Icc (-D) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-D) 0)
      (hU_cont.norm.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_
    rw [interior_Icc]
    exact fun z hz ↦ hpos_right z (Ioo_subset_Ioc_self hz)
  have hanti : StrictAntiOn (fun z ↦ ‖U z‖) (Icc (-H) (-D)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-H) (-D))
      (hU_cont.norm.mono (Icc_subset_Icc le_rfl (by linarith))) ?_
    rw [interior_Icc]
    exact fun z hz ↦ hneg_left z (Ioo_subset_Ico_self hz)
  refine ⟨hmono, hanti, ?_⟩
  intro z hz hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hz.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, by linarith⟩ ⟨hgt.le, hz.2⟩ hgt

/-- Lifted continuous phase $\phi(z)$ normalized by $\phi(-D) = \arg(U(-D))$:
$$\phi(z) = \arg(U(-D)) +
\int_{-D}^z \frac{\mathrm{Im}(U'(s) \overline{U(s)})}{|U(s)|^2}\,\mathrm{d}s.$$ -/
@[expose] noncomputable def ekmanPhase (D : ℝ) (U : ℝ → ℂ) (z : ℝ) : ℝ :=
  Complex.arg (U (-D)) +
    ∫ s in (-D)..z, Complex.im (deriv U s * starRingEnd ℂ (U s)) / ‖U s‖ ^ 2

/-- Unfolding lemma for `ekmanPhase`. -/
theorem ekmanPhase_def (D : ℝ) (U : ℝ → ℂ) (z : ℝ) :
    ekmanPhase D U z = Complex.arg (U (-D)) +
      ∫ s in (-D)..z, Complex.im (deriv U s * starRingEnd ℂ (U s)) / ‖U s‖ ^ 2 :=
  rfl

/-- At the mid-depth stress-free level $z = -D$, `ekmanPhase D U (-D)` equals
`Complex.arg (U (-D))`. -/
@[simp]
theorem ekmanPhase_at_neg_depth (D : ℝ) (U : ℝ → ℂ) :
    ekmanPhase D U (-D) = Complex.arg (U (-D)) := by
  simp [ekmanPhase]

private noncomputable def phaseIntegrand (U : ℝ → ℂ) (s : ℝ) : ℝ :=
  Complex.im (deriv U s * starRingEnd ℂ (U s)) / ‖U s‖ ^ 2

private theorem phaseIntegrand_continuousOn {H : ℝ} {U : ℝ → ℂ}
    (hU_cont : ContinuousOn U (Icc (-H) 0))
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    (hne : ∀ z ∈ Icc (-H) 0, U z ≠ 0) :
    ContinuousOn (phaseIntegrand U) (Icc (-H) 0) := by
  have hnum : ContinuousOn (fun s ↦ Complex.im (deriv U s * starRingEnd ℂ (U s))) (Icc (-H) 0) :=
    Complex.imCLM.continuous.comp_continuousOn
      (hU'_cont.mul (Complex.conjCLE.continuous.comp_continuousOn hU_cont))
  have hden : ContinuousOn (fun s ↦ ‖U s‖ ^ 2) (Icc (-H) 0) := hU_cont.norm.pow 2
  exact hnum.div hden (fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s hs)))

private theorem ekmanPhase_continuousOn {H D : ℝ} (hD_mem : -D ∈ Icc (-H) 0) {U : ℝ → ℂ}
    (hq_cont : ContinuousOn (phaseIntegrand U) (Icc (-H) 0)) :
    ContinuousOn (ekmanPhase D U) (Icc (-H) 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ s ∈ Icc (-H) 0, ‖phaseIntegrand U s‖ ≤ M' :=
    fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  have hcont_int : ContinuousOn (fun z ↦ ∫ s in (-D)..z, phaseIntegrand U s) (Icc (-H) 0) := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    refine ⟨ε / (M' + 1), div_pos hε (by linarith), ?_⟩
    intro y hy hdist
    have hy_int : IntervalIntegrable (phaseIntegrand U) volume (-D) y :=
      (hq_cont.mono (uIcc_subset_Icc hD_mem hy)).intervalIntegrable
    have hz_int : IntervalIntegrable (phaseIntegrand U) volume (-D) z :=
      (hq_cont.mono (uIcc_subset_Icc hD_mem hz)).intervalIntegrable
    have hzy_int : IntervalIntegrable (phaseIntegrand U) volume z y :=
      (hq_cont.mono (uIcc_subset_Icc hz hy)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hz_int hzy_int
    rw [Real.dist_eq, ← hadj, add_sub_cancel_left]
    have hbound : ‖∫ s in z..y, phaseIntegrand U s‖ ≤ M' * |y - z| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro s hs
      exact hM' s (uIcc_subset_Icc hz hy (Ioc_subset_Icc_self hs))
    rw [Real.norm_eq_abs] at hbound
    rw [Real.dist_eq] at hdist
    calc
      |∫ s in z..y, phaseIntegrand U s| ≤ M' * |y - z| := hbound
      _ < (M' + 1) * (ε / (M' + 1)) := by
            have hlt : M' * |y - z| ≤ (M' + 1) * |y - z| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have hlt2 : (M' + 1) * |y - z| < (M' + 1) * (ε / (M' + 1)) :=
              mul_lt_mul_of_pos_left hdist (by linarith)
            linarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact continuousOn_const.add hcont_int

private theorem ekmanPhase_hasDerivAt_of_continuousAt {H D : ℝ} (hD_mem : -D ∈ Icc (-H) 0)
    {U : ℝ → ℂ} (hq_cont : ContinuousOn (phaseIntegrand U) (Icc (-H) 0))
    {z : ℝ} (hz : z ∈ Icc (-H) 0) (hq_at : ContinuousAt (phaseIntegrand U) z)
    (hq_sm : StronglyMeasurableAtFilter (phaseIntegrand U) (nhds z) volume) :
    HasDerivAt (ekmanPhase D U) (phaseIntegrand U z) z := by
  have hint : IntervalIntegrable (phaseIntegrand U) volume (-D) z :=
    (hq_cont.mono (uIcc_subset_Icc hD_mem hz)).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hint hq_sm hq_at
  exact hd.const_add (Complex.arg (U (-D)))

private theorem ekmanPhase_hasDerivWithinAt {H D : ℝ} (hD_mem : -D ∈ Icc (-H) 0)
    {U : ℝ → ℂ} (hq_cont : ContinuousOn (phaseIntegrand U) (Icc (-H) 0))
    {z : ℝ} (hz : z ∈ Icc (-H) 0) :
    HasDerivWithinAt (ekmanPhase D U) (phaseIntegrand U z) (Icc (-H) 0) z := by
  have : Fact (z ∈ Icc (-H) 0) := ⟨hz⟩
  have hint : IntervalIntegrable (phaseIntegrand U) volume (-D) z :=
    (hq_cont.mono (uIcc_subset_Icc hD_mem hz)).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter (phaseIntegrand U) (nhdsWithin z (Icc (-H) 0)) volume :=
    hq_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (-H) 0) hint hsm
    (hq_cont z hz)
  exact hd.const_add (Complex.arg (U (-D)))

private theorem ekman_phase_setup {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0)) :
    (-D ∈ Icc (-H) 0) ∧
    (∀ s ∈ Icc (-H) 0, U s ≠ 0) ∧
    ContinuousOn U (Icc (-H) 0) ∧
    ContinuousOn (phaseIntegrand U) (Icc (-H) 0) ∧
    ContinuousOn (ekmanPhase D U) (Icc (-H) 0) := by
  have hD_mem : -D ∈ Icc (-H) 0 := ⟨by linarith, by linarith⟩
  have hne : ∀ s ∈ Icc (-H) 0, U s ≠ 0 := fun s hs ↦
    ekman_ne_zero_of_wind_ne_zero hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont hs
  have hU_cont : ContinuousOn U (Icc (-H) 0) :=
    fun s hs ↦ (hU s hs).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (phaseIntegrand U) (Icc (-H) 0) :=
    phaseIntegrand_continuousOn hU_cont hU'_cont hne
  exact ⟨hD_mem, hne, hU_cont, hq_cont, ekmanPhase_continuousOn hD_mem hq_cont⟩

/-- Polar decomposition of $U(z)$ on $[-H, 0]$ in terms of the speed $|U(z)|$ and lifted
continuous phase `ekmanPhase D U z`:
$$U(z) = |U(z)| \mathrm{e}^{\mathrm{i} \phi(z)}.$$ -/
theorem ekman_polar_decomposition {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    {z : ℝ} (hz : z ∈ Icc (-H) 0) :
    U z = ((‖U z‖ : ℝ) : ℂ) * Complex.exp (I * ((ekmanPhase D U z : ℝ) : ℂ)) := by
  obtain ⟨hD_mem, hne, hU_cont, hq_cont, hφ_cont⟩ :=
    ekman_phase_setup hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont
  let Ψ : ℝ → ℂ := fun s ↦
    U s * Complex.exp (-I * ((ekmanPhase D U s : ℝ) : ℂ)) / ((‖U s‖ : ℝ) : ℂ)
  have hΨ_cont : ContinuousOn Ψ (Icc (-H) 0) := by
    have hnum : ContinuousOn (fun s ↦ U s * Complex.exp (-I * ((ekmanPhase D U s : ℝ) : ℂ)))
        (Icc (-H) 0) :=
      hU_cont.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)))
    have hden : ContinuousOn (fun s ↦ ((‖U s‖ : ℝ) : ℂ)) (Icc (-H) 0) :=
      Complex.continuous_ofReal.comp_continuousOn hU_cont.norm
    exact hnum.div hden (fun s hs ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne s hs)))
  have hΨ_deriv : ∀ s ∈ Ioo (-H) 0, HasDerivAt Ψ 0 s := by
    intro s hs
    have hs_Icc : s ∈ Icc (-H) 0 := Ioo_subset_Icc_self hs
    have hUs_ne : U s ≠ 0 := hne s hs_Icc
    have hrs_ne : ‖U s‖ ≠ 0 := norm_ne_zero_iff.mpr hUs_ne
    have hq_sm : StronglyMeasurableAtFilter (phaseIntegrand U) (nhds s) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun t ht ↦ hq_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) s hs
    have hφ_hd : HasDerivAt (ekmanPhase D U) (phaseIntegrand U s) s :=
      ekmanPhase_hasDerivAt_of_continuousAt hD_mem hq_cont hs_Icc
        (hq_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)) hq_sm
    have hexp_hd : HasDerivAt (fun t ↦ Complex.exp (-I * ((ekmanPhase D U t : ℝ) : ℂ)))
        (Complex.exp (-I * ((ekmanPhase D U s : ℝ) : ℂ)) *
          (-I * ((phaseIntegrand U s : ℝ) : ℂ))) s :=
      ((hφ_hd.ofReal_comp).const_mul (-I)).cexp
    have hnum_hd := (hU s hs_Icc).mul hexp_hd
    have hden_hd : HasDerivAt (fun t ↦ ((‖U t‖ : ℝ) : ℂ))
        (((Complex.re (deriv U s * starRingEnd ℂ (U s)) / ‖U s‖ : ℝ) : ℂ)) s :=
      (ekman_radial_deriv (hU s hs_Icc) hUs_ne).ofReal_comp
    have hden_ne : ((‖U s‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrs_ne
    have hquot := hnum_hd.div hden_hd hden_ne
    convert hquot using 1
    rw [eq_comm, div_eq_zero_iff]
    left
    have hconj_ne : starRingEnd ℂ (U s) ≠ 0 := (map_ne_zero _).mpr hUs_ne
    apply mul_right_cancel₀ hconj_ne
    rw [zero_mul]
    have hU_conj : U s * starRingEnd ℂ (U s) = ((‖U s‖ ^ 2 : ℝ) : ℂ) :=
      mul_conj_ofReal_norm_sq (U s)
    have hr_cast : ((Complex.re (deriv U s * starRingEnd ℂ (U s)) / ‖U s‖ : ℝ) : ℂ) *
        ((‖U s‖ : ℝ) : ℂ) = ((Complex.re (deriv U s * starRingEnd ℂ (U s)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hrs_ne]
    have hφ_cast : ((phaseIntegrand U s : ℝ) : ℂ) * ((‖U s‖ ^ 2 : ℝ) : ℂ) =
        ((Complex.im (deriv U s * starRingEnd ℂ (U s)) : ℝ) : ℂ) := by
      simp only [phaseIntegrand]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hrs_ne)]
    calc
      ((deriv U s * Complex.exp (-I * ↑(ekmanPhase D U s)) +
            U s * (Complex.exp (-I * ↑(ekmanPhase D U s)) * (-I * ↑(phaseIntegrand U s)))) *
          ↑‖U s‖ -
        U s * Complex.exp (-I * ↑(ekmanPhase D U s)) *
          ↑((deriv U s * (starRingEnd ℂ) (U s)).re / ‖U s‖)) * (starRingEnd ℂ) (U s)
          = Complex.exp (-I * ↑(ekmanPhase D U s)) *
              ((deriv U s * (starRingEnd ℂ) (U s)) * ↑‖U s‖ -
                I * ((U s * (starRingEnd ℂ) (U s)) * ↑(phaseIntegrand U s)) * ↑‖U s‖ -
                (U s * (starRingEnd ℂ) (U s)) *
                  ↑((deriv U s * (starRingEnd ℂ) (U s)).re / ‖U s‖)) := by ring
      _ = Complex.exp (-I * ↑(ekmanPhase D U s)) *
            ((deriv U s * (starRingEnd ℂ) (U s)) * ↑‖U s‖ -
              I * (↑(phaseIntegrand U s) * ↑(‖U s‖ ^ 2)) * ↑‖U s‖ -
              (↑((deriv U s * (starRingEnd ℂ) (U s)).re / ‖U s‖) * ↑‖U s‖) * ↑‖U s‖) := by
            rw [hU_conj]
            push_cast
            ring
      _ = Complex.exp (-I * ↑(ekmanPhase D U s)) * ↑‖U s‖ *
            (deriv U s * (starRingEnd ℂ) (U s) -
              (↑(deriv U s * (starRingEnd ℂ) (U s)).re +
                ↑(deriv U s * (starRingEnd ℂ) (U s)).im * I)) := by
            rw [hφ_cast, hr_cast]
            ring
      _ = 0 := by
            rw [Complex.re_add_im, sub_self, mul_zero]
  have hΨ_eq : Ψ z = Ψ (-D) := by
    rcases le_total (-D) z with hle | hge
    · have hsub : Icc (-D) z ⊆ Icc (-H) 0 := Icc_subset_Icc hD_mem.1 hz.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        (hΨ_cont.mono hsub)
        (fun s hs ↦ hΨ_deriv s (Ioo_subset_Ioo (by linarith) hz.2 hs))
        (intervalIntegrable_const (c := (0 : ℂ)))
      rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hftc
      exact hftc
    · have hsub : Icc z (-D) ⊆ Icc (-H) 0 := Icc_subset_Icc hz.1 hD_mem.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hge
        (hΨ_cont.mono hsub)
        (fun s hs ↦ hΨ_deriv s (Ioo_subset_Ioo hz.1 (by linarith) hs))
        (intervalIntegrable_const (c := (0 : ℂ)))
      rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hftc
      exact hftc.symm
  have hΨ_D : Ψ (-D) = 1 := by
    simp only [Ψ, ekmanPhase_at_neg_depth]
    have harg := Complex.norm_mul_exp_arg_mul_I (U (-D))
    have hrD_ne : ((‖U (-D)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne (-D) hD_mem))
    rw [div_eq_one_iff_eq hrD_ne]
    calc
      U (-D) * Complex.exp (-I * ↑(Complex.arg (U (-D))))
          = ((‖U (-D)‖ : ℝ) : ℂ) * Complex.exp (↑(Complex.arg (U (-D))) * I) *
              Complex.exp (-I * ↑(Complex.arg (U (-D)))) := by rw [harg]
      _ = ((‖U (-D)‖ : ℝ) : ℂ) *
            Complex.exp (↑(Complex.arg (U (-D))) * I + -I * ↑(Complex.arg (U (-D)))) := by
            rw [mul_assoc, ← Complex.exp_add]
      _ = ((‖U (-D)‖ : ℝ) : ℂ) := by
            have hzero : (↑(Complex.arg (U (-D))) : ℂ) * I +
                -I * ↑(Complex.arg (U (-D))) = 0 := by ring
            rw [hzero, Complex.exp_zero, mul_one]
  rw [hΨ_D] at hΨ_eq
  have hrz_ne : ((‖U z‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne z hz))
  have hmul := div_eq_one_iff_eq hrz_ne |>.mp hΨ_eq
  calc
    U z = U z * (Complex.exp (-I * ↑(ekmanPhase D U z)) *
          Complex.exp (I * ↑(ekmanPhase D U z))) := by
          rw [← Complex.exp_add]
          have hzero : -I * (↑(ekmanPhase D U z) : ℂ) + I * ↑(ekmanPhase D U z) = 0 := by ring
          rw [hzero, Complex.exp_zero, mul_one]
    _ = (U z * Complex.exp (-I * ↑(ekmanPhase D U z))) *
          Complex.exp (I * ↑(ekmanPhase D U z)) := by ring
    _ = ((‖U z‖ : ℝ) : ℂ) * Complex.exp (I * ↑(ekmanPhase D U z)) := by rw [hmul]

/-- Phase derivative identity (Section 2, Eq. (15), `manuscript.tex:226-228`):
for all $z \in [-H, 0]$,
$$m(z) \phi'(z) |U(z)|^2 = f \int_{-D}^z \rho(s) |U(s)|^2\,\mathrm{d}s.$$ -/
theorem ekman_phase_deriv_identity {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    {z : ℝ} (hz : z ∈ Icc (-H) 0) :
    m z * derivWithin (ekmanPhase D U) (Icc (-H) 0) z * ‖U z‖ ^ 2 =
      f * ∫ s in (-D)..z, ρ s * ‖U s‖ ^ 2 := by
  obtain ⟨hD_mem, hne, _, hq_cont, _⟩ :=
    ekman_phase_setup hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont
  have huniq : UniqueDiffWithinAt ℝ (Icc (-H) 0) z :=
    uniqueDiffOn_Icc (by linarith : -H < 0) z hz
  have hφ' : derivWithin (ekmanPhase D U) (Icc (-H) 0) z =
      Complex.im (deriv U z * starRingEnd ℂ (U z)) / ‖U z‖ ^ 2 :=
    (ekmanPhase_hasDerivWithinAt hD_mem hq_cont hz).derivWithin huniq
  have henergy := congr_arg Complex.im
    (ekman_energy_identity hD hDH hm_cont hρ_cont hbvp hU hU'_cont hz)
  rw [mul_assoc, mul_assoc] at henergy
  simp only [Complex.im_ofReal_mul, add_im, Complex.I_mul_im, Complex.re_ofReal_mul] at henergy
  rw [re_integral_ofReal_mul_norm_sq, im_integral_ofReal_mul_norm_sq] at henergy
  have hnorm_sq_ne : ‖U z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne z hz))
  rw [hφ']
  calc
    m z * (Complex.im (deriv U z * starRingEnd ℂ (U z)) / ‖U z‖ ^ 2) * ‖U z‖ ^ 2
        = m z * (Complex.im (deriv U z * starRingEnd ℂ (U z)) / ‖U z‖ ^ 2 * ‖U z‖ ^ 2) := by ring
    _ = m z * Complex.im (deriv U z * starRingEnd ℂ (U z)) := by
          rw [div_mul_cancel₀ _ hnorm_sq_ne]
    _ = f * ∫ s in (-D)..z, ρ s * ‖U s‖ ^ 2 := by linarith

/-- Phase rotation sign law (Section 2, Eq. (17), `manuscript.tex:239-246`):
$\mathrm{sign}(f) \phi'(z) > 0$ for $z \in (-D, 0]$, $\mathrm{sign}(f) \phi'(-D) = 0$,
and $\mathrm{sign}(f) \phi'(z) < 0$ for $z \in [-H, -D)$. -/
theorem ekman_phase_deriv_sign {H D f : ℝ} (hD : 0 < D) (hDH : D < H) (hf : f ≠ 0)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0)) :
    (∀ z ∈ Ioc (-D) 0, 0 < Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) ∧
    Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) (-D) = 0 ∧
    (∀ z ∈ Ico (-H) (-D), Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z < 0) := by
  obtain ⟨hD_mem, hne, hU_cont, _, _⟩ :=
    ekman_phase_setup hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont
  have hsign_f : 0 < Real.sign f * f := by
    rcases lt_or_gt_of_ne hf with hneg | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · rw [Real.sign_of_pos hpos]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz_Icc : z ∈ Icc (-H) 0 := ⟨by linarith [hz.1], hz.2⟩
    have hid := ekman_phase_deriv_identity hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hz_Icc
    have hint_pos : 0 < ∫ s in (-D)..z, ρ s * ‖U s‖ ^ 2 := by
      refine intervalIntegral.integral_pos hz.1
        ((hρ_cont.mono (Icc_subset_Icc hD_mem.1 hz.2)).mul
          ((hU_cont.mono (Icc_subset_Icc hD_mem.1 hz.2)).norm.pow 2))
        (fun s hs ↦ mul_nonneg (hρ_pos s (Icc_subset_Icc hD_mem.1 hz.2 (Ioc_subset_Icc_self hs))).le
          (sq_nonneg _))
        ⟨z, ⟨hz.1.le, le_rfl⟩, mul_pos (hρ_pos z hz_Icc)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne z hz_Icc)))⟩
    have hprod : m z * (Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) * ‖U z‖ ^ 2 =
        (Real.sign f * f) * ∫ s in (-D)..z, ρ s * ‖U s‖ ^ 2 := by
      calc
        m z * (Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) * ‖U z‖ ^ 2
            = Real.sign f *
                (m z * derivWithin (ekmanPhase D U) (Icc (-H) 0) z * ‖U z‖ ^ 2) := by ring
        _ = Real.sign f * (f * ∫ s in (-D)..z, ρ s * ‖U s‖ ^ 2) := by rw [hid]
        _ = (Real.sign f * f) * ∫ s in (-D)..z, ρ s * ‖U s‖ ^ 2 := by ring
    have hpos_lhs :
        0 < m z * (Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) * ‖U z‖ ^ 2 :=
      hprod.symm ▸ mul_pos hsign_f hint_pos
    have hmz : 0 < m z := hm_pos z hz_Icc
    have hUz_sq : 0 < ‖U z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne z hz_Icc))
    nlinarith [mul_pos hmz hUz_sq]
  · have hid := ekman_phase_deriv_identity hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hD_mem
    rw [intervalIntegral.integral_same, mul_zero] at hid
    have hmD : m (-D) ≠ 0 := (hm_pos (-D) hD_mem).ne'
    have hUD_sq : ‖U (-D)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne (-D) hD_mem))
    have hφD : derivWithin (ekmanPhase D U) (Icc (-H) 0) (-D) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right hUD_sq)).resolve_left hmD
    rw [hφD, mul_zero]
  · intro z hz
    have hz_Icc : z ∈ Icc (-H) 0 := ⟨hz.1, by linarith [hz.2]⟩
    have hid := ekman_phase_deriv_identity hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hz_Icc
    have hint_pos : 0 < ∫ s in z..(-D), ρ s * ‖U s‖ ^ 2 := by
      refine intervalIntegral.integral_pos hz.2
        ((hρ_cont.mono (Icc_subset_Icc hz.1 hD_mem.2)).mul
          ((hU_cont.mono (Icc_subset_Icc hz.1 hD_mem.2)).norm.pow 2))
        (fun s hs ↦ mul_nonneg (hρ_pos s (Icc_subset_Icc hz.1 hD_mem.2 (Ioc_subset_Icc_self hs))).le
          (sq_nonneg _))
        ⟨z, ⟨le_rfl, hz.2.le⟩, mul_pos (hρ_pos z hz_Icc)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne z hz_Icc)))⟩
    rw [intervalIntegral.integral_symm] at hid
    have hprod : m z * (Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) * ‖U z‖ ^ 2 =
        -((Real.sign f * f) * ∫ s in z..(-D), ρ s * ‖U s‖ ^ 2) := by
      calc
        m z * (Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) * ‖U z‖ ^ 2
            = Real.sign f *
                (m z * derivWithin (ekmanPhase D U) (Icc (-H) 0) z * ‖U z‖ ^ 2) := by ring
        _ = Real.sign f * (f * -∫ s in z..(-D), ρ s * ‖U s‖ ^ 2) := by rw [hid]
        _ = -((Real.sign f * f) * ∫ s in z..(-D), ρ s * ‖U s‖ ^ 2) := by ring
    have hneg_lhs :
        m z * (Real.sign f * derivWithin (ekmanPhase D U) (Icc (-H) 0) z) * ‖U z‖ ^ 2 < 0 := by
      have hpos := mul_pos hsign_f hint_pos
      linarith
    have hmz : 0 < m z := hm_pos z hz_Icc
    have hUz_sq : 0 < ‖U z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne z hz_Icc))
    nlinarith [mul_pos hmz hUz_sq]

/-- Continuous clockwise deflection angle $\theta(z)$ of the horizontal velocity $U(z)$ relative to
the surface wind stress $\boldsymbol{\tau}$:
$$\theta(z) = \phi(0) + \arccos\!\left(\frac{\mathrm{Re}(\boldsymbol{\tau} \overline{U(0)})}
{|\boldsymbol{\tau}|\,|U(0)|}\right) - \phi(z).$$ -/
@[expose] noncomputable def ekmanDeflectionAngle
    (D : ℝ) (τ : ℂ) (U : ℝ → ℂ) (z : ℝ) : ℝ :=
  ekmanPhase D U 0 +
    Real.arccos (Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖)) -
    ekmanPhase D U z

/-- Unfolding lemma for `ekmanDeflectionAngle`. -/
theorem ekmanDeflectionAngle_def (D : ℝ) (τ : ℂ) (U : ℝ → ℂ) (z : ℝ) :
    ekmanDeflectionAngle D τ U z = ekmanPhase D U 0 +
      Real.arccos (Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖)) -
      ekmanPhase D U z :=
  rfl

/-- At the flat surface $z = 0$, the deflection angle equals the surface angle between
$\boldsymbol{\tau}$ and $U(0)$. -/
@[simp]
theorem ekmanDeflectionAngle_zero (D : ℝ) (τ : ℂ) (U : ℝ → ℂ) :
    ekmanDeflectionAngle D τ U 0 =
      Real.arccos (Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖)) := by
  simp [ekmanDeflectionAngle]

/-- Second half of Theorem 1 (Section 2, `manuscript.tex:207-209`): in the northern hemisphere
($f > 0$), the clockwise deflection angle between $\boldsymbol{\tau}$ and $U(z)$ increases with
depth until $z = -D$ (`StrictAntiOn` in $z$ on $[-D, 0]$), reaches its strict global maximum on
$[-H, 0]$ at $z = -D$, and decreases with depth below $z = -D$ (`StrictMonoOn` in $z$ on
$[-H, -D]$). -/
theorem theorem_1_angle_profile_northern_hemisphere {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    (hf : 0 < f)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0)) :
    StrictAntiOn (ekmanDeflectionAngle D τ U) (Icc (-D) 0) ∧
    StrictMonoOn (ekmanDeflectionAngle D τ U) (Icc (-H) (-D)) ∧
    (∀ z ∈ Icc (-H) 0, z ≠ -D →
      ekmanDeflectionAngle D τ U z < ekmanDeflectionAngle D τ U (-D)) := by
  obtain ⟨_, _, _, _, hφ_cont⟩ :=
    ekman_phase_setup hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont
  obtain ⟨hpos_right, _, hneg_left⟩ := ekman_phase_deriv_sign hD hDH hf.ne' hτ hm_pos hm_cont
    hρ_pos hρ_cont hbvp hU hU'_cont
  have hsign1 : Real.sign f = 1 := Real.sign_of_pos hf
  have hφ_mono : StrictMonoOn (ekmanPhase D U) (Icc (-D) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-D) 0)
      (hφ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_
    rw [interior_Icc]
    intro z hz
    have hz_Ioo : z ∈ Ioo (-H) 0 := ⟨by linarith [hz.1], hz.2⟩
    have h := hpos_right z (Ioo_subset_Ioc_self hz)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz_Ioo.1 hz_Ioo.2)] at h
    rwa [hsign1, one_mul] at h
  have hφ_anti : StrictAntiOn (ekmanPhase D U) (Icc (-H) (-D)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-H) (-D))
      (hφ_cont.mono (Icc_subset_Icc le_rfl (by linarith))) ?_
    rw [interior_Icc]
    intro z hz
    have hz_Ioo : z ∈ Ioo (-H) 0 := ⟨hz.1, by linarith [hz.2]⟩
    have h := hneg_left z (Ioo_subset_Ico_self hz)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz_Ioo.1 hz_Ioo.2)] at h
    rwa [hsign1, one_mul] at h
  have hθ_anti : StrictAntiOn (ekmanDeflectionAngle D τ U) (Icc (-D) 0) := by
    intro a ha b hb hab
    simp only [ekmanDeflectionAngle_def]
    linarith [hφ_mono ha hb hab]
  have hθ_mono : StrictMonoOn (ekmanDeflectionAngle D τ U) (Icc (-H) (-D)) := by
    intro a ha b hb hab
    simp only [ekmanDeflectionAngle_def]
    linarith [hφ_anti ha hb hab]
  refine ⟨hθ_anti, hθ_mono, ?_⟩
  intro z hz hne_D
  rcases lt_or_gt_of_ne hne_D with hlt | hgt
  · exact hθ_mono ⟨hz.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hθ_anti ⟨le_rfl, by linarith⟩ ⟨hgt.le, hz.2⟩ hgt

/-- Unoriented angle profile: when the surface velocity is deflected clockwise from
$\boldsymbol{\tau}$ ($0 \le \mathrm{Im}(\boldsymbol{\tau} \overline{U(0)})$) and the total
deflection stays within $[0, \pi]$ ($0 \le \theta(-H)$ and $\theta(-D) \le \pi$), the unoriented
angle $\arccos\!\left(\frac{\mathrm{Re}(\boldsymbol{\tau} \overline{U(z)})}
{|\boldsymbol{\tau}|\,|U(z)|}\right)$ agrees identically with `ekmanDeflectionAngle D τ U z`
on $[-H, 0]$ and shares the same monotonicity and strict maximum at $z = -D$. -/
theorem theorem_1_unoriented_angle_profile {H D f : ℝ} (hD : 0 < D) (hDH : D < H)
    (hf : 0 < f)
    {m ρ : ℝ → ℝ} {τ : ℂ} {U : ℝ → ℂ}
    (hτ : τ ≠ 0)
    (hm_pos : ∀ z ∈ Icc (-H) 0, 0 < m z)
    (hm_cont : ContinuousOn m (Icc (-H) 0))
    (hρ_pos : ∀ z ∈ Icc (-H) 0, 0 < ρ z)
    (hρ_cont : ContinuousOn ρ (Icc (-H) 0))
    (hbvp : SatisfiesMidDepthStressFreeBVP H D f m ρ τ U)
    (hU : ∀ z ∈ Icc (-H) 0, HasDerivAt U (deriv U z) z)
    (hU'_cont : ContinuousOn (deriv U) (Icc (-H) 0))
    (him0 : 0 ≤ Complex.im (τ * starRingEnd ℂ (U 0)))
    (hlow : 0 ≤ ekmanDeflectionAngle D τ U (-H))
    (hhigh : ekmanDeflectionAngle D τ U (-D) ≤ Real.pi) :
    (∀ z ∈ Icc (-H) 0,
      Real.arccos (Complex.re (τ * starRingEnd ℂ (U z)) / (‖τ‖ * ‖U z‖)) =
        ekmanDeflectionAngle D τ U z) ∧
    StrictAntiOn (fun z ↦ Real.arccos (Complex.re (τ * starRingEnd ℂ (U z)) / (‖τ‖ * ‖U z‖)))
      (Icc (-D) 0) ∧
    StrictMonoOn (fun z ↦ Real.arccos (Complex.re (τ * starRingEnd ℂ (U z)) / (‖τ‖ * ‖U z‖)))
      (Icc (-H) (-D)) ∧
    (∀ z ∈ Icc (-H) 0, z ≠ -D →
      Real.arccos (Complex.re (τ * starRingEnd ℂ (U (-D))) / (‖τ‖ * ‖U (-D)‖)) >
        Real.arccos (Complex.re (τ * starRingEnd ℂ (U z)) / (‖τ‖ * ‖U z‖))) := by
  obtain ⟨hD_mem, hne, _, _, _⟩ :=
    ekman_phase_setup hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont
  have h0_mem : (0 : ℝ) ∈ Icc (-H) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨hθ_anti, hθ_mono, hθ_max⟩ := theorem_1_angle_profile_northern_hemisphere
    hD hDH hf hτ hm_pos hm_cont hρ_pos hρ_cont hbvp hU hU'_cont
  let θ₀ : ℝ := Real.arccos (Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖))
  have hden0_pos : 0 < ‖τ‖ * ‖U 0‖ :=
    mul_pos (norm_pos_iff.mpr hτ) (norm_pos_iff.mpr (hne 0 h0_mem))
  have hcos0_bounds : -1 ≤ Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖) ∧
      Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖) ≤ 1 := by
    have habs : |Complex.re (τ * starRingEnd ℂ (U 0))| ≤ ‖τ‖ * ‖U 0‖ := by
      calc
        |Complex.re (τ * starRingEnd ℂ (U 0))|
            ≤ ‖τ * starRingEnd ℂ (U 0)‖ := Complex.abs_re_le_norm _
        _ = ‖τ‖ * ‖U 0‖ := by rw [norm_mul, Complex.norm_conj]
    rw [abs_le] at habs
    exact ⟨(le_div_iff₀ hden0_pos).mpr (by linarith [habs.1]),
      (div_le_iff₀ hden0_pos).mpr (by linarith [habs.2])⟩
  have hcos_θ₀ : Real.cos θ₀ = Complex.re (τ * starRingEnd ℂ (U 0)) / (‖τ‖ * ‖U 0‖) :=
    Real.cos_arccos hcos0_bounds.1 hcos0_bounds.2
  have hsin_θ₀_nonneg : 0 ≤ Real.sin θ₀ :=
    Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  let w₀ : ℂ := (τ * starRingEnd ℂ (U 0)) / ((‖τ‖ * ‖U 0‖ : ℝ) : ℂ)
  have hw₀_re : w₀.re = Real.cos θ₀ := by
    simp only [w₀]
    rw [Complex.div_ofReal_re, hcos_θ₀]
  have hw₀_im_nonneg : 0 ≤ w₀.im := by
    simp only [w₀]
    rw [Complex.div_ofReal_im]
    exact div_nonneg him0 hden0_pos.le
  have hw₀_norm_sq : w₀.re ^ 2 + w₀.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp only [w₀, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖τ‖ * ‖U 0‖ / (‖τ‖ * ‖U 0‖) = 1 := div_self hden0_pos.ne'
    rw [h1, one_pow]
  have hw₀_im : w₀.im = Real.sin θ₀ := by
    have hsq : w₀.im ^ 2 = Real.sin θ₀ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ₀
      rw [hw₀_re] at hw₀_norm_sq
      linarith
    have hprod0 : (w₀.im - Real.sin θ₀) * (w₀.im + Real.sin θ₀) = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · linarith
  have hw₀_exp : w₀ = Complex.exp (I * (θ₀ : ℂ)) := by
    apply Complex.ext
    · rw [hw₀_re, mul_comm I, Complex.exp_ofReal_mul_I_re]
    · rw [hw₀_im, mul_comm I, Complex.exp_ofReal_mul_I_im]
  have hpolar0 := ekman_polar_decomposition hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
    hbvp hU hU'_cont h0_mem
  have heq_angle : ∀ z ∈ Icc (-H) 0,
      Real.arccos (Complex.re (τ * starRingEnd ℂ (U z)) / (‖τ‖ * ‖U z‖)) =
        ekmanDeflectionAngle D τ U z := by
    intro z hz
    have hpolarz := ekman_polar_decomposition hD hDH hτ hm_pos hm_cont hρ_pos hρ_cont
      hbvp hU hU'_cont hz
    have hdenz_ne : ((‖τ‖ * ‖U z‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mpr hτ)
        (norm_ne_zero_iff.mpr (hne z hz)))
    have hrot_U : (U 0 * starRingEnd ℂ (U z)) / (((‖U 0‖ * ‖U z‖ : ℝ) : ℂ)) =
        Complex.exp (I * (((ekmanPhase D U 0 - ekmanPhase D U z : ℝ) : ℂ))) := by
      have hconjz : starRingEnd ℂ (U z) =
          ((‖U z‖ : ℝ) : ℂ) * Complex.exp (-I * ((ekmanPhase D U z : ℝ) : ℂ)) := by
        conv_lhs => rw [hpolarz]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
      have hden0z_ne : ((‖U 0‖ * ‖U z‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mpr (hne 0 h0_mem))
          (norm_ne_zero_iff.mpr (hne z hz)))
      rw [div_eq_iff hden0z_ne]
      conv_lhs => rw [hpolar0, hconjz]
      calc
        ((‖U 0‖ : ℝ) : ℂ) * Complex.exp (I * ↑(ekmanPhase D U 0)) *
            (((‖U z‖ : ℝ) : ℂ) * Complex.exp (-I * ↑(ekmanPhase D U z)))
            = ((‖U 0‖ : ℝ) : ℂ) * ((‖U z‖ : ℝ) : ℂ) *
                (Complex.exp (I * ↑(ekmanPhase D U 0)) *
                  Complex.exp (-I * ↑(ekmanPhase D U z))) := by ring
        _ = ((‖U 0‖ * ‖U z‖ : ℝ) : ℂ) *
              Complex.exp (I * ↑(ekmanPhase D U 0) + -I * ↑(ekmanPhase D U z)) := by
              rw [← Complex.ofReal_mul, ← Complex.exp_add]
        _ = Complex.exp (I * ↑(ekmanPhase D U 0 - ekmanPhase D U z)) *
              ((‖U 0‖ * ‖U z‖ : ℝ) : ℂ) := by
              have harg : I * (↑(ekmanPhase D U 0) : ℂ) + -I * ↑(ekmanPhase D U z) =
                  I * ↑(ekmanPhase D U 0 - ekmanPhase D U z) := by
                push_cast; ring
              rw [harg, mul_comm]
    have hwz : (τ * starRingEnd ℂ (U z)) / ((‖τ‖ * ‖U z‖ : ℝ) : ℂ) =
        Complex.exp (I * ((ekmanDeflectionAngle D τ U z : ℝ) : ℂ)) := by
      have hprod : w₀ * ((U 0 * starRingEnd ℂ (U z)) / (((‖U 0‖ * ‖U z‖ : ℝ) : ℂ))) =
          (τ * starRingEnd ℂ (U z)) / ((‖τ‖ * ‖U z‖ : ℝ) : ℂ) := by
        simp only [w₀]
        have hU0_sq : starRingEnd ℂ (U 0) * U 0 = ((‖U 0‖ : ℝ) : ℂ) ^ 2 := by
          rw [mul_comm, mul_conj_ofReal_norm_sq]
          push_cast; rfl
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hden0_pos.ne')
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mpr (hne 0 h0_mem))
            (norm_ne_zero_iff.mpr (hne z hz))))) hdenz_ne]
        calc
          τ * starRingEnd ℂ (U 0) * (U 0 * starRingEnd ℂ (U z)) * ↑(‖τ‖ * ‖U z‖)
              = τ * (starRingEnd ℂ (U 0) * U 0) * starRingEnd ℂ (U z) * ↑(‖τ‖ * ‖U z‖) := by ring
          _ = τ * (((‖U 0‖ : ℝ) : ℂ) ^ 2) * starRingEnd ℂ (U z) * ↑(‖τ‖ * ‖U z‖) := by
                rw [hU0_sq]
          _ = τ * starRingEnd ℂ (U z) * (↑(‖τ‖ * ‖U 0‖) * ↑(‖U 0‖ * ‖U z‖)) := by
                push_cast; ring
      rw [← hprod, hw₀_exp, hrot_U, ← Complex.exp_add]
      congr 1
      simp only [ekmanDeflectionAngle_def, θ₀]
      push_cast
      ring
    have hre_z : Complex.re (τ * starRingEnd ℂ (U z)) / (‖τ‖ * ‖U z‖) =
        Real.cos (ekmanDeflectionAngle D τ U z) := by
      have h1 := congr_arg Complex.re hwz
      rw [Complex.div_ofReal_re, mul_comm I, Complex.exp_ofReal_mul_I_re] at h1
      exact h1
    have hθ_nonneg : 0 ≤ ekmanDeflectionAngle D τ U z := by
      rcases le_total z (-D) with hle | hge
      · exact hlow.trans (hθ_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hz.1, hle⟩ hz.1)
      · have h0_nonneg : 0 ≤ ekmanDeflectionAngle D τ U 0 := by
          rw [ekmanDeflectionAngle_zero]
          exact Real.arccos_nonneg _
        exact h0_nonneg.trans (hθ_anti.antitoneOn ⟨hge, hz.2⟩ ⟨by linarith, le_rfl⟩ hz.2)
    have hθ_le_pi : ekmanDeflectionAngle D τ U z ≤ Real.pi := by
      by_cases heq : z = -D
      · rwa [heq]
      · exact (hθ_max z hz heq).le.trans hhigh
    rw [hre_z, Real.arccos_cos hθ_nonneg hθ_le_pi]
  refine ⟨heq_angle, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    dsimp only
    rw [heq_angle a ⟨by linarith [ha.1], ha.2⟩, heq_angle b ⟨by linarith [hb.1], hb.2⟩]
    exact hθ_anti ha hb hab
  · intro a ha b hb hab
    dsimp only
    rw [heq_angle a ⟨ha.1, by linarith [ha.2]⟩, heq_angle b ⟨hb.1, by linarith [hb.2]⟩]
    exact hθ_mono ha hb hab
  · intro z hz hne_D
    rw [heq_angle (-D) hD_mem, heq_angle z hz]
    exact hθ_max z hz hne_D

private theorem sinh_one_add_I_mul_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Complex.sinh ((1 + I) * (x : ℂ)) ≠ 0 := by
  intro hzero
  have heq : (1 + I) * (x : ℂ) = (x : ℂ) + (x : ℂ) * I := by ring
  rw [heq, Complex.sinh_add, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh] at hzero
  have hcos : Complex.cosh ((x : ℂ) * I) = (Real.cos x : ℂ) := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hsin : Complex.sinh ((x : ℂ) * I) = (Real.sin x : ℂ) * I := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin]
  rw [hcos, hsin] at hzero
  have hnorm : Complex.normSq
      ((Real.sinh x : ℂ) * (Real.cos x : ℂ) + (Real.cosh x : ℂ) * ((Real.sin x : ℂ) * I)) = 0 := by
    rw [hzero, map_zero]
  have hcalc : Complex.normSq
      ((Real.sinh x : ℂ) * (Real.cos x : ℂ) + (Real.cosh x : ℂ) * ((Real.sin x : ℂ) * I)) =
      Real.sinh x ^ 2 + Real.sin x ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero,
      add_im, mul_im]
    have h1 : Real.sinh x ^ 2 * (Real.cos x ^ 2 + Real.sin x ^ 2) = Real.sinh x ^ 2 := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    have h2 : Real.sin x ^ 2 * (Real.cosh x ^ 2 - Real.sinh x ^ 2) = Real.sin x ^ 2 := by
      rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    nlinarith
  rw [hcalc] at hnorm
  have hsinh_ne : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  nlinarith [sq_pos_of_ne_zero hsinh_ne, sq_nonneg (Real.sin x)]

/-- Non-vacuity witness: for constant eddy viscosity $m(z) \equiv m_0 > 0$, constant density
$\rho(z) \equiv \rho_0 > 0$, $0 < D < H$, $f > 0$, and $\boldsymbol{\tau} \neq 0$, the exact
analytic hyperbolic solution
$$U(z) = \frac{\boldsymbol{\tau}}{m_0 \kappa \sinh(\kappa D)} \cosh(\kappa(z + D)), \qquad
\kappa = (1 + \mathrm{i})\sqrt{\frac{f \rho_0}{2 m_0}},$$
satisfies `SatisfiesMidDepthStressFreeBVP`, is $C^\infty$ on $\mathbb{R}$, and is nonvanishing on
$[-H, 0]$. -/
theorem exists_satisfiesMidDepthStressFreeBVP_nondegenerate {H D f m₀ ρ₀ : ℝ}
    (hD : 0 < D) (hDH : D < H) (hf : 0 < f) (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀)
    {τ : ℂ} (hτ : τ ≠ 0) :
    ∃ U : ℝ → ℂ,
      SatisfiesMidDepthStressFreeBVP H D f (fun _ ↦ m₀) (fun _ ↦ ρ₀) τ U ∧
      (∀ z : ℝ, HasDerivAt U (deriv U z) z) ∧
      Continuous (deriv U) ∧
      (∀ z ∈ Icc (-H) 0, U z ≠ 0) := by
  let a : ℝ := Real.sqrt (f * ρ₀ / (2 * m₀))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = f * ρ₀ / (2 * m₀) := Real.sq_sqrt (by positivity)
  let κ : ℂ := (1 + I) * (a : ℂ)
  have hκ_ne : κ ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr ha_pos.ne')
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [add_re, one_re, I_re, zero_re] at hre
    norm_num at hre
  have hκ_sq : (m₀ : ℂ) * κ ^ 2 = I * (f : ℂ) * (ρ₀ : ℂ) := by
    have h1I : ((1 + I) : ℂ) ^ 2 = 2 * I := by
      calc
        ((1 + I) : ℂ) ^ 2 = 1 + 2 * I + I * I := by ring
        _ = 2 * I := by rw [Complex.I_mul_I]; ring
    have ha_c : ((a : ℂ)) ^ 2 = ((f * ρ₀ / (2 * m₀) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ha_sq]
    have hm₀_ne : (m₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀.ne'
    calc
      (m₀ : ℂ) * κ ^ 2 = (m₀ : ℂ) * (((1 + I) : ℂ) ^ 2 * ((a : ℂ)) ^ 2) := by simp only [κ]; ring
      _ = (m₀ : ℂ) * (2 * I * ((f * ρ₀ / (2 * m₀) : ℝ) : ℂ)) := by rw [h1I, ha_c]
      _ = I * (f : ℂ) * (ρ₀ : ℂ) := by
            push_cast
            field_simp [hm₀_ne]
  have hκD : κ * (D : ℂ) = (1 + I) * ((a * D : ℝ) : ℂ) := by
    simp only [κ]
    push_cast
    ring
  have hsinh_ne : Complex.sinh (κ * (D : ℂ)) ≠ 0 := by
    rw [hκD]
    exact sinh_one_add_I_mul_ne_zero (mul_ne_zero ha_pos.ne' hD.ne')
  have hm₀_c_ne : (m₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀.ne'
  let c₀ : ℂ := τ / ((m₀ : ℂ) * κ * Complex.sinh (κ * (D : ℂ)))
  let U : ℝ → ℂ := fun z ↦ c₀ * Complex.cosh (κ * ((z : ℂ) + (D : ℂ)))
  let U' : ℝ → ℂ := fun z ↦ (c₀ * κ) * Complex.sinh (κ * ((z : ℂ) + (D : ℂ)))
  have hU_hd : ∀ z : ℝ, HasDerivAt U (U' z) z := by
    intro z
    have harg : HasDerivAt (fun s : ℝ ↦ κ * ((s : ℂ) + (D : ℂ))) (κ * 1) z := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (D : ℂ)) 1 z := by
        convert ((hasDerivAt_id z).ofReal_comp.add_const (D : ℂ)) using 2
        rfl
      exact h1.const_mul κ
    have hcosh := (Complex.hasDerivAt_cosh (κ * ((z : ℂ) + (D : ℂ)))).comp z harg
    convert hcosh.const_mul c₀ using 1
    · ext x
      simp only [U, Function.comp_apply]
    · simp only [U']
      ring
  have hderiv_eq : deriv U = U' := by
    ext z
    exact (hU_hd z).deriv
  have hmU'_hd : ∀ z : ℝ,
      HasDerivAt (fun s ↦ (m₀ : ℂ) * deriv U s) (I * (f : ℂ) * (ρ₀ : ℂ) * U z) z := by
    intro z
    rw [hderiv_eq]
    have harg : HasDerivAt (fun s : ℝ ↦ κ * ((s : ℂ) + (D : ℂ))) (κ * 1) z := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (D : ℂ)) 1 z := by
        convert ((hasDerivAt_id z).ofReal_comp.add_const (D : ℂ)) using 2
        rfl
      exact h1.const_mul κ
    have hsinh := (Complex.hasDerivAt_sinh (κ * ((z : ℂ) + (D : ℂ)))).comp z harg
    have hmul := hsinh.const_mul ((m₀ : ℂ) * (c₀ * κ))
    convert hmul using 1
    · ext x
      simp only [U', Function.comp_apply]
      ring_nf
    · simp only [U]
      calc
        I * (f : ℂ) * (ρ₀ : ℂ) * (c₀ * Complex.cosh (κ * (↑z + ↑D)))
            = ((m₀ : ℂ) * κ ^ 2) * (c₀ * Complex.cosh (κ * (↑z + ↑D))) := by rw [hκ_sq]
        _ = (m₀ : ℂ) * (c₀ * κ) * (Complex.cosh (κ * (↑z + ↑D)) * (κ * 1)) := by ring
  have hsurf : (m₀ : ℂ) * deriv U 0 = τ := by
    rw [hderiv_eq]
    simp only [U', c₀, Complex.ofReal_zero, zero_add]
    have hden_ne : (m₀ : ℂ) * κ * Complex.sinh (κ * (D : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm₀_c_ne hκ_ne) hsinh_ne
    field_simp [hden_ne]
  have hbot : deriv U (-D) = 0 := by
    rw [hderiv_eq]
    simp [U', Complex.sinh_zero]
  have hbvp : SatisfiesMidDepthStressFreeBVP H D f (fun _ ↦ m₀) (fun _ ↦ ρ₀) τ U :=
    ⟨⟨fun z _ ↦ hderiv_eq ▸ hU_hd z, fun z _ ↦ hmU'_hd z⟩, hsurf, hbot⟩
  have hU'_cont : Continuous (deriv U) := by
    rw [hderiv_eq]
    refine continuous_const.mul (Complex.continuous_sinh.comp (continuous_const.mul ?_))
    exact (Complex.continuous_ofReal.add continuous_const)
  have hne_Icc : ∀ z ∈ Icc (-H) 0, U z ≠ 0 := by
    intro z hz
    refine ekman_ne_zero_of_wind_ne_zero hD hDH hτ (fun _ _ ↦ hm₀) continuousOn_const
      (fun _ _ ↦ hρ₀) continuousOn_const hbvp (fun s _ ↦ hderiv_eq ▸ hU_hd s)
      hU'_cont.continuousOn hz
  exact ⟨U, hbvp, fun z ↦ hderiv_eq ▸ hU_hd z, hU'_cont, hne_Icc⟩

end Papers.arxiv_2607_29261
