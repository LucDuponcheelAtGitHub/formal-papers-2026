module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.HydrodynamicContour

import PaperLib.Analysis.Contour.SemicircularResidue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Contour.JordanLemma

/-!
# Hydrodynamic Bromwich Evaluation and Real-Axis Integral Representation

Real-axis $L^1$ integrability of $Q_1^+$, rotated lower-semicircular Cauchy/Jordan vanishing for
$(x - \mathrm{i})^{-1} e^{-\mathrm{i} a x}$ ($a > 0$), regularized improper real-axis limits for
$Q_2^+$, the repaired Bromwich contour limit `\label{formulaintgammaL}`, and the exact
subcritical mode decomposition of $\hat{\rho}'(t)$ and $\hat{\rho}(t)$ for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.integrable_bgkW1BranchPos_cexp_ofReal`,
  `Papers.arxiv_2601_15259.integrable_bgkQ1BranchPos_ofReal`,
  `Papers.arxiv_2601_15259.tendsto_integral_bgkQ1BranchPos_ofReal`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkQ1BranchPos_eq`,
  `Papers.arxiv_2601_15259.deriv_bgkDensityMode_eq_of_lt_critical`:
  repaired `\label{formulaintgammaL}` limit for $Q_1^+$ and subcritical $\hat{\rho}'(t)$ formula.
* `Papers.arxiv_2601_15259.integrable_bgkW2BranchPos_add_inv_sub_I_cexp`,
  `Papers.arxiv_2601_15259.tendsto_integral_bgkW2BranchPos_cexp_ofReal`,
  `Papers.arxiv_2601_15259.tendsto_integral_bgkQ2BranchPos_ofReal`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkQ2BranchPos_eq`,
  `Papers.arxiv_2601_15259.bgkDensityMode_eq_of_lt_critical`:
  regularized $W_2^+$ integral, repaired `\label{formulaintgammaL}` limit for $Q_2^+$, and
  subcritical $\hat{\rho}(t)$ formula.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 5.1
  (`\label{formulaintgammaL}`, eqs. 496--520).

## Formalization Notes

* **Missing $2\pi\mathrm{i}$ and reversed real-axis sign (`arXiv:2601.15259v1`, Section 5.1,
  eq. 500 `\label{formulaintgammaL}`)**: eq. 500 writes
  $\mathrm{Res}(Q_i, \hat{\zeta}) + \int_{\mathbb{R}} Q_i(x)\,dx$ instead of
  $2\pi\mathrm{i}\,\mathrm{Res}(Q_i, \hat{\zeta}) - \int_{\mathbb{R}} Q_i(x)\,dx$; proved in
  `tendsto_bromwich_bgkQ1BranchPos_eq` and `tendsto_bromwich_bgkQ2BranchPos_eq`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Real-Axis $Q_1^+$ Integrability, Top-Edge Identification, and $\hat{\rho}'(t)$ -/

private lemma cexp_bgkQ_exp_ofReal (r τ t x : ℝ) (hτ : τ ≠ 0) :
    Complex.exp (-(((τ * r : ℝ) : ℂ) * (x : ℂ) * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) =
      (Real.exp (-t / τ) : ℂ) * Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  push_cast; field_simp [hτc]; ring

private lemma norm_cexp_neg_I_mul_ofReal (a x : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (a : ℂ) * (x : ℂ)).re = 0 := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, neg_zero]
  rw [hre, Real.exp_zero]

private lemma bromwichZetaPath_eq_add_I_mul_inv (r τ s : ℝ) (hr : 0 < r) (hτ : 0 < τ) :
    bromwichZetaPath r τ s =
      ((-r⁻¹ * s : ℝ) : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I := by
  rw [bromwichZetaPath_apply]; push_cast; field_simp [hr.ne', hτ.ne']; ring

private lemma integral_bromwich_eq_neg_top_edge {r τ : ℝ} (hτ : 0 < τ) (hr : 0 < r) (S : ℝ)
    (f : ℂ → ℂ) :
    (∫ s in (-S)..S, f (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) =
      -(∫ x in (-(S / r))..(S / r),
        f ((x : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I)) := by
  have hrew : ∀ s : ℝ, f (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹)) =
      (-((r : ℂ)⁻¹)) * f (((-r⁻¹ * s : ℝ) : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I) :=
    fun s ↦ by rw [bromwichZetaPath_eq_add_I_mul_inv r τ s hr hτ, mul_comm]
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hc : -r⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr.ne')
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦ f ((x : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I))
    (a := -S) (b := S) hc
  rw [hsub, Complex.real_smul, inv_neg, inv_inv,
    show (-r⁻¹) * (-S) = S / r by ring, show (-r⁻¹) * S = -(S / r) by ring,
    intervalIntegral.integral_symm (-(S / r)) (S / r)]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast; field_simp [hr_ne]

private lemma continuous_bgkW1BranchPos_ofReal {β : ℝ} (hβ_ne : β ≠ Real.sqrt (Real.pi / 2)) :
    Continuous (fun x : ℝ ↦ bgkW1BranchPos β (x : ℂ)) := by
  simp_rw [bgkW1BranchPos_apply]
  refine ((Complex.continuous_ofReal.mul
      (differentiable_plasmaDispersionBranchPos.continuous.comp Complex.continuous_ofReal)).add
      continuous_const).div
    (continuous_const.sub
      (differentiable_plasmaDispersionBranchPos.continuous.comp Complex.continuous_ofReal))
    fun x h0 ↦ ?_
  exact plasmaDispersionBranchPos_ofReal_ne_I_mul hβ_ne x (sub_eq_zero.mp h0).symm

private lemma continuous_bgkW2BranchPos_ofReal {β : ℝ} (hβ_ne : β ≠ Real.sqrt (Real.pi / 2)) :
    Continuous (fun x : ℝ ↦ bgkW2BranchPos β (x : ℂ)) := by
  simp_rw [bgkW2BranchPos_apply]
  refine (differentiable_plasmaDispersionBranchPos.continuous.comp Complex.continuous_ofReal).div
    (continuous_const.sub
      (differentiable_plasmaDispersionBranchPos.continuous.comp Complex.continuous_ofReal))
    fun x h0 ↦ ?_
  exact plasmaDispersionBranchPos_ofReal_ne_I_mul hβ_ne x (sub_eq_zero.mp h0).symm

/-- $L^1(\mathbb{R})$ integrability of $x \mapsto W_1^+(\beta, x) e^{-\mathrm{i} a x}$ along the
real axis whenever $\beta > 0$ and $\beta \neq \sqrt{\pi/2}$. -/
theorem integrable_bgkW1BranchPos_cexp_ofReal {β : ℝ} (hβ : 0 < β)
    (hβ_ne : β ≠ Real.sqrt (Real.pi / 2)) (a : ℝ) :
    Integrable (fun x : ℝ ↦
      bgkW1BranchPos β (x : ℂ) * Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))) := by
  obtain ⟨R, _, C₁, hC₁, _, _, _, _, hbd⟩ := norm_bgkW1BranchPos_strip_bounds hβ 0
  let R' : ℝ := max R 1
  have hcont := continuous_bgkW1BranchPos_ofReal hβ_ne
  obtain ⟨x₀, _, hmax⟩ := (isCompact_Icc (a := -R') (b := R')).exists_isMaxOn
    ⟨0, by dsimp only [R']; constructor <;> linarith [le_max_right R 1]⟩ hcont.norm.continuousOn
  let M : ℝ := max ‖bgkW1BranchPos β (x₀ : ℂ)‖ 0
  let C : ℝ := max (M * (1 + R' ^ 2)) (2 * C₁)
  refine ((integrable_inv_one_add_sq).const_mul C).mono'
    ((hcont.mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_cexp_neg_I_mul_ofReal, mul_one]
  by_cases hx : |x| ≤ R'
  · have hxIcc : x ∈ Icc (-R') R' := abs_le.mp hx
    have h1 : 1 + x ^ 2 ≤ 1 + R' ^ 2 := add_le_add_right (sq_le_sq' hxIcc.1 hxIcc.2) 1
    calc ‖bgkW1BranchPos β (x : ℂ)‖
        ≤ M := (hmax hxIcc).trans (le_max_left _ _)
      _ ≤ M * (1 + R' ^ 2) * (1 + x ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ C * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
  · push Not at hx
    have hxR : R ≤ ‖(x : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using (le_max_left R 1).trans hx.le
    have hx1 : 1 ≤ |x| := (le_max_right R 1).trans hx.le
    have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (by linarith)
    have hY : |(x : ℂ).im| ≤ 0 := by simp
    have h1 : ‖bgkW1BranchPos β (x : ℂ)‖ ≤ C₁ * |x|⁻¹ ^ 2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using (hbd (x : ℂ) hxR hY).1
    have hsq : 1 + x ^ 2 ≤ 2 * x ^ 2 := by
      have : 1 ≤ x ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) hx1
      linarith
    calc ‖bgkW1BranchPos β (x : ℂ)‖
        ≤ C₁ * (x ^ 2)⁻¹ := by simpa [inv_pow, sq_abs] using h1
      _ ≤ (2 * C₁) * (1 + x ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity), mul_right_comm, mul_inv_le_iff₀ hx2]
          calc C₁ * (1 + x ^ 2) ≤ C₁ * (2 * x ^ 2) := by gcongr
            _ = 2 * C₁ * x ^ 2 := by ring
      _ ≤ C * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

/-- $L^1(\mathbb{R})$ integrability of $x \mapsto Q_1^+(r, \tau, t, x)$ on the real axis. -/
theorem integrable_bgkQ1BranchPos_ofReal {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hβ_ne : τ * r ≠ Real.sqrt (Real.pi / 2)) :
    Integrable (fun x : ℝ ↦ bgkQ1BranchPos r τ t (x : ℂ)) := by
  have heq : (fun x : ℝ ↦ bgkQ1BranchPos r τ t (x : ℂ)) = fun x : ℝ ↦
      (Real.exp (-t / τ) : ℂ) * (bgkW1BranchPos (τ * r) (x : ℂ) *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))) := by
    ext x; rw [bgkQ1BranchPos_apply, cexp_bgkQ_exp_ofReal r τ t x hτ.ne']; ring
  rw [heq]
  exact (integrable_bgkW1BranchPos_cexp_ofReal (mul_pos hτ hr) hβ_ne (r * t)).const_mul _

/-- Convergence of the symmetric real-axis integral of $Q_1^+$ as $S \to \infty$. -/
theorem tendsto_integral_bgkQ1BranchPos_ofReal {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hβ_ne : τ * r ≠ Real.sqrt (Real.pi / 2)) :
    Tendsto (fun S : ℝ ↦ ∫ x in (-(S / r))..(S / r), bgkQ1BranchPos r τ t (x : ℂ))
      atTop (𝓝 (∫ x : ℝ, bgkQ1BranchPos r τ t (x : ℂ))) :=
  intervalIntegral_tendsto_integral (integrable_bgkQ1BranchPos_ofReal t hτ hr hβ_ne)
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hr))
    (tendsto_id.atTop_div_const hr)

/-- Repaired Bromwich contour limit for $Q_1^+$, correcting both the
omitted $2\pi\mathrm{i}$ factor and the reversed sign on $\int_{\mathbb{R}} Q_1^+(x)\,dx$ in
`arXiv:2601.15259v1` eq. 500. -/
theorem tendsto_bromwich_bgkQ1BranchPos_eq {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) :
    Tendsto (fun S : ℝ ↦
      ∫ s in (-S)..S, bgkQ1BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) -
        ∫ x : ℝ, bgkQ1BranchPos r τ t (x : ℂ))) := by
  have hβ_ne : τ * r ≠ Real.sqrt (Real.pi / 2) := ((lt_criticalWaveNumber_iff hτ).mp hr_crit).ne
  have hlim_real := tendsto_integral_bgkQ1BranchPos_ofReal t hτ hr hβ_ne
  have hlim_edge := (tendsto_vertical_edges_bgkQ_zero (r := r) (τ := τ) t hτ hr).1
  have hlim := ((tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * Complex.I *
      TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)))).sub
    hlim_real).sub hlim_edge
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  have hrect := (contour_rectBoundary_bgkQ1BranchPos t hτ hr hr_crit hS).2
  rw [integral_bromwich_eq_neg_top_edge hτ hr S (bgkQ1BranchPos r τ t)]
  linear_combination -hrect

/-- Exact subcritical representation of $\hat{\rho}'(t)$ for $0 < r < k_c(\tau)$, $t > 0$. -/
theorem deriv_bgkDensityMode_eq_of_lt_critical (A : ℝ) {τ r t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) (ht : 0 < t) :
    deriv (bgkDensityMode A τ r) t =
      -(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 * Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) +
        ((A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
            bgkW1BranchPos (τ * r) (x : ℂ) *
              Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))) := by
  let c : ℂ := -(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)
  have h1 := tendsto_bromwich_bgkDensityDeriv_of_pos A hτ hr ht
  have h2 := (tendsto_bromwich_bgkQ1BranchPos_eq t hτ hr hr_crit).const_mul c
  have heq := tendsto_nhds_unique h1 h2
  have hint_rew : (∫ x : ℝ, bgkQ1BranchPos r τ t (x : ℂ)) =
      (Real.exp (-t / τ) : ℂ) * ∫ x : ℝ, bgkW1BranchPos (τ * r) (x : ℂ) *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [bgkQ1BranchPos_apply, cexp_bgkQ_exp_ofReal r τ t x hτ.ne']; ring
  rw [heq, residue_bgkQ1BranchPos_root t hτ hr, hint_rew]
  dsimp only [c]; field_simp [Complex.two_pi_I_ne_zero]; ring

/-! ### 2. Lower-Semicircle Vanishing, Regularized $W_2^+$ Integral, and $\hat{\rho}(t)$ -/

private lemma tendsto_integral_inv_sub_I_mul_cexp_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦
      ∫ x in (-R)..R, ((x : ℂ) - Complex.I)⁻¹ *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))) atTop (𝓝 0) := by
  let f : ℂ → ℂ := fun z ↦ (z - Complex.I)⁻¹ * Complex.exp (-Complex.I * (a : ℂ) * z)
  let g : ℂ → ℂ := fun s ↦ f (Complex.I * s)
  let h : ℂ → ℂ := fun w ↦ Complex.I * (-w - Complex.I)⁻¹
  let U : Set ℂ := {s : ℂ | s.re < 1 / 2}
  have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hg_diff : DifferentiableOn ℂ g U := fun s hs ↦ by
    have hne : Complex.I * s - Complex.I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_add, Complex.zero_im] at him
      have hre : s.re < 1 / 2 := hs
      linarith
    exact (((((differentiableAt_const Complex.I).mul differentiableAt_id).sub
      (differentiableAt_const Complex.I)).inv hne).mul (by fun_prop)).differentiableWithinAt
  have hleft_eq : ∀ R : ℝ,
      TauCeti.Contour.leftSemicircleIntegral 0 R g =
        ∫ φ in (0 : ℝ)..Real.pi,
          (Complex.exp (Complex.I * (a : ℂ) * circleMap 0 R φ) *
            deriv (circleMap 0 R) φ) • h (circleMap 0 R φ) := fun R ↦ by
    rw [TauCeti.Contour.leftSemicircleIntegral_apply, Complex.ofReal_zero]
    let F : ℝ → ℂ := fun θ ↦
      g (0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
    have hshift : ∫ φ in (0 : ℝ)..Real.pi, F (φ + Real.pi / 2) =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), F θ := by
      have hc := intervalIntegral.integral_comp_add_right F (a := (0 : ℝ)) (b := Real.pi)
        (Real.pi / 2)
      rw [zero_add, show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] at hc
      exact hc
    rw [← hshift]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two]
      simp
    have hexp_shift : Complex.exp (((φ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, hpi2, mul_comm]
    have hI_arg : Complex.I * (0 + (R : ℂ) * Complex.exp (((φ + Real.pi / 2 : ℝ) : ℂ) *
        Complex.I)) = -circleMap 0 R φ := by
      rw [zero_add, hexp_shift, circleMap, zero_add]
      calc Complex.I * ((R : ℂ) * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)))
          = (Complex.I * Complex.I) * ((R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by ring
        _ = -((R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by rw [Complex.I_mul_I]; ring
    have hd_arg : (R : ℂ) * Complex.I * Complex.exp (((φ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I * deriv (circleMap 0 R) φ := by
      rw [hexp_shift, deriv_circleMap, circleMap, zero_add]; ring
    dsimp only [F, g, f, h]
    rw [hI_arg, hd_arg, smul_eq_mul,
      show -Complex.I * (a : ℂ) * (-circleMap 0 R φ) =
        Complex.I * (a : ℂ) * circleMap 0 R φ by ring]
    ring
  have hleft_zero : Tendsto (fun R : ℝ ↦ TauCeti.Contour.leftSemicircleIntegral 0 R g)
      atTop (𝓝 0) := by
    simp_rw [hleft_eq]
    refine TauCeti.Contour.tendsto_integral_semicircle_exp_mul_nhds_zero
      (M := fun R : ℝ ↦ 2 * R⁻¹) ha (eventually_ge_atTop (0 : ℝ)) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR θ _
    dsimp only [h]
    rw [norm_mul, Complex.norm_I, one_mul, norm_inv]
    have hlow : R / 2 ≤ ‖-circleMap 0 R θ - Complex.I‖ := by
      have h1 : R - 1 ≤ ‖-circleMap 0 R θ‖ - ‖Complex.I‖ := by
        rw [norm_neg, norm_circleMap_zero, Complex.norm_I, abs_of_pos (by linarith)]
      have h2 := norm_sub_norm_le (-circleMap 0 R θ) Complex.I
      linarith
    calc ‖-circleMap 0 R θ - Complex.I‖⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (by linarith) hlow
      _ = 2 * R⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hvert_eq : ∀ R : ℝ, TauCeti.Contour.verticalSegmentIntegral 0 R g =
      Complex.I * ∫ x in (-R)..R, f (x : ℂ) := fun R ↦ by
    rw [TauCeti.Contour.verticalSegmentIntegral_apply, Complex.ofReal_zero]
    simp_rw [zero_add]
    have hcomp := intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦ f (x : ℂ) * Complex.I)
      (a := -R) (b := R)
    simp only [neg_neg] at hcomp
    have heq : (fun y : ℝ ↦ g ((y : ℂ) * Complex.I) * Complex.I) =
        fun y : ℝ ↦ f ((-y : ℝ) : ℂ) * Complex.I := by
      ext y; dsimp only [g]; push_cast
      have hIy : Complex.I * ((y : ℂ) * Complex.I) = -(y : ℂ) := by
        calc Complex.I * ((y : ℂ) * Complex.I) = (Complex.I * Complex.I) * (y : ℂ) := by ring
          _ = -(y : ℂ) := by rw [Complex.I_mul_I, neg_one_mul]
      rw [hIy]
    rw [heq, hcomp, intervalIntegral.integral_mul_const, mul_comm]
  have hv_zero : Tendsto (fun R : ℝ ↦ TauCeti.Contour.verticalSegmentIntegral 0 R g)
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun R : ℝ ↦ -TauCeti.Contour.leftSemicircleIntegral 0 R g)
        atTop (𝓝 0) := by
      simpa using hleft_zero.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hsub : TauCeti.Contour.closedLeftHalfDisc 0 R ⊆ U := fun s hs ↦ by
      have hre := (TauCeti.Contour.mem_closedLeftHalfDisc.mp hs).1
      exact show s.re < 1 / 2 by linarith
    exact (eq_neg_of_add_eq_zero_left
      (TauCeti.Contour.leftSemicircular_contour_integral_eq_zero hR hU hsub hg_diff)).symm
  have hfin := hv_zero.const_mul (-Complex.I)
  rw [mul_zero] at hfin
  refine hfin.congr fun R ↦ ?_
  rw [hvert_eq, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- $L^1(\mathbb{R})$ integrability of the regularized integrand
$x \mapsto \bigl(W_2^+(\beta, x) + (\mathrm{i}\beta(x - \mathrm{i}))^{-1}\bigr)
e^{-\mathrm{i} a x}$ for $\beta > 0$, $\beta \neq \sqrt{\pi/2}$. -/
theorem integrable_bgkW2BranchPos_add_inv_sub_I_cexp {β : ℝ} (hβ : 0 < β)
    (hβ_ne : β ≠ Real.sqrt (Real.pi / 2)) (a : ℝ) :
    Integrable (fun x : ℝ ↦
      (bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))) := by
  let F : ℝ → ℂ := fun x ↦
    bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹
  have hF_cont : Continuous F := by
    refine (continuous_bgkW2BranchPos_ofReal hβ_ne).add ((continuous_const.mul
      (Complex.continuous_ofReal.sub continuous_const)).inv₀ fun x h0 ↦ ?_)
    have hne : (x : ℂ) - Complex.I ≠ 0 := fun hx ↦ by
      simpa using congrArg Complex.im hx
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')) hne h0
  obtain ⟨R, _, _, _, C₂, hC₂, _, _, hbd⟩ := norm_bgkW2BranchPos_strip_bounds hβ 0
  let R' : ℝ := max R 1
  obtain ⟨x₀, _, hmax⟩ := (isCompact_Icc (a := -R') (b := R')).exists_isMaxOn
    ⟨0, by dsimp only [R']; constructor <;> linarith [le_max_right R 1]⟩ hF_cont.norm.continuousOn
  let M : ℝ := max ‖F x₀‖ 0
  let C_tail : ℝ := C₂ + β⁻¹
  let C : ℝ := max (M * (1 + R' ^ 2)) (2 * C_tail)
  refine ((integrable_inv_one_add_sq).const_mul C).mono'
    ((hF_cont.mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_cexp_neg_I_mul_ofReal, mul_one]
  by_cases hx : |x| ≤ R'
  · have hxIcc : x ∈ Icc (-R') R' := abs_le.mp hx
    have h1 : 1 + x ^ 2 ≤ 1 + R' ^ 2 := add_le_add_right (sq_le_sq' hxIcc.1 hxIcc.2) 1
    calc ‖F x‖
        ≤ M := (hmax hxIcc).trans (le_max_left _ _)
      _ ≤ M * (1 + R' ^ 2) * (1 + x ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ C * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
  · push Not at hx
    have hxR : R ≤ ‖(x : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using (le_max_left R 1).trans hx.le
    have hx1 : 1 ≤ |x| := (le_max_right R 1).trans hx.le
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx1; linarith
    have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (by linarith)
    have hY : |(x : ℂ).im| ≤ 0 := by simp
    have h1 : ‖bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ ≤
        C₂ * |x|⁻¹ ^ 2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using (hbd (x : ℂ) hxR hY).2.1
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
    have hxI : (x : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by
      simpa using congrArg Complex.im h0
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hdiff_id : (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
        1 / (Complex.I * (β : ℂ) * (x : ℂ)) =
        1 / ((β : ℂ) * (x : ℂ) * ((x : ℂ) - Complex.I)) := by
      field_simp [Complex.I_ne_zero, hβc, hxc, hxI]; ring
    have hx_sub : |x| ≤ ‖(x : ℂ) - Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) - Complex.I)
    have h2 : ‖(Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
        1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ ≤ β⁻¹ * |x|⁻¹ ^ 2 := by
      rw [hdiff_id, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hβ.le, Complex.norm_real, Real.norm_eq_abs]
      calc (β * |x| * ‖(x : ℂ) - Complex.I‖)⁻¹
          ≤ (β * |x| * |x|)⁻¹ := inv_anti₀ (mul_pos (mul_pos hβ (by linarith)) (by linarith))
              (mul_le_mul_of_nonneg_left hx_sub (mul_nonneg hβ.le (abs_nonneg x)))
        _ = β⁻¹ * |x|⁻¹ ^ 2 := by rw [mul_assoc, ← sq, mul_inv, inv_pow]
    have hsplit : F x = (bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ))) +
        ((Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
          1 / (Complex.I * (β : ℂ) * (x : ℂ))) := by dsimp only [F]; ring
    have htail : ‖F x‖ ≤ C_tail * (x ^ 2)⁻¹ := by
      rw [hsplit]
      calc ‖_ + _‖ ≤ ‖bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ +
            ‖(Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
              1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ := norm_add_le _ _
        _ ≤ C₂ * |x|⁻¹ ^ 2 + β⁻¹ * |x|⁻¹ ^ 2 := add_le_add h1 h2
        _ = C_tail * (x ^ 2)⁻¹ := by simp only [C_tail, inv_pow, sq_abs]; ring
    have hsq : 1 + x ^ 2 ≤ 2 * x ^ 2 := by
      have : 1 ≤ x ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) hx1
      linarith
    calc ‖F x‖ ≤ C_tail * (x ^ 2)⁻¹ := htail
      _ ≤ (2 * C_tail) * (1 + x ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity), mul_right_comm, mul_inv_le_iff₀ hx2]
          calc C_tail * (1 + x ^ 2) ≤ C_tail * (2 * x ^ 2) := by gcongr
            _ = 2 * C_tail * x ^ 2 := by ring
      _ ≤ C * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

/-- Symmetric real-axis limit of $\int_{-R}^R W_2^+(\beta, x) e^{-\mathrm{i} a x}\,dx$ as
$R \to \infty$ for $a > 0$, $\beta > 0$, $\beta \neq \sqrt{\pi/2}$. -/
theorem tendsto_integral_bgkW2BranchPos_cexp_ofReal {β a : ℝ} (hβ : 0 < β)
    (hβ_ne : β ≠ Real.sqrt (Real.pi / 2)) (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦
      ∫ x in (-R)..R, bgkW2BranchPos β (x : ℂ) *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))
      atTop (𝓝 (∫ x : ℝ,
        (bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
          Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))) := by
  have hint := integrable_bgkW2BranchPos_add_inv_sub_I_cexp hβ hβ_ne a
  have h1 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
      (bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))) atTop
      (𝓝 (∫ x : ℝ, (bgkW2BranchPos β (x : ℂ) +
        (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))) := by
    simpa only [id_eq] using
      intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have h2 := (tendsto_integral_inv_sub_I_mul_cexp_zero ha).const_mul (Complex.I * (β : ℂ))⁻¹
  rw [mul_zero] at h2
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr fun R ↦ ?_
  have hc1 : Continuous (fun x : ℝ ↦
      (bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))) := by
    refine ((continuous_bgkW2BranchPos_ofReal hβ_ne).add ((continuous_const.mul
      (Complex.continuous_ofReal.sub continuous_const)).inv₀ fun x h0 ↦ ?_)).mul (by fun_prop)
    have hne : (x : ℂ) - Complex.I ≠ 0 := fun hx ↦ by simpa using congrArg Complex.im hx
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')) hne h0
  have hc2 : Continuous (fun x : ℝ ↦
      (Complex.I * (β : ℂ))⁻¹ * (((x : ℂ) - Complex.I)⁻¹ *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))) := by
    refine continuous_const.mul (((Complex.continuous_ofReal.sub continuous_const).inv₀
      fun x hx ↦ by simpa using congrArg Complex.im hx).mul (by fun_prop))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_inv_rev, mul_comm ((x : ℂ) - Complex.I)⁻¹]; ring

/-- Convergence of the symmetric real-axis integral of $Q_2^+$ as $S \to \infty$ for $t > 0$. -/
theorem tendsto_integral_bgkQ2BranchPos_ofReal {r τ t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦ ∫ x in (-(S / r))..(S / r), bgkQ2BranchPos r τ t (x : ℂ))
      atTop (𝓝 ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
        (bgkW2BranchPos (τ * r) (x : ℂ) +
          (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
          Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)))) := by
  have hβ_ne : τ * r ≠ Real.sqrt (Real.pi / 2) := ((lt_criticalWaveNumber_iff hτ).mp hr_crit).ne
  have hlim := ((tendsto_integral_bgkW2BranchPos_cexp_ofReal (mul_pos hτ hr) hβ_ne
    (mul_pos hr ht)).comp (tendsto_id.atTop_div_const hr)).const_mul (Real.exp (-t / τ) : ℂ)
  refine hlim.congr fun S ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [bgkQ2BranchPos_apply, cexp_bgkQ_exp_ofReal r τ t x hτ.ne']; ring

/-- Repaired Bromwich contour limit for $Q_2^+$, correcting both the
omitted $2\pi\mathrm{i}$ factor and the reversed real-axis sign in `arXiv:2601.15259v1`
eq. 500. -/
theorem tendsto_bromwich_bgkQ2BranchPos_eq {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) {L : ℂ}
    (hL : Tendsto (fun S : ℝ ↦ ∫ x in (-(S / r))..(S / r), bgkQ2BranchPos r τ t (x : ℂ))
      atTop (𝓝 L)) :
    Tendsto (fun S : ℝ ↦
      ∫ s in (-S)..S, bgkQ2BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) -
        L)) := by
  have hlim_edge := (tendsto_vertical_edges_bgkQ_zero (r := r) (τ := τ) t hτ hr).2
  have hlim := ((tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * Complex.I *
      TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)))).sub
    hL).sub hlim_edge
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  have hrect := (contour_rectBoundary_bgkQ2BranchPos t hτ hr hr_crit hS).2
  rw [integral_bromwich_eq_neg_top_edge hτ hr S (bgkQ2BranchPos r τ t)]
  linear_combination -hrect

/-- Exact subcritical representation of $\hat{\rho}(t)$ for $0 < r < k_c(\tau)$, $t > 0$. -/
theorem bgkDensityMode_eq_of_lt_critical (A : ℝ) {τ r t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) (ht : 0 < t) :
    bgkDensityMode A τ r t =
      -((A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (bgkEigenvalue r τ : ℂ)) *
          Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) +
        ((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
          ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
            (bgkW2BranchPos (τ * r) (x : ℂ) +
              (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
              Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))) := by
  let c : ℂ := -(A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))
  have h1 := tendsto_bromwich_bgkDensityMode_of_pos A hτ hr ht
  have hL := tendsto_integral_bgkQ2BranchPos_ofReal hτ hr hr_crit ht
  have h2 := (tendsto_bromwich_bgkQ2BranchPos_eq t hτ hr hr_crit hL).const_mul c
  have heq := tendsto_nhds_unique h1 h2
  rw [heq, residue_bgkQ2BranchPos_root t hτ hr]
  have hlam0 : (bgkEigenvalue r τ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bgkEigenvalue_mem_Ioo hτ hr hr_crit).2.ne
  have hres : c * (2 * (Real.pi : ℂ) * Complex.I *
      ((-Complex.I * (r : ℂ) / (bgkEigenvalue r τ : ℂ)) *
        Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))) =
      -((A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (bgkEigenvalue r τ : ℂ)) *
        Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) := by
    dsimp only [c]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hpi, hlam0]; ring_nf; rw [Complex.I_sq]; ring
  have hrem : c * (-((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
      (bgkW2BranchPos (τ * r) (x : ℂ) +
        (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)))) =
      ((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
        ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
          (bgkW2BranchPos (τ * r) (x : ℂ) +
            (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
            Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))) := by
    dsimp only [c]; ring
  rw [mul_sub, hres, sub_eq_add_neg, ← mul_neg, hrem]

end Papers.arxiv_2601_15259
end
end
