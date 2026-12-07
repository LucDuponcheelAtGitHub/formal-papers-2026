module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.CauchyGraph
public import Mathlib.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.Complex.Angle
public import TauCeti.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Curves with Tangent in a Cone and Visual Angle Geometry

This module formalizes Section 3 of Hernández, Mateu, and Prat (`arXiv:2610.20489v3`):

* Closed sectors
  $\mathcal{S}(\theta, \Theta) = \{r e^{i\psi} : r \ge 0,\, |\psi - \theta| \le \Theta/2\}$
  for $\theta \in \mathbb{R}$ and $\Theta \in [0, \pi)$, their algebraic half-space characterization
  $\mathrm{Re}(e^{-i\theta} z) \ge \|z\| \cos(\Theta/2)$, and convexity.
* **Lemma 5** (`lem:cone`): Lipschitz curves $\gamma : \mathbb{R} \to \mathbb{C}$ whose derivative
  lies in $\mathcal{S}(\theta, \Theta)$ with $|\gamma'(x)| \ge m > 0$ a.e. satisfy the bi-Lipschitz
  lower bound $|\gamma(x) - \gamma(y)| \ge m \cos(\Theta/2)|x - y|$, have rotated Lipschitz graph
  image with constant $\le \tan(\Theta/2)$, and satisfy the arclength change-of-variables formula
  $\int_\Gamma F\,d\sigma = \int_{\mathbb{R}} F(\gamma(x)) |\gamma'(x)|\,dx$.
* **Lemma 6** (`lem:angle`): properties of the visual angle $\omega(\lambda) \in [0, \pi)$ under
  which $[-1, 1]$ is seen from $\lambda \in \mathbb{C} \setminus [-1, 1]$: sector containment of
  $\{\lambda - a : a \in [-1, 1]\}$, cosine formula $\cos\omega(\lambda) =
  \frac{|\lambda|^2 - 1}{|\lambda - 1||\lambda + 1|}$, conjugation and reflection symmetries
  $\omega(\bar\lambda) = \omega(-\bar\lambda) = \omega(\lambda)$, and argument difference formula
  $\omega(\lambda) = \arg(\lambda - 1) - \arg(\lambda + 1)$ in the closed upper half-plane.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-! ### 1. Closed Sectors $\mathcal{S}(\theta, \Theta)$ -/

/-- Closed sector of opening $\Theta$ and bisector $\theta$ (Section 3, line 555):
$\mathcal{S}(\theta, \Theta) = \{r e^{i\psi} : r \ge 0,\ |\psi - \theta| \le \Theta / 2\}$. -/
@[expose] noncomputable def closedSector (θ Θ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ (r ψ : ℝ), 0 ≤ r ∧ |ψ - θ| ≤ Θ / 2 ∧
    z = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)}

/-- Algebraic characterization of $\mathcal{S}(\theta, \Theta)$ for $\Theta \in [0, \pi)$:
$z \in \mathcal{S}(\theta, \Theta) \iff \|z\| \cos(\Theta / 2) \le \mathrm{Re}(e^{-i\theta} z)$. -/
theorem mem_closedSector_iff {θ Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘπ : Θ < Real.pi) (z : ℂ) :
    z ∈ closedSector θ Θ ↔
      ‖z‖ * Real.cos (Θ / 2) ≤ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re := by
  set w : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have hw_norm : ‖w‖ = ‖z‖ := by
    have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show w = Complex.exp (-(θ : ℂ) * Complex.I) * z from rfl, norm_mul, h1,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  change z ∈ closedSector θ Θ ↔ ‖z‖ * Real.cos (Θ / 2) ≤ w.re
  constructor
  · rintro ⟨r, ψ, hr0, hψ, rfl⟩
    have hw_eq : w = (r : ℂ) * Complex.exp (((ψ - θ : ℝ) : ℂ) * Complex.I) := by
      simp only [w]
      rw [← mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnorm_z : ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    rw [hnorm_z, hw_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ hr0
    rw [← Real.cos_abs (ψ - θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hψ
  · intro hre
    by_cases hz0 : z = 0
    · refine ⟨0, θ, le_rfl, by simp; linarith, by simp [hz0]⟩
    · let α : ℝ := Complex.arg w
      have hα_abs : |α| ≤ Real.pi := Complex.abs_arg_le_pi w
      have hw_polar : (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = w :=
        Complex.norm_mul_exp_arg_mul_I w
      have hcos_ge : Real.cos (Θ / 2) ≤ Real.cos |α| := by
        rw [Real.cos_abs]
        have hw_re : w.re = ‖w‖ * Real.cos α := by
          conv_lhs => rw [← hw_polar]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        rw [← hw_norm, hw_re] at hre
        exact le_of_mul_le_mul_left hre (hw_norm ▸ norm_pos_iff.mpr hz0)
      have hα_le : |α| ≤ Θ / 2 := by
        by_contra hgt
        push Not at hgt
        have hlt : Real.cos |α| < Real.cos (Θ / 2) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hα_abs hgt
        linarith
      refine ⟨‖z‖, θ + α, norm_nonneg _, by simpa [add_sub_cancel_left] using hα_le, ?_⟩
      have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) * w := by
        simp only [w, ← mul_assoc, ← Complex.exp_add]
        simp
      have hexp : Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      conv_lhs => rw [hz_eq, ← hw_polar, hw_norm]
      conv_rhs => rw [hexp]
      ring

/-- Every closed sector $\mathcal{S}(\theta, \Theta)$ with $\Theta \in [0, \pi)$ is a convex cone:
if $z_1, z_2 \in \mathcal{S}(\theta, \Theta)$ and $a, b \ge 0$, then
$a z_1 + b z_2 \in \mathcal{S}(\theta, \Theta)$. -/
theorem closedSector_cone_comb {θ Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘπ : Θ < Real.pi)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedSector θ Θ) (hz₂ : z₂ ∈ closedSector θ Θ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a : ℂ) * z₁ + (b : ℂ) * z₂ ∈ closedSector θ Θ := by
  rw [mem_closedSector_iff hΘ0 hΘπ] at hz₁ hz₂ ⊢
  have hcos : 0 ≤ Real.cos (Θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * ((a : ℂ) * z₁ + (b : ℂ) * z₂) =
      (a : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z₁) +
      (b : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z₂) := by ring
  have hre_rot : (Complex.exp (-(θ : ℂ) * Complex.I) * ((a : ℂ) * z₁ + (b : ℂ) * z₂)).re =
      a * (Complex.exp (-(θ : ℂ) * Complex.I) * z₁).re +
      b * (Complex.exp (-(θ : ℂ) * Complex.I) * z₂).re := by
    simp only [hrot, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre_rot]
  calc ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ * Real.cos (Θ / 2)
      ≤ (‖(a : ℂ) * z₁‖ + ‖(b : ℂ) * z₂‖) * Real.cos (Θ / 2) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hcos
    _ = a * (‖z₁‖ * Real.cos (Θ / 2)) + b * (‖z₂‖ * Real.cos (Θ / 2)) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        ring
    _ ≤ a * (Complex.exp (-(θ : ℂ) * Complex.I) * z₁).re +
        b * (Complex.exp (-(θ : ℂ) * Complex.I) * z₂).re :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)

/-- Component inequalities for a vector $w \in \mathcal{S}(\theta, \Theta)$ when
$\Theta \in [0, \pi)$: writing $e^{-i\theta} w = u + i v$, we have
$u \ge \|w\| \cos(\Theta / 2)$ and $|v| \le \tan(\Theta / 2) u$. -/
theorem closedSector_rotated_coords {θ Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘπ : Θ < Real.pi)
    {w : ℂ} (hw : w ∈ closedSector θ Θ) :
    ‖w‖ * Real.cos (Θ / 2) ≤ (Complex.exp (-(θ : ℂ) * Complex.I) * w).re ∧
    |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| ≤
      Real.tan (Θ / 2) * (Complex.exp (-(θ : ℂ) * Complex.I) * w).re := by
  have hre : ‖w‖ * Real.cos (Θ / 2) ≤ (Complex.exp (-(θ : ℂ) * Complex.I) * w).re :=
    (mem_closedSector_iff hΘ0 hΘπ w).mp hw
  refine ⟨hre, ?_⟩
  rcases hw with ⟨r, ψ, hr0, hψ, rfl⟩
  let z := (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
  have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * z =
      (r : ℂ) * Complex.exp (((ψ - θ : ℝ) : ℂ) * Complex.I) := by
    simp only [z, ← mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have him : |(Complex.exp (-(θ : ℂ) * Complex.I) * z).im| = r * |Real.sin (ψ - θ)| := by
    rw [hrot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_mul, add_zero,
      abs_mul, abs_of_nonneg hr0]
  have hre' : (Complex.exp (-(θ : ℂ) * Complex.I) * z).re = r * Real.cos (ψ - θ) := by
    rw [hrot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  rw [him, hre']
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_le : |Real.sin (ψ - θ)| ≤ Real.sin (Θ / 2) := by
    rcases le_total 0 (ψ - θ) with hnonneg | hnonpos
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg
        (by linarith [abs_of_nonneg hnonneg]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by rwa [abs_of_nonneg hnonneg] at hψ)
    · rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hnonpos
        (by linarith [abs_of_nonpos hnonpos])), ← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by rwa [abs_of_nonpos hnonpos] at hψ)
  have hcos_ge : Real.cos (Θ / 2) ≤ Real.cos (ψ - θ) := by
    rw [← Real.cos_abs (ψ - θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hψ
  calc r * |Real.sin (ψ - θ)|
      ≤ r * Real.sin (Θ / 2) := mul_le_mul_of_nonneg_left hsin_le hr0
    _ = r * (Real.tan (Θ / 2) * Real.cos (Θ / 2)) := by
        rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
    _ ≤ r * (Real.tan (Θ / 2) * Real.cos (ψ - θ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_ge ?_) hr0
        exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
    _ = Real.tan (Θ / 2) * (r * Real.cos (ψ - θ)) := by ring

/-! ### 2. Lemma 5 (`lem:cone`): Curves with Tangent in a Cone -/

/-- Hypothesis bundle for a Lipschitz curve $\gamma : \mathbb{R} \to \mathbb{C}$ whose derivative
lies a.e. in $\mathcal{S}(\theta, \Theta)$ with speed bounded below by $m > 0$ (Lemma 5). -/
structure ConeCurveData (γ : ℝ → ℂ) (θ Θ m : ℝ) where
  /-- Global Lipschitz constant of $\gamma$. -/
  L : ℝ≥0
  lip : LipschitzWith L γ
  hΘ0 : 0 ≤ Θ
  hΘπ : Θ < Real.pi
  hm : 0 < m
  ae_deriv_mem : ∀ᵐ x : ℝ, deriv γ x ∈ closedSector θ Θ
  ae_deriv_norm : ∀ᵐ x : ℝ, m ≤ ‖deriv γ x‖

private noncomputable def coneRotU (γ : ℝ → ℂ) (θ : ℝ) (x : ℝ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * γ x).re

private noncomputable def coneRotV (γ : ℝ → ℂ) (θ : ℝ) (x : ℝ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * γ x).im

private lemma coneRotU_lipschitz {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m) :
    LipschitzWith h.L (coneRotU γ θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, coneRotU, coneRotU, ← Complex.sub_re, ← mul_sub]
  calc |((Complex.exp (-(θ : ℂ) * Complex.I) * (γ x - γ y))).re|
      ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (γ x - γ y)‖ := Complex.abs_re_le_norm _
    _ = ‖γ x - γ y‖ := by
        have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ (h.L : ℝ) * |x - y| := by simpa [Complex.dist_eq, Real.dist_eq] using h.lip.dist_le_mul x y

private lemma coneRotV_lipschitz {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m) :
    LipschitzWith h.L (coneRotV γ θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, coneRotV, coneRotV, ← Complex.sub_im, ← mul_sub]
  calc |((Complex.exp (-(θ : ℂ) * Complex.I) * (γ x - γ y))).im|
      ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (γ x - γ y)‖ := Complex.abs_im_le_norm _
    _ = ‖γ x - γ y‖ := by
        have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ (h.L : ℝ) * |x - y| := by simpa [Complex.dist_eq, Real.dist_eq] using h.lip.dist_le_mul x y

private lemma ae_deriv_coneRotUV {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m) :
    ∀ᵐ x : ℝ,
      deriv (coneRotU γ θ) x = (Complex.exp (-(θ : ℂ) * Complex.I) * deriv γ x).re ∧
      deriv (coneRotV γ θ) x = (Complex.exp (-(θ : ℂ) * Complex.I) * deriv γ x).im ∧
      m * Real.cos (Θ / 2) ≤ deriv (coneRotU γ θ) x ∧
      |deriv (coneRotV γ θ) x| ≤ Real.tan (Θ / 2) * deriv (coneRotU γ θ) x := by
  have hΘ0 := h.hΘ0
  have hΘπ := h.hΘπ
  filter_upwards [h.lip.ae_differentiableAt, h.ae_deriv_mem, h.ae_deriv_norm] with
    x hdiff hmem hnorm
  have hdγ : HasDerivAt γ (deriv γ x) x := hdiff.hasDerivAt
  have hrot : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(θ : ℂ) * Complex.I) * γ t)
      (Complex.exp (-(θ : ℂ) * Complex.I) * deriv γ x) x :=
    hdγ.const_mul _
  have hu : HasDerivAt (coneRotU γ θ) (Complex.exp (-(θ : ℂ) * Complex.I) * deriv γ x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hrot
  have hv : HasDerivAt (coneRotV γ θ) (Complex.exp (-(θ : ℂ) * Complex.I) * deriv γ x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hrot
  obtain ⟨hre_ge, him_le⟩ := closedSector_rotated_coords hΘ0 hΘπ hmem
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨hu.deriv, hv.deriv, ?_, ?_⟩
  · rw [hu.deriv]
    exact (mul_le_mul_of_nonneg_right hnorm hcos_pos.le).trans hre_ge
  · rw [hu.deriv, hv.deriv]
    exact him_le

private lemma coneRotU_sub_ge {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m)
    {x y : ℝ} (hyx : y ≤ x) :
    m * Real.cos (Θ / 2) * (x - y) ≤ coneRotU γ θ x - coneRotU γ θ y := by
  have hu_ac : AbsolutelyContinuousOnInterval (coneRotU γ θ) y x :=
    (coneRotU_lipschitz h).lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc : ∫ t in y..x, deriv (coneRotU γ θ) t = coneRotU γ θ x - coneRotU γ θ y :=
    hu_ac.integral_deriv_eq_sub
  rw [← hftc, intervalIntegral.integral_of_le hyx]
  have hconst : ∫ _ in Set.Ioc y x, m * Real.cos (Θ / 2) = m * Real.cos (Θ / 2) * (x - y) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hyx), mul_comm]
  rw [← hconst]
  refine integral_mono_ae (integrableOn_const (by simp))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).mp hu_ac.intervalIntegrable_deriv) ?_
  filter_upwards [ae_restrict_of_ae (ae_deriv_coneRotUV h)] with t ht
  exact ht.2.2.1

/-- **Lemma 5(i) (`lem:cone`)**: For every $x, y \in \mathbb{R}$,
$|\gamma(x) - \gamma(y)| \ge m \cos(\Theta / 2) |x - y|$; in particular $\gamma$ is injective. -/
theorem ConeCurveData.bilipschitz {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m)
    (x y : ℝ) :
    m * Real.cos (Θ / 2) * |x - y| ≤ ‖γ x - γ y‖ := by
  have hu_le : |coneRotU γ θ x - coneRotU γ θ y| ≤ ‖γ x - γ y‖ := by
    rw [coneRotU, coneRotU, ← Complex.sub_re, ← mul_sub]
    calc |((Complex.exp (-(θ : ℂ) * Complex.I) * (γ x - γ y))).re|
        ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (γ x - γ y)‖ := Complex.abs_re_le_norm _
      _ = ‖γ x - γ y‖ := by
          have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    calc m * Real.cos (Θ / 2) * (x - y)
        ≤ coneRotU γ θ x - coneRotU γ θ y := coneRotU_sub_ge h hyx
      _ ≤ |coneRotU γ θ x - coneRotU γ θ y| := le_abs_self _
      _ ≤ ‖γ x - γ y‖ := hu_le
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    calc m * Real.cos (Θ / 2) * (y - x)
        ≤ coneRotU γ θ y - coneRotU γ θ x := coneRotU_sub_ge h hxy
      _ ≤ |coneRotU γ θ y - coneRotU γ θ x| := le_abs_self _
      _ ≤ ‖γ y - γ x‖ := by
          rw [abs_sub_comm, norm_sub_rev] at hu_le
          exact hu_le
      _ = ‖γ x - γ y‖ := norm_sub_rev _ _

/-- Injectivity of $\gamma$ from Lemma 5(i). -/
theorem ConeCurveData.injective {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m) :
    Function.Injective γ := by
  have hΘ0 := h.hΘ0
  have hΘπ := h.hΘπ
  intro x y hxy
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hmc_pos : 0 < m * Real.cos (Θ / 2) := mul_pos h.hm hcos_pos
  have h0 := h.bilipschitz x y
  rw [hxy, sub_self, norm_zero] at h0
  have habs0 : |x - y| ≤ 0 := nonpos_of_mul_nonpos_right h0 hmc_pos
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

private lemma coneRotU_bijective {γ : ℝ → ℂ} {θ Θ m : ℝ} (h : ConeCurveData γ θ Θ m) :
    Function.Bijective (coneRotU γ θ) := by
  have hΘ0 := h.hΘ0
  have hΘπ := h.hΘπ
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hmc_pos : 0 < m * Real.cos (Θ / 2) := mul_pos h.hm hcos_pos
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have h1 := coneRotU_sub_ge h hlt.le
      have hpos : 0 < m * Real.cos (Θ / 2) * (y - x) := mul_pos hmc_pos (sub_pos.mpr hlt)
      linarith
    · rfl
    · have h1 := coneRotU_sub_ge h hgt.le
      have hpos : 0 < m * Real.cos (Θ / 2) * (x - y) := mul_pos hmc_pos (sub_pos.mpr hgt)
      linarith
  · intro s
    let c := m * Real.cos (Θ / 2)
    have hc : 0 < c := hmc_pos
    let a : ℝ := min 0 ((s - coneRotU γ θ 0) / c - 1)
    let b : ℝ := max 0 ((s - coneRotU γ θ 0) / c + 1)
    have ha0 : a ≤ 0 := min_le_left _ _
    have hb0 : 0 ≤ b := le_max_left _ _
    have ha_le : coneRotU γ θ a ≤ s := by
      have h1 := coneRotU_sub_ge h ha0
      have ha1 : a + 1 ≤ (s - coneRotU γ θ 0) / c := by
        linarith [min_le_right (0 : ℝ) ((s - coneRotU γ θ 0) / c - 1)]
      have h2 : (a + 1) * c ≤ s - coneRotU γ θ 0 := (le_div_iff₀ hc).mp ha1
      nlinarith
    have hb_ge : s ≤ coneRotU γ θ b := by
      have h1 := coneRotU_sub_ge h hb0
      have hb1 : (s - coneRotU γ θ 0) / c ≤ b - 1 := by
        linarith [le_max_right (0 : ℝ) ((s - coneRotU γ θ 0) / c + 1)]
      have h2 : s - coneRotU γ θ 0 ≤ (b - 1) * c := (div_le_iff₀ hc).mp hb1
      nlinarith
    have hab : a ≤ b := ha0.trans hb0
    have hmem : s ∈ Set.Icc (coneRotU γ θ a) (coneRotU γ θ b) := ⟨ha_le, hb_ge⟩
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc hab (coneRotU_lipschitz h).continuous.continuousOn hmem
    exact ⟨x, hx⟩

/-- **Lemma 5(ii) (`lem:cone`)**: $\Gamma = \gamma(\mathbb{R})$ is a rotated Lipschitz graph with
constant at most $\tan(\Theta / 2)$. -/
theorem ConeCurveData.isRotatedLipschitzGraph {γ : ℝ → ℂ} {θ Θ m : ℝ}
    (h : ConeCurveData γ θ Θ m) :
    IsRotatedLipschitzGraph (Real.tan (Θ / 2)) (Set.range γ) := by
  have hΘ0 := h.hΘ0
  have hΘπ := h.hΘπ
  let u := coneRotU γ θ
  let v := coneRotV γ θ
  let e := Equiv.ofBijective u (coneRotU_bijective h)
  let φ : ℝ → ℝ := v ∘ e.symm
  have htan_nonneg : 0 ≤ Real.tan (Θ / 2) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  let Lφ : ℝ≥0 := Real.toNNReal (Real.tan (Θ / 2))
  have hφ_lip : LipschitzWith Lφ φ := by
    refine LipschitzWith.of_dist_le_mul fun s s' ↦ ?_
    rw [Real.coe_toNNReal _ htan_nonneg, Real.dist_eq, Real.dist_eq]
    have hcos_pos : 0 < Real.cos (Θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hlip_pair : ∀ x x' : ℝ, |v x - v x'| ≤ Real.tan (Θ / 2) * |u x - u x'| := by
      suffices hordered : ∀ x x' : ℝ, x' ≤ x → |v x - v x'| ≤ Real.tan (Θ / 2) * (u x - u x') by
        intro x x'
        rcases le_total x' x with hxx' | hx'x
        · have hsub : 0 ≤ u x - u x' :=
            (mul_nonneg (mul_nonneg h.hm.le hcos_pos.le) (sub_nonneg.mpr hxx')).trans
              (coneRotU_sub_ge h hxx')
          rw [abs_of_nonneg hsub]
          exact hordered x x' hxx'
        · have hsub : 0 ≤ u x' - u x :=
            (mul_nonneg (mul_nonneg h.hm.le hcos_pos.le) (sub_nonneg.mpr hx'x)).trans
              (coneRotU_sub_ge h hx'x)
          rw [abs_sub_comm (v x) (v x'), abs_sub_comm (u x) (u x'), abs_of_nonneg hsub]
          exact hordered x' x hx'x
      intro x x' hxx'
      have hv_ac : AbsolutelyContinuousOnInterval v x' x :=
        (coneRotV_lipschitz h).lipschitzOnWith.absolutelyContinuousOnInterval
      have hu_ac : AbsolutelyContinuousOnInterval u x' x :=
        (coneRotU_lipschitz h).lipschitzOnWith.absolutelyContinuousOnInterval
      rw [← hv_ac.integral_deriv_eq_sub, ← hu_ac.integral_deriv_eq_sub,
        intervalIntegral.integral_of_le hxx', intervalIntegral.integral_of_le hxx',
        ← integral_const_mul]
      calc ‖∫ t in Set.Ioc x' x, deriv v t‖
          ≤ ∫ t in Set.Ioc x' x, ‖deriv v t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioc x' x, Real.tan (Θ / 2) * deriv u t := by
            refine integral_mono_ae
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxx').mp
                hv_ac.intervalIntegrable_deriv).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hxx').mp
                hu_ac.intervalIntegrable_deriv).const_mul _) ?_
            filter_upwards [ae_restrict_of_ae (ae_deriv_coneRotUV h)] with t ht
            simpa [Real.norm_eq_abs] using ht.2.2.2
    have h1 := hlip_pair (e.symm s) (e.symm s')
    have hus : u (e.symm s) = s := e.apply_symm_apply s
    have hus' : u (e.symm s') = s' := e.apply_symm_apply s'
    simpa only [φ, Function.comp_apply, hus, hus'] using h1
  refine ⟨θ, φ, Lφ, ?_, hφ_lip, ?_⟩
  · rw [Real.coe_toNNReal _ htan_nonneg]
  · ext z
    simp only [rotatedLipschitzGraphSet_def, lipschitzGraphSet_def, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(u x : ℂ) + Complex.I * (φ (u x) : ℂ), ⟨u x, rfl⟩, ?_⟩
      have hφux : φ (u x) = v x := by
        simp only [φ, Function.comp_apply]
        congr 1
        exact e.symm_apply_apply x
      rw [hφux]
      have huv : (u x : ℂ) + Complex.I * (v x : ℂ) =
          Complex.exp (-(θ : ℂ) * Complex.I) * γ x := by
        simp only [u, v, coneRotU, coneRotV]
        rw [mul_comm Complex.I, Complex.re_add_im]
      rw [huv, ← mul_assoc, ← Complex.exp_add]
      simp
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨e.symm s, ?_⟩
      have hus : u (e.symm s) = s := e.apply_symm_apply s
      have huv : (s : ℂ) + Complex.I * (φ s : ℂ) =
          Complex.exp (-(θ : ℂ) * Complex.I) * γ (e.symm s) := by
        calc (s : ℂ) + Complex.I * (φ s : ℂ)
            = (u (e.symm s) : ℂ) + Complex.I * (v (e.symm s) : ℂ) := by rw [hus]; rfl
          _ = Complex.exp (-(θ : ℂ) * Complex.I) * γ (e.symm s) := by
              simp only [u, v, coneRotU, coneRotV]
              rw [mul_comm Complex.I, Complex.re_add_im]
      rw [huv, ← mul_assoc, ← Complex.exp_add]
      simp

/-- **Lemma 5(iii) (`lem:cone`, `ℝ≥0∞` form)**: For every weight
$F : \mathbb{C} \to \mathbb{R}_{\ge 0\infty}$,
$\int^-_{z \in \gamma(\mathbb{R})} F(z)\,d\sigma(z) =
\int^-_{x \in \mathbb{R}} \|\gamma'(x)\|_e F(\gamma(x))\,dx$. -/
theorem ConeCurveData.lintegral_arcLength {γ : ℝ → ℂ} {θ Θ m : ℝ}
    (h : ConeCurveData γ θ Θ m) (F : ℂ → ℝ≥0∞) :
    (∫⁻ z in Set.range γ, F z ∂Complex.curveArcLengthMeasure (Set.range γ)) =
      ∫⁻ x : ℝ, ‖deriv γ x‖ₑ * F (γ x) := by
  rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict_of_subset Subset.rfl,
    ← Set.image_univ]
  have harea := h.lip.lintegral_image_eq_lintegral_normDet_fderiv_mul
    MeasurableSet.univ h.injective.injOn F
  rw [setLIntegral_univ, Module.finrank_self, MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    at harea
  rw [harea]
  refine lintegral_congr fun x ↦ ?_
  have hdet : (fderiv ℝ γ x).normDet = ‖deriv γ x‖ := by
    rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe, deriv]
  rw [hdet, ofReal_norm]

/-- **Lemma 5(iii) (`lem:cone`, Bochner integral form)**: For every integrable
$F : \mathbb{C} \to \mathbb{C}$ with respect to $\sigma_\Gamma$,
$\int_{z \in \Gamma} F(z)\,d\sigma(z) =
\int_{x \in \mathbb{R}} \|\gamma'(x)\| \cdot F(\gamma(x))\,dx$. -/
theorem ConeCurveData.integral_arcLength {γ : ℝ → ℂ} {θ Θ m : ℝ}
    (h : ConeCurveData γ θ Θ m) {F : ℂ → ℂ}
    (hF_meas : AEStronglyMeasurable F (Complex.curveArcLengthMeasure (Set.range γ)))
    (_hF_int : Integrable F (Complex.curveArcLengthMeasure (Set.range γ))) :
    (∫ z, F z ∂Complex.curveArcLengthMeasure (Set.range γ)) =
      ∫ x : ℝ, (‖deriv γ x‖ : ℂ) * F (γ x) := by
  set μ := Complex.curveArcLengthMeasure (Set.range γ)
  let ν := volume.withDensity (fun x : ℝ ↦ ‖deriv γ x‖ₑ)
  have hmap : Measure.map γ ν = μ := by
    ext E hE
    rw [Measure.map_apply h.lip.continuous.measurable hE,
      withDensity_apply _ (h.lip.continuous.measurable hE)]
    have h1 := h.lintegral_arcLength (E.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)))
    have hrange_meas : MeasurableSet (Set.range γ) := by
      have heq : Set.range γ = ⋃ N : ℕ, γ '' Set.Icc (-(N : ℝ)) N := by
        ext z; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨N, hN⟩ := exists_nat_ge |x|
          exact ⟨N, x, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩, rfl⟩
        · rintro ⟨_, x, _, rfl⟩; exact ⟨x, rfl⟩
      rw [heq]
      exact MeasurableSet.iUnion fun N ↦
        (isCompact_Icc.image h.lip.continuous).isClosed.measurableSet
    have hleft : (∫⁻ z in Set.range γ, E.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) z ∂μ) = μ E := by
      rw [setLIntegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]
      change ((μH[1] : Measure ℂ).restrict (Set.range γ)) (E ∩ Set.range γ) =
        ((μH[1] : Measure ℂ).restrict (Set.range γ)) E
      rw [Measure.restrict_apply (hE.inter hrange_meas), Measure.restrict_apply hE,
        Set.inter_assoc, Set.inter_self]
    have hright : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * E.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (γ x)) =
        ∫⁻ x in γ ⁻¹' E, ‖deriv γ x‖ₑ := by
      rw [← lintegral_indicator (h.lip.continuous.measurable hE)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ γ ⁻¹' E
      · have hx' : γ x ∈ E := hx
        simp [hx, hx']
      · have hx' : γ x ∉ E := hx
        simp [hx, hx']
    rw [hleft, hright] at h1
    exact h1.symm
  change ∫ z, F z ∂μ = ∫ x : ℝ, (‖deriv γ x‖ : ℂ) * F (γ x)
  rw [← hmap, integral_map h.lip.continuous.aemeasurable (hmap ▸ hF_meas),
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_deriv γ).eNorm.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Complex.real_smul]

/-! ### 3. Lemma 6 (`lem:angle`): Visual Angle of $[-1, 1]$ from
$\lambda \in \mathbb{C} \setminus [-1, 1]$ -/

/-- The real segment $[-1, 1] \subseteq \mathbb{C}$. -/
@[expose] def realUnitSegment : Set ℂ :=
  Complex.ofReal '' Set.Icc (-1 : ℝ) 1

/-- Visual angle $\omega(\lambda) = \angle(\lambda - 1, \lambda + 1) \in [0, \pi]$ under which
$[-1, 1]$ is seen from $\lambda$ (Section 3, line 588). -/
@[expose] noncomputable def visualAngle (lam : ℂ) : ℝ :=
  InnerProductGeometry.angle (lam - 1) (lam + 1)

theorem visualAngle_nonneg (lam : ℂ) : 0 ≤ visualAngle lam :=
  InnerProductGeometry.angle_nonneg _ _

theorem visualAngle_le_pi (lam : ℂ) : visualAngle lam ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- For $\lambda \in \mathbb{C} \setminus [-1, 1]$, both $\lambda - 1$ and $\lambda + 1$ are
nonzero, and neither is a negative scalar multiple of the other (Lemma 6, preamble). -/
theorem sub_one_add_one_properties {lam : ℂ} (hlam : lam ∉ realUnitSegment) :
    lam - 1 ≠ 0 ∧ lam + 1 ≠ 0 ∧ ∀ c : ℝ, 0 < c → lam + 1 ≠ -(c : ℂ) * (lam - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hlam
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    have : lam = 1 := sub_eq_zero.mp h
    simpa using this.symm
  · intro h
    apply hlam
    refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
    have : lam = -1 := eq_neg_of_add_eq_zero_left h
    simpa using this.symm
  · intro c hc heq
    have hc1 : (c : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by linarith : c + 1 ≠ 0)
    have hlam_eq : lam = (((c - 1) / (c + 1) : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff hc1]
      linear_combination heq
    apply hlam
    refine ⟨(c - 1) / (c + 1), ⟨?_, ?_⟩, hlam_eq.symm⟩
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith

/-- **Lemma 6(ii) (`lem:angle`)**: For $\lambda \in \mathbb{C} \setminus [-1, 1]$,
$\cos\omega(\lambda) = \frac{\|\lambda\|^2 - 1}{\|\lambda - 1\| \|\lambda + 1\|}$. -/
theorem cos_visualAngle {lam : ℂ} (_hlam : lam ∉ realUnitSegment) :
    Real.cos (visualAngle lam) = (‖lam‖ ^ 2 - 1) / (‖lam - 1‖ * ‖lam + 1‖) := by
  rw [visualAngle, InnerProductGeometry.cos_angle]
  congr 1
  simp only [Complex.inner, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero, Complex.add_re, Complex.add_im, add_zero, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Strict inequality $\omega(\lambda) < \pi$ for $\lambda \in \mathbb{C} \setminus [-1, 1]$. -/
theorem visualAngle_lt_pi {lam : ℂ} (hlam : lam ∉ realUnitSegment) :
    visualAngle lam < Real.pi := by
  obtain ⟨_, _, hopp⟩ := sub_one_add_one_properties hlam
  by_contra hge
  have heq_pi : visualAngle lam = Real.pi := le_antisymm (visualAngle_le_pi lam) (not_lt.mp hge)
  rw [visualAngle, InnerProductGeometry.angle_eq_pi_iff] at heq_pi
  rcases heq_pi with ⟨_, r, hr_neg, hr_eq⟩
  exact hopp (-r) (neg_pos.mpr hr_neg) (by
    have h1 : (r : ℝ) • (lam - 1) = -((-r : ℝ) : ℂ) * (lam - 1) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [← h1]
    exact hr_eq)

/-- **Lemma 6(ii) characterization**: For $\lambda \in \mathbb{C} \setminus [-1, 1]$,
$\omega(\lambda) < \pi / 2 \iff 1 < \|\lambda\|$. -/
theorem visualAngle_lt_pi_div_two_iff {lam : ℂ} (hlam : lam ∉ realUnitSegment) :
    visualAngle lam < Real.pi / 2 ↔ 1 < ‖lam‖ := by
  obtain ⟨h1, h2, _⟩ := sub_one_add_one_properties hlam
  have hden : 0 < ‖lam - 1‖ * ‖lam + 1‖ := mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
  have hcos_pos_iff : 0 < Real.cos (visualAngle lam) ↔ visualAngle lam < Real.pi / 2 := by
    constructor
    · intro hcos
      by_contra hge
      push Not at hge
      have hle := Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [visualAngle_le_pi lam])
      linarith
    · intro hlt
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [visualAngle_nonneg lam], hlt⟩
  rw [← hcos_pos_iff, cos_visualAngle hlam, div_pos_iff_of_pos_right hden]
  constructor
  · intro hsq
    nlinarith [norm_nonneg lam]
  · intro h1lt
    nlinarith

/-- **Lemma 6(i) (`lem:angle`)**: For $\lambda \in \mathbb{C} \setminus [-1, 1]$, the image segment
$\{\lambda - a : a \in [-1, 1]\}$ is contained in a closed sector of opening $\omega(\lambda)$. -/
theorem exists_bisector_segment_subset_closedSector {lam : ℂ} (hlam : lam ∉ realUnitSegment) :
    ∃ θ : ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1, lam - (a : ℂ) ∈ closedSector θ (visualAngle lam) := by
  obtain ⟨h1, h2, hopp⟩ := sub_one_add_one_properties hlam
  let z₁ : ℂ := lam - 1
  let z₂ : ℂ := lam + 1
  have hz1_ne : z₁ ≠ 0 := h1
  have hz2_ne : z₂ ≠ 0 := h2
  let u₁ : ℂ := ((‖z₁‖⁻¹ : ℝ) : ℂ) * z₁
  let u₂ : ℂ := ((‖z₂‖⁻¹ : ℝ) : ℂ) * z₂
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz1_ne)]
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz2_ne)]
  have hz1_polar : z₁ = (‖z₁‖ : ℂ) * u₁ := by
    simp only [u₁, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz1_ne), Complex.ofReal_one, one_mul]
  have hz2_polar : z₂ = (‖z₂‖ : ℂ) * u₂ := by
    simp only [u₂, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz2_ne), Complex.ofReal_one, one_mul]
  have hmid_ne : u₁ + u₂ ≠ 0 := by
    intro h0
    have hu2 : u₂ = -u₁ := eq_neg_of_add_eq_zero_right h0
    have heq : lam + 1 = -(((‖z₂‖ * ‖z₁‖⁻¹ : ℝ) : ℂ) * (lam - 1)) := by
      change z₂ = -(((‖z₂‖ * ‖z₁‖⁻¹ : ℝ) : ℂ) * z₁)
      conv_lhs => rw [hz2_polar, hu2]
      simp only [u₁]; push_cast; ring
    rw [← neg_mul] at heq
    exact hopp (‖z₂‖ * ‖z₁‖⁻¹)
      (mul_pos (norm_pos_iff.mpr hz2_ne) (inv_pos.mpr (norm_pos_iff.mpr hz1_ne))) heq
  let θ : ℝ := Complex.arg (u₁ + u₂)
  refine ⟨θ, ?_⟩
  have hω0 : 0 ≤ visualAngle lam := visualAngle_nonneg lam
  have hωπ : visualAngle lam < Real.pi := visualAngle_lt_pi hlam
  have hcos_eq : Real.cos (visualAngle lam) = (u₁ * starRingEnd ℂ u₂).re := by
    rw [visualAngle, InnerProductGeometry.cos_angle]
    simp only [u₁, u₂, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
    have hden : ‖z₁‖ * ‖z₂‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hz1_ne) (norm_ne_zero_iff.mpr hz2_ne)
    change ((lam + 1).re * (lam - 1).re - (lam + 1).im * -(lam - 1).im) / (‖z₁‖ * ‖z₂‖) =
      ‖z₁‖⁻¹ * (lam - 1).re * (‖z₂‖⁻¹ * (lam + 1).re) -
      ‖z₁‖⁻¹ * (lam - 1).im * -(‖z₂‖⁻¹ * (lam + 1).im)
    field_simp [hden]
  have hmid_norm_sq : ‖u₁ + u₂‖ ^ 2 = 2 * (1 + Real.cos (visualAngle lam)) := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
      hu₁_norm, hu₂_norm, hcos_eq]
    ring
  have hcos_half_pos : 0 < Real.cos (visualAngle lam / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hmid_norm : ‖u₁ + u₂‖ = 2 * Real.cos (visualAngle lam / 2) := by
    have hcos_dbl : Real.cos (visualAngle lam) = 2 * Real.cos (visualAngle lam / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (visualAngle lam / 2)
      ring_nf at this ⊢
      linarith
    have hsq : (2 * Real.cos (visualAngle lam / 2)) ^ 2 = ‖u₁ + u₂‖ ^ 2 := by
      rw [hmid_norm_sq, hcos_dbl]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq.symm
  have hpolar : Complex.exp (-(θ : ℂ) * Complex.I) * (u₁ + u₂) = (‖u₁ + u₂‖ : ℂ) := by
    have hp := Complex.norm_mul_exp_arg_mul_I (u₁ + u₂)
    calc Complex.exp (-(θ : ℂ) * Complex.I) * (u₁ + u₂)
        = Complex.exp (-(θ : ℂ) * Complex.I) *
            ((‖u₁ + u₂‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [hp]
      _ = (‖u₁ + u₂‖ : ℂ) *
            (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          ring
      _ = (‖u₁ + u₂‖ : ℂ) := by
          rw [← Complex.exp_add]; simp
  have hsum_re : ((Complex.exp (-(θ : ℂ) * Complex.I) * u₁).re +
      (Complex.exp (-(θ : ℂ) * Complex.I) * u₂).re) = 2 * Real.cos (visualAngle lam / 2) := by
    rw [← Complex.add_re, ← mul_add, hpolar, Complex.ofReal_re, hmid_norm]
  have him_sum : ((Complex.exp (-(θ : ℂ) * Complex.I) * u₁).im +
      (Complex.exp (-(θ : ℂ) * Complex.I) * u₂).im) = 0 := by
    rw [← Complex.add_im, ← mul_add, hpolar, Complex.ofReal_im]
  have hre_eq : (Complex.exp (-(θ : ℂ) * Complex.I) * u₁).re =
      (Complex.exp (-(θ : ℂ) * Complex.I) * u₂).re := by
    let w₁ := Complex.exp (-(θ : ℂ) * Complex.I) * u₁
    let w₂ := Complex.exp (-(θ : ℂ) * Complex.I) * u₂
    have hw1_n : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
      have : ‖w₁‖ = 1 := by
        have h1' : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [show w₁ = Complex.exp (-(θ : ℂ) * Complex.I) * u₁ from rfl, norm_mul, h1',
          Complex.norm_exp_ofReal_mul_I, hu₁_norm, one_mul]
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) this
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linear_combination hsq
    have hw2_n : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
      have : ‖w₂‖ = 1 := by
        have h1' : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [show w₂ = Complex.exp (-(θ : ℂ) * Complex.I) * u₂ from rfl, norm_mul, h1',
          Complex.norm_exp_ofReal_mul_I, hu₂_norm, one_mul]
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) this
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linear_combination hsq
    have him' : w₂.im = -w₁.im := eq_neg_of_add_eq_zero_right him_sum
    have hre_sq : w₁.re ^ 2 = w₂.re ^ 2 := by
      rw [him', neg_sq] at hw2_n
      linarith
    have hsum' : w₁.re + w₂.re = 2 * Real.cos (visualAngle lam / 2) := hsum_re
    have hpos_sum : 0 < w₁.re + w₂.re := by linarith
    nlinarith
  have hz₁_mem : z₁ ∈ closedSector θ (visualAngle lam) := by
    rw [mem_closedSector_iff hω0 hωπ]
    have h1' : (Complex.exp (-(θ : ℂ) * Complex.I) * z₁).re =
        ‖z₁‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * u₁).re := by
      conv_lhs => rw [hz1_polar]
      rw [← mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [h1']
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith
  have hz₂_mem : z₂ ∈ closedSector θ (visualAngle lam) := by
    rw [mem_closedSector_iff hω0 hωπ]
    have h2' : (Complex.exp (-(θ : ℂ) * Complex.I) * z₂).re =
        ‖z₂‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * u₂).re := by
      conv_lhs => rw [hz2_polar]
      rw [← mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [h2']
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith
  intro a ha
  have hconv : lam - (a : ℂ) = (((1 + a) / 2 : ℝ) : ℂ) * z₁ + (((1 - a) / 2 : ℝ) : ℂ) * z₂ := by
    simp only [z₁, z₂]; push_cast; ring
  rw [hconv]
  exact closedSector_cone_comb hω0 hωπ hz₁_mem hz₂_mem
    (by linarith [ha.1]) (by linarith [ha.2])

/-- **Lemma 6(iii) (`lem:angle`)**: Symmetries $\omega(\bar\lambda) = \omega(\lambda)$ and
$\omega(-\bar\lambda) = \omega(\lambda)$. -/
theorem visualAngle_conj (lam : ℂ) : visualAngle (starRingEnd ℂ lam) = visualAngle lam := by
  simp only [visualAngle, InnerProductGeometry.angle, Complex.inner]
  congr 1
  have h1 : ‖starRingEnd ℂ lam - 1‖ = ‖lam - 1‖ := by
    rw [← Complex.norm_conj]; simp
  have h2 : ‖starRingEnd ℂ lam + 1‖ = ‖lam + 1‖ := by
    rw [← Complex.norm_conj]; simp
  rw [h1, h2]
  simp only [Complex.sub_re, Complex.conj_re, Complex.one_re, Complex.sub_im, Complex.conj_im,
    Complex.one_im, sub_zero, Complex.add_re, Complex.add_im, add_zero, Complex.mul_re]
  ring

theorem visualAngle_neg_conj (lam : ℂ) : visualAngle (-starRingEnd ℂ lam) = visualAngle lam := by
  simp only [visualAngle, InnerProductGeometry.angle, Complex.inner]
  congr 1
  have h1 : ‖-starRingEnd ℂ lam - 1‖ = ‖lam + 1‖ := by
    have : -starRingEnd ℂ lam - 1 = -(starRingEnd ℂ (lam + 1)) := by simp; ring
    rw [this, norm_neg, Complex.norm_conj]
  have h2 : ‖-starRingEnd ℂ lam + 1‖ = ‖lam - 1‖ := by
    have : -starRingEnd ℂ lam + 1 = -(starRingEnd ℂ (lam - 1)) := by simp; ring
    rw [this, norm_neg, Complex.norm_conj]
  rw [h1, h2, mul_comm ‖lam + 1‖ ‖lam - 1‖]
  simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.one_re,
    Complex.sub_im, Complex.neg_im, Complex.conj_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero, Complex.mul_re]
  ring

/-- **Lemma 6(iv) (`lem:angle`)**: If $\lambda \in \mathbb{C} \setminus [-1, 1]$ satisfies
$\mathrm{Im}\,\lambda \ge 0$, then
$\omega(\lambda) = \arg(\lambda - 1) - \arg(\lambda + 1)$, with both arguments in $[0, \pi]$. -/
theorem visualAngle_eq_arg_sub_arg {lam : ℂ} (hlam : lam ∉ realUnitSegment) (him : 0 ≤ lam.im) :
    visualAngle lam = Complex.arg (lam - 1) - Complex.arg (lam + 1) ∧
    Complex.arg (lam - 1) ∈ Set.Icc (0 : ℝ) Real.pi ∧
    Complex.arg (lam + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
  obtain ⟨h1, h2, _⟩ := sub_one_add_one_properties hlam
  have harg1 : Complex.arg (lam - 1) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Complex.arg_nonneg_iff.mpr (by simpa using him), Complex.arg_le_pi _⟩
  have harg2 : Complex.arg (lam + 1) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Complex.arg_nonneg_iff.mpr (by simpa using him), Complex.arg_le_pi _⟩
  have hdiff_mem : Complex.arg (lam - 1) - Complex.arg (lam + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨?_, by linarith [harg1.2, harg2.1]⟩
    rcases him.eq_or_lt with him0 | him_pos
    · have hreal : lam.re < -1 ∨ 1 < lam.re := by
        by_contra hnot
        push Not at hnot
        apply hlam
        refine ⟨lam.re, ⟨hnot.1, hnot.2⟩, Complex.ext rfl (by simp [him0])⟩
      have h1_eq : lam - 1 = ((lam.re - 1 : ℝ) : ℂ) := Complex.ext rfl (by simp [him0])
      have h2_eq : lam + 1 = ((lam.re + 1 : ℝ) : ℂ) := Complex.ext rfl (by simp [him0])
      rcases hreal with hlt | hgt
      · rw [h1_eq, h2_eq, Complex.arg_ofReal_of_neg (by linarith),
          Complex.arg_ofReal_of_neg (by linarith), sub_self]
      · rw [h1_eq, h2_eq, Complex.arg_ofReal_of_nonneg (by linarith),
          Complex.arg_ofReal_of_nonneg (by linarith), sub_self]
    · have hlt_arg : Complex.arg (lam + 1) < Complex.arg (lam - 1) := by
        have hc1 : Real.cos (Complex.arg (lam - 1)) = (lam - 1).re / ‖lam - 1‖ :=
          Complex.cos_arg h1
        have hc2 : Real.cos (Complex.arg (lam + 1)) = (lam + 1).re / ‖lam + 1‖ :=
          Complex.cos_arg h2
        have hcos_lt : Real.cos (Complex.arg (lam - 1)) < Real.cos (Complex.arg (lam + 1)) := by
          rw [hc1, hc2, div_lt_div_iff₀ (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)]
          have hsq_lt : (lam.re - 1) * ‖lam + 1‖ < (lam.re + 1) * ‖lam - 1‖ := by
            have hn1 : ‖lam - 1‖ ^ 2 = (lam.re - 1) ^ 2 + lam.im ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
              ring
            have hn2 : ‖lam + 1‖ ^ 2 = (lam.re + 1) ^ 2 + lam.im ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
              ring
            have hpos1 : 0 < ‖lam - 1‖ := norm_pos_iff.mpr h1
            have hpos2 : 0 < ‖lam + 1‖ := norm_pos_iff.mpr h2
            have him_sq : 0 < lam.im ^ 2 := sq_pos_of_pos him_pos
            rcases lt_or_ge (lam.re - 1) 0 with hneg1 | hnonneg1
            · rcases lt_or_ge 0 (lam.re + 1) with hnonneg2 | hneg2
              · nlinarith
              · have hsq_gt : ((lam.re + 1) * ‖lam - 1‖) ^ 2 <
                    ((lam.re - 1) * ‖lam + 1‖) ^ 2 := by nlinarith
                have ha_nonpos : (lam.re + 1) * ‖lam - 1‖ ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg hneg2 hpos1.le
                have hb_neg : (lam.re - 1) * ‖lam + 1‖ < 0 :=
                  mul_neg_of_neg_of_pos hneg1 hpos2
                nlinarith [sq_nonneg ((lam.re - 1) * ‖lam + 1‖ - (lam.re + 1) * ‖lam - 1‖)]
            · have hsq_gt : ((lam.re - 1) * ‖lam + 1‖) ^ 2 <
                  ((lam.re + 1) * ‖lam - 1‖) ^ 2 := by nlinarith
              have ha_nonneg : 0 ≤ (lam.re - 1) * ‖lam + 1‖ :=
                mul_nonneg hnonneg1 hpos2.le
              have hb_pos : 0 < (lam.re + 1) * ‖lam - 1‖ :=
                mul_pos (by linarith) hpos1
              nlinarith [sq_nonneg ((lam.re + 1) * ‖lam - 1‖ - (lam.re - 1) * ‖lam + 1‖)]
          simpa using hsq_lt
        by_contra hle
        push Not at hle
        have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi harg1.1 harg2.2 hle
        linarith
      linarith
  have hcos_eq : Real.cos (visualAngle lam) =
      Real.cos (Complex.arg (lam - 1) - Complex.arg (lam + 1)) := by
    rw [Real.cos_sub, Complex.cos_arg h1, Complex.cos_arg h2, Complex.sin_arg, Complex.sin_arg,
      cos_visualAngle hlam]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero, Complex.sq_norm, Complex.normSq_apply]
    have hn1 : ‖lam - 1‖ ≠ 0 := norm_ne_zero_iff.mpr h1
    have hn2 : ‖lam + 1‖ ≠ 0 := norm_ne_zero_iff.mpr h2
    field_simp [hn1, hn2]
    ring
  have hangle_eq : visualAngle lam = Complex.arg (lam - 1) - Complex.arg (lam + 1) :=
    Real.injOn_cos ⟨visualAngle_nonneg lam, visualAngle_le_pi lam⟩ hdiff_mem hcos_eq
  exact ⟨hangle_eq, harg1, harg2⟩

end Papers.arxiv_2610_20489
