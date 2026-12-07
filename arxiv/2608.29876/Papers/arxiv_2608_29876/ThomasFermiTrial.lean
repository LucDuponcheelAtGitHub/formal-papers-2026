module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Anh Thu Doan, Dinh-Thi Nguyen, "Local
   Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive
   Three-Body Interactions in Low-Dimensional Space", arXiv:2608.29876v1,
   https://arxiv.org/abs/2608.29876v1, DOI: https://doi.org/10.1007/s10013-026-00811-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29876.WeinsteinAndTF

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Yukawa-Type Trial Kernel and Convolution Approximate Identity

Constructs the normalized Yukawa-type radial kernel $g_\mu$, its convolution operator
$g_\mu * \varrho$, Young/Jensen $L^2$ and $L^3$ contraction bounds, parameter-rescaling identities
for the quadratic interaction defect, and the strong $L^2(\mathbb{R}^d)$ approximate-identity
convergence $g_\nu * \varrho_{1,1}^{\mathrm{TF}} \to \varrho_{1,1}^{\mathrm{TF}}$ as
$\nu \to +\infty$ for every dimension $d \ge 1$.

## Main declarations

* **Yukawa-type trial kernel**:
  `tfTrialKernel`, `tfTrialKernel_def`, `tfTrialKernel_apply`,
  `tfTrialKernel_pos`, `integrable_tfTrialKernel`, `integral_tfTrialKernel`.
* **Convolution and $L^2$ approximate identity**:
  `tfKernelConv`, `tfKernelConv_def`, `tfKernelConv_apply`,
  `tfKernelConv_canonicalMinimizer_pos`, `integrable_tfKernelConv_canonicalMinimizer`,
  `integral_tfKernelConv_canonicalMinimizer`, `integral_pow_three_tfKernelConv_le`,
  `tfKernelConv_canonicalMinimizer_sq_diff_scaling`,
  `tendsto_integral_sub_sq_tfKernelConv_canonicalMinimizer`,
  `tendsto_integral_sq_tfKernelConv_canonicalMinimizer`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{sec:tf}` — `tfTrialKernel`, `tfKernelConv`,
  `integral_pow_three_tfKernelConv_le`,
  `tfKernelConv_canonicalMinimizer_sq_diff_scaling`,
  `tendsto_integral_sub_sq_tfKernelConv_canonicalMinimizer`,
  `tendsto_integral_sq_tfKernelConv_canonicalMinimizer`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section YukawaTrialKernel

/-- Normalized Yukawa-type radial kernel
$g_\mu(x) = \frac{\Gamma(d/2)}{2 \pi^{d/2} \Gamma(d)} \mu^{d/2} e^{-\sqrt{\mu} \|x\|}$ on
$\mathbb{R}^d$. -/
def tfTrialKernel (d : ℕ) (μ : ℝ) (x : ℝ^[d]) : ℝ :=
  (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
    μ ^ ((d : ℝ) / 2) * Real.exp (-√μ * ‖x‖)

/-- Definitional equality for `tfTrialKernel`. -/
theorem tfTrialKernel_def (d : ℕ) (μ : ℝ) :
    tfTrialKernel d μ = fun x ↦
      (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
        μ ^ ((d : ℝ) / 2) * Real.exp (-√μ * ‖x‖) := by rfl

/-- Evaluation formula for `tfTrialKernel`. -/
@[simp, grind =] theorem tfTrialKernel_apply (d : ℕ) (μ : ℝ) (x : ℝ^[d]) :
    tfTrialKernel d μ x =
      (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
        μ ^ ((d : ℝ) / 2) * Real.exp (-(√μ * ‖x‖)) := by
  rw [← neg_mul]; rfl

private lemma tfKernelConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact div_pos (Real.Gamma_pos_of_pos (half_pos hd_pos))
    (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos hd_pos))

/-- Strict positivity $g_\mu(x) > 0$ for $d \ge 1$, $\mu > 0$, and every $x \in \mathbb{R}^d$. -/
theorem tfTrialKernel_pos {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) (x : ℝ^[d]) :
    0 < tfTrialKernel d μ x := by
  rw [tfTrialKernel_apply]
  exact mul_pos (mul_pos (tfKernelConst_pos hd) (Real.rpow_pos_of_pos hμ _)) (Real.exp_pos _)

private lemma lintegral_ofReal_exp_neg_Ioi (r : ℝ) :
    (∫⁻ t in Ioi r, ENNReal.ofReal (Real.exp (-t))) = ENNReal.ofReal (Real.exp (-r)) := by
  have hderiv : ∀ t ∈ Ici r, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa only [Pi.neg_def, mul_neg, mul_one, neg_neg] using h1.neg
  have hnn : ∀ t ∈ Ioi r, 0 ≤ Real.exp (-t) := fun t _ ↦ (Real.exp_pos _).le
  have hlim : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi r) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hval : (∫ t in Ioi r, Real.exp (-t)) = Real.exp (-r) := by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t ↦ (Real.exp_pos (-t)).le), hval]

private lemma lintegral_ofReal_exp_neg_norm {d : ℕ} (hd : 1 ≤ d) :
    (∫⁻ x : ℝ^[d], ENNReal.ofReal (Real.exp (-‖x‖))) =
      ENNReal.ofReal (unitBallVolume d * Real.Gamma ((d : ℝ) + 1)) := by
  let F : ℝ^[d] → ℝ → ℝ≥0∞ := fun x t ↦
    (Metric.ball (0 : ℝ^[d]) t).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) x
  have hF_eq : Function.uncurry F =
      {p : ℝ^[d] × ℝ | ‖p.1‖ < p.2}.indicator
        (fun p ↦ ENNReal.ofReal (Real.exp (-p.2))) := by
    ext ⟨x, t⟩
    by_cases h : ‖x‖ < t <;> simp [F, h]
  have hmeas : Measurable (Function.uncurry F) := by
    rw [hF_eq]
    exact ((continuous_snd.neg.rexp).measurable.ennreal_ofReal).indicator
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd).measurableSet
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure ℝ^[d]))
    (ν := (volume : Measure ℝ).restrict (Ioi 0)) hmeas.aemeasurable
  have hlhs : ∀ x : ℝ^[d], (∫⁻ t in Ioi (0 : ℝ), F x t) = ENNReal.ofReal (Real.exp (-‖x‖)) := by
    intro x
    have hind : (fun t : ℝ ↦ F x t) =
        (Ioi ‖x‖).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-t))) := by
      ext t
      by_cases h : ‖x‖ < t <;> simp [F, h]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (norm_nonneg x)), lintegral_ofReal_exp_neg_Ioi]
  have hrhs_pt : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x : ℝ^[d], F x t) =
      ENNReal.ofReal (unitBallVolume d * (Real.exp (-t) * t ^ (((d : ℝ) + 1) - 1))) := by
    intro t ht
    have ht_pos : 0 < t := ht
    rw [lintegral_indicator_const measurableSet_ball,
      volume_ball_eq_unitBallVolume hd 0 ht_pos.le,
      ← ENNReal.ofReal_mul (Real.exp_pos (-t)).le]
    congr 1
    rw [add_sub_cancel_right, Real.rpow_natCast]
    ring
  have hconv : IntegrableOn (fun t : ℝ ↦
      unitBallVolume d * (Real.exp (-t) * t ^ (((d : ℝ) + 1) - 1))) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (by positivity : 0 < (d : ℝ) + 1)).const_mul (unitBallVolume d)
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ unitBallVolume d * (Real.exp (-t) * t ^ (((d : ℝ) + 1) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    exact mul_nonneg (unitBallVolume_pos d).le
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le _))
  simp_rw [hlhs] at hswap
  rw [hswap, setLIntegral_congr_fun measurableSet_Ioi hrhs_pt,
    ← ofReal_integral_eq_lintegral_ofReal hconv hnn, integral_const_mul,
    ← Real.Gamma_eq_integral (by positivity : 0 < (d : ℝ) + 1)]

private lemma unitBallVolume_mul_gamma_succ {d : ℕ} (hd : 1 ≤ d) :
    unitBallVolume d * Real.Gamma ((d : ℝ) + 1) =
      2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ) / Real.Gamma ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpi : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hg1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (half_pos hd_pos).ne'
  have hg2 : Real.Gamma ((d : ℝ) + 1) = (d : ℝ) * Real.Gamma (d : ℝ) :=
    Real.Gamma_add_one hd_pos.ne'
  have hg_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hd_pos)
  rw [unitBallVolume_def, hpi, hg1, hg2]
  field_simp [hd_pos.ne', hg_pos.ne']

private lemma integrable_exp_neg_norm {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : ℝ^[d] ↦ Real.exp (-‖x‖)) volume := by
  have hcont : Continuous (fun x : ℝ^[d] ↦ Real.exp (-‖x‖)) := by fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (Real.exp_pos _).le),
    lintegral_ofReal_exp_neg_norm hd]
  exact ENNReal.ofReal_lt_top

private lemma integral_exp_neg_norm {d : ℕ} (hd : 1 ≤ d) :
    (∫ x : ℝ^[d], Real.exp (-‖x‖)) =
      2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ) / Real.Gamma ((d : ℝ) / 2) := by
  have hcont : Continuous (fun x : ℝ^[d] ↦ Real.exp (-‖x‖)) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      hcont.aestronglyMeasurable,
    lintegral_ofReal_exp_neg_norm hd,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos d).le
      (Real.Gamma_pos_of_pos (by positivity)).le),
    unitBallVolume_mul_gamma_succ hd]

/-- Global $L^1(\mathbb{R}^d)$ integrability of `tfTrialKernel d μ` for $d \ge 1$ and $\mu > 0$. -/
theorem integrable_tfTrialKernel {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (tfTrialKernel d μ) volume := by
  have hs : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hsmul : Integrable (fun x : ℝ^[d] ↦ Real.exp (-‖√μ • x‖)) volume :=
    (integrable_exp_neg_norm hd).comp_smul hs.ne'
  have heq : tfTrialKernel d μ = fun x : ℝ^[d] ↦
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
        μ ^ ((d : ℝ) / 2)) * Real.exp (-‖√μ • x‖) := by
    ext x
    rw [tfTrialKernel_apply, norm_smul, Real.norm_of_nonneg hs.le]
  rw [heq]
  exact hsmul.const_mul _

/-- Unit-mass normalization $\int_{\mathbb{R}^d} g_\mu(x) \, dx = 1$ for $d \ge 1$ and
$\mu > 0$. -/
theorem integral_tfTrialKernel {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) :
    (∫ x : ℝ^[d], tfTrialKernel d μ x) = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs : 0 < √μ := Real.sqrt_pos.mpr hμ
  have heq : tfTrialKernel d μ = fun x : ℝ^[d] ↦
      ((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
        μ ^ ((d : ℝ) / 2)) * Real.exp (-‖√μ • x‖) := by
    ext x
    rw [tfTrialKernel_apply, norm_smul, Real.norm_of_nonneg hs.le]
  have hpow : √μ ^ d = μ ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul hμ.le]
    congr 1; ring
  have hg1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hd_pos)
  have hg2 : 0 < Real.Gamma (d : ℝ) := Real.Gamma_pos_of_pos hd_pos
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hμd : 0 < μ ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hμ _
  rw [heq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x : ℝ^[d] ↦ Real.exp (-‖x‖)) √μ
      (hR := hs.le),
    finrank_euclideanSpace_fin, smul_eq_mul, hpow, integral_exp_neg_norm hd]
  field_simp [hg1.ne', hg2.ne', hpi.ne', hμd.ne']

end YukawaTrialKernel

section ConvolutionAndApproxIdentity

/-- Convolution $(g_\mu * \varrho)(x) = \int_{\mathbb{R}^d} g_\mu(x - y) \varrho(y) \, dy$ with
the Yukawa-type trial kernel. -/
def tfKernelConv (d : ℕ) (μ : ℝ) (ρ : ℝ^[d] → ℝ) (x : ℝ^[d]) : ℝ :=
  ∫ y : ℝ^[d], tfTrialKernel d μ (x - y) * ρ y

/-- Definitional equality for `tfKernelConv`. -/
theorem tfKernelConv_def (d : ℕ) (μ : ℝ) (ρ : ℝ^[d] → ℝ) :
    tfKernelConv d μ ρ = fun x ↦ ∫ y : ℝ^[d], tfTrialKernel d μ (x - y) * ρ y := by rfl

/-- Evaluation formula for `tfKernelConv`. -/
@[simp, grind =] theorem tfKernelConv_apply (d : ℕ) (μ : ℝ) (ρ : ℝ^[d] → ℝ) (x : ℝ^[d]) :
    tfKernelConv d μ ρ x = ∫ y : ℝ^[d], tfTrialKernel d μ (x - y) * ρ y := by rfl

private lemma continuous_tfTrialKernel {d : ℕ} (μ : ℝ) : Continuous (tfTrialKernel d μ) := by
  rw [tfTrialKernel_def]; fun_prop

private lemma tfTrialKernel_sub_comm {d : ℕ} (μ : ℝ) (x y : ℝ^[d]) :
    tfTrialKernel d μ (x - y) = tfTrialKernel d μ (y - x) := by
  rw [tfTrialKernel_apply, tfTrialKernel_apply, norm_sub_rev]

private lemma integrable_tfTrialKernel_sub_right {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (y : ℝ^[d]) :
    Integrable (fun x : ℝ^[d] ↦ tfTrialKernel d μ (x - y)) volume :=
  (measurePreserving_sub_right volume y).integrable_comp_of_integrable
    (integrable_tfTrialKernel hd hμ)

private lemma integral_tfTrialKernel_sub_right {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (y : ℝ^[d]) :
    (∫ x : ℝ^[d], tfTrialKernel d μ (x - y)) = 1 := by
  rw [(measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (tfTrialKernel d μ)]
  exact integral_tfTrialKernel hd hμ

private lemma integrable_tfTrialKernel_sub_left {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ^[d]) :
    Integrable (fun y : ℝ^[d] ↦ tfTrialKernel d μ (x - y)) volume := by
  simpa only [tfTrialKernel_sub_comm μ x] using integrable_tfTrialKernel_sub_right hd hμ x

private lemma integral_tfTrialKernel_sub_left {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ^[d]) :
    (∫ y : ℝ^[d], tfTrialKernel d μ (x - y)) = 1 := by
  simpa only [tfTrialKernel_sub_comm μ x] using integral_tfTrialKernel_sub_right hd hμ x

private lemma tfTrialKernel_smul_eq {d : ℕ} {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (z : ℝ^[d]) :
    tfTrialKernel d (ν * s ^ 2) z = s ^ d * tfTrialKernel d ν (s • z) := by
  have hsqrt : √(ν * s ^ 2) = √ν * s := by
    rw [Real.sqrt_mul hν.le, Real.sqrt_sq hs.le]
  have hrpow : (ν * s ^ 2) ^ ((d : ℝ) / 2) = ν ^ ((d : ℝ) / 2) * s ^ d := by
    rw [Real.mul_rpow hν.le (sq_nonneg s), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast s d]
    congr 2; ring
  rw [tfTrialKernel_apply, tfTrialKernel_apply, hsqrt, hrpow, norm_smul,
    Real.norm_of_nonneg hs.le, mul_assoc √ν s ‖z‖]
  ring

private lemma integrable_kernel_mul_of_bdd {d : ℕ} (hd : 1 ≤ d) {μ M : ℝ} (hμ : 0 < μ)
    {f : ℝ^[d] → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, ‖f y‖ ≤ M)
    (x : ℝ^[d]) :
    Integrable (fun y : ℝ^[d] ↦ tfTrialKernel d μ (x - y) * f y) volume := by
  refine ((integrable_tfTrialKernel_sub_left hd hμ x).const_mul M).mono' ?_ ?_
  · exact (((continuous_tfTrialKernel μ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas
  · refine Eventually.of_forall fun y ↦ ?_
    have hk_pos := (tfTrialKernel_pos hd hμ (x - y)).le
    rw [norm_mul, Real.norm_of_nonneg hk_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bdd y) hk_pos

private lemma integrable_prod_kernel_mul {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ^[d] → ℝ} (hf : Integrable f volume) :
    Integrable (fun p : ℝ^[d] × ℝ^[d] ↦ tfTrialKernel d μ (p.1 - p.2) * f p.2)
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ^[d] × ℝ^[d] ↦ tfTrialKernel d μ (p.1 - p.2) * f p.2) (volume.prod volume) :=
    (((continuous_tfTrialKernel μ).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hmeas).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun y ↦ (integrable_tfTrialKernel_sub_right hd hμ y).mul_const (f y)
  · refine hf.norm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have heq : (fun x : ℝ^[d] ↦ ‖tfTrialKernel d μ (x - y) * f y‖) =
        fun x ↦ tfTrialKernel d μ (x - y) * ‖f y‖ := by
      ext x
      rw [norm_mul, Real.norm_of_nonneg (tfTrialKernel_pos hd hμ (x - y)).le]
    rw [heq, integral_mul_const, integral_tfTrialKernel_sub_right hd hμ y, one_mul]

private lemma integrable_tfKernelConv_of_integrable {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ^[d] → ℝ} (hf : Integrable f volume) :
    Integrable (tfKernelConv d μ f) volume := by
  rw [tfKernelConv_def]
  exact (integrable_prod_kernel_mul hd hμ hf).integral_prod_left

private lemma integral_tfKernelConv_of_integrable {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ^[d] → ℝ} (hf : Integrable f volume) :
    (∫ x : ℝ^[d], tfKernelConv d μ f x) = ∫ y : ℝ^[d], f y := by
  have hp := integrable_prod_kernel_mul hd hμ hf
  calc (∫ x : ℝ^[d], tfKernelConv d μ f x)
      = ∫ z : ℝ^[d] × ℝ^[d], tfTrialKernel d μ (z.1 - z.2) * f z.2 ∂(volume.prod volume) :=
        (integral_prod _ hp).symm
    _ = ∫ y : ℝ^[d], ∫ x : ℝ^[d], tfTrialKernel d μ (x - y) * f y := integral_prod_symm _ hp
    _ = ∫ y : ℝ^[d], f y := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_mul_const, integral_tfTrialKernel_sub_right hd hμ y, one_mul]

private lemma measurable_tfCanonicalMinimizer (d : ℕ) (a b : ℝ) :
    Measurable (tfCanonicalMinimizer d a b) := by
  rw [tfCanonicalMinimizer_def]
  exact measurable_const.indicator measurableSet_ball

private lemma tfCanonicalMinimizer_le_const {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (y : ℝ^[d]) :
    tfCanonicalMinimizer d a b y ≤ 3 * a / (2 * b) := by
  rw [tfCanonicalMinimizer_def]
  by_cases hy : y ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b)
  · simp [hy]
  · rw [indicator_of_notMem hy]
    exact div_nonneg (mul_nonneg (by norm_num) ha) (mul_nonneg (by norm_num) hb)

private lemma norm_tfCanonicalMinimizer_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (y : ℝ^[d]) :
    ‖tfCanonicalMinimizer d a b y‖ ≤ 3 * a / (2 * b) := by
  rw [Real.norm_of_nonneg (tfCanonicalMinimizer_nonneg ha hb y)]
  exact tfCanonicalMinimizer_le_const ha hb y

private lemma tfKernelConv_canonicalMinimizer_le {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    tfKernelConv d μ (tfCanonicalMinimizer d a b) x ≤ 3 * a / (2 * b) := by
  have hint := integrable_kernel_mul_of_bdd hd hμ
    (measurable_tfCanonicalMinimizer d a b).aestronglyMeasurable
    (norm_tfCanonicalMinimizer_le ha.le hb.le) x
  have hdom : Integrable (fun y : ℝ^[d] ↦
      tfTrialKernel d μ (x - y) * (3 * a / (2 * b))) volume :=
    (integrable_tfTrialKernel_sub_left hd hμ x).mul_const _
  calc tfKernelConv d μ (tfCanonicalMinimizer d a b) x
      ≤ ∫ y : ℝ^[d], tfTrialKernel d μ (x - y) * (3 * a / (2 * b)) := by
        rw [tfKernelConv_apply]
        exact integral_mono hint hdom fun y ↦
          mul_le_mul_of_nonneg_left (tfCanonicalMinimizer_le_const ha.le hb.le y)
            (tfTrialKernel_pos hd hμ (x - y)).le
    _ = 3 * a / (2 * b) := by
        rw [integral_mul_const, integral_tfTrialKernel_sub_left hd hμ x, one_mul]

/-- Strict everywhere positivity $(g_\mu * \varrho_{a,b}^{\mathrm{TF}})(x) > 0$ for $d \ge 1$ and
$a, b, \mu > 0$. -/
theorem tfKernelConv_canonicalMinimizer_pos {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    0 < tfKernelConv d μ (tfCanonicalMinimizer d a b) x := by
  let R := tfRadius d a b
  have hR : 0 < R := tfRadius_pos d ha hb
  let c : ℝ := (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
    μ ^ ((d : ℝ) / 2) * Real.exp (-(√μ * (‖x‖ + R))) * (3 * a / (2 * b))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact mul_pos (mul_pos (mul_pos (tfKernelConst_pos hd) (Real.rpow_pos_of_pos hμ _))
      (Real.exp_pos _)) (by positivity)
  have hint := integrable_kernel_mul_of_bdd hd hμ
    (measurable_tfCanonicalMinimizer d a b).aestronglyMeasurable
    (norm_tfCanonicalMinimizer_le ha.le hb.le) x
  have hvol_fin : volume (Metric.ball (0 : ℝ^[d]) R) ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 hR.le]; exact ENNReal.ofReal_ne_top
  have hlow_int : Integrable ((Metric.ball (0 : ℝ^[d]) R).indicator (fun _ ↦ c)) volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet c (Or.inr hvol_fin))
  have hpw : ∀ y : ℝ^[d], (Metric.ball (0 : ℝ^[d]) R).indicator (fun _ ↦ c) y ≤
      tfTrialKernel d μ (x - y) * tfCanonicalMinimizer d a b y := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : ℝ^[d]) R
    · rw [indicator_of_mem hy, tfCanonicalMinimizer_def, indicator_of_mem hy, tfTrialKernel_apply]
      have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have htri : ‖x - y‖ ≤ ‖x‖ + R := (norm_sub_le x y).trans (by linarith)
      have hexp : Real.exp (-(√μ * (‖x‖ + R))) ≤ Real.exp (-(√μ * ‖x - y‖)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg μ)))
      dsimp only [c]
      gcongr
    · rw [indicator_of_notMem hy]
      exact mul_nonneg (tfTrialKernel_pos hd hμ (x - y)).le
        (tfCanonicalMinimizer_nonneg ha.le hb.le y)
  have hlow_val : 0 < ∫ y : ℝ^[d], (Metric.ball (0 : ℝ^[d]) R).indicator (fun _ ↦ c) y := by
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, measureReal_def,
      volume_ball_eq_unitBallVolume hd 0 hR.le,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR.le d) (unitBallVolume_pos d).le)]
    exact mul_pos (mul_pos (pow_pos hR d) (unitBallVolume_pos d)) hc_pos
  rw [tfKernelConv_apply]
  exact hlow_val.trans_le (integral_mono hlow_int hint hpw)

/-- Global $L^1(\mathbb{R}^d)$ integrability of $g_\mu * \varrho_{a,b}^{\mathrm{TF}}$ for
$d \ge 1$ and $a, b, \mu > 0$. -/
theorem integrable_tfKernelConv_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    Integrable (tfKernelConv d μ (tfCanonicalMinimizer d a b)) volume :=
  integrable_tfKernelConv_of_integrable hd hμ (tfCanonicalMinimizer_admissible hd ha hb).integrable

/-- Unit-mass identity $\int_{\mathbb{R}^d} (g_\mu * \varrho_{a,b}^{\mathrm{TF}})(x) \, dx = 1$
for $d \ge 1$ and $a, b, \mu > 0$. -/
theorem integral_tfKernelConv_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (∫ x : ℝ^[d], tfKernelConv d μ (tfCanonicalMinimizer d a b) x) = 1 := by
  rw [integral_tfKernelConv_of_integrable hd hμ
    (tfCanonicalMinimizer_admissible hd ha hb).integrable]
  exact (tfAdmissible_iff.mp (tfCanonicalMinimizer_admissible hd ha hb)).2.2.2

private lemma tfKernelConv_sq_le_pt {d : ℕ} (hd : 1 ≤ d) {μ M : ℝ} (hμ : 0 < μ)
    {f : ℝ^[d] → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, ‖f y‖ ≤ M)
    (x : ℝ^[d]) :
    tfKernelConv d μ f x ^ 2 ≤ tfKernelConv d μ (fun y ↦ f y ^ 2) x := by
  let c := tfKernelConv d μ f x
  have hint1 := integrable_kernel_mul_of_bdd hd hμ hf_meas hf_bdd x
  have hint0 := integrable_tfTrialKernel_sub_left hd hμ x
  have hint2 : Integrable (fun y : ℝ^[d] ↦ tfTrialKernel d μ (x - y) * f y ^ 2) volume :=
    integrable_kernel_mul_of_bdd hd hμ (f := fun y ↦ f y ^ 2) (hf_meas.pow 2)
      (fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf_bdd y) 2) x
  have hpw : ∀ y : ℝ^[d],
      c ^ 2 * tfTrialKernel d μ (x - y) +
        (2 * c) * (tfTrialKernel d μ (x - y) * f y) -
        (2 * c ^ 2) * tfTrialKernel d μ (x - y) ≤
      tfTrialKernel d μ (x - y) * f y ^ 2 := fun y ↦ by
    have hk := (tfTrialKernel_pos hd hμ (x - y)).le
    have hdiff : tfTrialKernel d μ (x - y) * f y ^ 2 -
        (c ^ 2 * tfTrialKernel d μ (x - y) +
          (2 * c) * (tfTrialKernel d μ (x - y) * f y) -
          (2 * c ^ 2) * tfTrialKernel d μ (x - y)) =
        tfTrialKernel d μ (x - y) * (f y - c) ^ 2 := by ring
    linarith [mul_nonneg hk (sq_nonneg (f y - c))]
  have ha1 : Integrable (fun y : ℝ^[d] ↦ c ^ 2 * tfTrialKernel d μ (x - y)) volume :=
    hint0.const_mul (c ^ 2)
  have ha2 : Integrable (fun y : ℝ^[d] ↦ (2 * c) * (tfTrialKernel d μ (x - y) * f y)) volume :=
    hint1.const_mul (2 * c)
  have ha3 : Integrable (fun y : ℝ^[d] ↦ (2 * c ^ 2) * tfTrialKernel d μ (x - y)) volume :=
    hint0.const_mul (2 * c ^ 2)
  have hm := integral_mono ((ha1.add ha2).sub ha3) hint2 hpw
  have hval : (∫ y : ℝ^[d], c ^ 2 * tfTrialKernel d μ (x - y) +
        (2 * c) * (tfTrialKernel d μ (x - y) * f y) -
        (2 * c ^ 2) * tfTrialKernel d μ (x - y)) = c ^ 2 := by
    have hs := integral_sub (ha1.add ha2) ha3
    have had := integral_add ha1 ha2
    dsimp only [Pi.sub_apply, Pi.add_apply] at hs had
    rw [hs, had, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_tfTrialKernel_sub_left hd hμ x]
    have hc_def : (∫ y : ℝ^[d], tfTrialKernel d μ (x - y) * f y) = c := rfl
    rw [hc_def]; ring
  dsimp only [Pi.sub_apply, Pi.add_apply] at hm
  rw [hval] at hm
  exact hm

private lemma tfKernelConv_cube_le_pt {d : ℕ} (hd : 1 ≤ d) {μ M : ℝ} (hμ : 0 < μ)
    {f : ℝ^[d] → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ y, ‖f y‖ ≤ M) (x : ℝ^[d]) :
    tfKernelConv d μ f x ^ 3 ≤ tfKernelConv d μ (fun y ↦ f y ^ 3) x := by
  let c := tfKernelConv d μ f x
  have hc_nn : 0 ≤ c := integral_nonneg fun y ↦
    mul_nonneg (tfTrialKernel_pos hd hμ (x - y)).le (hf_nn y)
  have hint1 := integrable_kernel_mul_of_bdd hd hμ hf_meas hf_bdd x
  have hint0 := integrable_tfTrialKernel_sub_left hd hμ x
  have hint3 : Integrable (fun y : ℝ^[d] ↦ tfTrialKernel d μ (x - y) * f y ^ 3) volume :=
    integrable_kernel_mul_of_bdd hd hμ (f := fun y ↦ f y ^ 3) (hf_meas.pow 3)
      (fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf_bdd y) 3) x
  have hpw : ∀ y : ℝ^[d],
      c ^ 3 * tfTrialKernel d μ (x - y) +
        (3 * c ^ 2) * (tfTrialKernel d μ (x - y) * f y) -
        (3 * c ^ 3) * tfTrialKernel d μ (x - y) ≤
      tfTrialKernel d μ (x - y) * f y ^ 3 := fun y ↦ by
    have hk := (tfTrialKernel_pos hd hμ (x - y)).le
    have hdiff : tfTrialKernel d μ (x - y) * f y ^ 3 -
        (c ^ 3 * tfTrialKernel d μ (x - y) +
          (3 * c ^ 2) * (tfTrialKernel d μ (x - y) * f y) -
          (3 * c ^ 3) * tfTrialKernel d μ (x - y)) =
        tfTrialKernel d μ (x - y) * ((f y + 2 * c) * (f y - c) ^ 2) := by ring
    have hnn : 0 ≤ tfTrialKernel d μ (x - y) * ((f y + 2 * c) * (f y - c) ^ 2) :=
      mul_nonneg hk (mul_nonneg (by linarith [hf_nn y]) (sq_nonneg _))
    linarith
  have ha1 : Integrable (fun y : ℝ^[d] ↦ c ^ 3 * tfTrialKernel d μ (x - y)) volume :=
    hint0.const_mul (c ^ 3)
  have ha2 : Integrable (fun y : ℝ^[d] ↦ (3 * c ^ 2) * (tfTrialKernel d μ (x - y) * f y)) volume :=
    hint1.const_mul (3 * c ^ 2)
  have ha3 : Integrable (fun y : ℝ^[d] ↦ (3 * c ^ 3) * tfTrialKernel d μ (x - y)) volume :=
    hint0.const_mul (3 * c ^ 3)
  have hm := integral_mono ((ha1.add ha2).sub ha3) hint3 hpw
  have hval : (∫ y : ℝ^[d], c ^ 3 * tfTrialKernel d μ (x - y) +
        (3 * c ^ 2) * (tfTrialKernel d μ (x - y) * f y) -
        (3 * c ^ 3) * tfTrialKernel d μ (x - y)) = c ^ 3 := by
    have hs := integral_sub (ha1.add ha2) ha3
    have had := integral_add ha1 ha2
    dsimp only [Pi.sub_apply, Pi.add_apply] at hs had
    rw [hs, had, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_tfTrialKernel_sub_left hd hμ x]
    have hc_def : (∫ y : ℝ^[d], tfTrialKernel d μ (x - y) * f y) = c := rfl
    rw [hc_def]; ring
  dsimp only [Pi.sub_apply, Pi.add_apply] at hm
  rw [hval] at hm
  exact hm

private lemma integrable_pow_tfKernelConv_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : ℝ^[d] ↦ tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ k) volume := by
  let M := 3 * a / (2 * b)
  have hint1 := integrable_tfKernelConv_canonicalMinimizer hd ha hb hμ
  refine (hint1.const_mul (M ^ (k - 1))).mono' (hint1.aestronglyMeasurable.pow k) ?_
  refine Eventually.of_forall fun x ↦ ?_
  have hx_nn := (tfKernelConv_canonicalMinimizer_pos hd ha hb hμ x).le
  have hx_le : tfKernelConv d μ (tfCanonicalMinimizer d a b) x ≤ M :=
    tfKernelConv_canonicalMinimizer_le hd ha hb hμ x
  rw [Real.norm_of_nonneg (pow_nonneg hx_nn k)]
  have hpow : tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ k =
      tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ (k - 1) *
        tfKernelConv d μ (tfCanonicalMinimizer d a b) x := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_nn hx_le (k - 1)) hx_nn

private lemma integral_sq_tfKernelConv_le {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (∫ x : ℝ^[d], tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ 2) ≤
      ∫ x : ℝ^[d], tfCanonicalMinimizer d a b x ^ 2 := by
  have hadm := tfCanonicalMinimizer_admissible hd ha hb
  have hm := integral_mono
    (integrable_pow_tfKernelConv_canonicalMinimizer hd ha hb hμ 2 (by decide))
    (integrable_tfKernelConv_of_integrable hd hμ hadm.integrable_sq)
    (tfKernelConv_sq_le_pt hd hμ (measurable_tfCanonicalMinimizer d a b).aestronglyMeasurable
      (norm_tfCanonicalMinimizer_le ha.le hb.le))
  exact hm.trans_eq (integral_tfKernelConv_of_integrable hd hμ hadm.integrable_sq)

/-- Young/Jensen $L^3$ contraction bound
$\int_{\mathbb{R}^d} (g_\mu * \varrho_{a,b}^{\mathrm{TF}})^3 \le
\int_{\mathbb{R}^d} (\varrho_{a,b}^{\mathrm{TF}})^3$ for $d \ge 1$ and $a, b, \mu > 0$. -/
theorem integral_pow_three_tfKernelConv_le {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (∫ x : ℝ^[d], tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ 3) ≤
      ∫ x : ℝ^[d], tfCanonicalMinimizer d a b x ^ 3 := by
  have hadm := tfCanonicalMinimizer_admissible hd ha hb
  have hm := integral_mono
    (integrable_pow_tfKernelConv_canonicalMinimizer hd ha hb hμ 3 (by decide))
    (integrable_tfKernelConv_of_integrable hd hμ hadm.integrable_pow_three)
    (tfKernelConv_cube_le_pt hd hμ (tfCanonicalMinimizer_nonneg ha.le hb.le)
      (measurable_tfCanonicalMinimizer d a b).aestronglyMeasurable
      (norm_tfCanonicalMinimizer_le ha.le hb.le))
  exact hm.trans_eq (integral_tfKernelConv_of_integrable hd hμ hadm.integrable_pow_three)

private lemma tfKernelConv_canonicalMinimizer_eq_scaling {d : ℕ} {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    tfKernelConv d μ (tfCanonicalMinimizer d a b) x =
      (a / b) * tfKernelConv d (μ * (a / b) ^ (-(2 : ℝ) / (d : ℝ)))
        (tfCanonicalMinimizer d 1 1) (((a / b) ^ (1 / (d : ℝ))) • x) := by
  let s : ℝ := (a / b) ^ (1 / (d : ℝ))
  let ν : ℝ := μ * (a / b) ^ (-(2 : ℝ) / (d : ℝ))
  have hab : 0 < a / b := div_pos ha hb
  have hs : 0 < s := Real.rpow_pos_of_pos hab _
  have hν : 0 < ν := mul_pos hμ (Real.rpow_pos_of_pos hab _)
  have hμ_eq : μ = ν * s ^ 2 := by
    dsimp only [ν, s]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hab.le, mul_assoc, ← Real.rpow_add hab,
      show -(2 : ℝ) / (d : ℝ) + 1 / (d : ℝ) * ((2 : ℕ) : ℝ) = 0 by push_cast; ring,
      Real.rpow_zero, mul_one]
  have hpt : ∀ y : ℝ^[d], tfTrialKernel d μ (x - y) * tfCanonicalMinimizer d a b y =
      (a / b) * s ^ d *
        (tfTrialKernel d ν (s • x - s • y) * tfCanonicalMinimizer d 1 1 (s • y)) := fun y ↦ by
    rw [hμ_eq, tfTrialKernel_smul_eq hν hs (x - y), smul_sub,
      tfCanonicalMinimizer_eq_scaling ha hb y]
    ring
  rw [tfKernelConv_apply, integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun z : ℝ^[d] ↦ tfTrialKernel d ν (s • x - z) * tfCanonicalMinimizer d 1 1 z) s
      (hR := hs.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_assoc (a / b) (s ^ d) (s ^ d)⁻¹,
    mul_inv_cancel₀ (pow_ne_zero d hs.ne'), mul_one, ← tfKernelConv_apply]

private lemma integral_sq_tfCanonicalMinimizer_scaling {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ^[d], tfCanonicalMinimizer d a b x ^ 2) =
      (a / b) * ∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hab : 0 < a / b := div_pos ha hb
  let s : ℝ := (a / b) ^ (1 / (d : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hab _
  have hsd : s ^ d = a / b := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hab.le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hpt : (fun x : ℝ^[d] ↦ tfCanonicalMinimizer d a b x ^ 2) =
      fun x ↦ (a / b) ^ 2 * tfCanonicalMinimizer d 1 1 (s • x) ^ 2 := by
    ext x
    rw [tfCanonicalMinimizer_eq_scaling ha hb x, mul_pow]
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun z : ℝ^[d] ↦ tfCanonicalMinimizer d 1 1 z ^ 2) s (hR := hs.le),
    finrank_euclideanSpace_fin, smul_eq_mul, hsd, ← mul_assoc]
  congr 1
  field_simp [hab.ne']

/-- Exact scaling relation for the quadratic interaction defect:
$\frac{a}{2} \left(\int (\varrho_{a,b}^{\mathrm{TF}})^2 -
\int (g_\mu * \varrho_{a,b}^{\mathrm{TF}})^2\right) = \frac{a^2}{2 b}
\left(\int (\varrho_{1,1}^{\mathrm{TF}})^2 -
\int (g_{\mu (a/b)^{-2/d}} * \varrho_{1,1}^{\mathrm{TF}})^2\right)$. -/
theorem tfKernelConv_canonicalMinimizer_sq_diff_scaling {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (a / 2) * ((∫ x : ℝ^[d], tfCanonicalMinimizer d a b x ^ 2) -
        ∫ x : ℝ^[d], tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ 2) =
      (a ^ 2 / (2 * b)) * ((∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2) -
        ∫ x : ℝ^[d], tfKernelConv d (μ * (a / b) ^ (-(2 : ℝ) / (d : ℝ)))
          (tfCanonicalMinimizer d 1 1) x ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hab : 0 < a / b := div_pos ha hb
  let s : ℝ := (a / b) ^ (1 / (d : ℝ))
  let ν : ℝ := μ * (a / b) ^ (-(2 : ℝ) / (d : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hab _
  have hsd : s ^ d = a / b := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hab.le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hconv_sq : (∫ x : ℝ^[d], tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ 2) =
      (a / b) * ∫ x : ℝ^[d], tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ^ 2 := by
    have hpt : (fun x : ℝ^[d] ↦ tfKernelConv d μ (tfCanonicalMinimizer d a b) x ^ 2) =
        fun x ↦ (a / b) ^ 2 * tfKernelConv d ν (tfCanonicalMinimizer d 1 1) (s • x) ^ 2 := by
      ext x
      rw [tfKernelConv_canonicalMinimizer_eq_scaling ha hb hμ x, mul_pow]
    rw [hpt, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun z : ℝ^[d] ↦ tfKernelConv d ν (tfCanonicalMinimizer d 1 1) z ^ 2) s (hR := hs.le),
      finrank_euclideanSpace_fin, smul_eq_mul, hsd, ← mul_assoc]
    congr 1
    field_simp [hab.ne']
  rw [integral_sq_tfCanonicalMinimizer_scaling hd ha hb, hconv_sq]
  dsimp only [ν]
  ring

private lemma tfKernelConv_sub_self_eq {d : ℕ} (hd : 1 ≤ d) {ν M : ℝ} (hν : 0 < ν)
    {f : ℝ^[d] → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ y, ‖f y‖ ≤ M) (x : ℝ^[d]) :
    tfKernelConv d ν f x - f x =
      ∫ z : ℝ^[d], tfTrialKernel d 1 z * (f (x + (√ν)⁻¹ • z) - f x) := by
  have hs : 0 < √ν := Real.sqrt_pos.mpr hν
  have hν_eq : ν = 1 * (√ν) ^ 2 := by rw [one_mul, Real.sq_sqrt hν.le]
  have h1 : tfKernelConv d ν f x = ∫ u : ℝ^[d], tfTrialKernel d ν u * f (x + u) := by
    rw [tfKernelConv_apply]
    have hcomm : (fun y : ℝ^[d] ↦ tfTrialKernel d ν (x - y) * f y) =
        fun y ↦ tfTrialKernel d ν (y - x) * f ((y - x) + x) := by
      ext y
      rw [tfTrialKernel_sub_comm, sub_add_cancel]
    rw [hcomm, (measurePreserving_sub_right volume x).integral_comp
      (Homeomorph.subRight x).measurableEmbedding
      (fun u ↦ tfTrialKernel d ν u * f (u + x))]
    congr 1; ext u; rw [add_comm]
  have h2 : (∫ u : ℝ^[d], tfTrialKernel d ν u * f (x + u)) =
      ∫ z : ℝ^[d], tfTrialKernel d 1 z * f (x + (√ν)⁻¹ • z) := by
    have hpt : (fun u : ℝ^[d] ↦ tfTrialKernel d ν u * f (x + u)) =
        fun u ↦ (√ν) ^ d * (tfTrialKernel d 1 (√ν • u) * f (x + (√ν)⁻¹ • (√ν • u))) := by
      ext u
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      conv_lhs => rw [hν_eq, tfTrialKernel_smul_eq one_pos hs u]
      ring
    rw [hpt, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun z : ℝ^[d] ↦ tfTrialKernel d 1 z * f (x + (√ν)⁻¹ • z)) √ν (hR := hs.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hs.ne'), one_mul]
  have hf_shift_meas : Measurable (fun z : ℝ^[d] ↦ f (x + (√ν)⁻¹ • z)) :=
    hf_meas.comp (measurable_const.add (measurable_id.const_smul (√ν)⁻¹))
  have hint_shift : Integrable (fun z : ℝ^[d] ↦
      tfTrialKernel d 1 z * f (x + (√ν)⁻¹ • z)) volume := by
    refine ((integrable_tfTrialKernel hd one_pos).const_mul M).mono'
      ((continuous_tfTrialKernel 1).aestronglyMeasurable.mul hf_shift_meas.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z ↦ ?_
    have hk := (tfTrialKernel_pos hd one_pos z).le
    rw [norm_mul, Real.norm_of_nonneg hk, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bdd _) hk
  have hint_const : Integrable (fun z : ℝ^[d] ↦ tfTrialKernel d 1 z * f x) volume :=
    (integrable_tfTrialKernel hd one_pos).mul_const (f x)
  have hsub := (integral_sub hint_shift hint_const).symm
  have hconst_val : f x = ∫ z : ℝ^[d], tfTrialKernel d 1 z * f x := by
    rw [integral_mul_const, integral_tfTrialKernel hd one_pos, one_mul]
  calc tfKernelConv d ν f x - f x
      = (∫ z : ℝ^[d], tfTrialKernel d 1 z * f (x + (√ν)⁻¹ • z)) -
          ∫ z : ℝ^[d], tfTrialKernel d 1 z * f x := by
        rw [h1, h2, ← hconst_val]
    _ = ∫ z : ℝ^[d], tfTrialKernel d 1 z * (f (x + (√ν)⁻¹ • z) - f x) := by
        rw [hsub]
        congr 1; ext z; ring

private lemma tendsto_translation_sq_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun h : ℝ^[d] ↦
      ∫ x : ℝ^[d], (tfCanonicalMinimizer d 1 1 (x + h) - tfCanonicalMinimizer d 1 1 x) ^ 2)
      (𝓝 0) (𝓝 0) := by
  let R := tfRadius d 1 1
  let B : Set ℝ^[d] := Metric.ball 0 (R + 1)
  have hR : 0 < R := tfRadius_pos d one_pos one_pos
  have hvol_B : volume B ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 (by positivity)]; exact ENNReal.ofReal_ne_top
  have hdom : Integrable (B.indicator (fun _ ↦ (9 / 4 : ℝ))) volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet (9 / 4 : ℝ) (Or.inr hvol_B))
  have hmeas : ∀ᶠ h : ℝ^[d] in 𝓝 0,
      AEStronglyMeasurable
        (fun x : ℝ^[d] ↦ (tfCanonicalMinimizer d 1 1 (x + h) -
          tfCanonicalMinimizer d 1 1 x) ^ 2) volume := by
    refine Eventually.of_forall fun h ↦ ?_
    exact ((((measurable_tfCanonicalMinimizer d 1 1).comp (measurable_id.add_const h)).sub
      (measurable_tfCanonicalMinimizer d 1 1)).pow_const 2).aestronglyMeasurable
  have hbdd : ∀ᶠ h : ℝ^[d] in 𝓝 0, ∀ᵐ x : ℝ^[d],
      ‖(tfCanonicalMinimizer d 1 1 (x + h) - tfCanonicalMinimizer d 1 1 x) ^ 2‖ ≤
        B.indicator (fun _ ↦ (9 / 4 : ℝ)) x := by
    have hnhds : Metric.ball (0 : ℝ^[d]) 1 ∈ 𝓝 (0 : ℝ^[d]) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [hnhds] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      have h0a := tfCanonicalMinimizer_nonneg (d := d) zero_le_one zero_le_one (x + h)
      have h1a : tfCanonicalMinimizer d 1 1 (x + h) ≤ 3 / 2 := by
        simpa using tfCanonicalMinimizer_le_const (d := d) zero_le_one zero_le_one (x + h)
      have h0b := tfCanonicalMinimizer_nonneg (d := d) zero_le_one zero_le_one x
      have h1b : tfCanonicalMinimizer d 1 1 x ≤ 3 / 2 := by
        simpa using tfCanonicalMinimizer_le_const (d := d) zero_le_one zero_le_one x
      nlinarith
    · rw [indicator_of_notMem hxB]
      have hx_ge : R + 1 ≤ ‖x‖ := by
        simpa only [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
      have hx_out : x ∉ Metric.ball (0 : ℝ^[d]) R := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]; linarith
      have hxh_out : x + h ∉ Metric.ball (0 : ℝ^[d]) R := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]
        have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
          calc ‖x‖ = ‖(x + h) - h‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
        linarith
      rw [tfCanonicalMinimizer_def, indicator_of_notMem hxh_out, indicator_of_notMem hx_out,
        sub_self, zero_pow (by decide)]
  let e₀ : ℝ^[d] := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hnt : Nontrivial ℝ^[d] := by
    refine nontrivial_of_ne e₀ 0 fun h0 ↦ ?_
    have hn := congrArg norm h0
    rw [PiLp.norm_single, norm_one, norm_zero] at hn
    norm_num at hn
  have hae_sphere : ∀ᵐ x : ℝ^[d], ‖x‖ ≠ R := by
    have hnull : volume (Metric.sphere (0 : ℝ^[d]) R) = 0 := Measure.addHaar_sphere volume 0 R
    have h1 : ∀ᵐ x : ℝ^[d], x ∉ Metric.sphere (0 : ℝ^[d]) R := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hnull
    refine h1.mono fun x hx ↦ ?_
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hlim_ae : ∀ᵐ x : ℝ^[d],
      Tendsto (fun h : ℝ^[d] ↦
        (tfCanonicalMinimizer d 1 1 (x + h) - tfCanonicalMinimizer d 1 1 x) ^ 2)
        (𝓝 0) (𝓝 0) := by
    refine hae_sphere.mono fun x hxR ↦ ?_
    rcases lt_or_gt_of_ne hxR with hlt | hgt
    · have hmem_nhds : Metric.ball (0 : ℝ^[d]) (R - ‖x‖) ∈ 𝓝 (0 : ℝ^[d]) :=
        Metric.ball_mem_nhds 0 (sub_pos.mpr hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_nhds] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hx_in : x ∈ Metric.ball (0 : ℝ^[d]) R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hlt
      have hxh_in : x + h ∈ Metric.ball (0 : ℝ^[d]) R := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [norm_add_le x h]
      rw [tfCanonicalMinimizer_def, indicator_of_mem hxh_in, indicator_of_mem hx_in,
        sub_self, zero_pow (by decide)]
    · have hmem_nhds : Metric.ball (0 : ℝ^[d]) (‖x‖ - R) ∈ 𝓝 (0 : ℝ^[d]) :=
        Metric.ball_mem_nhds 0 (sub_pos.mpr hgt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_nhds] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hx_out : x ∉ Metric.ball (0 : ℝ^[d]) R := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hgt.le
      have hxh_out : x + h ∉ Metric.ball (0 : ℝ^[d]) R := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]
        have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
          calc ‖x‖ = ‖(x + h) - h‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
        linarith
      rw [tfCanonicalMinimizer_def, indicator_of_notMem hxh_out, indicator_of_notMem hx_out,
        sub_self, zero_pow (by decide)]
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence _ hmeas hbdd hdom hlim_ae

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
  calc b ≤ max 0 b := le_max_right 0 b
    _ = √(max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
    _ ≤ √x := Real.sqrt_le_sqrt hx

/-- Strong $L^2(\mathbb{R}^d)$ approximate-identity convergence
$\int_{\mathbb{R}^d} ((g_\nu * \varrho_{1,1}^{\mathrm{TF}})(x) -
\varrho_{1,1}^{\mathrm{TF}}(x))^2 \, dx \to 0$ as $\nu \to +\infty$ for $d \ge 1$. -/
theorem tendsto_integral_sub_sq_tfKernelConv_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun ν : ℝ ↦
      ∫ x : ℝ^[d],
        (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2)
      atTop (𝓝 0) := by
  have hadm := tfCanonicalMinimizer_admissible hd one_pos one_pos
  have hρ_sq := hadm.integrable_sq
  let Δ : ℝ^[d] → ℝ := fun h ↦
    ∫ x : ℝ^[d], (tfCanonicalMinimizer d 1 1 (x + h) - tfCanonicalMinimizer d 1 1 x) ^ 2
  have hΔ_meas : Measurable Δ := by
    have hm : Measurable (fun p : ℝ^[d] × ℝ^[d] ↦
        (tfCanonicalMinimizer d 1 1 (p.1 + p.2) - tfCanonicalMinimizer d 1 1 p.1) ^ 2) :=
      ((((measurable_tfCanonicalMinimizer d 1 1).comp (measurable_fst.add measurable_snd)).sub
        ((measurable_tfCanonicalMinimizer d 1 1).comp measurable_fst)).pow_const 2)
    exact (hm.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
  have hint_diff : ∀ h : ℝ^[d],
      Integrable (fun x : ℝ^[d] ↦
        (tfCanonicalMinimizer d 1 1 (x + h) - tfCanonicalMinimizer d 1 1 x) ^ 2) volume := by
    intro h
    have hshift : Integrable (fun x : ℝ^[d] ↦ tfCanonicalMinimizer d 1 1 (x + h) ^ 2) volume := by
      have hcomp := (measurePreserving_sub_right volume (-h)).integrable_comp_of_integrable hρ_sq
      simpa only [Function.comp_def, sub_neg_eq_add] using hcomp
    have hmeas_d : AEStronglyMeasurable (fun x : ℝ^[d] ↦
        (tfCanonicalMinimizer d 1 1 (x + h) - tfCanonicalMinimizer d 1 1 x) ^ 2) volume :=
      ((((measurable_tfCanonicalMinimizer d 1 1).comp (measurable_id.add_const h)).sub
        (measurable_tfCanonicalMinimizer d 1 1)).pow_const 2).aestronglyMeasurable
    refine ((hshift.const_mul 2).add (hρ_sq.const_mul 2)).mono' hmeas_d ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (tfCanonicalMinimizer d 1 1 (x + h) + tfCanonicalMinimizer d 1 1 x)]
  have hΔ_bdd : ∀ h : ℝ^[d], 0 ≤ Δ h ∧
      Δ h ≤ 4 * ∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2 := by
    intro h
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    have hshift : Integrable (fun x : ℝ^[d] ↦ tfCanonicalMinimizer d 1 1 (x + h) ^ 2) volume := by
      have hcomp := (measurePreserving_sub_right volume (-h)).integrable_comp_of_integrable hρ_sq
      simpa only [Function.comp_def, sub_neg_eq_add] using hcomp
    have hshift_eq : (∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 (x + h) ^ 2) =
        ∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2 := by
      have hmp := (measurePreserving_sub_right volume (-h)).integral_comp
        (Homeomorph.subRight (-h)).measurableEmbedding
        (fun x ↦ tfCanonicalMinimizer d 1 1 x ^ 2)
      simpa only [Function.comp_def, sub_neg_eq_add] using hmp
    have hm := integral_mono (hint_diff h) ((hshift.const_mul 2).add (hρ_sq.const_mul 2))
      fun x ↦ by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (tfCanonicalMinimizer d 1 1 (x + h) + tfCanonicalMinimizer d 1 1 x)]
    have had := integral_add (hshift.const_mul 2) (hρ_sq.const_mul 2)
    dsimp only [Pi.add_apply] at had hm
    rw [had, integral_const_mul, integral_const_mul, hshift_eq] at hm
    dsimp only [Δ]
    linarith
  let M₂ := 4 * ∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2
  have hdom_z : Integrable (fun z : ℝ^[d] ↦ M₂ * tfTrialKernel d 1 z) volume :=
    (integrable_tfTrialKernel hd one_pos).const_mul M₂
  have hupper_tendsto : Tendsto (fun ν : ℝ ↦
      ∫ z : ℝ^[d], tfTrialKernel d 1 z * Δ ((√ν)⁻¹ • z)) atTop (𝓝 0) := by
    have hmeas_z : ∀ᶠ ν : ℝ in atTop,
        AEStronglyMeasurable (fun z : ℝ^[d] ↦ tfTrialKernel d 1 z * Δ ((√ν)⁻¹ • z)) volume :=
      Eventually.of_forall fun ν ↦
        (((continuous_tfTrialKernel 1).measurable.mul
          (hΔ_meas.comp (measurable_id.const_smul (√ν)⁻¹))).aestronglyMeasurable)
    have hbdd_z : ∀ᶠ ν : ℝ in atTop, ∀ᵐ z : ℝ^[d],
        ‖tfTrialKernel d 1 z * Δ ((√ν)⁻¹ • z)‖ ≤ M₂ * tfTrialKernel d 1 z := by
      refine Eventually.of_forall fun ν ↦ Eventually.of_forall fun z ↦ ?_
      have hk := (tfTrialKernel_pos hd one_pos z).le
      have hΔ_z := hΔ_bdd ((√ν)⁻¹ • z)
      rw [norm_mul, Real.norm_of_nonneg hk, Real.norm_of_nonneg hΔ_z.1, mul_comm]
      exact mul_le_mul_of_nonneg_right hΔ_z.2 hk
    have hlim_z : ∀ᵐ z : ℝ^[d],
        Tendsto (fun ν : ℝ ↦ tfTrialKernel d 1 z * Δ ((√ν)⁻¹ • z)) atTop (𝓝 0) := by
      refine Eventually.of_forall fun z ↦ ?_
      have hinv : Tendsto (fun ν : ℝ ↦ (√ν)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
      have hsmul : Tendsto (fun ν : ℝ ↦ (√ν)⁻¹ • z) atTop (𝓝 0) := by
        simpa only [zero_smul] using hinv.smul_const z
      have hΔ_lim : Tendsto (fun ν : ℝ ↦ Δ ((√ν)⁻¹ • z)) atTop (𝓝 0) :=
        (tendsto_translation_sq_canonicalMinimizer hd).comp hsmul
      simpa only [mul_zero] using (tendsto_const_nhds (x := tfTrialKernel d 1 z)).mul hΔ_lim
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence _ hmeas_z hbdd_z hdom_z hlim_z
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    hupper_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have hpt_le : ∀ x : ℝ^[d],
      (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2 ≤
        ∫ z : ℝ^[d], tfTrialKernel d 1 z *
          (tfCanonicalMinimizer d 1 1 (x + (√ν)⁻¹ • z) - tfCanonicalMinimizer d 1 1 x) ^ 2 := by
    intro x
    let g_x : ℝ^[d] → ℝ := fun z ↦
      tfCanonicalMinimizer d 1 1 (x + (√ν)⁻¹ • z) - tfCanonicalMinimizer d 1 1 x
    have hg_meas : AEStronglyMeasurable g_x volume :=
      ((((measurable_tfCanonicalMinimizer d 1 1).comp
        (measurable_const.add (measurable_id.const_smul (√ν)⁻¹))).sub
        measurable_const)).aestronglyMeasurable
    have hg_bdd : ∀ z : ℝ^[d], ‖g_x z‖ ≤ 3 := fun z ↦ by
      dsimp only [g_x]
      have h1 := norm_tfCanonicalMinimizer_le (d := d) zero_le_one zero_le_one (x + (√ν)⁻¹ • z)
      have h2 := norm_tfCanonicalMinimizer_le (d := d) zero_le_one zero_le_one x
      linarith [norm_sub_le (tfCanonicalMinimizer d 1 1 (x + (√ν)⁻¹ • z))
        (tfCanonicalMinimizer d 1 1 x)]
    have hk0 : ∀ (h : ℝ^[d] → ℝ),
        tfKernelConv d 1 h 0 = ∫ z : ℝ^[d], tfTrialKernel d 1 z * h z := fun h ↦ by
      rw [tfKernelConv_apply]
      congr 1; ext z
      rw [tfTrialKernel_sub_comm 1 0 z, sub_zero]
    have hj := tfKernelConv_sq_le_pt hd one_pos hg_meas hg_bdd 0
    rw [hk0, hk0] at hj
    rw [tfKernelConv_sub_self_eq hd hν (measurable_tfCanonicalMinimizer d 1 1)
      (norm_tfCanonicalMinimizer_le zero_le_one zero_le_one) x]
    exact hj
  let G : ℝ^[d] × ℝ^[d] → ℝ := fun p ↦
    tfTrialKernel d 1 p.2 *
      (tfCanonicalMinimizer d 1 1 (p.1 + (√ν)⁻¹ • p.2) - tfCanonicalMinimizer d 1 1 p.1) ^ 2
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ^[d] × ℝ^[d] ↦ tfTrialKernel d 1 p.2) :=
      (continuous_tfTrialKernel 1).measurable.comp measurable_snd
    have hm2 : Measurable (fun p : ℝ^[d] × ℝ^[d] ↦
        (tfCanonicalMinimizer d 1 1 (p.1 + (√ν)⁻¹ • p.2) - tfCanonicalMinimizer d 1 1 p.1) ^ 2) :=
      ((((measurable_tfCanonicalMinimizer d 1 1).comp
        (measurable_fst.add (measurable_snd.const_smul (√ν)⁻¹))).sub
        ((measurable_tfCanonicalMinimizer d 1 1).comp measurable_fst)).pow_const 2)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hG_int : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff' hG_meas).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun z ↦
        (hint_diff ((√ν)⁻¹ • z)).const_mul (tfTrialKernel d 1 z)
    · have heq : ∀ z : ℝ^[d], (∫ x : ℝ^[d], ‖G (x, z)‖) =
          tfTrialKernel d 1 z * Δ ((√ν)⁻¹ • z) := fun z ↦ by
        have hk := (tfTrialKernel_pos hd one_pos z).le
        have hpt : (fun x : ℝ^[d] ↦ ‖G (x, z)‖) =
            fun x ↦ tfTrialKernel d 1 z *
              (tfCanonicalMinimizer d 1 1 (x + (√ν)⁻¹ • z) - tfCanonicalMinimizer d 1 1 x) ^ 2 := by
          ext x
          dsimp only [G]
          rw [norm_mul, Real.norm_of_nonneg hk, Real.norm_of_nonneg (sq_nonneg _)]
        rw [hpt, integral_const_mul]
      have hmeas_int : AEStronglyMeasurable (fun z : ℝ^[d] ↦ ∫ x : ℝ^[d], ‖G (x, z)‖) volume :=
        (((continuous_tfTrialKernel 1).measurable.mul
          (hΔ_meas.comp (measurable_id.const_smul (√ν)⁻¹))).aestronglyMeasurable).congr
          (Eventually.of_forall fun z ↦ (heq z).symm)
      refine hdom_z.mono' hmeas_int (Eventually.of_forall fun z ↦ ?_)
      have hk := (tfTrialKernel_pos hd one_pos z).le
      rw [heq z, Real.norm_of_nonneg (mul_nonneg hk (hΔ_bdd _).1), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΔ_bdd _).2 hk
  have hlhs_int : Integrable (fun x : ℝ^[d] ↦
      (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2)
      volume := by
    have hf2 := integrable_pow_tfKernelConv_canonicalMinimizer hd one_pos one_pos hν 2 (by decide)
    have hmeas_l : AEStronglyMeasurable (fun x : ℝ^[d] ↦
        (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2)
        volume :=
      (((integrable_tfKernelConv_canonicalMinimizer hd one_pos one_pos hν).aestronglyMeasurable.sub
        (measurable_tfCanonicalMinimizer d 1 1).aestronglyMeasurable).pow 2)
    refine ((hf2.const_mul 2).add (hρ_sq.const_mul 2)).mono' hmeas_l ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x +
      tfCanonicalMinimizer d 1 1 x)]
  calc (∫ x : ℝ^[d],
          (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2)
      ≤ ∫ x : ℝ^[d], ∫ z : ℝ^[d], G (x, z) :=
        integral_mono hlhs_int hG_int.integral_prod_left hpt_le
    _ = ∫ p : ℝ^[d] × ℝ^[d], G p ∂(volume.prod volume) := (integral_prod G hG_int).symm
    _ = ∫ z : ℝ^[d], ∫ x : ℝ^[d], G (x, z) := integral_prod_symm G hG_int
    _ = ∫ z : ℝ^[d], tfTrialKernel d 1 z * Δ ((√ν)⁻¹ • z) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [G, Δ]
        exact integral_const_mul _ _

/-- Convergence of the $L^2(\mathbb{R}^d)$ norm squared
$\int_{\mathbb{R}^d} (g_\nu * \varrho_{1,1}^{\mathrm{TF}})(x)^2 \, dx \to
\int_{\mathbb{R}^d} \varrho_{1,1}^{\mathrm{TF}}(x)^2 \, dx$ as $\nu \to +\infty$ for $d \ge 1$. -/
theorem tendsto_integral_sq_tfKernelConv_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun ν : ℝ ↦ ∫ x : ℝ^[d], tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ^ 2)
      atTop (𝓝 (∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2)) := by
  let R := tfRadius d 1 1
  let B₁ : Set ℝ^[d] := Metric.ball 0 R
  have hR : 0 < R := tfRadius_pos d one_pos one_pos
  have hvol_fin : volume B₁ ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 hR.le]; exact ENNReal.ofReal_ne_top
  have hB₁_nn : 0 ≤ volume.real B₁ := measureReal_nonneg
  have hadm := tfCanonicalMinimizer_admissible hd one_pos one_pos
  have hρ_sq := hadm.integrable_sq
  have hsub_lim := tendsto_integral_sub_sq_tfKernelConv_canonicalMinimizer hd
  rw [Metric.tendsto_nhds] at hsub_lim ⊢
  intro ε hε
  let δ : ℝ := ε / (2 * (volume.real B₁ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcoef_pos : 0 < 9 / (4 * δ) := by positivity
  have hev := hsub_lim ((ε / 2) / (9 / (4 * δ))) (div_pos (half_pos hε) hcoef_pos)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with ν hν hν_err
  rw [Real.dist_eq, sub_zero] at hν_err
  have herr_nn : 0 ≤ ∫ x : ℝ^[d],
      (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg herr_nn] at hν_err
  have hle_sq := integral_sq_tfKernelConv_le hd one_pos one_pos hν
  have hf_sq := integrable_pow_tfKernelConv_canonicalMinimizer hd one_pos one_pos hν 2 (by decide)
  have herr_int : Integrable (fun x : ℝ^[d] ↦
      (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2)
      volume := by
    have hmeas_l : AEStronglyMeasurable (fun x : ℝ^[d] ↦
        (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2)
        volume :=
      (((integrable_tfKernelConv_canonicalMinimizer hd one_pos one_pos hν).aestronglyMeasurable.sub
        (measurable_tfCanonicalMinimizer d 1 1).aestronglyMeasurable).pow 2)
    refine ((hf_sq.const_mul 2).add (hρ_sq.const_mul 2)).mono' hmeas_l ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x +
      tfCanonicalMinimizer d 1 1 x)]
  have hind_int : Integrable (B₁.indicator (fun _ ↦ δ)) volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet δ (Or.inr hvol_fin))
  have hpw : ∀ x : ℝ^[d],
      tfCanonicalMinimizer d 1 1 x ^ 2 -
          tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ^ 2 ≤
        (9 / (4 * δ)) *
          (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2 +
          B₁.indicator (fun _ ↦ δ) x := fun x ↦ by
    by_cases hx : x ∈ B₁
    · rw [indicator_of_mem hx]
      have hρx : tfCanonicalMinimizer d 1 1 x = 3 / 2 := by
        rw [tfCanonicalMinimizer_def, indicator_of_mem hx]; norm_num
      have hfx_nn := (tfKernelConv_canonicalMinimizer_pos hd one_pos one_pos hν x).le
      have hfx_le : tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ≤ 3 / 2 := by
        simpa using tfKernelConv_canonicalMinimizer_le hd one_pos one_pos hν x
      set t := 3 / 2 - tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x
      have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
      have h1 : tfCanonicalMinimizer d 1 1 x ^ 2 -
          tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ^ 2 ≤ 3 * t := by
        rw [hρx]
        have heq : (3 / 2 : ℝ) ^ 2 - tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ^ 2 =
            ((3 / 2 : ℝ) + tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x) * t := by
          dsimp only [t]; ring
        rw [heq]
        nlinarith
      have h2 : 3 * t ≤ (9 / (4 * δ)) * t ^ 2 + δ := by
        have hsq : 0 ≤ (3 * t - 2 * δ) ^ 2 := sq_nonneg _
        have halg : 4 * δ * ((9 / (4 * δ)) * t ^ 2 + δ - 3 * t) = (3 * t - 2 * δ) ^ 2 := by
          field_simp [hδ.ne']; ring
        have hpos_mul : 0 ≤ 4 * δ * ((9 / (4 * δ)) * t ^ 2 + δ - 3 * t) := halg.symm ▸ hsq
        have hnn_inner := nonneg_of_mul_nonneg_right hpos_mul (by positivity : 0 < 4 * δ)
        linarith
      have ht_sq : (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x -
          tfCanonicalMinimizer d 1 1 x) ^ 2 = t ^ 2 := by
        rw [hρx]; dsimp only [t]; ring
      rw [ht_sq]; linarith
    · rw [indicator_of_notMem hx]
      have hρx : tfCanonicalMinimizer d 1 1 x = 0 := by
        rw [tfCanonicalMinimizer_def, indicator_of_notMem hx]
      rw [hρx]
      have hnn1 : 0 ≤ (9 / (4 * δ)) *
          (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - 0) ^ 2 := by positivity
      have hnn2 : 0 ≤ tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x ^ 2 := sq_nonneg _
      linarith
  have hm := integral_mono (hρ_sq.sub hf_sq) ((herr_int.const_mul (9 / (4 * δ))).add hind_int) hpw
  have hsub_int := integral_sub hρ_sq hf_sq
  have hadd_int := integral_add (herr_int.const_mul (9 / (4 * δ))) hind_int
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int hm
  rw [hsub_int, hadd_int, integral_const_mul,
    integral_indicator_const _ measurableSet_ball, smul_eq_mul] at hm
  have hterm1 : (9 / (4 * δ)) * (∫ x : ℝ^[d],
      (tfKernelConv d ν (tfCanonicalMinimizer d 1 1) x - tfCanonicalMinimizer d 1 1 x) ^ 2) <
      ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hν_err hcoef_pos
    rwa [mul_div_cancel₀ _ hcoef_pos.ne'] at hmul
  have hterm2 : volume.real B₁ * δ < ε / 2 := by
    dsimp only [δ]
    have h1 : volume.real B₁ < volume.real B₁ + 1 := by linarith
    calc volume.real B₁ * (ε / (2 * (volume.real B₁ + 1)))
        < (volume.real B₁ + 1) * (ε / (2 * (volume.real B₁ + 1))) :=
          mul_lt_mul_of_pos_right h1 hδ
      _ = ε / 2 := by field_simp [(by positivity : 0 < volume.real B₁ + 1).ne']
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_sq)]
  linarith

end ConvolutionAndApproxIdentity

end Papers.arxiv_2608_29876

end
end
