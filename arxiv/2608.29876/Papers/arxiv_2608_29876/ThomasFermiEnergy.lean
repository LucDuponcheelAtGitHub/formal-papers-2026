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

public import Papers.arxiv_2608_29876.ThomasFermiTrial

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Smooth Thomas--Fermi Trial State and Energy Asymptotics

Constructs the smooth regularized unit-mass trial state
$u_\mu = \sqrt{g_\mu * \varrho_{a,b}^{\mathrm{TF}}} \in H^1(\mathbb{R}^d)$ with kinetic energy
bound $\|\nabla u_\mu\|_{L^2}^2 \le \mu / 4$, establishes the Thomas--Fermi variational upper
bound on $E_{a,b}^{\mathrm{NLS}}$ in dimensions $1 \le d \le 2$, and proves the exact
Thomas--Fermi energy convergence
$\lim \frac{b}{a^2} E_{a,b}^{\mathrm{NLS}} = E_{1,1}^{\mathrm{TF}}$ under standard Lean axioms.

## Main declarations

* **Smooth trial state and energy upper bound**:
  `exists_tfTrialState`, `exists_tfTrialState_energy_le`, `nlsInfEnergy_le_tf_upper`.
* **Thomas--Fermi energy limit**:
  `tendsto_nlsInfEnergy_tf_1d`, `tendsto_nlsInfEnergy_tf_2d`, `tendsto_nlsInfEnergy_tf`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{sec:tf}` — `exists_tfTrialState`, `exists_tfTrialState_energy_le`,
  `nlsInfEnergy_le_tf_upper`.
* `\label{cv:energy-TF}` (Theorem 1.2(i), energy convergence) — `tendsto_nlsInfEnergy_tf_1d`,
  `tendsto_nlsInfEnergy_tf_2d`, `tendsto_nlsInfEnergy_tf`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise Gradient

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section SmoothTrialState

private def tfKernelGrad (d : ℕ) (μ : ℝ) (z : ℝ^[d]) : ℝ^[d] :=
  if z = 0 then 0 else -(√μ * tfTrialKernel d μ z / ‖z‖) • z

private lemma tfKernelGrad_apply_ne {d : ℕ} (μ : ℝ) {z : ℝ^[d]} (hz : z ≠ 0) :
    tfKernelGrad d μ z = -(√μ * tfTrialKernel d μ z / ‖z‖) • z := by
  rw [tfKernelGrad]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

private lemma tfTrialKernel_le_zero {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) (z : ℝ^[d]) :
    tfTrialKernel d μ z ≤ tfTrialKernel d μ 0 := by
  rw [tfTrialKernel_apply, tfTrialKernel_apply, norm_zero, mul_zero, neg_zero, Real.exp_zero]
  have h0_pos : 0 < tfTrialKernel d μ 0 := tfTrialKernel_pos hd hμ 0
  rw [tfTrialKernel_apply, norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0_pos
  have hexp : Real.exp (-(√μ * ‖z‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg z)))
  nlinarith

private lemma norm_tfKernelGrad_le {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) (z : ℝ^[d]) :
    ‖tfKernelGrad d μ z‖ ≤ √μ * tfTrialKernel d μ z := by
  by_cases hz : z = 0
  · subst hz
    simp only [tfKernelGrad, ↓reduceIte, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg μ) (tfTrialKernel_pos hd hμ 0).le
  · rw [tfKernelGrad_apply_ne μ hz, norm_smul, Real.norm_eq_abs, abs_neg]
    have hnn : 0 ≤ √μ * tfTrialKernel d μ z / ‖z‖ :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg μ) (tfTrialKernel_pos hd hμ z).le) (norm_nonneg z)
    rw [abs_of_nonneg hnn, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private lemma norm_tfKernelGrad_le_const {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) (z : ℝ^[d]) :
    ‖tfKernelGrad d μ z‖ ≤ √μ * tfTrialKernel d μ 0 :=
  (norm_tfKernelGrad_le hd hμ z).trans
    (mul_le_mul_of_nonneg_left (tfTrialKernel_le_zero hd hμ z) (Real.sqrt_nonneg μ))

private lemma abs_exp_neg_sub_exp_neg_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  have hmono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
      linarith [Real.add_one_le_exp (-(v - u))]
    have h2 : 0 ≤ 1 - Real.exp (-(v - u)) := by
      have : Real.exp (-(v - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hmul]
    calc Real.exp (-u) * (1 - Real.exp (-(v - u)))
        ≤ 1 * (1 - Real.exp (-(v - u))) := mul_le_mul_of_nonneg_right h3 h2
      _ = 1 - Real.exp (-(v - u)) := one_mul _
      _ ≤ v - u := by linarith
  rcases le_total s t with hst | hts
  · have hle : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hmono hs hst
  · have hle : Real.exp (-s) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hmono ht hts

private lemma norm_tfTrialKernel_sub_le {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (u v : ℝ^[d]) :
    ‖tfTrialKernel d μ u - tfTrialKernel d μ v‖ ≤ √μ * tfTrialKernel d μ 0 * ‖u - v‖ := by
  have hC_pos : 0 < tfTrialKernel d μ 0 := tfTrialKernel_pos hd hμ 0
  have hC_eq : tfTrialKernel d μ 0 =
      (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
        μ ^ ((d : ℝ) / 2) := by
    rw [tfTrialKernel_apply, norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [tfTrialKernel_apply, tfTrialKernel_apply, ← hC_eq, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos hC_pos]
  have hexp := abs_exp_neg_sub_exp_neg_le
    (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg u))
    (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg v))
  have hsub : |√μ * ‖u‖ - √μ * ‖v‖| ≤ √μ * ‖u - v‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg μ)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (Real.sqrt_nonneg μ)
  calc tfTrialKernel d μ 0 * |Real.exp (-(√μ * ‖u‖)) - Real.exp (-(√μ * ‖v‖))|
      ≤ tfTrialKernel d μ 0 * (√μ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hexp.trans hsub) hC_pos.le
    _ = √μ * tfTrialKernel d μ 0 * ‖u - v‖ := by ring

private lemma hasGradientAt_tfTrialKernel {d : ℕ} {μ : ℝ} {z : ℝ^[d]} (hz : z ≠ 0) :
    HasGradientAt (tfTrialKernel d μ) (tfKernelGrad d μ z) z := by
  have hnsq_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : HasGradientAt (fun y : ℝ^[d] ↦ ‖y‖ ^ 2) ((2 : ℝ) • z) z := by
    simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : ℝ^[d]) z
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(‖z‖ ^ 2))) (‖z‖ ^ 2) :=
    Real.hasDerivAt_sqrt hnsq_ne
  have hneg : HasDerivAt (fun t : ℝ ↦ -(√μ * √t))
      (-(√μ * (1 / (2 * √(‖z‖ ^ 2))))) (‖z‖ ^ 2) :=
    (hsqrt.const_mul (√μ)).neg
  let C : ℝ := (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (d : ℝ))) *
    μ ^ ((d : ℝ) / 2)
  have hexp : HasDerivAt (fun t : ℝ ↦ C * Real.exp (-(√μ * √t)))
      (C * (Real.exp (-(√μ * √(‖z‖ ^ 2))) * -(√μ * (1 / (2 * √(‖z‖ ^ 2)))))) (‖z‖ ^ 2) :=
    ((Real.hasDerivAt_exp _).comp (‖z‖ ^ 2) hneg).const_mul C
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : ℝ^[d] ↦ ‖y‖ ^ 2) hexp hsq
  have hfun : (fun t : ℝ ↦ C * Real.exp (-(√μ * √t))) ∘ (fun y : ℝ^[d] ↦ ‖y‖ ^ 2) =
      tfTrialKernel d μ := by
    ext y
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg y), tfTrialKernel_apply, C]
  rw [hfun] at hcomp
  have hvec : (C * (Real.exp (-(√μ * √(‖z‖ ^ 2))) * -(√μ * (1 / (2 * √(‖z‖ ^ 2)))))) •
      ((2 : ℝ) • z) = tfKernelGrad d μ z := by
    rw [tfKernelGrad_apply_ne μ hz, Real.sqrt_sq hnorm_pos.le, smul_smul, tfTrialKernel_apply]
    congr 1
    dsimp only [C]
    field_simp [hnorm_pos.ne']
  rwa [hvec] at hcomp

private lemma measurable_tfKernelGrad (d : ℕ) (μ : ℝ) :
    Measurable (tfKernelGrad d μ) := by
  have hcont_k : Continuous (tfTrialKernel d μ) := by
    rw [tfTrialKernel_def]; fun_prop
  have hmeas_ne : Measurable (fun z : ℝ^[d] ↦ -(√μ * tfTrialKernel d μ z / ‖z‖) • z) :=
    ((((measurable_const.mul hcont_k.measurable).div continuous_norm.measurable).neg).smul
      measurable_id)
  exact Measurable.ite (measurableSet_singleton (0 : ℝ^[d])) measurable_const hmeas_ne

private lemma continuousAt_tfKernelGrad {d : ℕ} (μ : ℝ) {z : ℝ^[d]} (hz : z ≠ 0) :
    ContinuousAt (tfKernelGrad d μ) z := by
  have hcont_k : Continuous (tfTrialKernel d μ) := by
    rw [tfTrialKernel_def]; fun_prop
  have hcont_ne : ContinuousAt (fun w : ℝ^[d] ↦ -(√μ * tfTrialKernel d μ w / ‖w‖) • w) z := by
    have hdiv : ContinuousAt (fun w : ℝ^[d] ↦ √μ * tfTrialKernel d μ w / ‖w‖) z :=
      (continuousAt_const.mul hcont_k.continuousAt).div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hz)
    exact hdiv.neg.smul continuousAt_id
  refine hcont_ne.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (tfKernelGrad_apply_ne μ hw).symm

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) : Nontrivial ℝ^[d] := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ ?_⟩⟩
  have h0 := congr_arg (fun v : ℝ^[d] ↦ v ⟨0, by omega⟩) h
  simp at h0

private lemma measurable_tfCanonicalMinimizer_local (d : ℕ) (a b : ℝ) :
    Measurable (tfCanonicalMinimizer d a b) := by
  rw [tfCanonicalMinimizer_def]
  exact measurable_const.indicator measurableSet_ball

private lemma integrable_ball_indicator_const {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    Integrable ((Metric.ball (0 : ℝ^[d]) R).indicator (fun _ ↦ c)) volume := by
  have hvol_fin : volume (Metric.ball (0 : ℝ^[d]) R) ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 hR.le]
    exact ENNReal.ofReal_ne_top
  exact memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet c (Or.inr hvol_fin))

private lemma norm_rho_smul_tfKernelGrad_le {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x y : ℝ^[d]) :
    ‖tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)‖ ≤
      (Metric.ball (0 : ℝ^[d]) (tfRadius d a b)).indicator
        (fun _ ↦ (3 * a / (2 * b)) * (√μ * tfTrialKernel d μ 0)) y := by
  have hM : 0 ≤ 3 * a / (2 * b) := by positivity
  by_cases hy : y ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b)
  · rw [indicator_of_mem hy, tfCanonicalMinimizer_def, indicator_of_mem hy, norm_smul,
      Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (norm_tfKernelGrad_le_const hd hμ (x - y)) hM
  · rw [indicator_of_notMem hy, tfCanonicalMinimizer_def, indicator_of_notMem hy, zero_smul,
      norm_zero]

private lemma integrable_rho_smul_tfKernelGrad {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    Integrable (fun y : ℝ^[d] ↦
      tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)) volume :=
  (integrable_ball_indicator_const hd (tfRadius_pos d ha hb)
    ((3 * a / (2 * b)) * (√μ * tfTrialKernel d μ 0))).mono'
    ((measurable_tfCanonicalMinimizer_local d a b).aestronglyMeasurable.smul
      ((measurable_tfKernelGrad d μ).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall (norm_rho_smul_tfKernelGrad_le hd ha hb hμ x))

private lemma integrable_kernel_mul_canonical {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    Integrable (fun y : ℝ^[d] ↦
      tfTrialKernel d μ (x - y) * tfCanonicalMinimizer d a b y) volume := by
  let R := tfRadius d a b
  let M := 3 * a / (2 * b)
  let C := tfTrialKernel d μ 0
  have hR : 0 < R := tfRadius_pos d ha hb
  have hM : 0 ≤ M := by positivity
  have hcont_k : Continuous (tfTrialKernel d μ) := by
    rw [tfTrialKernel_def]; fun_prop
  refine (integrable_ball_indicator_const hd hR (C * M)).mono' ?_ ?_
  · exact ((hcont_k.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      (measurable_tfCanonicalMinimizer_local d a b).aestronglyMeasurable
  · refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball (0 : ℝ^[d]) R
    · rw [indicator_of_mem hy, tfCanonicalMinimizer_def, indicator_of_mem hy, norm_mul,
        Real.norm_of_nonneg (tfTrialKernel_pos hd hμ (x - y)).le, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (tfTrialKernel_le_zero hd hμ (x - y)) hM
    · rw [indicator_of_notMem hy, tfCanonicalMinimizer_def, indicator_of_notMem hy, mul_zero,
        norm_zero]

private lemma hasGradientAt_tfKernelConv_canonical {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    HasGradientAt (tfKernelConv d μ (tfCanonicalMinimizer d a b))
      (∫ y : ℝ^[d], tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)) x := by
  have : Nontrivial ℝ^[d] := nontrivial_euclideanSpace hd
  let ρ := tfCanonicalMinimizer d a b
  let f := tfKernelConv d μ ρ
  let G := ∫ y : ℝ^[d], ρ y • tfKernelGrad d μ (x - y)
  let R := tfRadius d a b
  let M := 3 * a / (2 * b)
  let L := √μ * tfTrialKernel d μ 0
  have hR : 0 < R := tfRadius_pos d ha hb
  have hM : 0 ≤ M := by positivity
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg μ) (tfTrialKernel_pos hd hμ 0).le
  have hG_int := integrable_rho_smul_tfKernelGrad hd ha hb hμ x
  have hcont_k : Continuous (tfTrialKernel d μ) := by
    rw [tfTrialKernel_def]; fun_prop
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  let F : ℝ^[d] → ℝ^[d] → ℝ := fun x' y ↦
    ‖x' - x‖⁻¹ *
      ‖ρ y * (tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
        ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ)‖
  have hF_meas : ∀ x' : ℝ^[d], AEStronglyMeasurable (F x') volume := fun x' ↦ by
    have h1 : AEStronglyMeasurable (fun y : ℝ^[d] ↦ tfTrialKernel d μ (x' - y)) volume :=
      (hcont_k.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y : ℝ^[d] ↦ tfTrialKernel d μ (x - y)) volume :=
      (hcont_k.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have h3 : AEStronglyMeasurable
        (fun y : ℝ^[d] ↦ ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ) volume :=
      (((measurable_tfKernelGrad d μ).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable).inner
        aestronglyMeasurable_const
    exact aestronglyMeasurable_const.mul
      (((measurable_tfCanonicalMinimizer_local d a b).aestronglyMeasurable.mul
        ((h1.sub h2).sub h3)).norm)
  have hF_bound : ∀ x' y : ℝ^[d], ‖F x' y‖ ≤ (Metric.ball (0 : ℝ^[d]) R).indicator
      (fun _ ↦ M * (2 * L)) y := fun x' y ↦ by
    have hF_nn : 0 ≤ F x' y := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    rw [Real.norm_of_nonneg hF_nn]
    by_cases hy : y ∈ Metric.ball (0 : ℝ^[d]) R
    · rw [indicator_of_mem hy]
      by_cases hx' : x' = x
      · subst hx'
        simp only [F, sub_self, norm_zero, inv_zero, zero_mul]
        positivity
      · have hnorm_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx')
        have hlip : ‖tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y)‖ ≤ L * ‖x' - x‖ := by
          simpa only [sub_sub_sub_cancel_right] using
            norm_tfTrialKernel_sub_le hd hμ (x' - y) (x - y)
        have hinn : ‖⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ‖ ≤ L * ‖x' - x‖ :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_tfKernelGrad_le_const hd hμ (x - y)) (norm_nonneg _))
        have htri : ‖tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
            ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ‖ ≤ 2 * L * ‖x' - x‖ := by
          calc ‖tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
                ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ‖
              ≤ ‖tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y)‖ +
                ‖⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ‖ := norm_sub_le _ _
            _ ≤ L * ‖x' - x‖ + L * ‖x' - x‖ := add_le_add hlip hinn
            _ = 2 * L * ‖x' - x‖ := by ring
        have hρy : ‖ρ y‖ = M := by
          dsimp only [ρ]
          rw [tfCanonicalMinimizer_def, indicator_of_mem hy, Real.norm_of_nonneg hM]
        dsimp only [F]
        rw [norm_mul, hρy]
        calc ‖x' - x‖⁻¹ * (M * ‖tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
              ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ‖)
            ≤ ‖x' - x‖⁻¹ * (M * (2 * L * ‖x' - x‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hM)
                (inv_nonneg.mpr hnorm_pos.le)
          _ = M * (2 * L) := by field_simp [hnorm_pos.ne']
    · rw [indicator_of_notMem hy]
      have hρ0 : ρ y = 0 := by
        dsimp only [ρ]
        rw [tfCanonicalMinimizer_def, indicator_of_notMem hy]
      simp [F, hρ0]
  have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun x' : ℝ^[d] ↦ F x' y) (𝓝 x) (𝓝 0) := by
    have hae_ne : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton x : volume {x} = 0)
    filter_upwards [hae_ne] with y hy
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
    have hdiff := (hasGradientAt_tfTrialKernel (μ := μ) hz).hasFDerivAt
    rw [hasFDerivAt_iff_tendsto] at hdiff
    have hcomp := hdiff.comp ((continuous_id.sub continuous_const).tendsto x)
    have hmul : Tendsto (fun x' : ℝ^[d] ↦ ‖ρ y‖ *
        (‖(x' - y) - (x - y)‖⁻¹ *
          ‖tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
            (InnerProductSpace.toDual ℝ ℝ^[d] (tfKernelGrad d μ (x - y))) ((x' - y) - (x - y))‖))
        (𝓝 x) (𝓝 (‖ρ y‖ * 0)) :=
      hcomp.const_mul ‖ρ y‖
    rw [mul_zero] at hmul
    refine hmul.congr fun x' ↦ ?_
    simp only [F, sub_sub_sub_cancel_right, InnerProductSpace.toDual_apply_apply, norm_mul]
    ring
  have h_int_lim : Tendsto (fun x' : ℝ^[d] ↦ ∫ y : ℝ^[d], F x' y) (𝓝 x) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      ((Metric.ball (0 : ℝ^[d]) R).indicator (fun _ ↦ M * (2 * L)))
      (Eventually.of_forall hF_meas)
      (Eventually.of_forall fun x' ↦ Eventually.of_forall (hF_bound x'))
      (integrable_ball_indicator_const hd hR (M * (2 * L)))
      hF_lim
  have h_le : ∀ x' : ℝ^[d],
      ‖x' - x‖⁻¹ * ‖f x' - f x - (InnerProductSpace.toDual ℝ ℝ^[d] G) (x' - x)‖ ≤
        ∫ y : ℝ^[d], F x' y := fun x' ↦ by
    have h1 := integrable_kernel_mul_canonical hd ha hb hμ x'
    have h2 := integrable_kernel_mul_canonical hd ha hb hμ x
    have hinner_eq : (InnerProductSpace.toDual ℝ ℝ^[d] G) (x' - x) =
        ∫ y : ℝ^[d], ρ y * ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply]
      have hcomm := (InnerProductSpace.toDual ℝ ℝ^[d] (x' - x)).integral_comp_comm hG_int
      dsimp only [G]
      rw [real_inner_comm]
      have hlhs : ⟪x' - x, ∫ y : ℝ^[d], ρ y • tfKernelGrad d μ (x - y)⟫_ℝ =
          (InnerProductSpace.toDual ℝ ℝ^[d] (x' - x))
            (∫ y : ℝ^[d], ρ y • tfKernelGrad d μ (x - y)) := rfl
      rw [hlhs, ← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_comm, ρ]
    have h3 : Integrable (fun y : ℝ^[d] ↦ ρ y * ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ) volume := by
      have h3' := (InnerProductSpace.toDual ℝ ℝ^[d] (x' - x)).integrable_comp hG_int
      refine h3'.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_comm, ρ]
    have h12 : Integrable (fun y : ℝ^[d] ↦
        tfTrialKernel d μ (x' - y) * ρ y - tfTrialKernel d μ (x - y) * ρ y) volume :=
      h1.sub h2
    have hdiff_eq : f x' - f x - (InnerProductSpace.toDual ℝ ℝ^[d] G) (x' - x) =
        ∫ y : ℝ^[d], ρ y * (tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
          ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ) := by
      rw [hinner_eq]
      dsimp only [f]
      rw [tfKernelConv_apply, tfKernelConv_apply, ← integral_sub h1 h2, ← integral_sub h12 h3]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      ring
    rw [hdiff_eq]
    calc ‖x' - x‖⁻¹ * ‖∫ y : ℝ^[d], ρ y * (tfTrialKernel d μ (x' - y) - tfTrialKernel d μ (x - y) -
          ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ)‖
        ≤ ‖x' - x‖⁻¹ * ∫ y : ℝ^[d], ‖ρ y * (tfTrialKernel d μ (x' - y) -
            tfTrialKernel d μ (x - y) - ⟪tfKernelGrad d μ (x - y), x' - x⟫_ℝ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr (norm_nonneg _))
      _ = ∫ y : ℝ^[d], F x' y := (integral_const_mul _ _).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_int_lim
    (fun x' ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) h_le

private lemma continuous_tfKernelConv_grad {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    Continuous (fun x : ℝ^[d] ↦
      ∫ y : ℝ^[d], tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)) := by
  have : Nontrivial ℝ^[d] := nontrivial_euclideanSpace hd
  rw [continuous_iff_continuousAt]
  intro x₀
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.ball (0 : ℝ^[d]) (tfRadius d a b)).indicator
      (fun _ ↦ (3 * a / (2 * b)) * (√μ * tfTrialKernel d μ 0)))
    (Eventually.of_forall fun x ↦
      (integrable_rho_smul_tfKernelGrad hd ha hb hμ x).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦
      Eventually.of_forall (norm_rho_smul_tfKernelGrad_le hd ha hb hμ x))
    (integrable_ball_indicator_const hd (tfRadius_pos d ha hb)
      ((3 * a / (2 * b)) * (√μ * tfTrialKernel d μ 0)))
    ?_
  have hae_ne : ∀ᵐ y ∂volume, y ≠ x₀ := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton x₀ : volume {x₀} = 0)
  filter_upwards [hae_ne] with y hy
  have hz : x₀ - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hcg : ContinuousAt (fun x : ℝ^[d] ↦ tfKernelGrad d μ (x - y)) x₀ :=
    ContinuousAt.comp (g := tfKernelGrad d μ) (f := fun x : ℝ^[d] ↦ x - y)
      (continuousAt_tfKernelGrad μ hz) (continuous_id.sub continuous_const).continuousAt
  exact ((continuousAt_const (y := tfCanonicalMinimizer d a b y)).smul hcg).tendsto

private lemma contDiff_tfKernelConv_canonical {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ContDiff ℝ 1 (tfKernelConv d μ (tfCanonicalMinimizer d a b)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_tfKernelConv_canonical hd ha hb hμ x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (tfKernelConv d μ (tfCanonicalMinimizer d a b)) =
      fun x ↦ InnerProductSpace.toDual ℝ ℝ^[d]
        (∫ y : ℝ^[d], tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)) := by
    ext x v
    rw [(hasGradientAt_tfKernelConv_canonical hd ha hb hμ x).hasFDerivAt.fderiv]
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ ℝ^[d]).continuous.comp
    (continuous_tfKernelConv_grad hd ha hb hμ)

private lemma norm_gradient_tfKernelConv_le {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (x : ℝ^[d]) :
    ‖∇ (tfKernelConv d μ (tfCanonicalMinimizer d a b)) x‖ ≤
      √μ * tfKernelConv d μ (tfCanonicalMinimizer d a b) x := by
  rw [(hasGradientAt_tfKernelConv_canonical hd ha hb hμ x).gradient]
  have hint1 := (integrable_rho_smul_tfKernelGrad hd ha hb hμ x).norm
  have hint2 := (integrable_kernel_mul_canonical hd ha hb hμ x).const_mul (√μ)
  calc ‖∫ y : ℝ^[d], tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)‖
      ≤ ∫ y : ℝ^[d], ‖tfCanonicalMinimizer d a b y • tfKernelGrad d μ (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ^[d], √μ * (tfTrialKernel d μ (x - y) * tfCanonicalMinimizer d a b y) := by
        refine integral_mono hint1 hint2 fun y ↦ ?_
        have hρ_nn := tfCanonicalMinimizer_nonneg ha.le hb.le y
        rw [norm_smul, Real.norm_of_nonneg hρ_nn]
        calc tfCanonicalMinimizer d a b y * ‖tfKernelGrad d μ (x - y)‖
            ≤ tfCanonicalMinimizer d a b y * (√μ * tfTrialKernel d μ (x - y)) :=
              mul_le_mul_of_nonneg_left (norm_tfKernelGrad_le hd hμ (x - y)) hρ_nn
          _ = √μ * (tfTrialKernel d μ (x - y) * tfCanonicalMinimizer d a b y) := by ring
    _ = √μ * tfKernelConv d μ (tfCanonicalMinimizer d a b) x := by
        rw [integral_const_mul, ← tfKernelConv_apply]

/-- Existence of the smooth regularized unit-mass trial state
$u_\mu = \sqrt{g_\mu * \varrho_{a,b}^{\mathrm{TF}}} \in S_1(\mathbb{R}^d)$ with kinetic energy
bound $\|\nabla u_\mu\|_{L^2(\mathbb{R}^d)}^2 \le \mu / 4$, proved under standard Lean axioms. -/
theorem exists_tfTrialState {d : ℕ} (hd : 1 ≤ d) {a b μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃ u : H₀¹(⊤Ω[d]), u ∈ massSphere ⊤Ω[d] 1 ∧
      ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 ≤ μ / 4 ∧
      (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
        fun x ↦ √(tfKernelConv d μ (tfCanonicalMinimizer d a b) x) := by
  let f : ℝ^[d] → ℝ := tfKernelConv d μ (tfCanonicalMinimizer d a b)
  let u : ℝ^[d] → ℝ := fun x ↦ √(f x)
  have hf_pos : ∀ x : ℝ^[d], 0 < f x := tfKernelConv_canonicalMinimizer_pos hd ha hb hμ
  have hf_c1 : ContDiff ℝ 1 f := contDiff_tfKernelConv_canonical hd ha hb hμ
  have hu_c1 : ContDiff ℝ 1 u := hf_c1.sqrt (fun x ↦ (hf_pos x).ne')
  have hgrad_u : ∀ x : ℝ^[d], ∇ u x = (2 * √(f x))⁻¹ • ∇ f x := fun x ↦ by
    have hgf : HasGradientAt f (∇ f x) x :=
      (hasGradientAt_tfKernelConv_canonical hd ha hb hμ x).gradient ▸
        hasGradientAt_tfKernelConv_canonical hd ha hb hμ x
    have hcomp : ((fun t : ℝ ↦ √t) ∘ f) = u := rfl
    simpa only [one_div, hcomp] using
      ((Real.hasDerivAt_sqrt (hf_pos x).ne').comp_hasGradientAt hgf).gradient
  have hgrad_sq_le : ∀ x : ℝ^[d], ‖∇ u x‖ ^ 2 ≤ (μ / 4) * f x := fun x ↦ by
    have hfx : 0 < f x := hf_pos x
    have hsqrt_pos : 0 < √(f x) := Real.sqrt_pos.mpr hfx
    have hgf_le := norm_gradient_tfKernelConv_le hd ha hb hμ x
    rw [hgrad_u x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow,
      inv_pow]
    have hsq_le : ‖∇ f x‖ ^ 2 ≤ (√μ * f x) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg μ) hfx.le)).mpr hgf_le
    calc ((2 * √(f x)) ^ 2)⁻¹ * ‖∇ f x‖ ^ 2
        ≤ ((2 * √(f x)) ^ 2)⁻¹ * (√μ * f x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (sq_nonneg _))
      _ = (μ / 4) * f x := by
          rw [mul_pow, Real.sq_sqrt hfx.le, mul_pow, Real.sq_sqrt hμ.le]
          field_simp [hfx.ne']
          norm_num
  have hf_int : Integrable f volume := integrable_tfKernelConv_canonicalMinimizer hd ha hb hμ
  have hu_memLp : MemLp u 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d])) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    refine (memLp_two_iff_integrable_sq hu_c1.continuous.aestronglyMeasurable).mpr ?_
    refine hf_int.congr (Eventually.of_forall fun x ↦ ?_)
    exact (Real.sq_sqrt (hf_pos x).le).symm
  have hgrad_sq_int : Integrable (fun x : ℝ^[d] ↦ ‖∇ u x‖ ^ 2) volume := by
    refine (hf_int.const_mul (μ / 4)).mono'
      ((hu_c1.continuous_gradient (by norm_num)).norm.pow 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hgrad_sq_le x
  have hgrad_memLp : MemLp (∇ u) 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d])) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_two_iff_integrable_sq_norm
      (hu_c1.continuous_gradient (by norm_num)).aestronglyMeasurable).mpr hgrad_sq_int
  obtain ⟨U, hU_val, hU_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hu_c1.contDiffOn hu_memLp hgrad_memLp
  have hU_val' : (W1p.value U : ℝ^[d] → ℝ) =ᵐ[volume] u := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hU_val
  have hU_grad' : (W1p.gradient U : ℝ^[d] → ℝ^[d]) =ᵐ[volume] ∇ u := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hU_grad
  let U₀ : H₀¹(⊤Ω[d]) := ⟨U, W1p.mem_w1p0Submodule_top (by norm_num) U⟩
  refine ⟨U₀, ?_, ?_, hU_val'⟩
  · have hnorm_sq : ‖W1p.value (U₀ : H¹(⊤Ω[d]))‖ ^ 2 = 1 := by
      rw [← integral_pow_two_value_eq U₀]
      calc (∫ x : ℝ^[d], W1p.value U x ^ 2)
          = ∫ x : ℝ^[d], u x ^ 2 :=
            integral_congr_ae (hU_val'.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
        _ = ∫ x : ℝ^[d], f x :=
            integral_congr_ae (Eventually.of_forall fun x ↦ Real.sq_sqrt (hf_pos x).le)
        _ = 1 := integral_tfKernelConv_canonicalMinimizer hd ha hb hμ
    have hnorm_eq : ‖W1p.value (U₀ : H¹(⊤Ω[d]))‖ = 1 := by
      nlinarith [norm_nonneg (W1p.value (U₀ : H¹(⊤Ω[d])))]
    exact mem_massSphere_iff.mpr hnorm_eq
  · have hgrad_eq : ‖W1p.gradient (U₀ : H¹(⊤Ω[d]))‖ ^ 2 = ∫ x : ℝ^[d], ‖∇ u x‖ ^ 2 := by
      have h1 : (∫ x : ℝ^[d], ‖W1p.gradient U x‖ ^ 2) = ‖W1p.gradient U‖ ^ 2 := by
        simpa only [Opens.coe_top, setIntegral_univ] using
          W1p.integral_norm_gradient_sq_eq_norm_gradient_sq U
      rw [← h1]
      exact integral_congr_ae (hU_grad'.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hgrad_eq]
    calc (∫ x : ℝ^[d], ‖∇ u x‖ ^ 2)
        ≤ ∫ x : ℝ^[d], (μ / 4) * f x :=
          integral_mono hgrad_sq_int (hf_int.const_mul (μ / 4)) hgrad_sq_le
      _ = (μ / 4) * ∫ x : ℝ^[d], f x := integral_const_mul _ _
      _ = μ / 4 := by rw [integral_tfKernelConv_canonicalMinimizer hd ha hb hμ, mul_one]

/-- Variational energy upper bound realized by the smooth regularized Thomas--Fermi trial state
for every dimension $d \ge 1$, proved under standard Lean axioms. -/
theorem exists_tfTrialState_energy_le {d : ℕ} (hd1 : 1 ≤ d)
    {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃ u : H₀¹(⊤Ω[d]), u ∈ massSphere ⊤Ω[d] 1 ∧
      nlsEnergy d a b u ≤
        μ / 4 +
          (a ^ 2 / (2 * b)) *
            ((∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2) -
              ∫ x : ℝ^[d], tfKernelConv d (μ * (a / b) ^ (-(2 / (d : ℝ))))
                (tfCanonicalMinimizer d 1 1) x ^ 2) +
          tfInfEnergy d a b := by
  obtain ⟨u, hu_mem, hgrad_le, hval_ae⟩ := exists_tfTrialState hd1 ha hb hμ
  refine ⟨u, hu_mem, ?_⟩
  let f : ℝ^[d] → ℝ := tfKernelConv d μ (tfCanonicalMinimizer d a b)
  let ρ : ℝ^[d] → ℝ := tfCanonicalMinimizer d a b
  have hf_pos : ∀ x : ℝ^[d], 0 < f x := tfKernelConv_canonicalMinimizer_pos hd1 ha hb hμ
  have h4_eq : (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) = ∫ x : ℝ^[d], f x ^ 2 := by
    refine integral_congr_ae (hval_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    have hsq : √(f x) ^ 2 = f x := Real.sq_sqrt (hf_pos x).le
    calc √(f x) ^ 4 = (√(f x) ^ 2) ^ 2 := by ring
      _ = f x ^ 2 := by rw [hsq]
  have h6_eq : (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) = ∫ x : ℝ^[d], f x ^ 3 := by
    refine integral_congr_ae (hval_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    have hsq : √(f x) ^ 2 = f x := Real.sq_sqrt (hf_pos x).le
    calc √(f x) ^ 6 = (√(f x) ^ 2) ^ 3 := by ring
      _ = f x ^ 3 := by rw [hsq]
  have hcube_le : (∫ x : ℝ^[d], f x ^ 3) ≤ ∫ x : ℝ^[d], ρ x ^ 3 :=
    integral_pow_three_tfKernelConv_le hd1 ha hb hμ
  have hadm := tfCanonicalMinimizer_admissible hd1 ha hb
  have htf_eq : -(a / 2) * (∫ x : ℝ^[d], ρ x ^ 2) + (b / 6) * (∫ x : ℝ^[d], ρ x ^ 3) =
      tfInfEnergy d a b := by
    have hdef : tfEnergy d a b ρ =
        -(a / 2) * (∫ x : ℝ^[d], ρ x ^ 2) + (b / 6) * (∫ x : ℝ^[d], ρ x ^ 3) := by
      rw [tfEnergy_def, integral_add (hadm.integrable_sq.const_mul _)
        (hadm.integrable_pow_three.const_mul _), integral_const_mul, integral_const_mul]
    rw [← hdef, tfEnergy_canonicalMinimizer hd1 ha hb, tfInfEnergy_eq hd1 ha hb]
  have hscale := tfKernelConv_canonicalMinimizer_sq_diff_scaling hd1 ha hb hμ
  rw [neg_div] at hscale
  rw [nlsEnergy_def, h4_eq, h6_eq]
  have hb6_le : (b / 6) * (∫ x : ℝ^[d], f x ^ 3) ≤ (b / 6) * (∫ x : ℝ^[d], ρ x ^ 3) :=
    mul_le_mul_of_nonneg_left hcube_le (by positivity)
  linarith

/-- Thomas--Fermi upper bound for the cubic--quintic NLS ground-state energy infimum in dimensions
$1 \le d \le 2$, proved under standard Lean axioms. -/
theorem nlsInfEnergy_le_tf_upper {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    nlsInfEnergy d a b ≤
      μ / 4 +
        (a ^ 2 / (2 * b)) *
          ((∫ x : ℝ^[d], tfCanonicalMinimizer d 1 1 x ^ 2) -
            ∫ x : ℝ^[d], tfKernelConv d (μ * (a / b) ^ (-(2 / (d : ℝ))))
              (tfCanonicalMinimizer d 1 1) x ^ 2) +
        tfInfEnergy d a b := by
  obtain ⟨u, hu_mem, hu_le⟩ := exists_tfTrialState_energy_le hd1 ha hb hμ
  have hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1) := by
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · exact bddBelow_nlsEnergy_massSphere_1d a hb.le
    · exact bddBelow_nlsEnergy_massSphere_2d a hb.le (Or.inl hb)
  exact (nlsInfEnergy_le_of_mem_massSphere hbdd hu_mem).trans hu_le

end SmoothTrialState

section ThomasFermiEnergyLimit

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max M 0 ^ 2, fun x hx ↦ ?_⟩
  calc M ≤ max M 0 := le_max_left M 0
    _ = √(max M 0 ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
    _ ≤ √x := Real.sqrt_le_sqrt hx

/-- Theorem 1.2(i) energy convergence in dimension $d = 1$:
$\lim_{b \to \infty} \frac{b}{a^2} E_{a,b}^{\mathrm{NLS}} = E_{1,1}^{\mathrm{TF}}$, proved under
standard Lean axioms. -/
theorem tendsto_nlsInfEnergy_tf_1d {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hb_lim : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy 1 (a n) (b n)) atTop
      (𝓝 (tfInfEnergy 1 1 1)) := by
  let μ : ℕ → ℝ := fun n ↦ a n ^ 2 / (b n * √(b n))
  let U : ℕ → ℝ := fun n ↦
    (4 * √(b n))⁻¹ +
      (1 / 2) * ((∫ x : ℝ^[1], tfCanonicalMinimizer 1 1 1 x ^ 2) -
        ∫ x : ℝ^[1], tfKernelConv 1 (√(b n)) (tfCanonicalMinimizer 1 1 1) x ^ 2) +
      tfInfEnergy 1 1 1
  have hlow : ∀ n, tfInfEnergy 1 1 1 ≤ (b n / a n ^ 2) * nlsInfEnergy 1 (a n) (b n) := fun n ↦ by
    have hinf := tfInfEnergy_le_nlsInfEnergy (d := 1) (by omega) (by omega) (a n) (hb n)
    have hscale := tfInfEnergy_eq_scaling (d := 1) (by omega) (ha n) (hb n)
    have hpos : 0 ≤ b n / a n ^ 2 := div_nonneg (hb n).le (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hinf hpos
    rw [hscale] at hmul
    have hcancel : (b n / a n ^ 2) * ((a n ^ 2 / b n) * tfInfEnergy 1 1 1) = tfInfEnergy 1 1 1 := by
      field_simp [(ha n).ne', (hb n).ne']
    rwa [hcancel] at hmul
  have hup : ∀ n, (b n / a n ^ 2) * nlsInfEnergy 1 (a n) (b n) ≤ U n := fun n ↦ by
    have hμn : 0 < μ n := by
      dsimp only [μ]
      exact div_pos (sq_pos_of_pos (ha n)) (mul_pos (hb n) (Real.sqrt_pos.mpr (hb n)))
    have hraw := nlsInfEnergy_le_tf_upper (d := 1) (by omega) (by omega) (ha n) (hb n) hμn
    have hpos : 0 ≤ b n / a n ^ 2 := div_nonneg (hb n).le (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hraw hpos
    have hν : μ n * (a n / b n) ^ (-(2 / ((1 : ℕ) : ℝ))) = √(b n) := by
      have hab : 0 < a n / b n := div_pos (ha n) (hb n)
      have hexp : -(2 / ((1 : ℕ) : ℝ)) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hab.le, Real.rpow_natCast]
      dsimp only [μ]
      have hsqrt_pos : 0 < √(b n) := Real.sqrt_pos.mpr (hb n)
      have hsq : √(b n) ^ 2 = b n := Real.sq_sqrt (hb n).le
      field_simp [(ha n).ne', (hb n).ne', hsqrt_pos.ne']
      nlinarith
    have hscale := tfInfEnergy_eq_scaling (d := 1) (by omega) (ha n) (hb n)
    have hsqrt_pos : 0 < √(b n) := Real.sqrt_pos.mpr (hb n)
    have hrhs : (b n / a n ^ 2) *
        (μ n / 4 +
          (a n ^ 2 / (2 * b n)) *
            ((∫ x : ℝ^[1], tfCanonicalMinimizer 1 1 1 x ^ 2) -
              ∫ x : ℝ^[1], tfKernelConv 1 (μ n * (a n / b n) ^ (-(2 / ((1 : ℕ) : ℝ))))
                (tfCanonicalMinimizer 1 1 1) x ^ 2) +
          tfInfEnergy 1 (a n) (b n)) = U n := by
      rw [hν, hscale]
      dsimp only [μ, U]
      field_simp [(ha n).ne', (hb n).ne', hsqrt_pos.ne']
    rwa [hrhs] at hmul
  have hsqrt_lim : Tendsto (fun n ↦ √(b n)) atTop atTop := tendsto_sqrt_atTop.comp hb_lim
  have hterm1 : Tendsto (fun n ↦ (4 * √(b n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hsqrt_lim.const_mul_atTop (by norm_num))
  have hconv_lim : Tendsto (fun n ↦
      ∫ x : ℝ^[1], tfKernelConv 1 (√(b n)) (tfCanonicalMinimizer 1 1 1) x ^ 2)
      atTop (𝓝 (∫ x : ℝ^[1], tfCanonicalMinimizer 1 1 1 x ^ 2)) :=
    (tendsto_integral_sq_tfKernelConv_canonicalMinimizer (d := 1) (by omega)).comp hsqrt_lim
  have hterm2 : Tendsto (fun n ↦
      (1 / 2 : ℝ) * ((∫ x : ℝ^[1], tfCanonicalMinimizer 1 1 1 x ^ 2) -
        ∫ x : ℝ^[1], tfKernelConv 1 (√(b n)) (tfCanonicalMinimizer 1 1 1) x ^ 2))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ x : ℝ^[1], tfCanonicalMinimizer 1 1 1 x ^ 2) |>.sub
      hconv_lim).const_mul (1 / 2 : ℝ)
    rwa [sub_self, mul_zero] at h
  have hU_lim : Tendsto U atTop (𝓝 (tfInfEnergy 1 1 1)) := by
    simpa only [zero_add] using (hterm1.add hterm2).add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim hlow hup

/-- Theorem 1.2(i) energy convergence in dimension $d = 2$:
$\lim_{a \to \infty} \frac{b}{a^2} E_{a,b}^{\mathrm{NLS}} = E_{1,1}^{\mathrm{TF}}$, proved under
standard Lean axioms. -/
theorem tendsto_nlsInfEnergy_tf_2d {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop atTop) :
    Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy 2 (a n) (b n)) atTop
      (𝓝 (tfInfEnergy 2 1 1)) := by
  let μ : ℕ → ℝ := fun n ↦ a n * √(a n) / b n
  let U : ℕ → ℝ := fun n ↦
    (4 * √(a n))⁻¹ +
      (1 / 2) * ((∫ x : ℝ^[2], tfCanonicalMinimizer 2 1 1 x ^ 2) -
        ∫ x : ℝ^[2], tfKernelConv 2 (√(a n)) (tfCanonicalMinimizer 2 1 1) x ^ 2) +
      tfInfEnergy 2 1 1
  have hlow : ∀ n, tfInfEnergy 2 1 1 ≤ (b n / a n ^ 2) * nlsInfEnergy 2 (a n) (b n) := fun n ↦ by
    have hinf := tfInfEnergy_le_nlsInfEnergy (d := 2) (by omega) (by omega) (a n) (hb n)
    have hscale := tfInfEnergy_eq_scaling (d := 2) (by omega) (ha n) (hb n)
    have hpos : 0 ≤ b n / a n ^ 2 := div_nonneg (hb n).le (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hinf hpos
    rw [hscale] at hmul
    have hcancel : (b n / a n ^ 2) * ((a n ^ 2 / b n) * tfInfEnergy 2 1 1) = tfInfEnergy 2 1 1 := by
      field_simp [(ha n).ne', (hb n).ne']
    rwa [hcancel] at hmul
  have hup : ∀ n, (b n / a n ^ 2) * nlsInfEnergy 2 (a n) (b n) ≤ U n := fun n ↦ by
    have hμn : 0 < μ n := by
      dsimp only [μ]
      exact div_pos (mul_pos (ha n) (Real.sqrt_pos.mpr (ha n))) (hb n)
    have hraw := nlsInfEnergy_le_tf_upper (d := 2) (by omega) (by omega) (ha n) (hb n) hμn
    have hpos : 0 ≤ b n / a n ^ 2 := div_nonneg (hb n).le (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hraw hpos
    have hν : μ n * (a n / b n) ^ (-(2 / ((2 : ℕ) : ℝ))) = √(a n) := by
      have hab : 0 < a n / b n := div_pos (ha n) (hb n)
      have hexp : -(2 / ((2 : ℕ) : ℝ)) = -(1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
      dsimp only [μ]
      field_simp [(ha n).ne', (hb n).ne']
    have hscale := tfInfEnergy_eq_scaling (d := 2) (by omega) (ha n) (hb n)
    have hsqrt_pos : 0 < √(a n) := Real.sqrt_pos.mpr (ha n)
    have hsq : √(a n) ^ 2 = a n := Real.sq_sqrt (ha n).le
    have hrhs : (b n / a n ^ 2) *
        (μ n / 4 +
          (a n ^ 2 / (2 * b n)) *
            ((∫ x : ℝ^[2], tfCanonicalMinimizer 2 1 1 x ^ 2) -
              ∫ x : ℝ^[2], tfKernelConv 2 (μ n * (a n / b n) ^ (-(2 / ((2 : ℕ) : ℝ))))
                (tfCanonicalMinimizer 2 1 1) x ^ 2) +
          tfInfEnergy 2 (a n) (b n)) = U n := by
      rw [hν, hscale]
      dsimp only [μ, U]
      field_simp [(ha n).ne', (hb n).ne', hsqrt_pos.ne']
      nlinarith
    rwa [hrhs] at hmul
  have hsqrt_lim : Tendsto (fun n ↦ √(a n)) atTop atTop := tendsto_sqrt_atTop.comp ha_lim
  have hterm1 : Tendsto (fun n ↦ (4 * √(a n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hsqrt_lim.const_mul_atTop (by norm_num))
  have hconv_lim : Tendsto (fun n ↦
      ∫ x : ℝ^[2], tfKernelConv 2 (√(a n)) (tfCanonicalMinimizer 2 1 1) x ^ 2)
      atTop (𝓝 (∫ x : ℝ^[2], tfCanonicalMinimizer 2 1 1 x ^ 2)) :=
    (tendsto_integral_sq_tfKernelConv_canonicalMinimizer (d := 2) (by omega)).comp hsqrt_lim
  have hterm2 : Tendsto (fun n ↦
      (1 / 2 : ℝ) * ((∫ x : ℝ^[2], tfCanonicalMinimizer 2 1 1 x ^ 2) -
        ∫ x : ℝ^[2], tfKernelConv 2 (√(a n)) (tfCanonicalMinimizer 2 1 1) x ^ 2))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ x : ℝ^[2], tfCanonicalMinimizer 2 1 1 x ^ 2) |>.sub
      hconv_lim).const_mul (1 / 2 : ℝ)
    rwa [sub_self, mul_zero] at h
  have hU_lim : Tendsto U atTop (𝓝 (tfInfEnergy 2 1 1)) := by
    simpa only [zero_add] using (hterm1.add hterm2).add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim hlow hup

/-- Theorem 1.2(i) Thomas--Fermi energy convergence in dimensions $1 \le d \le 2$:
$\lim \frac{b}{a^2} E_{a,b}^{\mathrm{NLS}} = E_{1,1}^{\mathrm{TF}}$ as $b \to \infty$ ($d = 1$)
or $a \to \infty$ ($d = 2$), proved under standard Lean axioms. -/
theorem tendsto_nlsInfEnergy_tf {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hreg : (d = 1 ∧ Tendsto b atTop atTop) ∨ (d = 2 ∧ Tendsto a atTop atTop)) :
    Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy d (a n) (b n)) atTop
      (𝓝 (tfInfEnergy d 1 1)) := by
  rcases hreg with ⟨rfl, hb_lim⟩ | ⟨rfl, ha_lim⟩
  · exact tendsto_nlsInfEnergy_tf_1d ha hb hb_lim
  · exact tendsto_nlsInfEnergy_tf_2d ha hb ha_lim

end ThomasFermiEnergyLimit

end Papers.arxiv_2608_29876
