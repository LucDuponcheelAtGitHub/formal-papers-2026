module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehvish Sultan, Amjad Husssain, Babar
   Sultan, Tariq Mahmood, "Atomic decomposition of anisotropic Herz-Amalgam spaces and
   boundedness of sublinear operators", arXiv:2607.01260, https://arxiv.org/abs/2607.01260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HerzSpace.Anisotropic
public import PaperLib.Analysis.HerzSpace.WienerAmalgam
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Papers.arxiv_2607_01260.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Weighted Wiener Amalgam H\"older Inequality and Anisotropic Ball Estimates

This module formalizes the weighted Wiener amalgam H\"older inequality and indicator norm
estimates on Euclidean and anisotropic dilation balls required for the atomic decomposition
and sublinear operator boundedness theorems in homogeneous anisotropic weighted Herz-Amalgam
spaces $\dot{K}(L^p_w, L^q_v)_t(E)$.

## Main declarations

* `Papers.arxiv_2607_01260.weightedAmalgam_holder`: weighted Wiener amalgam H\"older
  inequality on pseudometric spaces with translation-invariant ball volume under local
  $A_p$-pairing bounds.
* `Papers.arxiv_2607_01260.setLIntegral_mul_le_eWeightedAmalgamNorm`,
  `Papers.arxiv_2607_01260.setLIntegral_enorm_le_eWeightedAmalgamNorm`: set-restricted
  weighted Wiener amalgam H\"older inequalities over measurable sets.
* `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_ball_bound`,
  `Papers.arxiv_2607_01260.weightedAmalgamNorm_indicator_ball_bound`,
  `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_ball_volume_bound`: Euclidean ball
  indicator estimates and their specialization to Lebesgue measure on $\mathbb{R}^d$.
* `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_anisoBall_le`,
  `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_shell_le`,
  `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_shell_bound`,
  `Papers.arxiv_2607_01260.exists_eWeightedAmalgamNorm_ofDiagonal_indicator_anisoBall_le`:
  anisotropic ball and shell indicator bounds and their unit-weight specialization for diagonal
  dilations on $\mathbb{R}^d$.
* `Papers.arxiv_2607_01260.anisoBall_dual_norm_product_le`,
  `Papers.arxiv_2607_01260.anisoBall_dual_norm_product_le_of_averaging`,
  `Papers.arxiv_2607_01260.anisoBall_dual_norm_product_le_rpow`,
  `Papers.arxiv_2607_01260.anisoBall_dual_norm_quotient_le`,
  `Papers.arxiv_2607_01260.anisoBall_dual_norm_ratio_bound`: dual ball norm pairing and
  dyadic scale ratio bounds.

## Source correspondence

* `article__23_.tex`: Section 2 H\"older inequality (lines
  308--318), Lemma 2.2 (lines 320--353), Remark 2.3 (lines 355--361),
  Lemma 2.4 (lines 366--386), and Section 4 Theorem 4.1 dyadic ball estimates (lines 536--550).

## Formalization notes

* In Section 2 (line 317), the conjugate exponent and dual weight conditions are misprinted as
  $\frac{1}{p}=\frac{1}{p'}=\frac{1}{q}=\frac{1}{q'}=1$, $v'=v^{1-p'}$, $w'=v^{1-q'}$; the
  active identities $\frac{1}{p}+\frac{1}{p'}=1$, $\frac{1}{q}+\frac{1}{q'}=1$,
  $w' = w^{1-p'}$, $v' = v^{1-q'}$ are used throughout.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

public section

namespace Papers.arxiv_2607_01260

/-! ### 1. Weighted Wiener Amalgam Hölder Inequality -/

section HolderInequality

/-- Weighted Wiener amalgam H\"older inequality on a pseudometric measure space with constant
ball measure `μ(B(x, t)) = μ(B(x₀, t))` under the local `A_p`-pairing condition. -/
theorem weightedAmalgam_holder {E F G : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {μ : Measure E} [SigmaFinite μ] {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x ≠ ∞)
    {p p' q q' : ℝ≥0∞} [hpq : p.HolderConjugate p'] [hqq : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {t : ℝ} {x₀ : E} (hball : ∀ x : E, μ (Metric.ball x t) = μ (Metric.ball x₀ t))
    (hball_pos : 0 < μ (Metric.ball x₀ t)) (hball_top : μ (Metric.ball x₀ t) ≠ ∞)
    {C_w : ℝ≥0∞} (hCw : C_w ≠ ∞)
    (hAp : ∀ x : E,
      (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
        (μ.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^ (1 / p'.toReal) ≤
          C_w * μ (Metric.ball x₀ t))
    {f : E → F} {g : E → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤
      C_w * eWeightedAmalgamNorm μ w v p q t f *
        eWeightedAmalgamNorm μ (fun y ↦ w y ^ (1 - p'.toReal))
          (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t g :=
  lintegral_mul_le_eWeightedAmalgamNorm hw hv hw_pos hw_top hv_pos hv_top hp hp_top hq hq_top
    hball hball_pos hball_top hCw hAp hf hg

/-- Set-restricted weighted Wiener amalgam H\"older inequality over a measurable set `S`. -/
theorem setLIntegral_mul_le_eWeightedAmalgamNorm {E F G : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F]
    [TopologicalSpace G] [ContinuousENorm G] [Zero G] (hg0 : ‖(0 : G)‖ₑ = 0 := by simp)
    {μ : Measure E} [SigmaFinite μ] {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x ≠ ∞)
    {p p' q q' : ℝ≥0∞} [hpq : p.HolderConjugate p'] [hqq : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {t : ℝ} {x₀ : E} (hball : ∀ x : E, μ (Metric.ball x t) = μ (Metric.ball x₀ t))
    (hball_pos : 0 < μ (Metric.ball x₀ t)) (hball_top : μ (Metric.ball x₀ t) ≠ ∞)
    {C_w : ℝ≥0∞} (hCw : C_w ≠ ∞)
    (hAp : ∀ x : E,
      (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
        (μ.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^ (1 / p'.toReal) ≤
          C_w * μ (Metric.ball x₀ t))
    {S : Set E} (hS : MeasurableSet S)
    {f : E → F} {g : E → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ y in S, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤
      C_w * eWeightedAmalgamNorm μ w v p q t f *
        eWeightedAmalgamNorm μ (fun y ↦ w y ^ (1 - p'.toReal))
          (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t (S.indicator g) := by
  have hind :
      S.indicator (fun y : E ↦ ‖f y‖ₑ * ‖g y‖ₑ) = fun y : E ↦ ‖f y‖ₑ * ‖S.indicator g y‖ₑ := by
    ext y
    by_cases hy : y ∈ S <;> simp [hy, hg0]
  rw [← lintegral_indicator hS, hind]
  exact weightedAmalgam_holder hw hv hw_pos hw_top hv_pos hv_top hp hp_top hq hq_top
    hball hball_pos hball_top hCw hAp hf (hg.indicator hS)

/-- Set-restricted `L^1`-norm bound for a single function `f` over a measurable set `S` in terms
of the weighted amalgam norm of `f` and the dual weighted amalgam norm of `S.indicator 1`. -/
theorem setLIntegral_enorm_le_eWeightedAmalgamNorm {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F]
    {μ : Measure E} [SigmaFinite μ] {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x ≠ ∞)
    {p p' q q' : ℝ≥0∞} [hpq : p.HolderConjugate p'] [hqq : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {t : ℝ} {x₀ : E} (hball : ∀ x : E, μ (Metric.ball x t) = μ (Metric.ball x₀ t))
    (hball_pos : 0 < μ (Metric.ball x₀ t)) (hball_top : μ (Metric.ball x₀ t) ≠ ∞)
    {C_w : ℝ≥0∞} (hCw : C_w ≠ ∞)
    (hAp : ∀ x : E,
      (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
        (μ.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^ (1 / p'.toReal) ≤
          C_w * μ (Metric.ball x₀ t))
    {S : Set E} (hS : MeasurableSet S)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y in S, ‖f y‖ₑ ∂μ ≤
      C_w * eWeightedAmalgamNorm μ w v p q t f *
        eWeightedAmalgamNorm μ (fun y ↦ w y ^ (1 - p'.toReal))
          (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
  have h1 : ∀ y : E, ‖f y‖ₑ * ‖(1 : ℝ≥0∞)‖ₑ = ‖f y‖ₑ := fun y ↦ by simp
  simpa only [h1] using
    setLIntegral_mul_le_eWeightedAmalgamNorm (G := ℝ≥0∞) eNorm_zero hw hv hw_pos hw_top
      hv_pos hv_top hp hp_top hq hq_top hball hball_pos hball_top hCw hAp hS hf
      (aestronglyMeasurable_const (b := (1 : ℝ≥0∞)))

end HolderInequality

/-! ### 2. Euclidean Ball Indicator Estimates (Lemma 2.2) -/

section EuclideanBallIndicators

/-- Extended weighted amalgam bound for the characteristic function of a Euclidean ball
`Metric.ball y₀ s₀` under local `w`-ball positivity/finiteness and local `v`-measure growth,
covering the full range `1 ≤ q ≤ ∞`. -/
theorem eWeightedAmalgamNorm_indicator_ball_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    {y₀ : E} {s₀ t : ℝ} (hs₀ : 0 < s₀)
    (hw_pos : ∀ x ∈ Metric.ball y₀ (s₀ + t), 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ Metric.ball y₀ (s₀ + t), μ.withDensity w (Metric.ball x t) ≠ ∞)
    {C_v : ℝ} (hCv : 0 ≤ C_v)
    (hv_ball : μ.withDensity v (Metric.ball y₀ (s₀ + t)) ≤
      ENNReal.ofReal C_v * ENNReal.ofReal (s₀ ^ Module.finrank ℝ E)) :
    eWeightedAmalgamNorm μ w v p q t
      ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
        ENNReal.ofReal (s₀ ^ ((Module.finrank ℝ E : ℝ) / q.toReal)) := by
  by_cases hq_top : q = ∞
  · subst hq_top
    have h1 :
        eWeightedAmalgamNorm μ w v p ∞ t
          ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤ 1 := by
      refine (eWeightedAmalgamNorm_indicator_ball_le μ hw v hp hp_top ∞ hw_pos hw_top).trans ?_
      rw [eLpNorm_exponent_top (aestronglyMeasurable_const.indicator measurableSet_ball),
        eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_le_of_ae_le (1 : ℝ≥0∞) (Filter.Eventually.of_forall fun x ↦ by
        simp only [eNorm_eq_self]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
    refine h1.trans_eq ?_
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hexp_nonneg : 0 ≤ 1 / q.toReal := one_div_nonneg.mpr hqr_pos.le
    calc
      eWeightedAmalgamNorm μ w v p q t
          ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞)))
        ≤ (μ.withDensity v (Metric.ball y₀ (s₀ + t))) ^ (1 / q.toReal) :=
          eWeightedAmalgamNorm_indicator_ball_le_rpow μ hw v hp hp_top hq0 hq_top hw_pos hw_top
      _ ≤ (ENNReal.ofReal C_v * ENNReal.ofReal (s₀ ^ Module.finrank ℝ E)) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hv_ball hexp_nonneg
      _ = (ENNReal.ofReal C_v) ^ (1 / q.toReal) *
            (ENNReal.ofReal (s₀ ^ Module.finrank ℝ E)) ^ (1 / q.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ hexp_nonneg
      _ = ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
            ENNReal.ofReal ((s₀ ^ Module.finrank ℝ E) ^ (1 / q.toReal)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hCv hexp_nonneg,
            ← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hs₀.le _) hexp_nonneg]
      _ = ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
            ENNReal.ofReal (s₀ ^ ((Module.finrank ℝ E : ℝ) / q.toReal)) := by
          congr 2
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs₀.le, mul_one_div]

/-- Real-valued weighted amalgam bound for the characteristic function of `Metric.ball y₀ s₀`
(`1 ≤ q ≤ ∞`). -/
theorem weightedAmalgamNorm_indicator_ball_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    {y₀ : E} {s₀ t : ℝ} (hs₀ : 0 < s₀)
    (hw_pos : ∀ x ∈ Metric.ball y₀ (s₀ + t), 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ Metric.ball y₀ (s₀ + t), μ.withDensity w (Metric.ball x t) ≠ ∞)
    {C_v : ℝ} (hCv : 0 ≤ C_v)
    (hv_ball : μ.withDensity v (Metric.ball y₀ (s₀ + t)) ≤
      ENNReal.ofReal C_v * ENNReal.ofReal (s₀ ^ Module.finrank ℝ E)) :
    weightedAmalgamNorm μ w v p q t
      ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C_v ^ (1 / q.toReal) * s₀ ^ ((Module.finrank ℝ E : ℝ) / q.toReal) := by
  rw [weightedAmalgamNorm_def]
  have hbound := eWeightedAmalgamNorm_indicator_ball_bound hw v hp hp_top hq hs₀
    hw_pos hw_top hCv hv_ball
  have hfin :
      ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
        ENNReal.ofReal (s₀ ^ ((Module.finrank ℝ E : ℝ) / q.toReal)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc
    (eWeightedAmalgamNorm μ w v p q t
        ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞)))).toReal
      ≤ (ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
          ENNReal.ofReal (s₀ ^ ((Module.finrank ℝ E : ℝ) / q.toReal))).toReal :=
        ENNReal.toReal_mono hfin hbound
    _ = C_v ^ (1 / q.toReal) * s₀ ^ ((Module.finrank ℝ E : ℝ) / q.toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hCv _),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hs₀.le _)]

/-- Concrete specialization of Lemma 2.2 to Lebesgue measure `volume` on
`EuclideanSpace ℝ (Fin d)` with unit weights `w = v = 1`, `1 ≤ q ≤ ∞`, and radii
`s₀ ≥ s_min > 0`. -/
theorem eWeightedAmalgamNorm_indicator_ball_volume_bound {d : ℕ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    (y₀ : EuclideanSpace ℝ (Fin d)) {s_min s₀ t : ℝ}
    (hs_min : 0 < s_min) (hs : s_min ≤ s₀) (ht : 0 < t) :
    eWeightedAmalgamNorm volume (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ (1 : ℝ≥0∞)) p q t
      ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      ENNReal.ofReal (((1 + max t 0 / s_min) ^ d *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ^ (1 / q.toReal)) *
        ENNReal.ofReal (s₀ ^ ((d : ℝ) / q.toReal)) := by
  have hs₀ : 0 < s₀ := hs_min.trans_le hs
  let κ : ℝ := 1 + max t 0 / s_min
  have hκ_nonneg : 0 ≤ κ := by
    dsimp only [κ]
    positivity
  have hrad : s₀ + t ≤ κ * s₀ := by
    have ht_le : t ≤ (max t 0 / s_min) * s₀ := by
      have h1 : t ≤ max t 0 := le_max_left t 0
      have h2 : max t 0 = (max t 0 / s_min) * s_min := (div_mul_cancel₀ _ hs_min.ne').symm
      have h3 : (max t 0 / s_min) * s_min ≤ (max t 0 / s_min) * s₀ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      linarith
    dsimp only [κ]
    linarith
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let C_v : ℝ := κ ^ d * V₁
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hCv : 0 ≤ C_v := mul_nonneg (pow_nonneg hκ_nonneg d) hV₁_nonneg
  have hunit_ball :
      ENNReal.ofReal V₁ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hv_ball :
      volume.withDensity (fun _ ↦ (1 : ℝ≥0∞)) (Metric.ball y₀ (s₀ + t)) ≤
        ENNReal.ofReal C_v *
          ENNReal.ofReal (s₀ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
      volume.addHaar_ball_of_pos y₀ (by positivity : 0 < s₀ + t),
      finrank_euclideanSpace_fin, ← hunit_ball, mul_comm, ← ENNReal.ofReal_mul hV₁_nonneg,
      ← ENNReal.ofReal_mul hCv]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      V₁ * (s₀ + t) ^ d ≤ V₁ * (κ * s₀) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad d) hV₁_nonneg
      _ = C_v * s₀ ^ d := by
        dsimp only [C_v]
        rw [mul_pow]
        ring
  have hbound := eWeightedAmalgamNorm_indicator_ball_bound (μ := volume) measurable_const
    (fun _ ↦ (1 : ℝ≥0∞)) hp hp_top hq hs₀
    (fun x _ ↦ by
      rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
      exact Metric.measure_ball_pos volume x ht)
    (fun x _ ↦ by
      rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
      exact measure_ball_lt_top.ne)
    hCv hv_ball
  simpa only [finrank_euclideanSpace_fin] using hbound

end EuclideanBallIndicators

/-! ### 3. Anisotropic Ball and Shell Indicator Bounds (Remark 2.3) -/

section AnisotropicBallIndicators

private lemma weightedLocalLpAvg_indicator_anisoBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : ExpansiveDilation E) (μ : Measure E) (w : E → ℝ≥0∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (l : ℤ) (t : ℝ)
    (hw_pos : ∀ x ∈ A.ball l + Metric.ball 0 t, 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ A.ball l + Metric.ball 0 t, μ.withDensity w (Metric.ball x t) ≠ ∞)
    (x : E) :
    weightedLocalLpAvg μ w p t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) x ≤
      (A.ball l + Metric.ball 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  by_cases hx : x ∈ A.ball l + Metric.ball 0 t
  · rw [Set.indicator_of_mem hx, weightedLocalLpAvg_apply]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hle1 :
        eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
          ((μ.withDensity w).restrict (Metric.ball x t)) ≤
          (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) := by
      have hconst :
          eLpNorm (fun _ : E ↦ (1 : ℝ≥0∞)) p ((μ.withDensity w).restrict (Metric.ball x t)) =
            (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) := by
        have h1 : (fun _ : E ↦ (1 : ℝ≥0∞)) = Set.univ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext _; simp
        rw [h1, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet hp0 hp_top]
        simp
      calc
        eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
            ((μ.withDensity w).restrict (Metric.ball x t))
          ≤ eLpNorm (fun _ : E ↦ (1 : ℝ≥0∞)) p
              ((μ.withDensity w).restrict (Metric.ball x t)) := by
            refine eLpNorm_mono_eNorm
              (aestronglyMeasurable_const.indicator (A.measurableSet_ball l)) fun y ↦ ?_
            simp only [eNorm_eq_self]
            exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y
        _ = (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) := hconst
    calc
      (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
          eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
            ((μ.withDensity w).restrict (Metric.ball x t))
        ≤ (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
            (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) :=
          mul_le_mul_right hle1 _
      _ = (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal + 1 / p.toReal) := by
          rw [← ENNReal.rpow_add _ _ (hw_pos x hx).ne' (hw_top x hx)]
      _ = 1 := by
          rw [show (-1 : ℝ) / p.toReal + 1 / p.toReal = 0 by ring, ENNReal.rpow_zero]
  · rw [Set.indicator_of_notMem hx, weightedLocalLpAvg_apply]
    have hdisj : Disjoint (Metric.ball x t) (A.ball l) := by
      rw [Set.disjoint_left]
      intro y hyx hyl
      apply hx
      have hsub : x - y ∈ Metric.ball (0 : E) t := by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
        exact Metric.mem_ball.mp hyx
      simpa [add_sub_cancel] using Set.add_mem_add hyl hsub
    have hae :
        (A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[(μ.withDensity w).restrict
          (Metric.ball x t)] (0 : E → ℝ≥0∞) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [Pi.zero_apply, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hy)]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero, mul_zero]

/-- Extended weighted amalgam bound for the characteristic function of an anisotropic dilation
ball `A.ball l` under local `w`-ball positivity/finiteness and local `v`-measure growth on
`A.ball l + Metric.ball 0 t`, covering `1 ≤ q ≤ ∞`. -/
theorem eWeightedAmalgamNorm_indicator_anisoBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    (l : ℤ) (t : ℝ)
    (hw_pos : ∀ x ∈ A.ball l + Metric.ball 0 t, 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ A.ball l + Metric.ball 0 t, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {C_v : ℝ} (hCv : 0 ≤ C_v)
    (hv_ball : μ.withDensity v (A.ball l + Metric.ball 0 t) ≤
      ENNReal.ofReal C_v * ENNReal.ofReal (A.base ^ l)) :
    eWeightedAmalgamNorm μ w v p q t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
        ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)) := by
  have hf : AEStronglyMeasurable ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) μ :=
    (measurable_const.indicator (A.measurableSet_ball l)).aestronglyMeasurable
  have hsum_meas : MeasurableSet (A.ball l + Metric.ball 0 t) :=
    (A.isOpen_ball l).add_right.measurableSet
  by_cases hq_top : q = ∞
  · subst hq_top
    have h1 :
        eWeightedAmalgamNorm μ w v p ∞ t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤ 1 := by
      rw [eWeightedAmalgamNorm_def]
      refine (eLpNorm_mono_eNorm
        (g := (A.ball l + Metric.ball 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (aestronglyMeasurable_weightedLocalLpAvg hw v p t hf)
        (fun x ↦ by
          simpa only [eNorm_eq_self] using
            weightedLocalLpAvg_indicator_anisoBall_le A μ w hp hp_top l t hw_pos hw_top x)).trans ?_
      rw [eLpNorm_exponent_top (aestronglyMeasurable_const.indicator hsum_meas),
        eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_le_of_ae_le (1 : ℝ≥0∞) (Filter.Eventually.of_forall fun x ↦ by
        simp only [eNorm_eq_self]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
    refine h1.trans_eq ?_
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hexp_nonneg : 0 ≤ 1 / q.toReal := one_div_nonneg.mpr hqr_pos.le
    calc
      eWeightedAmalgamNorm μ w v p q t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞)))
        ≤ eLpNorm ((A.ball l + Metric.ball 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞))) q
            (μ.withDensity v) := by
          rw [eWeightedAmalgamNorm_def]
          exact eLpNorm_mono_eNorm (aestronglyMeasurable_weightedLocalLpAvg hw v p t hf)
            (weightedLocalLpAvg_indicator_anisoBall_le A μ w hp hp_top l t hw_pos hw_top)
      _ = (μ.withDensity v (A.ball l + Metric.ball 0 t)) ^ (1 / q.toReal) := by
          rw [eLpNorm_indicator_const hsum_meas.nullMeasurableSet hq0 hq_top]
          simp
      _ ≤ (ENNReal.ofReal C_v * ENNReal.ofReal (A.base ^ l)) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hv_ball hexp_nonneg
      _ = (ENNReal.ofReal C_v) ^ (1 / q.toReal) *
            (ENNReal.ofReal (A.base ^ l)) ^ (1 / q.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ hexp_nonneg
      _ = ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
            ENNReal.ofReal ((A.base ^ l) ^ (1 / q.toReal)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hCv hexp_nonneg,
            ← ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg A.base_pos.le l) hexp_nonneg]
      _ = ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
            ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)) := by
          congr 2
          rw [← Real.rpow_intCast, ← Real.rpow_mul A.base_pos.le, mul_one_div]

/-- Monotonicity bound for the characteristic function of an anisotropic annular shell
`A.shell l = A.ball l \ A.ball (l - 1)` (Remark 2.3). -/
theorem eWeightedAmalgamNorm_indicator_shell_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    (p q : ℝ≥0∞) (l : ℤ) (t : ℝ) :
    eWeightedAmalgamNorm μ w v p q t ((A.shell l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      eWeightedAmalgamNorm μ w v p q t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
  refine eWeightedAmalgamNorm_mono_ae hw v
    (measurable_const.indicator (A.measurableSet_shell l)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  simp only [eNorm_eq_self]
  exact Set.indicator_le_indicator_of_subset (A.shell_subset_ball l) (fun _ ↦ zero_le_one) x

/-- Combined upper bound for the characteristic function of an anisotropic annular shell
`A.shell l` (Remark 2.3, covering `1 ≤ q ≤ ∞`). -/
theorem eWeightedAmalgamNorm_indicator_shell_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    (l : ℤ) (t : ℝ)
    (hw_pos : ∀ x ∈ A.ball l + Metric.ball 0 t, 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ A.ball l + Metric.ball 0 t, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {C_v : ℝ} (hCv : 0 ≤ C_v)
    (hv_ball : μ.withDensity v (A.ball l + Metric.ball 0 t) ≤
      ENNReal.ofReal C_v * ENNReal.ofReal (A.base ^ l)) :
    eWeightedAmalgamNorm μ w v p q t ((A.shell l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      ENNReal.ofReal (C_v ^ (1 / q.toReal)) *
        ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)) :=
  (eWeightedAmalgamNorm_indicator_shell_le A hw v p q l t).trans
    (eWeightedAmalgamNorm_indicator_anisoBall_le A hw v hp hp_top hq l t
      hw_pos hw_top hCv hv_ball)

/-- Unit-weight specialization of the anisotropic ball indicator bound on
`(EuclideanSpace ℝ (Fin d), volume)` for diagonal dilations once `Metric.ball 0 t ⊆ A.ball l₀`. -/
theorem eWeightedAmalgamNorm_ofDiagonal_indicator_anisoBall_le_of_subset {d : ℕ} [NeZero d]
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 < |lam i|)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 < t) {l₀ : ℤ}
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t ⊆
      (ExpansiveDilation.ofDiagonal lam hlam).ball l₀)
    {l : ℤ} (hl : l₀ ≤ l) :
    let A := ExpansiveDilation.ofDiagonal lam hlam
    eWeightedAmalgamNorm volume (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ (1 : ℝ≥0∞)) p q t
      ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      ENNReal.ofReal ((A.base ^ A.doublingStep *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ^
          (1 / q.toReal)) *
        ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)) := by
  dsimp only
  set A := ExpansiveDilation.ofDiagonal lam hlam
  have hsum_sub : A.ball l + Metric.ball 0 t ⊆ A.ball (l + (A.doublingStep : ℤ)) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hy_l : y ∈ A.ball l := A.ball_mono hl (hball_sub hy)
    exact A.ball_add_subset l hx hy_l
  let V₀ : ℝ := (volume A.ellipsoid).toReal
  let C_v : ℝ := A.base ^ A.doublingStep * V₀
  have hV₀_nonneg : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hCv : 0 ≤ C_v := mul_nonneg (pow_nonneg A.base_pos.le _) hV₀_nonneg
  have hell_fin : volume A.ellipsoid ≠ ∞ := by
    rw [ExpansiveDilation.ofDiagonal_ellipsoid lam hlam]
    exact measure_ball_lt_top.ne
  have hV₀_eq : ENNReal.ofReal V₀ = volume A.ellipsoid := ENNReal.ofReal_toReal hell_fin
  have hv_ball :
      volume.withDensity (fun _ ↦ (1 : ℝ≥0∞)) (A.ball l + Metric.ball 0 t) ≤
        ENNReal.ofReal C_v * ENNReal.ofReal (A.base ^ l) := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    calc
      volume (A.ball l + Metric.ball 0 t)
        ≤ volume (A.ball (l + (A.doublingStep : ℤ))) := measure_mono hsum_sub
      _ = ENNReal.ofReal (A.base ^ (l + (A.doublingStep : ℤ))) * volume A.ellipsoid :=
          A.volume_ball volume (l + (A.doublingStep : ℤ))
      _ = ENNReal.ofReal C_v * ENNReal.ofReal (A.base ^ l) := by
          rw [← hV₀_eq, ← ENNReal.ofReal_mul (zpow_nonneg A.base_pos.le _),
            ← ENNReal.ofReal_mul hCv]
          congr 1
          dsimp only [C_v]
          rw [zpow_add₀ A.base_pos.ne', zpow_natCast]
          ring
  have hbound := eWeightedAmalgamNorm_indicator_anisoBall_le A (μ := volume) measurable_const
    (fun _ ↦ (1 : ℝ≥0∞)) hp hp_top hq l t
    (fun x _ ↦ by
      rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
      exact Metric.measure_ball_pos volume x ht)
    (fun x _ ↦ by
      rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
      exact measure_ball_lt_top.ne)
    hCv hv_ball
  have hell : A.ellipsoid = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ExpansiveDilation.ofDiagonal_ellipsoid lam hlam
  simpa only [V₀, C_v, hell] using hbound

/-- For every diagonal expansive dilation `A` on `EuclideanSpace ℝ (Fin d)` and every `t > 0`,
there exists a threshold scale `l₀ : ℤ` such that the unit-weight amalgam norm of `1_{B_l}`
satisfies the `O(b^{l / q})` growth bound for all `l ≥ l₀` (`1 ≤ q ≤ ∞`). -/
theorem exists_eWeightedAmalgamNorm_ofDiagonal_indicator_anisoBall_le {d : ℕ} [NeZero d]
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 < |lam i|)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 < t) :
    let A := ExpansiveDilation.ofDiagonal lam hlam
    ∃ l₀ : ℤ, ∀ l : ℤ, l₀ ≤ l →
      eWeightedAmalgamNorm volume (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ (1 : ℝ≥0∞)) p q t
        ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
        ENNReal.ofReal ((A.base ^ A.doublingStep *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ^
            (1 / q.toReal)) *
          ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)) := by
  dsimp only
  set A := ExpansiveDilation.ofDiagonal lam hlam
  obtain ⟨n₀, hn₀⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt A.one_lt_expansiveFactor) t).exists
  refine ⟨(n₀ : ℤ), fun l hl ↦ ?_⟩
  have hrpos : 0 < A.expansiveFactor ^ n₀ :=
    pow_pos (zero_lt_one.trans A.one_lt_expansiveFactor) n₀
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t ⊆ A.ball (n₀ : ℤ) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsmul : x ∈ (A.expansiveFactor ^ n₀) • A.ellipsoid := by
      refine ⟨(A.expansiveFactor ^ n₀)⁻¹ • x, ?_, ?_⟩
      · rw [ExpansiveDilation.ofDiagonal_ellipsoid lam hlam, Metric.mem_ball, dist_zero_right,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
        calc
          (A.expansiveFactor ^ n₀)⁻¹ * ‖x‖ < (A.expansiveFactor ^ n₀)⁻¹ * t :=
            mul_lt_mul_of_pos_left hx (inv_pos.mpr hrpos)
          _ ≤ (A.expansiveFactor ^ n₀)⁻¹ * A.expansiveFactor ^ n₀ :=
            mul_le_mul_of_nonneg_left hn₀ (inv_nonneg.mpr hrpos.le)
          _ = 1 := inv_mul_cancel₀ hrpos.ne'
      · dsimp only
        rw [← mul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    have hpow : ∀ m : ℕ, (A.expansiveFactor ^ m) • A.ellipsoid ⊆ A.ball (m : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rintro _ ⟨y, hy, rfl⟩
        have hry : A.expansiveFactor • y ∈ A.toLinearEquiv '' A.ellipsoid :=
          A.smul_ellipsoid_subset_image ⟨y, hy, rfl⟩
        rcases hry with ⟨z, hz, hzy⟩
        have hz_ball : (A.expansiveFactor ^ n) • z ∈ A.ball (n : ℤ) := ih ⟨z, hz, rfl⟩
        rw [ExpansiveDilation.ball_def] at hz_ball
        rcases hz_ball with ⟨w, hw, hwn⟩
        rw [ExpansiveDilation.ball_def]
        refine ⟨w, hw, ?_⟩
        dsimp only
        have hstep : (A.expansiveFactor ^ (n + 1)) • y =
            A.toLinearEquiv ((A.toLinearEquiv ^ (n : ℤ)) w) := by
          calc
            (A.expansiveFactor ^ (n + 1)) • y
              = (A.expansiveFactor ^ n * A.expansiveFactor) • y := by rw [pow_succ]
            _ = (A.expansiveFactor ^ n) • (A.expansiveFactor • y) := mul_smul _ _ _
            _ = (A.expansiveFactor ^ n) • A.toLinearEquiv z := by rw [hzy]
            _ = A.toLinearEquiv ((A.expansiveFactor ^ n) • z) := (map_smul _ _ _).symm
            _ = A.toLinearEquiv ((A.toLinearEquiv ^ (n : ℤ)) w) := by rw [hwn]
        rw [hstep, ← mul_apply_eq_comp]
        congr 1
        push_cast
        rw [zpow_add_one]
        exact (Commute.self_zpow A.toLinearEquiv (n : ℤ)).symm
    exact hpow n₀ hsmul
  exact eWeightedAmalgamNorm_ofDiagonal_indicator_anisoBall_le_of_subset hlam hp hp_top hq
    ht hsub hl

end AnisotropicBallIndicators

/-! ### 4. Dual Ball Norm Pairing and Dyadic Scale Ratio Bounds (Lemma 2.4) -/

section DualNormProductAndRatio

private lemma inv_toReal_add_inv_toReal_eq_one {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : 1 < q) :
    1 / q.toReal + 1 / q'.toReal = 1 := by
  have hinv : q⁻¹ + q'⁻¹ = 1 := hqq.inv_add_inv_eq_one
  have hinv_real : (q⁻¹ + q'⁻¹).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hinv
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq).ne')
      (ENNReal.inv_ne_top.mpr hqq.symm.pos.ne'), ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_one] at hinv_real
  simpa only [one_div] using hinv_real

/-- Lemma 2.4: upper bound on the normalized dual product
`(|B_k|)^{-1} ‖χ_{B_k}‖_{(L^p_w, L^q_v)_t} ‖χ_{B_k}‖_{(L^{p'}_{w'}, L^{q'}_{v'})_t}`
for conjugate exponents `1 < q < ∞` and `q.HolderConjugate q'`. -/
theorem anisoBall_dual_norm_product_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (A : ExpansiveDilation E) (μ : Measure E) (w v w' v' : E → ℝ≥0∞)
    {p p' q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : 1 < q) (t : ℝ) (k : ℤ)
    {C₁ C₂ : ℝ≥0∞}
    (hnorm₁ : eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)))
    (hnorm₂ : eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₂ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q'.toReal))) :
    (ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ *
      eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
      eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * C₂ * (μ A.ellipsoid)⁻¹ := by
  have hq_inv : 1 / q.toReal + 1 / q'.toReal = 1 := inv_toReal_add_inv_toReal_eq_one hq
  have hbk_pos : 0 < ENNReal.ofReal (A.base ^ k) :=
    ENNReal.ofReal_pos.mpr (zpow_pos A.base_pos k)
  have hbk_top : ENNReal.ofReal (A.base ^ k) ≠ ∞ := ENNReal.ofReal_ne_top
  have hbase_prod :
      ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)) *
        ENNReal.ofReal (A.base ^ ((k : ℝ) / q'.toReal)) =
        ENNReal.ofReal (A.base ^ k) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _), ← Real.rpow_add A.base_pos]
    congr 1
    have hexp : (k : ℝ) / q.toReal + (k : ℝ) / q'.toReal = (k : ℝ) := by
      calc
        (k : ℝ) / q.toReal + (k : ℝ) / q'.toReal
          = (k : ℝ) * (1 / q.toReal + 1 / q'.toReal) := by ring
        _ = (k : ℝ) * 1 := by rw [hq_inv]
        _ = (k : ℝ) := mul_one _
    rw [hexp, Real.rpow_intCast]
  calc
    (ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ *
        eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
        eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
      ≤ (ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ *
          (C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal))) *
          (C₂ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q'.toReal))) :=
        mul_le_mul' (mul_le_mul_right hnorm₁ _) hnorm₂
    _ = (ENNReal.ofReal (A.base ^ k))⁻¹ * (μ A.ellipsoid)⁻¹ * C₁ * C₂ *
          (ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)) *
            ENNReal.ofReal (A.base ^ ((k : ℝ) / q'.toReal))) := by
        rw [ENNReal.mul_inv (Or.inl hbk_pos.ne') (Or.inl hbk_top)]
        ring
    _ = ((ENNReal.ofReal (A.base ^ k))⁻¹ * ENNReal.ofReal (A.base ^ k)) *
          (C₁ * C₂ * (μ A.ellipsoid)⁻¹) := by
        rw [hbase_prod]
        ring
    _ = C₁ * C₂ * (μ A.ellipsoid)⁻¹ := by
        rw [ENNReal.inv_mul_cancel hbk_pos.ne' hbk_top, one_mul]

/-- Paper-proof derivation of Lemma 2.4 (`article__23_.tex:366--386`): on an anisotropic ball
`B_k = A.ball k`, if the ball-averaging operator satisfies
`‖|f|_{B_k} χ_{B_k}‖_{(L^p_w, L^q_v)_t} ≤ C_avg ‖f χ_{B_k}‖_{(L^p_w, L^q_v)_t}` and the dual
ball indicator satisfies the associate-space duality bound against
`{f : ‖f‖_{(L^p_w, L^q_v)_t} ≤ 1}`, then
`(μ (A.ball k))⁻¹ ‖χ_{B_k}‖_{(L^p_w, L^q_v)_t} ‖χ_{B_k}‖_{(L^{p'}_{w'}, L^{q'}_{v'})_t} ≤
C_d * C_avg`. -/
theorem anisoBall_dual_norm_product_le_of_averaging {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v w' v' : E → ℝ≥0∞)
    (p p' q q' : ℝ≥0∞) (t : ℝ) (k : ℤ)
    {C_avg C_d : ℝ≥0∞}
    (havg : ∀ f : E → ℝ≥0∞, AEStronglyMeasurable f μ →
      eWeightedAmalgamNorm μ w v p q t
        ((A.ball k).indicator (fun _ ↦ (μ (A.ball k))⁻¹ * ∫⁻ y in A.ball k, f y ∂μ)) ≤
        C_avg * eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator f))
    (hdual :
      eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
        C_d * ⨆ (f : E → ℝ≥0∞) (_ : AEStronglyMeasurable f μ)
          (_ : eWeightedAmalgamNorm μ w v p q t f ≤ 1), ∫⁻ y in A.ball k, f y ∂μ) :
    (μ (A.ball k))⁻¹ *
      eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
      eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C_d * C_avg := by
  set N_k := eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  set N'_k := eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  have hsup_le :
      (⨆ (f : E → ℝ≥0∞) (_ : AEStronglyMeasurable f μ)
        (_ : eWeightedAmalgamNorm μ w v p q t f ≤ 1),
          (μ (A.ball k))⁻¹ * N_k * ∫⁻ y in A.ball k, f y ∂μ) ≤ C_avg := by
    refine iSup₂_le fun f hf ↦ iSup_le fun hf_le ↦ ?_
    set c : ℝ≥0∞ := (μ (A.ball k))⁻¹ * ∫⁻ y in A.ball k, f y ∂μ
    have hrearr : (μ (A.ball k))⁻¹ * N_k * ∫⁻ y in A.ball k, f y ∂μ = c * N_k := by
      dsimp only [c]; ring
    rw [hrearr]
    have hind_le : eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ c)) ≤
        C_avg := by
      refine (havg f hf).trans ?_
      have hmono :
          eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator f) ≤
            eWeightedAmalgamNorm μ w v p q t f := by
        refine eWeightedAmalgamNorm_mono_ae hw v (hf.indicator (A.measurableSet_ball k)) ?_
        refine Filter.Eventually.of_forall fun x ↦ ?_
        simp only [eNorm_eq_self]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le) x
      exact (mul_le_mul_right (hmono.trans hf_le) C_avg).trans_eq (mul_one _)
    by_cases hN0 : N_k = 0
    · simp [hN0]
    · by_cases hc : c = ∞
      · have hnat : ∀ n : ℕ, (n : ℝ≥0∞) * N_k ≤ C_avg := by
          intro n
          have hsmul :
              (n : ℝ≥0) • ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
                ((A.ball k).indicator (fun _ ↦ (n : ℝ≥0∞))) := by
            ext x; by_cases hx : x ∈ A.ball k <;> simp [hx]
          have hle_n :
              (n : ℝ≥0∞) * N_k ≤
                eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ c)) := by
            calc (n : ℝ≥0∞) * N_k
                = eWeightedAmalgamNorm μ w v p q t
                    ((n : ℝ≥0) • ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))) := by
                  rw [eWeightedAmalgamNorm_const_smul_nnreal, NNReal.eNorm_eq_coe,
                    ENNReal.coe_natCast]
              _ = eWeightedAmalgamNorm μ w v p q t
                    ((A.ball k).indicator (fun _ ↦ (n : ℝ≥0∞))) := by rw [hsmul]
              _ ≤ eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ c)) := by
                  refine eWeightedAmalgamNorm_mono_ae hw v
                    (measurable_const.indicator (A.measurableSet_ball k)).aestronglyMeasurable ?_
                  refine Filter.Eventually.of_forall fun x ↦ ?_
                  simp only [eNorm_eq_self]
                  by_cases hx : x ∈ A.ball k
                  · simp [hx, hc]
                  · simp [hx]
          exact hle_n.trans hind_le
        have hsup_nat : (⨆ n : ℕ, (n : ℝ≥0∞) * N_k) = ∞ := by
          rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hN0]
        have htop_le : ∞ ≤ C_avg := hsup_nat ▸ iSup_le hnat
        simpa [hc, hN0] using htop_le
      · have hsmul :
            ((A.ball k).indicator (fun _ ↦ c)) =
              c.toNNReal • ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
          ext x; by_cases hx : x ∈ A.ball k <;> simp [hx, ENNReal.coe_toNNReal hc]
        have heq :
            c * N_k = eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ c)) := by
          rw [hsmul, eWeightedAmalgamNorm_const_smul_nnreal, NNReal.eNorm_eq_coe,
            ENNReal.coe_toNNReal hc]
        exact heq ▸ hind_le
  calc
    (μ (A.ball k))⁻¹ * N_k * N'_k
      ≤ (μ (A.ball k))⁻¹ * N_k *
          (C_d * ⨆ (f : E → ℝ≥0∞) (_ : AEStronglyMeasurable f μ)
            (_ : eWeightedAmalgamNorm μ w v p q t f ≤ 1), ∫⁻ y in A.ball k, f y ∂μ) :=
        mul_le_mul_right hdual _
    _ = C_d * ((μ (A.ball k))⁻¹ * N_k *
          ⨆ (f : E → ℝ≥0∞) (_ : AEStronglyMeasurable f μ)
            (_ : eWeightedAmalgamNorm μ w v p q t f ≤ 1), ∫⁻ y in A.ball k, f y ∂μ) := by ring
    _ = C_d * ⨆ (f : E → ℝ≥0∞) (_ : AEStronglyMeasurable f μ)
          (_ : eWeightedAmalgamNorm μ w v p q t f ≤ 1),
            (μ (A.ball k))⁻¹ * N_k * ∫⁻ y in A.ball k, f y ∂μ := by
        simp only [ENNReal.mul_iSup]
    _ ≤ C_d * C_avg := mul_le_mul_right hsup_le C_d

/-- Direct division-free dyadic anisotropic ball product bound used in Theorem 4.1:
`b^{-k} ‖χ_{B_j}‖_{(L^{p'}_{w'}, L^{q'}_{v'})_t} ‖χ_{B_k}‖_{(L^p_w, L^q_v)_t}`
`≤ C₁ C₂ b^{(j - k)/q'}`. -/
theorem anisoBall_dual_norm_product_le_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (A : ExpansiveDilation E) (μ : Measure E) (w v w' v' : E → ℝ≥0∞)
    {p p' q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : 1 < q) (t : ℝ) (j k : ℤ)
    {C₁ C₂ : ℝ≥0∞}
    (hnorm_k : eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)))
    (hnorm_j : eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₂ * ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal))) :
    ENNReal.ofReal (A.base ^ (-k)) *
      eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
      eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * C₂ * ENNReal.ofReal (A.base ^ ((j - k : ℝ) / q'.toReal)) := by
  have hq_inv : 1 / q.toReal + 1 / q'.toReal = 1 := inv_toReal_add_inv_toReal_eq_one hq
  calc
    ENNReal.ofReal (A.base ^ (-k)) *
        eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
        eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
      ≤ ENNReal.ofReal (A.base ^ (-k)) *
          (C₂ * ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal))) *
          (C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal))) :=
        mul_le_mul' (mul_le_mul_right hnorm_j _) hnorm_k
    _ = C₁ * C₂ *
          (ENNReal.ofReal (A.base ^ (-k)) *
            (ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal)) *
              ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)))) := by ring
    _ = C₁ * C₂ * ENNReal.ofReal (A.base ^ ((j - k : ℝ) / q'.toReal)) := by
        congr 1
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
          ← ENNReal.ofReal_mul (zpow_nonneg A.base_pos.le _),
          ← Real.rpow_add A.base_pos, ← Real.rpow_intCast, ← Real.rpow_add A.base_pos]
        congr 1
        have hexp :
            ((-k : ℤ) : ℝ) + ((j : ℝ) / q'.toReal + (k : ℝ) / q.toReal) =
              (j - k : ℝ) / q'.toReal := by
          have hk_split : (k : ℝ) / q.toReal = (k : ℝ) - (k : ℝ) / q'.toReal := by
            have h1 : 1 / q.toReal = 1 - 1 / q'.toReal := eq_sub_of_add_eq hq_inv
            rw [div_eq_mul_one_div, h1]
            ring
          push_cast
          rw [hk_split]
          ring
        rw [hexp]

/-- Quotient bound
`‖χ_{B_j}‖_{(L^{p'}_{w'}, L^{q'}_{v'})_t} / ‖χ_{B_k}‖_{(L^{p'}_{w'}, L^{q'}_{v'})_t}`
derived from the lower-bound counterpart of Lemma 2.4 (Theorem 4.1 lines 547--549). -/
theorem anisoBall_dual_norm_quotient_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (A : ExpansiveDilation E) (μ : Measure E) (w v w' v' : E → ℝ≥0∞)
    {p p' q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : 1 < q) (t : ℝ) (j k : ℤ)
    {C₁ C₂ C₃ : ℝ≥0∞}
    (hball_pos : 0 < μ A.ellipsoid) (hball_top : μ A.ellipsoid ≠ ∞)
    (hnorm'_k_pos : 0 < eWeightedAmalgamNorm μ w' v' p' q' t
      ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))))
    (hnorm'_k_top : eWeightedAmalgamNorm μ w' v' p' q' t
      ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≠ ∞)
    (hlower : ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid ≤
      C₃ * eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
        eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))))
    (hnorm_k : eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)))
    (hnorm'_j : eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₂ * ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal))) :
    eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
      (eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))))⁻¹ ≤
      C₁ * C₂ * C₃ * (μ A.ellipsoid)⁻¹ *
        ENNReal.ofReal (A.base ^ ((j - k : ℝ) / q'.toReal)) := by
  have hq_inv : 1 / q.toReal + 1 / q'.toReal = 1 := inv_toReal_add_inv_toReal_eq_one hq
  have hbk_pos : 0 < ENNReal.ofReal (A.base ^ k) :=
    ENNReal.ofReal_pos.mpr (zpow_pos A.base_pos k)
  have hbk_top : ENNReal.ofReal (A.base ^ k) ≠ ∞ := ENNReal.ofReal_ne_top
  set N_k := eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  set N'_k := eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  set N'_j := eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  have hinv_k :
      N'_k⁻¹ ≤ C₁ * C₃ * (μ A.ellipsoid)⁻¹ * ENNReal.ofReal (A.base ^ (-(k : ℝ) / q'.toReal)) := by
    have h1 :
        ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid ≤
          C₃ * (C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal))) * N'_k :=
      hlower.trans (mul_le_mul_left (mul_le_mul_right hnorm_k C₃) N'_k)
    have h2 :
        (ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid) *
            ((ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ * N'_k⁻¹) ≤
          (C₃ * (C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal))) * N'_k) *
            ((ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ * N'_k⁻¹) :=
      mul_le_mul_left h1 _
    have hprod_pos : 0 < ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid :=
      ENNReal.mul_pos hbk_pos.ne' hball_pos.ne'
    have hprod_top : ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid ≠ ∞ :=
      ENNReal.mul_ne_top hbk_top hball_top
    have hlhs :
        (ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid) *
            ((ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ * N'_k⁻¹) = N'_k⁻¹ := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hprod_pos.ne' hprod_top, one_mul]
    have hrhs :
        (C₃ * (C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal))) * N'_k) *
            ((ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid)⁻¹ * N'_k⁻¹) =
          C₁ * C₃ * (μ A.ellipsoid)⁻¹ * ENNReal.ofReal (A.base ^ (-(k : ℝ) / q'.toReal)) := by
      rw [ENNReal.mul_inv (Or.inl hbk_pos.ne') (Or.inl hbk_top)]
      have hrearr :
          (C₃ * (C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal))) * N'_k) *
              ((ENNReal.ofReal (A.base ^ k))⁻¹ * (μ A.ellipsoid)⁻¹ * N'_k⁻¹) =
            (N'_k * N'_k⁻¹) * (C₁ * C₃ * (μ A.ellipsoid)⁻¹ *
              (ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)) *
                (ENNReal.ofReal (A.base ^ k))⁻¹)) := by ring
      rw [hrearr, ENNReal.mul_inv_cancel hnorm'_k_pos.ne' hnorm'_k_top, one_mul]
      congr 1
      have hinv_bk : (ENNReal.ofReal (A.base ^ k))⁻¹ = ENNReal.ofReal (A.base ^ (-k)) := by
        rw [← ENNReal.ofReal_inv_of_pos (zpow_pos A.base_pos k), zpow_neg]
      rw [hinv_bk, ← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
        ← Real.rpow_intCast, ← Real.rpow_add A.base_pos]
      congr 2
      have hk_split : (k : ℝ) / q.toReal = (k : ℝ) - (k : ℝ) / q'.toReal := by
        have h1 : 1 / q.toReal = 1 - 1 / q'.toReal := eq_sub_of_add_eq hq_inv
        rw [div_eq_mul_one_div, h1]
        ring
      push_cast
      rw [hk_split]
      ring
    rwa [hlhs, hrhs] at h2
  calc
    N'_j * N'_k⁻¹
      ≤ (C₂ * ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal))) *
          (C₁ * C₃ * (μ A.ellipsoid)⁻¹ * ENNReal.ofReal (A.base ^ (-(k : ℝ) / q'.toReal))) :=
        mul_le_mul' hnorm'_j hinv_k
    _ = C₁ * C₂ * C₃ * (μ A.ellipsoid)⁻¹ *
          (ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal)) *
            ENNReal.ofReal (A.base ^ (-(k : ℝ) / q'.toReal))) := by ring
    _ = C₁ * C₂ * C₃ * (μ A.ellipsoid)⁻¹ *
          ENNReal.ofReal (A.base ^ ((j - k : ℝ) / q'.toReal)) := by
        congr 1
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _), ← Real.rpow_add A.base_pos]
        congr 2
        ring

/-- Dyadic anisotropic ball ratio bound used in Theorem 4.1 (lines 546--550):
`b^{-k} ‖χ_{B_j}‖_{(L^{p'}_{w'}, L^{q'}_{v'})_t} ‖χ_{B_k}‖_{(L^p_w, L^q_v)_t}`
`≤ C₁ C₂ b^{(j - k)/q'}`. -/
theorem anisoBall_dual_norm_ratio_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (A : ExpansiveDilation E) (μ : Measure E) (w v w' v' : E → ℝ≥0∞)
    {p p' q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : 1 < q) (t : ℝ) (j k : ℤ)
    {C₁ C₂ : ℝ≥0∞}
    (hnorm_k : eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * ENNReal.ofReal (A.base ^ ((k : ℝ) / q.toReal)))
    (hnorm_j : eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₂ * ENNReal.ofReal (A.base ^ ((j : ℝ) / q'.toReal))) :
    ENNReal.ofReal (A.base ^ (-k)) *
      eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
      eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * C₂ * ENNReal.ofReal (A.base ^ ((j - k : ℝ) / q'.toReal)) :=
  anisoBall_dual_norm_product_le_rpow A μ w v w' v' hq t j k hnorm_k hnorm_j

end DualNormProductAndRatio

end Papers.arxiv_2607_01260
