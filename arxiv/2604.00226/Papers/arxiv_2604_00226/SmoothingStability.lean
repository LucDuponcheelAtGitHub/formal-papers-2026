module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2604_00226.Smoothing

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Stability, Lipschitz Continuity, and Chen–Mangasarian Smoothing Kernel

This module establishes the `liminf` stability properties (for both vanishing `δ_n ↓ 0` and
fixed `δ > 0`) and uniform `1`-Lipschitz continuity of the smoothed positive part `(·)_{+, δ}`,
together with verification of `SmoothingKernelAssump` for the concrete Chen–Mangasarian logistic
density kernel (`arXiv:2604.00226v2`, Section 3.2).

## Main declarations

- `Papers.«arxiv-2604.00226».posPart_le_liminf_smoothPosPart`,
  `Papers.«arxiv-2604.00226».smoothPosPart_le_liminf_of_le_liminf`: `liminf`
  stability along vanishing `δ_n → 0` and for fixed `δ > 0`.
- `Papers.«arxiv-2604.00226».lipschitzWith_one_smoothPosPart`,
  `Papers.«arxiv-2604.00226».abs_smoothPosPart_sub_le`,
  `Papers.«arxiv-2604.00226».smoothPosPart_le_abs_add_zero`: uniform `1`-Lipschitz
  continuity and linear growth bound.
- `Papers.«arxiv-2604.00226».chenMangasarianKernel`,
  `Papers.«arxiv-2604.00226».smoothingKernelAssump_chenMangasarian`: the concrete
  Chen–Mangasarian logistic density kernel `e^{-x} / (1 + e^{-x})²`.

## Source correspondence

Corresponds to Section 3.2
of `arXiv:2604.00226v2`:

- Lemma 3.1 →
  `posPart_le_liminf_smoothPosPart` (iii),
  `lipschitzWith_one_smoothPosPart` (iv)
- Chen–Mangasarian example (Chen–Mangasarian 1996, Section 3.2) →
  `chenMangasarianKernel`, `smoothingKernelAssump_chenMangasarian`

## Source notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Pointwise

namespace Papers.arxiv_2604_00226

private lemma posPart_le_liminf_posPart {u : ℕ → ℝ} {x : ℝ}
    (hx : (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop) :
    ((max 0 x : ℝ) : EReal) ≤ liminf (fun n ↦ ((max 0 (u n) : ℝ) : EReal)) atTop := by
  rw [le_liminf_iff]
  intro y hy
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_left hx0] at hy
    filter_upwards with n
    exact lt_of_lt_of_le hy (EReal.coe_le_coe_iff.2 (le_max_left 0 (u n)))
  · rw [max_eq_right hx0] at hy
    have hev : ∀ᶠ n in atTop, y < (u n : EReal) :=
      (le_liminf_iff (f := atTop) (u := fun n ↦ (u n : EReal))).mp hx y hy
    filter_upwards [hev] with n hn
    exact lt_of_lt_of_le hn (EReal.coe_le_coe_iff.2 (le_max_right 0 (u n)))

/-- Limit-inferior stability along a vanishing sequence `δ_n ↓ 0`:
if `x ≤ liminf u_n`, then `max 0 x ≤ liminf (u_n)_{+, δ_n}`. -/
theorem posPart_le_liminf_smoothPosPart {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_zero : Tendsto δ atTop (𝓝 0)) {u : ℕ → ℝ} {x : ℝ}
    (hx : (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop) :
    ((max 0 x : ℝ) : EReal) ≤
      liminf (fun n ↦ (smoothPosPart ζ (δ n) (u n) : EReal)) atTop := by
  have hpos := posPart_le_liminf_posPart hx
  have h1 :
      liminf (fun n ↦ ((max 0 (u n) : ℝ) : EReal)) atTop +
          liminf (fun n ↦ ((-(δ n * smoothingLowerConst ζ) : ℝ) : EReal)) atTop ≤
        liminf (fun n ↦
          ((max 0 (u n) : ℝ) : EReal) +
            ((-(δ n * smoothingLowerConst ζ) : ℝ) : EReal)) atTop :=
    EReal.le_liminf_add
  have hshift_tendsto :
      Tendsto (fun n ↦ ((-(δ n * smoothingLowerConst ζ) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) := by
    have hr : Tendsto (fun n ↦ -(δ n * smoothingLowerConst ζ)) atTop (𝓝 0) := by
      simpa using (hδ_zero.mul_const (smoothingLowerConst ζ)).neg
    exact EReal.continuous_coe_iff.2 continuous_id |>.continuousAt.tendsto.comp hr
  have hshift_liminf :
      liminf (fun n ↦ ((-(δ n * smoothingLowerConst ζ) : ℝ) : EReal)) atTop = 0 :=
    hshift_tendsto.liminf_eq
  have hbound :
      liminf (fun n ↦
          ((max 0 (u n) : ℝ) : EReal) +
            ((-(δ n * smoothingLowerConst ζ) : ℝ) : EReal)) atTop ≤
        liminf (fun n ↦ (smoothPosPart ζ (δ n) (u n) : EReal)) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlo := (smoothPosPart_sub_posPart_bounds hζ (hδ_pos n) (u n)).1
    linarith
  calc
    ((max 0 x : ℝ) : EReal)
        = ((max 0 x : ℝ) : EReal) + 0 := (add_zero _).symm
    _ ≤ liminf (fun n ↦ ((max 0 (u n) : ℝ) : EReal)) atTop +
          liminf (fun n ↦ ((-(δ n * smoothingLowerConst ζ) : ℝ) : EReal)) atTop := by
        rw [hshift_liminf]
        exact add_le_add_left hpos 0
    _ ≤ liminf (fun n ↦ (smoothPosPart ζ (δ n) (u n) : EReal)) atTop :=
        h1.trans hbound

/-- Limit-inferior stability for fixed `δ > 0`:
if `x ≤ liminf u_n`, then `(x)_{+, δ} ≤ liminf (u_n)_{+, δ}`. -/
theorem smoothPosPart_le_liminf_of_le_liminf {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℝ} {x : ℝ}
    (hx : (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop) :
    (smoothPosPart ζ δ x : EReal) ≤
      liminf (fun n ↦ (smoothPosPart ζ δ (u n) : EReal)) atTop := by
  have hcont : Continuous (smoothPosPart ζ δ) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_smoothPosPart hζ hδ t).continuousAt
  rw [le_liminf_iff]
  intro y hy
  by_cases hy_bot : y = ⊥
  · subst hy_bot
    filter_upwards with n
    exact EReal.bot_lt_coe _
  by_cases hy_top : y = ⊤
  · subst hy_top
    exact absurd hy not_top_lt
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  rw [EReal.coe_lt_coe_iff] at hy
  have hopen : IsOpen ((smoothPosPart ζ δ) ⁻¹' Ioi y) :=
    isOpen_Ioi.preimage hcont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen x hy
  have hx_lt : ((x - r / 2 : ℝ) : EReal) < (x : EReal) :=
    EReal.coe_lt_coe_iff.2 (by linarith)
  have hev : ∀ᶠ n in atTop, ((x - r / 2 : ℝ) : EReal) < (u n : EReal) :=
    (le_liminf_iff (f := atTop) (u := fun n ↦ (u n : EReal))).mp hx _
      (lt_of_lt_of_le hx_lt le_rfl)
  filter_upwards [hev] with n hn
  rw [EReal.coe_lt_coe_iff] at hn ⊢
  have hmem : x - r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |x - r / 2 - x| = r / 2 := by
      rw [show x - r / 2 - x = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr_pos)]
    linarith
  have hval : y < smoothPosPart ζ δ (x - r / 2) := hr_sub hmem
  exact lt_of_lt_of_le hval (smoothPosPart_mono hζ hδ hn.le)

/-- For every `δ > 0`, `(·)_{+, δ}` is `1`-Lipschitz continuous. -/
theorem lipschitzWith_one_smoothPosPart {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith 1 (smoothPosPart ζ δ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_smoothPosPart hζ hδ x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_smoothPosPart hζ hδ x).deriv]
  change ‖smoothingDeriv ζ δ x‖ ≤ (1 : ℝ)
  rw [Real.norm_of_nonneg (smoothingDeriv_nonneg hζ hδ x)]
  exact smoothingDeriv_le_one hζ hδ x

/-- Pointwise `1`-Lipschitz bound `|(x)_{+, δ} - (y)_{+, δ}| ≤ |x - y|`. -/
lemma abs_smoothPosPart_sub_le {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |smoothPosPart ζ δ x - smoothPosPart ζ δ y| ≤ |x - y| := by
  have h := (lipschitzWith_one_smoothPosPart hζ hδ).dist_le_mul x y
  simpa [Real.dist_eq] using h

/-- Linear growth bound `(x)_{+, δ} ≤ |x| + (0)_{+, δ}`. -/
lemma smoothPosPart_le_abs_add_zero {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothPosPart ζ δ x ≤ |x| + smoothPosPart ζ δ 0 := by
  have h := abs_smoothPosPart_sub_le hζ hδ x 0
  rw [sub_zero] at h
  linarith [(abs_le.1 h).2]

/-! ### Chen–Mangasarian concrete benchmark kernel -/

/-- The Chen–Mangasarian logistic density kernel
`ζ(x) = e^{-x} / (1 + e^{-x})²`. -/
noncomputable def chenMangasarianKernel (x : ℝ) : ℝ :=
  Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

/-- Unfolding identity for `chenMangasarianKernel`. -/
lemma chenMangasarianKernel_def (x : ℝ) :
    chenMangasarianKernel x = Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 :=
  (rfl)

private lemma chenMangasarianKernel_even (x : ℝ) :
    chenMangasarianKernel (-x) = chenMangasarianKernel x := by
  rw [chenMangasarianKernel_def, chenMangasarianKernel_def, neg_neg]
  have hpos : Real.exp x ≠ 0 := Real.exp_ne_zero x
  rw [Real.exp_neg]
  field_simp [hpos]
  ring

private lemma chenMangasarianKernel_pos (x : ℝ) :
    0 < chenMangasarianKernel x := by
  rw [chenMangasarianKernel_def]
  exact div_pos (Real.exp_pos (-x)) (pow_pos (by linarith [Real.exp_pos (-x)]) 2)

private lemma chenMangasarianKernel_le_exp_neg_abs (x : ℝ) :
    chenMangasarianKernel x ≤ Real.exp (-|x|) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, chenMangasarianKernel_def]
    have hden : 1 ≤ (1 + Real.exp (-x)) ^ 2 := by
      nlinarith [Real.exp_pos (-x)]
    exact div_le_self (Real.exp_pos (-x)).le hden
  · rw [← chenMangasarianKernel_even x, abs_of_nonpos hx, neg_neg,
      chenMangasarianKernel_def, neg_neg]
    have hden : 1 ≤ (1 + Real.exp x) ^ 2 := by
      nlinarith [Real.exp_pos x]
    exact div_le_self (Real.exp_pos x).le hden

private lemma integrable_mul_abs_chenMangasarian :
    Integrable (fun x : ℝ ↦ chenMangasarianKernel x * |x|) := by
  have hcont : Continuous (fun x : ℝ ↦ chenMangasarianKernel x * |x|) := by
    have hk : Continuous chenMangasarianKernel := by
      refine Continuous.div (Real.continuous_exp.comp continuous_neg)
        ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow 2) ?_
      intro x
      exact (pow_pos (by linarith [Real.exp_pos (-x)]) 2).ne'
    exact hk.mul continuous_abs
  have hdom_Ioi : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul 2
  have hdom_Iic : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp ((1 / 2 : ℝ) * x)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (a := (1 / 2 : ℝ)) (by norm_num) 0).const_mul 2
  have hIoi : IntegrableOn (fun x : ℝ ↦ chenMangasarianKernel x * |x|) (Ioi 0) := by
    refine hdom_Ioi.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hpos : 0 < x := hx
    rw [Real.norm_of_nonneg (mul_nonneg (chenMangasarianKernel_pos x).le (abs_nonneg x)),
      abs_of_pos hpos]
    have h1 : chenMangasarianKernel x ≤ Real.exp (-x) := by
      simpa [abs_of_pos hpos] using chenMangasarianKernel_le_exp_neg_abs x
    have h2 : x ≤ 2 * Real.exp ((1 / 2 : ℝ) * x) := by
      have hexp := Real.add_one_le_exp ((1 / 2 : ℝ) * x)
      linarith
    calc
      chenMangasarianKernel x * x
          ≤ Real.exp (-x) * (2 * Real.exp ((1 / 2 : ℝ) * x)) :=
            mul_le_mul h1 h2 hpos.le (Real.exp_pos (-x)).le
      _ = 2 * (Real.exp (-x) * Real.exp ((1 / 2 : ℝ) * x)) := by ring
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
            rw [← Real.exp_add]
            congr 2; ring
  have hIic : IntegrableOn (fun x : ℝ ↦ chenMangasarianKernel x * |x|) (Iic 0) := by
    refine hdom_Iic.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hnonpos : x ≤ 0 := hx
    rw [Real.norm_of_nonneg (mul_nonneg (chenMangasarianKernel_pos x).le (abs_nonneg x)),
      abs_of_nonpos hnonpos]
    have h1 : chenMangasarianKernel x ≤ Real.exp x := by
      simpa [abs_of_nonpos hnonpos] using chenMangasarianKernel_le_exp_neg_abs x
    have h2 : -x ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
      have hexp := Real.add_one_le_exp (-(1 / 2 : ℝ) * x)
      linarith
    calc
      chenMangasarianKernel x * (-x)
          ≤ Real.exp x * (2 * Real.exp (-(1 / 2 : ℝ) * x)) :=
            mul_le_mul h1 h2 (neg_nonneg.2 hnonpos) (Real.exp_pos x).le
      _ = 2 * (Real.exp x * Real.exp (-(1 / 2 : ℝ) * x)) := by ring
      _ = 2 * Real.exp ((1 / 2 : ℝ) * x) := by
            rw [← Real.exp_add]
            congr 2; ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The Chen–Mangasarian logistic density kernel satisfies
`SmoothingKernelAssump`. -/
theorem smoothingKernelAssump_chenMangasarian :
    SmoothingKernelAssump chenMangasarianKernel := by
  have hcont : Continuous chenMangasarianKernel := by
    refine Continuous.div (Real.continuous_exp.comp continuous_neg)
      ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow 2) ?_
    intro x
    exact (pow_pos (by linarith [Real.exp_pos (-x)]) 2).ne'
  have hint : Integrable chenMangasarianKernel := by
    have hIoi : IntegrableOn chenMangasarianKernel (Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (chenMangasarianKernel_pos x).le]
      simpa [abs_of_pos hx] using chenMangasarianKernel_le_exp_neg_abs x
    have hIic : IntegrableOn chenMangasarianKernel (Iic 0) := by
      refine (integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_of_nonneg (chenMangasarianKernel_pos x).le]
      simpa [abs_of_nonpos hx] using chenMangasarianKernel_le_exp_neg_abs x
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) (chenMangasarianKernel x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
      have hexp := Real.hasDerivAt_exp (-x) |>.comp x hneg
      simpa using hexp.const_add (1 : ℝ)
    have hne : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
    convert h1.inv hne using 1
    rw [chenMangasarianKernel_def]
    ring
  have hbot : Tendsto (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) atBot (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -t) atBot atTop := tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
      Real.tendsto_exp_atTop.comp h1
    have h3 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atBot atTop :=
      tendsto_atTop_add_const_left atBot 1 h2
    exact tendsto_inv_atTop_zero.comp h3
  have htop : Tendsto (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -t) atTop atBot := tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atTop (𝓝 (1 + 0 : ℝ)) :=
      h2.const_add 1
    simpa using h3.inv₀ (by norm_num)
  have hint_eq_one : ∫ x : ℝ, chenMangasarianKernel x = 1 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  have hmean_zero : (∫ x : ℝ, chenMangasarianKernel x * x) = 0 := by
    have hodd :
        (∫ x : ℝ, chenMangasarianKernel x * x) =
          -(∫ x : ℝ, chenMangasarianKernel x * x) := by
      calc
        (∫ x : ℝ, chenMangasarianKernel x * x)
            = ∫ x : ℝ, chenMangasarianKernel (-x) * (-x) := by
              rw [← integral_neg_eq_self (fun x ↦ chenMangasarianKernel x * x) volume]
        _ = ∫ x : ℝ, -(chenMangasarianKernel x * x) := by
              congr 1; ext x
              rw [chenMangasarianKernel_even x]
              ring
        _ = -(∫ x : ℝ, chenMangasarianKernel x * x) := integral_neg _
    linarith
  refine
    { continuous := hcont
      bounded := ⟨1, fun x ↦ by
        rw [abs_of_pos (chenMangasarianKernel_pos x)]
        calc
          chenMangasarianKernel x ≤ Real.exp (-|x|) :=
            chenMangasarianKernel_le_exp_neg_abs x
          _ ≤ Real.exp 0 := Real.exp_le_exp.2 (neg_nonpos.2 (abs_nonneg x))
          _ = 1 := Real.exp_zero⟩
      nonneg := fun x ↦ (chenMangasarianKernel_pos x).le
      integral_eq_one := hint_eq_one
      integrable_mul_abs := integrable_mul_abs_chenMangasarian
      moment_or_support := Or.inl hmean_zero.le
      isConnected_pos := by
        have huniv : {x : ℝ | 0 < chenMangasarianKernel x} = univ :=
          eq_univ_of_forall chenMangasarianKernel_pos
        rw [huniv]
        exact isConnected_univ }

end Papers.arxiv_2604_00226
