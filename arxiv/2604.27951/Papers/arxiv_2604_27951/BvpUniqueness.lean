module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.LogGTildeHolder
public import Papers.arxiv_2604_27951.SokhotskiPlemelj

import PaperLib.Analysis.Complex.SokhotskiLimit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

/-!
# Canonical Solution and Uniqueness for the Continuous Riemann BVP

This module formalizes Proposition `prop:bvp_sol` of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951`), constructing the canonical non-vanishing Cauchy-integral solution
$\Psi_0(z) = \exp\bigl(\frac{1}{2\pi i}\int_{\mathbb{R}}\frac{\log\widetilde{G}(\tau)}{\tau - z}
\,d\tau\bigr)$ on $\mathbb{C} \setminus \mathbb{R}$, establishing its non-tangential/unrestricted
boundary limits $\Psi_{0,\pm}(t)$ from the upper and lower half-planes, and proving via Morera
removability across $\mathbb{R}$ and Liouville's theorem that any sectionally analytic solution
$\Psi$ with $\Psi(z) = o(|z|)$ at infinity is a constant multiple of $\Psi_0$.

## Main declarations

* `canonicalLogCauchy`, `canonicalBvpSolution`: the canonical Cauchy-type integral and its
  exponential on $\mathbb{C} \setminus \mathbb{R}$.
* `canonicalLogCauchyPos`, `canonicalLogCauchyNeg`, `canonicalBvpSolutionPos`,
  `canonicalBvpSolutionNeg`: upper and lower boundary traces on $\mathbb{R}$.
* `canonicalBvpSolution_jump`: jump relation $\Psi_{0,+}(t) = \widetilde{G}(t)\Psi_{0,-}(t)$.
* `tendsto_canonicalBvpSolution_above`, `tendsto_canonicalBvpSolution_below`: boundary convergence
  from $\{z \in \mathbb{C} : \mathrm{Im}(z) > 0\}$ and
  $\{z \in \mathbb{C} : \mathrm{Im}(z) < 0\}$.
* `bvp_solution_proportional`: Proposition `prop:bvp_sol`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Canonical Solution and Half-Plane Boundary Convergence -/

section CanonicalBvpSolution

/-- Canonical Cauchy-type integral
$$F(z) = \frac{1}{2\pi i}\int_{\mathbb{R}} \frac{\log\widetilde{G}(\tau)}{\tau - z}\,d\tau$$
for $z \in \mathbb{C} \setminus \mathbb{R}$. -/
def canonicalLogCauchy (rPos rNeg mu1 mu2 : ℝ) (z : ℂ) : ℂ :=
  cauchyTransform (continuousLogGTilde rPos rNeg mu1 mu2) (logGTildeLimit rPos rNeg) z

/-- Canonical non-vanishing solution $\exp(F(z))$ to the continuous BVP on
$\mathbb{C} \setminus \mathbb{R}$. -/
def canonicalBvpSolution (rPos rNeg mu1 mu2 : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (canonicalLogCauchy rPos rNeg mu1 mu2 z)

/-- Upper boundary trace $F_+(t)$ on $\mathbb{R}$. -/
def canonicalLogCauchyPos (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t +
    (2 * Real.pi * Complex.I)⁻¹ *
      cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2) (logGTildeLimit rPos rNeg) t

/-- Lower boundary trace $F_-(t)$ on $\mathbb{R}$. -/
def canonicalLogCauchyNeg (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t +
    (2 * Real.pi * Complex.I)⁻¹ *
      cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2) (logGTildeLimit rPos rNeg) t

/-- Upper boundary trace $\Psi_{0,+}(t) = \exp(F_+(t))$. -/
def canonicalBvpSolutionPos (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (canonicalLogCauchyPos rPos rNeg mu1 mu2 t)

/-- Lower boundary trace $\Psi_{0,-}(t) = \exp(F_-(t))$. -/
def canonicalBvpSolutionNeg (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (canonicalLogCauchyNeg rPos rNeg mu1 mu2 t)

lemma canonicalLogCauchy_def (rPos rNeg mu1 mu2 : ℝ) (z : ℂ) :
    canonicalLogCauchy rPos rNeg mu1 mu2 z =
      cauchyTransform (continuousLogGTilde rPos rNeg mu1 mu2) (logGTildeLimit rPos rNeg) z := rfl

lemma canonicalBvpSolution_def (rPos rNeg mu1 mu2 : ℝ) (z : ℂ) :
    canonicalBvpSolution rPos rNeg mu1 mu2 z =
      Complex.exp (canonicalLogCauchy rPos rNeg mu1 mu2 z) := rfl

lemma canonicalLogCauchyPos_def (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) :
    canonicalLogCauchyPos rPos rNeg mu1 mu2 t =
      (1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t +
        (2 * Real.pi * Complex.I)⁻¹ *
          cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
            (logGTildeLimit rPos rNeg) t := rfl

lemma canonicalLogCauchyNeg_def (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) :
    canonicalLogCauchyNeg rPos rNeg mu1 mu2 t =
      -(1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t +
        (2 * Real.pi * Complex.I)⁻¹ *
          cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
            (logGTildeLimit rPos rNeg) t := rfl

lemma canonicalBvpSolutionPos_def (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) :
    canonicalBvpSolutionPos rPos rNeg mu1 mu2 t =
      Complex.exp (canonicalLogCauchyPos rPos rNeg mu1 mu2 t) := rfl

lemma canonicalBvpSolutionNeg_def (rPos rNeg mu1 mu2 : ℝ) (t : ℝ) :
    canonicalBvpSolutionNeg rPos rNeg mu1 mu2 t =
      Complex.exp (canonicalLogCauchyNeg rPos rNeg mu1 mu2 t) := rfl

/-- Jump relation $\Psi_{0,+}(t) = \widetilde{G}(t)\Psi_{0,-}(t)$ for all $t \in \mathbb{R}$. -/
theorem canonicalBvpSolution_jump {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (t : ℝ) :
    canonicalBvpSolutionPos rPos rNeg mu1 mu2 t =
      correctedCoeffGTilde rPos rNeg mu1 mu2 t * canonicalBvpSolutionNeg rPos rNeg mu1 mu2 t := by
  have hdiff : canonicalLogCauchyPos rPos rNeg mu1 mu2 t -
      canonicalLogCauchyNeg rPos rNeg mu1 mu2 t =
      continuousLogGTilde rPos rNeg mu1 mu2 t := by
    simp only [canonicalLogCauchyPos, canonicalLogCauchyNeg]; ring
  have hadd : canonicalLogCauchyPos rPos rNeg mu1 mu2 t =
      continuousLogGTilde rPos rNeg mu1 mu2 t + canonicalLogCauchyNeg rPos rNeg mu1 mu2 t := by
    linear_combination hdiff
  simp only [canonicalBvpSolutionPos, canonicalBvpSolutionNeg, hadd, Complex.exp_add,
    exp_continuousLogGTilde hrec t]

/-- Analyticity of $\exp(F(z))$ on $\mathbb{C} \setminus \mathbb{R}$. -/
theorem differentiableOn_canonicalBvpSolution {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    DifferentiableOn ℂ (canonicalBvpSolution rPos rNeg mu1 mu2) {z : ℂ | z.im ≠ 0} := by
  have hF := differentiableOn_cauchyTransform zero_lt_one
    (continuousLogGTilde_isBreveHolder hrec) (tendsto_continuousLogGTilde_atTop hrec)
  intro z hz
  exact ((hF z hz).cexp)

/-- Uniform upper and positive lower bounds on $\|\exp(F(z))\|$ across
$\mathbb{C} \setminus \mathbb{R}$. -/
theorem canonicalBvpSolution_bounds {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, z.im ≠ 0 →
      Real.exp (-M) ≤ ‖canonicalBvpSolution rPos rNeg mu1 mu2 z‖ ∧
      ‖canonicalBvpSolution rPos rNeg mu1 mu2 z‖ ≤ Real.exp M := by
  obtain ⟨M, hM, hbound⟩ := cauchyTransform_bounded zero_lt_one
    (continuousLogGTilde_isBreveHolder hrec) (tendsto_continuousLogGTilde_atTop hrec)
  refine ⟨M, hM, fun z hz ↦ ?_⟩
  have hF := hbound z hz
  have hre : |(canonicalLogCauchy rPos rNeg mu1 mu2 z).re| ≤ M :=
    le_trans (Complex.abs_re_le_norm _) hF
  rw [canonicalBvpSolution, Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hre).1, Real.exp_le_exp.mpr (abs_le.mp hre).2⟩

private lemma integral_sokhotskiRealKernel_eq {y a b : ℝ} (hy : y ≠ 0) :
    (∫ ω in a..b, Real.sokhotskiRealKernel y ω) =
      (1 / 2 : ℝ) * Real.log (b ^ 2 + y ^ 2) - (1 / 2 : ℝ) * Real.log (a ^ 2 + y ^ 2) := by
  have hpos : ∀ ω : ℝ, 0 < ω ^ 2 + y ^ 2 := fun ω ↦ by positivity
  have hderiv : ∀ ω ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (u ^ 2 + y ^ 2))
        (Real.sokhotskiRealKernel y ω) ω := by
    intro ω _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + y ^ 2) (2 * ω) ω := by
      simpa using ((hasDerivAt_pow 2 ω).add_const (y ^ 2))
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (u ^ 2 + y ^ 2))
        ((1 / 2 : ℝ) * (2 * ω / (ω ^ 2 + y ^ 2))) ω :=
      (h1.log (hpos ω).ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    simp only [Real.sokhotskiRealKernel_def]; ring
  have hint : IntervalIntegrable (Real.sokhotskiRealKernel y) volume a b :=
    (Real.continuous_sokhotskiRealKernel hy).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integrable_sub_limit_div_sub' {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf))
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun τ : ℝ ↦ (f τ - fInf) / ((τ : ℂ) - z)) volume := by
  obtain ⟨fInf', hfInf'_top, _, a, b, κ', _, _, _, hdecay⟩ := hf.exists_limit_at_infinity hμ
  have hfInf_eq : fInf' = fInf := tendsto_nhds_unique hfInf'_top hfInf
  subst hfInf_eq
  let r : ℝ := max (max (|a| + 1) (|b| + 1)) (2 * |z.re| + 1)
  have hr_pos : 0 < r := by
    have : 0 ≤ |a| := abs_nonneg a
    have : |a| + 1 ≤ max (|a| + 1) (|b| + 1) := le_max_left _ _
    have : max (|a| + 1) (|b| + 1) ≤ r := le_max_left _ _
    linarith
  have hden_ne : ∀ τ : ℝ, (τ : ℂ) - z ≠ 0 := fun τ h0 ↦ by
    have him : ((τ : ℂ) - z).im = 0 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
    exact hz him
  have hcont : Continuous (fun τ : ℝ ↦ (f τ - fInf') / ((τ : ℂ) - z)) :=
    (hf.1.sub continuous_const).div (by fun_prop) hden_ne
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (f τ - fInf') / ((τ : ℂ) - z)) volume :=
    hcont.aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (Icc (-r) r)]
  refine IntegrableOn.union hcont.continuousOn.integrableOn_Icc ?_
  have hp : IntegrableOn (fun τ : ℝ ↦ (2 * κ') * τ ^ (-1 - μ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr_pos).const_mul (2 * κ')
  have hn : IntegrableOn (fun τ : ℝ ↦ (2 * κ') * (-τ) ^ (-1 - μ)) (Iio (-r)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Ioi r = Iio (-r) := by ext τ; simp [mem_Iio]
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hp
  have hunion : Iio (-r) ∪ Ioi r = (Icc (-r) r)ᶜ := by
    ext τ
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_Icc, not_and_or, not_le]
  rw [← hunion]
  refine IntegrableOn.union (hn.mono' hmeas.restrict ?_) (hp.mono' hmeas.restrict ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with τ (hτ : τ < -r)
    have hnot_ab : τ ∉ Icc a b := by
      intro hmem
      have : -r ≤ a := by
        have : |a| + 1 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith [neg_abs_le a]
      linarith [hmem.1]
    have hden : (-τ) / 2 ≤ ‖(τ : ℂ) - z‖ := by
      have h1 : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
      have h2 : 2 * |z.re| + 1 ≤ r := le_max_right _ _
      have h3 : -|z.re| ≤ z.re := neg_abs_le z.re
      have h4 : z.re ≤ |z.re| := le_abs_self z.re
      rw [abs_of_nonpos (by linarith)] at h1
      linarith
    have hneg_pos : 0 < -τ := by linarith
    rw [norm_div]
    calc ‖f τ - fInf'‖ / ‖(τ : ℂ) - z‖
      _ ≤ (κ' * |τ⁻¹| ^ μ) / ((-τ) / 2) :=
          div_le_div₀ (by positivity) (hdecay τ hnot_ab) (by linarith) hden
      _ = (2 * κ') * (-τ) ^ (-1 - μ) := by
          rw [abs_inv, abs_of_nonpos (by linarith : τ ≤ 0), Real.inv_rpow hneg_pos.le,
            ← Real.rpow_neg hneg_pos.le, show (-1 - μ : ℝ) = -μ + (-1 : ℝ) by ring,
            Real.rpow_add hneg_pos, Real.rpow_neg_one]
          field_simp [hneg_pos.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : r < τ)
    have hnot_ab : τ ∉ Icc a b := by
      intro hmem
      have : b ≤ r := by
        have : |b| + 1 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith [le_abs_self b]
      linarith [hmem.2]
    have hden : τ / 2 ≤ ‖(τ : ℂ) - z‖ := by
      have h1 : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
      have h2 : 2 * |z.re| + 1 ≤ r := le_max_right _ _
      have h3 : -|z.re| ≤ z.re := neg_abs_le z.re
      have h4 : z.re ≤ |z.re| := le_abs_self z.re
      rw [abs_of_nonneg (by linarith)] at h1
      linarith
    have hpos : 0 < τ := by linarith
    rw [norm_div]
    calc ‖f τ - fInf'‖ / ‖(τ : ℂ) - z‖
      _ ≤ (κ' * |τ⁻¹| ^ μ) / (τ / 2) :=
          div_le_div₀ (by positivity) (hdecay τ hnot_ab) (by linarith) hden
      _ = (2 * κ') * τ ^ (-1 - μ) := by
          rw [abs_inv, abs_of_pos hpos, Real.inv_rpow hpos.le,
            ← Real.rpow_neg hpos.le, show (-1 - μ : ℝ) = -μ + (-1 : ℝ) by ring,
            Real.rpow_add hpos, Real.rpow_neg_one]
          field_simp [hpos.ne']

private lemma integral_Ioo_abs_rpow {L μ r : ℝ} (_hL : 0 ≤ L) (hμ : 0 < μ) (hr : 0 < r) :
    (∫ ω in Ioo (-r) r, L * |ω| ^ (μ - 1)) = (2 * L / μ) * r ^ μ := by
  have hint_pos : IntegrableOn (fun ω : ℝ ↦ ω ^ (μ - 1)) (Ioo 0 r) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ - 1)).1.mono_set
      Ioo_subset_Ioc_self
  have hint_abs_pos : IntegrableOn (fun ω : ℝ ↦ L * |ω| ^ (μ - 1)) (Ioo 0 r) :=
    (hint_pos.congr_fun (fun ω (hω : ω ∈ Ioo 0 r) ↦ by rw [abs_of_pos hω.1])
      measurableSet_Ioo).const_mul L
  have hint_abs_neg : IntegrableOn (fun ω : ℝ ↦ L * |ω| ^ (μ - 1)) (Ioo (-r) 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Ioo 0 r = Ioo (-r) 0 := by
      ext ω; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    convert (hmp.integrableOn_comp_preimage hemb).mpr hint_abs_pos using 2
    simp [abs_neg]
  have hdiff_eq : (Ioo (-r) r \ {0} : Set ℝ) = Ioo (-r) 0 ∪ Ioo 0 r := by
    ext ω
    simp only [Set.mem_sdiff, mem_Ioo, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
      · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩
  have hae : (Ioo (-r) 0 ∪ Ioo 0 r : Set ℝ) =ᵐ[volume] Ioo (-r) r := by
    rw [← hdiff_eq]
    exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton (0 : ℝ)))
  have hdisj : Disjoint (Ioo (-r) 0) (Ioo 0 r) := by
    rw [Set.disjoint_left]; intro ω h1 h2; linarith [h1.2, h2.1]
  have hval_pos : (∫ ω in Ioo 0 r, L * |ω| ^ (μ - 1)) = L * (r ^ μ / μ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
          (fun ω (hω : ω ∈ Ioo 0 r) ↦ by rw [abs_of_pos hω.1]),
      integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith : -1 < μ - 1)),
      Real.zero_rpow (by linarith : μ - 1 + 1 ≠ 0), sub_zero,
      show μ - 1 + 1 = μ by ring]
  have hval_neg : (∫ ω in Ioo (-r) 0, L * |ω| ^ (μ - 1)) = L * (r ^ μ / μ) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Ioo 0 r = Ioo (-r) 0 := by
      ext ω; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb hemb (fun ω : ℝ ↦ L * |ω| ^ (μ - 1)) (Ioo 0 r)
    simp only [abs_neg] at h1
    rw [h1, hval_pos]
  rw [← MeasureTheory.setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ioo hint_abs_neg hint_abs_pos, hval_neg, hval_pos]
  ring

private lemma tendsto_cauchyTransform_nhdsWithin_halfplane {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) {fInf : ℂ} (hfInf : Tendsto f atTop (𝓝 fInf)) (t : ℝ) :
    Tendsto (cauchyTransform f fInf) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 ((1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t)) ∧
    Tendsto (cauchyTransform f fInf) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 (-(1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf t)) := by
  obtain ⟨M, _, hbound⟩ := hf.bounded hμ
  obtain ⟨L, hL, hloc⟩ := hf.uniform_unit_holder hμ
  obtain ⟨fInf', hfInf'_top, _, a, b, κ', _, _, _, hdecay⟩ := hf.exists_limit_at_infinity hμ
  have hfInf_eq : fInf' = fInf := tendsto_nhds_unique hfInf'_top hfInf
  subst hfInf_eq
  -- 1. Outer integral convergence on `(Ioo (t - 1) (t + 1))ᶜ` as `z → t` with `z.im ≠ 0`
  have houter : Tendsto (fun z : ℂ ↦ ∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf') / ((τ : ℂ) - z))
      (𝓝[{z : ℂ | z.im ≠ 0}] (t : ℂ))
      (𝓝 (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf') / ((τ : ℂ) - (t : ℂ)))) := by
    let g_dom : ℝ → ℝ := fun τ ↦ 2 * (‖f τ - fInf'‖ / |τ - t|)
    let R : ℝ := max (max (|a| + 1) (|b| + 1)) (2 * |t| + 2)
    have hR_pos : 0 < R := by
      have : 0 ≤ |t| := abs_nonneg t
      have : 2 * |t| + 2 ≤ R := le_max_right _ _
      linarith
    have hg_int : IntegrableOn g_dom (Ioo (t - 1) (t + 1))ᶜ := by
      have hInf_le : ‖fInf'‖ ≤ M :=
        le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp hfInf'_top)
          tendsto_const_nhds (Eventually.of_forall hbound)
      have hcont_g : ContinuousOn g_dom (Ioo (t - 1) (t + 1))ᶜ := by
        refine continuousOn_const.mul ((hf.1.sub continuous_const).norm.continuousOn.div
          (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn fun τ hτ h0 ↦ ?_)
        have h1 : τ = t := sub_eq_zero.mp (abs_eq_zero.mp h0)
        exact hτ ⟨by linarith, by linarith⟩
      have hmeas_g : AEStronglyMeasurable g_dom (volume.restrict (Ioo (t - 1) (t + 1))ᶜ) :=
        hcont_g.aestronglyMeasurable measurableSet_Ioo.compl
      have h_in_R : IntegrableOn g_dom ((Ioo (t - 1) (t + 1))ᶜ ∩ Icc (-R) R) := by
        refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 4 * M)).mono_set
          inter_subset_right).mono' (hmeas_g.mono_set inter_subset_left) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.compl.inter measurableSet_Icc)] with
          τ ⟨(hnot_oo : τ ∉ Ioo (t - 1) (t + 1)), _⟩
        have h1 : 1 ≤ |τ - t| := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot_oo
          rcases hnot_oo with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hf_norm : ‖f τ - fInf'‖ ≤ 2 * M :=
          le_trans (norm_sub_le _ _) (by linarith [hbound τ])
        dsimp [g_dom]
        rw [abs_of_nonneg (by positivity)]
        calc 2 * (‖f τ - fInf'‖ / |τ - t|)
          _ ≤ 2 * ((2 * M) / 1) := by gcongr
          _ = 4 * M := by ring
      have h_out_R : IntegrableOn g_dom ((Ioo (t - 1) (t + 1))ᶜ ∩ (Icc (-R) R)ᶜ) := by
        have hp : IntegrableOn (fun τ : ℝ ↦ (4 * κ') * τ ^ (-1 - μ)) (Ioi R) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) hR_pos).const_mul (4 * κ')
        have hn : IntegrableOn (fun τ : ℝ ↦ (4 * κ') * (-τ) ^ (-1 - μ)) (Iio (-R)) := by
          have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hemb := (Homeomorph.neg ℝ).measurableEmbedding
          have hpre : Neg.neg ⁻¹' Ioi R = Iio (-R) := by ext τ; simp [mem_Iio]
          rw [← hpre]
          exact (hmp.integrableOn_comp_preimage hemb).mpr hp
        have hunion : Iio (-R) ∪ Ioi R = (Icc (-R) R)ᶜ := by
          ext τ
          simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_Icc, not_and_or, not_le]
        have h_all : IntegrableOn (fun τ : ℝ ↦ (4 * κ') * |τ| ^ (-1 - μ)) (Icc (-R) R)ᶜ := by
          rw [← hunion]
          refine (hn.congr_fun (fun τ (hτ : τ < -R) ↦ by
              simp [abs_of_nonpos (by linarith : τ ≤ 0)]) measurableSet_Iio).union
            (hp.congr_fun (fun τ (hτ : R < τ) ↦ by
              simp [abs_of_pos (by linarith : 0 < τ)]) measurableSet_Ioi)
        refine (h_all.mono_set inter_subset_right).mono' (hmeas_g.mono_set inter_subset_left) ?_
        filter_upwards
          [ae_restrict_mem (measurableSet_Ioo.compl.inter measurableSet_Icc.compl)] with
          τ ⟨_, (hnot_R : τ ∉ Icc (-R) R)⟩
        have hgt_R : R < |τ| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot_R
          rcases hnot_R with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hnot_ab : τ ∉ Icc a b := by
          intro hmem
          have h1 : |τ| ≤ max |a| |b| := by
            rcases le_total 0 τ with hpos | hneg
            · rw [abs_of_nonneg hpos]
              exact le_trans hmem.2 (le_trans (le_abs_self b) (le_max_right _ _))
            · rw [abs_of_nonpos hneg]
              have : -τ ≤ -a := neg_le_neg hmem.1
              exact le_trans this (le_trans (neg_le_abs a) (le_max_left _ _))
          have ha1 : |a| + 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
          have hb1 : |b| + 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
          have h2 : max |a| |b| + 1 ≤ R := by
            rcases le_total |a| |b| with hle | hge
            · rw [max_eq_right hle]; exact hb1
            · rw [max_eq_left hge]; exact ha1
          linarith
        have hden : |τ| / 2 ≤ |τ - t| := by
          have h1 : |τ| - |t| ≤ |τ - t| := abs_sub_abs_le_abs_sub τ t
          have h2 : 2 * |t| + 2 ≤ R := le_max_right _ _
          linarith
        have hτ_pos : 0 < |τ| := lt_trans hR_pos hgt_R
        dsimp [g_dom]
        rw [abs_of_nonneg (by positivity)]
        calc 2 * (‖f τ - fInf'‖ / |τ - t|)
          _ ≤ 2 * ((κ' * |τ⁻¹| ^ μ) / (|τ| / 2)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) (hdecay τ hnot_ab) (by positivity) hden) (by norm_num)
          _ = (4 * κ') * |τ| ^ (-1 - μ) := by
              rw [abs_inv, Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le,
                show (-1 - μ : ℝ) = -μ + (-1 : ℝ) by ring,
                Real.rpow_add hτ_pos, Real.rpow_neg_one]
              field_simp [hτ_pos.ne']
              ring
      have hunion_R : ((Ioo (t - 1) (t + 1))ᶜ ∩ Icc (-R) R) ∪
          ((Ioo (t - 1) (t + 1))ᶜ ∩ (Icc (-R) R)ᶜ) = (Ioo (t - 1) (t + 1))ᶜ := by
        rw [← inter_union_distrib_left, union_compl_self, inter_univ]
      rw [← hunion_R]
      exact h_in_R.union h_out_R
    refine tendsto_integral_filter_of_dominated_convergence (bound := g_dom) ?_ ?_ hg_int ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z.im ≠ 0)
      exact ((hf.1.sub continuous_const).div (by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - z)
        fun τ h0 ↦ by
          have him : ((τ : ℂ) - z).im = 0 := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
          exact hz him).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (t : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with z (hz : dist z (t : ℂ) < 1 / 2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with
        τ (hτ : τ ∉ Ioo (t - 1) (t + 1))
      have h1 : 1 ≤ |τ - t| := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hτ
        rcases hτ with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hre_dist : |z.re - t| < 1 / 2 := by
        rw [dist_eq_norm] at hz
        have h1' : |z.re - t| ≤ ‖z - (t : ℂ)‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ))
        linarith
      have hden : |τ - t| / 2 ≤ ‖(τ : ℂ) - z‖ := by
        have h1' : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
        have h2' : |τ - t| - |z.re - t| ≤ |τ - z.re| := by
          simpa [sub_sub_sub_cancel_right] using abs_sub_abs_le_abs_sub (τ - t) (z.re - t)
        linarith
      rw [norm_div]
      dsimp [g_dom]
      calc ‖f τ - fInf'‖ / ‖(τ : ℂ) - z‖
        _ ≤ ‖f τ - fInf'‖ / (|τ - t| / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hden
        _ = 2 * (‖f τ - fInf'‖ / |τ - t|) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with
        τ (hτ : τ ∉ Ioo (t - 1) (t + 1))
      have hτ_ne : τ ≠ t := fun h0 ↦ hτ ⟨by linarith, by linarith⟩
      have hsub_ne : (τ : ℂ) - (t : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
      have hcont : ContinuousAt (fun z : ℂ ↦ (f τ - fInf') / ((τ : ℂ) - z)) (t : ℂ) :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) hsub_ne
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- 2. Jump kernel integral on `Ioo (t - 1) (t + 1)`
  have hjump_eval : ∀ z : ℂ, z.im ≠ 0 →
      (∫ τ in Ioo (t - 1) (t + 1), ((τ : ℂ) - z)⁻¹) =
        (((1 / 2 : ℝ) * Real.log ((t + 1 - z.re) ^ 2 + z.im ^ 2) -
          (1 / 2 : ℝ) * Real.log ((t - 1 - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) +
        Complex.I * ((Real.arctan ((t + 1 - z.re) / z.im) -
          Real.arctan ((t - 1 - z.re) / z.im) : ℝ) : ℂ) := by
    intro z hz
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t + 1)]
    have hcongr : (∫ τ in (t - 1)..(t + 1), ((τ : ℂ) - z)⁻¹) =
        ∫ τ in (t - 1)..(t + 1), (((τ - z.re : ℝ) : ℂ) - Complex.I * (z.im : ℂ))⁻¹ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      congr 1; conv_lhs => rw [← Complex.re_add_im z]
      push_cast; ring
    rw [hcongr]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun ω : ℝ ↦ ((ω : ℂ) - Complex.I * (z.im : ℂ))⁻¹) (a := t - 1) (b := t + 1) z.re
    rw [hcomp]
    have h1 : Continuous fun ω : ℝ ↦ (Real.sokhotskiRealKernel z.im ω : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hz)
    have h2 : Continuous fun ω : ℝ ↦ Complex.I * (Real.sokhotskiDeltaKernel z.im ω : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sokhotskiDeltaKernel hz))
    rw [intervalIntegral.integral_congr fun ω _ ↦
          (Complex.sokhotskiKernelSub_def z.im ω).symm.trans
            (Complex.sokhotskiKernelSub_eq_add z.im ω),
      intervalIntegral.integral_add
        (h1.intervalIntegrable (t - 1 - z.re) (t + 1 - z.re))
        (h2.intervalIntegrable (t - 1 - z.re) (t + 1 - z.re)),
      intervalIntegral.integral_ofReal, integral_sokhotskiRealKernel_eq hz,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    rcases lt_or_gt_of_ne hz with hy_neg | hy_pos
    · have hpos := neg_pos.mpr hy_neg
      congr 1
      rw [show (∫ ω in (t - 1 - z.re)..(t + 1 - z.re), Real.sokhotskiDeltaKernel z.im ω) =
          -(∫ ω in (t - 1 - z.re)..(t + 1 - z.re), Real.sokhotskiDeltaKernel (-z.im) ω) by
          simp [Real.sokhotskiDeltaKernel_neg_left],
        Real.integral_sokhotskiDeltaKernel hpos (t - 1 - z.re) (t + 1 - z.re),
        div_neg, Real.arctan_neg, div_neg, Real.arctan_neg]
      ring
    · congr 1
      exact Real.integral_sokhotskiDeltaKernel hy_pos (t - 1 - z.re) (t + 1 - z.re)
  have hjump_above : Tendsto (fun z : ℂ ↦ ∫ τ in Ioo (t - 1) (t + 1), ((τ : ℂ) - z)⁻¹)
      (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (Complex.I * Real.pi)) := by
    have hre_lim : Tendsto (fun z : ℂ ↦
        (1 / 2 : ℝ) * Real.log ((t + 1 - z.re) ^ 2 + z.im ^ 2) -
          (1 / 2 : ℝ) * Real.log ((t - 1 - z.re) ^ 2 + z.im ^ 2))
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ ↦
          (1 / 2 : ℝ) * Real.log ((t + 1 - z.re) ^ 2 + z.im ^ 2) -
            (1 / 2 : ℝ) * Real.log ((t - 1 - z.re) ^ 2 + z.im ^ 2)) (t : ℂ) := by
        refine ((continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
          (by fun_prop))).sub (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
          (by fun_prop))))
      have hval : (1 / 2 : ℝ) * Real.log ((t + 1 - ((t : ℂ)).re) ^ 2 + ((t : ℂ)).im ^ 2) -
          (1 / 2 : ℝ) * Real.log ((t - 1 - ((t : ℂ)).re) ^ 2 + ((t : ℂ)).im ^ 2) = 0 := by
        simp
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have him_tend : Tendsto (fun z : ℂ ↦ z.im) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_im.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds |>.congr
        (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
      exact hz
    have hb_atTop : Tendsto (fun z : ℂ ↦ (t + 1 - z.re) / z.im)
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) atTop := by
      have h1 : Tendsto (fun z : ℂ ↦ (1 / 2 : ℝ) * z.im⁻¹)
          (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) atTop :=
        (Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).comp him_tend
      refine tendsto_atTop_mono' _ ?_ h1
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with
        z (hz_im : 0 < z.im) (hz_ball : dist z (t : ℂ) < 1 / 2)
      have hre : |z.re - t| < 1 / 2 := by
        rw [dist_eq_norm] at hz_ball
        exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ)))
          hz_ball
      have hb_ge : 1 / 2 ≤ t + 1 - z.re := by linarith [(abs_lt.mp hre).2]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb_ge (inv_nonneg.mpr hz_im.le)
    have ha_atBot : Tendsto (fun z : ℂ ↦ (t - 1 - z.re) / z.im)
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) atBot := by
      have h1 : Tendsto (fun z : ℂ ↦ -((1 / 2 : ℝ) * z.im⁻¹))
          (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          ((Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).comp him_tend)
      refine tendsto_atBot_mono' _ ?_ h1
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with
        z (hz_im : 0 < z.im) (hz_ball : dist z (t : ℂ) < 1 / 2)
      have hre : |z.re - t| < 1 / 2 := by
        rw [dist_eq_norm] at hz_ball
        exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ)))
          hz_ball
      have ha_le : t - 1 - z.re ≤ -(1 / 2) := by linarith [(abs_lt.mp hre).1]
      rw [div_eq_mul_inv, ← neg_mul]
      exact mul_le_mul_of_nonneg_right ha_le (inv_nonneg.mpr hz_im.le)
    have hatan_b : Tendsto (fun z : ℂ ↦ Real.arctan ((t + 1 - z.re) / z.im))
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hb_atTop
    have hatan_a : Tendsto (fun z : ℂ ↦ Real.arctan ((t - 1 - z.re) / z.im))
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp ha_atBot
    have hcomb := (Complex.continuous_ofReal.tendsto 0 |>.comp hre_lim).add
      ((Complex.continuous_ofReal.tendsto Real.pi |>.comp
        (by simpa [sub_neg_eq_add, add_halves] using hatan_b.sub hatan_a)).const_mul Complex.I)
    simp only [Complex.ofReal_zero, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
    exact (hjump_eval z hz.ne').symm
  have hjump_below : Tendsto (fun z : ℂ ↦ ∫ τ in Ioo (t - 1) (t + 1), ((τ : ℂ) - z)⁻¹)
      (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (-(Complex.I * Real.pi))) := by
    have hre_lim : Tendsto (fun z : ℂ ↦
        (1 / 2 : ℝ) * Real.log ((t + 1 - z.re) ^ 2 + z.im ^ 2) -
          (1 / 2 : ℝ) * Real.log ((t - 1 - z.re) ^ 2 + z.im ^ 2))
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ ↦
          (1 / 2 : ℝ) * Real.log ((t + 1 - z.re) ^ 2 + z.im ^ 2) -
            (1 / 2 : ℝ) * Real.log ((t - 1 - z.re) ^ 2 + z.im ^ 2)) (t : ℂ) := by
        refine ((continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
          (by fun_prop))).sub (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
          (by fun_prop))))
      have hval : (1 / 2 : ℝ) * Real.log ((t + 1 - ((t : ℂ)).re) ^ 2 + ((t : ℂ)).im ^ 2) -
          (1 / 2 : ℝ) * Real.log ((t - 1 - ((t : ℂ)).re) ^ 2 + ((t : ℂ)).im ^ 2) = 0 := by
        simp
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have him_tend : Tendsto (fun z : ℂ ↦ -z.im) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(by simpa using (((Complex.continuous_im.tendsto (t : ℂ)).neg).mono_left
        nhdsWithin_le_nhds)), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
      exact neg_pos.mpr hz
    have hb_atBot : Tendsto (fun z : ℂ ↦ (t + 1 - z.re) / z.im)
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) atBot := by
      have h1 : Tendsto (fun z : ℂ ↦ -((1 / 2 : ℝ) * (-z.im)⁻¹))
          (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          ((Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).comp him_tend)
      refine tendsto_atBot_mono' _ ?_ h1
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with
        z (hz_im : z.im < 0) (hz_ball : dist z (t : ℂ) < 1 / 2)
      have hre : |z.re - t| < 1 / 2 := by
        rw [dist_eq_norm] at hz_ball
        exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ)))
          hz_ball
      have hb_ge : 1 / 2 ≤ t + 1 - z.re := by linarith [(abs_lt.mp hre).2]
      have hinv : z.im⁻¹ = -((-z.im)⁻¹) := by rw [inv_neg, neg_neg]
      rw [div_eq_mul_inv, hinv, mul_neg, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right hb_ge (inv_nonneg.mpr (by linarith))
    have ha_atTop : Tendsto (fun z : ℂ ↦ (t - 1 - z.re) / z.im)
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) atTop := by
      have h1 : Tendsto (fun z : ℂ ↦ (1 / 2 : ℝ) * (-z.im)⁻¹)
          (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) atTop :=
        (Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).comp him_tend
      refine tendsto_atTop_mono' _ ?_ h1
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with
        z (hz_im : z.im < 0) (hz_ball : dist z (t : ℂ) < 1 / 2)
      have hre : |z.re - t| < 1 / 2 := by
        rw [dist_eq_norm] at hz_ball
        exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ)))
          hz_ball
      have ha_le : t - 1 - z.re ≤ -(1 / 2) := by linarith [(abs_lt.mp hre).1]
      have hinv : z.im⁻¹ = -((-z.im)⁻¹) := by rw [inv_neg, neg_neg]
      rw [show (t - 1 - z.re) / z.im = (t - 1 - z.re) * z.im⁻¹ from rfl, hinv, mul_neg]
      have hnonneg : 1 * 2⁻¹ ≤ -(t - 1 - z.re) := by linarith
      calc (1 * 2⁻¹ : ℝ) * (-z.im)⁻¹
        _ ≤ -(t - 1 - z.re) * (-z.im)⁻¹ :=
            mul_le_mul_of_nonneg_right hnonneg (inv_nonneg.mpr (by linarith))
        _ = -((t - 1 - z.re) * (-z.im)⁻¹) := by ring
    have hatan_b : Tendsto (fun z : ℂ ↦ Real.arctan ((t + 1 - z.re) / z.im))
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hb_atBot
    have hatan_a : Tendsto (fun z : ℂ ↦ Real.arctan ((t - 1 - z.re) / z.im))
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ha_atTop
    have hsub_lim : Tendsto (fun z : ℂ ↦
        Real.arctan ((t + 1 - z.re) / z.im) - Real.arctan ((t - 1 - z.re) / z.im))
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (-Real.pi)) := by
      convert hatan_b.sub hatan_a using 2; ring
    have hcomb := (Complex.continuous_ofReal.tendsto 0 |>.comp hre_lim).add
      ((Complex.continuous_ofReal.tendsto (-Real.pi) |>.comp hsub_lim).const_mul Complex.I)
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, mul_neg] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
    exact (hjump_eval z hz.ne).symm
  -- 3. Inner Holder difference integral on `Ioo (t - 1) (t + 1)`
  have hloc2 : ∀ x τ : ℝ, τ ∈ Ioo (x - 2) (x + 2) → ‖f τ - f x‖ ≤ (2 * L) * |τ - x| ^ μ := by
    intro x τ hτ
    let m : ℝ := (τ + x) / 2
    have hm1 : τ ∈ Ioo (m - 1) (m + 1) := by
      dsimp [m]; exact ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
    have hm2 : m ∈ Ioo (x - 1) (x + 1) := by
      dsimp [m]; exact ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
    have hd1 : |τ - m| ≤ |τ - x| := by
      have hm_sub : τ - m = (τ - x) / 2 := by dsimp [m]; ring
      rw [hm_sub, abs_div, abs_two]; exact half_le_self (abs_nonneg _)
    have hd2 : |m - x| ≤ |τ - x| := by
      have hm_sub : m - x = (τ - x) / 2 := by dsimp [m]; ring
      rw [hm_sub, abs_div, abs_two]; exact half_le_self (abs_nonneg _)
    calc ‖f τ - f x‖
      _ ≤ ‖f τ - f m‖ + ‖f m - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * |τ - m| ^ μ + L * |m - x| ^ μ := add_le_add (hloc m τ hm1) (hloc x m hm2)
      _ ≤ L * |τ - x| ^ μ + L * |τ - x| ^ μ := by gcongr
      _ = (2 * L) * |τ - x| ^ μ := by ring
  have hint_holder_x : ∀ x : ℝ, IntegrableOn (fun τ : ℝ ↦ (2 * L) * |τ - x| ^ (μ - 1))
      (Ioo (x - 2) (x + 2)) := by
    intro x
    have hint0 : IntegrableOn (fun ω : ℝ ↦ (2 * L) * |ω| ^ (μ - 1)) (Ioo (-2) 2) := by
      have hp : IntegrableOn (fun ω : ℝ ↦ (2 * L) * |ω| ^ (μ - 1)) (Ioo 0 2) :=
        (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ - 1)).1.mono_set
          Ioo_subset_Ioc_self).congr_fun
          (fun ω (hω : ω ∈ Ioo 0 2) ↦ by rw [abs_of_pos hω.1]) measurableSet_Ioo).const_mul (2 * L)
      have hn : IntegrableOn (fun ω : ℝ ↦ (2 * L) * |ω| ^ (μ - 1)) (Ioo (-2) 0) := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hemb := (Homeomorph.neg ℝ).measurableEmbedding
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 2 = Ioo (-2 : ℝ) 0 := by
          ext ω; simp only [mem_preimage, mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← hpre]
        convert (hmp.integrableOn_comp_preimage hemb).mpr hp using 2
        simp [abs_neg]
      have hdiff_eq : (Ioo (-2) 2 \ {0} : Set ℝ) = Ioo (-2) 0 ∪ Ioo 0 2 := by
        ext ω
        simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨hgt, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
          · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩
      have hae : (Ioo (-2) 0 ∪ Ioo 0 2 : Set ℝ) =ᵐ[volume] Ioo (-2) 2 := by
        rw [← hdiff_eq]
        exact sdiff_ae_eq_self.mpr
          (measure_mono_null inter_subset_right (measure_singleton (0 : ℝ)))
      rw [IntegrableOn, ← Measure.restrict_congr_set hae]
      exact hn.union hp
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (-x)
    have hemb := (Homeomorph.addRight (-x)).measurableEmbedding
    have hpre : (fun τ : ℝ ↦ τ + -x) ⁻¹' Ioo (-2) 2 = Ioo (x - 2) (x + 2) := by
      ext τ; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    convert (hmp.integrableOn_comp_preimage hemb).mpr hint0 using 2
    simp [sub_eq_add_neg]
  have hinner_loc : Tendsto
      (fun z : ℂ ↦ ∫ τ in Ioo (t - 1) (t + 1), (f τ - f z.re) / ((τ : ℂ) - z))
      (𝓝[{z : ℂ | z.im ≠ 0}] (t : ℂ))
      (𝓝 (∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont0 : ContinuousAt (fun δ : ℝ ↦ (4 * L / μ) * (2 * δ) ^ μ) 0 :=
      continuousAt_const.mul ((Real.continuous_rpow_const hμ.le).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt)
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 3) (by positivity)
    let δ : ℝ := min (δ₀ / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_lt_quarter : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_small : (4 * L / μ) * (2 * δ) ^ μ < ε / 3 := by
      have h1 := hball₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      rw [Real.dist_eq, mul_zero, Real.zero_rpow hμ.ne', mul_zero, sub_zero,
        abs_of_nonneg (by positivity)] at h1
      exact h1
    let S_out : Set ℝ := Ioo (t - 1) (t + 1) \ Ioo (t - δ) (t + δ)
    have hS_out_meas : MeasurableSet S_out := measurableSet_Ioo.diff measurableSet_Ioo
    have hS_out_lim : Tendsto
        (fun z : ℂ ↦ ∫ τ in S_out, (f τ - f z.re) / ((τ : ℂ) - z))
        (𝓝[{z : ℂ | z.im ≠ 0}] (t : ℂ))
        (𝓝 (∫ τ in S_out, (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ : ℝ ↦ (2 * M) / (δ / 2)) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z.im ≠ 0)
        exact ((hf.1.sub continuous_const).div (by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - z)
          fun τ h0 ↦ by
            have him : ((τ : ℂ) - z).im = 0 := congrArg Complex.im h0
            simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
            exact hz him).aestronglyMeasurable
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) (by linarith : 0 < δ / 2))]
          with z (hz : dist z (t : ℂ) < δ / 2)
        filter_upwards [ae_restrict_mem hS_out_meas] with τ (hτ : τ ∈ S_out)
        have hre : |z.re - t| < δ / 2 := by
          rw [dist_eq_norm] at hz
          exact lt_of_le_of_lt
            (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ))) hz
        have hτ_ge : δ ≤ |τ - t| := by
          have hnot : τ ∉ Ioo (t - δ) (t + δ) := hτ.2
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hden : δ / 2 ≤ ‖(τ : ℂ) - z‖ := by
          have h1 : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
          have h2 : |τ - t| - |z.re - t| ≤ |τ - z.re| := by
            simpa [sub_sub_sub_cancel_right] using abs_sub_abs_le_abs_sub (τ - t) (z.re - t)
          linarith
        rw [norm_div]
        exact div_le_div₀ (by positivity)
          (le_trans (norm_sub_le _ _) (by linarith [hbound τ, hbound z.re]))
          (by positivity) hden
      · exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (2 * M) / (δ / 2))).mono_set
          (sdiff_subset.trans Ioo_subset_Icc_self)
      · filter_upwards [ae_restrict_mem hS_out_meas] with τ (hτ : τ ∈ S_out)
        have hτ_ne : τ ≠ t := by
          intro h0; exact hτ.2 ⟨by linarith, by linarith⟩
        have hsub_ne : (τ : ℂ) - (t : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ_ne)
        have hcont : ContinuousAt (fun z : ℂ ↦ (f τ - f z.re) / ((τ : ℂ) - z)) (t : ℂ) :=
          (continuousAt_const.sub (hf.1.continuousAt.comp Complex.continuous_re.continuousAt)).div
            (continuousAt_const.sub continuousAt_id) hsub_ne
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hS_out_lim (ε / 3) (by positivity)
    refine ⟨min (δ / 2) δ₁, lt_min (by positivity) hδ₁_pos, fun z hz_im hz_dist ↦ ?_⟩
    have hz_δ2 : dist z (t : ℂ) < δ / 2 := lt_of_lt_of_le hz_dist (min_le_left _ _)
    have hz_δ1 : dist z (t : ℂ) < δ₁ := lt_of_lt_of_le hz_dist (min_le_right _ _)
    have hre : |z.re - t| < δ / 2 := by
      rw [dist_eq_norm] at hz_δ2
      exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (t : ℂ)))
        hz_δ2
    have hsub_in : Ioo (t - δ) (t + δ) ⊆ Ioo (t - 1) (t + 1) := by
      intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hunion_in : Ioo (t - δ) (t + δ) ∪ S_out = Ioo (t - 1) (t + 1) :=
      union_sdiff_cancel hsub_in
    have hdisj_in : Disjoint (Ioo (t - δ) (t + δ)) S_out := disjoint_sdiff_self_right
    have hint_z : IntegrableOn (fun τ : ℝ ↦ (f τ - f z.re) / ((τ : ℂ) - z))
        (Ioo (t - 1) (t + 1)) := by
      have hmeas_z : AEStronglyMeasurable (fun τ : ℝ ↦ (f τ - f z.re) / ((τ : ℂ) - z))
          (volume.restrict (Ioo (t - 1) (t + 1))) :=
        ((hf.1.sub continuous_const).div (by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - z)
          fun τ h0 ↦ by
            have him : ((τ : ℂ) - z).im = 0 := congrArg Complex.im h0
            simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
            exact hz_im him).aestronglyMeasurable.restrict
      refine (hint_holder_x z.re |>.mono_set (fun τ (hτ : τ ∈ Ioo (t - 1) (t + 1)) ↦
        ⟨by linarith [hτ.1, (abs_lt.mp hre).2, hδ_lt_quarter],
         by linarith [hτ.2, (abs_lt.mp hre).1, hδ_lt_quarter]⟩)).mono' hmeas_z ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z.re))] with
        τ (hτ : τ ∈ Ioo (t - 1) (t + 1)) (hτ_ne : τ ≠ z.re)
      have hmem2 : τ ∈ Ioo (z.re - 2) (z.re + 2) :=
        ⟨by linarith [hτ.1, (abs_lt.mp hre).2, hδ_lt_quarter],
         by linarith [hτ.2, (abs_lt.mp hre).1, hδ_lt_quarter]⟩
      have hden : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
      rw [norm_div]
      calc ‖f τ - f z.re‖ / ‖(τ : ℂ) - z‖
        _ ≤ ((2 * L) * |τ - z.re| ^ μ) / |τ - z.re| :=
            div_le_div₀ (by positivity) (hloc2 z.re τ hmem2)
              (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden
        _ = (2 * L) * |τ - z.re| ^ (μ - 1) := by
            conv_lhs => rw [show μ = (μ - 1) + 1 by ring]
            rw [Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)), Real.rpow_one,
              ← mul_assoc, mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)).ne']
    have hint_t : IntegrableOn (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
        (Ioo (t - 1) (t + 1)) := by
      have hcont_on_t : ContinuousOn (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
          (Ioo (t - 1) (t + 1) \ {t}) := by
        refine (hf.1.sub continuous_const).continuousOn.div
          (Complex.continuous_ofReal.sub continuous_const).continuousOn fun τ hτ h0 ↦ ?_
        exact hτ.2 (Complex.ofReal_injective (sub_eq_zero.mp h0))
      have hmeas_t : AEStronglyMeasurable (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
          (volume.restrict (Ioo (t - 1) (t + 1))) := by
        have hm : AEStronglyMeasurable (fun τ : ℝ ↦ (f τ - f t) / ((τ : ℂ) - (t : ℂ)))
            (volume.restrict (Ioo (t - 1) (t + 1) \ {t})) :=
          hcont_on_t.aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton t))
        have hae : (Ioo (t - 1) (t + 1) \ {t} : Set ℝ) =ᵐ[volume] Ioo (t - 1) (t + 1) :=
          sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton t))
        rwa [Measure.restrict_congr_set hae] at hm
      refine (hint_holder_x t |>.mono_set (fun τ (hτ : τ ∈ Ioo (t - 1) (t + 1)) ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).mono' hmeas_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with
        τ (hτ : τ ∈ Ioo (t - 1) (t + 1)) (hτ_ne : τ ≠ t)
      have hden : |τ - t| ≤ ‖(τ : ℂ) - (t : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div]
      calc ‖f τ - f t‖ / ‖(τ : ℂ) - (t : ℂ)‖
        _ ≤ ((2 * L) * |τ - t| ^ μ) / |τ - t| :=
            div_le_div₀ (by positivity)
              (hloc2 t τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
              (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden
        _ = (2 * L) * |τ - t| ^ (μ - 1) := by
            conv_lhs => rw [show μ = (μ - 1) + 1 by ring]
            rw [Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)), Real.rpow_one,
              ← mul_assoc, mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)).ne']
    have hb_in_z : ‖∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)‖ < ε / 3 := by
      have hsub_2δ : Ioo (t - δ) (t + δ) ⊆ Ioo (z.re - 2 * δ) (z.re + 2 * δ) := by
        intro τ hτ
        exact ⟨by linarith [hτ.1, (abs_lt.mp hre).2], by linarith [hτ.2, (abs_lt.mp hre).1]⟩
      have hsub_2 : Ioo (z.re - 2 * δ) (z.re + 2 * δ) ⊆ Ioo (z.re - 2) (z.re + 2) := by
        intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      calc ‖∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)‖
        _ ≤ ∫ τ in Ioo (t - δ) (t + δ), (2 * L) * |τ - z.re| ^ (μ - 1) := by
            refine norm_integral_le_of_norm_le
              ((hint_holder_x z.re).mono_set (hsub_2δ.trans hsub_2)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z.re))] with
              τ hτ (hτ_ne : τ ≠ z.re)
            have hmem1 : τ ∈ Ioo (z.re - 1) (z.re + 1) :=
              ⟨by linarith [hτ.1, (abs_lt.mp hre).2], by linarith [hτ.2, (abs_lt.mp hre).1]⟩
            have hden : |τ - z.re| ≤ ‖(τ : ℂ) - z‖ := by
              simpa [Complex.sub_re] using Complex.abs_re_le_norm ((τ : ℂ) - z)
            rw [norm_div]
            calc ‖f τ - f z.re‖ / ‖(τ : ℂ) - z‖
              _ ≤ ((2 * L) * |τ - z.re| ^ μ) / |τ - z.re| :=
                  div_le_div₀ (by positivity)
                    (hloc2 z.re τ ⟨by linarith [hmem1.1], by linarith [hmem1.2]⟩)
                    (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden
              _ = (2 * L) * |τ - z.re| ^ (μ - 1) := by
                  conv_lhs => rw [show μ = (μ - 1) + 1 by ring]
                  rw [Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)), Real.rpow_one,
                    ← mul_assoc, mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)).ne']
        _ ≤ ∫ τ in Ioo (z.re - 2 * δ) (z.re + 2 * δ), (2 * L) * |τ - z.re| ^ (μ - 1) :=
            setIntegral_mono_set ((hint_holder_x z.re).mono_set hsub_2)
              (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub_2δ)
        _ = (4 * L / μ) * (2 * δ) ^ μ := by
            have hmp := measurePreserving_add_right (volume : Measure ℝ) (-z.re)
            have hemb := (Homeomorph.addRight (-z.re)).measurableEmbedding
            have hpre : (fun τ : ℝ ↦ τ + -z.re) ⁻¹' Ioo (-(2 * δ)) (2 * δ) =
                Ioo (z.re - 2 * δ) (z.re + 2 * δ) := by
              ext τ; simp only [mem_preimage, mem_Ioo]
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
            rw [← hpre]
            convert (hmp.setIntegral_preimage_emb hemb (fun ω : ℝ ↦ (2 * L) * |ω| ^ (μ - 1))
              (Ioo (-(2 * δ)) (2 * δ))).trans
              (integral_Ioo_abs_rpow (by positivity) hμ (by positivity)) using 2
            ring
        _ < ε / 3 := hδ_small
    have hb_in_t : ‖∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))‖ < ε / 3 := by
      have hsub_2δ : Ioo (t - δ) (t + δ) ⊆ Ioo (t - 2 * δ) (t + 2 * δ) := by
        intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hsub_2 : Ioo (t - 2 * δ) (t + 2 * δ) ⊆ Ioo (t - 2) (t + 2) := by
        intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      calc ‖∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))‖
        _ ≤ ∫ τ in Ioo (t - δ) (t + δ), (2 * L) * |τ - t| ^ (μ - 1) := by
            refine norm_integral_le_of_norm_le
              ((hint_holder_x t).mono_set (hsub_2δ.trans hsub_2)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with
              τ hτ (hτ_ne : τ ≠ t)
            have hmem1 : τ ∈ Ioo (t - 1) (t + 1) :=
              ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
            have hden : |τ - t| ≤ ‖(τ : ℂ) - (t : ℂ)‖ := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [norm_div]
            calc ‖f τ - f t‖ / ‖(τ : ℂ) - (t : ℂ)‖
              _ ≤ ((2 * L) * |τ - t| ^ μ) / |τ - t| :=
                  div_le_div₀ (by positivity)
                    (hloc2 t τ ⟨by linarith [hmem1.1], by linarith [hmem1.2]⟩)
                    (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)) hden
              _ = (2 * L) * |τ - t| ^ (μ - 1) := by
                  conv_lhs => rw [show μ = (μ - 1) + 1 by ring]
                  rw [Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)), Real.rpow_one,
                    ← mul_assoc, mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr hτ_ne)).ne']
        _ ≤ ∫ τ in Ioo (t - 2 * δ) (t + 2 * δ), (2 * L) * |τ - t| ^ (μ - 1) :=
            setIntegral_mono_set ((hint_holder_x t).mono_set hsub_2)
              (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub_2δ)
        _ = (4 * L / μ) * (2 * δ) ^ μ := by
            have hmp := measurePreserving_add_right (volume : Measure ℝ) (-t)
            have hemb := (Homeomorph.addRight (-t)).measurableEmbedding
            have hpre : (fun τ : ℝ ↦ τ + -t) ⁻¹' Ioo (-(2 * δ)) (2 * δ) =
                Ioo (t - 2 * δ) (t + 2 * δ) := by
              ext τ; simp only [mem_preimage, mem_Ioo]
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
            rw [← hpre]
            convert (hmp.setIntegral_preimage_emb hemb (fun ω : ℝ ↦ (2 * L) * |ω| ^ (μ - 1))
              (Ioo (-(2 * δ)) (2 * δ))).trans
              (integral_Ioo_abs_rpow (by positivity) hμ (by positivity)) using 2
            ring
        _ < ε / 3 := hδ_small
    have hb_out := hball₁ hz_im hz_δ1
    rw [dist_eq_norm] at hb_out ⊢
    rw [← hunion_in,
      setIntegral_union hdisj_in hS_out_meas
        (hint_z.mono_set hsub_in) (hint_z.mono_set sdiff_subset),
      setIntegral_union hdisj_in hS_out_meas
        (hint_t.mono_set hsub_in) (hint_t.mono_set sdiff_subset)]
    have hdiff_split :
        ((∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)) +
          (∫ τ in S_out, (f τ - f z.re) / ((τ : ℂ) - z))) -
        ((∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
          (∫ τ in S_out, (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) =
        (∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)) -
        (∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
        ((∫ τ in S_out, (f τ - f z.re) / ((τ : ℂ) - z)) -
          (∫ τ in S_out, (f τ - f t) / ((τ : ℂ) - (t : ℂ)))) := by ring
    rw [hdiff_split]
    calc ‖(∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)) -
          (∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
          ((∫ τ in S_out, (f τ - f z.re) / ((τ : ℂ) - z)) -
            (∫ τ in S_out, (f τ - f t) / ((τ : ℂ) - (t : ℂ))))‖
      _ ≤ ‖∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)‖ +
          ‖∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))‖ +
          ‖(∫ τ in S_out, (f τ - f z.re) / ((τ : ℂ) - z)) -
            (∫ τ in S_out, (f τ - f t) / ((τ : ℂ) - (t : ℂ)))‖ := by
          linarith [norm_add_le
            ((∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z)) -
              (∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ))))
            ((∫ τ in S_out, (f τ - f z.re) / ((τ : ℂ) - z)) -
              (∫ τ in S_out, (f τ - f t) / ((τ : ℂ) - (t : ℂ)))),
            norm_sub_le
              (∫ τ in Ioo (t - δ) (t + δ), (f τ - f z.re) / ((τ : ℂ) - z))
              (∫ τ in Ioo (t - δ) (t + δ), (f τ - f t) / ((τ : ℂ) - (t : ℂ)))]
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hb_in_z hb_in_t) hb_out
      _ = ε := by ring
  -- 4. Combine inner, jump, and outer pieces for upper and lower half-planes
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf_re_lim : Tendsto (fun z : ℂ ↦ f z.re - fInf') (𝓝 (t : ℂ)) (𝓝 (f t - fInf')) :=
    ((hf.1.continuousAt.comp Complex.continuous_re.continuousAt).sub continuousAt_const).tendsto
  have hsub_pos : ({z : ℂ | 0 < z.im} : Set ℂ) ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz ↦ hz.ne'
  have hsub_neg : ({z : ℂ | z.im < 0} : Set ℂ) ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz ↦ hz.ne
  refine ⟨?_, ?_⟩
  · have hcomb := ((tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul
      (((hinner_loc.mono_left (nhdsWithin_mono _ hsub_pos)).add
        ((hf_re_lim.mono_left nhdsWithin_le_nhds).mul hjump_above)).add
        (houter.mono_left (nhdsWithin_mono _ hsub_pos)))).add
      (tendsto_const_nhds (x := (1 / 2 : ℂ) * fInf'))
    have htarget : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
          (f t - fInf') * (Complex.I * Real.pi)) +
          (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf') / ((τ : ℂ) - (t : ℂ)))) +
        (1 / 2 : ℂ) * fInf' =
        (1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf' t := by
      rw [cauchyPrincipalValue_def]
      have hsplit : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((f t - fInf') * (Complex.I * Real.pi)) +
          (1 / 2 : ℂ) * fInf' = (1 / 2 : ℂ) * f t := by
        field_simp [hpi, Complex.I_ne_zero]; ring
      linear_combination hsplit
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
    rw [cauchyTransform_def]
    rw [ite_eq_left hz, ← integral_add_compl measurableSet_Ioo
      (integrable_sub_limit_div_sub' hμ hf hfInf'_top hz.ne')]
    congr 3
    have hint_k : IntegrableOn (fun τ : ℝ ↦ (f z.re - fInf') * ((τ : ℂ) - z)⁻¹)
        (Ioo (t - 1) (t + 1)) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := f z.re - fInf')).mul_continuousOn
        ((by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - z).continuousOn.inv₀ fun τ _ h0 ↦ by
          have him : ((τ : ℂ) - z).im = 0 := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
          exact hz.ne' him) isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_d : IntegrableOn (fun τ : ℝ ↦ (f τ - f z.re) / ((τ : ℂ) - z))
        (Ioo (t - 1) (t + 1)) := by
      refine ((integrable_sub_limit_div_sub' hμ hf hfInf'_top hz.ne').integrableOn.sub hint_k)
        |>.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]; simp only [div_eq_mul_inv, sub_eq_add_neg]; ring
    rw [← integral_const_mul, ← integral_add hint_d hint_k]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [div_eq_mul_inv]; ring
  · have hcomb := ((tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul
      (((hinner_loc.mono_left (nhdsWithin_mono _ hsub_neg)).add
        ((hf_re_lim.mono_left nhdsWithin_le_nhds).mul hjump_below)).add
        (houter.mono_left (nhdsWithin_mono _ hsub_neg)))).add
      (tendsto_const_nhds (x := -(1 / 2 : ℂ) * fInf'))
    have htarget : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((∫ τ in Ioo (t - 1) (t + 1), (f τ - f t) / ((τ : ℂ) - (t : ℂ))) +
          (f t - fInf') * -(Complex.I * Real.pi)) +
          (∫ τ in (Ioo (t - 1) (t + 1))ᶜ, (f τ - fInf') / ((τ : ℂ) - (t : ℂ)))) +
        -(1 / 2 : ℂ) * fInf' =
        -(1 / 2 : ℂ) * f t + (2 * Real.pi * Complex.I)⁻¹ * cauchyPrincipalValue f fInf' t := by
      rw [cauchyPrincipalValue_def]
      have hsplit : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((f t - fInf') * -(Complex.I * Real.pi)) +
          -(1 / 2 : ℂ) * fInf' = -(1 / 2 : ℂ) * f t := by
        field_simp [hpi, Complex.I_ne_zero]; ring
      linear_combination hsplit
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
    have hnot : ¬ (0 < z.im) := not_lt.mpr hz.le
    rw [cauchyTransform_def]
    rw [ite_eq_right hnot, ite_eq_left hz, ← integral_add_compl measurableSet_Ioo
      (integrable_sub_limit_div_sub' hμ hf hfInf'_top hz.ne)]
    congr 3
    have hint_k : IntegrableOn (fun τ : ℝ ↦ (f z.re - fInf') * ((τ : ℂ) - z)⁻¹)
        (Ioo (t - 1) (t + 1)) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := f z.re - fInf')).mul_continuousOn
        ((by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - z).continuousOn.inv₀ fun τ _ h0 ↦ by
          have him : ((τ : ℂ) - z).im = 0 := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
          exact hz.ne him) isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_d : IntegrableOn (fun τ : ℝ ↦ (f τ - f z.re) / ((τ : ℂ) - z))
        (Ioo (t - 1) (t + 1)) := by
      refine ((integrable_sub_limit_div_sub' hμ hf hfInf'_top hz.ne).integrableOn.sub hint_k)
        |>.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]; simp only [div_eq_mul_inv, sub_eq_add_neg]; ring
    rw [← integral_const_mul, ← integral_add hint_d hint_k]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [div_eq_mul_inv]; ring

/-- Boundary convergence $\exp(F(z)) \to \Psi_{0,+}(t)$ as $z \to t$ with
$\mathrm{Im}(z) > 0$. -/
theorem tendsto_canonicalBvpSolution_above {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (t : ℝ) :
    Tendsto (canonicalBvpSolution rPos rNeg mu1 mu2) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (canonicalBvpSolutionPos rPos rNeg mu1 mu2 t)) :=
  (Complex.continuous_exp.tendsto _).comp
    (tendsto_cauchyTransform_nhdsWithin_halfplane zero_lt_one
      (continuousLogGTilde_isBreveHolder hrec) (tendsto_continuousLogGTilde_atTop hrec) t).1

/-- Boundary convergence $\exp(F(z)) \to \Psi_{0,-}(t)$ as $z \to t$ with
$\mathrm{Im}(z) < 0$. -/
theorem tendsto_canonicalBvpSolution_below {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (t : ℝ) :
    Tendsto (canonicalBvpSolution rPos rNeg mu1 mu2) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 (canonicalBvpSolutionNeg rPos rNeg mu1 mu2 t)) :=
  (Complex.continuous_exp.tendsto _).comp
    (tendsto_cauchyTransform_nhdsWithin_halfplane zero_lt_one
      (continuousLogGTilde_isBreveHolder hrec) (tendsto_continuousLogGTilde_atTop hrec) t).2

end CanonicalBvpSolution

/-! ### 2. Uniqueness of Sublinear BVP Solutions (Proposition `prop:bvp_sol`) -/

section ContinuousBVPUniqueness

/-- Continuity of the boundary trace $g : \mathbb{R} \to \mathbb{C}$ of a function
$\Psi : \mathbb{C} \to \mathbb{C}$ converging to $g(t)$ from the upper half-plane at every
$t \in \mathbb{R}$. -/
theorem continuous_of_tendsto_nhdsWithin_im_pos {Ψ : ℂ → ℂ} {g : ℝ → ℂ}
    (htend : ∀ t : ℝ, Tendsto Ψ (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (g t))) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ, hball₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp (htend t₀) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hrem : 0 < δ - dist s t₀ := sub_pos.mpr hs
  obtain ⟨δ', hδ', hballs⟩ := Metric.tendsto_nhdsWithin_nhds.mp (htend s) (ε / 2) (by positivity)
  let η : ℝ := min (δ - dist s t₀) δ' / 2
  have hη : 0 < η := by
    have : 0 < min (δ - dist s t₀) δ' := lt_min hrem hδ'
    dsimp [η]; linarith
  let w : ℂ := (s : ℂ) + Complex.I * (η : ℂ)
  have hw_im : 0 < w.im := by simp [w, hη]
  have hw_dist_s : dist w (s : ℂ) < δ' := by
    rw [dist_eq_norm]
    have hsub : w - (s : ℂ) = Complex.I * (η : ℂ) := by dsimp [w]; ring
    rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    have h1 : min (δ - dist s t₀) δ' ≤ δ' := min_le_right _ _
    dsimp [η]; linarith
  have hw_dist_t₀ : dist w (t₀ : ℂ) < δ := by
    calc dist w (t₀ : ℂ)
      _ ≤ dist w (s : ℂ) + dist (s : ℂ) (t₀ : ℂ) := dist_triangle _ _ _
      _ = ‖w - (s : ℂ)‖ + dist s t₀ := by
          rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, Real.dist_eq]
      _ = η + dist s t₀ := by
          have hsub : w - (s : ℂ) = Complex.I * (η : ℂ) := by dsimp [w]; ring
          rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      _ < δ := by
          have h1 : min (δ - dist s t₀) δ' ≤ δ - dist s t₀ := min_le_left _ _
          dsimp [η]; linarith
  have h1 := hballs hw_im hw_dist_s
  have h2 := hball₀ hw_im hw_dist_t₀
  calc dist (g s) (g t₀)
    _ ≤ dist (g s) (Ψ w) + dist (Ψ w) (g t₀) := dist_triangle _ _ _
    _ = dist (Ψ w) (g s) + dist (Ψ w) (g t₀) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Continuity of the canonical upper boundary trace $\Psi_{0,+}$ on $\mathbb{R}$. -/
theorem continuous_canonicalBvpSolutionPos {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Continuous (canonicalBvpSolutionPos rPos rNeg mu1 mu2) :=
  continuous_of_tendsto_nhdsWithin_im_pos (tendsto_canonicalBvpSolution_above hrec)

/-- Liouville's theorem for sublinear entire functions: any entire function $R : \mathbb{C} \to
\mathbb{C}$ satisfying $\|R(z)\| / \|z\| \to 0$ as $\|z\| \to \infty$ is constant. -/
private lemma differentiable_of_sublinear_entire {R : ℂ → ℂ} (hR : Differentiable ℂ R)
    (hsub : Tendsto (fun z : ℂ ↦ ‖R z‖ / ‖z‖)
      (comap (fun z : ℂ ↦ ‖z‖) atTop) (𝓝 0)) :
    ∀ z : ℂ, R z = R 0 := by
  let Q : ℂ → ℂ := fun z ↦ if z = 0 then deriv R 0 else (R z - R 0) / z
  have hQ_diff_compl : DifferentiableOn ℂ Q ({0}ᶜ) := by
    intro z (hz : z ≠ 0)
    have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ (R w - R 0) / w) z :=
      ((hR z).sub (differentiableAt_const _)).div differentiableAt_id hz
    refine hdiff_at.differentiableWithinAt.congr_of_eventuallyEq ?_ (by simp [Q, hz])
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz)] with w (hw : w ≠ 0)
    simp [Q, hw]
  have hQ_cont0 : ContinuousAt Q 0 := by
    rw [continuousAt_iff_punctured_nhds, show Q 0 = deriv R 0 by simp [Q]]
    have hslope : Tendsto (slope R 0) (𝓝[≠] 0) (𝓝 (deriv R 0)) :=
      hasDerivAt_iff_tendsto_slope.mp (hR 0).hasDerivAt
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    simp [Q, hz, slope_def_field]
  have hQ_diff : Differentiable ℂ Q := by
    rw [← differentiableOn_univ]
    have hiff := Complex.differentiableOn_compl_singleton_and_continuousAt_iff (E := ℂ)
      (f := Q) (c := (0 : ℂ)) (s := univ) univ_mem
    have huniv : (univ \ {(0 : ℂ)} : Set ℂ) = {(0 : ℂ)}ᶜ := by ext x; simp
    rw [huniv] at hiff
    exact hiff.mp ⟨hQ_diff_compl, hQ_cont0⟩
  have hQ_lim0 : Tendsto Q (comap (fun z : ℂ ↦ ‖z‖) atTop) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : ℂ ↦ ‖R z‖ / ‖z‖ + ‖R 0‖ / ‖z‖) ?_ ?_
    · filter_upwards
        [eventually_comap.mpr ((eventually_ge_atTop (1 : ℝ)).mono fun b hb _ h ↦ h ▸ hb)] with
        z (hz1 : 1 ≤ ‖z‖)
      have hzne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz1)
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      simp only [Q, ite_eq_right hzne, norm_div]
      calc ‖R z - R 0‖ / ‖z‖
        _ ≤ (‖R z‖ + ‖R 0‖) / ‖z‖ := div_le_div_of_nonneg_right (norm_sub_le _ _) hz_pos.le
        _ = ‖R z‖ / ‖z‖ + ‖R 0‖ / ‖z‖ := add_div _ _ _
    · have h0 : Tendsto (fun z : ℂ ↦ ‖R 0‖ / ‖z‖) (comap (fun z : ℂ ↦ ‖z‖) atTop) (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap
      simpa using hsub.add h0
  have hQ_lt1 : ∀ᶠ z : ℂ in comap (fun z : ℂ ↦ ‖z‖) atTop, dist (Q z) 0 < 1 :=
    (Metric.tendsto_nhds.mp hQ_lim0) 1 zero_lt_one
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (eventually_comap.mp hQ_lt1)
  obtain ⟨M₁, hM₁⟩ :=
    (ProperSpace.isCompact_closedBall (0 : ℂ) (max M₀ 1)).exists_bound_of_continuousOn
      hQ_diff.continuous.continuousOn
  let B : ℝ := max (max M₁ 1) 1
  have hQ_bound : ∀ z : ℂ, ‖Q z‖ ≤ B := by
    intro z
    by_cases hle : ‖z‖ ≤ max M₀ 1
    · have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (max M₀ 1) := by
        simpa [dist_zero_right] using hle
      exact le_trans (hM₁ z hz_ball) (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hgt : M₀ ≤ ‖z‖ := le_trans (le_max_left _ _) (le_of_not_ge hle)
      have h1 := hM₀ ‖z‖ hgt z rfl
      rw [dist_zero_right] at h1
      exact le_trans h1.le (le_max_right _ _)
  have hQ_const : ∀ z : ℂ, Q z = Q 0 := fun z ↦
    Complex.liouville_theorem_aux hQ_diff
      (isBounded_iff_forall_norm_le.mpr ⟨B, forall_mem_range.mpr hQ_bound⟩) z 0
  have hQ_zero : Q 0 = 0 := by
    have hlim_const : Tendsto (fun _ : ℂ ↦ Q 0) (comap (fun z : ℂ ↦ ‖z‖) atTop) (𝓝 (Q 0)) :=
      tendsto_const_nhds
    have hlim_q : Tendsto (fun _ : ℂ ↦ Q 0) (comap (fun z : ℂ ↦ ‖z‖) atTop) (𝓝 0) :=
      hQ_lim0.congr (fun z ↦ hQ_const z)
    have hne : NeBot (comap (fun z : ℂ ↦ ‖z‖) atTop) := by
      refine comap_neBot fun s hs ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp hs
      refine ⟨((max N 0 : ℝ) : ℂ), hN _ ?_⟩
      simp [abs_of_nonneg (le_max_right N 0)]
    exact tendsto_nhds_unique hlim_const hlim_q
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · have hqz : (R z - R 0) / z = 0 := by
      have := hQ_const z
      simpa [Q, hz, hQ_zero] using this
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hqz).resolve_right hz)

/-- Proposition `prop:bvp_sol`: any sectionally analytic solution $\Psi$ to the continuous BVP
satisfying $\Psi(z) = o(|z|)$ as $|z| \to \infty$ in $\mathbb{C} \setminus \mathbb{R}$ is a
constant multiple of $\exp\bigl(\frac{1}{2\pi i}\int_{\mathbb{R}} \frac{\log\widetilde{G}(\tau)}
{\tau - z}\,d\tau\bigr)$. -/
theorem bvp_solution_proportional {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {Ψ : ℂ → ℂ} {ΨPos ΨNeg : ℝ → ℂ}
    (hdiffPos : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.im})
    (hdiffNeg : DifferentiableOn ℂ Ψ {z : ℂ | z.im < 0})
    (htendPos : ∀ t : ℝ, Tendsto Ψ (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (ΨPos t)))
    (htendNeg : ∀ t : ℝ, Tendsto Ψ (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (ΨNeg t)))
    (hbvp : ∀ t : ℝ, ΨPos t = correctedCoeffGTilde rPos rNeg mu1 mu2 t * ΨNeg t)
    (hgrowth : Tendsto (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖Ψ z‖ / ‖(z : ℂ)‖)
      (comap (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖(z : ℂ)‖) atTop) (𝓝 0)) :
    ∃ c : ℂ, ∀ z : ℂ, z.im ≠ 0 → Ψ z = c * canonicalBvpSolution rPos rNeg mu1 mu2 z := by
  let F₀ : ℂ → ℂ := canonicalBvpSolution rPos rNeg mu1 mu2
  let F₀Pos : ℝ → ℂ := canonicalBvpSolutionPos rPos rNeg mu1 mu2
  let F₀Neg : ℝ → ℂ := canonicalBvpSolutionNeg rPos rNeg mu1 mu2
  let R : ℂ → ℂ := fun z ↦
    if z.im = 0 then ΨPos z.re / F₀Pos z.re else Ψ z / F₀ z
  have hF₀_ne : ∀ z : ℂ, F₀ z ≠ 0 := fun z ↦ Complex.exp_ne_zero _
  have hF₀Pos_ne : ∀ t : ℝ, F₀Pos t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  have hF₀Neg_ne : ∀ t : ℝ, F₀Neg t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  have hR_diff_off : DifferentiableOn ℂ R {z : ℂ | z.im ≠ 0} := by
    have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    intro z (hz : z.im ≠ 0)
    have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ Ψ w / F₀ w) z := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have hopen_neg : IsOpen {w : ℂ | w.im < 0} :=
          isOpen_lt Complex.continuous_im continuous_const
        have hΨ_at : DifferentiableAt ℂ Ψ z :=
          (hdiffNeg z hneg).differentiableAt (hopen_neg.mem_nhds hneg)
        have hF_at : DifferentiableAt ℂ F₀ z :=
          (differentiableOn_canonicalBvpSolution hrec z hz).differentiableAt (hopen.mem_nhds hz)
        exact hΨ_at.div hF_at (hF₀_ne z)
      · have hopen_pos : IsOpen {w : ℂ | 0 < w.im} :=
          isOpen_lt continuous_const Complex.continuous_im
        have hΨ_at : DifferentiableAt ℂ Ψ z :=
          (hdiffPos z hpos).differentiableAt (hopen_pos.mem_nhds hpos)
        have hF_at : DifferentiableAt ℂ F₀ z :=
          (differentiableOn_canonicalBvpSolution hrec z hz).differentiableAt (hopen.mem_nhds hz)
        exact hΨ_at.div hF_at (hF₀_ne z)
    refine hdiff_at.differentiableWithinAt.congr_of_eventuallyEq ?_ (by simp [R, hz])
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz)] with w (hw : w.im ≠ 0)
    simp [R, hw]
  have hΨPos_cont : Continuous ΨPos := continuous_of_tendsto_nhdsWithin_im_pos htendPos
  have hF₀Pos_cont : Continuous F₀Pos := continuous_canonicalBvpSolutionPos hrec
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases him0 : z₀.im = 0
    · have hz₀_eq : z₀ = (z₀.re : ℂ) := by
        apply Complex.ext <;> simp [him0]
      set t : ℝ := z₀.re
      have hratio_eq : ΨPos t / F₀Pos t = ΨNeg t / F₀Neg t := by
        have hG_ne : correctedCoeffGTilde rPos rNeg mu1 mu2 t ≠ 0 := by
          rw [← exp_continuousLogGTilde hrec t]; exact Complex.exp_ne_zero _
        dsimp only [F₀Pos, F₀Neg]
        rw [hbvp t, canonicalBvpSolution_jump hrec t, mul_div_mul_left _ _ hG_ne]
      have h_above : Tendsto R (𝓝[{z : ℂ | 0 < z.im}] z₀) (𝓝 (ΨPos t / F₀Pos t)) := by
        rw [hz₀_eq]
        have hlim := (htendPos t).div (tendsto_canonicalBvpSolution_above hrec t) (hF₀Pos_ne t)
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w.im)
        simp [R, F₀, hw.ne']
      have h_below : Tendsto R (𝓝[{z : ℂ | z.im < 0}] z₀) (𝓝 (ΨPos t / F₀Pos t)) := by
        rw [hz₀_eq, hratio_eq]
        have hlim := (htendNeg t).div (tendsto_canonicalBvpSolution_below hrec t) (hF₀Neg_ne t)
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : w.im < 0)
        simp [R, F₀, hw.ne]
      have h_real : Tendsto R (𝓝[{z : ℂ | z.im = 0}] z₀) (𝓝 (ΨPos t / F₀Pos t)) := by
        have hcont_re : Continuous (fun w : ℂ ↦ ΨPos w.re / F₀Pos w.re) :=
          (hΨPos_cont.comp Complex.continuous_re).div
            (hF₀Pos_cont.comp Complex.continuous_re) (fun w ↦ hF₀Pos_ne w.re)
        have hlim : Tendsto (fun w : ℂ ↦ ΨPos w.re / F₀Pos w.re) (𝓝[{z : ℂ | z.im = 0}] z₀)
            (𝓝 (ΨPos z₀.re / F₀Pos z₀.re)) :=
          hcont_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : w.im = 0)
        simp [R, hw]
      have hunion : ({z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0}) ∪ {z : ℂ | z.im = 0} = univ := by
        ext w; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
        rcases lt_trichotomy w.im 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr hlt)
        · exact Or.inr heq
        · exact Or.inl (Or.inl hgt)
      have hRz₀ : R z₀ = ΨPos t / F₀Pos t := by simp [R, him0, t]
      rw [ContinuousAt, hRz₀, ← nhdsWithin_univ, ← hunion, nhdsWithin_union, nhdsWithin_union]
      refine Tendsto.sup (Tendsto.sup h_above h_below) h_real
    · have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
      exact ((hR_diff_off z₀ him0).differentiableAt (hopen.mem_nhds him0)).continuousAt
  -- Morera removability across `{z : ℂ | z.im = 0}`
  have hR_entire : Differentiable ℂ R := by
    rw [← differentiableOn_univ]
    exact TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero
      (Ω := univ) isOpen_univ hR_cont.continuousOn (by simpa using hR_diff_off)
  -- Sublinear growth of `R` at infinity
  obtain ⟨M, hM, hF₀_bounds⟩ := canonicalBvpSolution_bounds hrec
  have hR_sub : Tendsto (fun z : ℂ ↦ ‖R z‖ / ‖z‖)
      (comap (fun z : ℂ ↦ ‖z‖) atTop) (𝓝 0) := by
    have h_off_sub : Tendsto (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖R z‖ / ‖(z : ℂ)‖)
        (comap (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖(z : ℂ)‖) atTop) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_const_nhds (x := Real.exp M)).mul hgrowth)
      filter_upwards
        [eventually_comap.mpr ((eventually_ge_atTop (1 : ℝ)).mono fun b hb _ h ↦ h ▸ hb)] with
        z (hz1 : 1 ≤ ‖(z : ℂ)‖)
      have hz_pos : 0 < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one hz1
      have hF_low := (hF₀_bounds z z.2).1
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _), abs_of_pos hz_pos]
      simp only [R, ite_eq_right z.2, norm_div]
      calc ‖Ψ z‖ / ‖F₀ z‖ / ‖(z : ℂ)‖
        _ = (‖Ψ z‖ / ‖(z : ℂ)‖) / ‖F₀ z‖ := div_right_comm _ _ _
        _ ≤ (‖Ψ z‖ / ‖(z : ℂ)‖) / Real.exp (-M) :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hF_low
        _ = Real.exp M * (‖Ψ z‖ / ‖(z : ℂ)‖) := by
            rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
    rw [Metric.tendsto_nhds] at h_off_sub ⊢
    intro ε hε
    have h_off_ev : ∀ᶠ z : {z : ℂ // z.im ≠ 0} in
        comap (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖(z : ℂ)‖) atTop,
        dist (‖R z‖ / ‖(z : ℂ)‖) 0 < ε / 4 :=
      h_off_sub (ε / 4) (by positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_comap.mp h_off_ev)
    refine eventually_comap.mpr (eventually_atTop.mpr ⟨max N₁ 1, fun r hr z hz_eq ↦ ?_⟩)
    subst hz_eq
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hr
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
    have hN₁' : N₁ ≤ ‖z‖ := le_trans (le_max_left _ _) hr
    by_cases him : z.im = 0
    · have hcont_at := Metric.continuousAt_iff.mp (hR_entire.continuous.continuousAt (x := z))
        (ε * ‖z‖ / 2) (by positivity)
      obtain ⟨δ, hδ, hball⟩ := hcont_at
      let η : ℝ := min δ (1 / 2) / 2
      have hη : 0 < η := by
        have : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
        dsimp [η]; linarith
      have hη_le : η ≤ 1 / 4 := by
        have : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
        dsimp [η]; linarith
      let w : ℂ := z + Complex.I * (η : ℂ)
      have hw_im : w.im ≠ 0 := by simp [w, him, hη.ne']
      have hw_dist : dist w z < δ := by
        rw [dist_eq_norm, show w - z = Complex.I * (η : ℂ) by dsimp [w]; ring,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
        have : min δ (1 / 2) ≤ δ := min_le_left _ _
        dsimp [η]; linarith
      have hw_norm_ge : ‖z‖ ≤ ‖w‖ := by
        have hre_eq : w.re = z.re := by simp [w]
        have him_eq : w.im = η := by simp [w, him]
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [Complex.normSq_apply, Complex.normSq_apply, hre_eq, him_eq, him]
        nlinarith [sq_nonneg η]
      have hw_norm_le : ‖w‖ ≤ 2 * ‖z‖ := by
        have hstep : ‖w‖ ≤ ‖z‖ + η := by
          calc ‖w‖ = ‖z + Complex.I * (η : ℂ)‖ := rfl
            _ ≤ ‖z‖ + ‖Complex.I * (η : ℂ)‖ := norm_add_le _ _
            _ = ‖z‖ + η := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg hη.le]
        linarith
      have hw_bound := hN₁ ‖w‖ (le_trans hN₁' hw_norm_ge) ⟨w, hw_im⟩ rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw_bound
      have hRw_diff : ‖R z - R w‖ < ε * ‖z‖ / 2 := by
        simpa [dist_comm, dist_eq_norm] using hball hw_dist
      have hRw_over_z : ‖R w‖ / ‖z‖ ≤ ε / 2 := by
        have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hz_pos hw_norm_ge
        calc ‖R w‖ / ‖z‖
          _ = (‖R w‖ / ‖w‖) * (‖w‖ / ‖z‖) := by field_simp [hz_pos.ne', hw_pos.ne']
          _ ≤ (ε / 4) * 2 := by
              refine mul_le_mul hw_bound.le ((div_le_iff₀ hz_pos).mpr hw_norm_le)
                (by positivity) (by positivity)
          _ = ε / 2 := by ring
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc ‖R z‖ / ‖z‖
        _ ≤ (‖R z - R w‖ + ‖R w‖) / ‖z‖ := by
            gcongr
            simpa [sub_add_cancel] using norm_add_le (R z - R w) (R w)
        _ = ‖R z - R w‖ / ‖z‖ + ‖R w‖ / ‖z‖ := add_div _ _ _
        _ < ε / 2 + ε / 2 := by
            have h1 : ‖R z - R w‖ / ‖z‖ < ε / 2 := by
              rw [div_lt_iff₀ hz_pos]; linarith
            linarith
        _ = ε := add_halves ε
    · have h1 := hN₁ ‖z‖ hN₁' ⟨z, him⟩ rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1 ⊢
      linarith
  have hR_const := differentiable_of_sublinear_entire hR_entire hR_sub
  refine ⟨R 0, fun z hz ↦ ?_⟩
  have h1 := hR_const z
  simp only [R, ite_eq_right hz] at h1
  exact (div_eq_iff (hF₀_ne z)).mp h1

end ContinuousBVPUniqueness

end Papers.arxiv_2604_27951
