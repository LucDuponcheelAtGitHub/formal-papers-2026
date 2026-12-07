module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.RaneyDensity
public import Papers.arxiv_2603_23424.HypergeometricParams
public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Signed Representing Measure and Positivity Range for $\mathcal G_p$

Formalizes the rescaled Hausdorff-moment bridge (`\label{lem:raney-moment-input}`), the
multiplicative-convolution spectral density `gpSpectralDensity` and signed Borel representing
measure `gpSignedMeasure` of $\mathcal G_p$ (`\label{prop:stieltjes}`), and positivity together
with the rescaled Hausdorff moment representation in the range $1 \le p \le s$
(`\label{prop:mu-positive}`) in Section `\ref{sec:regime-2}` of `arXiv:2603.23424v2`.

## Main declarations

* `Papers.«arxiv-2603.23424».tauS_sq_eq_inv_zetaC_sq`,
  `Papers.«arxiv-2603.23424».raneyUnitMeasure`,
  `Papers.«arxiv-2603.23424».representsHausdorffMoment_raney`,
  `Papers.«arxiv-2603.23424».isCompletelyMonotoneSeq_raney_scaled`
* `Papers.«arxiv-2603.23424».gpSpectralDensity`,
  `Papers.«arxiv-2603.23424».continuousOn_gpSpectralDensity`,
  `Papers.«arxiv-2603.23424».measurable_gpSpectralDensity`,
  `Papers.«arxiv-2603.23424».integrable_gpSpectralDensity`,
  `Papers.«arxiv-2603.23424».integral_mul_gpSpectralDensity_eq_double_integral`,
  `Papers.«arxiv-2603.23424».integral_pow_mul_gpSpectralDensity`,
  `Papers.«arxiv-2603.23424».gpSignedMeasure`
* `Papers.«arxiv-2603.23424».gpSpectralDensity_pos_on_Ioo`,
  `Papers.«arxiv-2603.23424».gpMeasure`, `Papers.«arxiv-2603.23424».gpProbMeasure`,
  `Papers.«arxiv-2603.23424».gpMeasure_toSignedMeasure_eq`,
  `Papers.«arxiv-2603.23424».gpUnitMeasure`,
  `Papers.«arxiv-2603.23424».representsHausdorffMoment_gp`,
  `Papers.«arxiv-2603.23424».isCompletelyMonotoneSeq_gp_scaled`

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`):
  `\label{prop:stieltjes}`, `\label{lem:raney-moment-input}`, `\label{prop:mu-positive}`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_23424

/-! ### 1. Rescaled Hausdorff Moment Bridge -/

section RescaledHausdorffMoment

/-- Reciprocal identity $\tau_s = \zeta_c^{-1}$. -/
theorem tauS_eq_inv_zetaC (s : ℕ) : tauS s = (zetaC s)⁻¹ :=
  (tauS_eq s).trans (inv_zetaC_eq s).symm

/-- Squared endpoint identity $\tau_s^2 = (\zeta_c^2)^{-1}$. -/
theorem tauS_sq_eq_inv_zetaC_sq (s : ℕ) : tauS s ^ 2 = (zetaC s ^ 2)⁻¹ := by
  rw [tauS_eq_inv_zetaC, inv_pow]

private lemma isProbabilityMeasure_map_scale_projIcc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : ℝ) : IsProbabilityMeasure (μ.map fun x : ℝ ↦ Set.projIcc 0 1 zero_le_one (x * c)) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_projIcc.comp (continuous_id.mul continuous_const)).aemeasurable).mpr inferInstance

private lemma representsHausdorffMoment_map_scale_projIcc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R c : ℝ} (hc : 0 ≤ c) (hRc : R * c ≤ 1) (hsupp : μ (Set.Icc 0 R)ᶜ = 0) {a : ℕ → ℝ}
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ = a n) :
    TauCeti.RepresentsHausdorffMoment (μ.map fun x : ℝ ↦ Set.projIcc 0 1 zero_le_one (x * c))
      (fun n ↦ a n * c ^ n) := by
  let φ : ℝ → unitInterval := fun x ↦ Set.projIcc 0 1 zero_le_one (x * c)
  have hφ_cont : Continuous φ := continuous_projIcc.comp (continuous_id.mul continuous_const)
  have := isProbabilityMeasure_map_scale_projIcc μ c
  refine TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun n ↦ ?_⟩
  change ∫ y : unitInterval, (y : ℝ) ^ n ∂(μ.map φ) = a n * c ^ n
  rw [integral_map hφ_cont.aemeasurable
    (f := fun y : unitInterval ↦ (y : ℝ) ^ n) (continuous_subtype_val.pow n).aestronglyMeasurable]
  have hae : ∀ᵐ x ∂μ, ((φ x : unitInterval) : ℝ) ^ n = x ^ n * c ^ n := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hsupp
    by_contra hxI; simp only [Set.mem_compl_iff, not_not] at hxI
    have hmem : x * c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hxI.1 hc, (mul_le_mul_of_nonneg_right hxI.2 hc).trans hRc⟩
    exact hx (by simp [φ, Set.projIcc_of_mem zero_le_one hmem, mul_pow])
  rw [integral_congr_ae hae, integral_mul_const, hmom n]

/-- Rescaled Raney representing measure on `unitInterval` obtained by pushing `raneyProbMeasure`
forward along $x \mapsto \mathrm{proj}_{[0,1]}(x \zeta_c)$ (`\label{lem:raney-moment-input}`). -/
noncomputable def raneyUnitMeasure (s p : ℕ) (hs : 2 ≤ s) (hp : p ≤ s) : Measure unitInterval :=
  ((raneyProbMeasure s p hs hp : ProbabilityMeasure ℝ) : Measure ℝ).map
    fun x : ℝ ↦ Set.projIcc 0 1 zero_le_one (x * zetaC s)

theorem raneyUnitMeasure_def (s p : ℕ) (hs : 2 ≤ s) (hp : p ≤ s) :
    raneyUnitMeasure s p hs hp =
      ((raneyProbMeasure s p hs hp : ProbabilityMeasure ℝ) : Measure ℝ).map
        (fun x : ℝ ↦ Set.projIcc 0 1 zero_le_one (x * zetaC s)) := rfl

/-- `raneyUnitMeasure s p hs hp` is a Borel probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_raneyUnitMeasure {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ s) :
    IsProbabilityMeasure (raneyUnitMeasure s p hs hp) :=
  isProbabilityMeasure_map_scale_projIcc _ _

/-- **Rescaled Raney Hausdorff moment representation (`\label{lem:raney-moment-input}`):**
`raneyUnitMeasure s p hs hp` represents $n \mapsto R_{s,p}(n) \zeta_c^n$ on $[0, 1]$. -/
theorem representsHausdorffMoment_raney {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ s) :
    TauCeti.RepresentsHausdorffMoment (raneyUnitMeasure s p hs hp)
      (fun n ↦ (raneyCoeff s (p : ℤ) n : ℝ) * zetaC s ^ n) :=
  representsHausdorffMoment_map_scale_projIcc (zetaC_pos hs).le
    (by rw [tauS_eq_inv_zetaC, inv_mul_cancel₀ (zetaC_ne_zero hs)])
    (raneyProbMeasure_compl_Icc_eq_zero hs hp) (integral_pow_raneyProbMeasure hs hp)

/-- Complete monotonicity of the rescaled Raney sequence $n \mapsto R_{s,p}(n) \zeta_c^n$
for $2 \le s$ and $p \le s$ (`\label{lem:raney-moment-input}`). -/
theorem isCompletelyMonotoneSeq_raney_scaled {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ s) :
    TauCeti.IsCompletelyMonotoneSeq (fun n ↦ (raneyCoeff s (p : ℤ) n : ℝ) * zetaC s ^ n) :=
  (representsHausdorffMoment_raney hs hp).isCompletelyMonotoneSeq

end RescaledHausdorffMoment

/-! ### 2. Multiplicative Convolution Density `gpSpectralDensity` and `gpSignedMeasure` -/

section MultiplicativeConvolutionAndSignedMeasure

private lemma integral_complex_ofReal (f : ℝ → ℝ) :
    (∫ x : ℝ, (f x : ℂ)) = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
  simpa using integral_ofReal (𝕜 := ℂ) (μ := volume) (f := f)

/-- Multiplicative-convolution spectral density
$\varrho_p(t) := \int_{t/\tau_s}^{\tau_s} \omega_{s,p}(x)\,\omega_{s,p}(t/x)\,\frac{dx}{x}$
supported on $(0, \tau_s^2)$ (`\label{prop:stieltjes}`). -/
noncomputable def gpSpectralDensity (s p : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo 0 (tauS s ^ 2) then
    ∫ x in Set.Ioo (t / tauS s) (tauS s), raneyDensity s p x * raneyDensity s p (t / x) / x
  else 0

theorem gpSpectralDensity_def (s p : ℕ) (t : ℝ) :
    gpSpectralDensity s p t =
      if t ∈ Set.Ioo 0 (tauS s ^ 2) then
        ∫ x in Set.Ioo (t / tauS s) (tauS s), raneyDensity s p x * raneyDensity s p (t / x) / x
      else 0 := rfl

/-- Support vanishing of `gpSpectralDensity s p` outside `(0, τ_s ^ 2)`. -/
theorem gpSpectralDensity_eq_zero_of_not_mem (s p : ℕ) {t : ℝ}
    (ht : t ∉ Set.Ioo 0 (tauS s ^ 2)) : gpSpectralDensity s p t = 0 := by
  simp [gpSpectralDensity, ht]

private lemma mul_conv_kernel_eq_zero_of_not_mem {s p : ℕ} {t x : ℝ}
    (h : ¬ (t ∈ Set.Ioo 0 (tauS s ^ 2) ∧ x ∈ Set.Ioo (t / tauS s) (tauS s))) :
    raneyDensity s p x * raneyDensity s p (t / x) / x = 0 := by
  by_contra hne
  have hx0 : raneyDensity s p x ≠ 0 := fun hx0 ↦ hne (by simp [hx0])
  have hy0 : raneyDensity s p (t / x) ≠ 0 := fun hy0 ↦ hne (by simp [hy0])
  have hx : x ∈ Set.Ioo 0 (tauS s) := by
    by_contra hnx; exact hx0 (raneyDensity_eq_zero_of_not_mem s p hnx)
  have hy : t / x ∈ Set.Ioo 0 (tauS s) := by
    by_contra hny; exact hy0 (raneyDensity_eq_zero_of_not_mem s p hny)
  have hτ : 0 < tauS s := hx.1.trans hx.2
  have ht_pos : 0 < t := by have := mul_pos hy.1 hx.1; rwa [div_mul_cancel₀ _ hx.1.ne'] at this
  have htx : t < tauS s * x := (div_lt_iff₀ hx.1).mp hy.2
  exact h ⟨⟨ht_pos, htx.trans (by nlinarith [hx.2])⟩, ⟨(div_lt_iff₀ hτ).mpr (by linarith), hx.2⟩⟩

/-- Global integral form $\varrho_p(t) = \int_{\mathbb{R}} \omega_{s,p}(x)\omega_{s,p}(t/x)/x\,dx$
for all $t \in \mathbb{R}$. -/
theorem gpSpectralDensity_eq_integral (s p : ℕ) (t : ℝ) :
    gpSpectralDensity s p t = ∫ x : ℝ, raneyDensity s p x * raneyDensity s p (t / x) / x := by
  rw [gpSpectralDensity_def]; split_ifs with ht
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      mul_conv_kernel_eq_zero_of_not_mem fun h ↦ hx h.2
  · symm
    exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦
      mul_conv_kernel_eq_zero_of_not_mem fun h ↦ ht h.1)

private lemma sqrt_bounds_on_Ioo {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo 0 (τ ^ 2)) :
    0 < Real.sqrt t ∧ Real.sqrt t < τ ∧ t / τ < Real.sqrt t := by
  have hsq : Real.sqrt t < τ := (Real.sqrt_lt' hτ).mpr ht.2
  have hpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  refine ⟨hpos, hsq, (div_lt_iff₀ hτ).mpr ?_⟩
  nlinarith [Real.mul_self_sqrt ht.1.le]

private lemma integrableOn_upper_half {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (tauS s ^ 2)) :
    IntegrableOn (fun x ↦ raneyDensity s p x * raneyDensity s p (t / x) / x)
      (Set.Ioo (Real.sqrt t) (tauS s)) := by
  have hτ := tauS_pos hs
  obtain ⟨hsq_pos, hsq_lt, _⟩ := sqrt_bounds_on_Ioo hτ ht
  have hsub : Set.Icc (t / tauS s) (Real.sqrt t) ⊆ Set.Ioo 0 (tauS s) :=
    fun z hz ↦ ⟨(div_pos ht.1 hτ).trans_le hz.1, hz.2.trans_lt hsq_lt⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_raneyDensity hs p).mono hsub)
  let C := max M 0 / Real.sqrt t
  have hmeas : Measurable (fun x : ℝ ↦ raneyDensity s p x * raneyDensity s p (t / x) / x) :=
    (((measurable_raneyDensity hs p).mul
      ((measurable_raneyDensity hs p).comp (measurable_const.div measurable_id))).div measurable_id)
  refine Integrable.mono' (((integrable_raneyDensity hs hp).norm.const_mul C).integrableOn)
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx_pos : 0 < x := hsq_pos.trans hx.1
  have hmem : t / x ∈ Set.Icc (t / tauS s) (Real.sqrt t) :=
    ⟨div_le_div_of_nonneg_left ht.1.le hx_pos hx.2.le,
      (div_le_iff₀ hx_pos).mpr (by nlinarith [Real.mul_self_sqrt ht.1.le, hx.1])⟩
  have hMy : ‖raneyDensity s p (t / x)‖ ≤ max M 0 := (hM (t / x) hmem).trans (le_max_left _ _)
  rw [norm_div, norm_mul, Real.norm_of_nonneg hx_pos.le]
  calc ‖raneyDensity s p x‖ * ‖raneyDensity s p (t / x)‖ / x
      ≤ ‖raneyDensity s p x‖ * max M 0 / Real.sqrt t := by
        have := le_max_right M 0
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hMy (norm_nonneg _)) hsq_pos hx.1.le
    _ = C * ‖raneyDensity s p x‖ := by dsimp [C]; ring

private lemma gpSpectralDensity_upper_split {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (tauS s ^ 2)) :
    IntegrableOn (fun x ↦ raneyDensity s p x * raneyDensity s p (t / x) / x)
        (Set.Ioo (t / tauS s) (tauS s)) ∧
      gpSpectralDensity s p t =
        2 * ∫ x in Set.Ioo (Real.sqrt t) (tauS s),
          raneyDensity s p x * raneyDensity s p (t / x) / x := by
  have hτ := tauS_pos hs
  obtain ⟨hsq_pos, hsq_lt, hdiv_lt⟩ := sqrt_bounds_on_Ioo hτ ht
  let g : ℝ → ℝ := fun x ↦ raneyDensity s p x * raneyDensity s p (t / x) / x
  let S := Set.Ioo (Real.sqrt t) (tauS s)
  let φ : ℝ → ℝ := fun y ↦ t / y
  have himg : φ '' S = Set.Ioo (t / tauS s) (Real.sqrt t) := by
    ext z; simp only [Set.mem_image, S, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hy0 : 0 < y := hsq_pos.trans hy1
      exact ⟨(div_lt_div_iff_of_pos_left ht.1 hτ hy0).mpr hy2,
        (div_lt_iff₀ hy0).mpr (by nlinarith [Real.mul_self_sqrt ht.1.le])⟩
    · rintro ⟨hz1, hz2⟩
      have hz0 : 0 < z := (div_pos ht.1 hτ).trans hz1
      refine ⟨t / z, ⟨(lt_div_iff₀ hz0).mpr (by nlinarith [Real.mul_self_sqrt ht.1.le]),
        (div_lt_iff₀ hz0).mpr (((div_lt_iff₀ hτ).mp hz1).trans_eq (mul_comm _ _))⟩,
        div_div_cancel₀ ht.1.ne'⟩
  have hderiv : ∀ y ∈ S, HasDerivWithinAt φ (-t / y ^ 2) S y := fun y hy ↦ by
    have hy0 : y ≠ 0 := (hsq_pos.trans hy.1).ne'
    simpa [φ, div_eq_mul_inv, neg_div, sq] using ((hasDerivAt_inv hy0).const_mul t).hasDerivWithinAt
  have hinj : Set.InjOn φ S := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h1 : y₁ ≠ 0 := (hsq_pos.trans hy₁.1).ne'
    have h2 : y₂ ≠ 0 := (hsq_pos.trans hy₂.1).ne'
    exact mul_left_cancel₀ ht.1.ne' (by
      have := (div_eq_div_iff h1 h2).mp heq; linear_combination this.symm)
  have hpull : ∀ y ∈ S, |-t / y ^ 2| • g (φ y) = g y := fun y hy ↦ by
    have hy0 : 0 < y := hsq_pos.trans hy.1
    have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht0) (sq_pos_of_pos hy0))]
    dsimp only [g, φ]; rw [div_div_cancel₀ ht0.ne']; field_simp [ht0.ne', hy0.ne']
  have hint_up := integrableOn_upper_half hs hp ht
  have hint_low : IntegrableOn g (Set.Ioo (t / tauS s) (Real.sqrt t)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact hint_up.congr_fun (fun y hy ↦ (hpull y hy).symm) measurableSet_Ioo
  have hint_eq : ∫ x in Set.Ioo (t / tauS s) (Real.sqrt t), g x = ∫ y in S, g y := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioo hpull
  have hunion : Set.Ioo (t / tauS s) (Real.sqrt t) ∪ Set.Ico (Real.sqrt t) (tauS s) =
      Set.Ioo (t / tauS s) (tauS s) := Set.Ioo_union_Ico_eq_Ioo hdiv_lt hsq_lt.le
  have hdisj : Disjoint (Set.Ioo (t / tauS s) (Real.sqrt t)) (Set.Ico (Real.sqrt t) (tauS s)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.not_ge h₂.1
  have hint_ico : IntegrableOn g (Set.Ico (Real.sqrt t) (tauS s)) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ico).mp hint_up
  refine ⟨hunion ▸ hint_low.union hint_ico, ?_⟩
  rw [gpSpectralDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  change ∫ x in Set.Ioo (t / tauS s) (tauS s), g x = _
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico hint_low hint_ico,
    integral_Ico_eq_integral_Ioo, hint_eq]; ring

/-- Continuity of `gpSpectralDensity s p` on the open interval `(0, τ_s ^ 2)` for `2 ≤ s`,
`1 ≤ p`. -/
theorem continuousOn_gpSpectralDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ContinuousOn (gpSpectralDensity s p) (Set.Ioo 0 (tauS s ^ 2)) := by
  intro t₀ ht₀
  have hτ := tauS_pos hs
  let a := t₀ / 2; let b := (t₀ + tauS s ^ 2) / 2
  have ha0 : 0 < a := half_pos ht₀.1
  have hat₀ : a < t₀ := half_lt_self ht₀.1
  have ht₀b : t₀ < b := by dsimp [b]; linarith [ht₀.2]
  have hbτ : b < tauS s ^ 2 := by dsimp [b]; linarith [ht₀.2]
  have hsq_b : Real.sqrt b < tauS s := (Real.sqrt_lt' hτ).mpr hbτ
  have hsq_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsub : Set.Icc (a / tauS s) (Real.sqrt b) ⊆ Set.Ioo 0 (tauS s) :=
    fun z hz ↦ ⟨(div_pos ha0 hτ).trans_le hz.1, hz.2.trans_lt hsq_b⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_raneyDensity hs p).mono hsub)
  let B := max M 0 / Real.sqrt a
  let F : ℝ → ℝ → ℝ := fun t x ↦ (Set.Ioo (Real.sqrt t) (tauS s)).indicator
    (fun y ↦ raneyDensity s p y * raneyDensity s p (t / y) / y) x
  have hnhd : Set.Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ⟨hat₀, ht₀b⟩
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦ ((((measurable_raneyDensity hs p).mul
      ((measurable_raneyDensity hs p).comp (measurable_const.div measurable_id))).div
      measurable_id).indicator measurableSet_Ioo).aestronglyMeasurable
  have hF_bd : ∀ᶠ t in 𝓝 t₀, ∀ᵐ x ∂volume, ‖F t x‖ ≤ B * ‖raneyDensity s p x‖ := by
    refine eventually_of_mem hnhd fun t ht ↦ ae_of_all _ fun x ↦ ?_
    dsimp only [F]
    by_cases hx : x ∈ Set.Ioo (Real.sqrt t) (tauS s)
    · rw [Set.indicator_of_mem hx, norm_div, norm_mul]
      have ht_pos : 0 < t := ha0.trans ht.1
      have hsq_le : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1.le
      have hx_pos : 0 < x := (hsq_a.trans_le hsq_le).trans hx.1
      have hmem : t / x ∈ Set.Icc (a / tauS s) (Real.sqrt b) :=
        ⟨(div_le_div_of_nonneg_left ha0.le hx_pos hx.2.le).trans
          (div_le_div_of_nonneg_right ht.1.le hx_pos.le),
          ((div_le_iff₀ hx_pos).mpr (by nlinarith [Real.mul_self_sqrt ht_pos.le, hx.1])).trans
            (Real.sqrt_le_sqrt ht.2.le)⟩
      have hMy : ‖raneyDensity s p (t / x)‖ ≤ max M 0 := (hM _ hmem).trans (le_max_left _ _)
      rw [Real.norm_of_nonneg hx_pos.le]
      calc ‖raneyDensity s p x‖ * ‖raneyDensity s p (t / x)‖ / x
          ≤ ‖raneyDensity s p x‖ * max M 0 / Real.sqrt a := by
            have := le_max_right M 0
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMy (norm_nonneg _))
              hsq_a (hsq_le.trans hx.1.le)
        _ = B * ‖raneyDensity s p x‖ := by dsimp [B]; ring
    · rw [Set.indicator_of_notMem hx, norm_zero]
      have : 0 ≤ B := by dsimp [B]; positivity
      positivity
  have hF_cont : ∀ᵐ x ∂volume, ContinuousAt (fun t ↦ F t x) t₀ := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ Real.sqrt t₀ := by rw [ae_iff]; simp
    refine hne.mono fun x hx ↦ ?_
    rcases lt_trichotomy x (Real.sqrt t₀) with hlt | heq | hgt
    · have hev : (fun t ↦ F t x) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
        (Real.continuous_sqrt.continuousAt.eventually (lt_mem_nhds hlt)).mono fun t ht ↦
          Set.indicator_of_notMem (fun (h : x ∈ Set.Ioo (Real.sqrt t) (tauS s)) ↦ ht.not_gt h.1) _
      exact continuousAt_const.congr hev.symm
    · exact absurd heq hx
    · by_cases hxτ : x < tauS s
      · have hsq₀_pos : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀.1
        have hx_pos : 0 < x := hsq₀_pos.trans hgt
        have hy_mem : t₀ / x ∈ Set.Ioo 0 (tauS s) :=
          ⟨div_pos ht₀.1 hx_pos, ((div_lt_iff₀ hx_pos).mpr
            (by nlinarith [Real.mul_self_sqrt ht₀.1.le, hgt, hsq₀_pos])).trans
              ((Real.sqrt_lt' hτ).mpr ht₀.2)⟩
        have hrc : ContinuousAt (raneyDensity s p) (t₀ / x) :=
          (continuousOn_raneyDensity hs p).continuousAt (isOpen_Ioo.mem_nhds hy_mem)
        have hkc : ContinuousAt (fun t : ℝ ↦
            raneyDensity s p x * raneyDensity s p (t / x) / x) t₀ :=
          (continuousAt_const.mul (ContinuousAt.comp (g := raneyDensity s p)
            (f := fun t : ℝ ↦ t / x) hrc (continuousAt_id.div_const x))).div_const x
        have hev : (fun t ↦ F t x) =ᶠ[𝓝 t₀]
            fun t ↦ raneyDensity s p x * raneyDensity s p (t / x) / x :=
          (Real.continuous_sqrt.continuousAt.eventually (gt_mem_nhds hgt)).mono fun t ht ↦
            Set.indicator_of_mem (⟨ht, hxτ⟩ : x ∈ Set.Ioo (Real.sqrt t) (tauS s)) _
        exact hkc.congr hev.symm
      · exact continuousAt_const.congr (Eventually.of_forall fun t ↦ (Set.indicator_of_notMem
          (fun (h : x ∈ Set.Ioo (Real.sqrt t) (tauS s)) ↦ hxτ h.2) _).symm)
  have hint_cont : ContinuousAt (fun t ↦ 2 * ∫ x, F t x) t₀ :=
    continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated hF_meas hF_bd
      ((integrable_raneyDensity hs hp).norm.const_mul B) hF_cont)
  have heq : gpSpectralDensity s p =ᶠ[𝓝 t₀] fun t ↦ 2 * ∫ x, F t x :=
    eventually_of_mem hnhd fun t ht ↦ by
      dsimp only
      have htI : t ∈ Set.Ioo 0 (tauS s ^ 2) := ⟨ha0.trans ht.1, ht.2.trans hbτ⟩
      rw [(gpSpectralDensity_upper_split hs hp htI).2, ← integral_indicator measurableSet_Ioo]
  exact (hint_cont.congr heq.symm).continuousWithinAt

/-- Borel measurability of `gpSpectralDensity s p` for `2 ≤ s`, `1 ≤ p`. -/
theorem measurable_gpSpectralDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Measurable (gpSpectralDensity s p) := by
  classical
  exact (funext fun t ↦ by by_cases ht : t ∈ Set.Ioo 0 (tauS s ^ 2) <;>
    simp [Set.piecewise, ht, gpSpectralDensity_eq_zero_of_not_mem] :
    Set.piecewise (Set.Ioo 0 (tauS s ^ 2)) (gpSpectralDensity s p) (fun _ ↦ 0) =
      gpSpectralDensity s p) ▸
    (continuousOn_gpSpectralDensity hs hp).measurable_piecewise continuousOn_const
      measurableSet_Ioo

private lemma integrable_mul_conv_prod {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Integrable (fun z : ℝ × ℝ ↦ raneyDensity s p z.2 * raneyDensity s p (z.1 / z.2) / z.2)
      (volume.prod volume) := by
  let K : ℝ × ℝ → ℝ := fun z ↦ raneyDensity s p z.2 * raneyDensity s p (z.1 / z.2) / z.2
  have hmeas : Measurable K :=
    (((measurable_raneyDensity hs p).comp measurable_snd).mul
      ((measurable_raneyDensity hs p).comp (measurable_fst.div measurable_snd))).div measurable_snd
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Set.Ioo 0 (tauS s)
    · have hcomp : Integrable (fun t : ℝ ↦ raneyDensity s p (x⁻¹ * t)) :=
        (integrable_comp_mul_left_iff (raneyDensity s p) (inv_ne_zero hx.1.ne')).mpr
          (integrable_raneyDensity hs hp)
      exact (hcomp.const_mul (raneyDensity s p x / x)).congr (ae_of_all _ fun t ↦ by
        dsimp [K]; rw [div_eq_inv_mul t x]; ring)
    · exact integrable_zero _ _ _ |>.congr (ae_of_all _ fun t ↦ by
        dsimp [K]; simp [raneyDensity_eq_zero_of_not_mem s p hx])
  · refine ((integrable_raneyDensity hs hp).norm.mul_const
      (∫ y : ℝ, ‖raneyDensity s p y‖)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Set.Ioo 0 (tauS s)
    · have hrew : (fun t : ℝ ↦ ‖K (t, x)‖) =
          fun t : ℝ ↦ (‖raneyDensity s p x‖ / x) * ‖raneyDensity s p (t / x)‖ := by
        ext t; dsimp [K]
        simp only [abs_div, abs_mul, abs_of_pos hx.1, mul_div_right_comm]
      rw [hrew, integral_const_mul,
        Measure.integral_comp_div (fun y ↦ ‖raneyDensity s p y‖) x,
        abs_of_pos hx.1, smul_eq_mul]
      field_simp [hx.1.ne']
    · simp [K, raneyDensity_eq_zero_of_not_mem s p hx]

/-- Global Lebesgue integrability of `gpSpectralDensity s p` on `ℝ` for `2 ≤ s`, `1 ≤ p`
(`\label{prop:stieltjes}`). -/
theorem integrable_gpSpectralDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Integrable (gpSpectralDensity s p) :=
  (integrable_mul_conv_prod hs hp).integral_prod_left.congr
    (ae_of_all _ fun t ↦ (gpSpectralDensity_eq_integral s p t).symm)

/-- Multiplicative Fubini identity against `gpSpectralDensity s p` for any measurable complex
function bounded on `[0, τ_s ^ 2]`. -/
theorem integral_mul_gpSpectralDensity_eq_double_integral {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_bd : ∃ C, ∀ t ∈ Set.Icc 0 (tauS s ^ 2), ‖g t‖ ≤ C) :
    ∫ t : ℝ, g t * (gpSpectralDensity s p t : ℂ) =
      ∫ x : ℝ, (raneyDensity s p x : ℂ) * ∫ y : ℝ, g (x * y) * (raneyDensity s p y : ℂ) := by
  obtain ⟨C, hC⟩ := hg_bd
  let K : ℝ × ℝ → ℝ := fun z ↦ raneyDensity s p z.2 * raneyDensity s p (z.1 / z.2) / z.2
  let F : ℝ × ℝ → ℂ := fun z ↦ g z.1 * (K z : ℂ)
  have hK_meas : Measurable K :=
    (((measurable_raneyDensity hs p).comp measurable_snd).mul
      ((measurable_raneyDensity hs p).comp (measurable_fst.div measurable_snd))).div measurable_snd
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (Complex.continuous_ofReal.measurable.comp hK_meas).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod volume) := by
    refine Integrable.mono' ((integrable_mul_conv_prod hs hp).norm.const_mul (max C 0)) hF_meas
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [F]; rw [norm_mul, Complex.norm_real]
    by_cases hmem : z.1 ∈ Set.Ioo 0 (tauS s ^ 2) ∧ z.2 ∈ Set.Ioo (z.1 / tauS s) (tauS s)
    · exact mul_le_mul_of_nonneg_right
        ((hC z.1 (Set.Ioo_subset_Icc_self hmem.1)).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [K, mul_conv_kernel_eq_zero_of_not_mem hmem]
  have lhs_eq : (∫ t : ℝ, g t * (gpSpectralDensity s p t : ℂ)) = ∫ t : ℝ, ∫ x : ℝ, F (t, x) := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [gpSpectralDensity_eq_integral, ← integral_complex_ofReal, ← integral_const_mul]
  rw [lhs_eq, integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Set.Ioo 0 (tauS s)
  · have hrew : (fun t : ℝ ↦ F (t, x)) = fun t : ℝ ↦
        ((raneyDensity s p x / x : ℝ) : ℂ) *
          (g (x * (t / x)) * (raneyDensity s p (t / x) : ℂ)) := by
      ext t; dsimp [F, K]
      rw [mul_div_cancel₀ t hx.1.ne']; push_cast; ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_div (fun y : ℝ ↦ g (x * y) * (raneyDensity s p y : ℂ)) x,
      abs_of_pos hx.1, Complex.real_smul]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    push_cast; field_simp [hxC]
  · simp [F, K, raneyDensity_eq_zero_of_not_mem s p hx]

/-- Exact power-moment identity $\int_{\mathbb{R}} t^n \varrho_p(t)\,dt = R_{s,p}(n)^2$
for all $2 \le s$, $1 \le p$, and $n \ge 0$. -/
theorem integral_pow_mul_gpSpectralDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    ∫ t : ℝ, t ^ n * gpSpectralDensity s p t = (raneyCoeff s (p : ℤ) n : ℝ) ^ 2 := by
  have hbd : ∃ C, ∀ t ∈ Set.Icc 0 (tauS s ^ 2), ‖((t : ℂ) ^ n)‖ ≤ C :=
    ⟨(tauS s ^ 2) ^ n, fun t ht ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact pow_le_pow_left₀ ht.1 ht.2 n⟩
  have hC := integral_mul_gpSpectralDensity_eq_double_integral hs hp
    (g := fun t : ℝ ↦ (t : ℂ) ^ n)
    ((Complex.continuous_ofReal.pow n).aestronglyMeasurable) hbd
  have hlhs : (∫ t : ℝ, (t : ℂ) ^ n * (gpSpectralDensity s p t : ℂ)) =
      ((∫ t : ℝ, t ^ n * gpSpectralDensity s p t : ℝ) : ℂ) := by
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ n * (gpSpectralDensity s p t : ℂ)) =
        fun t : ℝ ↦ ((t ^ n * gpSpectralDensity s p t : ℝ) : ℂ) from
      funext fun t ↦ by push_cast; rfl, integral_complex_ofReal]
  have hrhs : (∫ x : ℝ, (raneyDensity s p x : ℂ) *
      ∫ y : ℝ, ((x * y : ℝ) : ℂ) ^ n * (raneyDensity s p y : ℂ)) =
      (((raneyCoeff s (p : ℤ) n : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hin : ∀ x : ℝ, (∫ y : ℝ, ((x * y : ℝ) : ℂ) ^ n * (raneyDensity s p y : ℂ)) =
        (x : ℂ) ^ n * ((raneyCoeff s (p : ℤ) n : ℝ) : ℂ) := fun x ↦ by
      rw [show (fun y : ℝ ↦ ((x * y : ℝ) : ℂ) ^ n * (raneyDensity s p y : ℂ)) =
          fun y : ℝ ↦ (x : ℂ) ^ n * (((y ^ n * raneyDensity s p y : ℝ) : ℂ)) from
        funext fun y ↦ by push_cast; ring,
        integral_const_mul, integral_complex_ofReal, integral_pow_mul_raneyDensity hs hp n]
    simp_rw [hin]
    rw [show (fun x : ℝ ↦ (raneyDensity s p x : ℂ) *
          ((x : ℂ) ^ n * ((raneyCoeff s (p : ℤ) n : ℝ) : ℂ))) =
        fun x : ℝ ↦ (((x ^ n * raneyDensity s p x : ℝ) : ℂ)) *
          ((raneyCoeff s (p : ℤ) n : ℝ) : ℂ) from funext fun x ↦ by push_cast; ring,
      integral_mul_const, integral_complex_ofReal, integral_pow_mul_raneyDensity hs hp n]
    push_cast; ring
  exact Complex.ofReal_injective (hlhs.symm.trans (hC.trans hrhs))

/-- Unit total integral $\int_{\mathbb{R}} \varrho_p(t)\,dt = 1$ for $2 \le s$, $1 \le p$
(`\label{prop:stieltjes}`). -/
theorem integral_gpSpectralDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∫ t : ℝ, gpSpectralDensity s p t = 1 := by
  simpa [raneyCoeff_zero_right] using integral_pow_mul_gpSpectralDensity hs hp 0

/-- Signed Borel representing measure $\nu_p := \varrho_p(t)\,dt$ of bounded total variation on
$\mathbb{R}$ (`\label{prop:stieltjes}`). -/
noncomputable def gpSignedMeasure (s p : ℕ) : MeasureTheory.SignedMeasure ℝ :=
  volume.withDensityᵥ (gpSpectralDensity s p)

theorem gpSignedMeasure_def (s p : ℕ) :
    gpSignedMeasure s p = volume.withDensityᵥ (gpSpectralDensity s p) := rfl

/-- Evaluation of `gpSignedMeasure s p` on any measurable set `E` (`\label{prop:stieltjes}`). -/
theorem gpSignedMeasure_apply {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {E : Set ℝ}
    (hE : MeasurableSet E) : gpSignedMeasure s p E = ∫ t in E, gpSpectralDensity s p t :=
  withDensityᵥ_apply (integrable_gpSpectralDensity hs hp) hE

/-- Total mass identity $\nu_p([0, \tau_s^2]) = 1$ (`\label{prop:stieltjes}`). -/
theorem gpSignedMeasure_Icc_eq_one {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    gpSignedMeasure s p (Set.Icc 0 (tauS s ^ 2)) = 1 := by
  rw [gpSignedMeasure_apply hs hp measurableSet_Icc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h),
    integral_gpSpectralDensity hs hp]

/-- Support localization: `gpSignedMeasure s p` vanishes on measurable sets disjoint from
`[0, τ_s ^ 2]` (`\label{prop:stieltjes}`). -/
theorem gpSignedMeasure_of_disjoint_Icc {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {E : Set ℝ}
    (hE : MeasurableSet E) (hdisj : Disjoint E (Set.Icc 0 (tauS s ^ 2))) :
    gpSignedMeasure s p E = 0 := by
  rw [gpSignedMeasure_apply hs hp hE]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
    gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦
      Set.disjoint_left.mp hdisj ht (Set.Ioo_subset_Icc_self h)

/-- Explicit Jordan parts of `gpSignedMeasure s p` as positive and negative density parts. -/
theorem gpSignedMeasure_toJordanDecomposition_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (gpSignedMeasure s p).toJordanDecomposition.posPart =
        volume.withDensity (fun t ↦ ENNReal.ofReal (gpSpectralDensity s p t)) ∧
      (gpSignedMeasure s p).toJordanDecomposition.negPart =
        volume.withDensity (fun t ↦ ENNReal.ofReal (-gpSpectralDensity s p t)) := by
  have hfi := integrable_gpSpectralDensity hs hp
  let μp := volume.withDensity fun t ↦ ENNReal.ofReal (gpSpectralDensity s p t)
  let μn := volume.withDensity fun t ↦ ENNReal.ofReal (-gpSpectralDensity s p t)
  have := isFiniteMeasure_withDensity_ofReal hfi.2
  have := isFiniteMeasure_withDensity_ofReal hfi.neg.2
  let S : Set ℝ := {t | 0 ≤ gpSpectralDensity s p t}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_gpSpectralDensity hs hp)
  have hsing : μp ⟂ₘ μn := ⟨Sᶜ, hS.compl,
    by rw [withDensity_apply _ hS.compl]
       exact setLIntegral_eq_zero hS.compl fun t ht ↦ by
         simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ht
         exact ENNReal.ofReal_eq_zero.mpr ht.le,
    by rw [compl_compl, withDensity_apply _ hS]
       exact setLIntegral_eq_zero hS fun t ht ↦
         ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ht)⟩
  let j : JordanDecomposition ℝ := ⟨μp, μn, hsing⟩
  have hj : gpSignedMeasure s p = j.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hfi
  have heq := SignedMeasure.toJordanDecomposition_eq hj
  exact ⟨congrArg JordanDecomposition.posPart heq, congrArg JordanDecomposition.negPart heq⟩

/-- Both Jordan parts of `gpSignedMeasure s p` vanish outside `[0, τ_s ^ 2]`. -/
theorem gpSignedMeasure_jordan_compl_Icc_eq_zero {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (gpSignedMeasure s p).toJordanDecomposition.posPart (Set.Icc 0 (tauS s ^ 2))ᶜ = 0 ∧
      (gpSignedMeasure s p).toJordanDecomposition.negPart (Set.Icc 0 (tauS s ^ 2))ᶜ = 0 := by
  obtain ⟨hp_eq, hn_eq⟩ := gpSignedMeasure_toJordanDecomposition_eq hs hp
  rw [hp_eq, hn_eq, withDensity_apply _ measurableSet_Icc.compl,
    withDensity_apply _ measurableSet_Icc.compl]
  exact ⟨setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ by
      simp [gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h)],
    setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ by
      simp [gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h)]⟩

end MultiplicativeConvolutionAndSignedMeasure

/-! ### 3. Positivity for `1 ≤ p ≤ s` -/

section PositivityInRange

/-- Strict positivity of `gpSpectralDensity s p` on `(0, τ_s ^ 2)` for `1 ≤ p ≤ s`
(`\label{prop:mu-positive}`). -/
theorem gpSpectralDensity_pos_on_Ioo {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (tauS s ^ 2)) : 0 < gpSpectralDensity s p t := by
  have hτ := tauS_pos hs
  let g : ℝ → ℝ := fun x ↦ raneyDensity s p x * raneyDensity s p (t / x) / x
  let J := Set.Ioo (t / tauS s) (tauS s)
  have hg_pos : ∀ x ∈ J, 0 < g x := fun x hx ↦ by
    have hx_pos : 0 < x := (div_pos ht.1 hτ).trans hx.1
    have hxI : x ∈ Set.Ioo 0 (tauS s) := ⟨hx_pos, hx.2⟩
    have hyI : t / x ∈ Set.Ioo 0 (tauS s) :=
      ⟨div_pos ht.1 hx_pos, (div_lt_iff₀ hx_pos).mpr
        (((div_lt_iff₀ hτ).mp hx.1).trans_eq (mul_comm _ _))⟩
    exact div_pos (mul_pos (raneyDensity_pos_on_Ioo hs hp1 hps hxI)
      (raneyDensity_pos_on_Ioo hs hp1 hps hyI)) hx_pos
  rw [gpSpectralDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  change 0 < ∫ x in J, g x
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hg_pos x hx).le)
    (gpSpectralDensity_upper_split hs hp1 ht).1]
  have hsupp : Function.support g ∩ J = J :=
    Set.inter_eq_self_of_subset_right fun x hx ↦ (hg_pos x hx).ne'
  have hlt : t / tauS s < tauS s := (div_lt_iff₀ hτ).mpr (by simpa [sq] using ht.2)
  rw [hsupp, Real.volume_Ioo, ENNReal.ofReal_pos]
  linarith

/-- Global nonnegativity of `gpSpectralDensity s p` on `ℝ` for `1 ≤ p ≤ s`
(`\label{prop:mu-positive}`). -/
theorem gpSpectralDensity_nonneg {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (t : ℝ) :
    0 ≤ gpSpectralDensity s p t :=
  if ht : t ∈ Set.Ioo 0 (tauS s ^ 2) then (gpSpectralDensity_pos_on_Ioo hs hp1 hps ht).le
  else (gpSpectralDensity_eq_zero_of_not_mem s p ht).ge

/-- Positive Borel measure $\nu_p^+ := \varrho_p(t)\,dt$ on $\mathbb{R}$
(`\label{prop:mu-positive}`). -/
noncomputable def gpMeasure (s p : ℕ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (gpSpectralDensity s p t))

theorem gpMeasure_def (s p : ℕ) :
    gpMeasure s p = volume.withDensity (fun t ↦ ENNReal.ofReal (gpSpectralDensity s p t)) := rfl

/-- In the positive range `1 ≤ p ≤ s`, `gpMeasure s p` is a probability measure
(`\label{prop:mu-positive}`). -/
theorem isProbabilityMeasure_gpMeasure {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    IsProbabilityMeasure (gpMeasure s p) :=
  ⟨by rw [gpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gpSpectralDensity hs hp1)
      (ae_of_all _ (gpSpectralDensity_nonneg hs hp1 hps)),
    integral_gpSpectralDensity hs hp1, ENNReal.ofReal_one]⟩

/-- Bundled probability measure on `ℝ` representing $R_{s,p}(n)^2$ for `1 ≤ p ≤ s`
(`\label{prop:mu-positive}`). -/
noncomputable def gpProbMeasure (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    ProbabilityMeasure ℝ :=
  ⟨gpMeasure s p, isProbabilityMeasure_gpMeasure hs hp1 hps⟩

theorem gpProbMeasure_def (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    gpProbMeasure s p hs hp1 hps = ⟨gpMeasure s p, isProbabilityMeasure_gpMeasure hs hp1 hps⟩ :=
  rfl

@[simp] theorem gpProbMeasure_toMeasure (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) = gpMeasure s p := rfl

/-- Support localization: `gpProbMeasure s p` assigns zero measure outside `[0, τ_s ^ 2]`
(`\label{prop:mu-positive}`). -/
theorem gpProbMeasure_compl_Icc_eq_zero {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ)
      (Set.Icc 0 (tauS s ^ 2))ᶜ = 0 := by
  rw [gpProbMeasure_toMeasure, gpMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ by
    simp [gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h)]

/-- Moment identity $\int_{\mathbb{R}} t^n\,d\nu_p(t) = R_{s,p}(n)^2$ for `1 ≤ p ≤ s`
(`\label{prop:mu-positive}`). -/
theorem integral_pow_gpProbMeasure {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (n : ℕ) :
    ∫ t : ℝ, t ^ n ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) =
      (raneyCoeff s (p : ℤ) n : ℝ) ^ 2 := by
  rw [gpProbMeasure_toMeasure, gpMeasure_def]
  refine (integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (measurable_gpSpectralDensity hs hp1))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun t : ℝ ↦ t ^ n)).trans ?_
  simpa [Function.comp_apply, ENNReal.toReal_ofReal (gpSpectralDensity_nonneg hs hp1 hps _),
    mul_comm] using integral_pow_mul_gpSpectralDensity hs hp1 n

/-- Compatibility of `gpMeasure s p` with `gpSignedMeasure s p` in the positive range `1 ≤ p ≤ s`
(`\label{prop:mu-positive}`). -/
theorem gpMeasure_toSignedMeasure_eq {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    [IsFiniteMeasure (gpMeasure s p)] :
    (gpMeasure s p).toSignedMeasure = gpSignedMeasure s p := by
  ext E hE
  rw [Measure.toSignedMeasure_apply_measurable hE, gpSignedMeasure_apply hs hp1 hE,
    measureReal_def, gpMeasure_def, withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gpSpectralDensity hs hp1).integrableOn
      (ae_of_all _ (gpSpectralDensity_nonneg hs hp1 hps)),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg hE fun t _ ↦ gpSpectralDensity_nonneg hs hp1 hps t)]

/-- Compatibility of `gpProbMeasure s p` with `gpSignedMeasure s p` (`\label{prop:mu-positive}`). -/
theorem gpProbMeasure_toSignedMeasure_eq {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ).toSignedMeasure =
      gpSignedMeasure s p := by
  have := isProbabilityMeasure_gpMeasure hs hp1 hps
  exact gpMeasure_toSignedMeasure_eq hs hp1 hps

/-- Rescaled probability measure on `unitInterval` representing
$n \mapsto R_{s,p}(n)^2 \zeta_c^{2n}$ for `1 ≤ p ≤ s` (`\label{prop:mu-positive}`). -/
noncomputable def gpUnitMeasure (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    Measure unitInterval :=
  ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ).map
    fun t : ℝ ↦ Set.projIcc 0 1 zero_le_one (t * zetaC s ^ 2)

theorem gpUnitMeasure_def (s p : ℕ) (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    gpUnitMeasure s p hs hp1 hps =
      ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ).map
        (fun t : ℝ ↦ Set.projIcc 0 1 zero_le_one (t * zetaC s ^ 2)) := rfl

/-- `gpUnitMeasure s p hs hp1 hps` is a Borel probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_gpUnitMeasure {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    IsProbabilityMeasure (gpUnitMeasure s p hs hp1 hps) :=
  isProbabilityMeasure_map_scale_projIcc _ _

/-- **Squared Raney Hausdorff moment representation (`\label{prop:mu-positive}`):**
for `2 ≤ s` and `1 ≤ p ≤ s`, `gpUnitMeasure s p hs hp1 hps` represents
$n \mapsto R_{s,p}(n)^2 \zeta_c^{2n}$ on $[0, 1]$. -/
theorem representsHausdorffMoment_gp {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    TauCeti.RepresentsHausdorffMoment (gpUnitMeasure s p hs hp1 hps)
      (fun n ↦ (raneyCoeff s (p : ℤ) n : ℝ) ^ 2 * zetaC s ^ (2 * n)) := by
  rw [gpUnitMeasure_def]
  simpa only [pow_mul] using representsHausdorffMoment_map_scale_projIcc (sq_nonneg _)
    (by rw [tauS_sq_eq_inv_zetaC_sq, inv_mul_cancel₀ (pow_ne_zero 2 (zetaC_ne_zero hs))])
    (gpProbMeasure_compl_Icc_eq_zero hs hp1 hps) (integral_pow_gpProbMeasure hs hp1 hps)

/-- Complete monotonicity of the rescaled squared Raney sequence
$n \mapsto R_{s,p}(n)^2 \zeta_c^{2n}$ for `2 ≤ s` and `1 ≤ p ≤ s` (`\label{prop:mu-positive}`). -/
theorem isCompletelyMonotoneSeq_gp_scaled {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    TauCeti.IsCompletelyMonotoneSeq
      (fun n ↦ (raneyCoeff s (p : ℤ) n : ℝ) ^ 2 * zetaC s ^ (2 * n)) :=
  (representsHausdorffMoment_gp hs hp1 hps).isCompletelyMonotoneSeq

end PositivityInRange

end Papers.arxiv_2603_23424
