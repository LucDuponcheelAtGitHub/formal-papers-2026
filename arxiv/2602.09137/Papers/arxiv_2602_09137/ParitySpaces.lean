module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ChannelStokes.FourierMode
public import PaperLib.Analysis.PDE.ChannelStokes.FourierStrip

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Wall-Normal Parity Spaces, Sobolev Embeddings, and Orr–Sommerfeld Energy Inner Product

This module establishes the `L²(-1, 1; ℂ)` and Sobolev (`H₀¹`, `H₀²`) cross-sectional helper API,
wall-normal parity reflection `Π : f(y) ↦ f(-y)` on functions, Sobolev predicates, and `L²`,
continuous embeddings `H₀¹ ↪ L²` and `H₀² ↪ L²`, the Orr–Sommerfeld energy inner product
`⟨·,·⟩_{OS}`, and a coercive Riesz representation helper for weak elliptic/biharmonic solves.

## Main declarations

* `CrossSectionL2` and `H¹` / `H²` interval calculus helpers: `toCrossSectionL2`,
  `toCrossSectionL2_coeFn`, `crossSectionL2_isInL2`, `toCrossSectionL2_inner`,
  `crossSectionL2_inner_eq`, `toCrossSectionL2_norm_sq`, `crossSectionL2_norm_sq`,
  `existsUnique_riesz_coercive`.
* Wall-normal parity reflection (`y ↦ -y`): `reflectFun`, `deriv_reflectFun`, `deriv2_reflectFun`,
  `even_deriv_of_odd_complex`, `odd_deriv_of_even_complex`, `intervalIntegral_reflect`,
  `reflectFun_isInL2Interval`, `reflectFun_isInH1Interval`, `reflectFun_isInH1ZeroInterval`,
  `reflectFun_isInH2Interval`, `reflectFun_isInH2ZeroInterval`, `crossReflectL`, `h1ZeroReflectL`,
  `h2ZeroReflectL`.
* Sobolev embeddings & Orr–Sommerfeld energy inner product: `h1ZeroToCrossL2`,
  `h2ZeroToCrossL2`, `osEnergyInner`, `osEnergyInner_def`, `osEnergyInner_conj_symm`,
  `osEnergyInner_self`, `osEnergyInner_self_re_ge`.

## Source correspondence

* Appendix F (wall-normal parity operator `Π`) and Appendix H (Orr–Sommerfeld energy inner
  product) of Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović (`arXiv:2602.09137v3`).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE.ChannelStokes
public abbrev CrossSectionL2 : Type := PaperLib.Analysis.PDE.ChannelStokes.CrossSectionL2
end TauCeti.PDE.ChannelStokes

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: `L²` and `H¹₀` / `H²₀` Interval Helpers & Coercive Riesz Helper -/

section IntervalHelpers

lemma neg_one_le_one_channel : (-1 : ℝ) ≤ 1 := by norm_num

/-- Embed an `L²(-1, 1)` function into the canonical `CrossSectionL2` space. -/
def toCrossSectionL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

lemma toCrossSectionL2_coeFn {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (toCrossSectionL2 hf : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

lemma crossSectionL2_isInL2 (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.IsInL2Interval (-1) 1 (f : ℝ → ℂ) :=
  TauCeti.isInL2Interval_iff.2 (MeasureTheory.Lp.memLp f)

lemma toCrossSectionL2_inner {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ⟪toCrossSectionL2 hf, toCrossSectionL2 hg⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (f y) * g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one_channel,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [toCrossSectionL2_coeFn hf, toCrossSectionL2_coeFn hg] with y hfy hgy
  rw [hfy, hgy, RCLike.inner_apply', Complex.star_def]

lemma crossSectionL2_inner_eq (f g : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ⟪f, g⟫_ℂ = ∫ y in (-1 : ℝ)..1, star ((f : ℝ → ℂ) y) * (g : ℝ → ℂ) y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one_channel,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply', Complex.star_def]

lemma toCrossSectionL2_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖toCrossSectionL2 hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (toCrossSectionL2 hf), toCrossSectionL2_inner]
  have heq : (fun y ↦ star (f y) * f y) = fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

lemma crossSectionL2_norm_sq (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ‖f‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖(f : ℝ → ℂ) y‖ ^ 2 := by
  have h1 : toCrossSectionL2 (crossSectionL2_isInL2 f) = f :=
    MeasureTheory.Lp.ext (toCrossSectionL2_coeFn (crossSectionL2_isInL2 f))
  calc ‖f‖ ^ 2 = ‖toCrossSectionL2 (crossSectionL2_isInL2 f)‖ ^ 2 := by rw [h1]
    _ = ∫ y in (-1 : ℝ)..1, ‖(f : ℝ → ℂ) y‖ ^ 2 :=
      toCrossSectionL2_norm_sq (crossSectionL2_isInL2 f)

lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one_channel,
    intervalIntegral.integral_of_le neg_one_le_one_channel,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one_channel,
    intervalIntegral.integral_of_le neg_one_le_one_channel,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

lemma intervalIntegral_star_eq (f : ℝ → ℂ) :
    ∫ y in (-1 : ℝ)..1, star (f y) = star (∫ y in (-1 : ℝ)..1, f y) := by
  rw [intervalIntegral.integral_of_le neg_one_le_one_channel,
    intervalIntegral.integral_of_le neg_one_le_one_channel, Complex.star_def, integral_conj]

lemma norm_integral_mul_le_l2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ‖∫ y in (-1 : ℝ)..1, f y * g y‖ ≤
      Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (toCrossSectionL2 hf.star) (toCrossSectionL2 hg)
  rw [toCrossSectionL2_inner] at h1; simp only [star_star] at h1
  have hn1 : ‖toCrossSectionL2 hf.star‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), toCrossSectionL2_norm_sq]; simp only [norm_star]
  have hn2 : ‖toCrossSectionL2 hg‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), toCrossSectionL2_norm_sq]
  rwa [hn1, hn2] at h1

lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one_channel hf hg.star

lemma deriv_add_ae_of_isInH1 {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v) :
    deriv (u + v) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv u + deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one_channel,
    hv.ae_hasDerivAt neg_one_le_one_channel] with y hu' hv' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by
    rw [uIoc_of_le neg_one_le_one_channel]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).add (hv' hI)).deriv

lemma deriv_smul_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u)
    (c : ℂ) : deriv (c • u) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] c • deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one_channel] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by
    rw [uIoc_of_le neg_one_le_one_channel]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).const_smul c).deriv

private lemma derivWithin_Icc_eq_deriv_of_mem {u : ℝ → ℂ} {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    derivWithin u (Set.Icc (-1 : ℝ) 1) y = deriv u y :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_Icc_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (derivWithin u (Set.Icc (-1 : ℝ) 1)) y = deriv (deriv u) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦
      derivWithin_Icc_eq_deriv_of_mem ht

lemma deriv2_add_ae_of_isInH2 {u v : ℝ → ℂ}
    (hu : TauCeti.PDE.ChannelStokes.IsInH2Interval u)
    (hv : TauCeti.PDE.ChannelStokes.IsInH2Interval v) :
    deriv (deriv (u + v)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      deriv (deriv u) + deriv (deriv v) := by
  have h3 : EqOn (derivWithin (u + v) (Set.Icc (-1 : ℝ) 1))
      (derivWithin u (Set.Icc (-1 : ℝ) 1) + derivWithin v (Set.Icc (-1 : ℝ) 1))
      (Set.Icc (-1 : ℝ) 1) :=
    fun t ht ↦ ((hu.hasDerivWithinAt ht).add (hv.hasDerivWithinAt ht)).derivWithin
      (uniqueDiffOn_Icc (by norm_num) t ht)
  have h4 : deriv (derivWithin (u + v) (Set.Icc (-1 : ℝ) 1)) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      deriv (derivWithin u (Set.Icc (-1 : ℝ) 1)) +
        deriv (derivWithin v (Set.Icc (-1 : ℝ) 1)) :=
    (by rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ h3 (Ioo_subset_Icc_self ht)
      : deriv (derivWithin (u + v) (Set.Icc (-1 : ℝ) 1)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          deriv (derivWithin u (Set.Icc (-1 : ℝ) 1) +
            derivWithin v (Set.Icc (-1 : ℝ) 1))).trans (deriv_add_ae_of_isInH1 hu.2 hv.2)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h4 ⊢
  filter_upwards [h4] with y hy hyO
  simpa only [Pi.add_apply, deriv_derivWithin_Icc_eq_deriv2_of_mem hyO] using hy hyO

lemma deriv2_smul_ae_of_isInH2 {u : ℝ → ℂ}
    (hu : TauCeti.PDE.ChannelStokes.IsInH2Interval u) (c : ℂ) :
    deriv (deriv (c • u)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] c • deriv (deriv u) := by
  have h3 : EqOn (derivWithin (c • u) (Set.Icc (-1 : ℝ) 1))
      (c • derivWithin u (Set.Icc (-1 : ℝ) 1)) (Set.Icc (-1 : ℝ) 1) := fun t ht ↦
    ((hu.hasDerivWithinAt ht).const_smul c).derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
  have h4 : deriv (derivWithin (c • u) (Set.Icc (-1 : ℝ) 1)) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      c • deriv (derivWithin u (Set.Icc (-1 : ℝ) 1)) :=
    (by rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ h3 (Ioo_subset_Icc_self ht)
      : deriv (derivWithin (c • u) (Set.Icc (-1 : ℝ) 1)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          deriv (c • derivWithin u (Set.Icc (-1 : ℝ) 1))).trans (deriv_smul_ae_of_isInH1 hu.2 c)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h4 ⊢
  filter_upwards [h4] with y hy hyO
  simpa only [Pi.smul_apply, deriv_derivWithin_Icc_eq_deriv2_of_mem hyO] using hy hyO

lemma toCrossSectionL2_add_of_ae {f g h : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g)
    (hh : TauCeti.IsInL2Interval (-1) 1 h)
    (hae : h =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] f + g) :
    toCrossSectionL2 hh = toCrossSectionL2 hf + toCrossSectionL2 hg := by
  apply MeasureTheory.Lp.ext
  filter_upwards [toCrossSectionL2_coeFn hh,
    MeasureTheory.Lp.coeFn_add (toCrossSectionL2 hf) (toCrossSectionL2 hg),
    toCrossSectionL2_coeFn hf, toCrossSectionL2_coeFn hg, hae] with y h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]; exact h5

lemma toCrossSectionL2_smul_of_ae {f h : ℝ → ℂ} (c : ℂ)
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hh : TauCeti.IsInL2Interval (-1) 1 h)
    (hae : h =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] c • f) :
    toCrossSectionL2 hh = c • toCrossSectionL2 hf := by
  apply MeasureTheory.Lp.ext
  filter_upwards [toCrossSectionL2_coeFn hh,
    MeasureTheory.Lp.coeFn_smul c (toCrossSectionL2 hf),
    toCrossSectionL2_coeFn hf, hae] with y h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]; exact h4

/-- Lax–Milgram / Riesz existence and uniqueness for symmetric coercive bounded maps `T : H →L[ℂ] E`
satisfying `‖u‖ ≤ ‖T u‖`. -/
lemma existsUnique_riesz_coercive {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : H →L[ℂ] E) (hcoerc : ∀ u : H, ‖u‖ ≤ ‖T u‖) (ℓ : H →L[ℂ] ℂ) :
    ∃! u : H, ∀ v : H, ⟪T u, T v⟫_ℂ = ℓ v := by
  have hanti : AntilipschitzWith 1 T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun u ↦ by
      simpa only [NNReal.coe_one, one_mul] using hcoerc u
  have hT_ui : IsUniformInducing T := hanti.isUniformInducing T.uniformContinuous
  have hT_inj : Function.Injective T := hanti.injective
  let S : Submodule ℂ E := LinearMap.range T.toLinearMap
  have hS_comp : IsComplete (S : Set E) := hT_ui.isComplete_range
  have : CompleteSpace S := hS_comp.completeSpace_coe
  let e_lin : H ≃ₗ[ℂ] S := LinearEquiv.ofInjective T.toLinearMap hT_inj
  let e : H ≃L[ℂ] S :=
    LinearEquiv.toContinuousLinearEquivOfBounds e_lin ‖T‖ 1
      (fun x ↦ by change ‖T x‖ ≤ ‖T‖ * ‖x‖; exact T.le_opNorm x)
      (fun y ↦ by
        obtain ⟨x, hx⟩ := y.2
        have heq : e_lin.symm y = x := e_lin.symm_apply_eq.2 (Subtype.ext hx.symm)
        rw [heq, one_mul]
        refine (hcoerc x).trans ?_
        have hxy : T x = (y : E) := hx
        change ‖T x‖ ≤ ‖(y : E)‖
        rw [hxy])
  let ℓS : StrongDual ℂ S := ℓ.comp (e.symm : S →L[ℂ] H)
  let z : S := (InnerProductSpace.toDual ℂ S).symm ℓS
  refine ⟨e.symm z, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := e v) (y := ℓS)
    change ⟪z, e v⟫_ℂ = ℓS (e v) at h1
    have hez : T (e.symm z) = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
    change ⟪z.1, (e v).1⟫_ℂ = _ at h1
    rw [← hez, show (e v).1 = T v from rfl] at h1
    simpa only [ℓS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply] using h1
  · have huniq : e u' = z := by
      apply ext_inner_right ℂ
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      have h1 := hu' v
      have h2 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := e v) (y := ℓS)
      change ⟪z, e v⟫_ℂ = ℓS (e v) at h2
      have hℓv : ℓS (e v) = ℓ v := by
        simp only [ℓS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          e.symm_apply_apply]
      have hinner : ⟪e u', e v⟫_ℂ = ⟪T u', T v⟫_ℂ := rfl
      rw [hinner, h1, ← hℓv, ← h2]
    exact e.injective (huniq.trans (e.apply_symm_apply z).symm)

end IntervalHelpers

/-! ### Section 2: Wall-Normal Reflection `y ↦ -y` and Parity Invariance -/

section ReflectionAndParity

/-- Wall-normal parity reflection `(Π f)(y) := f(-y)` on `ℝ → α`. -/
def reflectFun {α : Type*} (f : ℝ → α) (y : ℝ) : α :=
  f (-y)

@[simp, grind =]
theorem reflectFun_apply {α : Type*} (f : ℝ → α) (y : ℝ) :
    reflectFun f y = f (-y) := rfl

@[simp]
theorem reflectFun_reflectFun {α : Type*} (f : ℝ → α) :
    reflectFun (reflectFun f) = f := by
  ext y; simp

theorem even_iff_reflectFun {α : Type*} (f : ℝ → α) :
    Function.Even f ↔ reflectFun f = f := by
  simp only [Function.Even, funext_iff, reflectFun_apply, eq_comm]

theorem odd_iff_reflectFun {α : Type*} [InvolutiveNeg α] (f : ℝ → α) :
    Function.Odd f ↔ reflectFun f = -f := by
  simp only [Function.Odd, funext_iff, reflectFun_apply, Pi.neg_apply]

theorem deriv_reflectFun (f : ℝ → ℂ) (y : ℝ) :
    deriv (reflectFun f) y = -deriv f (-y) := by
  change deriv (fun s ↦ f (-s)) y = -deriv f (-y)
  exact deriv_comp_neg f y

theorem deriv2_reflectFun (f : ℝ → ℂ) (y : ℝ) :
    deriv (deriv (reflectFun f)) y = deriv (deriv f) (-y) := by
  have h1 : deriv (reflectFun f) = fun s ↦ -deriv f (-s) := funext (deriv_reflectFun f)
  rw [h1]
  have h2 : (fun s : ℝ ↦ -deriv f (-s)) = -reflectFun (deriv f) := rfl
  rw [h2, deriv.neg, deriv_reflectFun, neg_neg]

theorem even_deriv_of_odd_complex {f : ℝ → ℂ} (hf : Function.Odd f) :
    Function.Even (deriv f) := fun y ↦ by
  have h1 : reflectFun f = fun s ↦ -f s := (odd_iff_reflectFun f).1 hf
  have h2 : deriv (reflectFun f) y = -deriv f y := by rw [h1]; exact deriv.neg
  rw [deriv_reflectFun] at h2
  exact neg_inj.1 h2

theorem odd_deriv_of_even_complex {f : ℝ → ℂ} (hf : Function.Even f) :
    Function.Odd (deriv f) := fun y ↦ by
  have h1 : reflectFun f = f := (even_iff_reflectFun f).1 hf
  have h2 : deriv (reflectFun f) y = deriv f y := by rw [h1]
  rw [deriv_reflectFun] at h2
  exact neg_eq_iff_eq_neg.1 h2

theorem intervalIntegral_reflect (f : ℝ → ℂ) :
    ∫ y in (-1 : ℝ)..1, reflectFun f y = ∫ y in (-1 : ℝ)..1, f y := by
  simp [reflectFun]

theorem measurePreserving_neg_Ioo :
    MeasurePreserving (fun y : ℝ ↦ -y) (volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (fun y : ℝ ↦ -y) ⁻¹' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simpa only [hpre] using hmp.restrict_preimage (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo

theorem reflectFun_isInL2Interval {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    TauCeti.IsInL2Interval (-1) 1 (reflectFun f) := by
  rw [TauCeti.isInL2Interval_iff] at hf ⊢
  exact hf.comp_measurePreserving measurePreserving_neg_Ioo

theorem reflectFun_isInH1Interval {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    TauCeti.IsInH1Interval (-1) 1 (reflectFun u) := by
  have hmem : MemLp (fun y ↦ -deriv u (-y)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    have h1 := TauCeti.isInL2Interval_iff.2 hu.memLp_deriv
    exact TauCeti.isInL2Interval_iff.1 (reflectFun_isInL2Interval h1).neg
  refine TauCeti.isInH1Interval_of_integral_eq_sub ?_ hmem ?_
  · exact hu.continuousOn.comp continuous_neg.continuousOn fun y hy ↦ by
      simp only [Set.mem_Icc] at hy ⊢; constructor <;> linarith [hy.1, hy.2]
  · intro t ht
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg (deriv u) (a := -1) (b := t), neg_neg,
      hu.integral_deriv_eq_sub ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by norm_num, by norm_num⟩]
    simp [reflectFun]

theorem reflectFun_isInH1ZeroInterval {u : ℝ → ℂ} (hu : TauCeti.IsInH1ZeroInterval (-1) 1 u) :
    TauCeti.IsInH1ZeroInterval (-1) 1 (reflectFun u) :=
  TauCeti.isInH1ZeroInterval_iff.2
    ⟨reflectFun_isInH1Interval hu.isInH1Interval, by simp [hu.right_eq_zero],
      by simp [hu.left_eq_zero]⟩

theorem reflectFun_isInH2Interval {u : ℝ → ℂ} (hu : TauCeti.PDE.ChannelStokes.IsInH2Interval u) :
    TauCeti.PDE.ChannelStokes.IsInH2Interval (reflectFun u) ∧
      EqOn (derivWithin (reflectFun u) (Set.Icc (-1 : ℝ) 1))
        (-reflectFun (derivWithin u (Set.Icc (-1 : ℝ) 1))) (Set.Icc (-1 : ℝ) 1) := by
  refine TauCeti.PDE.ChannelStokes.isInH2Interval_of_deriv_ae_eq
    (reflectFun_isInH1Interval hu.1) (reflectFun_isInH1Interval hu.2).neg ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun y hy ↦ ?_
  have hmy : -y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp only [Pi.neg_apply, reflectFun_apply, deriv_reflectFun,
    derivWithin_Icc_eq_deriv_of_mem hmy]

theorem reflectFun_isInH2ZeroInterval {u : ℝ → ℂ}
    (hu : TauCeti.PDE.ChannelStokes.IsInH2ZeroInterval u) :
    TauCeti.PDE.ChannelStokes.IsInH2ZeroInterval (reflectFun u) := by
  obtain ⟨h2, heq⟩ := reflectFun_isInH2Interval hu.1
  refine ⟨h2, by simp [hu.2.2.1], by simp [hu.2.1], ?_, ?_⟩
  · rw [heq ⟨le_rfl, neg_one_le_one_channel⟩]
    simp [reflectFun, hu.isInH1ZeroInterval_derivWithin.right_eq_zero]
  · rw [heq ⟨neg_one_le_one_channel, le_rfl⟩]
    simp [reflectFun, hu.isInH1ZeroInterval_derivWithin.left_eq_zero]

/-- Unitary parity reflection `Π` on `CrossSectionL2 = L²(-1, 1; ℂ)`. -/
def crossReflectL :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y : ℝ ↦ -y)
    measurePreserving_neg_Ioo).toContinuousLinearMap

theorem crossReflectL_coeFn (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (crossReflectL f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      reflectFun (f : ℝ → ℂ) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_neg_Ioo

theorem crossReflectL_toCrossSectionL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    crossReflectL (toCrossSectionL2 hf) = toCrossSectionL2 (reflectFun_isInL2Interval hf) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [crossReflectL_coeFn (toCrossSectionL2 hf),
    toCrossSectionL2_coeFn (reflectFun_isInL2Interval hf),
    measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (toCrossSectionL2_coeFn hf)]
    with y h1 h2 h3
  rw [h1, h2]
  exact h3

theorem crossReflectL_involutive (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    crossReflectL (crossReflectL f) = f := by
  apply MeasureTheory.Lp.ext
  have h1 := crossReflectL_coeFn (crossReflectL f)
  have h2 := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (crossReflectL_coeFn f)
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, reflectFun_apply]
  simpa [reflectFun_apply, neg_neg] using hy2

theorem crossReflectL_norm (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ‖crossReflectL f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y : ℝ ↦ -y) measurePreserving_neg_Ioo).norm_map f

theorem crossReflectL_inner (f g : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ⟪crossReflectL f, g⟫_ℂ = ⟪f, crossReflectL g⟫_ℂ := by
  have h1 : ⟪crossReflectL (crossReflectL f), crossReflectL g⟫_ℂ = ⟪crossReflectL f, g⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun y : ℝ ↦ -y) measurePreserving_neg_Ioo).inner_map_map
      (crossReflectL f) g
  rw [crossReflectL_involutive] at h1
  exact h1.symm

/-- Parity reflection `Π` on `H₀¹(-1, 1; ℂ)` as a bounded linear operator. -/
def h1ZeroReflectL :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨reflectFun u.1, reflectFun_isInH1ZeroInterval u.2, fun y hy ↦ by
         apply u.3 (-y)
         intro hm; exact hy ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex)
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply,
        TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]
      refine le_of_eq ?_
      change ∫ y in (-1 : ℝ)..1, ‖deriv (reflectFun u.1) y‖ ^ 2 = _
      have heq : (fun y ↦ ‖deriv (reflectFun u.1) y‖ ^ 2) =
          fun y ↦ ‖deriv u.1 (-y)‖ ^ 2 := funext fun y ↦ by
        simp [deriv_reflectFun]
      rw [heq]
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg
        (fun s ↦ ‖deriv u.1 s‖ ^ 2) (a := -1) (b := 1)

@[simp, grind =]
theorem h1ZeroReflectL_apply_val (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    (h1ZeroReflectL u).1 = reflectFun u.1 := rfl

/-- Parity reflection `Π` on `H₀²(-1, 1; ℂ)` as a bounded linear operator. -/
def h2ZeroReflectL :
    TauCeti.PDE.ChannelStokes.H2ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.H2ZeroComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨reflectFun u.1, reflectFun_isInH2ZeroInterval u.2, fun y hy ↦ by
         apply u.3 (-y)
         intro hm; exact hy ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      TauCeti.PDE.ChannelStokes.H2ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H2ZeroComplex)
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        TauCeti.PDE.ChannelStokes.h2ZeroComplex_norm_sq_apply,
        TauCeti.PDE.ChannelStokes.h2ZeroComplex_norm_sq_apply]
      refine le_of_eq ?_
      change ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (reflectFun u.1)) y‖ ^ 2 = _
      have heq : (fun y ↦ ‖deriv (deriv (reflectFun u.1)) y‖ ^ 2) =
          fun y ↦ ‖deriv (deriv u.1) (-y)‖ ^ 2 := funext fun y ↦ by
        simp [deriv2_reflectFun]
      rw [heq]
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg
        (fun s ↦ ‖deriv (deriv u.1) s‖ ^ 2) (a := -1) (b := 1)

@[simp, grind =]
theorem h2ZeroReflectL_apply_val (u : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    (h2ZeroReflectL u).1 = reflectFun u.1 := rfl

end ReflectionAndParity

/-! ### Section 3: Embeddings & Orr–Sommerfeld Energy Inner Product -/

section EmbeddingsAndOSEnergy

/-- Continuous embedding `H₀¹(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)` with operator norm `≤ 1`. -/
def h1ZeroToCrossL2 :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ toCrossSectionL2 u.2.isInH1Interval.isInL2Interval
       map_add' := fun u v ↦ toCrossSectionL2_add_of_ae u.2.isInH1Interval.isInL2Interval
         v.2.isInH1Interval.isInL2Interval (u + v).2.isInH1Interval.isInL2Interval
         (EventuallyEq.of_eq rfl)
       map_smul' := fun c u ↦ toCrossSectionL2_smul_of_ae c u.2.isInH1Interval.isInL2Interval
         (c • u).2.isInH1Interval.isInL2Interval (EventuallyEq.of_eq rfl) } :
      TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2)
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [toCrossSectionL2_norm_sq, TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]
      exact TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv_sq_of_h1Zero u.2

theorem h1ZeroToCrossL2_coeFn (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    (h1ZeroToCrossL2 u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] u.1 :=
  toCrossSectionL2_coeFn u.2.isInH1Interval.isInL2Interval

theorem h1ZeroToCrossL2_reflect (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    crossReflectL (h1ZeroToCrossL2 u) = h1ZeroToCrossL2 (h1ZeroReflectL u) :=
  crossReflectL_toCrossSectionL2 u.2.isInH1Interval.isInL2Interval

/-- Continuous embedding `H₀²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)` with operator norm `≤ 1`. -/
def h2ZeroToCrossL2 :
    TauCeti.PDE.ChannelStokes.H2ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  h1ZeroToCrossL2.comp TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL

theorem h2ZeroToCrossL2_coeFn (u : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    (h2ZeroToCrossL2 u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] u.1 :=
  h1ZeroToCrossL2_coeFn (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL u)

theorem h2ZeroToCrossL2_reflect (u : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    crossReflectL (h2ZeroToCrossL2 u) = h2ZeroToCrossL2 (h2ZeroReflectL u) :=
  h1ZeroToCrossL2_reflect (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL u)

/-- Orr–Sommerfeld energy inner product `⟨u, v⟩_{OS} := ∫_{-1}^1 (ū' v' + ξ² ū v)` (`App. H`).
-/
def osEnergyInner (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) : ℂ :=
  ∫ y in (-1 : ℝ)..1,
    (star (deriv u.1 y) * deriv v.1 y + (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 y))

/-- Definitional unfolding of `osEnergyInner`. -/
lemma osEnergyInner_def (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osEnergyInner ξ u v = ∫ y in (-1 : ℝ)..1,
      (star (deriv u.1 y) * deriv v.1 y + (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 y)) := rfl

theorem osEnergyInner_conj_symm (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    star (osEnergyInner ξ u v) = osEnergyInner ξ v u := by
  rw [osEnergyInner_def, ← intervalIntegral_star_eq, osEnergyInner_def]
  refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
  simp only [star_add, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

theorem osEnergyInner_self (ξ : ℝ) (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osEnergyInner ξ u u =
      ((∫ y in (-1 : ℝ)..1, (‖deriv u.1 y‖ ^ 2 + ξ ^ 2 * ‖u.1 y‖ ^ 2) : ℝ) : ℂ) := by
  rw [osEnergyInner_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul']
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

theorem osEnergyInner_self_re_ge (ξ : ℝ) (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ‖u‖ ^ 2 ≤ (osEnergyInner ξ u u).re := by
  rw [osEnergyInner_self, Complex.ofReal_re,
    TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]
  have hd : IntervalIntegrable (fun y ↦ ‖deriv u.1 y‖ ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)).2
  have hu : IntervalIntegrable (fun y ↦ ξ ^ 2 * ‖u.1 y‖ ^ 2) volume (-1) 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        u.2.isInH1Interval.isInL2Interval).2).const_mul _
  rw [intervalIntegral.integral_add hd hu]
  have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 2 * ‖u.1 y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one_channel fun _ _ ↦ by positivity
  linarith

end EmbeddingsAndOSEnergy

end Papers.arxiv_2602_09137

end
