module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.NevanlinnaBoundary
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The Contact-Selector Estimate

This module formalizes the contact-selector estimate and its sharpness from
Paata Ivanisvili's paper *"The Hayman--Wu constant is $\pi^2$"* (`arXiv:2608.12844`):

1. **Contact selectors and kernel lower bounds**: `IsContactSelector`, infinite Lebesgue measure
   (`volume_eq_top_of_isContactSelector`), divergence at `t = 0`
   (`lintegral_inv_sq_eq_top_of_isContactSelector`), and the Cauchy-type lower bound
   `∫_E (x - t)⁻² dx ≥ |t|⁻¹` (`lintegral_inv_sub_sq_ge_of_isContactSelector`), together with the
   Tonelli comparison for Nevanlinna boundary derivatives
   (`lintegral_nevanlinnaDeriv_imag_le_selector`).
2. **Upper half-plane Blaschke factor**: `upperHalfPlaneBlaschke`, the Schwarz majorization
   `‖F z‖ ≤ ‖B_a z‖` (`norm_le_norm_upperHalfPlaneBlaschke`), and the exact vertical and
   selector-boundary bounds (`lintegral_deriv_upperHalfPlaneBlaschke_le`).
3. **Contact-selector estimate**: `contact_selector_estimate_of_isOpen`,
   `contact_selector_estimate_of_iUnion`, and `contact_selector_estimate`.
4. **Sharpness**: `selector_sharpness_imag_lintegral`, `selector_sharpness_boundary_lintegral`,
   `selector_sharpness_tendsto`, and `selector_sharpness` for `B_{u + iv}` on `(-∞, 0)`.

## Main declarations

* `Papers.«arxiv-2608.12844».IsContactSelector`: a.e. selector condition on `(0, ∞)`.
* `Papers.«arxiv-2608.12844».IsOpenInterval`: nonempty open connected subset of `ℝ`.
* `Papers.«arxiv-2608.12844».volume_eq_top_of_isContactSelector`: infinite Lebesgue measure of a
  measurable contact selector.
* `Papers.«arxiv-2608.12844».contact_selector_estimate_of_isOpen`,
  `Papers.«arxiv-2608.12844».contact_selector_estimate_of_iUnion`,
  `Papers.«arxiv-2608.12844».contact_selector_estimate`: the contact-selector gradient integral
  estimate `∫₀^∞ |F'(iy)| dy ≤ (π / 2) ∫_E |F'(x)| dx`.
* `Papers.«arxiv-2608.12844».selector_sharpness`: exact integrals and asymptotic sharpness ratio
  `π / 2` for `B_{u + i}` on `(-∞, 0)`.

## Source correspondence

Corresponds to Section 2 of `S-V3.tex`:
* `\label{lem:selector}`: `contact_selector_estimate_of_isOpen`,
  `contact_selector_estimate_of_iUnion`, `contact_selector_estimate`.
* `\label{rem:sharpness}`: `selector_sharpness_imag_lintegral`,
  `selector_sharpness_boundary_lintegral`, `selector_sharpness_tendsto`, `selector_sharpness`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Contact selectors, open intervals, and kernel lower bounds -/

/-- A subset `E ⊆ ℝ` is a **contact selector** if for Lebesgue-almost every `x > 0`, exactly one
of `x` and `-x` lies in `E`. -/
def IsContactSelector (E : Set ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), (x ∈ E ∧ -x ∉ E) ∨ (-x ∈ E ∧ x ∉ E)

/-- Definitional unfolding of `IsContactSelector`. -/
theorem isContactSelector_def (E : Set ℝ) :
    IsContactSelector E ↔
      ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), (x ∈ E ∧ -x ∉ E) ∨ (-x ∈ E ∧ x ∉ E) := by
  rfl

/-- Characterization of `IsContactSelector` in terms of exclusive disjunction `Xor`. -/
@[simp, grind =]
theorem isContactSelector_iff (E : Set ℝ) :
    IsContactSelector E ↔
      ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), Xor (x ∈ E) (-x ∈ E) := by
  rfl

/-- The negative half-line `(-∞, 0)` is a contact selector. -/
theorem isContactSelector_Iio : IsContactSelector (Set.Iio (0 : ℝ)) := by
  rw [isContactSelector_def, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun x hx => Or.inr ⟨by simpa using hx, by simpa using hx.le⟩

/-- The positive half-line `(0, ∞)` is a contact selector. -/
theorem isContactSelector_Ioi : IsContactSelector (Set.Ioi (0 : ℝ)) := by
  rw [isContactSelector_def, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun x hx => Or.inl ⟨hx, by simpa using hx.le⟩

/-- An **open interval** in `ℝ` (possibly unbounded) is a nonempty open preconnected subset. -/
def IsOpenInterval (J : Set ℝ) : Prop :=
  J.Nonempty ∧ IsOpen J ∧ IsPreconnected J

/-- Definitional unfolding of `IsOpenInterval`. -/
theorem isOpenInterval_def (J : Set ℝ) :
    IsOpenInterval J ↔ J.Nonempty ∧ IsOpen J ∧ IsPreconnected J := by
  rfl

/-- Characterization of `IsOpenInterval`. -/
@[simp, grind =]
theorem isOpenInterval_iff (J : Set ℝ) :
    IsOpenInterval J ↔ J.Nonempty ∧ IsOpen J ∧ IsPreconnected J := by
  rw [IsOpenInterval]

/-- A subset of `ℝ` is an `IsOpenInterval` iff it has one of the four explicit open interval
forms `(a, b)` with `a < b`, `(a, ∞)`, `(-∞, b)`, or `ℝ`. -/
theorem isOpenInterval_iff_intervals (J : Set ℝ) :
    IsOpenInterval J ↔
      (∃ a b : ℝ, a < b ∧ J = Set.Ioo a b) ∨ (∃ a : ℝ, J = Set.Ioi a) ∨
        (∃ b : ℝ, J = Set.Iio b) ∨ J = Set.univ := by
  constructor
  · rintro ⟨hne, hopen, hconn⟩
    have hord : J.OrdConnected := isPreconnected_iff_ordConnected.mp hconn
    have hInf : BddBelow J → ∀ x ∈ J, sInf J < x := fun hbl x hx => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hmem := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith :
        x - δ / 2 ∈ Metric.ball x δ)
      linarith [csInf_le hbl hmem]
    have hSup : BddAbove J → ∀ x ∈ J, x < sSup J := fun hbu x hx => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hmem := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith :
        x + δ / 2 ∈ Metric.ball x δ)
      linarith [le_csSup hbu hmem]
    by_cases hbl : BddBelow J <;> by_cases hbu : BddAbove J
    · have hne' := hne
      obtain ⟨x₀, hx₀⟩ := hne'
      refine Or.inl ⟨sInf J, sSup J, (hInf hbl x₀ hx₀).trans (hSup hbu x₀ hx₀),
        Set.eq_of_subset_of_subset (fun x hx => ⟨hInf hbl x hx, hSup hbu x hx⟩) ?_⟩
      rintro x ⟨hx1, hx2⟩
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx1
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hne hx2
      exact hord.out hy hz ⟨hyx.le, hxz.le⟩
    · refine Or.inr (Or.inl ⟨sInf J, Set.eq_of_subset_of_subset (hInf hbl) fun x hx => ?_⟩)
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
      obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.mp hbu x
      exact hord.out hy hz ⟨hyx.le, hxz.le⟩
    · refine Or.inr (Or.inr (Or.inl ⟨sSup J, Set.eq_of_subset_of_subset (hSup hbu) fun x hx => ?_⟩))
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hbl x
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hne hx
      exact hord.out hy hz ⟨hyx.le, hxz.le⟩
    · refine Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun x => ?_)))
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hbl x
      obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.mp hbu x
      exact hord.out hy hz ⟨hyx.le, hxz.le⟩
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl)
    · exact ⟨nonempty_Ioo.mpr hab, isOpen_Ioo, isPreconnected_Ioo⟩
    · exact ⟨nonempty_Ioi, isOpen_Ioi, isPreconnected_Ioi⟩
    · exact ⟨nonempty_Iio, isOpen_Iio, isPreconnected_Iio⟩
    · exact ⟨⟨0, trivial⟩, isOpen_univ, isPreconnected_univ⟩

/-- The negative half-line `(-∞, b)` is an open interval. -/
theorem isOpenInterval_Iio (b : ℝ) : IsOpenInterval (Set.Iio b) :=
  ⟨nonempty_Iio, isOpen_Iio, isPreconnected_Iio⟩

/-- The positive half-line `(a, ∞)` is an open interval. -/
theorem isOpenInterval_Ioi (a : ℝ) : IsOpenInterval (Set.Ioi a) :=
  ⟨nonempty_Ioi, isOpen_Ioi, isPreconnected_Ioi⟩

/-- A nonempty bounded open interval `(a, b)` is an open interval. -/
theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) : IsOpenInterval (Set.Ioo a b) :=
  ⟨nonempty_Ioo.mpr hab, isOpen_Ioo, isPreconnected_Ioo⟩

/-- Every measurable contact selector has infinite Lebesgue measure. -/
theorem volume_eq_top_of_isContactSelector {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) : volume E = ⊤ := by
  let A : Set ℝ := E ∩ Set.Ioi 0
  let B : Set ℝ := (Neg.neg ⁻¹' E) ∩ Set.Ioi 0
  have hcov : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ∈ A ∪ B := by
    filter_upwards [hE, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    rcases hx with ⟨hxE, _⟩ | ⟨hnxE, _⟩
    · exact Or.inl ⟨hxE, hx0⟩
    · exact Or.inr ⟨hnxE, hx0⟩
  have hIoi : (volume.restrict (Set.Ioi (0 : ℝ))) (A ∪ B) = volume (Set.Ioi (0 : ℝ)) := by
    have hAm : MeasurableSet A := hEm.inter measurableSet_Ioi
    have hBm : MeasurableSet B := (hEm.preimage measurable_neg).inter measurableSet_Ioi
    have hsum := measure_add_measure_compl (μ := volume.restrict (Set.Ioi (0 : ℝ))) (hAm.union hBm)
    have hnull : (volume.restrict (Set.Ioi (0 : ℝ))) (A ∪ B)ᶜ = 0 := ae_iff.mp hcov
    rw [hnull, add_zero, Measure.restrict_apply_univ] at hsum
    exact hsum
  have htop : (⊤ : ℝ≥0∞) ≤ volume A + volume B := by
    calc
      (⊤ : ℝ≥0∞) = volume (Set.Ioi (0 : ℝ)) := Real.volume_Ioi.symm
      _ = (volume.restrict (Set.Ioi (0 : ℝ))) (A ∪ B) := hIoi.symm
      _ ≤ volume (A ∪ B) := Measure.restrict_le_self _
      _ ≤ volume A + volume B := measure_union_le A B
  have hAle : volume A ≤ volume E := measure_mono Set.inter_subset_left
  have hBle : volume B ≤ volume E :=
    (measure_mono Set.inter_subset_left).trans_eq
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hEm.nullMeasurableSet)
  rcases ENNReal.add_eq_top.mp (top_le_iff.mp (htop.trans (add_le_add hAle hBle))) with h | h <;>
    exact h

/-- Decomposition lower bound for any nonnegative measurable integrand on a contact selector `E`:
`∫⁻ x in E, f x ≥ ∫⁻ x in Ioi 0, min (f x) (f (-x))`. -/
private theorem lintegral_min_neg_le_setLIntegral_of_isContactSelector {E : Set ℝ}
    (hE : IsContactSelector E) (hEm : MeasurableSet E) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in Set.Ioi (0 : ℝ), min (f x) (f (-x)) ≤ ∫⁻ x in E, f x := by
  have hdisj : Disjoint (E ∩ Set.Ioi (0 : ℝ)) (E ∩ Set.Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => lt_asymm hx2.2 hx1.2
  have hsplit : (∫⁻ x in E ∩ Set.Ioi 0, f x) + ∫⁻ x in E ∩ Set.Iio 0, f x ≤ ∫⁻ x in E, f x :=
    (lintegral_union (μ := volume) (f := f) (hEm.inter measurableSet_Iio) hdisj).symm.trans_le
      (lintegral_mono_set (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
  have hneg_eq : ∫⁻ x in E ∩ Set.Iio 0, f x =
      ∫⁻ x in (Neg.neg ⁻¹' E) ∩ Set.Ioi 0, f (-x) := by
    have hpre : E ∩ Set.Iio (0 : ℝ) = Neg.neg ⁻¹' ((Neg.neg ⁻¹' E) ∩ Set.Ioi 0) := by ext x; simp
    rw [hpre]
    simpa only [neg_neg] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ => f (-y))
        ((Neg.neg ⁻¹' E) ∩ Set.Ioi 0)
  have h1 : ∫⁻ x in E ∩ Set.Ioi 0, f x = ∫⁻ x in Set.Ioi (0 : ℝ), E.indicator f x := by
    rw [← Measure.restrict_restrict hEm]
    exact (lintegral_indicator (μ := volume.restrict (Set.Ioi (0 : ℝ))) hEm f).symm
  have h2 : ∫⁻ x in (Neg.neg ⁻¹' E) ∩ Set.Ioi 0, f (-x) =
      ∫⁻ x in Set.Ioi (0 : ℝ), (Neg.neg ⁻¹' E).indicator (fun y => f (-y)) x := by
    rw [← Measure.restrict_restrict (hEm.preimage measurable_neg)]
    exact (lintegral_indicator (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (hEm.preimage measurable_neg) (fun y => f (-y))).symm
  have h_eq : (∫⁻ x in E ∩ Set.Ioi 0, f x) + ∫⁻ x in E ∩ Set.Iio 0, f x =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        (E.indicator f x + (Neg.neg ⁻¹' E).indicator (fun y => f (-y)) x) := by
    rw [hneg_eq, h1, h2]
    exact (lintegral_add_left (μ := volume.restrict (Set.Ioi (0 : ℝ))) (hf.indicator hEm)
      (fun x => (Neg.neg ⁻¹' E).indicator (fun y => f (-y)) x)).symm
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      min (f x) (f (-x)) ≤ E.indicator f x + (Neg.neg ⁻¹' E).indicator (fun y => f (-y)) x := by
    filter_upwards [hE] with x hx
    rcases hx with ⟨hxE, hnxE⟩ | ⟨hnxE, hxE⟩ <;> simp [hxE, hnxE]
  exact ((lintegral_mono_ae hae).trans_eq h_eq.symm).trans hsplit

/-- Integral of `x ↦ (x ^ 2)⁻¹` on `(0, ∞)` is infinite. -/
private theorem lintegral_Ioi_inv_sq_eq_top :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ 2)⁻¹ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (c.toReal + 1)
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 0 ≤ c.toReal := ENNReal.toReal_nonneg; linarith
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have ha0 : 0 < a := inv_pos.mpr hnpos
  have ha1 : a < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hderiv : ∀ x ∈ Set.uIcc a 1, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := fun x hx => by
    rw [Set.uIcc_of_le ha1.le] at hx
    exact ((hasDerivAt_inv (ha0.trans_le hx.1).ne').neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume a 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha1.le]
    exact (continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ha0.trans_le hx.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le ha1.le,
    show -(1 : ℝ)⁻¹ - -a⁻¹ = (n : ℝ) by simp only [a, inv_one, inv_inv]; ring] at hftc
  have hl : ENNReal.ofReal (n : ℝ) ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ 2)⁻¹ := by
    rw [← hftc, ofReal_integral_eq_lintegral_ofReal hint.1
      (Eventually.of_forall fun _ => by positivity)]
    exact lintegral_mono_set fun x hx => ha0.trans hx.1
  have hclt : c < ENNReal.ofReal (n : ℝ) := by
    rw [← ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_lt_ofReal_iff hn_pos]
    linarith
  exact hclt.trans_le hl

/-- At `t = 0`, the kernel integral `∫_E x⁻² dx` over any measurable contact selector `E` is
infinite. -/
theorem lintegral_inv_sq_eq_top_of_isContactSelector {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) :
    ∫⁻ x in E, ENNReal.ofReal (x ^ 2)⁻¹ = ⊤ := by
  have hmin := lintegral_min_neg_le_setLIntegral_of_isContactSelector hE hEm
    (fun x : ℝ => ENNReal.ofReal (x ^ 2)⁻¹) (by fun_prop)
  have heq : (fun x : ℝ => min (ENNReal.ofReal (x ^ 2)⁻¹) (ENNReal.ofReal ((-x) ^ 2)⁻¹)) =
      fun x : ℝ => ENNReal.ofReal (x ^ 2)⁻¹ := by ext x; simp
  rw [heq, lintegral_Ioi_inv_sq_eq_top] at hmin
  exact top_unique hmin

/-- Integral of `x ↦ ((x + a) ^ 2)⁻¹` over `(0, ∞)` equals `a⁻¹` for `a > 0`. -/
private theorem lintegral_Ioi_inv_add_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((x + a) ^ 2)⁻¹ = ENNReal.ofReal a⁻¹ := by
  let g : ℝ → ℝ := fun x => -(x + a)⁻¹
  have hg : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g ((x + a) ^ 2)⁻¹ x := fun x hx => by
    have hadd : HasDerivAt (fun t : ℝ => t + a) 1 x := (hasDerivAt_id x).add_const a
    exact (((hasDerivAt_inv (by linarith [Set.mem_Ici.mp hx])).comp x hadd).neg).congr_deriv
      (by ring)
  have htend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      (tendsto_id.atTop_add tendsto_const_nhds)).neg
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ((x + a) ^ 2)⁻¹ := fun _ _ => by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hg hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hg hnonneg htend
  rw [show 0 - g 0 = a⁻¹ by simp [g]] at hval
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => by positivity)]

/-- For every `t ≠ 0`, any measurable contact selector `E` satisfies `∫_E (x - t)⁻² dx ≥ |t|⁻¹`. -/
theorem lintegral_inv_sub_sq_ge_of_isContactSelector {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) {t : ℝ} (ht : t ≠ 0) :
    ENNReal.ofReal (|t|⁻¹) ≤ ∫⁻ x in E, ENNReal.ofReal ((x - t) ^ 2)⁻¹ := by
  have hmin := lintegral_min_neg_le_setLIntegral_of_isContactSelector hE hEm
    (fun x : ℝ => ENNReal.ofReal ((x - t) ^ 2)⁻¹) (by fun_prop)
  have hne_t : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ t :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hne_nt : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ -t :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hle : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal ((x + |t|) ^ 2)⁻¹ ≤
        min (ENNReal.ofReal ((x - t) ^ 2)⁻¹) (ENNReal.ofReal ((-x - t) ^ 2)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_t, hne_nt] with x hx hxt hxnt
    have hx0 : 0 < x := hx
    refine le_min ?_ ?_ <;> refine ENNReal.ofReal_le_ofReal ?_
    · have hsq : (x - t) ^ 2 ≤ (x + |t|) ^ 2 := by
        rcases le_total t 0 with ht0 | ht0
        · rw [abs_of_nonpos ht0]; nlinarith
        · rw [abs_of_nonneg ht0]; nlinarith
      exact inv_anti₀ (sq_pos_iff.mpr (sub_ne_zero.mpr hxt)) hsq
    · have hne : -x - t ≠ 0 := fun h => hxnt (by linarith)
      have hsq : (-x - t) ^ 2 ≤ (x + |t|) ^ 2 := by
        rcases le_total t 0 with ht0 | ht0
        · rw [abs_of_nonpos ht0]; nlinarith
        · rw [abs_of_nonneg ht0]; nlinarith
      exact inv_anti₀ (sq_pos_iff.mpr hne) hsq
  have hIoi := lintegral_mono_ae hle
  rw [lintegral_Ioi_inv_add_sq (abs_pos.mpr ht)] at hIoi
  exact hIoi.trans hmin

/-- Common arctangent improper integral on `(0, ∞)`:
`∫₀^∞ 2 * c / ((x + b)^2 + a^2) dx = 2 * (c / a) * (π / 2 - arctan (b / a))`. -/
private theorem lintegral_Ioi_two_mul_div_add_sq {a : ℝ} (ha : 0 < a) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * c / ((x + b) ^ 2 + a ^ 2)) =
      ENNReal.ofReal (2 * (c / a) * (Real.pi / 2 - Real.arctan (b / a))) := by
  let g : ℝ → ℝ := fun x => 2 * (c / a) * Real.arctan ((x + b) / a)
  have hg : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (2 * c / ((x + b) ^ 2 + a ^ 2)) x := fun x _ => by
    have hinner : HasDerivAt (fun t : ℝ => (t + b) / a) a⁻¹ x := by
      simpa using ((hasDerivAt_id x).add_const b).div_const a
    refine (((Real.hasDerivAt_arctan ((x + b) / a)).comp x hinner).const_mul
      (2 * (c / a))).congr_deriv ?_
    field_simp [ha.ne']
    ring
  have htend : Tendsto g atTop (𝓝 (2 * (c / a) * (Real.pi / 2))) := tendsto_const_nhds.mul
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha))
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * c / ((x + b) ^ 2 + a ^ 2) :=
    fun _ _ => by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hg hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hg hnonneg htend
  rw [show 2 * (c / a) * (Real.pi / 2) - g 0 =
    2 * (c / a) * (Real.pi / 2 - Real.arctan (b / a)) by simp only [g, zero_add]; ring] at hval
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => by positivity)]

/-- Integral of `y ↦ (t ^ 2 + y ^ 2)⁻¹` over `(0, ∞)` equals `(π / 2) * |t|⁻¹` for `t ≠ 0`. -/
private theorem lintegral_Ioi_inv_sq_add_sq {t : ℝ} (ht : t ≠ 0) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 + y ^ 2)⁻¹ =
      ENNReal.ofReal ((Real.pi / 2) * |t|⁻¹) := by
  have h := lintegral_Ioi_two_mul_div_add_sq (abs_pos.mpr ht) 0 (c := (2 : ℝ)⁻¹) (by positivity)
  have hsimp : (fun y : ℝ => ENNReal.ofReal (2 * (2 : ℝ)⁻¹ / ((y + 0) ^ 2 + |t| ^ 2))) =
      fun y : ℝ => ENNReal.ofReal (t ^ 2 + y ^ 2)⁻¹ := by
    ext y; rw [mul_inv_cancel₀ two_ne_zero, add_zero, sq_abs, add_comm, one_div]
  rw [hsimp] at h
  rw [h]
  congr 1
  simp only [zero_div, Real.arctan_zero, sub_zero]
  ring

/-- Tonelli comparison between the imaginary-axis Nevanlinna derivative integral and the boundary
selector integral: finiteness of the boundary integral forces `rho {0} = 0` and gives the factor
`π / 2` inequality. -/
theorem lintegral_nevanlinnaDeriv_imag_le_selector {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) (rho : Measure ℝ) [IsFiniteMeasure rho]
    (hfin : ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho < ⊤) :
    rho {0} = 0 ∧
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2)) ∂rho ≤
        ENNReal.ofReal (Real.pi / 2) *
          ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho := by
  have hmeas_E : Measurable
      (Function.uncurry fun x t : ℝ => ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) := by
    change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((1 + p.2 ^ 2) / (p.2 - p.1) ^ 2))
    fun_prop
  have hmeas_Ioi : Measurable
      (Function.uncurry fun y t : ℝ => ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2))) := by
    change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((1 + p.2 ^ 2) / (p.2 ^ 2 + p.1 ^ 2)))
    fun_prop
  have hswapE :
      ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho =
        ∫⁻ t, (∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) ∂rho :=
    lintegral_lintegral_swap (μ := volume.restrict E) (ν := rho) hmeas_E.aemeasurable
  have hswapIoi :
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2)) ∂rho =
        ∫⁻ t, (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2))) ∂rho :=
    lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := rho)
      hmeas_Ioi.aemeasurable
  have hfin_swap :
      ∫⁻ t, (∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) ∂rho < ⊤ :=
    hswapE ▸ hfin
  have hrho0 : rho {0} = 0 := by
    by_contra hne
    have h0_val : ∫⁻ x in E, ENNReal.ofReal ((1 + (0 : ℝ) ^ 2) / ((0 : ℝ) - x) ^ 2) = ⊤ := by
      have heq : (fun x : ℝ => ENNReal.ofReal ((1 + (0 : ℝ) ^ 2) / ((0 : ℝ) - x) ^ 2)) =
          fun x : ℝ => ENNReal.ofReal (x ^ 2)⁻¹ := by ext x; simp [one_div]
      rw [heq]
      exact lintegral_inv_sq_eq_top_of_isContactSelector hE hEm
    have hge : ⊤ ≤ ∫⁻ t, (∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) ∂rho := by
      calc
        ⊤ = (∫⁻ x in E, ENNReal.ofReal ((1 + (0 : ℝ) ^ 2) / ((0 : ℝ) - x) ^ 2)) * rho {0} := by
          rw [h0_val, ENNReal.top_mul hne]
        _ = ∫⁻ _ in ({0} : Set ℝ),
            (∫⁻ x in E, ENNReal.ofReal ((1 + (0 : ℝ) ^ 2) / ((0 : ℝ) - x) ^ 2)) ∂rho := by
          rw [setLIntegral_const]
        _ = ∫⁻ t in ({0} : Set ℝ),
            (∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) ∂rho :=
          setLIntegral_congr_fun (MeasurableSet.singleton 0) fun t ht => by
            rw [Set.mem_singleton_iff.mp ht]
        _ ≤ ∫⁻ t, (∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) ∂rho :=
          setLIntegral_le_lintegral ({0} : Set ℝ) _
    exact (lt_irrefl ⊤) (lt_of_le_of_lt hge hfin_swap)
  refine ⟨hrho0, ?_⟩
  rw [hswapIoi, hswapE]
  have hpt : ∀ t : ℝ, t ≠ 0 →
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2)) ≤
        ENNReal.ofReal (Real.pi / 2) *
          ∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) := fun t ht => by
    have h1 : (fun y : ℝ => ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2))) =
        fun y : ℝ => ENNReal.ofReal (1 + t ^ 2) * ENNReal.ofReal (t ^ 2 + y ^ 2)⁻¹ := by
      ext y; rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    have h2 : (fun x : ℝ => ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2)) =
        fun x : ℝ => ENNReal.ofReal (1 + t ^ 2) * ENNReal.ofReal ((x - t) ^ 2)⁻¹ := by
      ext x
      rw [show (t - x) ^ 2 = (x - t) ^ 2 by ring, div_eq_mul_inv,
        ENNReal.ofReal_mul (by positivity)]
    rw [h1, h2, lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_Ioi_inv_sq_add_sq ht, ENNReal.ofReal_mul Real.pi_div_two_pos.le,
      mul_left_comm (ENNReal.ofReal (1 + t ^ 2))]
    gcongr
    exact lintegral_inv_sub_sq_ge_of_isContactSelector hE hEm ht
  have hae : ∀ᵐ t ∂rho,
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t ^ 2) / (t ^ 2 + y ^ 2)) ≤
        ENNReal.ofReal (Real.pi / 2) *
          ∫⁻ x in E, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hrho0] with t ht
    exact hpt t ht
  exact (lintegral_mono_ae hae).trans_eq
    (lintegral_const_mul _ (hmeas_E.lintegral_prod_left' (μ := volume.restrict E)))

/-! ### Section 2: Upper half-plane Blaschke factor and zero-factor estimates -/

/-- The upper half-plane Blaschke factor `B_a(z) = (z - a) / (z - conj a)` centred at `a`. -/
def upperHalfPlaneBlaschke (a z : ℂ) : ℂ :=
  (z - a) / (z - starRingEnd ℂ a)

/-- Definitional formula for `upperHalfPlaneBlaschke`. -/
theorem upperHalfPlaneBlaschke_def (a z : ℂ) :
    upperHalfPlaneBlaschke a z = (z - a) / (z - starRingEnd ℂ a) := by
  rfl

/-- At `a` itself, the Blaschke factor vanishes. -/
@[simp]
theorem upperHalfPlaneBlaschke_self (a : ℂ) : upperHalfPlaneBlaschke a a = 0 := by
  simp [upperHalfPlaneBlaschke]

/-- If `a` lies in the upper half-plane, then `z - conj a ≠ 0` whenever `0 ≤ z.im`. -/
theorem sub_conj_ne_zero_of_im_nonneg {a z : ℂ} (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hz : 0 ≤ z.im) : z - starRingEnd ℂ a ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at him
  have hapos : 0 < a.im := ha
  linarith

/-- For any nonreal `a` and any real `x`, `upperHalfPlaneBlaschke a x` has unit modulus. -/
theorem upperHalfPlaneBlaschke_norm_eq_one_ofReal {a : ℂ} (ha : a.im ≠ 0) (x : ℝ) :
    ‖upperHalfPlaneBlaschke a (x : ℂ)‖ = 1 := by
  have hconj : (x : ℂ) - starRingEnd ℂ a = starRingEnd ℂ ((x : ℂ) - a) := by simp
  have hne : (x : ℂ) - starRingEnd ℂ a ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.conj_im, zero_sub, neg_neg,
      Complex.zero_im] at him
    exact ha him
  have hne' : (x : ℂ) - a ≠ 0 := fun h => hne (by rw [hconj, h, map_zero])
  rw [upperHalfPlaneBlaschke, norm_div, hconj, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hne')]

/-- For `a ∈ ℍ`, `upperHalfPlaneBlaschke a` maps the upper half-plane into the open unit ball. -/
theorem upperHalfPlaneBlaschke_mapsTo {a : ℂ} (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) :
    MapsTo (upperHalfPlaneBlaschke a) UpperHalfPlane.upperHalfPlaneSet (Metric.ball 0 1) := by
  intro z hz
  have h := UpperHalfPlane.norm_discCoordinate_lt_one ⟨a, ha⟩ ⟨z, hz⟩
  rw [UpperHalfPlane.discCoordinate_def] at h
  simpa [mem_ball_zero_iff, upperHalfPlaneBlaschke] using h

/-- For `a ∈ ℍ`, `upperHalfPlaneBlaschke a` is injective on the upper half-plane. -/
theorem upperHalfPlaneBlaschke_injOn {a : ℂ} (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) :
    InjOn (upperHalfPlaneBlaschke a) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz w hw hzw
  have h := UpperHalfPlane.discCoordinate_injective ⟨a, ha⟩ (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩)
  have heq : UpperHalfPlane.discCoordinate ⟨a, ha⟩ ⟨z, hz⟩ =
      UpperHalfPlane.discCoordinate ⟨a, ha⟩ ⟨w, hw⟩ := by
    simpa [UpperHalfPlane.discCoordinate_def, upperHalfPlaneBlaschke] using hzw
  exact congrArg UpperHalfPlane.coe (h heq)

/-- Away from its pole `conj a`, `upperHalfPlaneBlaschke a` is complex differentiable. -/
theorem upperHalfPlaneBlaschke_differentiableOn (a : ℂ) :
    DifferentiableOn ℂ (upperHalfPlaneBlaschke a) ({starRingEnd ℂ a}ᶜ) := fun _ hz =>
  ((differentiableAt_id.sub_const a).div (differentiableAt_id.sub_const (starRingEnd ℂ a))
    (sub_ne_zero.mpr hz)).differentiableWithinAt

/-- Complex derivative of `upperHalfPlaneBlaschke a` away from `conj a`. -/
theorem hasDerivAt_upperHalfPlaneBlaschke {a z : ℂ} (hz : z ≠ starRingEnd ℂ a) :
    HasDerivAt (upperHalfPlaneBlaschke a)
      (((2 * a.im : ℝ) : ℂ) * I / (z - starRingEnd ℂ a) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => w - starRingEnd ℂ a) 1 z :=
    (hasDerivAt_id z).sub_const (starRingEnd ℂ a)
  refine (h1.div h2 (sub_ne_zero.mpr hz)).congr_deriv ?_
  have hdiff : a - starRingEnd ℂ a = ((2 * a.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [two_mul]
  rw [← hdiff]
  ring

/-- Norm of the derivative of `upperHalfPlaneBlaschke a` on `i ℝ` (`a ∈ ℍ`). -/
theorem norm_deriv_upperHalfPlaneBlaschke_I_mul {a : ℂ}
    (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) {y : ℝ} (hy : 0 ≤ y) :
    ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ =
      2 * a.im / (a.re ^ 2 + (y + a.im) ^ 2) := by
  have hapos : 0 < a.im := ha
  have hne : (y : ℂ) * I ≠ starRingEnd ℂ a := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.conj_im] at him
    linarith
  rw [(hasDerivAt_upperHalfPlaneBlaschke hne).deriv, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity), norm_pow,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.conj_re, zero_sub,
    Complex.sub_im, Complex.mul_im, add_zero, Complex.conj_im, sub_neg_eq_add]
  ring

/-- Boundary derivative factorization of `upperHalfPlaneBlaschke a` on `ℝ`:
`B_a'(x) = i * p(x) * B_a(x)` where `p(x) = 2 * v / ((x - u)^2 + v^2)`. -/
theorem deriv_upperHalfPlaneBlaschke_ofReal {a : ℂ} (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet)
    (x : ℝ) :
    deriv (upperHalfPlaneBlaschke a) (x : ℂ) =
      I * (((2 * a.im / ((x - a.re) ^ 2 + a.im ^ 2) : ℝ) : ℂ)) *
        upperHalfPlaneBlaschke a (x : ℂ) := by
  have hapos : 0 < a.im := ha
  have hne : (x : ℂ) ≠ starRingEnd ℂ a := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.ofReal_im, Complex.conj_im] at him
    linarith
  have hsub_ne : (x : ℂ) - starRingEnd ℂ a ≠ 0 := sub_ne_zero.mpr hne
  have hnum_ne : (x : ℂ) - a ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub] at him
    linarith
  rw [(hasDerivAt_upperHalfPlaneBlaschke hne).deriv, upperHalfPlaneBlaschke]
  have hpoly : ((((x - a.re) ^ 2 + a.im ^ 2 : ℝ) : ℂ)) =
      ((x : ℂ) - a) * ((x : ℂ) - starRingEnd ℂ a) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_sub, sub_neg_eq_add]
      ring
    · simp only [Complex.ofReal_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.conj_re, Complex.conj_im, zero_sub, sub_neg_eq_add]
      ring
  have hcast : (((2 * a.im / ((x - a.re) ^ 2 + a.im ^ 2) : ℝ) : ℂ)) =
      ((2 * a.im : ℝ) : ℂ) / (((x : ℂ) - a) * ((x : ℂ) - starRingEnd ℂ a)) := by
    rw [Complex.ofReal_div, hpoly]
  rw [hcast]
  field_simp [hsub_ne, hnum_ne]

/-- Norm of the boundary derivative of `upperHalfPlaneBlaschke a` on `ℝ`. -/
private lemma norm_deriv_upperHalfPlaneBlaschke_ofReal {a : ℂ}
    (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) (x : ℝ) :
    ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ = 2 * a.im / ((x - a.re) ^ 2 + a.im ^ 2) := by
  have hapos : 0 < a.im := ha
  rw [deriv_upperHalfPlaneBlaschke_ofReal ha x, norm_mul, norm_mul, Complex.norm_I, one_mul,
    upperHalfPlaneBlaschke_norm_eq_one_ofReal hapos.ne' x, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- **Schwarz majorization by the Blaschke factor.** A holomorphic map `F : ℍ → 𝔻` vanishing at
`a ∈ ℍ` satisfies `‖F z‖ ≤ ‖B_a z‖` for all `z ∈ ℍ`. -/
theorem norm_le_norm_upperHalfPlaneBlaschke {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo F UpperHalfPlane.upperHalfPlaneSet (Metric.ball 0 1))
    {a : ℂ} (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) (hFa : F a = 0)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖F z‖ ≤ ‖upperHalfPlaneBlaschke a z‖ := by
  let ψ : ℂ → ℂ := fun w => (a - starRingEnd ℂ a * w) / (1 - w)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm ⟨a, ha⟩).differentiableOn
  have hψ_maps : MapsTo ψ (Metric.ball 0 1) UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    have hden : 0 < Complex.normSq ((1 : ℂ) - w) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hw1.symm)
    have hwsq : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
    have him : (ψ w).im = a.im * (1 - Complex.normSq w) / Complex.normSq ((1 : ℂ) - w) := by
      dsimp only [ψ]; rw [Complex.div_im]
      simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im,
        Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.normSq_apply]
      ring
    change 0 < (ψ w).im
    rw [him]
    exact div_pos (mul_pos ha (sub_pos.mpr hwsq)) hden
  let g : ℂ → ℂ := F ∘ ψ
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hF.comp hψ_diff hψ_maps
  have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun w hw => Metric.ball_subset_closedBall (hmaps (hψ_maps hw))
  let w : ℂ := upperHalfPlaneBlaschke a z
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := upperHalfPlaneBlaschke_mapsTo ha hz
  have hnorm := Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps (by simp [g, ψ, hFa])
    (mem_ball_zero_iff.mp hw_mem)
  have hψw : ψ w = z := by
    have hsub : z - starRingEnd ℂ a ≠ 0 := sub_conj_ne_zero_of_im_nonneg ha (le_of_lt hz)
    have ha_diff : a - starRingEnd ℂ a ≠ 0 := sub_conj_ne_zero_of_im_nonneg ha (le_of_lt ha)
    have h1w : 1 - w ≠ 0 := by
      intro h; rw [sub_eq_zero] at h
      rw [← h, mem_ball_zero_iff, norm_one] at hw_mem
      exact lt_irrefl 1 hw_mem
    dsimp only [ψ, w, upperHalfPlaneBlaschke]
    field_simp [hsub, h1w, ha_diff]
    ring
  simpa [g, hψw, w] using hnorm

/-- Vertical integral of `|B_a'(iy)|` over `(0, ∞)` when `a.re = 0`: equals `2`. -/
theorem lintegral_deriv_upperHalfPlaneBlaschke_imag_of_re_eq_zero {a : ℂ}
    (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) (hare : a.re = 0) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ =
      ENNReal.ofReal 2 := by
  have hapos : 0 < a.im := ha
  have hcongr : ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * a.im) * ENNReal.ofReal ((y + a.im) ^ 2)⁻¹ :=
    setLIntegral_congr_fun measurableSet_Ioi fun y hy => by
      rw [← ofReal_norm, norm_deriv_upperHalfPlaneBlaschke_I_mul ha (le_of_lt hy), hare,
        zero_pow two_ne_zero, zero_add, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
  rw [hcongr, lintegral_const_mul _ (by fun_prop), lintegral_Ioi_inv_add_sq hapos,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ hapos.ne', mul_one]

/-- Vertical integral of `|B_a'(iy)|` over `(0, ∞)` when `a.re ≠ 0`: equals
`2 * (a.im / |a.re|) * Real.arctan (|a.re| / a.im)`. -/
theorem lintegral_deriv_upperHalfPlaneBlaschke_imag_of_re_ne_zero {a : ℂ}
    (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) (hare : a.re ≠ 0) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ =
      ENNReal.ofReal (2 * (a.im / |a.re|) * Real.arctan (|a.re| / a.im)) := by
  have hapos : 0 < a.im := ha
  have hu : 0 < |a.re| := abs_pos.mpr hare
  have hcongr : ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * a.im / ((y + a.im) ^ 2 + |a.re| ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [← ofReal_norm, norm_deriv_upperHalfPlaneBlaschke_I_mul ha (le_of_lt hy), sq_abs, add_comm]
  rw [hcongr, lintegral_Ioi_two_mul_div_add_sq hu a.im hapos]
  have hinv := Real.arctan_inv_of_pos (div_pos hapos hu)
  rw [inv_div] at hinv
  rw [hinv]

/-- Boundary lower bound on a contact selector `E` for `2 * v / ((x - u)^2 + v^2)` when `u = 0`. -/
theorem lintegral_two_mul_div_sq_add_sq_ge_of_eq_zero {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) {v : ℝ} (hv : 0 < v) :
    ENNReal.ofReal Real.pi ≤ ∫⁻ x in E, ENNReal.ofReal (2 * v / (x ^ 2 + v ^ 2)) := by
  have hmin := lintegral_min_neg_le_setLIntegral_of_isContactSelector hE hEm
    (fun x : ℝ => ENNReal.ofReal (2 * v / (x ^ 2 + v ^ 2))) (by fun_prop)
  have heq : (fun x : ℝ => min (ENNReal.ofReal (2 * v / (x ^ 2 + v ^ 2)))
      (ENNReal.ofReal (2 * v / ((-x) ^ 2 + v ^ 2)))) =
      fun x : ℝ => ENNReal.ofReal (2 * v / ((x + 0) ^ 2 + v ^ 2)) := by ext x; simp
  rw [heq, lintegral_Ioi_two_mul_div_add_sq hv 0 hv] at hmin
  have hcalc : 2 * (v / v) * (Real.pi / 2 - Real.arctan (0 / v)) = Real.pi := by
    simp only [zero_div, Real.arctan_zero, sub_zero]
    field_simp [hv.ne']
  rwa [hcalc] at hmin

/-- Boundary lower bound on a contact selector `E` for `2 * v / ((x - u)^2 + v^2)` when `u ≠ 0`. -/
theorem lintegral_two_mul_div_sub_sq_add_sq_ge_of_ne_zero {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) {u v : ℝ} (hu : u ≠ 0) (hv : 0 < v) :
    ENNReal.ofReal (2 * Real.arctan (v / |u|)) ≤
      ∫⁻ x in E, ENNReal.ofReal (2 * v / ((x - u) ^ 2 + v ^ 2)) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hmin := lintegral_min_neg_le_setLIntegral_of_isContactSelector hE hEm
    (fun x : ℝ => ENNReal.ofReal (2 * v / ((x - u) ^ 2 + v ^ 2))) (by fun_prop)
  have hle : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * v / ((x + |u|) ^ 2 + v ^ 2)) ≤
        min (ENNReal.ofReal (2 * v / ((x - u) ^ 2 + v ^ 2)))
          (ENNReal.ofReal (2 * v / ((-x - u) ^ 2 + v ^ 2))) := by
    intro x hx
    have hx0 : 0 < x := hx
    refine le_min ?_ ?_ <;> refine ENNReal.ofReal_le_ofReal ?_
    · have hsq : (x - u) ^ 2 + v ^ 2 ≤ (x + |u|) ^ 2 + v ^ 2 := by
        rcases le_total u 0 with hu0 | hu0
        · rw [abs_of_nonpos hu0]; nlinarith
        · rw [abs_of_nonneg hu0]; nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    · have hsq : (-x - u) ^ 2 + v ^ 2 ≤ (x + |u|) ^ 2 + v ^ 2 := by
        rcases le_total u 0 with hu0 | hu0
        · rw [abs_of_nonpos hu0]; nlinarith
        · rw [abs_of_nonneg hu0]; nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hIoi := (setLIntegral_mono' measurableSet_Ioi hle).trans hmin
  rw [lintegral_Ioi_two_mul_div_add_sq hv |u| hv] at hIoi
  have hinv := Real.arctan_inv_of_pos (div_pos hv hu_pos)
  rw [inv_div] at hinv
  have hcalc : 2 * (v / v) * (Real.pi / 2 - Real.arctan (|u| / v)) = 2 * Real.arctan (v / |u|) := by
    rw [div_self hv.ne', hinv]; ring
  rwa [hcalc] at hIoi

/-- Elementary trigonometric inequality `2 * r * arctan (1 / r) ≤ π * arctan r` for `r > 0`. -/
theorem two_mul_mul_arctan_inv_le_pi_mul_arctan {r : ℝ} (hr : 0 < r) :
    2 * r * Real.arctan r⁻¹ ≤ Real.pi * Real.arctan r := by
  let s : ℝ := Real.arctan r
  have hs_pos : 0 < s := Real.arctan_pos.mpr hr
  have hs_lt : s < Real.pi / 2 := Real.arctan_lt_pi_div_two r
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hs_pos, hs_lt⟩
  have htan : Real.tan s = r := Real.tan_arctan r
  have hinv : Real.arctan r⁻¹ = Real.pi / 2 - s := Real.arctan_inv_of_pos hr
  have hjordan : 2 / Real.pi * (Real.pi / 2 - s) ≤ Real.cos s := by
    have := Real.mul_le_sin (x := Real.pi / 2 - s) (by linarith) (by linarith)
    simpa [Real.sin_pi_div_two_sub] using this
  have h1 : 2 * Real.sin s * (Real.pi / 2 - s) ≤ Real.pi * s * Real.cos s := by
    have hmul1 : 2 * Real.sin s * (Real.pi / 2 - s) ≤ 2 * s * (Real.pi / 2 - s) := by
      have hsub : 0 ≤ Real.pi / 2 - s := by linarith
      have hsin : Real.sin s ≤ s := Real.sin_le hs_pos.le
      nlinarith
    have hmul2 : 2 * s * (Real.pi / 2 - s) = Real.pi * s * (2 / Real.pi * (Real.pi / 2 - s)) := by
      field_simp [Real.pi_pos.ne']
    have hmul3 := mul_le_mul_of_nonneg_left hjordan (mul_nonneg Real.pi_pos.le hs_pos.le)
    exact hmul1.trans (hmul2 ▸ hmul3)
  have hs_eq : Real.arctan r = s := rfl
  rw [hinv, hs_eq, ← htan, Real.tan_eq_sin_div_cos, mul_div_assoc', div_mul_eq_mul_div,
    div_le_iff₀ hcos]
  linarith

/-- The contact-selector estimate holds for a single upper half-plane Blaschke factor `B_a`. -/
theorem lintegral_deriv_upperHalfPlaneBlaschke_le {E : Set ℝ} (hE : IsContactSelector E)
    (hEm : MeasurableSet E) {a : ℂ} (ha : a ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ ≤
      ENNReal.ofReal (Real.pi / 2) *
        ∫⁻ x in E, ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ := by
  have hapos : 0 < a.im := ha
  have hbd_congr :
      ∫⁻ x in E, ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ =
        ∫⁻ x in E, ENNReal.ofReal (2 * a.im / ((x - a.re) ^ 2 + a.im ^ 2)) :=
    setLIntegral_congr_fun hEm fun x _ => by
      rw [← ofReal_norm, norm_deriv_upperHalfPlaneBlaschke_ofReal ha x]
  rw [hbd_congr]
  by_cases hare : a.re = 0
  · rw [lintegral_deriv_upperHalfPlaneBlaschke_imag_of_re_eq_zero ha hare]
    have hlow : ENNReal.ofReal Real.pi ≤
        ∫⁻ x in E, ENNReal.ofReal (2 * a.im / ((x - a.re) ^ 2 + a.im ^ 2)) := by
      simpa [hare] using lintegral_two_mul_div_sq_add_sq_ge_of_eq_zero hE hEm hapos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    rw [← ENNReal.ofReal_mul Real.pi_div_two_pos.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.two_le_pi])
  · rw [lintegral_deriv_upperHalfPlaneBlaschke_imag_of_re_ne_zero ha hare]
    have hlow := lintegral_two_mul_div_sub_sq_add_sq_ge_of_ne_zero hE hEm hare hapos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    rw [← ENNReal.ofReal_mul Real.pi_div_two_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hineq := two_mul_mul_arctan_inv_le_pi_mul_arctan (div_pos hapos (abs_pos.mpr hare))
    rw [inv_div] at hineq
    linarith

/-! ### Section 3: The contact-selector estimate (`lem:selector`) -/

/-- If `beta ≥ 0` is dominated by `‖F'(x)‖` on a contact selector `E` with finite `∫_E |F'(x)|`,
then `beta = 0`. -/
private theorem eq_zero_of_le_norm_deriv {F : ℂ → ℂ} {E : Set ℝ} (hEsel : IsContactSelector E)
    (hEm : MeasurableSet E) {beta : ℝ} (hbeta : 0 ≤ beta)
    (hfin : ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ < ⊤)
    (hle : ∀ x ∈ E, beta ≤ ‖deriv F (x : ℂ)‖) : beta = 0 := by
  by_contra hbne
  have hbpos : 0 < beta := lt_of_le_of_ne hbeta (Ne.symm hbne)
  have hle' : ∀ x ∈ E, ENNReal.ofReal beta ≤ ‖deriv F (x : ℂ)‖ₑ := fun x hx => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle x hx)
  have htop_le : ⊤ ≤ ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ := by
    calc
      ⊤ = ENNReal.ofReal beta * volume E := by
        rw [volume_eq_top_of_isContactSelector hEsel hEm,
          ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hbpos)]
      _ = ∫⁻ _ in E, ENNReal.ofReal beta := (setLIntegral_const E _).symm
      _ ≤ ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ := setLIntegral_mono' hEm hle'
  exact (lt_irrefl ⊤) (lt_of_le_of_lt htop_le hfin)

/-- Vertical-to-boundary Nevanlinna integral bound for a zero-free factor `Q` once `beta = 0`. -/
private theorem lintegral_deriv_imag_le_nevanlinna_of_beta_zero {Q : ℂ → ℂ} {E : Set ℝ}
    (hEsel : IsContactSelector E) (hEm : MeasurableSet E) (rho : Measure ℝ) [IsFiniteMeasure rho]
    (hQ_imag : ∀ y : ℝ, 0 < y →
      ‖deriv Q ((y : ℂ) * I)‖ ≤
        ‖((0 : ℝ) : ℂ) + ∫ t, (1 + (t : ℂ) ^ 2) / ((t : ℂ) - (y : ℂ) * I) ^ 2 ∂rho‖)
    (hfin_Q : ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho < ⊤) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv Q ((y : ℂ) * I)‖ₑ ≤
      ENNReal.ofReal (Real.pi / 2) *
        ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho := by
  obtain ⟨_, hton⟩ := lintegral_nevanlinnaDeriv_imag_le_selector hEsel hEm rho hfin_Q
  refine le_trans ?_ hton
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  have hle1 : ‖deriv Q ((y : ℂ) * I)‖ ≤ ∫ t, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂rho := by
    refine (hQ_imag y hy).trans ?_
    rw [Complex.ofReal_zero, zero_add]
    exact Complex.norm_deriv_integral_nevanlinnaKernel_I_mul_le hy
  rw [← ofReal_norm, ← ofReal_integral_eq_lintegral_ofReal
    (Complex.integrable_one_add_sq_div_sq_add_sq hy) (Eventually.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal hle1

/-- Local holomorphic extension and derivative formula for a zero-free holomorphic map `Q` on `W`
(`ℍ ∪ E ⊆ W`) with `‖Q‖ ≤ 1` on `ℍ` and `‖Q‖ = 1` on `E`. -/
private theorem exists_nevanlinna_data_of_zero_free {Q : ℂ → ℂ} {E : Set ℝ} {W : Set ℂ}
    (hE : IsOpen E) (hW : IsOpen W) (hHW : UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E) ⊆ W)
    (hQ : DifferentiableOn ℂ Q W)
    (hQne : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E), Q z ≠ 0)
    (hQle : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖Q z‖ ≤ 1)
    (hQeq : ∀ x ∈ E, ‖Q (x : ℂ)‖ = 1) :
    ∃ (rho : Measure ℝ) (beta : ℝ), IsFiniteMeasure rho ∧ 0 ≤ beta ∧ rho E = 0 ∧
      (∀ y : ℝ, 0 < y →
        ‖deriv Q ((y : ℂ) * I)‖ ≤
          ‖((beta : ℂ) + ∫ t, (1 + (t : ℂ) ^ 2) / ((t : ℂ) - (y : ℂ) * I) ^ 2 ∂rho)‖) ∧
      (∀ x ∈ E,
        deriv Q (x : ℂ) =
          I * (((beta + ∫ t, (1 + t ^ 2) / (t - x) ^ 2 ∂rho : ℝ) : ℂ)) * Q (x : ℂ)) := by
  have hH_sc : IsSimplyConnected UpperHalfPlane.upperHalfPlaneSet := by
    have : ContractibleSpace UpperHalfPlane.upperHalfPlaneSet :=
      Convex.contractibleSpace (convex_halfSpace_im_gt 0) ⟨I, by simp⟩
    exact SimplyConnectedSpace.ofContractible _
  have hQ0 : (0 : ℂ) ∉ Q '' UpperHalfPlane.upperHalfPlaneSet := by
    rintro ⟨z, hz, hz0⟩; exact hQne z (Or.inl hz) hz0
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hH_sc
    UpperHalfPlane.isOpen_upperHalfPlaneSet (hQ.mono (Set.subset_union_left.trans hHW)) hQ0
  let h : ℂ → ℂ := fun z => -I * L z
  have hhd : DifferentiableOn ℂ h UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_const (-I)).mul hLd
  have hhexp : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, Complex.exp (I * h z) = Q z := fun z hz => by
    have hmul : I * h z = L z := by simp [h, ← mul_assoc]
    rw [hmul]; exact hLeq hz
  have him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (h z).im := fun z hz => by
    have hnorm : Real.exp (-(h z).im) ≤ Real.exp 0 := by
      have hre : (I * h z).re = -(h z).im := by simp
      rw [Real.exp_zero, ← hre, ← Complex.norm_exp, hhexp z hz]
      exact hQle z hz
    linarith [Real.exp_le_exp.mp hnorm]
  obtain ⟨rho, beta, hrho, hbeta, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hhd him
  let c : ℝ := (h I).re
  have hloc : ∀ x ∈ E, ∃ r > 0, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Metric.ball (x : ℂ) r) ∧
      EqOn G h (Metric.ball (x : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ u ∈ Metric.ball (x : ℂ) r ∩ {z : ℂ | z.im = 0}, (G u).im = 0) ∧
      (∀ z ∈ Metric.ball (x : ℂ) r, Complex.exp (I * G z) = Q z) := by
    intro x hx
    obtain ⟨δ₁, hδ₁, hballE⟩ := Metric.isOpen_iff.mp hE x hx
    have hxW : (x : ℂ) ∈ W := hHW (Or.inr (Set.mem_image_of_mem _ hx))
    obtain ⟨δ₂, hδ₂, hballW⟩ := Metric.isOpen_iff.mp hW (x : ℂ) hxW
    have hQcont : ContinuousAt Q (x : ℂ) :=
      (hQ (x : ℂ) hxW).continuousWithinAt.continuousAt (hW.mem_nhds hxW)
    obtain ⟨δ₃, hδ₃, hballQ⟩ := Metric.eventually_nhds_iff.mp
      (hQcont.eventually_ne (hQne (x : ℂ) (Or.inr (Set.mem_image_of_mem _ hx))))
    let r : ℝ := min δ₁ (min δ₂ δ₃)
    have hr : 0 < r := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    have hball_subW : Metric.ball (x : ℂ) r ⊆ W := fun z hz =>
      hballW (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
    have hball_ne0 : (0 : ℂ) ∉ Q '' Metric.ball (x : ℂ) r := by
      rintro ⟨z, hz, hz0⟩
      exact hballQ ((Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hz0
    have hsc : IsSimplyConnected (Metric.ball (x : ℂ) r) := by
      have : ContractibleSpace (Metric.ball (x : ℂ) r) :=
        Convex.contractibleSpace (convex_ball _ _) (Metric.nonempty_ball.mpr hr)
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨Lloc, hLloc_d, hLloc_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc
      Metric.isOpen_ball (hQ.mono hball_subW) hball_ne0
    let z₁ : ℂ := (x : ℂ) + ((r / 2 : ℝ) : ℂ) * I
    have hz₁_ball : z₁ ∈ Metric.ball (x : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz₁_H : z₁ ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simp [UpperHalfPlane.upperHalfPlaneSet, z₁, hr]
    let shift : ℂ := h z₁ - (-I * Lloc z₁)
    let G : ℂ → ℂ := fun z => -I * Lloc z + shift
    have hG_d : DifferentiableOn ℂ G (Metric.ball (x : ℂ) r) :=
      ((differentiableOn_const (-I)).mul hLloc_d).add_const shift
    have hG_exp : ∀ z ∈ Metric.ball (x : ℂ) r, Complex.exp (I * G z) = Q z := fun z hz => by
      have h_z₁ : Complex.exp (I * h z₁) = Complex.exp (Lloc z₁) :=
        (hhexp z₁ hz₁_H).trans (hLloc_eq hz₁_ball).symm
      have hmul : I * G z = Lloc z + (I * h z₁ - Lloc z₁) := by
        simp only [G, shift]
        calc
          I * (-I * Lloc z + (h z₁ - -I * Lloc z₁))
              = (-(I * I)) * Lloc z + I * h z₁ - (-(I * I)) * Lloc z₁ := by ring
          _ = Lloc z + (I * h z₁ - Lloc z₁) := by rw [I_mul_I]; ring
      rw [hmul, Complex.exp_add, Complex.exp_sub, h_z₁, div_self (Complex.exp_ne_zero _), mul_one]
      exact hLloc_eq hz
    have hG_eq : EqOn G h (Metric.ball (x : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) := by
      let U : Set ℂ := Metric.ball (x : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet
      have hlog : EqOn (fun z => I * G z) (fun z => I * h z) U :=
        TauCeti.eqOn_of_eqOn_exp_comp
          (Metric.isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet)
          ((convex_ball (x : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
          ((differentiableOn_const I).mul (hG_d.mono Set.inter_subset_left))
          ((differentiableOn_const I).mul (hhd.mono Set.inter_subset_right))
          (fun z hz => hG_exp z hz.1) (fun z hz => hhexp z hz.2)
          ⟨hz₁_ball, hz₁_H⟩ (by simp [G, shift])
      exact fun z hz => mul_left_cancel₀ I_ne_zero (hlog hz)
    refine ⟨r, hr, G, hG_d, hG_eq, fun u hu => ?_, hG_exp⟩
    have hu_re : (u.re : ℂ) = u := Complex.ext rfl hu.2.symm
    have hu_E : u.re ∈ E := by
      refine hballE ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have hdist : ‖(u.re : ℂ) - (x : ℂ)‖ = |u.re - x| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [← hdist, hu_re, ← Complex.dist_eq]
      exact (Metric.mem_ball.mp hu.1).trans_le (min_le_left _ _)
    have hnorm1 : Real.exp (-(G u).im) = Real.exp 0 := by
      have hre : (I * G u).re = -(G u).im := by simp
      rw [Real.exp_zero, ← hre, ← Complex.norm_exp, hG_exp u hu.1, ← hu_re, hQeq u.re hu_E]
    linarith [Real.exp_injective hnorm1]
  have hrhoE : rho E = 0 :=
    Complex.measure_eq_zero_of_local_differentiableOn_of_eq_nevanlinnaKernel_add hrep
      fun x hx => by
        obtain ⟨r, hr, G, hGd, hGeq, hGim, _⟩ := hloc x hx
        exact ⟨r, hr, G, hGd, hGeq, hGim⟩
  refine ⟨rho, beta, hrho, hbeta, hrhoE, ?_, ?_⟩
  · intro y hy
    let z : ℂ := (y : ℂ) * I
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < z.im; simpa [z] using hy
    let N : ℂ → ℂ := fun w => (beta : ℂ) * w + ∫ t, TauCeti.nevanlinnaKernel w t ∂rho + c
    have hN_deriv : HasDerivAt N
        ((beta : ℂ) + ∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2) ∂rho) z :=
      ((((hasDerivAt_id z).const_mul (beta : ℂ)).congr_deriv (by simp)).add
        (Complex.hasDerivAt_integral_nevanlinnaKernel_upperHalfPlane hz)).add_const (c : ℂ)
    have hQ_eq : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, Q w = Complex.exp (I * N w) :=
      fun w hw => by rw [← hhexp w hw, hrep w hw]
    have hQ_ev : Q =ᶠ[𝓝 z] fun w => Complex.exp (I * N w) :=
      eventuallyEq_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz) hQ_eq
    have hQ_deriv : HasDerivAt (fun w => Complex.exp (I * N w))
        (Complex.exp (I * N z) *
          (I * ((beta : ℂ) + ∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2) ∂rho))) z :=
      (hN_deriv.const_mul I).cexp
    rw [hQ_ev.deriv_eq, hQ_deriv.deriv, norm_mul, norm_mul, Complex.norm_I, one_mul, ← hQ_eq z hz]
    exact mul_le_of_le_one_left (norm_nonneg _) (hQle z hz)
  · intro x hx
    obtain ⟨r, hr, G, hGd, hGeq, _, hGexp⟩ := hloc x hx
    have hG_rep : EqOn G (fun z => (beta : ℂ) * z + ∫ t, TauCeti.nevanlinnaKernel z t ∂rho + c)
        (Metric.ball (x : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :=
      fun z hz => (hGeq hz).trans (hrep z hz.2)
    have hGd_x := Complex.deriv_eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel hr hGd hG_rep
      hE hrhoE hx
    have hx_ball : (x : ℂ) ∈ Metric.ball (x : ℂ) r := Metric.mem_ball_self hr
    have hG_at : HasDerivAt G (deriv G (x : ℂ)) (x : ℂ) :=
      ((hGd (x : ℂ) hx_ball).differentiableAt (Metric.ball_mem_nhds (x : ℂ) hr)).hasDerivAt
    have hQ_ev : Q =ᶠ[𝓝 (x : ℂ)] fun z => Complex.exp (I * G z) :=
      eventuallyEq_of_mem (Metric.ball_mem_nhds (x : ℂ) hr) fun z hz => (hGexp z hz).symm
    have hcomp : HasDerivAt (fun z => Complex.exp (I * G z))
        (Complex.exp (I * G (x : ℂ)) * (I * deriv G (x : ℂ))) (x : ℂ) :=
      (hG_at.const_mul I).cexp
    rw [hQ_ev.deriv_eq, hcomp.deriv, hGexp (x : ℂ) hx_ball, hGd_x]
    ring

/-- **Contact-selector estimate** for any open contact selector `E ⊆ ℝ` and any map `F`
holomorphic on an open neighborhood `W` of `ℍ ∪ E`, univalent on `ℍ`, mapping `ℍ` into `𝔻`, and
unimodular on `E`. -/
theorem contact_selector_estimate_of_isOpen {F : ℂ → ℂ} {E : Set ℝ} {W : Set ℂ}
    (hE : IsOpen E) (hW : IsOpen W)
    (hHW : UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E) ⊆ W)
    (hF : DifferentiableOn ℂ F W)
    (hinj : InjOn F UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo F UpperHalfPlane.upperHalfPlaneSet (Metric.ball 0 1))
    (hEsel : IsContactSelector E)
    (hunim : ∀ x ∈ E, ‖F (x : ℂ)‖ = 1) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * I)‖ₑ ≤
      ENNReal.ofReal (Real.pi / 2) * ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ := by
  by_cases htop : ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_div_two_pos)]; exact le_top
  have hfin : ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ < ⊤ := lt_top_iff_ne_top.mpr htop
  have hEm : MeasurableSet E := hE.measurableSet
  by_cases hzero : ∃ a ∈ UpperHalfPlane.upperHalfPlaneSet, F a = 0
  · obtain ⟨a, ha, hFa⟩ := hzero
    have hapos : 0 < a.im := ha
    let W₀ : Set ℂ := W ∩ ({starRingEnd ℂ a}ᶜ)
    have hW₀ : IsOpen W₀ := hW.inter isOpen_compl_singleton
    have hHW₀ : UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E) ⊆ W₀ := fun z hz => by
      refine ⟨hHW hz, sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg ha ?_)⟩
      rcases hz with hzH | ⟨_, _, rfl⟩
      · exact le_of_lt hzH
      · simp
    let Q : ℂ → ℂ := fun z => (z - starRingEnd ℂ a) * dslope F a z
    have hQd : DifferentiableOn ℂ Q W₀ :=
      (differentiableOn_id.sub (differentiableOn_const _)).mul
        ((Complex.differentiableOn_dslope (hW₀.mem_nhds (hHW₀ (Or.inl ha)))).mpr
          (hF.mono Set.inter_subset_left))
    have hFBQ : ∀ z ∈ W₀, F z = upperHalfPlaneBlaschke a z * Q z := fun z hz => by
      have hsub_ne : z - starRingEnd ℂ a ≠ 0 := sub_ne_zero.mpr hz.2
      have hds : (z - a) * dslope F a z = F z := by simpa [hFa] using sub_smul_dslope F a z
      calc
        F z = (z - a) * dslope F a z := hds.symm
        _ = ((z - a) / (z - starRingEnd ℂ a)) * ((z - starRingEnd ℂ a) * dslope F a z) := by
          field_simp [hsub_ne]
        _ = upperHalfPlaneBlaschke a z * Q z := rfl
    have hQne : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E), Q z ≠ 0 := by
      intro z hz
      rcases eq_or_ne z a with rfl | hza
      · have hdF_ne := TauCeti.deriv_ne_zero_of_injOn
          (hF.mono (Set.subset_union_left.trans hHW))
          UpperHalfPlane.isOpen_upperHalfPlaneSet hinj ha
        simpa [Q, dslope_same] using mul_ne_zero (sub_conj_ne_zero_of_im_nonneg ha (le_of_lt ha))
          hdF_ne
      · have hFz_ne : F z ≠ 0 := by
          rcases hz with hzH | ⟨x, hxE, rfl⟩
          · exact fun h0 => hza (hinj hzH ha (h0.trans hFa.symm))
          · intro h0; have := hunim x hxE; rw [h0, norm_zero] at this; exact one_ne_zero this.symm
        intro hQ0; have hEq := hFBQ z (hHW₀ hz); rw [hQ0, mul_zero] at hEq; exact hFz_ne hEq
    have hQle : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖Q z‖ ≤ 1 := by
      have hQle_ne : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, z ≠ a → ‖Q z‖ ≤ 1 := by
        intro z hz hza
        have hF_le := norm_le_norm_upperHalfPlaneBlaschke
          (hF.mono (Set.subset_union_left.trans hHW)) hmaps ha hFa hz
        have hBne : upperHalfPlaneBlaschke a z ≠ 0 := fun h0 => hza
          (upperHalfPlaneBlaschke_injOn ha hz ha (h0.trans (upperHalfPlaneBlaschke_self a).symm))
        rw [hFBQ z (hHW₀ (Or.inl hz)), norm_mul] at hF_le
        exact le_of_mul_le_mul_left (by simpa using hF_le) (norm_pos_iff.mpr hBne)
      intro z hz
      rcases eq_or_ne z a with rfl | hza
      · have hQcont := (hQd z (hHW₀ (Or.inl ha))).continuousWithinAt.continuousAt
          (hW₀.mem_nhds (hHW₀ (Or.inl ha)))
        have hev : ∀ᶠ w in 𝓝[≠] z, ‖Q w‖ ≤ 1 := by
          filter_upwards [nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds ha),
            self_mem_nhdsWithin] with w hwH hwne
          exact hQle_ne w hwH hwne
        exact isClosed_Iic.mem_of_tendsto (hQcont.norm.tendsto.mono_left nhdsWithin_le_nhds) hev
      · exact hQle_ne z hz hza
    have hQeq : ∀ x ∈ E, ‖Q (x : ℂ)‖ = 1 := fun x hx => by
      have hnorm : ‖F (x : ℂ)‖ = ‖upperHalfPlaneBlaschke a (x : ℂ)‖ * ‖Q (x : ℂ)‖ := by
        rw [hFBQ (x : ℂ) (hHW₀ (Or.inr (Set.mem_image_of_mem _ hx))), norm_mul]
      rw [hunim x hx, upperHalfPlaneBlaschke_norm_eq_one_ofReal hapos.ne' x, one_mul] at hnorm
      exact hnorm.symm
    obtain ⟨rho, beta, hrho, hbeta, hrhoE, hQ_imag, hQ_bd⟩ :=
      exists_nevanlinna_data_of_zero_free hE hW₀ hHW₀ hQd hQne hQle hQeq
    let p : ℝ → ℝ := fun x => 2 * a.im / ((x - a.re) ^ 2 + a.im ^ 2)
    have hp_nonneg : ∀ x : ℝ, 0 ≤ p x := fun x => by dsimp only [p]; positivity
    have hF_bd_norm : ∀ x ∈ E,
        ‖deriv F (x : ℂ)‖ = p x + (beta + ∫ t, (1 + t ^ 2) / (t - x) ^ 2 ∂rho) := fun x hx => by
      have hxW₀ : (x : ℂ) ∈ W₀ := hHW₀ (Or.inr (Set.mem_image_of_mem _ hx))
      have hBd := ((upperHalfPlaneBlaschke_differentiableOn a (x : ℂ) hxW₀.2).differentiableAt
        (isOpen_compl_singleton.mem_nhds hxW₀.2)).hasDerivAt
      have hQd_at := ((hQd (x : ℂ) hxW₀).differentiableAt (hW₀.mem_nhds hxW₀)).hasDerivAt
      have hF_ev : F =ᶠ[𝓝 (x : ℂ)] (upperHalfPlaneBlaschke a * Q) :=
        eventuallyEq_of_mem (hW₀.mem_nhds hxW₀) fun z hz => hFBQ z hz
      rw [hF_ev.deriv_eq, (hBd.mul hQd_at).deriv, deriv_upperHalfPlaneBlaschke_ofReal ha x,
        hQ_bd x hx]
      have hfac : (I * (p x : ℂ) * upperHalfPlaneBlaschke a (x : ℂ)) * Q (x : ℂ) +
          upperHalfPlaneBlaschke a (x : ℂ) *
            (I * (((beta + ∫ t, (1 + t ^ 2) / (t - x) ^ 2 ∂rho : ℝ) : ℂ)) * Q (x : ℂ)) =
          I * (((p x + (beta + ∫ t, (1 + t ^ 2) / (t - x) ^ 2 ∂rho) : ℝ) : ℂ)) *
            (upperHalfPlaneBlaschke a (x : ℂ) * Q (x : ℂ)) := by push_cast; ring
      rw [hfac, ← hFBQ (x : ℂ) hxW₀, norm_mul, norm_mul, Complex.norm_I, one_mul, hunim x hx,
        mul_one, Complex.norm_real, Real.norm_of_nonneg]
      linarith [hp_nonneg x, Complex.integral_one_add_sq_div_sub_sq_nonneg rho x]
    have hbeta0 : beta = 0 := eq_zero_of_le_norm_deriv hEsel hEm hbeta hfin fun x hx => by
      rw [hF_bd_norm x hx]
      linarith [hp_nonneg x, Complex.integral_one_add_sq_div_sub_sq_nonneg rho x]
    have hF_bd_enorm : ∀ x ∈ E,
        ‖deriv F (x : ℂ)‖ₑ = ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ +
          ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho := fun x hx => by
      rw [← ofReal_norm, hF_bd_norm x hx, hbeta0, zero_add,
        ENNReal.ofReal_add (hp_nonneg x) (Complex.integral_one_add_sq_div_sub_sq_nonneg rho x)]
      dsimp only [p]
      rw [← norm_deriv_upperHalfPlaneBlaschke_ofReal ha x, ofReal_norm,
        ofReal_integral_eq_lintegral_ofReal
          (Complex.integrable_one_add_sq_div_sub_sq_of_measure_eq_zero hE hrhoE hx)
          (Eventually.of_forall fun _ => by positivity)]
    have hE_split : ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ =
        (∫⁻ x in E, ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ) +
          ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho := by
      have hmeas_B : Measurable (fun x : ℝ => ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ) := by
        have hfn : (fun x : ℝ => ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ) =
            fun x : ℝ => ENNReal.ofReal (p x) := by
          ext x; rw [← ofReal_norm, norm_deriv_upperHalfPlaneBlaschke_ofReal ha x]
        rw [hfn]; fun_prop
      rw [setLIntegral_congr_fun hEm hF_bd_enorm]
      exact lintegral_add_left hmeas_B _
    have hfin_Q : ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho < ⊤ :=
      lt_of_le_of_lt (by rw [hE_split]; exact le_add_of_nonneg_left (by positivity)) hfin
    have hQ_bound := lintegral_deriv_imag_le_nevanlinna_of_beta_zero hEsel hEm rho
      (fun y hy => by simpa [hbeta0] using hQ_imag y hy) hfin_Q
    have hB_bound := lintegral_deriv_upperHalfPlaneBlaschke_le hEsel hEm ha
    have hmeas_B_imag :
        AEMeasurable (fun y : ℝ => ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ)
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hfn : ∀ y ∈ Set.Ioi (0 : ℝ),
          ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ =
            ENNReal.ofReal (2 * a.im / (a.re ^ 2 + (y + a.im) ^ 2)) := fun y hy => by
        rw [← ofReal_norm, norm_deriv_upperHalfPlaneBlaschke_I_mul ha (le_of_lt hy)]
      exact (Measurable.aemeasurable (by fun_prop)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => (hfn y hy).symm)
    have hpt : ∀ y ∈ Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * I)‖ₑ ≤
        ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ + ‖deriv Q ((y : ℂ) * I)‖ₑ := by
      intro y hy
      let z : ℂ := (y : ℂ) * I
      have hzH : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < z.im; simpa [z] using hy
      have hzW₀ : z ∈ W₀ := hHW₀ (Or.inl hzH)
      have hBd := ((upperHalfPlaneBlaschke_differentiableOn a z hzW₀.2).differentiableAt
        (isOpen_compl_singleton.mem_nhds hzW₀.2)).hasDerivAt
      have hQd_at := ((hQd z hzW₀).differentiableAt (hW₀.mem_nhds hzW₀)).hasDerivAt
      have hF_ev : F =ᶠ[𝓝 z] (upperHalfPlaneBlaschke a * Q) :=
        eventuallyEq_of_mem (hW₀.mem_nhds hzW₀) fun w hw => hFBQ w hw
      rw [← ofReal_norm, hF_ev.deriv_eq, (hBd.mul hQd_at).deriv, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖deriv (upperHalfPlaneBlaschke a) z * Q z‖ ≤
          ‖deriv (upperHalfPlaneBlaschke a) z‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hQle z hzH)
      have h2 : ‖upperHalfPlaneBlaschke a z * deriv Q z‖ ≤ ‖deriv Q z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (mem_ball_zero_iff.mp (upperHalfPlaneBlaschke_mapsTo ha hzH)).le
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hF_imag_split := (setLIntegral_mono' measurableSet_Ioi hpt).trans_eq
      (lintegral_add_left' hmeas_B_imag _)
    calc
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * I)‖ₑ
          ≤ (∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) ((y : ℂ) * I)‖ₑ) +
              ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv Q ((y : ℂ) * I)‖ₑ := hF_imag_split
      _ ≤ ENNReal.ofReal (Real.pi / 2) *
              (∫⁻ x in E, ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ) +
            ENNReal.ofReal (Real.pi / 2) *
              ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho :=
          add_le_add hB_bound hQ_bound
      _ = ENNReal.ofReal (Real.pi / 2) * ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ := by
        rw [← mul_add, ← hE_split]
  · push Not at hzero
    have hFne : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E), F z ≠ 0 := by
      rintro z (hzH | ⟨x, hxE, rfl⟩)
      · exact hzero z hzH
      · intro h0; have := hunim x hxE; rw [h0, norm_zero] at this; exact one_ne_zero this.symm
    have hFle : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖F z‖ ≤ 1 := fun z hz =>
      (mem_ball_zero_iff.mp (hmaps hz)).le
    obtain ⟨rho, beta, hrho, hbeta, hrhoE, hF_imag, hF_bd⟩ :=
      exists_nevanlinna_data_of_zero_free hE hW hHW hF hFne hFle hunim
    have hF_bd_norm : ∀ x ∈ E,
        ‖deriv F (x : ℂ)‖ = beta + ∫ t, (1 + t ^ 2) / (t - x) ^ 2 ∂rho := fun x hx => by
      rw [hF_bd x hx, norm_mul, norm_mul, Complex.norm_I, one_mul, hunim x hx, mul_one,
        Complex.norm_real, Real.norm_of_nonneg]
      linarith [Complex.integral_one_add_sq_div_sub_sq_nonneg rho x]
    have hbeta0 : beta = 0 := eq_zero_of_le_norm_deriv hEsel hEm hbeta hfin fun x hx => by
      rw [hF_bd_norm x hx]
      linarith [Complex.integral_one_add_sq_div_sub_sq_nonneg rho x]
    have hE_eq : ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ =
        ∫⁻ x in E, ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / (t - x) ^ 2) ∂rho :=
      setLIntegral_congr_fun hEm fun x hx => by
        rw [← ofReal_norm, hF_bd_norm x hx, hbeta0, zero_add,
          ofReal_integral_eq_lintegral_ofReal
            (Complex.integrable_one_add_sq_div_sub_sq_of_measure_eq_zero hE hrhoE hx)
            (Eventually.of_forall fun _ => by positivity)]
    rw [hE_eq]
    exact lintegral_deriv_imag_le_nevanlinna_of_beta_zero hEsel hEm rho
      (fun y hy => by simpa [hbeta0] using hF_imag y hy) (hE_eq ▸ hfin)

/-- **Contact-selector estimate** for a finite union of open intervals `E = ⋃ i, J i` across which
`F` extends holomorphically to an open set `W`. -/
theorem contact_selector_estimate_of_iUnion {n : ℕ} {J : Fin n → Set ℝ} {E : Set ℝ} {F : ℂ → ℂ}
    {W : Set ℂ} (hJ : ∀ i, IsOpenInterval (J i)) (hE_eq : E = ⋃ i, J i) (hW : IsOpen W)
    (hHW : UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E) ⊆ W)
    (hF : DifferentiableOn ℂ F W)
    (hinj : InjOn F UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo F UpperHalfPlane.upperHalfPlaneSet (Metric.ball 0 1))
    (hEsel : IsContactSelector E)
    (hunim : ∀ x ∈ E, ‖F (x : ℂ)‖ = 1) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * I)‖ₑ ≤
      ENNReal.ofReal (Real.pi / 2) * ∫⁻ x in E, ‖deriv F (x : ℂ)‖ₑ :=
  contact_selector_estimate_of_isOpen (hE_eq ▸ isOpen_iUnion fun i => (hJ i).2.1)
    hW hHW hF hinj hmaps hEsel hunim

/-- **Contact-selector estimate** (intervalwise local extension form): `F : ℍ → 𝔻` is univalent
on `ℍ` and extends holomorphically across each pairwise-disjoint open interval `J i` with
unimodular boundary values on `J i`, with boundary derivative given by
`limUnder (𝓝[ℍ] x) (deriv F)`. -/
theorem contact_selector_estimate {n : ℕ} {J : Fin n → Set ℝ} {E : Set ℝ} {F : ℂ → ℂ}
    (hJ : ∀ i, IsOpenInterval (J i)) (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hE_eq : E = ⋃ i, J i)
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hinj : InjOn F UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo F UpperHalfPlane.upperHalfPlaneSet (Metric.ball 0 1))
    (hEsel : IsContactSelector E)
    (hext : ∀ i : Fin n, ∃ (U : Set ℂ) (F_i : ℂ → ℂ),
      IsOpen U ∧ ((↑) '' J i) ⊆ U ∧ DifferentiableOn ℂ F_i U ∧
      EqOn F_i F (U ∩ UpperHalfPlane.upperHalfPlaneSet) ∧
      ∀ x ∈ J i, ‖F_i (x : ℂ)‖ = 1) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * I)‖ₑ ≤
      ENNReal.ofReal (Real.pi / 2) *
        ∫⁻ x in E, ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ := by
  classical
  choose U F_i hU_open hJU hFi_diff hFi_eq hFi_unim using hext
  have hradius : ∀ (i : Fin n) (x : ℝ), x ∈ J i →
      ∃ r > 0, Metric.ball (x : ℂ) r ⊆ U i ∧ Set.Ioo (x - r) (x + r) ⊆ J i := by
    intro i x hx
    obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp (hU_open i) (x : ℂ)
      (hJU i (Set.mem_image_of_mem _ hx))
    obtain ⟨r₂, hr₂, hr₂J⟩ := Metric.isOpen_iff.mp (hJ i).2.1 x hx
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁U, fun t ht => hr₂J ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right r₁ r₂]
  let rOf : Fin n → ℝ → ℝ := fun i x =>
    if hx : x ∈ J i then (hradius i x hx).choose else 0
  let V' : Fin n → Set ℂ := fun i => ⋃ (x : ℝ) (_ : x ∈ J i), Metric.ball (x : ℂ) (rOf i x)
  have hV'_open : ∀ i, IsOpen (V' i) := fun i => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hJV' : ∀ i, ((↑) '' J i) ⊆ V' i := by
    rintro i _ ⟨x, hx, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self ?_⟩
    simpa [rOf, hx] using (hradius i x hx).choose_spec.1
  have hV'U : ∀ i, V' i ⊆ U i := by
    intro i z hz; rw [Set.mem_iUnion₂] at hz; obtain ⟨x, hx, hzx⟩ := hz
    simp only [rOf, hx, ↓reduceDIte] at hzx
    exact (hradius i x hx).choose_spec.2.1 hzx
  have hV'_re : ∀ i z, z ∈ V' i → z.re ∈ J i := by
    intro i z hz; rw [Set.mem_iUnion₂] at hz; obtain ⟨x, hx, hzx⟩ := hz
    simp only [rOf, hx, ↓reduceDIte] at hzx
    have hre : |z.re - x| < (hradius i x hx).choose := by
      have h1 : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (x : ℂ))
      exact h1.trans_lt (by simpa [Metric.mem_ball, Complex.dist_eq] using hzx)
    have hlt := abs_lt.mp hre
    exact (hradius i x hx).choose_spec.2.2 ⟨by linarith, by linarith⟩
  have hV'_disj : Pairwise fun i j => Disjoint (V' i) (V' j) := fun i j hij =>
    Set.disjoint_left.mpr fun z hzi hzj =>
      (Set.disjoint_left.mp (hdisj hij)) (hV'_re i z hzi) (hV'_re j z hzj)
  let W : Set ℂ := UpperHalfPlane.upperHalfPlaneSet ∪ ⋃ i, V' i
  have hW_open : IsOpen W :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.union (isOpen_iUnion hV'_open)
  have hHW : UpperHalfPlane.upperHalfPlaneSet ∪ ((↑) '' E) ⊆ W := by
    rintro z (hzH | ⟨x, hxE, rfl⟩)
    · exact Or.inl hzH
    · rw [hE_eq, Set.mem_iUnion] at hxE; obtain ⟨i, hxi⟩ := hxE
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hJV' i (Set.mem_image_of_mem _ hxi)⟩)
  let Fext : ℂ → ℂ := fun z =>
    if z ∈ UpperHalfPlane.upperHalfPlaneSet then F z
    else if h : ∃ i, z ∈ V' i then F_i h.choose z else 0
  have hFext_H : EqOn Fext F UpperHalfPlane.upperHalfPlaneSet := fun z hz => by
    dsimp only [Fext]; split_ifs; rfl
  have hFext_V : ∀ i, EqOn Fext (F_i i) (V' i) := by
    intro i z hz
    by_cases hzH : z ∈ UpperHalfPlane.upperHalfPlaneSet
    · simp only [Fext, hzH, ↓reduceIte]
      exact (hFi_eq i ⟨hV'U i hz, hzH⟩).symm
    · dsimp only [Fext]
      split_ifs with hex
      · have hj : hex.choose = i := by
          by_contra hne; exact (Set.disjoint_left.mp (hV'_disj hne)) hex.choose_spec hz
        rw [hj]
      · exact False.elim (hex ⟨i, hz⟩)
  have hFext_diff : DifferentiableOn ℂ Fext W := by
    refine differentiableOn_of_locally_differentiableOn fun z hz => ?_
    rcases hz with hzH | hzV
    · exact ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet, hzH,
        (hF.congr hFext_H).mono Set.inter_subset_right⟩
    · obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzV
      exact ⟨V' i, hV'_open i, hzi,
        (((hFi_diff i).mono (hV'U i)).congr (hFext_V i)).mono Set.inter_subset_right⟩
  have hunim_ext : ∀ x ∈ E, ‖Fext (x : ℂ)‖ = 1 := fun x hx => by
    rw [hE_eq, Set.mem_iUnion] at hx; obtain ⟨i, hxi⟩ := hx
    rw [hFext_V i (hJV' i (Set.mem_image_of_mem _ hxi))]
    exact hFi_unim i x hxi
  have hmain := contact_selector_estimate_of_iUnion hJ hE_eq hW_open hHW hFext_diff
    (hinj.congr fun _ hz => (hFext_H hz).symm) (fun z hz => (hFext_H hz).symm ▸ hmaps hz)
    hEsel hunim_ext
  have hLHS : ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv Fext ((y : ℂ) * I)‖ₑ =
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖deriv F ((y : ℂ) * I)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hzH : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((y : ℂ) * I).im; simpa using hy
    have hmem_z := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzH
    rw [(hFext_H.eventuallyEq_of_mem hmem_z).deriv_eq]
  have hE_open : IsOpen E := by rw [hE_eq]; exact isOpen_iUnion fun i => (hJ i).2.1
  have hRHS : ∫⁻ x in E, ‖deriv Fext (x : ℂ)‖ₑ =
      ∫⁻ x in E, ‖limUnder (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (deriv F)‖ₑ := by
    refine setLIntegral_congr_fun hE_open.measurableSet fun x hx => ?_
    rw [hE_eq, Set.mem_iUnion] at hx; obtain ⟨i, hxi⟩ := hx
    have hV_ev : Fext =ᶠ[𝓝 (x : ℂ)] F_i i :=
      (hFext_V i).eventuallyEq_of_mem ((hV'_open i).mem_nhds (hJV' i (Set.mem_image_of_mem _ hxi)))
    have hFi_deriv_cont : ContinuousAt (deriv (F_i i)) (x : ℂ) :=
      (((hFi_diff i).analyticOnNhd (hU_open i)).deriv (x : ℂ)
        (hJU i (Set.mem_image_of_mem _ hxi))).continuousAt
    have hderiv_ev : deriv F =ᶠ[𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)] deriv (F_i i) := by
      have hopen : IsOpen (U i ∩ UpperHalfPlane.upperHalfPlaneSet) :=
        (hU_open i).inter UpperHalfPlane.isOpen_upperHalfPlaneSet
      have hmem : U i ∩ UpperHalfPlane.upperHalfPlaneSet ∈
          𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ) :=
        Filter.mem_of_superset
          (inter_mem_nhdsWithin UpperHalfPlane.upperHalfPlaneSet
            ((hU_open i).mem_nhds (hJU i (Set.mem_image_of_mem _ hxi))))
          fun _ hz => ⟨hz.2, hz.1⟩
      filter_upwards [hmem] with z hz
      exact ((hFi_eq i).symm.eventuallyEq_of_mem (hopen.mem_nhds hz)).deriv_eq
    have htend : Tendsto (deriv F) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ))
        (𝓝 (deriv (F_i i) (x : ℂ))) :=
      (hFi_deriv_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hderiv_ev.symm
    have hne : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)).NeBot :=
      Real.nhdsWithin_upperHalfPlaneSet_neBot x
    rw [hV_ev.deriv_eq, htend.limUnder_eq]
  rw [hLHS, hRHS] at hmain
  exact hmain

/-! ### Section 4: Sharpness (`rem:sharpness`) -/

/-- For `a = u + i v` with `u > 0` and `v > 0`, the imaginary-axis integral of `|B_a'(iy)|`
over `(0, ∞)` equals `2 * (v / u) * arctan (u / v)`. -/
theorem selector_sharpness_imag_lintegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ y in Set.Ioi (0 : ℝ),
        ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + (v : ℂ) * I)) ((y : ℂ) * I)‖ₑ =
      ENNReal.ofReal (2 * (v / u) * Real.arctan (u / v)) := by
  let a : ℂ := (u : ℂ) + (v : ℂ) * I
  have ha : a ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < a.im; simp [a, hv]
  have hare : a.re = u := by simp [a]
  have haim : a.im = v := by simp [a]
  rw [lintegral_deriv_upperHalfPlaneBlaschke_imag_of_re_ne_zero ha (hare ▸ hu.ne'),
    hare, haim, abs_of_pos hu]

/-- For `a = u + i v` with `u > 0` and `v > 0`, the boundary integral of `|B_a'(x)|` over
`E = (-∞, 0)` equals `2 * arctan (v / u)`. -/
theorem selector_sharpness_boundary_lintegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ x in Set.Iio (0 : ℝ),
        ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + (v : ℂ) * I)) (x : ℂ)‖ₑ =
      ENNReal.ofReal (2 * Real.arctan (v / u)) := by
  let a : ℂ := (u : ℂ) + (v : ℂ) * I
  have ha : a ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < a.im; simp [a, hv]
  have hare : a.re = u := by simp [a]
  have haim : a.im = v := by simp [a]
  have hcongr : ∫⁻ x in Set.Iio (0 : ℝ), ‖deriv (upperHalfPlaneBlaschke a) (x : ℂ)‖ₑ =
      ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (2 * v / ((x - u) ^ 2 + v ^ 2)) :=
    setLIntegral_congr_fun measurableSet_Iio fun x _ => by
      rw [← ofReal_norm, norm_deriv_upperHalfPlaneBlaschke_ofReal ha x, hare, haim]
  rw [hcongr]
  have hneg_eq : ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (2 * v / ((x - u) ^ 2 + v ^ 2)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * v / ((t + u) ^ 2 + v ^ 2)) := by
    have hpre : Set.Iio (0 : ℝ) = Neg.neg ⁻¹' Set.Ioi (0 : ℝ) := by ext x; simp
    rw [hpre]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hswap := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ => ENNReal.ofReal (2 * v / ((t + u) ^ 2 + v ^ 2))) (Set.Ioi 0)
    rw [← hswap]
    refine setLIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) fun t _ => ?_
    rw [show (t - u) ^ 2 = (-t + u) ^ 2 by ring]
  rw [hneg_eq, lintegral_Ioi_two_mul_div_add_sq hv u hv]
  have hinv := Real.arctan_inv_of_pos (div_pos hv hu)
  rw [inv_div] at hinv
  rw [show 2 * (v / v) * (Real.pi / 2 - Real.arctan (u / v)) = 2 * Real.arctan (v / u) by
    rw [div_self hv.ne', hinv]; ring]

/-- **Sharpness of the contact-selector constant (`rem:sharpness`)**: for fixed `v > 0` and
`F_u = B_{u + iv}` on `E = (-∞, 0)`, as `u → ∞` (so `u / v → ∞`) the vertical integral is
asymptotic to `π v / u`, the boundary integral is asymptotic to `2 v / u`, and their ratio tends
to `π / 2`. -/
theorem selector_sharpness_tendsto {v : ℝ} (hv : 0 < v) :
    Tendsto (fun u : ℝ =>
        (∫⁻ y in Set.Ioi (0 : ℝ),
          ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + (v : ℂ) * I)) ((y : ℂ) * I)‖ₑ).toReal /
            (Real.pi * v / u))
        atTop (𝓝 1) ∧
      Tendsto (fun u : ℝ =>
        (∫⁻ x in Set.Iio (0 : ℝ),
          ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + (v : ℂ) * I)) (x : ℂ)‖ₑ).toReal /
            (2 * v / u))
        atTop (𝓝 1) ∧
      Tendsto (fun u : ℝ =>
        (∫⁻ y in Set.Ioi (0 : ℝ),
          ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + (v : ℂ) * I)) ((y : ℂ) * I)‖ₑ).toReal /
          (∫⁻ x in Set.Iio (0 : ℝ),
            ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + (v : ℂ) * I)) (x : ℂ)‖ₑ).toReal)
        atTop (𝓝 (Real.pi / 2)) := by
  have hlim_arctan : Tendsto (fun u : ℝ => Real.arctan (u / v)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hv)
  have hlim_eps : Tendsto (fun u : ℝ => v / u) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul v,
      by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu; exact div_ne_zero hv.ne' hu.ne'⟩
  have hslope0 : Tendsto (fun ε : ℝ => Real.arctan ε / ε) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
    have hderiv := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan (0 : ℝ))
    have hcongr : (slope Real.arctan 0 : ℝ → ℝ) =ᶠ[𝓝[≠] 0] fun ε : ℝ => Real.arctan ε / ε :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε _ => by
        simp [slope_def_field, Real.arctan_zero])
    exact (hderiv.congr' hcongr).trans (by simp)
  have hlim_slope : Tendsto (fun u : ℝ => Real.arctan (v / u) / (v / u)) atTop (𝓝 1) :=
    hslope0.comp hlim_eps
  refine ⟨?_, ?_, ?_⟩
  · have hlim_ratio : Tendsto (fun u : ℝ => Real.arctan (u / v) / (Real.pi / 2)) atTop (𝓝 1) := by
      simpa [div_self Real.pi_div_two_pos.ne'] using hlim_arctan.div_const (Real.pi / 2)
    refine hlim_ratio.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    rw [selector_sharpness_imag_lintegral hu hv,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le (div_pos hv hu).le)
        (Real.arctan_nonneg.mpr (div_pos hu hv).le))]
    field_simp [hu.ne', hv.ne', Real.pi_pos.ne']
  · refine hlim_slope.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    rw [selector_sharpness_boundary_lintegral hu hv,
      ENNReal.toReal_ofReal (mul_nonneg two_pos.le (Real.arctan_nonneg.mpr (div_pos hv hu).le))]
    field_simp [hu.ne', hv.ne']
  · have hquot : Tendsto (fun u : ℝ => Real.arctan (u / v) / (Real.arctan (v / u) / (v / u)))
        atTop (𝓝 (Real.pi / 2)) :=
      (hlim_arctan.div hlim_slope one_ne_zero).trans (by simp)
    refine hquot.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    rw [selector_sharpness_imag_lintegral hu hv, selector_sharpness_boundary_lintegral hu hv,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le (div_pos hv hu).le)
        (Real.arctan_nonneg.mpr (div_pos hu hv).le)),
      ENNReal.toReal_ofReal (mul_nonneg two_pos.le (Real.arctan_nonneg.mpr (div_pos hv hu).le))]
    have hat_ne : Real.arctan (v / u) ≠ 0 := (Real.arctan_pos.mpr (div_pos hv hu)).ne'
    field_simp [hu.ne', hv.ne', hat_ne]

/-- Specialization of `selector_sharpness_tendsto` at `v = 1`, witnessing that `(-∞, 0)` is a
contact selector, the Blaschke family `B_{u + i}` satisfies every hypothesis of the contact-selector
estimate, and the sharp ratio `π / 2` is approached as `u → ∞`. -/
theorem selector_sharpness :
    IsContactSelector (Set.Iio (0 : ℝ)) ∧
      (∀ u : ℝ, 0 < u →
        DifferentiableOn ℂ (upperHalfPlaneBlaschke ((u : ℂ) + I))
          ({starRingEnd ℂ ((u : ℂ) + I)}ᶜ) ∧
        InjOn (upperHalfPlaneBlaschke ((u : ℂ) + I)) UpperHalfPlane.upperHalfPlaneSet ∧
        MapsTo (upperHalfPlaneBlaschke ((u : ℂ) + I)) UpperHalfPlane.upperHalfPlaneSet
          (Metric.ball 0 1) ∧
        (∀ x ∈ Set.Iio (0 : ℝ), ‖upperHalfPlaneBlaschke ((u : ℂ) + I) (x : ℂ)‖ = 1) ∧
        ∫⁻ y in Set.Ioi (0 : ℝ),
            ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + I)) ((y : ℂ) * I)‖ₑ =
          ENNReal.ofReal (2 * u⁻¹ * Real.arctan u) ∧
        ∫⁻ x in Set.Iio (0 : ℝ),
            ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + I)) (x : ℂ)‖ₑ =
          ENNReal.ofReal (2 * Real.arctan u⁻¹)) ∧
      Tendsto (fun u : ℝ =>
        (∫⁻ y in Set.Ioi (0 : ℝ),
          ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + I)) ((y : ℂ) * I)‖ₑ).toReal /
          (∫⁻ x in Set.Iio (0 : ℝ),
            ‖deriv (upperHalfPlaneBlaschke ((u : ℂ) + I)) (x : ℂ)‖ₑ).toReal)
        atTop (𝓝 (Real.pi / 2)) := by
  refine ⟨isContactSelector_Iio, fun u hu => ?_, ?_⟩
  · have ha : (u : ℂ) + I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simp [UpperHalfPlane.upperHalfPlaneSet]
    refine ⟨upperHalfPlaneBlaschke_differentiableOn _,
      upperHalfPlaneBlaschke_injOn ha, upperHalfPlaneBlaschke_mapsTo ha,
      fun x _ => upperHalfPlaneBlaschke_norm_eq_one_ofReal (by simp) x, ?_, ?_⟩
    · simpa [one_div] using selector_sharpness_imag_lintegral hu one_pos
    · simpa [one_div] using selector_sharpness_boundary_lintegral hu one_pos
  · simpa using (selector_sharpness_tendsto (v := 1) one_pos).2.2

end Papers.arxiv_2608_12844

end
