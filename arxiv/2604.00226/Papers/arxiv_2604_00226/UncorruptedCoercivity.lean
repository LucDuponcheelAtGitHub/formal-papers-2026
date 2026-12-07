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

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2604_00226.SmoothingStability
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak Lower Semicontinuity and Coercivity for Uncorrupted Objectives

This module establishes sequential weak lower semicontinuity and norm coercivity for the
uncorrupted augmented CVaR objective `φ` and its `δ`-smoothed counterpart `φ^δ` from Section 3 of
Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`).

## Main declarations

* `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_controlObj`,
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_expectation_comp`,
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_expectation_posPart`,
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_uncorruptedObj`,
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_smoothedObj`.
* `Papers.«arxiv-2604.00226».isNormCoerciveOn_uncorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_uncorruptedObj_of_coercive`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_smoothedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_smoothedObj_of_coercive`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Proposition 3.1:
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_expectation_posPart`,
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_uncorruptedObj`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_uncorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_uncorruptedObj_of_coercive`.
* `Preprint.tex` (`arXiv:2604.00226v2`), Section 3.2
  (existence remark for `φ^δ`):
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_smoothedObj`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_smoothedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_smoothedObj_of_coercive`.

## Source notes

* In `arXiv:2604.00226v2`, Proposition 3.1 and the Section
  3.2 existence remark state that `φ` and `φ^δ` are coercive on `Z_ad × ℝ` whenever `Z_ad` is
  bounded or `f₀` is coercive, omitting a uniform lower bound on `g` in the unbounded-`Z_ad`,
  coercive-`f₀` case. The bounded-`Z_ad` coercivity theorems require no lower bound on `g`, while
  the coercive-`f₀` coercivity theorems include the explicit lower-bound hypothesis on `g`.
-/

public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Private measurability and `EReal` helpers -/

section Helpers

private lemma lowerSemicontinuous_of_coe_ereal {U : Type*} [TopologicalSpace U] {g : U → ℝ}
    (hg : LowerSemicontinuous (fun u ↦ (g u : EReal))) :
    LowerSemicontinuous g := by
  intro u y hy
  filter_upwards [hg u (y : EReal) (EReal.coe_lt_coe_iff.mpr hy)] with v hv
  exact EReal.coe_lt_coe_iff.mp hv

private lemma measurable_of_isWeakSeqLowerSemicontinuous {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {g : U → ℝ} (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal))) :
    Measurable g :=
  (lowerSemicontinuous_of_coe_ereal hg.lowerSemicontinuous).measurable

private lemma coe_ennreal_liminf_eq (a : ℕ → ℝ≥0∞) :
    ((liminf a atTop : ℝ≥0∞) : EReal) = liminf (fun n ↦ (a n : EReal)) atTop := by
  have hmono : Monotone ((↑) : ℝ≥0∞ → EReal) := fun _ _ h ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  exact Monotone.map_liminf_of_continuousAt (F := atTop) hmono a
    continuous_coe_ennreal_ereal.continuousAt (by isBoundedDefault) (by isBoundedDefault)

private lemma ofReal_le_liminf_ofReal_of_ereal {x : ℝ} {u : ℕ → ℝ}
    (hx0 : 0 ≤ x) (hu0 : ∀ n, 0 ≤ u n)
    (h : (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop) :
    ENNReal.ofReal x ≤ liminf (fun n ↦ ENNReal.ofReal (u n)) atTop := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_ennreal_liminf_eq]
  have hx' : (ENNReal.ofReal x : EReal) = (x : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hx0]
  have hu' : (fun n ↦ (ENNReal.ofReal (u n) : EReal)) = fun n ↦ (u n : EReal) := by
    ext n
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hu0 n)]
  rw [hx', hu']
  exact h

private lemma exists_lower_bound_on_of_iInf_ne_bot {Z : Type*} {Z_ad : Set Z} {f₀ : Z → EReal}
    (hne : (⨅ z ∈ Z_ad, f₀ z) ≠ ⊥) :
    ∃ m₀ : ℝ, ∀ z ∈ Z_ad, (m₀ : EReal) ≤ f₀ z := by
  set m : EReal := ⨅ z ∈ Z_ad, f₀ z
  induction hm : m with
  | bot => exact False.elim (hne hm)
  | top =>
    refine ⟨0, fun z hz ↦ ?_⟩
    exact le_top.trans (hm ▸ biInf_le f₀ hz)
  | coe r =>
    refine ⟨r, fun z hz ↦ ?_⟩
    exact hm ▸ biInf_le f₀ hz

private lemma coe_ennreal_eq_coe_toReal {I : ℝ≥0∞} (hI : I ≠ ⊤) :
    (I : EReal) = (I.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hI]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma ereal_add_nonneg_le_coe_imp {a b t : ℝ} {κ : ℝ} (hκ : 0 < κ) {I : ℝ≥0∞}
    (h : (a : EReal) + (b : EReal) + (κ : EReal) * (I : EReal) ≤ (t : EReal)) :
    I ≠ ⊤ ∧ a + b + κ * I.toReal ≤ t := by
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hκ, ← EReal.coe_add,
      EReal.coe_add_top] at h
    exact not_le_of_gt (EReal.coe_lt_top t) h
  refine ⟨hI_ne_top, ?_⟩
  rw [coe_ennreal_eq_coe_toReal hI_ne_top, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  exact h

end Helpers

/-! ### Weak sequential lower semicontinuity -/

section WeakLSC

/-- The augmented deterministic control objective `controlObj f₀` is sequentially weakly lower
semicontinuous on `Z × ℝ` whenever `f₀` is sequentially weakly lower semicontinuous on `Z`. -/
theorem isWeakSeqLowerSemicontinuous_controlObj {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f₀ : Z → EReal}
    (hf₀ : TauCeti.IsWeakSeqLowerSemicontinuous f₀) :
    TauCeti.IsWeakSeqLowerSemicontinuous (controlObj f₀) := by
  have h1 : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : Z × ℝ ↦ f₀ p.1) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro p u hu
    exact TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hf₀ (tendsto_toWeakSpace_prod_iff.mp hu).1
  have h2 : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : Z × ℝ ↦ (p.2 : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro p u hu
    have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) :=
      tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp hu).2
    exact (((continuous_coe_real_ereal.tendsto p.2).comp hγ).liminf_eq).ge
  have heq : controlObj f₀ = fun p : Z × ℝ ↦ f₀ p.1 + (p.2 : EReal) :=
    funext (controlObj_def f₀)
  rw [heq]
  exact h1.add h2

/-- The composed expectation `(z, γ) ↦ ∫ ψ(g(s(ξ, z)) - γ) dℙ(ξ)` (valued in `EReal` via
`lintegral`) is sequentially weakly lower semicontinuous on `Z × ℝ` under `WeakSolutionMapAssump`,
weak sequential lower semicontinuity of `g`, nonnegativity, measurability, and `liminf`
stability of `ψ`. -/
theorem isWeakSeqLowerSemicontinuous_expectation_comp {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} {g : U → ℝ} {s : Ξ → Z → U} {ψ : ℝ → ℝ}
    (hs : WeakSolutionMapAssump ℙ s)
    (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) (hψ_meas : Measurable ψ)
    (hψ_liminf : ∀ {x : ℝ} {u : ℕ → ℝ},
      (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop →
      (ψ x : EReal) ≤ liminf (fun n ↦ (ψ (u n) : EReal)) atTop) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun p : Z × ℝ ↦
        ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal)) := by
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hg
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro p u hu
  obtain ⟨hz, hγ_weak⟩ := tendsto_toWeakSpace_prod_iff.mp hu
  have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := tendsto_toWeakSpace_real_iff.mp hγ_weak
  have hae : ∀ᵐ ξ ∂ℙ,
      ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ≤
        liminf (fun n ↦ ENNReal.ofReal (ψ (reducedObj g s (u n).1 (u n).2 ξ))) atTop := by
    filter_upwards [hs.ae_weak_tendsto hz] with ξ hξ
    have hg_lim : (g (s ξ p.1) : EReal) ≤ liminf (fun n ↦ (g (s ξ (u n).1) : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hg hξ
    have hneg_lim :
        liminf (fun n ↦ (-(u n).2 : EReal)) atTop = (-p.2 : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-p.2)).comp hγ.neg).liminf_eq
    have hsub :
        ((reducedObj g s p.1 p.2 ξ : ℝ) : EReal) ≤
          liminf (fun n ↦ ((reducedObj g s (u n).1 (u n).2 ξ : ℝ) : EReal)) atTop := by
      have hadd : (g (s ξ p.1) : EReal) + (-p.2 : EReal) ≤
          liminf (fun n ↦ (g (s ξ (u n).1) : EReal) + (-(u n).2 : EReal)) atTop :=
        (add_le_add hg_lim hneg_lim.ge).trans EReal.le_liminf_add
      simpa only [reducedObj_apply, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hadd
    exact ofReal_le_liminf_ofReal_of_ereal (hψ_nonneg _) (fun _ ↦ hψ_nonneg _) (hψ_liminf hsub)
  have hmeas_n :
      ∀ n, Measurable (fun ξ ↦ ENNReal.ofReal (ψ (reducedObj g s (u n).1 (u n).2 ξ))) := by
    intro n
    simp_rw [reducedObj_apply]
    exact ENNReal.measurable_ofReal.comp
      (hψ_meas.comp ((hg_meas.comp (hs.measurable_fst (u n).1)).sub measurable_const))
  have hfatou :
      ∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ ≤
        liminf (fun n ↦ ∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s (u n).1 (u n).2 ξ)) ∂ℙ) atTop :=
    (lintegral_mono_ae hae).trans (lintegral_liminf_le hmeas_n)
  rw [← coe_ennreal_liminf_eq]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfatou

/-- The expectation term `(z, γ) ↦ ∫ (g(s(ξ, z)) - γ)_+ dℙ(ξ)` (valued in `EReal` via `lintegral`)
is sequentially weakly lower semicontinuous on `Z × ℝ`. -/
theorem isWeakSeqLowerSemicontinuous_expectation_posPart {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal))) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun p : Z × ℝ ↦
        ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal)) :=
  isWeakSeqLowerSemicontinuous_expectation_comp hs hg posPart_nonneg continuous_posPart.measurable
    posPart_le_liminf_of_le_liminf

/-- The uncorrupted objective functional `uncorruptedObj ℙ κ f₀ g s` is sequentially weakly lower
semicontinuous on `Z × ℝ` for every `κ ≥ 0`. -/
theorem isWeakSeqLowerSemicontinuous_uncorruptedObj {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} {κ : ℝ} (hκ : 0 ≤ κ) {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    TauCeti.IsWeakSeqLowerSemicontinuous (uncorruptedObj ℙ κ f₀ g s) := by
  have heq : uncorruptedObj ℙ κ f₀ g s = fun p : Z × ℝ ↦ controlObj f₀ p +
      (κ : EReal) *
        ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) :=
    funext (uncorruptedObj_def ℙ κ f₀ g s)
  rw [heq]
  exact (isWeakSeqLowerSemicontinuous_controlObj hfg.weakLsc_f₀).add
    ((isWeakSeqLowerSemicontinuous_expectation_posPart hs hfg.weakLsc_g).const_mul hκ)

/-- The `δ`-smoothed uncorrupted objective functional `smoothedObj ℙ μ ζ δ κ f₀ g s` is
sequentially weakly lower semicontinuous on `Z × ℝ` for every `δ > 0` and `κ ≥ 0`. -/
theorem isWeakSeqLowerSemicontinuous_smoothedObj {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    TauCeti.IsWeakSeqLowerSemicontinuous (smoothedObj ℙ μ ζ δ κ f₀ g s) := by
  rw [smoothedObj_eq_probIntegral_fun hμ ζ δ κ f₀ g s]
  refine (isWeakSeqLowerSemicontinuous_controlObj hfg.weakLsc_f₀).add ?_
  exact (isWeakSeqLowerSemicontinuous_expectation_comp hs hfg.weakLsc_g
    (smoothPosPart_nonneg hζ hδ) (lipschitzWith_one_smoothPosPart hζ hδ).continuous.measurable
    (smoothPosPart_le_liminf_of_le_liminf hζ hδ)).const_mul hκ

end WeakLSC

/-! ### Norm coercivity -/

section Coercivity

private lemma isNormCoerciveOn_augmented_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U} {ψ : ℝ → ℝ}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hψ_meas : Measurable ψ)
    (hψ_lb : ∃ C : ℝ, ∀ x : ℝ, x - C ≤ ψ x) :
    TauCeti.IsNormCoerciveOn
      (fun p : Z × ℝ ↦
        controlObj f₀ p +
          (κ : EReal) *
            ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal))
      (Z_ad ×ˢ univ) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hfg.weakLsc_g
  obtain ⟨C, hC⟩ := hψ_lb
  have hf₀_ne_bot : (⨅ z ∈ Z_ad, f₀ z) ≠ ⊥ :=
    TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn hZ hZad_ne
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
      (hfg.weakLsc_f₀.isWeakSeqLowerSemicontinuousOn Z_ad) (Or.inl hZad_bdd)
      fun z _ ↦ (TauCeti.isProper_iff.mp hfg.proper_f₀).1 z
  obtain ⟨m₀, hm₀⟩ := exists_lower_bound_on_of_iInf_ne_bot hf₀_ne_bot
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hZad_bdd
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  by_contra hnot_bdd
  set S : Set (Z × ℝ) :=
    {p ∈ Z_ad ×ˢ univ |
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) ≤ t}
  have hγ_unbdd : ∀ n : ℕ, ∃ p ∈ S, (n : ℝ) < |p.2| := by
    intro n
    by_contra hle
    push Not at hle
    apply hnot_bdd
    refine isBounded_iff_forall_norm_le.mpr ⟨max R n, fun p hp ↦ ?_⟩
    rw [Prod.norm_def]
    exact max_le ((hR p.1 hp.1.1).trans (le_max_left R n))
      ((by simpa [Real.norm_eq_abs] using hle p hp : ‖p.2‖ ≤ n).trans (le_max_right R n))
  choose p hpS hp_gt using hγ_unbdd
  have hγ_le : ∀ n, (p n).2 ≤ t - m₀ := by
    intro n
    have hbound := (hpS n).2
    have h1 : (m₀ : EReal) + ((p n).2 : EReal) ≤ controlObj f₀ (p n) := by
      rw [controlObj_def]
      exact add_le_add (hm₀ (p n).1 (hpS n).1.1) le_rfl
    have h2 : (0 : EReal) ≤
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s (p n).1 (p n).2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) :=
      mul_nonneg (EReal.coe_nonneg.mpr hκ_pos.le) (EReal.coe_ennreal_nonneg _)
    have h3 : (m₀ : EReal) + ((p n).2 : EReal) ≤ (t : EReal) :=
      h1.trans ((le_add_of_nonneg_right h2).trans hbound)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    linarith
  have hγ_atBot : Tendsto (fun n ↦ (p n).2) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (max (t - m₀) (-b))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_gt : max (t - m₀) (-b) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have habs : (n : ℝ) < |(p n).2| := hp_gt n
    have hlt_neg : (p n).2 < -(n : ℝ) := by
      rcases lt_or_ge (p n).2 0 with hneg | hnn
      · rw [abs_of_neg hneg] at habs; linarith
      · rw [abs_of_nonneg hnn] at habs
        linarith [hγ_le n, le_max_left (t - m₀) (-b)]
    linarith [le_max_right (t - m₀) (-b)]
  have hz_bdd : IsBounded (range (fun n ↦ (p n).1)) :=
    hZad_bdd.subset (range_subset_iff.mpr fun n ↦ (hpS n).1.1)
  have hcomp : IsCompact (closure (toWeakSpace ℝ Z '' range (fun n ↦ (p n).1))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ) (E := Z) hZ hz_bdd
  obtain ⟨zStar, σ, hσ, hz_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (u := fun n ↦ (p n).1) hcomp
      (fun n ↦ mem_range_self n)
  let u : ℕ → Z := fun k ↦ (p (σ k)).1
  let β : ℕ → ℝ := fun k ↦ (p (σ k)).2
  have hβ_atBot : Tendsto β atTop atBot := hγ_atBot.comp hσ.tendsto_atTop
  have hnegβ_atTop : Tendsto (fun k ↦ -β k) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hβ_atBot
  let F : ℕ → Ξ → ℝ≥0∞ := fun k ξ ↦
    ENNReal.ofReal (ψ (reducedObj g s (u k) (β k) ξ) / (-β k))
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦ by
    dsimp only [F]
    simp_rw [reducedObj_apply]
    exact ENNReal.measurable_ofReal.comp
      ((hψ_meas.comp ((hg_meas.comp (hs.measurable_fst (u k))).sub measurable_const)).div_const _)
  have hae_one : ∀ᵐ ξ ∂ℙ, (1 : ℝ≥0∞) ≤ liminf (fun k ↦ F k ξ) atTop := by
    filter_upwards [hs.ae_weak_tendsto hz_weak] with ξ hξ
    have hg_lim : (g (s ξ zStar) : EReal) ≤ liminf (fun k ↦ (g (s ξ (u k)) : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_g hξ
    have hg_ev : ∀ᶠ k in atTop, g (s ξ zStar) - 1 < g (s ξ (u k)) := by
      have hlt : ((g (s ξ zStar) - 1 : ℝ) : EReal) <
          liminf (fun k ↦ (g (s ξ (u k)) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hg_lim
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ hk ↦ EReal.coe_lt_coe_iff.mp hk
    have hlow_tendsto :
        Tendsto (fun k ↦ ENNReal.ofReal ((g (s ξ zStar) - 1 - C) / (-β k) + 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k ↦ (g (s ξ zStar) - 1 - C) / (-β k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnegβ_atTop
      have hreal : Tendsto (fun k ↦ (g (s ξ zStar) - 1 - C) / (-β k) + 1) atTop (𝓝 1) := by
        simpa using hdiv.add tendsto_const_nhds
      have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hcomp
    have hev_le :
        ∀ᶠ k in atTop, ENNReal.ofReal ((g (s ξ zStar) - 1 - C) / (-β k) + 1) ≤ F k ξ := by
      filter_upwards [hg_ev, hnegβ_atTop.eventually_gt_atTop 0] with k hgk hpos
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : g (s ξ zStar) - 1 - C + (-β k) ≤ ψ (reducedObj g s (u k) (β k) ξ) := by
        rw [reducedObj_apply]
        have h2 := hC (g (s ξ (u k)) - β k)
        linarith
      have h3 : (g (s ξ zStar) - 1 - C + (-β k)) / (-β k) =
          (g (s ξ zStar) - 1 - C) / (-β k) + 1 := by
        have hβ_ne : β k ≠ 0 := by linarith
        field_simp [hpos.ne', hβ_ne]
        ring
      rw [← h3]
      exact div_le_div_of_nonneg_right h1 hpos.le
    exact hlow_tendsto.liminf_eq.ge.trans (liminf_le_liminf hev_le)
  have hint_upper :
      ∀ᶠ k in atTop, ∫⁻ ξ, F k ξ ∂ℙ ≤ ENNReal.ofReal (((t - m₀) / (-β k) + 1) / κ) := by
    filter_upwards [hnegβ_atTop.eventually_gt_atTop 0] with k hpos
    have hbound := (hpS (σ k)).2
    have h1 : (m₀ : EReal) + (β k : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s (u k) (β k) ξ)) ∂ℙ : ℝ≥0∞) : EReal) ≤
        (t : EReal) := by
      have hctrl : (m₀ : EReal) + (β k : EReal) ≤ controlObj f₀ (u k, β k) := by
        rw [controlObj_mk]
        exact add_le_add (hm₀ (u k) (hpS (σ k)).1.1) le_rfl
      exact (add_le_add hctrl le_rfl).trans hbound
    obtain ⟨hI_ne_top, hreal_le⟩ := ereal_add_nonneg_le_coe_imp hκ_pos h1
    set I : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s (u k) (β k) ξ)) ∂ℙ
    have hFk_eq : ∫⁻ ξ, F k ξ ∂ℙ = ENNReal.ofReal ((-β k)⁻¹) * I := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ξ ↦ ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    rw [hFk_eq, ← ENNReal.ofReal_toReal hI_ne_top,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hI_le : I.toReal ≤ (t - m₀ + (-β k)) / κ := by
      rw [le_div_iff₀ hκ_pos]
      linarith
    calc (-β k)⁻¹ * I.toReal
        ≤ (-β k)⁻¹ * ((t - m₀ + (-β k)) / κ) :=
          mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hpos.le)
      _ = ((t - m₀) / (-β k) + 1) / κ := by
          have hβ_ne : β k ≠ 0 := by linarith
          field_simp [hpos.ne', hκ_pos.ne', hβ_ne]
          ring
  have hupper_tendsto :
      Tendsto (fun k ↦ ENNReal.ofReal (((t - m₀) / (-β k) + 1) / κ)) atTop
        (𝓝 (ENNReal.ofReal (1 / κ))) := by
    have hdiv : Tendsto (fun k ↦ (t - m₀) / (-β k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnegβ_atTop
    have hadd : Tendsto (fun k ↦ (t - m₀) / (-β k) + 1) atTop (𝓝 (0 + 1)) :=
      hdiv.add tendsto_const_nhds
    rw [zero_add] at hadd
    have hreal : Tendsto (fun k ↦ ((t - m₀) / (-β k) + 1) / κ) atTop (𝓝 (1 / κ)) :=
      hadd.div_const κ
    exact (ENNReal.continuous_ofReal.tendsto (1 / κ)).comp hreal
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / κ) := by
    calc (1 : ℝ≥0∞)
        = ∫⁻ _ξ, (1 : ℝ≥0∞) ∂ℙ := by simp
      _ ≤ ∫⁻ ξ, liminf (fun k ↦ F k ξ) atTop ∂ℙ := lintegral_mono_ae hae_one
      _ ≤ liminf (fun k ↦ ∫⁻ ξ, F k ξ ∂ℙ) atTop := lintegral_liminf_le hF_meas
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (((t - m₀) / (-β k) + 1) / κ)) atTop :=
          liminf_le_liminf hint_upper
      _ = ENNReal.ofReal (1 / κ) := hupper_tendsto.liminf_eq
  rw [← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg zero_le_one hκ_pos.le)] at h1_le
  have hκ_le : κ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1_le hκ_pos.le
    rw [one_mul, div_mul_cancel₀ _ hκ_pos.ne'] at hmul
    exact hmul
  linarith

private lemma isNormCoerciveOn_augmented_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U} {ψ : ℝ → ℝ}
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    (hψ_lb : ∃ C : ℝ, ∀ x : ℝ, x - C ≤ ψ x) :
    TauCeti.IsNormCoerciveOn
      (fun p : Z × ℝ ↦
        controlObj f₀ p +
          (κ : EReal) *
            ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal))
      (Z_ad ×ˢ univ) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨c, hc⟩ := hg_bdd
  obtain ⟨C, hC⟩ := hψ_lb
  have hf₀_ne_bot : (⨅ z ∈ Z_ad, f₀ z) ≠ ⊥ :=
    TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn hZ hZad_ne
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
      (hf₀_lsc.isWeakSeqLowerSemicontinuousOn Z_ad) (Or.inr hf₀_coerc)
      fun z _ ↦ (TauCeti.isProper_iff.mp hf₀_proper).1 z
  obtain ⟨m₀, hm₀⟩ := exists_lower_bound_on_of_iInf_ne_bot hf₀_ne_bot
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  set r₀ : ℝ := min 0 (κ * (c - C))
  have hZ_bdd : IsBounded {z ∈ Z_ad | f₀ z ≤ ((t - r₀ : ℝ) : EReal)} :=
    TauCeti.isNormCoerciveOn_iff.mp hf₀_coerc (t - r₀)
  set M : ℝ := max (|t - m₀|) (|(t - m₀ - κ * (c - C)) / (κ - 1)|)
  have hγ_bdd : IsBounded (Metric.closedBall (0 : ℝ) M) := Metric.isBounded_closedBall
  refine (hZ_bdd.prod hγ_bdd).subset fun p hp ↦ ?_
  have hI_ge : ENNReal.ofReal (c - C - p.2) ≤
      ∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ := by
    calc ENNReal.ofReal (c - C - p.2)
        = ∫⁻ _ξ, ENNReal.ofReal (c - C - p.2) ∂ℙ := by simp
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ := by
          refine lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [reducedObj_apply]
          have h1 := hC (g (s ξ p.1) - p.2)
          have h2 := hc (s ξ p.1)
          linarith
  have hI_ereal : ((c - C - p.2 : ℝ) : EReal) ≤
      ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) := by
    have hmax : ((c - C - p.2 : ℝ) : EReal) ≤ (ENNReal.ofReal (c - C - p.2) : EReal) := by
      rw [EReal.coe_ennreal_ofReal]
      exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
    exact hmax.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hI_ge)
  have hbound : f₀ p.1 + (p.2 : EReal) +
      (κ : EReal) *
        ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) ≤
      (t : EReal) := by
    simpa only [controlObj_def] using hp.2
  have h1_le : (m₀ : EReal) + (p.2 : EReal) +
      (κ : EReal) *
        ((∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) ≤
      (t : EReal) :=
    (add_le_add (add_le_add (hm₀ p.1 hp.1.1) le_rfl) le_rfl).trans hbound
  obtain ⟨hI_ne_top, hreal_le⟩ := ereal_add_nonneg_le_coe_imp hκ_pos h1_le
  set I : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal (ψ (reducedObj g s p.1 p.2 ξ)) ∂ℙ
  have hI_toReal_ge : c - C - p.2 ≤ I.toReal := by
    rw [← EReal.coe_le_coe_iff]
    exact (coe_ennreal_eq_coe_toReal hI_ne_top) ▸ hI_ereal
  have hI_toReal_nn : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  have hγ_hi : p.2 ≤ t - m₀ := by nlinarith
  have hγ_lo : -((t - m₀ - κ * (c - C)) / (κ - 1)) ≤ p.2 := by
    have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
    have hlin : κ * (c - C - p.2) ≤ κ * I.toReal := mul_le_mul_of_nonneg_left hI_toReal_ge hκ_pos.le
    have hstep : (κ - 1) * (-p.2) ≤ t - m₀ - κ * (c - C) := by linarith
    have hdiv : -p.2 ≤ (t - m₀ - κ * (c - C)) / (κ - 1) := (le_div_iff₀ hκ1).mpr (by linarith)
    linarith
  have hR_ge : r₀ ≤ p.2 + κ * I.toReal := by
    rcases le_or_gt 0 p.2 with hnn | hneg
    · exact (min_le_left 0 _).trans (by nlinarith)
    · have hlin : κ * (c - C - p.2) ≤ κ * I.toReal :=
        mul_le_mul_of_nonneg_left hI_toReal_ge hκ_pos.le
      exact (min_le_right 0 _).trans (by nlinarith)
  have hf₀_le : f₀ p.1 ≤ ((t - r₀ : ℝ) : EReal) := by
    have hI_eq := coe_ennreal_eq_coe_toReal hI_ne_top
    induction hf : f₀ p.1 with
    | bot => exact bot_le
    | top =>
      rw [hf, hI_eq, ← EReal.coe_mul, EReal.top_add_coe, EReal.top_add_coe] at hbound
      exact False.elim (not_le_of_gt (EReal.coe_lt_top t) hbound)
    | coe v =>
      rw [hf, hI_eq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hbound
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine ⟨⟨hp.1.1, hf₀_le⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  constructor
  · have h1 : -|(t - m₀ - κ * (c - C)) / (κ - 1)| ≤ -((t - m₀ - κ * (c - C)) / (κ - 1)) :=
      neg_le_neg (le_abs_self _)
    linarith [le_max_right (|t - m₀|) (|(t - m₀ - κ * (c - C)) / (κ - 1)|)]
  · exact (hγ_hi.trans (le_abs_self _)).trans (le_max_left _ _)

/-- Norm coercivity of `uncorruptedObj ℙ κ f₀ g s` on `Z_ad ×ˢ univ` when `Z_ad` is bounded,
requiring no lower bound on `g`. -/
theorem isNormCoerciveOn_uncorruptedObj_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    TauCeti.IsNormCoerciveOn (uncorruptedObj ℙ κ f₀ g s) (Z_ad ×ˢ univ) := by
  have heq : uncorruptedObj ℙ κ f₀ g s = fun p : Z × ℝ ↦ controlObj f₀ p +
      (κ : EReal) *
        ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) :=
    funext (uncorruptedObj_def ℙ κ f₀ g s)
  rw [heq]
  exact isNormCoerciveOn_augmented_of_isBounded hκ hZ hZad_ne hZad_closed hZad_conv hZad_bdd hs hfg
    continuous_posPart.measurable ⟨0, fun x ↦ by simp [posPart_def]⟩

/-- Norm coercivity of `uncorruptedObj ℙ κ f₀ g s` on `Z_ad ×ˢ univ` when `f₀` is coercive on
`Z_ad` and `g` is bounded below. -/
theorem isNormCoerciveOn_uncorruptedObj_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) :
    TauCeti.IsNormCoerciveOn (uncorruptedObj ℙ κ f₀ g s) (Z_ad ×ˢ univ) := by
  have heq : uncorruptedObj ℙ κ f₀ g s = fun p : Z × ℝ ↦ controlObj f₀ p +
      (κ : EReal) *
        ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) :=
    funext (uncorruptedObj_def ℙ κ f₀ g s)
  rw [heq]
  exact isNormCoerciveOn_augmented_of_coercive hκ hZ hZad_ne hZad_closed hZad_conv hf₀_proper
    hf₀_lsc hf₀_coerc hg_bdd ⟨0, fun x ↦ by simp [posPart_def]⟩

/-- Norm coercivity of `smoothedObj ℙ μ ζ δ κ f₀ g s` on `Z_ad ×ˢ univ` when `Z_ad` is bounded. -/
theorem isNormCoerciveOn_smoothedObj_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    TauCeti.IsNormCoerciveOn (smoothedObj ℙ μ ζ δ κ f₀ g s) (Z_ad ×ˢ univ) := by
  rw [smoothedObj_eq_probIntegral_fun hμ ζ δ κ f₀ g s]
  refine isNormCoerciveOn_augmented_of_isBounded hκ hZ hZad_ne hZad_closed hZad_conv hZad_bdd hs
    hfg (lipschitzWith_one_smoothPosPart hζ hδ).continuous.measurable
    ⟨δ * smoothingLowerConst ζ, fun x ↦ ?_⟩
  have hlo := (smoothPosPart_sub_posPart_bounds hζ hδ x).1
  linarith [le_max_right (0 : ℝ) x]

/-- Norm coercivity of `smoothedObj ℙ μ ζ δ κ f₀ g s` on `Z_ad ×ˢ univ` when `f₀` is coercive on
`Z_ad` and `g` is bounded below. -/
theorem isNormCoerciveOn_smoothedObj_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Ξ]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) :
    TauCeti.IsNormCoerciveOn (smoothedObj ℙ μ ζ δ κ f₀ g s) (Z_ad ×ˢ univ) := by
  rw [smoothedObj_eq_probIntegral_fun hμ ζ δ κ f₀ g s]
  refine isNormCoerciveOn_augmented_of_coercive hκ hZ hZad_ne hZad_closed hZad_conv hf₀_proper
    hf₀_lsc hf₀_coerc hg_bdd ⟨δ * smoothingLowerConst ζ, fun x ↦ ?_⟩
  have hlo := (smoothPosPart_sub_posPart_bounds hζ hδ x).1
  linarith [le_max_right (0 : ℝ) x]

end Coercivity

end Papers.arxiv_2604_00226
