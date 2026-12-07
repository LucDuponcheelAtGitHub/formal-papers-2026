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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2604_00226.UncorruptedCoercivity
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Existence of Minimizers for Uncorrupted Objectives and Rockafellians

This module establishes existence of minimizers for the uncorrupted augmented CVaR objective `φ`,
the uncorrupted Rockafellian `Φ`, their extended-real-state counterparts `uncorruptedObjEReal` and
`uncorruptedRockafellianEReal` (`g : U → EReal`), the `δ`-smoothed objective `φ^δ`, and the
`δ`-smoothed Rockafellian `Φ^δ` from Section 3 of Antil, Bustos, Carney, and Venegas
(`arXiv:2604.00226v2`), together with genuine-carrier counterexamples showing why boundedness below
is needed when `Z_ad` is unbounded and why `g u ≠ ⊥` is needed for extended-real objectives, plus an
unconditional joint-hypothesis non-vacuity witness on `(ℝ, volume.restrict [0, 1])`.

## Main declarations

* `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObj_of_coercive`.
* `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellian_of_coercive`.
* `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObjEReal_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObjEReal_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellianEReal_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellianEReal_of_coercive`.
* `Papers.«arxiv-2604.00226».exists_minimizer_smoothedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedObj_of_coercive`.
* `Papers.«arxiv-2604.00226».exists_minimizer_smoothedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedRockafellian_of_coercive`.
* `Papers.«arxiv-2604.00226».witness_exists_minimizer_uncorrupted`.
* `Papers.«arxiv-2604.00226».not_exists_minimizer_uncorrupted_of_unbounded_g`,
  `Papers.«arxiv-2604.00226».not_exists_minimizer_uncorruptedEReal_of_eq_bot`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Proposition 3.1:
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObj_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObjEReal_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedObjEReal_of_coercive`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Proposition 3.2:
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellian_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellianEReal_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_uncorruptedRockafellianEReal_of_coercive`.
* `Preprint.tex` (`arXiv:2604.00226v2`), Section 3.2
  (existence remark for `φ^δ` and `Φ^δ`):
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedObj_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedRockafellian_of_coercive`,
  `Papers.«arxiv-2604.00226».witness_exists_minimizer_uncorrupted`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Proposition 3.1 and Proposition 3.2 (hypothesis sharpness):
  `Papers.«arxiv-2604.00226».not_exists_minimizer_uncorrupted_of_unbounded_g`,
  `Papers.«arxiv-2604.00226».not_exists_minimizer_uncorruptedEReal_of_eq_bot`.

## Source notes

* In `arXiv:2604.00226v2`, Proposition 3.1, Proposition 3.2, and the Section 3.2
  existence remark omit a uniform lower bound on `g` when `Z_ad` is unbounded and `f₀` is coercive.
  `Papers.«arxiv-2604.00226».not_exists_minimizer_uncorrupted_of_unbounded_g` constructs a Dirac
  probability space satisfying every stated assumption where `f₀ z = |z|` is norm-coercive on
  `Z_ad = univ`, `g u = -2 u`, and `s ξ z = z`, yet `uncorruptedObj`, `uncorruptedRockafellian`,
  `smoothedObj`, and `smoothedRockafellian` are all non-coercive and admit no minimizer.
* In `arXiv:2604.00226v2`, Assumption 2.2 permits `g : U → EReal` without ruling out
  `g ≡ ⊥`, whereas `uncorruptedObjEReal` and `uncorruptedRockafellianEReal` fail to be coercive or
  admit minimizers even on bounded `Z_ad = {0}` when `g ≡ ⊥` (since `erealPosPart (⊥ - γ) = 0`).
  `Papers.«arxiv-2604.00226».not_exists_minimizer_uncorruptedEReal_of_eq_bot` constructs this
  witness on `(ℝ, Measure.dirac 0)`, demonstrating why `hg_ne_bot : ∀ u : U, g u ≠ ⊥` is
  necessary in `exists_minimizer_uncorruptedObjEReal_of_isBounded` and
  `exists_minimizer_uncorruptedRockafellianEReal_of_isBounded`.
-/

public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Existence theorems -/

section Existence

private lemma exists_minimizer_of_wlsc_and_coercive {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {φ : Z × ℝ → EReal} (hφ_lsc : TauCeti.IsWeakSeqLowerSemicontinuous φ)
    (hφ_coerc : TauCeti.IsNormCoerciveOn φ (Z_ad ×ˢ univ)) :
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn φ (Z_ad ×ˢ univ) pStar := by
  have hZR : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Z × ℝ)) :=
    surjective_inclusionInDoubleDual_prod hZ
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  obtain ⟨pStar, hpStar, hmin, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hZR
      (hZad_ne.prod univ_nonempty)
      ((hZad_closed.prod isClosed_univ).isWeakSeqClosed_of_convex (hZad_conv.prod convex_univ))
      (hφ_lsc.isWeakSeqLowerSemicontinuousOn (Z_ad ×ˢ univ))
      (Or.inr hφ_coerc)
  exact ⟨pStar, hpStar, hmin⟩

/-- Existence of a minimizer for `uncorruptedObj ℙ κ f₀ g s` on `Z_ad ×ˢ univ` when `Z_ad` is a
nonempty, closed, convex, bounded subset of a reflexive Banach space `Z` and `1 < κ`. -/
theorem exists_minimizer_uncorruptedObj_of_isBounded {Ξ Z U : Type*}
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
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (uncorruptedObj ℙ κ f₀ g s) (Z_ad ×ˢ univ) pStar :=
  exists_minimizer_of_wlsc_and_coercive hZ hZad_ne hZad_closed hZad_conv
    (isWeakSeqLowerSemicontinuous_uncorruptedObj (zero_le_one.trans hκ.le) hs hfg)
    (isNormCoerciveOn_uncorruptedObj_of_isBounded hκ hZ hZad_ne hZad_closed hZad_conv hZad_bdd hs
      hfg)

/-- Existence of a minimizer for `uncorruptedObj ℙ κ f₀ g s` on `Z_ad ×ˢ univ` when `f₀` is
norm-coercive on `Z_ad`, `g` is bounded below, and `1 < κ`. -/
theorem exists_minimizer_uncorruptedObj_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) :
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (uncorruptedObj ℙ κ f₀ g s) (Z_ad ×ˢ univ) pStar :=
  exists_minimizer_of_wlsc_and_coercive hZ hZad_ne hZad_closed hZad_conv
    (isWeakSeqLowerSemicontinuous_uncorruptedObj (zero_le_one.trans hκ.le) hs hfg)
    (isNormCoerciveOn_uncorruptedObj_of_coercive hκ hZ hZad_ne hZad_closed hZad_conv
      hfg.proper_f₀ hfg.weakLsc_f₀ hf₀_coerc hg_bdd)

/-- Existence of a minimizer for the uncorrupted Rockafellian `uncorruptedRockafellian` on
`(Z_ad ×ˢ univ) ×ˢ univ` when `Z_ad` is bounded and `1 < κ`. -/
theorem exists_minimizer_uncorruptedRockafellian_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ)),
      IsMinOn (uncorruptedRockafellian ℙ μ q q' κ f₀ g s)
        ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) pStar := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_minimizer_uncorruptedObj_of_isBounded hκ hZ hZad_ne hZad_closed hZad_conv hZad_bdd hs hfg
  refine ⟨(pStar, (0, 0)), ⟨hpStar, mem_univ _⟩, ?_⟩
  exact (isRockafellian_uncorruptedRockafellian hμ q q' κ f₀ g s).isMinOn_of_eq_top_of_ne
    (fun p w hw ↦ uncorruptedRockafellian_of_ne ℙ μ q q' κ f₀ g s p hw) hmin

/-- Existence of a minimizer for the uncorrupted Rockafellian `uncorruptedRockafellian` on
`(Z_ad ×ˢ univ) ×ˢ univ` when `f₀` is coercive on `Z_ad`, `g` is bounded below, and `1 < κ`. -/
theorem exists_minimizer_uncorruptedRockafellian_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) :
    ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ)),
      IsMinOn (uncorruptedRockafellian ℙ μ q q' κ f₀ g s)
        ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) pStar := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_minimizer_uncorruptedObj_of_coercive hκ hZ hZad_ne hZad_closed hZad_conv hs hfg
      hf₀_coerc hg_bdd
  refine ⟨(pStar, (0, 0)), ⟨hpStar, mem_univ _⟩, ?_⟩
  exact (isRockafellian_uncorruptedRockafellian hμ q q' κ f₀ g s).isMinOn_of_eq_top_of_ne
    (fun p w hw ↦ uncorruptedRockafellian_of_ne ℙ μ q q' κ f₀ g s p hw) hmin

/-- Existence of a minimizer for the `δ`-smoothed uncorrupted objective `smoothedObj` on
`Z_ad ×ˢ univ` when `Z_ad` is bounded, `δ > 0`, and `1 < κ`. -/
theorem exists_minimizer_smoothedObj_of_isBounded {Ξ Z U : Type*}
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
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (smoothedObj ℙ μ ζ δ κ f₀ g s) (Z_ad ×ˢ univ) pStar :=
  exists_minimizer_of_wlsc_and_coercive hZ hZad_ne hZad_closed hZad_conv
    (isWeakSeqLowerSemicontinuous_smoothedObj hμ hζ hδ (zero_le_one.trans hκ.le) hs hfg)
    (isNormCoerciveOn_smoothedObj_of_isBounded hμ hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
      hZad_bdd hs hfg)

/-- Existence of a minimizer for the `δ`-smoothed uncorrupted objective `smoothedObj` on
`Z_ad ×ˢ univ` when `f₀` is coercive on `Z_ad`, `g` is bounded below, `δ > 0`, and `1 < κ`. -/
theorem exists_minimizer_smoothedObj_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) :
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (smoothedObj ℙ μ ζ δ κ f₀ g s) (Z_ad ×ˢ univ) pStar :=
  exists_minimizer_of_wlsc_and_coercive hZ hZad_ne hZad_closed hZad_conv
    (isWeakSeqLowerSemicontinuous_smoothedObj hμ hζ hδ (zero_le_one.trans hκ.le) hs hfg)
    (isNormCoerciveOn_smoothedObj_of_coercive hμ hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
      hfg.proper_f₀ hfg.weakLsc_f₀ hf₀_coerc hg_bdd)

/-- Existence of a minimizer for the `δ`-smoothed Rockafellian `smoothedRockafellian` on
`(Z_ad ×ˢ univ) ×ˢ univ` when `Z_ad` is bounded, `δ > 0`, and `1 < κ`. -/
theorem exists_minimizer_smoothedRockafellian_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ)),
      IsMinOn (smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s)
        ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) pStar := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_minimizer_smoothedObj_of_isBounded hμ hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
      hZad_bdd hs hfg
  refine ⟨(pStar, (0, 0)), ⟨hpStar, mem_univ _⟩, ?_⟩
  exact (isRockafellian_smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s).isMinOn_of_eq_top_of_ne
    (fun p w hw ↦ smoothedRockafellian_of_ne ℙ μ q q' ζ δ κ f₀ g s p hw) hmin

/-- Existence of a minimizer for the `δ`-smoothed Rockafellian `smoothedRockafellian` on
`(Z_ad ×ˢ univ) ×ˢ univ` when `f₀` is coercive on `Z_ad`, `g` is bounded below, `δ > 0`, and
`1 < κ`. -/
theorem exists_minimizer_smoothedRockafellian_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s)
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) :
    ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ)),
      IsMinOn (smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s)
        ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) pStar := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_minimizer_smoothedObj_of_coercive hμ hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv hs hfg
      hf₀_coerc hg_bdd
  refine ⟨(pStar, (0, 0)), ⟨hpStar, mem_univ _⟩, ?_⟩
  exact (isRockafellian_smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s).isMinOn_of_eq_top_of_ne
    (fun p w hw ↦ smoothedRockafellian_of_ne ℙ μ q q' ζ δ κ f₀ g s p hw) hmin

end Existence

/-! ### Existence theorems for extended-real state objectives `g : U → EReal` -/

section ExtendedRealExistence

private lemma coe_ennreal_liminf_eq (a : ℕ → ℝ≥0∞) :
    ((liminf a atTop : ℝ≥0∞) : EReal) = liminf (fun n ↦ (a n : EReal)) atTop := by
  have hmono : Monotone ((↑) : ℝ≥0∞ → EReal) := fun _ _ h ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  exact Monotone.map_liminf_of_continuousAt (F := atTop) hmono a
    continuous_coe_ennreal_ereal.continuousAt (by isBoundedDefault) (by isBoundedDefault)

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

private lemma exists_coe_lt_of_ne_bot {y : EReal} (hy : y ≠ ⊥) :
    ∃ a : ℝ, (a : EReal) < y := by
  induction y with
  | bot => exact False.elim (hy rfl)
  | top => exact ⟨0, EReal.coe_lt_top 0⟩
  | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma measurable_erealPosPart_sub_toENNReal {Ξ Z U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {g : U → EReal} (hg : TauCeti.IsWeakSeqLowerSemicontinuous g)
    {s : Ξ → Z → U} (hs : ∀ z : Z, Measurable (fun ξ ↦ s ξ z))
    (z : Z) (γ : ℝ) :
    Measurable (fun ξ ↦ (erealPosPart (g (s ξ z) - (γ : EReal))).toENNReal) := by
  have hg_meas : Measurable g := hg.lowerSemicontinuous.measurable
  have hpos_cont : Continuous erealPosPart := by
    have heq : erealPosPart = fun x : EReal ↦ max 0 x := funext erealPosPart_def
    rw [heq]
    exact continuous_const.max continuous_id
  have hadd_cont : Continuous (fun x : EReal ↦ x + ((-γ : ℝ) : EReal)) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot (-γ)))
        (Or.inr (EReal.coe_ne_top (-γ)))).comp
        (continuousAt_id.prodMk continuousAt_const)
  have hsub : ∀ ξ, g (s ξ z) - (γ : EReal) = g (s ξ z) + ((-γ : ℝ) : EReal) := fun ξ ↦ by
    rw [sub_eq_add_neg, EReal.coe_neg]
  simp_rw [hsub]
  exact EReal.continuous_toENNReal.measurable.comp
    (hpos_cont.measurable.comp (hadd_cont.measurable.comp (hg_meas.comp (hs z))))

private lemma isWeakSeqLowerSemicontinuous_uncorruptedObjEReal {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} {κ : ℝ} (hκ : 0 ≤ κ) {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s) (hfg : ObjectiveAssump f₀ g) :
    TauCeti.IsWeakSeqLowerSemicontinuous (uncorruptedObjEReal ℙ κ f₀ g s) := by
  have hI_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun p : Z × ℝ ↦
        ((∫⁻ ξ, (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal ∂ℙ : ℝ≥0∞) : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro p u hu
    obtain ⟨hz, hγ_weak⟩ := tendsto_toWeakSpace_prod_iff.mp hu
    have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := tendsto_toWeakSpace_real_iff.mp hγ_weak
    have hae : ∀ᵐ ξ ∂ℙ,
        (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal ≤
          liminf (fun n ↦ (erealPosPart (g (s ξ (u n).1) -
            ((u n).2 : EReal))).toENNReal) atTop := by
      filter_upwards [hs.ae_weak_tendsto hz] with ξ hξ
      have hg_lim : g (s ξ p.1) ≤ liminf (fun n ↦ g (s ξ (u n).1)) atTop :=
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_g hξ
      have hneg_lim : liminf (fun n ↦ (-(u n).2 : EReal)) atTop = (-p.2 : EReal) :=
        ((continuous_coe_real_ereal.tendsto (-p.2)).comp hγ.neg).liminf_eq
      have hsub : g (s ξ p.1) - (p.2 : EReal) ≤
          liminf (fun n ↦ g (s ξ (u n).1) - ((u n).2 : EReal)) atTop := by
        have hadd : g (s ξ p.1) + (-p.2 : EReal) ≤
            liminf (fun n ↦ g (s ξ (u n).1) + (-(u n).2 : EReal)) atTop :=
          (add_le_add hg_lim hneg_lim.ge).trans EReal.le_liminf_add
        simpa only [sub_eq_add_neg, EReal.coe_neg] using hadd
      have hpos_lim := erealPosPart_le_liminf_of_le_liminf hsub
      have hmono : Monotone EReal.toENNReal := fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
      have hmap := Monotone.map_liminf_of_continuousAt (F := atTop) hmono
        (fun n ↦ erealPosPart (g (s ξ (u n).1) - ((u n).2 : EReal)))
        EReal.continuous_toENNReal.continuousAt (by isBoundedDefault) (by isBoundedDefault)
      exact (EReal.toENNReal_le_toENNReal hpos_lim).trans hmap.le
    have hmeas_n : ∀ n,
        Measurable (fun ξ ↦ (erealPosPart (g (s ξ (u n).1) - ((u n).2 : EReal))).toENNReal) :=
      fun n ↦ measurable_erealPosPart_sub_toENNReal hfg.weakLsc_g hs.measurable_fst (u n).1 (u n).2
    have hfatou :
        ∫⁻ ξ, (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal ∂ℙ ≤
          liminf (fun n ↦
            ∫⁻ ξ, (erealPosPart (g (s ξ (u n).1) - ((u n).2 : EReal))).toENNReal ∂ℙ) atTop :=
      (lintegral_mono_ae hae).trans (lintegral_liminf_le hmeas_n)
    rw [← coe_ennreal_liminf_eq]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfatou
  have heq : uncorruptedObjEReal ℙ κ f₀ g s = fun p : Z × ℝ ↦ controlObj f₀ p +
      (κ : EReal) *
        ((∫⁻ ξ, (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal ∂ℙ : ℝ≥0∞) : EReal) :=
    funext (uncorruptedObjEReal_def ℙ κ f₀ g s)
  rw [heq]
  exact (isWeakSeqLowerSemicontinuous_controlObj hfg.weakLsc_f₀).add (hI_wlsc.const_mul hκ)

private lemma isNormCoerciveOn_uncorruptedObjEReal_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s) (hfg : ObjectiveAssump f₀ g)
    (hg_ne_bot : ∀ u : U, g u ≠ ⊥) :
    TauCeti.IsNormCoerciveOn (uncorruptedObjEReal ℙ κ f₀ g s) (Z_ad ×ˢ univ) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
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
  set S : Set (Z × ℝ) := {p ∈ Z_ad ×ˢ univ | uncorruptedObjEReal ℙ κ f₀ g s p ≤ (t : EReal)}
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
    rw [uncorruptedObjEReal_def] at hbound
    have h1 : (m₀ : EReal) + ((p n).2 : EReal) ≤ controlObj f₀ (p n) := by
      rw [controlObj_mk]
      exact add_le_add (hm₀ (p n).1 (hpS n).1.1) le_rfl
    have h2 : (0 : EReal) ≤
        (κ : EReal) *
          ((∫⁻ ξ, (erealPosPart (g (s ξ (p n).1) - ((p n).2 : EReal))).toENNReal ∂ℙ : ℝ≥0∞) :
            EReal) :=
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
    (erealPosPart (g (s ξ (u k)) - (β k : EReal))).toENNReal / ENNReal.ofReal (-β k)
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦
    (measurable_erealPosPart_sub_toENNReal hfg.weakLsc_g hs.measurable_fst (u k) (β k)).div_const _
  have hae_one : ∀ᵐ ξ ∂ℙ, (1 : ℝ≥0∞) ≤ liminf (fun k ↦ F k ξ) atTop := by
    filter_upwards [hs.ae_weak_tendsto hz_weak] with ξ hξ
    have hg_lim : g (s ξ zStar) ≤ liminf (fun k ↦ g (s ξ (u k))) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_g hξ
    obtain ⟨a, ha⟩ := exists_coe_lt_of_ne_bot (hg_ne_bot (s ξ zStar))
    have hg_ev : ∀ᶠ k in atTop, (a : EReal) < g (s ξ (u k)) :=
      eventually_lt_of_lt_liminf (ha.trans_le hg_lim)
    have hlow_tendsto :
        Tendsto (fun k ↦ ENNReal.ofReal (a / (-β k) + 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k ↦ a / (-β k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnegβ_atTop
      have hreal : Tendsto (fun k ↦ a / (-β k) + 1) atTop (𝓝 1) := by
        simpa using hdiv.add tendsto_const_nhds
      have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hcomp
    have hev_le :
        ∀ᶠ k in atTop, ENNReal.ofReal (a / (-β k) + 1) ≤ F k ξ := by
      filter_upwards [hg_ev, hnegβ_atTop.eventually_gt_atTop 0] with k hgk hpos
      have h1 : ((a + (-β k) : ℝ) : EReal) ≤
          erealPosPart (g (s ξ (u k)) - (β k : EReal)) := by
        have hsub : ((a + (-β k) : ℝ) : EReal) ≤ g (s ξ (u k)) - (β k : EReal) := by
          rw [EReal.coe_add, sub_eq_add_neg, EReal.coe_neg]
          exact add_le_add hgk.le le_rfl
        rw [erealPosPart_def]
        exact hsub.trans (le_max_right 0 _)
      have h2 : ENNReal.ofReal (a + (-β k)) ≤
          (erealPosPart (g (s ξ (u k)) - (β k : EReal))).toENNReal := by
        have hcoe : ((a + (-β k) : ℝ) : EReal).toENNReal = ENNReal.ofReal (a + (-β k)) := by
          rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        exact hcoe ▸ EReal.toENNReal_le_toENNReal h1
      have h3 : a / (-β k) + 1 = (a + (-β k)) / (-β k) := by
        rw [add_div, div_self hpos.ne']
      rw [h3, ENNReal.ofReal_div_of_pos hpos]
      exact ENNReal.div_le_div_right h2 _
    exact hlow_tendsto.liminf_eq.ge.trans (liminf_le_liminf hev_le)
  have hint_upper :
      ∀ᶠ k in atTop, ∫⁻ ξ, F k ξ ∂ℙ ≤ ENNReal.ofReal (((t - m₀) / (-β k) + 1) / κ) := by
    filter_upwards [hnegβ_atTop.eventually_gt_atTop 0] with k hpos
    have hbound := (hpS (σ k)).2
    rw [uncorruptedObjEReal_def] at hbound
    have h1 : (m₀ : EReal) + (β k : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ, (erealPosPart (g (s ξ (u k)) - (β k : EReal))).toENNReal ∂ℙ : ℝ≥0∞) :
            EReal) ≤
        (t : EReal) := by
      have hctrl : (m₀ : EReal) + (β k : EReal) ≤ controlObj f₀ (u k, β k) := by
        rw [controlObj_mk]
        exact add_le_add (hm₀ (u k) (hpS (σ k)).1.1) le_rfl
      exact (add_le_add hctrl le_rfl).trans hbound
    obtain ⟨hI_ne_top, hreal_le⟩ := ereal_add_nonneg_le_coe_imp hκ_pos h1
    set I : ℝ≥0∞ := ∫⁻ ξ, (erealPosPart (g (s ξ (u k)) - (β k : EReal))).toENNReal ∂ℙ
    have hFk_eq : ∫⁻ ξ, F k ξ ∂ℙ = ENNReal.ofReal ((-β k)⁻¹) * I := by
      have hne_top : (ENNReal.ofReal (-β k))⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
      dsimp only [F]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ hne_top, mul_comm, ← ENNReal.ofReal_inv_of_pos hpos]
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

private lemma isNormCoerciveOn_uncorruptedObjEReal_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, (c : EReal) ≤ g u) :
    TauCeti.IsNormCoerciveOn (uncorruptedObjEReal ℙ κ f₀ g s) (Z_ad ×ˢ univ) := by
  obtain ⟨c, hc⟩ := hg_bdd
  have hκ_nn : (0 : EReal) ≤ (κ : EReal) := EReal.coe_nonneg.mpr (zero_le_one.trans hκ.le)
  have hcoerc_const := isNormCoerciveOn_uncorruptedObj_of_coercive
    (ℙ := ℙ) (g := fun _ : U ↦ c) (s := s)
    hκ hZ hZad_ne hZad_closed hZad_conv hf₀_proper hf₀_lsc hf₀_coerc ⟨c, fun _ ↦ le_rfl⟩
  rw [TauCeti.isNormCoerciveOn_iff] at hcoerc_const ⊢
  intro t
  refine (hcoerc_const t).subset fun p hp ↦ ⟨hp.1, le_trans ?_ hp.2⟩
  rw [uncorruptedObj_def, uncorruptedObjEReal_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
    hκ_nn)
  refine lintegral_mono fun ξ ↦ ?_
  have hle : ((posPart (reducedObj (fun _ : U ↦ c) s p.1 p.2 ξ) : ℝ) : EReal) ≤
      erealPosPart (g (s ξ p.1) - (p.2 : EReal)) := by
    rw [reducedObj_apply, ← erealPosPart_coe, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg]
    exact erealPosPart_mono (add_le_add_left (hc (s ξ p.1)) (-↑p.2 : EReal))
  have hcoe : ((posPart (reducedObj (fun _ : U ↦ c) s p.1 p.2 ξ) : ℝ) : EReal).toENNReal =
      ENNReal.ofReal (posPart (reducedObj (fun _ : U ↦ c) s p.1 p.2 ξ)) := by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  exact hcoe ▸ EReal.toENNReal_le_toENNReal hle

/-- Existence of a minimizer for `uncorruptedObjEReal ℙ κ f₀ g s` (`g : U → EReal`) on
`Z_ad ×ˢ univ` when `Z_ad` is a nonempty, closed, convex, bounded subset of a reflexive Banach
space `Z`, `g u ≠ ⊥` for all `u`, and `1 < κ`. -/
theorem exists_minimizer_uncorruptedObjEReal_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s) (hfg : ObjectiveAssump f₀ g)
    (hg_ne_bot : ∀ u : U, g u ≠ ⊥) :
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (uncorruptedObjEReal ℙ κ f₀ g s) (Z_ad ×ˢ univ) pStar :=
  exists_minimizer_of_wlsc_and_coercive hZ hZad_ne hZad_closed hZad_conv
    (isWeakSeqLowerSemicontinuous_uncorruptedObjEReal (zero_le_one.trans hκ.le) hs hfg)
    (isNormCoerciveOn_uncorruptedObjEReal_of_isBounded hκ hZ hZad_ne hZad_closed hZad_conv
      hZad_bdd hs hfg hg_ne_bot)

/-- Existence of a minimizer for the extended-real uncorrupted Rockafellian
`uncorruptedRockafellianEReal` (`g : U → EReal`) on `(Z_ad ×ˢ univ) ×ˢ univ` when `Z_ad` is
bounded, `g u ≠ ⊥` for all `u`, and `1 < κ`. -/
theorem exists_minimizer_uncorruptedRockafellianEReal_of_isBounded {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s) (hfg : ObjectiveAssump f₀ g)
    (hg_ne_bot : ∀ u : U, g u ≠ ⊥) :
    ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ)),
      IsMinOn (uncorruptedRockafellianEReal ℙ μ q q' κ f₀ g s)
        ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) pStar := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_minimizer_uncorruptedObjEReal_of_isBounded hκ hZ hZad_ne hZad_closed hZad_conv hZad_bdd
      hs hfg hg_ne_bot
  refine ⟨(pStar, (0, 0)), ⟨hpStar, mem_univ _⟩, ?_⟩
  exact (isRockafellian_uncorruptedRockafellianEReal hμ q q' κ f₀ g s).isMinOn_of_eq_top_of_ne
    (fun p w hw ↦ uncorruptedRockafellianEReal_of_ne ℙ μ q q' κ f₀ g s p hw) hmin

/-- Existence of a minimizer for `uncorruptedObjEReal ℙ κ f₀ g s` (`g : U → EReal`) on
`Z_ad ×ˢ univ` when `f₀` is norm-coercive on `Z_ad`, `g` is bounded below by a real constant,
and `1 < κ`. -/
theorem exists_minimizer_uncorruptedObjEReal_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s) (hfg : ObjectiveAssump f₀ g)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, (c : EReal) ≤ g u) :
    ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (uncorruptedObjEReal ℙ κ f₀ g s) (Z_ad ×ˢ univ) pStar :=
  exists_minimizer_of_wlsc_and_coercive hZ hZad_ne hZad_closed hZad_conv
    (isWeakSeqLowerSemicontinuous_uncorruptedObjEReal (zero_le_one.trans hκ.le) hs hfg)
    (isNormCoerciveOn_uncorruptedObjEReal_of_coercive hκ hZ hZad_ne hZad_closed hZad_conv
      hfg.proper_f₀ hfg.weakLsc_f₀ hf₀_coerc hg_bdd)

/-- Existence of a minimizer for the extended-real uncorrupted Rockafellian
`uncorruptedRockafellianEReal` (`g : U → EReal`) on `(Z_ad ×ˢ univ) ×ˢ univ` when `f₀` is
coercive on `Z_ad`, `g` is bounded below by a real constant, and `1 < κ`. -/
theorem exists_minimizer_uncorruptedRockafellianEReal_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) {κ : ℝ} (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → EReal} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump ℙ s) (hfg : ObjectiveAssump f₀ g)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, (c : EReal) ≤ g u) :
    ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ)),
      IsMinOn (uncorruptedRockafellianEReal ℙ μ q q' κ f₀ g s)
        ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) pStar := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_minimizer_uncorruptedObjEReal_of_coercive hκ hZ hZad_ne hZad_closed hZad_conv hs hfg
      hf₀_coerc hg_bdd
  refine ⟨(pStar, (0, 0)), ⟨hpStar, mem_univ _⟩, ?_⟩
  exact (isRockafellian_uncorruptedRockafellianEReal hμ q q' κ f₀ g s).isMinOn_of_eq_top_of_ne
    (fun p w hw ↦ uncorruptedRockafellianEReal_of_ne ℙ μ q q' κ f₀ g s p hw) hmin

end ExtendedRealExistence

/-! ### Unconditional joint-hypothesis non-vacuity witness on `(ℝ, volume.restrict [0, 1])` -/

section Witness

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness on the continuous
probability space `(ℝ, volume.restrict (Icc 0 1))` (`q = q' = 2`, `κ = 2`, `δ = 1`,
`ζ = chenMangasarianKernel`, `s ξ z = ξ + z`, `g u = u ^ 2`, `f₀ z = z ^ 2`), verifying all
standing assumptions and existence conclusions for `uncorruptedObj`, `uncorruptedRockafellian`,
`smoothedObj`, `smoothedRockafellian`, `uncorruptedObjEReal`, and `uncorruptedRockafellianEReal`
for both bounded `Z_ad = Icc (-1) 1` and unbounded `Z_ad = univ`. -/
theorem witness_exists_minimizer_uncorrupted : (
    let ℙ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let Z_bdd : Set ℝ := Icc (-1 : ℝ) 1
    let Z_unbdd : Set ℝ := univ
    let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let gEReal : ℝ → EReal := fun u ↦ ((u ^ 2 : ℝ) : EReal)
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    IsProbabilityMeasure ℙ ∧
      MeasureChangeAssump ℙ ℙ ∧
      IsClosed Z_bdd ∧ Convex ℝ Z_bdd ∧ Z_bdd.Nonempty ∧ IsBounded Z_bdd ∧
      IsClosed Z_unbdd ∧ Convex ℝ Z_unbdd ∧ Z_unbdd.Nonempty ∧
      SolutionMapAssump s ∧
      ObjectiveAssump f₀ gEReal ∧
      TauCeti.IsNormCoerciveOn f₀ Z_unbdd ∧
      (∃ c : ℝ, ∀ u : ℝ, c ≤ g u) ∧
      (∃ c : ℝ, ∀ u : ℝ, (c : EReal) ≤ gEReal u) ∧
      (∀ u : ℝ, gEReal u ≠ ⊥) ∧
      SmoothingKernelAssump chenMangasarianKernel ∧
      (∃ pStar ∈ Z_bdd ×ˢ univ, IsMinOn (uncorruptedObj ℙ 2 f₀ g s) (Z_bdd ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (Z_bdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s)
          ((Z_bdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar) ∧
      (∃ pStar ∈ Z_bdd ×ˢ univ,
        IsMinOn (smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s) (Z_bdd ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (Z_bdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s)
          ((Z_bdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar) ∧
      (∃ pStar ∈ Z_bdd ×ˢ univ,
        IsMinOn (uncorruptedObjEReal ℙ 2 f₀ gEReal s) (Z_bdd ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (Z_bdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ gEReal s)
          ((Z_bdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar) ∧
      (∃ pStar ∈ Z_unbdd ×ˢ univ,
        IsMinOn (uncorruptedObj ℙ 2 f₀ g s) (Z_unbdd ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (Z_unbdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s)
          ((Z_unbdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar) ∧
      (∃ pStar ∈ Z_unbdd ×ˢ univ,
        IsMinOn (smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s) (Z_unbdd ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (Z_unbdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s)
          ((Z_unbdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar) ∧
      (∃ pStar ∈ Z_unbdd ×ˢ univ,
        IsMinOn (uncorruptedObjEReal ℙ 2 f₀ gEReal s) (Z_unbdd ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (Z_unbdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ gEReal s)
          ((Z_unbdd ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar)) := by
  let ℙ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hProb : IsProbabilityMeasure ℙ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμ : MeasureChangeAssump ℙ ℙ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  let Z_bdd : Set ℝ := Icc (-1 : ℝ) 1
  let Z_unbdd : Set ℝ := univ
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let gEReal : ℝ → EReal := fun u ↦ ((u ^ 2 : ℝ) : EReal)
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  have hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hZb_ne : Z_bdd.Nonempty := ⟨0, by norm_num [Z_bdd]⟩
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_id.add measurable_const
      weak_tendsto := fun hξ hz ↦
        tendsto_toWeakSpace_real_iff.mpr (hξ.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hws : WeakSolutionMapAssump ℙ s := hs.toWeakSolutionMapAssump ℙ
  have hsq_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
    refine TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦ ?_
    have hu_lim : Tendsto u atTop (𝓝 z) := tendsto_toWeakSpace_real_iff.mp hu
    have hcont : Continuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_id.pow 2)
    exact ((hcont.tendsto z).comp hu_lim).liminf_eq.ge
  have hfg : ObjectiveAssump f₀ gEReal :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      weakLsc_f₀ := hsq_wlsc
      weakLsc_g := hsq_wlsc }
  have hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_unbdd := by
    rw [TauCeti.isNormCoerciveOn_iff]
    intro t
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.sqrt (max t 0))).subset
      fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hle : z ^ 2 ≤ max t 0 := (EReal.coe_le_coe_iff.mp hz.2).trans (le_max_left t 0)
    have habs_sq : |z| ^ 2 ≤ Real.sqrt (max t 0) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (le_max_right t 0)]
      exact hle
    nlinarith [abs_nonneg z, Real.sqrt_nonneg (max t 0)]
  have hg_bdd : ∃ c : ℝ, ∀ u : ℝ, c ≤ g u := ⟨0, fun u ↦ sq_nonneg u⟩
  have hgE_bdd : ∃ c : ℝ, ∀ u : ℝ, (c : EReal) ≤ gEReal u :=
    ⟨0, fun u ↦ EReal.coe_nonneg.mpr (sq_nonneg u)⟩
  have hgE_ne_bot : ∀ u : ℝ, gEReal u ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hκ : (1 : ℝ) < 2 := by norm_num
  exact ⟨hProb, hμ, isClosed_Icc, convex_Icc (-1) 1, hZb_ne, Metric.isBounded_Icc (-1) 1,
    isClosed_univ, convex_univ, univ_nonempty, hs, hfg, hf₀_coerc, hg_bdd, hgE_bdd, hgE_ne_bot,
    smoothingKernelAssump_chenMangasarian,
    exists_minimizer_uncorruptedObj_of_isBounded hκ hZ hZb_ne isClosed_Icc (convex_Icc (-1) 1)
      (Metric.isBounded_Icc (-1) 1) hws hfg,
    exists_minimizer_uncorruptedRockafellian_of_isBounded hμ 2 2 hκ hZ hZb_ne isClosed_Icc
      (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1) hws hfg,
    exists_minimizer_smoothedObj_of_isBounded hμ smoothingKernelAssump_chenMangasarian
      zero_lt_one hκ hZ hZb_ne isClosed_Icc (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1)
      hws hfg,
    exists_minimizer_smoothedRockafellian_of_isBounded hμ 2 2 smoothingKernelAssump_chenMangasarian
      zero_lt_one hκ hZ hZb_ne isClosed_Icc (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1) hws
      hfg,
    exists_minimizer_uncorruptedObjEReal_of_isBounded hκ hZ hZb_ne isClosed_Icc (convex_Icc (-1) 1)
      (Metric.isBounded_Icc (-1) 1) hws hfg hgE_ne_bot,
    exists_minimizer_uncorruptedRockafellianEReal_of_isBounded hμ 2 2 hκ hZ hZb_ne isClosed_Icc
      (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1) hws hfg hgE_ne_bot,
    exists_minimizer_uncorruptedObj_of_coercive hκ hZ univ_nonempty isClosed_univ convex_univ
      hws hfg hf₀_coerc hg_bdd,
    exists_minimizer_uncorruptedRockafellian_of_coercive hμ 2 2 hκ hZ univ_nonempty isClosed_univ
      convex_univ hws hfg hf₀_coerc hg_bdd,
    exists_minimizer_smoothedObj_of_coercive hμ smoothingKernelAssump_chenMangasarian
      zero_lt_one hκ hZ univ_nonempty isClosed_univ convex_univ hws hfg hf₀_coerc hg_bdd,
    exists_minimizer_smoothedRockafellian_of_coercive hμ 2 2 smoothingKernelAssump_chenMangasarian
      zero_lt_one hκ hZ univ_nonempty isClosed_univ convex_univ hws hfg hf₀_coerc hg_bdd,
    exists_minimizer_uncorruptedObjEReal_of_coercive hκ hZ univ_nonempty isClosed_univ convex_univ
      hws hfg hf₀_coerc hgE_bdd,
    exists_minimizer_uncorruptedRockafellianEReal_of_coercive hμ 2 2 hκ hZ univ_nonempty
      isClosed_univ convex_univ hws hfg hf₀_coerc hgE_bdd⟩

end Witness

/-! ### Unbounded-`g` counterexample for unbounded `Z_ad` and coercive `f₀` -/

section Counterexample

private lemma ereal_ne_bot_of_uncorrupted {f₀ : ℝ → EReal} (hf₀ : ∀ z, f₀ z ≠ ⊥)
    (p : ℝ × ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (I : ℝ≥0∞) :
    f₀ p.1 + (p.2 : EReal) + (κ : EReal) * (I : EReal) ≠ ⊥ := by
  have h1 : f₀ p.1 + (p.2 : EReal) ≠ ⊥ := by
    intro hbot
    rcases EReal.add_eq_bot_iff.mp hbot with h | h
    · exact hf₀ p.1 h
    · exact EReal.coe_ne_bot p.2 h
  have h2 : 0 ≤ (κ : EReal) * (I : EReal) :=
    mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg I)
  intro hbot
  rcases EReal.add_eq_bot_iff.mp hbot with h | h
  · exact h1 h
  · exact (lt_of_lt_of_le (EReal.bot_lt_coe 0) h2).ne' h

/-- Hypothesis-sharpness counterexample on a genuine Dirac probability space `(ℝ, dirac 0)`:
with `Z_ad = univ`, `f₀ z = |z|` (proper, weakly lsc, and norm-coercive on `univ`), `s ξ z = z`,
`g u = -2 * u` (unbounded below), `κ = 2 > 1`, and `ζ = chenMangasarianKernel`, every assumption
stated in Proposition 3.1, Proposition 3.2, and the Section 3.2 existence remark holds, yet
`uncorruptedObj`, `uncorruptedRockafellian`, `smoothedObj`, and `smoothedRockafellian` are all
non-coercive on `Z_ad ×ˢ univ` and admit no minimizer. -/
theorem not_exists_minimizer_uncorrupted_of_unbounded_g : (
    ∃ (ℙ : Measure ℝ) (_ : IsProbabilityMeasure ℙ),
      MeasureChangeAssump ℙ ℙ ∧
      let Z_ad : Set ℝ := univ
      let f₀ : ℝ → EReal := fun z ↦ ((|z| : ℝ) : EReal)
      let g : ℝ → ℝ := fun u ↦ -2 * u
      let s : ℝ → ℝ → ℝ := fun _ z ↦ z
      IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ Z_ad.Nonempty ∧
      SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
      TauCeti.IsNormCoerciveOn f₀ Z_ad ∧ SmoothingKernelAssump chenMangasarianKernel ∧
      ¬ TauCeti.IsNormCoerciveOn (uncorruptedObj ℙ 2 f₀ g s) (Z_ad ×ˢ univ) ∧
      ¬ TauCeti.IsNormCoerciveOn (smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s)
          (Z_ad ×ˢ univ) ∧
      (¬ ∃ pStar ∈ Z_ad ×ˢ univ, IsMinOn (uncorruptedObj ℙ 2 f₀ g s) (Z_ad ×ˢ univ) pStar) ∧
      (¬ ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s)
          ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar) ∧
      (¬ ∃ pStar ∈ Z_ad ×ˢ univ,
        IsMinOn (smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s) (Z_ad ×ˢ univ) pStar) ∧
      (¬ ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s)
          ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar)) := by
  let ℙ : Measure ℝ := Measure.dirac 0
  have hProb : IsProbabilityMeasure ℙ := inferInstance
  have hμ : MeasureChangeAssump ℙ ℙ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  let f₀ : ℝ → EReal := fun z ↦ ((|z| : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ -2 * u
  let s : ℝ → ℝ → ℝ := fun _ z ↦ z
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_const
      weak_tendsto := fun _ hz ↦ hz }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      weakLsc_f₀ := by
        refine TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦ ?_
        have hu_lim : Tendsto u atTop (𝓝 z) := tendsto_toWeakSpace_real_iff.mp hu
        have hcont : Continuous (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) :=
          continuous_coe_real_ereal.comp continuous_abs
        exact ((hcont.tendsto z).comp hu_lim).liminf_eq.ge
      weakLsc_g := by
        let gCLM : StrongDual ℝ ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
        rw [show (fun u : ℝ ↦ (g u : EReal)) = fun u ↦ (gCLM u : EReal) by ext u; simp [g, gCLM]]
        exact TauCeti.isWeakSeqLowerSemicontinuous_coe_strongDual gCLM }
  have hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ univ := by
    rw [TauCeti.isNormCoerciveOn_iff]
    intro t
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max t 0)).subset fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hle : |z| ≤ t := EReal.coe_le_coe_iff.mp hz.2
    exact hle.trans (le_max_left t 0)
  have hval_unc :
      ∀ n : ℕ, uncorruptedObj ℙ 2 f₀ g s ((n : ℝ), -2 * (n : ℝ)) =
        ((-(n : ℝ) : ℝ) : EReal) := by
    intro n
    rw [uncorruptedObj_def, controlObj_mk]
    have harg : ∀ ξ : ℝ, posPart (reducedObj g s (n : ℝ) (-2 * (n : ℝ)) ξ) = 0 := fun _ ↦ by
      rw [reducedObj_apply, posPart_def]
      simp [g, s]
    simp only [harg, ENNReal.ofReal_zero, lintegral_zero, EReal.coe_ennreal_zero, mul_zero,
      add_zero]
    dsimp only [f₀]
    rw [abs_of_nonneg (Nat.cast_nonneg n), ← EReal.coe_add]
    congr 1
    ring
  let c₀ : ℝ := 2 * smoothPosPart chenMangasarianKernel 1 0
  have hval_sm : ∀ n : ℕ,
      smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s ((n : ℝ), -2 * (n : ℝ)) =
        ((-(n : ℝ) + c₀ : ℝ) : EReal) := by
    intro n
    rw [smoothedObj_eq_probIntegral hμ, controlObj_mk]
    have harg : ∀ ξ : ℝ, reducedObj g s (n : ℝ) (-2 * (n : ℝ)) ξ = 0 := fun _ ↦ by
      rw [reducedObj_apply]
      simp [g, s]
    have hlint : ∫⁻ ξ, ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1
          (reducedObj g s (n : ℝ) (-2 * (n : ℝ)) ξ)) ∂ℙ =
        ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1 0) := by
      simp_rw [harg]
      simp [ℙ]
    dsimp only [f₀]
    rw [hlint, EReal.coe_ennreal_ofReal,
      max_eq_left (smoothPosPart_nonneg smoothingKernelAssump_chenMangasarian zero_lt_one 0),
      abs_of_nonneg (Nat.cast_nonneg n), ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    dsimp [c₀]
    ring
  have hnot_coerc_unc :
      ¬ TauCeti.IsNormCoerciveOn (uncorruptedObj ℙ 2 f₀ g s) ((univ : Set ℝ) ×ˢ univ) := by
    rw [TauCeti.isNormCoerciveOn_iff]
    push Not
    refine ⟨0, fun hbdd ↦ ?_⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    have hmem : ((N : ℝ), -2 * (N : ℝ)) ∈
        {p ∈ (univ : Set ℝ) ×ˢ univ | uncorruptedObj ℙ 2 f₀ g s p ≤ ((0 : ℝ) : EReal)} := by
      refine ⟨⟨mem_univ _, mem_univ _⟩, ?_⟩
      rw [hval_unc N, EReal.coe_le_coe_iff]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hnorm := hR _ hmem
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at hnorm
    linarith [le_max_left (N : ℝ) ‖-2 * (N : ℝ)‖]
  have hnot_coerc_sm :
      ¬ TauCeti.IsNormCoerciveOn (smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s)
        ((univ : Set ℝ) ×ˢ univ) := by
    rw [TauCeti.isNormCoerciveOn_iff]
    push Not
    refine ⟨c₀, fun hbdd ↦ ?_⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    have hmem : ((N : ℝ), -2 * (N : ℝ)) ∈
        {p ∈ (univ : Set ℝ) ×ˢ univ |
          smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s p ≤ (c₀ : EReal)} := by
      refine ⟨⟨mem_univ _, mem_univ _⟩, ?_⟩
      rw [hval_sm N, EReal.coe_le_coe_iff]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hnorm := hR _ hmem
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at hnorm
    linarith [le_max_left (N : ℝ) ‖-2 * (N : ℝ)‖]
  have hnot_min_unc :
      ¬ ∃ pStar ∈ (univ : Set ℝ) ×ˢ univ,
        IsMinOn (uncorruptedObj ℙ 2 f₀ g s) ((univ : Set ℝ) ×ˢ univ) pStar := by
    rintro ⟨pStar, -, hmin⟩
    have hle0 : uncorruptedObj ℙ 2 f₀ g s pStar ≤
        uncorruptedObj ℙ 2 f₀ g s (((0 : ℕ) : ℝ), -2 * ((0 : ℕ) : ℝ)) :=
      hmin ⟨mem_univ _, mem_univ _⟩
    rw [hval_unc 0] at hle0
    have hne_top : uncorruptedObj ℙ 2 f₀ g s pStar ≠ ⊤ := (hle0.trans_lt (EReal.coe_lt_top _)).ne
    have hne_bot : uncorruptedObj ℙ 2 f₀ g s pStar ≠ ⊥ := by
      rw [uncorruptedObj_def, controlObj_def]
      exact ereal_ne_bot_of_uncorrupted (fun _ ↦ EReal.coe_ne_bot _) pStar (by norm_num) _
    lift uncorruptedObj ℙ 2 f₀ g s pStar to ℝ using ⟨hne_top, hne_bot⟩ with v hv
    obtain ⟨N, hN⟩ := exists_nat_gt (-v)
    have hleN : uncorruptedObj ℙ 2 f₀ g s pStar ≤
        uncorruptedObj ℙ 2 f₀ g s ((N : ℝ), -2 * (N : ℝ)) :=
      hmin ⟨mem_univ _, mem_univ _⟩
    rw [← hv, hval_unc N, EReal.coe_le_coe_iff] at hleN
    linarith
  have hnot_min_uncR :
      ¬ ∃ pStar ∈ ((univ : Set ℝ) ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s)
          (((univ : Set ℝ) ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar := by
    rintro ⟨⟨pStar, wStar⟩, -, hmin⟩
    by_cases hw : wStar = (0, 0)
    · subst hw
      apply hnot_min_unc
      refine ⟨pStar, ⟨mem_univ _, mem_univ _⟩, fun q _ ↦ ?_⟩
      have hq : uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s (pStar, (0, 0)) ≤
          uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s (q, (0, 0)) :=
        hmin ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
      rwa [isRockafellian_iff.mp (isRockafellian_uncorruptedRockafellian hμ 2 2 2 f₀ g s) pStar,
        isRockafellian_iff.mp (isRockafellian_uncorruptedRockafellian hμ 2 2 2 f₀ g s) q] at hq
    · have hle : uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s (pStar, wStar) ≤
          uncorruptedRockafellian ℙ ℙ 2 2 2 f₀ g s
            ((((0 : ℕ) : ℝ), -2 * ((0 : ℕ) : ℝ)), (0, 0)) :=
        hmin ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
      rw [uncorruptedRockafellian_of_ne ℙ ℙ 2 2 2 f₀ g s pStar hw,
        isRockafellian_iff.mp (isRockafellian_uncorruptedRockafellian hμ 2 2 2 f₀ g s)
          (((0 : ℕ) : ℝ), -2 * ((0 : ℕ) : ℝ)),
        hval_unc 0] at hle
      exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)
  have hnot_min_sm :
      ¬ ∃ pStar ∈ (univ : Set ℝ) ×ˢ univ,
        IsMinOn (smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s)
          ((univ : Set ℝ) ×ˢ univ) pStar := by
    rintro ⟨pStar, -, hmin⟩
    have hle0 : smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s pStar ≤
        smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s (((0 : ℕ) : ℝ), -2 * ((0 : ℕ) : ℝ)) :=
      hmin ⟨mem_univ _, mem_univ _⟩
    rw [hval_sm 0] at hle0
    have hne_top : smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s pStar ≠ ⊤ :=
      (hle0.trans_lt (EReal.coe_lt_top _)).ne
    have hne_bot : smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s pStar ≠ ⊥ := by
      rw [smoothedObj_def, controlObj_def]
      exact ereal_ne_bot_of_uncorrupted (fun _ ↦ EReal.coe_ne_bot _) pStar (by norm_num) _
    lift smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s pStar to ℝ using ⟨hne_top, hne_bot⟩
      with v hv
    obtain ⟨N, hN⟩ := exists_nat_gt (c₀ - v)
    have hleN : smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s pStar ≤
        smoothedObj ℙ ℙ chenMangasarianKernel 1 2 f₀ g s ((N : ℝ), -2 * (N : ℝ)) :=
      hmin ⟨mem_univ _, mem_univ _⟩
    rw [← hv, hval_sm N, EReal.coe_le_coe_iff] at hleN
    linarith
  have hnot_min_smR :
      ¬ ∃ pStar ∈ ((univ : Set ℝ) ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s)
          (((univ : Set ℝ) ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar := by
    rintro ⟨⟨pStar, wStar⟩, -, hmin⟩
    by_cases hw : wStar = (0, 0)
    · subst hw
      apply hnot_min_sm
      refine ⟨pStar, ⟨mem_univ _, mem_univ _⟩, fun q _ ↦ ?_⟩
      have hq : smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s (pStar, (0, 0)) ≤
          smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s (q, (0, 0)) :=
        hmin ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
      rwa [isRockafellian_iff.mp
          (isRockafellian_smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s) pStar,
        isRockafellian_iff.mp
          (isRockafellian_smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s) q] at hq
    · have hle : smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s (pStar, wStar) ≤
          smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s
            ((((0 : ℕ) : ℝ), -2 * ((0 : ℕ) : ℝ)), (0, 0)) :=
        hmin ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
      rw [smoothedRockafellian_of_ne ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s pStar hw,
        isRockafellian_iff.mp
          (isRockafellian_smoothedRockafellian ℙ ℙ 2 2 chenMangasarianKernel 1 2 f₀ g s)
          (((0 : ℕ) : ℝ), -2 * ((0 : ℕ) : ℝ)),
        hval_sm 0] at hle
      exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)
  exact ⟨ℙ, hProb, hμ, isClosed_univ, convex_univ, univ_nonempty, hs, hfg, hf₀_coerc,
    smoothingKernelAssump_chenMangasarian, hnot_coerc_unc, hnot_coerc_sm, hnot_min_unc,
    hnot_min_uncR, hnot_min_sm, hnot_min_smR⟩

/-- Hypothesis-sharpness counterexample on `(ℝ, dirac 0)` for the extended-real formulations
`uncorruptedObjEReal` and `uncorruptedRockafellianEReal`: with `Z_ad = {0}` (nonempty, closed,
convex, bounded), `f₀ z = 0`, `s ξ z = z`, `g u = ⊥` (weakly lsc), and `κ = 2 > 1`, every
standing assumption of Propositions 3.1 and 3.2 holds except `∀ u, g u ≠ ⊥`, yet
`erealPosPart (⊥ - γ) = 0` leaves `uncorruptedObjEReal ℙ 2 f₀ g s (0, γ) = γ`, so both
`uncorruptedObjEReal` and `uncorruptedRockafellianEReal` fail to be coercive or admit a minimizer.
Hence `hg_ne_bot : ∀ u : U, g u ≠ ⊥` cannot be dropped from
`exists_minimizer_uncorruptedObjEReal_of_isBounded` or
`exists_minimizer_uncorruptedRockafellianEReal_of_isBounded`. -/
theorem not_exists_minimizer_uncorruptedEReal_of_eq_bot : (
    ∃ (ℙ : Measure ℝ) (_ : IsProbabilityMeasure ℙ),
      MeasureChangeAssump ℙ ℙ ∧
      let Z_ad : Set ℝ := {0}
      let f₀ : ℝ → EReal := fun _ ↦ 0
      let g : ℝ → EReal := fun _ ↦ ⊥
      let s : ℝ → ℝ → ℝ := fun _ z ↦ z
      IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ Z_ad.Nonempty ∧ IsBounded Z_ad ∧
      SolutionMapAssump s ∧ ObjectiveAssump f₀ g ∧
      ¬ TauCeti.IsNormCoerciveOn (uncorruptedObjEReal ℙ 2 f₀ g s) (Z_ad ×ˢ univ) ∧
      (¬ ∃ pStar ∈ Z_ad ×ˢ univ,
        IsMinOn (uncorruptedObjEReal ℙ 2 f₀ g s) (Z_ad ×ˢ univ) pStar) ∧
      (¬ ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ g s)
          ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar)) := by
  let ℙ : Measure ℝ := Measure.dirac 0
  have hProb : IsProbabilityMeasure ℙ := inferInstance
  have hμ : MeasureChangeAssump ℙ ℙ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  let Z_ad : Set ℝ := {0}
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let g : ℝ → EReal := fun _ ↦ ⊥
  let s : ℝ → ℝ → ℝ := fun _ z ↦ z
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_const
      weak_tendsto := fun _ hz ↦ hz }
  have hfg : ObjectiveAssump f₀ g :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ _ ↦ by rw [liminf_const]
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ _ ↦ bot_le }
  have hval : ∀ z γ : ℝ, uncorruptedObjEReal ℙ 2 f₀ g s (z, γ) = (γ : EReal) := by
    intro z γ
    rw [uncorruptedObjEReal_def, controlObj_mk]
    have hterm : ∀ ξ : ℝ, (erealPosPart (g (s ξ z) - (γ : EReal))).toENNReal = 0 := fun _ ↦ by
      change (erealPosPart (⊥ - (γ : EReal))).toENNReal = 0
      rw [EReal.bot_sub, erealPosPart_def, max_eq_left bot_le, EReal.toENNReal_zero]
    simp only [hterm, lintegral_zero, EReal.coe_ennreal_zero, mul_zero, add_zero]
    dsimp only [f₀]
    rw [zero_add]
  have hnot_coerc :
      ¬ TauCeti.IsNormCoerciveOn (uncorruptedObjEReal ℙ 2 f₀ g s) (Z_ad ×ˢ univ) := by
    rw [TauCeti.isNormCoerciveOn_iff]
    push Not
    refine ⟨0, fun hbdd ↦ ?_⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    have hmem : ((0 : ℝ), -(N : ℝ)) ∈
        {p ∈ Z_ad ×ˢ univ | uncorruptedObjEReal ℙ 2 f₀ g s p ≤ ((0 : ℝ) : EReal)} := by
      refine ⟨⟨rfl, mem_univ _⟩, ?_⟩
      rw [hval 0 (-(N : ℝ)), EReal.coe_le_coe_iff]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hnorm : (N : ℝ) ≤ R := by
      have h1 := hR _ hmem
      rw [Prod.norm_def] at h1
      have h2 : ‖-(N : ℝ)‖ ≤ R := (le_max_right _ _).trans h1
      rwa [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)] at h2
    linarith
  have hnot_min_obj :
      ¬ ∃ pStar ∈ Z_ad ×ˢ univ,
        IsMinOn (uncorruptedObjEReal ℙ 2 f₀ g s) (Z_ad ×ˢ univ) pStar := by
    rintro ⟨⟨zStar, γStar⟩, ⟨hzStar, -⟩, hmin⟩
    have hle : uncorruptedObjEReal ℙ 2 f₀ g s (zStar, γStar) ≤
        uncorruptedObjEReal ℙ 2 f₀ g s (zStar, γStar - 1) :=
      hmin ⟨hzStar, mem_univ _⟩
    rw [hval zStar γStar, hval zStar (γStar - 1), EReal.coe_le_coe_iff] at hle
    linarith
  have hnot_min_rock :
      ¬ ∃ pStar ∈ (Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ)),
        IsMinOn (uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ g s)
          ((Z_ad ×ˢ univ) ×ˢ (univ : Set (Lp ℝ 2 ℙ × Lp ℝ 2 ℙ))) pStar := by
    rintro ⟨⟨pStar, wStar⟩, ⟨hpStar, -⟩, hmin⟩
    by_cases hw : wStar = (0, 0)
    · subst hw
      apply hnot_min_obj
      refine ⟨pStar, hpStar, fun q hq ↦ ?_⟩
      have hle : uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ g s (pStar, (0, 0)) ≤
          uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ g s (q, (0, 0)) :=
        hmin ⟨hq, mem_univ _⟩
      rwa [isRockafellian_iff.mp
          (isRockafellian_uncorruptedRockafellianEReal hμ 2 2 2 f₀ g s) pStar,
        isRockafellian_iff.mp
          (isRockafellian_uncorruptedRockafellianEReal hμ 2 2 2 f₀ g s) q] at hle
    · have hle : uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ g s (pStar, wStar) ≤
          uncorruptedRockafellianEReal ℙ ℙ 2 2 2 f₀ g s (((0 : ℝ), (0 : ℝ)), (0, 0)) :=
        hmin ⟨⟨rfl, mem_univ _⟩, mem_univ _⟩
      rw [uncorruptedRockafellianEReal_of_ne ℙ ℙ 2 2 2 f₀ g s pStar hw,
        isRockafellian_iff.mp
          (isRockafellian_uncorruptedRockafellianEReal hμ 2 2 2 f₀ g s) ((0 : ℝ), (0 : ℝ)),
        hval 0 0] at hle
      exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)
  exact ⟨ℙ, hProb, hμ, isClosed_singleton, convex_singleton 0, singleton_nonempty 0,
    isBounded_singleton, hs, hfg, hnot_coerc, hnot_min_obj, hnot_min_rock⟩

end Counterexample

end Papers.arxiv_2604_00226
