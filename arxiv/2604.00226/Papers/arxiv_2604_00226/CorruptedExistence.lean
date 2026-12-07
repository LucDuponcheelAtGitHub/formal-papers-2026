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
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.CorruptedPullback
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Existence of Minimizers for Smoothed-Corrupted Rockafellians

This module specializes the abstract pullback existence theory from `CorruptedPullback` to the
enriched perturbation spaces `T_ε` and `𝐓_ε` from Sections 4.1–4.2 of Antil, Bustos, Carney, and
Venegas (`arXiv:2604.00226v2`), establishing existence of global minimizers for the `δ`-smoothed
corrupted Rockafellian `Φ_ε^δ` (`smoothedCorruptedRockafellian`), demonstrating sharpness of the
uniform lower bound hypothesis on `g` and of the localized domain `probDensityLpSubSet` with
non-trivial compact injective enrichment operators, and providing an unconditional non-vacuity
witness for Theorem 4.1.

## Main declarations

* `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_of_reflexive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_of_coercive`.
* `Papers.«arxiv-2604.00226».not_exists_minimizer_smoothedCorruptedRockafellian_unbounded_g`,
  `Papers.«arxiv-2604.00226».not_exists_minimizer_paper_P_domain`.
* `Papers.«arxiv-2604.00226».witness_exists_minimizer_smoothedCorruptedRockafellian`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Theorem 4.1:
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_of_reflexive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_of_coercive`,
  `Papers.«arxiv-2604.00226».witness_exists_minimizer_smoothedCorruptedRockafellian`.

## Source notes

* In `arXiv:2604.00226v2`, Theorem 4.1 (both when `Z_ad` is bounded and
  when `f₀` is coercive) omits a uniform lower bound on `g`. Even when `Z_ad = {0}` is bounded,
  `g ∘ s` satisfies Assumption 4.3, and `W_ε, W_ε'` are non-trivially
  embedded via nonzero compact injective operators, varying the unbounded support perturbation
  `tb ∈ 𝐓_ε` against `H(t, tb) = ‖(t, tb)‖` can drive `Φ_ε^δ` to `-∞` when `g` is unbounded below
  (`Papers.«arxiv-2604.00226».not_exists_minimizer_smoothedCorruptedRockafellian_unbounded_g`).
* In `arXiv:2604.00226v2`, Section 4.1 and the proof of Theorem 4.1 deduce coercivity on
  `Z × ℝ × T_ε × 𝐓_ε` from coercivity of `H` in the ambient `L^q × L^{q'}`
  norm, which fails when `W_ε` is infinite-dimensional and compactly embedded (see
  `Papers.«arxiv-2604.00226».not_isNormCoercive_norm_comp_of_isCompactOperator` in
  `CorruptedPullback`). Weak sequential lower semicontinuity and norm coercivity of `H` are
  instead required on the pulled-back direct-sum space (inhabited in `CorruptedPullback` by
  `Papers.«arxiv-2604.00226».enrichedDirectSumPenalty`).
* In `arXiv:2604.00226v2`, eqs. (4.10)–(4.11) and Theorem 4.1 restrict
  `t` to `T_ε ∩ (P - ρ_ε)` (`probDensitySet`, which requires `MemLp ⊤` and normalizes globally
  over `Ξ`). When `μ(S_set^c) > 0`, `T_ε ∩ (P - ρ_ε)` allows densities supported outside `S_set`,
  destroying `γ`-coercivity (`Papers.«arxiv-2604.00226».not_exists_minimizer_paper_P_domain`);
  together with non-closedness of `P` in `L^q`
  (`PerturbationSpaces.not_isClosed_probDensitySet_Icc`), this motivates formulating existence on
  the closed convex `L^q` relaxation `probDensityLpSubSet` (`P_{ε, q}`).
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Existence of minimizers on enriched perturbation spaces -/

section EnrichedExistence

variable {Ξ Z U W Wb : Type*}
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]

/-- General existence theorem for `smoothedCorruptedRockafellian` assuming reflexivity of
`Lp Ξ q' (μ.restrict S_setᶜ)` and either boundedness of `Z_ad` or norm coercivity of `f₀` on
`Z_ad`, together with a uniform lower bound on `g`. -/
theorem exists_minimizer_smoothedCorruptedRockafellian_of_reflexive
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    (hLp_q' : Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp Ξ q' (μ.restrict S_setᶜ))))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))) [FiniteDimensional ℝ S_ρ]
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))) [FiniteDimensional ℝ S_η]
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) ×
        (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)),
      0 ≤ H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) × (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) × (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
        {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set},
      ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ),
          smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set})
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((zStar, γStar), (tStar, tbStar)) ≤
          smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set})
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((z, γ), (t, tb)) := by
  obtain ⟨qStar, hqStarC, hmin_Ψ⟩ := exists_minimizer_abstractRockafellianPullback hSfin hζ hδ hκ
    hθ hZ hZad_ne hZad_closed hZad_conv
    (enrichedSpace_reflexive_of_uniformConvex hq hq_top hW S_ρ)
    (enrichedSpace_reflexive hWb S_η hLp_q') hs hfg hZ_coerc hg_bdd hρ η_ε
    (enrichedEmbedCLM hS ιW S_ρ) (enrichedEmbedCLM hS ιWb S_η)
    (fun hlim ↦ exists_subseq_ae_tendsto_add_enrichedEmbedCLM hS hιW S_ρ ρ_ε hlim)
    (fun hlim ↦ exists_subseq_ae_tendsto_add_enrichedEmbedCLM hS hιWb S_η η_ε hlim)
    hH_nn hH_lsc hH_coerc
  let tStar : Lp ℝ q μ := enrichedEmbedCLM hS ιW S_ρ qStar.2.1
  let tbStar : Lp Ξ q' μ := enrichedEmbedCLM hS ιWb S_η qStar.2.2
  set D_t := (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
    {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}
  set D_tb := (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ))
  have htStar : tStar ∈ D_t := ⟨mem_enrichedRange_iff.mpr ⟨qStar.2.1, rfl⟩, hqStarC.2.1⟩
  have htbStar : tbStar ∈ D_tb := mem_enrichedRange_iff.mpr ⟨qStar.2.2, rfl⟩
  refine ⟨qStar.1.1, hqStarC.1.1, qStar.1.2, tStar, htStar, tbStar, htbStar, fun z hz γ t tb ↦ ?_⟩
  by_cases hmem : t ∈ D_t ∧ tb ∈ D_tb
  · obtain ⟨w, rfl⟩ := mem_enrichedRange_iff.mp hmem.1.1
    obtain ⟨wb, rfl⟩ := mem_enrichedRange_iff.mp hmem.2
    have hle := isMinOn_iff.mp hmin_Ψ ((z, γ), (w, wb))
      ⟨⟨hz, mem_univ γ⟩, ⟨hmem.1.2, mem_univ wb⟩⟩
    simp only [abstractRockafellianPullback_def, abstractIntegralPullback_def] at hle
    rw [smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem htStar,
      TauCeti.erealIndicator_of_mem htbStar, add_zero, add_zero,
      smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem hmem.1,
      TauCeti.erealIndicator_of_mem hmem.2, add_zero, add_zero]
    exact hle
  · rw [not_and_or] at hmem
    rw [smoothedCorruptedRockafellian_eq_top_of_notMem (zero_le_one.trans hκ.le) hfg.proper_f₀
      g s ρ_ε η_ε H ((z, γ), (t, tb)) hmem]
    exact le_top

section UniformConvexXi

variable [CompleteSpace Ξ] [UniformConvexSpace Ξ]

/-- Existence of a minimizer for `smoothedCorruptedRockafellian` when `Ξ` is a complete uniformly
convex Banach space, `1 < q < ⊤`, `1 < q' < ⊤`, `Z_ad` is bounded, and `g` is bounded below. -/
theorem exists_minimizer_smoothedCorruptedRockafellian_of_isBounded
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : 1 < q) (hq_top : q ≠ ⊤) (hq' : 1 < q') (hq'_top : q' ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))) [FiniteDimensional ℝ S_ρ]
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))) [FiniteDimensional ℝ S_η]
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) ×
        (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)),
      0 ≤ H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) × (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) × (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
        {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set},
      ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ),
          smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set})
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((zStar, γStar), (tStar, tbStar)) ≤
          smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set})
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((z, γ), (t, tb)) :=
  exists_minimizer_smoothedCorruptedRockafellian_of_reflexive hq hq_top hS hSfin hζ hδ hκ hθ hZ
    hZad_ne hZad_closed hZad_conv hW hWb
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq' hq'_top) hs hfg (Or.inl hZad_bdd)
    hg_bdd hρ η_ε hιW S_ρ hιWb S_η hH_nn hH_lsc hH_coerc

/-- Existence of a minimizer for `smoothedCorruptedRockafellian` when `Ξ` is a complete uniformly
convex Banach space, `1 < q < ⊤`, `1 < q' < ⊤`, `f₀` is norm-coercive on `Z_ad`, and `g` is
bounded below. -/
theorem exists_minimizer_smoothedCorruptedRockafellian_of_coercive
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : 1 < q) (hq_top : q ≠ ⊤) (hq' : 1 < q') (hq'_top : q' ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad) (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))) [FiniteDimensional ℝ S_ρ]
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))) [FiniteDimensional ℝ S_η]
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) ×
        (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)),
      0 ≤ H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) × (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) × (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
        {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set},
      ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ),
          smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set})
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((zStar, γStar), (tStar, tbStar)) ≤
          smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set})
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((z, γ), (t, tb)) :=
  exists_minimizer_smoothedCorruptedRockafellian_of_reflexive hq hq_top hS hSfin hζ hδ hκ hθ hZ
    hZad_ne hZad_closed hZad_conv hW hWb
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq' hq'_top) hs hfg (Or.inr hf₀_coerc)
    hg_bdd hρ η_ε hιW S_ρ hιWb S_η hH_nn hH_lsc hH_coerc

end UniformConvexXi

end EnrichedExistence

/-! ### Concrete rank-one orthogonal enrichment operators on `L²([0, 1])` -/

section ConcreteRankOneOperators

private noncomputable def unitIccMeas : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private lemma unitIccMeas_univ : unitIccMeas univ = 1 := by
  rw [unitIccMeas, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance instIsFiniteMeasureUnitIcc : IsFiniteMeasure unitIccMeas :=
  ⟨unitIccMeas_univ ▸ ENNReal.one_lt_top⟩

private noncomputable def rankOneCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight e

private lemma rankOneCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (c : ℝ) : rankOneCLM e c = c • e := rfl

private lemma isCompactOperator_rankOneCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) : IsCompactOperator (rankOneCLM e) :=
  (isCompactOperator_iff_image_closedBall_subset_compact (rankOneCLM e).toLinearMap zero_lt_one).mpr
    ⟨rankOneCLM e '' Metric.closedBall (0 : ℝ) 1,
      (isCompact_closedBall (0 : ℝ) 1).image (rankOneCLM e).continuous, subset_rfl⟩

private lemma injective_rankOneCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E} (he : e ≠ 0) : Injective (rankOneCLM e) := by
  intro c₁ c₂ h
  have hsub : (c₁ - c₂) • e = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he)

private lemma integral_indicator_Icc_unitIcc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ ξ, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) ξ ∂unitIccMeas = b - a := by
  rw [unitIccMeas, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_one]

private lemma integral_indicator_Ioc_unitIcc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ ξ, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) ξ ∂unitIccMeas = b - a := by
  rw [unitIccMeas, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)), setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_one]

private lemma integral_indicator_Ioc_mul_id_unitIcc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ ξ, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ ∂unitIccMeas = (b ^ 2 - a ^ 2) / 2 := by
  have heq : (fun ξ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ) =
      (Ioc a b).indicator (fun ξ ↦ ξ) := by
    ext ξ; by_cases h : ξ ∈ Ioc a b <;> simp [h]
  rw [heq, unitIccMeas, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    ← intervalIntegral.integral_of_le hab, integral_id]

private noncomputable def orthoWave1Fun : ℝ → ℝ :=
  fun ξ ↦ (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ -
    (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ

private lemma measurable_orthoWave1Fun : Measurable orthoWave1Fun :=
  (measurable_const.indicator measurableSet_Icc).sub
    (measurable_const.indicator measurableSet_Ioc)

private lemma memLp_orthoWave1Fun : MemLp orthoWave1Fun 2 unitIccMeas := by
  refine MemLp.of_bound measurable_orthoWave1Fun.aestronglyMeasurable 2
    (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [orthoWave1Fun]
  rw [Real.norm_eq_abs]
  have h1 : |(Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
    by_cases h : ξ ∈ Icc (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have h2 : |(Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
    by_cases h : ξ ∈ Ioc (1 / 2 : ℝ) 1
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  linarith [abs_sub ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ)
    ((Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ)]

private lemma integral_orthoWave1Fun : ∫ ξ, orthoWave1Fun ξ ∂unitIccMeas = 0 := by
  have hi1 : Integrable ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hi2 : Integrable ((Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  change ∫ ξ, ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ -
    (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ) ∂unitIccMeas = 0
  rw [integral_sub hi1 hi2,
    integral_indicator_Icc_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_unitIcc (by norm_num) (by norm_num) le_rfl]
  norm_num

private lemma integral_orthoWave1Fun_sq : ∫ ξ, orthoWave1Fun ξ * orthoWave1Fun ξ ∂unitIccMeas =
    1 := by
  have heq : (fun ξ ↦ orthoWave1Fun ξ * orthoWave1Fun ξ) =
      fun ξ ↦ (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ +
        (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ := by
    ext ξ
    dsimp only [orthoWave1Fun]
    by_cases h1 : ξ ∈ Icc (0 : ℝ) (1 / 2)
    · have h2 : ξ ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt_of_ge h1.2 h.1
      rw [indicator_of_mem h1, indicator_of_notMem h2]; ring
    · by_cases h2 : ξ ∈ Ioc (1 / 2 : ℝ) 1
      · rw [indicator_of_notMem h1, indicator_of_mem h2]; ring
      · rw [indicator_of_notMem h1, indicator_of_notMem h2]; ring
  have hi1 : Integrable ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hi2 : Integrable ((Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  rw [heq, integral_add hi1 hi2,
    integral_indicator_Icc_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_unitIcc (by norm_num) (by norm_num) le_rfl]
  norm_num

private noncomputable def orthoWave1On {ν : Measure ℝ} (hν : ν = unitIccMeas) : Lp ℝ 2 ν :=
  (hν ▸ memLp_orthoWave1Fun).toLp orthoWave1Fun

private lemma orthoWave1On_ae {ν : Measure ℝ} (hν : ν = unitIccMeas) :
    (orthoWave1On hν : ℝ → ℝ) =ᵐ[ν] orthoWave1Fun :=
  MemLp.coeFn_toLp (hν ▸ memLp_orthoWave1Fun)

private lemma norm_orthoWave1On_sq {ν : Measure ℝ} (hν : ν = unitIccMeas) :
    ‖orthoWave1On hν‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hae : (fun ξ ↦ inner ℝ (orthoWave1On hν ξ) (orthoWave1On hν ξ)) =ᵐ[ν]
      fun ξ ↦ orthoWave1Fun ξ * orthoWave1Fun ξ := by
    filter_upwards [orthoWave1On_ae hν] with ξ hξ
    rw [hξ, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hae]
  subst hν
  exact integral_orthoWave1Fun_sq

private lemma orthoWave1On_ne_zero {ν : Measure ℝ} (hν : ν = unitIccMeas) :
    orthoWave1On hν ≠ 0 := by
  intro h0
  have hn := norm_orthoWave1On_sq hν
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma inner_orthoWave1On_eq_zero_of_ae_const {ν : Measure ℝ} (hν : ν = unitIccMeas)
    {u : Lp ℝ 2 ν} (hu : (u : ℝ → ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ)) :
    inner ℝ (orthoWave1On hν) u = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun ξ ↦ inner ℝ (orthoWave1On hν ξ) (u ξ)) =ᵐ[ν] orthoWave1Fun := by
    filter_upwards [orthoWave1On_ae hν, hu] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
  rw [integral_congr_ae hae]
  subst hν
  exact integral_orthoWave1Fun

private lemma inner_orthoWave1On_span_eq_zero {ν : Measure ℝ} (hν : ν = unitIccMeas)
    {u : Lp ℝ 2 ν} (hu : (u : ℝ → ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ))
    {v : Lp ℝ 2 ν} (hv : v ∈ Submodule.span ℝ ({u} : Set (Lp ℝ 2 ν))) :
    inner ℝ (orthoWave1On hν) v = 0 := by
  have hle : Submodule.span ℝ ({u} : Set (Lp ℝ 2 ν)) ≤
      LinearMap.ker (innerSL ℝ (orthoWave1On hν)).toLinearMap :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr (inner_orthoWave1On_eq_zero_of_ae_const hν hu))
  exact hle hv

private noncomputable def orthoWave2Fun : ℝ → ℝ :=
  fun ξ ↦ (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ -
    2 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ +
    (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ

private lemma measurable_orthoWave2Fun : Measurable orthoWave2Fun :=
  ((measurable_const.indicator measurableSet_Icc).sub
    ((measurable_const.indicator measurableSet_Ioc).const_mul 2)).add
    (measurable_const.indicator measurableSet_Ioc)

private lemma memLp_orthoWave2Fun : MemLp orthoWave2Fun 2 unitIccMeas := by
  refine MemLp.of_bound measurable_orthoWave2Fun.aestronglyMeasurable 4
    (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [orthoWave2Fun]
  rw [Real.norm_eq_abs]
  have h1 : |(Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
    by_cases h : ξ ∈ Icc (0 : ℝ) (1 / 3)
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have h2 : |(Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
    by_cases h : ξ ∈ Ioc (1 / 3 : ℝ) (2 / 3)
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have h3 : |(Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
    by_cases h : ξ ∈ Ioc (2 / 3 : ℝ) 1
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have ha := abs_add_le
    ((Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ -
      2 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
    ((Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ)
  have hb := abs_sub ((Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
    (2 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith

private lemma integral_orthoWave2Fun : ∫ ξ, orthoWave2Fun ξ ∂unitIccMeas = 0 := by
  have hi1 : Integrable ((Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hi2 : Integrable ((Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hi3 : Integrable ((Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  change ∫ ξ, ((Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ -
    2 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ +
    (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ) ∂unitIccMeas = 0
  rw [integral_add (hi1.sub (hi2.const_mul 2)) hi3
      (f := fun ξ ↦ (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ -
        2 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
      (g := fun ξ ↦ (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ),
    integral_sub hi1 (hi2.const_mul 2)
      (f := fun ξ ↦ (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
      (g := fun ξ ↦ 2 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ),
    integral_const_mul,
    integral_indicator_Icc_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_unitIcc (by norm_num) (by norm_num) le_rfl]
  norm_num

private lemma integrable_indicator_Ioc_mul_id_unitIcc (a b : ℝ) :
    Integrable (fun ξ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ) unitIccMeas := by
  have heq : (fun ξ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ) =
      (Ioc a b).indicator (fun ξ : ℝ ↦ ξ) := by
    ext ξ; by_cases h : ξ ∈ Ioc a b <;> simp [h]
  rw [heq]
  refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc)
  exact (continuousOn_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self |>.mono_measure
    Measure.restrict_le_self

private lemma integral_orthoWave2Fun_mul_id : ∫ ξ, orthoWave2Fun ξ * ξ ∂unitIccMeas = 0 := by
  have hi1 := integrable_indicator_Ioc_mul_id_unitIcc 0 (1 / 3)
  have hi2 := integrable_indicator_Ioc_mul_id_unitIcc (1 / 3) (2 / 3)
  have hi3 := integrable_indicator_Ioc_mul_id_unitIcc (2 / 3) 1
  have hae : (fun ξ ↦ orthoWave2Fun ξ * ξ) =ᵐ[unitIccMeas]
      fun ξ ↦ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ -
        2 * ((Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ) +
        (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ := by
    have h0 : (Ioc (0 : ℝ) (1 / 3) : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) (1 / 3) := Ioc_ae_eq_Icc
    filter_upwards [ae_mono Measure.restrict_le_self h0] with ξ hξ
    have hind : (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ =
        (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ := by
      by_cases h : ξ ∈ Ioc (0 : ℝ) (1 / 3)
      · rw [indicator_of_mem (hξ.mp h), indicator_of_mem h]
      · rw [indicator_of_notMem (fun hm ↦ h (hξ.mpr hm)), indicator_of_notMem h]
    dsimp only [orthoWave2Fun]
    rw [hind]
    ring
  rw [integral_congr_ae hae,
    integral_add (hi1.sub (hi2.const_mul 2)) hi3
      (f := fun ξ ↦ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ -
        2 * ((Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ))
      (g := fun ξ ↦ (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ),
    integral_sub hi1 (hi2.const_mul 2)
      (f := fun ξ ↦ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ)
      (g := fun ξ ↦ 2 * ((Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ * ξ)),
    integral_const_mul,
    integral_indicator_Ioc_mul_id_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_mul_id_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_mul_id_unitIcc (by norm_num) (by norm_num) le_rfl]
  norm_num

private lemma integral_orthoWave2Fun_sq : ∫ ξ, orthoWave2Fun ξ * orthoWave2Fun ξ ∂unitIccMeas =
    2 := by
  have heq : (fun ξ ↦ orthoWave2Fun ξ * orthoWave2Fun ξ) =
      fun ξ ↦ (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ +
        4 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ +
        (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ := by
    ext ξ
    dsimp only [orthoWave2Fun]
    by_cases h1 : ξ ∈ Icc (0 : ℝ) (1 / 3)
    · have h2 : ξ ∉ Ioc (1 / 3 : ℝ) (2 / 3) := fun h ↦ not_lt_of_ge h1.2 h.1
      have h3 : ξ ∉ Ioc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h1.2, h.1]
      rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem h3]; ring
    · by_cases h2 : ξ ∈ Ioc (1 / 3 : ℝ) (2 / 3)
      · have h3 : ξ ∉ Ioc (2 / 3 : ℝ) 1 := fun h ↦ not_lt_of_ge h2.2 h.1
        rw [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_notMem h3]; ring
      · by_cases h3 : ξ ∈ Ioc (2 / 3 : ℝ) 1
        · rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_mem h3]; ring
        · rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3]; ring
  have hi1 : Integrable ((Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hi2 : Integrable ((Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hi3 : Integrable ((Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) unitIccMeas :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  rw [heq,
    integral_add (hi1.add (hi2.const_mul 4)) hi3
      (f := fun ξ ↦ (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ +
        4 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
      (g := fun ξ ↦ (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) ξ),
    integral_add hi1 (hi2.const_mul 4)
      (f := fun ξ ↦ (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ)
      (g := fun ξ ↦ 4 * (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) ξ),
    integral_const_mul,
    integral_indicator_Icc_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_unitIcc (by norm_num) (by norm_num) (by norm_num),
    integral_indicator_Ioc_unitIcc (by norm_num) (by norm_num) le_rfl]
  norm_num

private noncomputable def orthoWave2On {ν : Measure ℝ} (hν : ν = unitIccMeas) : Lp ℝ 2 ν :=
  (hν ▸ memLp_orthoWave2Fun).toLp orthoWave2Fun

private lemma orthoWave2On_ae {ν : Measure ℝ} (hν : ν = unitIccMeas) :
    (orthoWave2On hν : ℝ → ℝ) =ᵐ[ν] orthoWave2Fun :=
  MemLp.coeFn_toLp (hν ▸ memLp_orthoWave2Fun)

private lemma norm_orthoWave2On_sq {ν : Measure ℝ} (hν : ν = unitIccMeas) :
    ‖orthoWave2On hν‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hae : (fun ξ ↦ inner ℝ (orthoWave2On hν ξ) (orthoWave2On hν ξ)) =ᵐ[ν]
      fun ξ ↦ orthoWave2Fun ξ * orthoWave2Fun ξ := by
    filter_upwards [orthoWave2On_ae hν] with ξ hξ
    rw [hξ, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hae]
  subst hν
  exact integral_orthoWave2Fun_sq

private lemma orthoWave2On_ne_zero {ν : Measure ℝ} (hν : ν = unitIccMeas) :
    orthoWave2On hν ≠ 0 := by
  intro h0
  have hn := norm_orthoWave2On_sq hν
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma inner_orthoWave2On_eq_zero_of_ae_const {ν : Measure ℝ} (hν : ν = unitIccMeas)
    {u : Lp ℝ 2 ν} (hu : (u : ℝ → ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ)) :
    inner ℝ (orthoWave2On hν) u = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun ξ ↦ inner ℝ (orthoWave2On hν ξ) (u ξ)) =ᵐ[ν] orthoWave2Fun := by
    filter_upwards [orthoWave2On_ae hν, hu] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
  rw [integral_congr_ae hae]
  subst hν
  exact integral_orthoWave2Fun

private lemma inner_orthoWave2On_eq_zero_of_ae_id {ν : Measure ℝ} (hν : ν = unitIccMeas)
    {u : Lp ℝ 2 ν} (hu : (u : ℝ → ℝ) =ᵐ[ν] id) :
    inner ℝ (orthoWave2On hν) u = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun ξ ↦ inner ℝ (orthoWave2On hν ξ) (u ξ)) =ᵐ[ν]
      fun ξ ↦ orthoWave2Fun ξ * ξ := by
    filter_upwards [orthoWave2On_ae hν, hu] with ξ h1 h2
    rw [h1, h2, id_eq, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  subst hν
  exact integral_orthoWave2Fun_mul_id

private lemma inner_orthoWave2On_span_pair_eq_zero {ν : Measure ℝ} (hν : ν = unitIccMeas)
    {u₁ u₂ : Lp ℝ 2 ν} (hu₁ : (u₁ : ℝ → ℝ) =ᵐ[ν] id)
    (hu₂ : (u₂ : ℝ → ℝ) =ᵐ[ν] (fun _ ↦ (1 : ℝ)) ∨ u₂ = 0)
    {v : Lp ℝ 2 ν} (hv : v ∈ Submodule.span ℝ ({u₁, u₂} : Set (Lp ℝ 2 ν))) :
    inner ℝ (orthoWave2On hν) v = 0 := by
  have hle : Submodule.span ℝ ({u₁, u₂} : Set (Lp ℝ 2 ν)) ≤
      LinearMap.ker (innerSL ℝ (orthoWave2On hν)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | hmem)
    · exact inner_orthoWave2On_eq_zero_of_ae_id hν hu₁
    · rw [mem_singleton_iff] at hmem
      subst hmem
      rcases hu₂ with hconst | rfl
      · exact inner_orthoWave2On_eq_zero_of_ae_const hν hconst
      · simp
  exact hle hv

private lemma norm_smul_add_ortho_sq {ν : Measure ℝ} {e v : Lp ℝ 2 ν}
    (hortho : inner ℝ e v = 0) (c : ℝ) :
    ‖c • e + v‖ ^ 2 = c ^ 2 * ‖e‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, hortho, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma disjoint_range_rankOneCLM_of_ortho {ν : Measure ℝ} {e : Lp ℝ 2 ν}
    (he : e ≠ 0) {S_sub : Submodule ℝ (Lp ℝ 2 ν)}
    (hortho : ∀ v ∈ S_sub, inner ℝ e v = 0) :
    Disjoint (LinearMap.range (rankOneCLM e).toLinearMap) S_sub := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨c, rfl⟩ hxS
  let x := rankOneCLM e c
  have heq0 : c • e + -x = 0 := add_neg_cancel _
  have hsq := norm_smul_add_ortho_sq (hortho (-x) (S_sub.neg_mem hxS)) c
  rw [heq0, norm_zero, norm_neg] at hsq
  have he_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hc0 : c = 0 := by
    by_contra hc
    have hc_pos : 0 < c ^ 2 * ‖e‖ ^ 2 := mul_pos (sq_pos_of_ne_zero hc) he_pos
    linarith [sq_nonneg ‖x‖]
  change rankOneCLM e c = 0
  rw [rankOneCLM_apply, hc0, zero_smul]

private lemma norm_le_norm_enrichedEmbedCLM_univ {μ : Measure ℝ} (hμc : μ (univ : Set ℝ)ᶜ = 0)
    {e : Lp ℝ 2 (μ.restrict (univ : Set ℝ))} (he : 1 ≤ ‖e‖ ^ 2)
    (S_sub : Submodule ℝ (Lp ℝ 2 (μ.restrict (univ : Set ℝ))))
    (hortho : ∀ v ∈ S_sub, inner ℝ e v = 0)
    (p : ℝ × S_sub × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) :
    ‖p‖ ≤ ‖enrichedEmbedCLM MeasurableSet.univ (rankOneCLM e) S_sub p‖ := by
  let g3 : ℝ → ℝ := p.2.2
  have hp3 : ‖p.2.2‖ = 0 := by
    rw [Lp.norm_def]
    change (eLpNorm g3 2 (μ.restrict (univ : Set ℝ)ᶜ)).toReal = 0
    rw [Measure.restrict_eq_zero.mpr hμc, eLpNorm_measure_zero, ENNReal.toReal_zero]
  let ge : ℝ → ℝ := enrichedEmbedCLM MeasurableSet.univ (rankOneCLM e) S_sub p
  let gs : ℝ → ℝ :=
    ((p.1 • e + (p.2.1 : Lp ℝ 2 (μ.restrict (univ : Set ℝ))) :
      Lp ℝ 2 (μ.restrict (univ : Set ℝ))) : ℝ → ℝ)
  have hae : ge =ᵐ[μ] gs := by
    have h := enrichedEmbedCLM_restrict_ae MeasurableSet.univ (rankOneCLM e) S_sub p.1 p.2.1 p.2.2
    simpa [Measure.restrict_univ, ge, gs, rankOneCLM_apply] using h
  have hnorm_eq : ‖enrichedEmbedCLM MeasurableSet.univ (rankOneCLM e) S_sub p‖ =
      ‖p.1 • e + (p.2.1 : Lp ℝ 2 (μ.restrict (univ : Set ℝ)))‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    change (eLpNorm ge 2 μ).toReal = (eLpNorm gs 2 (μ.restrict univ)).toReal
    rw [Measure.restrict_univ, eLpNorm_congr_ae hae]
  have hsq : ‖p‖ ^ 2 ≤ ‖enrichedEmbedCLM MeasurableSet.univ (rankOneCLM e) S_sub p‖ ^ 2 := by
    rw [hnorm_eq, norm_smul_add_ortho_sq (hortho p.2.1 p.2.1.2) p.1, Prod.norm_def, Prod.norm_def,
      hp3, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
    have hcoe_norm : ‖p.2.1‖ = ‖(p.2.1 : Lp ℝ 2 (μ.restrict (univ : Set ℝ)))‖ := rfl
    have hc_le : p.1 ^ 2 ≤ p.1 ^ 2 * ‖e‖ ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg p.1) he
    rcases le_total |p.1| ‖p.2.1‖ with hle | hle
    · rw [max_eq_right hle, hcoe_norm]
      linarith [sq_nonneg p.1]
    · rw [max_eq_left hle, sq_abs]
      linarith [sq_nonneg ‖(p.2.1 : Lp ℝ 2 (μ.restrict (univ : Set ℝ)))‖]
  nlinarith [norm_nonneg p,
    norm_nonneg (enrichedEmbedCLM MeasurableSet.univ (rankOneCLM e) S_sub p)]

end ConcreteRankOneOperators

/-! ### Unbounded-`g` counterexample on `L²([0, 1])` -/

section UnboundedGCounterexample

/-- Hypothesis-sharpness counterexample on genuine `L²` probability and perturbation spaces:
even when `Z_ad = {0}` is bounded, `g(u) = -2 u` and `s(ξ, z) = ξ` satisfy `SolutionMapAssump`,
`ObjectiveAssump`, and `GrowthAssump`, `ζ` is the Chen–Mangasarian kernel, `ιW, ιWb : ℝ →L[ℝ] L²`
are nonzero compact injective rank-one operators, and `H` is the norm on `L² × L²` (coercive on
both `L² × L²` and the enriched direct-sum space), omitting the lower bound on `g` makes
`smoothedCorruptedRockafellian` unbounded below and admitting no minimizer. -/
theorem not_exists_minimizer_smoothedCorruptedRockafellian_unbounded_g : (
    ∃ (μ : Measure ℝ) (S_set : Set ℝ) (hS : MeasurableSet S_set),
      μ S_set < ⊤ ∧
      ∃ (ρ_ε idT η_ε : Lp ℝ 2 μ)
        (ιW : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set))
        (ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set)),
        let S_ρ := densitySpanSubmodule μ 2 S_set ρ_ε
        let S_η := supportSpanSubmodule μ 2 S_set idT η_ε
        let T_ε := enrichedRange hS ιW S_ρ
        let Tb_ε := enrichedRange hS ιWb S_η
        let D_t := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 S_set}
        let D_tb := (Tb_ε : Set (Lp ℝ 2 μ))
        let Z_ad : Set ℝ := {0}
        let f₀ : ℝ → EReal := fun _ ↦ 0
        let g : ℝ → ℝ := fun u ↦ -2 * u
        let s : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
        let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p‖
        ρ_ε ∈ probDensitySubSet μ 2 S_set ∧ η_ε ∈ corruptionMapSubSet μ 2 S_set ∧
        IsCompactOperator ιW ∧ Injective ιW ∧ Disjoint (LinearMap.range ιW.toLinearMap) S_ρ ∧
        IsCompactOperator ιWb ∧ Injective ιWb ∧ Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
        IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ IsBounded Z_ad ∧ Z_ad.Nonempty ∧
        SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧ GrowthAssump g s ∧
        SmoothingKernelAssump chenMangasarianKernel ∧ PenaltyAssump H ∧
        TauCeti.IsNormCoercive (fun w :
            (ℝ × S_ρ × Lp ℝ 2 (μ.restrict S_setᶜ)) ×
              (ℝ × S_η × Lp ℝ 2 (μ.restrict S_setᶜ)) ↦
          (H (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2) : EReal)) ∧
        ¬ ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ (T_ε : Set (Lp ℝ 2 μ)),
          ∃ tbStar ∈ (Tb_ε : Set (Lp ℝ 2 μ)),
            ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ 2 μ) (tb : Lp ℝ 2 μ),
              smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
                f₀ g s ρ_ε η_ε H D_t D_tb ((zStar, γStar), (tStar, tbStar)) ≤
              smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
                f₀ g s ρ_ε η_ε H D_t D_tb ((z, γ), (t, tb))) := by
  let μ : Measure ℝ := unitIccMeas
  have hμ_univ : μ univ = 1 := unitIccMeas_univ
  have hν_eq : μ.restrict (univ : Set ℝ) = unitIccMeas := Measure.restrict_univ
  let ρ_ε : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hξ.1]
    exact hξ.2
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  have hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
  let e₁ := orthoWave1On hν_eq
  let e₂ := orthoWave2On hν_eq
  let ιW := rankOneCLM e₁
  let ιWb := rankOneCLM e₂
  let S_ρ := densitySpanSubmodule μ 2 (univ : Set ℝ) ρ_ε
  let S_η := supportSpanSubmodule μ 2 (univ : Set ℝ) idT ρ_ε
  refine ⟨μ, univ, MeasurableSet.univ, hμ_univ ▸ ENNReal.one_lt_top, ρ_ε, idT, ρ_ε, ιW, ιWb, ?_⟩
  have hzero_compl : ∀ f : ℝ → ℝ, f =ᵐ[μ.restrict (univ : Set ℝ)ᶜ] 0 := fun _ ↦
    ae_iff.mpr (by simp)
  have hρ_sub : ρ_ε ∈ probDensitySubSet μ 2 univ := by
    rw [mem_probDensitySubSet_iff]
    refine ⟨?_, (memLp_const (1 : ℝ)).ae_eq hρ_ae.symm, hzero_compl _, ?_, ?_⟩
    · filter_upwards [hρ_ae] with ξ hξ; rw [hξ]; exact zero_le_one
    · rw [integrableOn_univ]; exact (integrable_const (1 : ℝ)).congr hρ_ae.symm
    · rw [Measure.restrict_univ, integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ]
      norm_num
  have hρ_rest_ae : (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε : ℝ → ℝ) =ᵐ[
      μ.restrict (univ : Set ℝ)] fun _ ↦ (1 : ℝ) :=
    (LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε).trans (ae_restrict_of_ae hρ_ae)
  have hid_rest_ae : (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) idT : ℝ → ℝ) =ᵐ[
      μ.restrict (univ : Set ℝ)] id :=
    (LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) idT).trans (ae_restrict_of_ae hid_ae)
  have hortho_Sρ : ∀ v ∈ S_ρ, inner ℝ e₁ v = 0 := fun _ hv ↦ by
    dsimp only [S_ρ] at hv
    rw [densitySpanSubmodule_def] at hv
    exact inner_orthoWave1On_span_eq_zero hν_eq hρ_rest_ae hv
  have hortho_Sη : ∀ v ∈ S_η, inner ℝ e₂ v = 0 := fun _ hv ↦ by
    dsimp only [S_η] at hv
    rw [supportSpanSubmodule_def] at hv
    exact inner_orthoWave2On_span_pair_eq_zero hν_eq hid_rest_ae (Or.inl hρ_rest_ae) hv
  let s : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let g : ℝ → ℝ := fun u ↦ -2 * u
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_id
      weak_tendsto := fun hξ _ ↦ tendsto_toWeakSpace_real_iff.mpr hξ }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_const 0
      weakLsc_g := by
        let gCLM : StrongDual ℝ ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
        rw [show (fun u : ℝ ↦ (g u : EReal)) = fun u ↦ (gCLM u : EReal) by ext u; simp [g, gCLM]]
        exact TauCeti.isWeakSeqLowerSemicontinuous_coe_strongDual gCLM }
  have hgrowth : GrowthAssump g s :=
    ⟨⟨fun _ ↦ 2, fun _ _ ↦ by norm_num, fun ξ _ ↦ by
      simp only [g, s, abs_mul, abs_neg, abs_two, Real.norm_eq_abs, le_rfl]⟩⟩
  have hH_coerc : TauCeti.IsNormCoercive (fun w :
      (ℝ × S_ρ × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ×
        (ℝ × S_η × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ↦
      (‖(enrichedEmbedCLM MeasurableSet.univ ιW S_ρ w.1,
        enrichedEmbedCLM MeasurableSet.univ ιWb S_η w.2)‖ : EReal)) := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one le_rfl (β := 0) fun w ↦ ?_
    have h1 := norm_le_norm_enrichedEmbedCLM_univ (by simp)
      (le_of_eq (norm_orthoWave1On_sq hν_eq).symm) S_ρ hortho_Sρ w.1
    have h2 := norm_le_norm_enrichedEmbedCLM_univ (by simp)
      (by linarith [norm_orthoWave2On_sq hν_eq]) S_η hortho_Sη w.2
    have hn : ‖w‖ ≤ ‖(enrichedEmbedCLM MeasurableSet.univ ιW S_ρ w.1,
        enrichedEmbedCLM MeasurableSet.univ ιWb S_η w.2)‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max h1 h2
    simpa using hn
  refine ⟨hρ_sub, mem_corruptionMapSubSet_iff.mpr (hzero_compl _),
    isCompactOperator_rankOneCLM e₁, injective_rankOneCLM (orthoWave1On_ne_zero hν_eq),
    disjoint_range_rankOneCLM_of_ortho (orthoWave1On_ne_zero hν_eq) hortho_Sρ,
    isCompactOperator_rankOneCLM e₂, injective_rankOneCLM (orthoWave2On_ne_zero hν_eq),
    disjoint_range_rankOneCLM_of_ortho (orthoWave2On_ne_zero hν_eq) hortho_Sη,
    isClosed_singleton, convex_singleton 0, isBounded_singleton, singleton_nonempty 0,
    hs, hfg, hgrowth, smoothingKernelAssump_chenMangasarian, penaltyAssump_norm, hH_coerc, ?_⟩
  rintro ⟨zStar, -, γStar, tStar, -, tbStar, -, hmin⟩
  have hρ_norm : ‖ρ_ε‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hρ_ae, eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num),
      hμ_univ]
    norm_num
  have hρ_mem_Tb : ρ_ε ∈ enrichedRange MeasurableSet.univ ιWb S_η := by
    refine mem_enrichedRange_of_mem_span MeasurableSet.univ ιWb S_η ?_
    dsimp only [S_η]
    rw [supportSpanSubmodule_def]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  set D_t := (enrichedRange MeasurableSet.univ ιW S_ρ : Set (Lp ℝ 2 μ)) ∩
    {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 univ}
  set D_tb := (enrichedRange MeasurableSet.univ ιWb S_η : Set (Lp ℝ 2 μ))
  have h0_Dt : (0 : Lp ℝ 2 μ) ∈ D_t := by
    refine ⟨(enrichedRange MeasurableSet.univ ιW S_ρ).zero_mem, ?_⟩
    change ρ_ε + 0 ∈ probDensityLpSubSet μ 2 univ
    rw [add_zero]
    exact probDensitySubSet_subset_probDensityLpSubSet hρ_sub
  have hval_c : ∀ c : ℝ, 0 ≤ c →
      smoothedCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1 f₀ g s ρ_ε ρ_ε
        (fun p ↦ ‖p‖) D_t D_tb ((0, -2 * (1 + c)), (0, c • ρ_ε)) =
      ((2 * smoothPosPart chenMangasarianKernel 1 0 - 2 - c : ℝ) : EReal) := by
    intro c hc
    have htb_mem : c • ρ_ε ∈ D_tb := (enrichedRange MeasurableSet.univ ιWb S_η).smul_mem c hρ_mem_Tb
    rw [smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem h0_Dt,
      TauCeti.erealIndicator_of_mem htb_mem, add_zero, add_zero, add_zero]
    have hae_int : (fun ξ ↦ ENNReal.ofReal
        (smoothPosPart chenMangasarianKernel 1 (g (s ((ρ_ε + c • ρ_ε) ξ) 0) - (-2 * (1 + c))) *
          ρ_ε ξ)) =ᵐ[μ.restrict univ]
        fun _ ↦ ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1 0) := by
      rw [Measure.restrict_univ]
      filter_upwards [Lp.coeFn_add ρ_ε (c • ρ_ε), Lp.coeFn_smul c ρ_ε, hρ_ae] with ξ hadd hsm h1
      have harg : g (s ((ρ_ε + c • ρ_ε) ξ) 0) - (-2 * (1 + c)) = 0 := by
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, mul_one]
        simp only [g, s]; ring
      rw [harg, h1, mul_one]
    have hlint : ∫⁻ ξ in univ, ENNReal.ofReal
        (smoothPosPart chenMangasarianKernel 1 (g (s ((ρ_ε + c • ρ_ε) ξ) 0) - (-2 * (1 + c))) *
          ρ_ε ξ) ∂μ = ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1 0) := by
      rw [lintegral_congr_ae hae_int, setLIntegral_const, hμ_univ, mul_one]
    have hnorm_p : ‖((0 : Lp ℝ 2 μ), c • ρ_ε)‖ = c := by
      rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg hc, hρ_norm, mul_one,
        max_eq_right hc]
    rw [hlint, hnorm_p, EReal.coe_ennreal_ofReal,
      max_eq_left (smoothPosPart_nonneg smoothingKernelAssump_chenMangasarian zero_lt_one 0)]
    simp only [f₀, one_mul, zero_add]
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
    congr 1; ring
  let vStar : EReal :=
    smoothedCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1 f₀ g s ρ_ε ρ_ε
      (fun p ↦ ‖p‖) D_t D_tb ((zStar, γStar), (tStar, tbStar))
  have hvStar_ne_bot : vStar ≠ ⊥ := by
    rw [show vStar = smoothedCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1 f₀ g s
      ρ_ε ρ_ε (fun p ↦ ‖p‖) D_t D_tb ((zStar, γStar), (tStar, tbStar)) from rfl,
      smoothedCorruptedRockafellian_def]
    dsimp only [f₀]
    have add_ne_bot : ∀ {a b : EReal}, a ≠ ⊥ → b ≠ ⊥ → a + b ≠ ⊥ :=
      fun ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩
    have hI_ne_bot : ∀ x : ℝ≥0∞, (2 : EReal) * (x : EReal) ≠ ⊥ := fun x ↦ ne_of_gt
      ((EReal.bot_lt_coe 0).trans_le
        (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num)) (EReal.coe_ennreal_nonneg x)))
    exact add_ne_bot
      (add_ne_bot
        (add_ne_bot
          (add_ne_bot (add_ne_bot (EReal.coe_ne_bot 0) (EReal.coe_ne_bot γStar)) (hI_ne_bot _))
          (EReal.coe_ne_bot (1 * ‖(tStar, tbStar)‖)))
        (TauCeti.erealIndicator_ne_bot D_t tStar))
      (TauCeti.erealIndicator_ne_bot D_tb tbStar)
  have hle_zero : vStar ≤
      smoothedCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1 f₀ g s ρ_ε ρ_ε
        (fun p ↦ ‖p‖) D_t D_tb ((0, -2 * (1 + 0)), (0, (0 : ℝ) • ρ_ε)) :=
    hmin 0 (mem_singleton 0) (-2 * (1 + 0)) 0 ((0 : ℝ) • ρ_ε)
  rw [hval_c 0 le_rfl] at hle_zero
  lift vStar to ℝ using ⟨(hle_zero.trans_lt (EReal.coe_lt_top _)).ne, hvStar_ne_bot⟩ with r hr
  let c : ℝ := max 0 (2 * smoothPosPart chenMangasarianKernel 1 0 - 2 - r + 1)
  have hle_c : (r : EReal) ≤
      smoothedCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1 f₀ g s ρ_ε ρ_ε
        (fun p ↦ ‖p‖) D_t D_tb ((0, -2 * (1 + c)), (0, c • ρ_ε)) := by
    rw [hr]
    exact hmin 0 (mem_singleton 0) (-2 * (1 + c)) 0 (c • ρ_ε)
  rw [hval_c c (le_max_left _ _), EReal.coe_le_coe_iff] at hle_c
  linarith [le_max_right 0 (2 * smoothPosPart chenMangasarianKernel 1 0 - 2 - r + 1)]

end UnboundedGCounterexample

/-! ### Non-coercivity counterexample for the global `P` domain when `μ(S_setᶜ) > 0` -/

section PaperPDomainCounterexample

/-- Hypothesis-sharpness counterexample on genuine `L²` spaces with nonzero compact injective
enrichment operators `ιW, ιWb : ℝ →L[ℝ] L²(S_set)` and genuine identity map `idT`: when
`μ(S_setᶜ) > 0`, using the paper's global probability-density set `P` (`probDensitySet μ 2`,
`Preprint.tex`, eq. (4.1) and Theorem 4.1) instead of `probDensityLpSubSet μ 2 S_set` allows
feasible perturbations `t₁ ∈ T_ε ∩ (P - ρ_ε)` whose perturbed density `ρ_ε + t₁` vanishes on
`S_set`, destroying `γ`-coercivity (`Φ_ε^δ → -∞`) even when `Z_ad = {0}` is bounded, `g ≥ 0`,
`GrowthAssump g s` holds, and `H` is the norm on `L² × L²`. -/
theorem not_exists_minimizer_paper_P_domain : (
    ∃ (μ : Measure ℝ) (S_set : Set ℝ) (hS : MeasurableSet S_set),
      μ S_set < ⊤ ∧ 0 < μ S_setᶜ ∧
      ∃ (ρ_ε idT η_ε : Lp ℝ 2 μ)
        (ιW : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set))
        (ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set)),
        let S_ρ := densitySpanSubmodule μ 2 S_set ρ_ε
        let S_η := supportSpanSubmodule μ 2 S_set idT η_ε
        let T_ε := enrichedRange hS ιW S_ρ
        let Tb_ε := enrichedRange hS ιWb S_η
        let D_t := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensitySet μ 2}
        let D_tb := (Tb_ε : Set (Lp ℝ 2 μ))
        let Z_ad : Set ℝ := {0}
        let f₀ : ℝ → EReal := fun _ ↦ 0
        let g : ℝ → ℝ := fun _ ↦ 0
        let s : ℝ → ℝ → ℝ := fun _ _ ↦ 0
        let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p‖
        ρ_ε ∈ probDensitySubSet μ 2 S_set ∧ η_ε ∈ corruptionMapSubSet μ 2 S_set ∧
        IsCompactOperator ιW ∧ Injective ιW ∧ Disjoint (LinearMap.range ιW.toLinearMap) S_ρ ∧
        IsCompactOperator ιWb ∧ Injective ιWb ∧ Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
        IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ IsBounded Z_ad ∧ Z_ad.Nonempty ∧
        SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
        (∃ c : ℝ, ∀ u : ℝ, c ≤ g u) ∧ GrowthAssump g s ∧
        SmoothingKernelAssump chenMangasarianKernel ∧ PenaltyAssump H ∧
        ¬ ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ (T_ε : Set (Lp ℝ 2 μ)),
          ∃ tbStar ∈ (Tb_ε : Set (Lp ℝ 2 μ)),
            ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ 2 μ) (tb : Lp ℝ 2 μ),
              smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
                f₀ g s ρ_ε η_ε H D_t D_tb ((zStar, γStar), (tStar, tbStar)) ≤
              smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
                f₀ g s ρ_ε η_ε H D_t D_tb ((z, γ), (t, tb))) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
  let S_set : Set ℝ := Icc (0 : ℝ) 1
  have hS : MeasurableSet S_set := measurableSet_Icc
  have hμ_univ : μ univ = 3 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  have hμS_eq : μ.restrict S_set = unitIccMeas := by
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num))]
    rfl
  have hS_meas : μ S_set = 1 := by
    rw [Measure.restrict_apply hS, inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc]
    norm_num
  have hSc_pos : 0 < μ S_setᶜ := by
    rw [Measure.restrict_apply hS.compl]
    have hsub : Ioc (1 : ℝ) 3 ⊆ S_setᶜ ∩ Icc (0 : ℝ) 3 := fun x hx ↦
      ⟨fun h1 ↦ hx.1.not_ge h1.2, ⟨by linarith [hx.1], hx.2⟩⟩
    have hvol : volume (Ioc (1 : ℝ) 3) = 2 := by rw [Real.volume_Ioc]; norm_num
    exact (by norm_num : (0 : ℝ≥0∞) < 2).trans_le (hvol ▸ measure_mono hsub)
  let A₂ : Set ℝ := Icc (2 : ℝ) 3
  have hA₂_meas : MeasurableSet A₂ := measurableSet_Icc
  have hρ_mem : MemLp (S_set.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  let ρ_ε : Lp ℝ 2 μ := hρ_mem.toLp (S_set.indicator (fun _ ↦ (1 : ℝ)))
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] S_set.indicator (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp hρ_mem
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id 3 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hξ.1]
    exact hξ.2
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  have hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
  have hσ_mem : MemLp (A₂.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hA₂_meas.nullMeasurableSet
  let σ : Lp ℝ 2 μ := hσ_mem.toLp (A₂.indicator (fun _ ↦ (1 : ℝ)))
  have hσ_ae : (σ : ℝ → ℝ) =ᵐ[μ] A₂.indicator (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp hσ_mem
  let e₁ := orthoWave1On hμS_eq
  let e₂ := orthoWave2On hμS_eq
  let ιW := rankOneCLM e₁
  let ιWb := rankOneCLM e₂
  let S_ρ := densitySpanSubmodule μ 2 S_set ρ_ε
  let S_η := supportSpanSubmodule μ 2 S_set idT 0
  refine ⟨μ, S_set, hS, hS_meas ▸ ENNReal.one_lt_top, hSc_pos, ρ_ε, idT, 0, ιW, ιWb, ?_⟩
  have hρ_rest_ae : (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set ρ_ε : ℝ → ℝ) =ᵐ[μ.restrict S_set]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S_set ρ_ε,
      ae_mono Measure.restrict_le_self hρ_ae, ae_restrict_mem hS] with ξ h1 h2 h3
    rw [h1, h2, indicator_of_mem h3]
  have hid_rest_ae : (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set idT : ℝ → ℝ) =ᵐ[μ.restrict S_set] id :=
    (LpToLpRestrictCLM_coeFn ℝ S_set idT).trans (ae_mono Measure.restrict_le_self hid_ae)
  have h0_rest_zero : LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set (0 : Lp ℝ 2 μ) = 0 := map_zero _
  have hortho_Sρ : ∀ v ∈ S_ρ, inner ℝ e₁ v = 0 := fun _ hv ↦ by
    dsimp only [S_ρ] at hv
    rw [densitySpanSubmodule_def] at hv
    exact inner_orthoWave1On_span_eq_zero hμS_eq hρ_rest_ae hv
  have hortho_Sη : ∀ v ∈ S_η, inner ℝ e₂ v = 0 := fun _ hv ↦ by
    dsimp only [S_η] at hv
    rw [supportSpanSubmodule_def] at hv
    exact inner_orthoWave2On_span_pair_eq_zero hμS_eq hid_rest_ae (Or.inr h0_rest_zero) hv
  have hρ_sub : ρ_ε ∈ probDensitySubSet μ 2 S_set := by
    have hρ_nn : ∀ᵐ ξ ∂μ, 0 ≤ ρ_ε ξ := by
      filter_upwards [hρ_ae] with ξ hξ
      rw [hξ]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
    have hρ_top : MemLp (ρ_ε : ℝ → ℝ) ⊤ μ :=
      (memLp_top_of_bound aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ ↦ by norm_num)).indicator hS.nullMeasurableSet |>.ae_eq
        hρ_ae.symm
    have hρ_compl : (ρ_ε : ℝ → ℝ) =ᵐ[μ.restrict S_setᶜ] 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self hρ_ae, ae_restrict_mem hS.compl]
        with ξ hξ hnot
      rw [hξ, indicator_of_notMem hnot, Pi.zero_apply]
    have hρ_intS : IntegrableOn (ρ_ε : ℝ → ℝ) S_set μ :=
      ((Lp.memLp ρ_ε).restrict S_set).integrable (by norm_num)
    have hρ_int1 : ∫ ξ in S_set, ρ_ε ξ ∂μ = 1 := by
      rw [integral_congr_ae (ae_mono Measure.restrict_le_self hρ_ae),
        setIntegral_indicator hS, inter_self, setIntegral_const, smul_eq_mul, Measure.real,
        hS_meas]
      norm_num
    exact mem_probDensitySubSet_iff.mpr ⟨hρ_nn, hρ_top, hρ_compl, hρ_intS, hρ_int1⟩
  have hη_sub : (0 : Lp ℝ 2 μ) ∈ corruptionMapSubSet μ 2 S_set :=
    mem_corruptionMapSubSet_iff.mpr (ae_mono Measure.restrict_le_self (Lp.coeFn_zero ℝ 2 μ))
  let s : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let g : ℝ → ℝ := fun _ ↦ 0
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_const
      weak_tendsto := fun _ _ ↦ tendsto_const_nhds }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_const 0
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_const 0 }
  have hgrowth : GrowthAssump g s :=
    ⟨⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [g, s]⟩⟩
  refine ⟨hρ_sub, hη_sub, isCompactOperator_rankOneCLM e₁,
    injective_rankOneCLM (orthoWave1On_ne_zero hμS_eq),
    disjoint_range_rankOneCLM_of_ortho (orthoWave1On_ne_zero hμS_eq) hortho_Sρ,
    isCompactOperator_rankOneCLM e₂,
    injective_rankOneCLM (orthoWave2On_ne_zero hμS_eq),
    disjoint_range_rankOneCLM_of_ortho (orthoWave2On_ne_zero hμS_eq) hortho_Sη,
    isClosed_singleton, convex_singleton 0, isBounded_singleton, singleton_nonempty 0,
    hs, hfg, ⟨0, fun _ ↦ le_rfl⟩, hgrowth, smoothingKernelAssump_chenMangasarian,
    penaltyAssump_norm, ?_⟩
  rintro ⟨zStar, -, γStar, tStar, -, tbStar, -, hmin⟩
  let t₁ : Lp ℝ 2 μ := σ - ρ_ε
  have hdisj_S : Disjoint S_set A₂ := Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
    dsimp only [S_set, A₂] at hx1 hx2; linarith [hx1.2, hx2.1]
  have hσ_restrict_zero : (σ : ℝ → ℝ) =ᵐ[μ.restrict S_set] 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hσ_ae, ae_restrict_mem hS] with x hx hxS
    rw [hx, indicator_of_notMem (Set.disjoint_left.mp hdisj_S hxS), Pi.zero_apply]
  have ht₁_mem_T : t₁ ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ 2 μ)) := by
    refine mem_enrichedRange_of_mem_span hS ιW S_ρ ?_
    have heq_neg : LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set t₁ =
        -(LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set ρ_ε) := by
      refine Lp.ext ?_
      filter_upwards [LpToLpRestrictCLM_coeFn ℝ S_set t₁,
        Lp.coeFn_neg (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set ρ_ε),
        LpToLpRestrictCLM_coeFn ℝ S_set ρ_ε,
        ae_mono Measure.restrict_le_self (Lp.coeFn_sub σ ρ_ε), hσ_restrict_zero]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.neg_apply, h3, h4, Pi.sub_apply, h5, Pi.zero_apply, zero_sub]
    rw [heq_neg]
    refine Submodule.neg_mem _ ?_
    dsimp only [S_ρ]
    rw [densitySpanSubmodule_def]
    exact Submodule.subset_span (mem_singleton _)
  have hρt₁_eq : ρ_ε + t₁ = σ := by simp [t₁]
  have hσ_mem_P : σ ∈ probDensitySet μ 2 := by
    refine mem_probDensitySet_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [hσ_ae] with x hx
      rw [hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · exact (memLp_top_of_bound aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ ↦ by norm_num)).indicator hA₂_meas.nullMeasurableSet |>.ae_eq
        hσ_ae.symm
    · exact (Lp.memLp σ).integrable (by norm_num)
    · rw [integral_congr_ae hσ_ae]
      change ∫ x in Icc (0 : ℝ) 3, A₂.indicator (fun _ ↦ (1 : ℝ)) x = 1
      rw [setIntegral_indicator hA₂_meas,
        inter_eq_right.mpr (Icc_subset_Icc (by norm_num) le_rfl),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
      norm_num
  set D_t := (enrichedRange hS ιW S_ρ : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensitySet μ 2}
  set D_tb := (enrichedRange hS ιWb S_η : Set (Lp ℝ 2 μ))
  have ht₁_Dt : t₁ ∈ D_t :=
    ⟨ht₁_mem_T, show ρ_ε + t₁ ∈ probDensitySet μ 2 from hρt₁_eq ▸ hσ_mem_P⟩
  have h0_Dtb : (0 : Lp ℝ 2 μ) ∈ D_tb := (enrichedRange hS ιWb S_η).zero_mem
  have hval : ∀ γ : ℝ,
      smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1 f₀ g s ρ_ε 0
        (fun p ↦ ‖p‖) D_t D_tb ((0, γ), (t₁, 0)) =
      ((γ + ‖(t₁, (0 : Lp ℝ 2 μ))‖ : ℝ) : EReal) := by
    intro γ
    rw [smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem ht₁_Dt,
      TauCeti.erealIndicator_of_mem h0_Dtb, add_zero, add_zero]
    have hae_zero : (fun ξ ↦ ENNReal.ofReal
        (smoothPosPart chenMangasarianKernel 1 (g (s (((0 : Lp ℝ 2 μ) + 0) ξ) 0) - γ) *
          ((ρ_ε + t₁) ξ))) =ᵐ[μ.restrict S_set] fun _ ↦ 0 := by
      rw [hρt₁_eq]
      filter_upwards [hσ_restrict_zero] with ξ hξ
      simp [hξ]
    rw [lintegral_congr_ae hae_zero, lintegral_zero]
    simp only [f₀, zero_add, EReal.coe_ennreal_zero, mul_zero, add_zero, one_mul, ← EReal.coe_add]
  let vStar := smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
    f₀ g s ρ_ε 0 (fun p ↦ ‖p‖) D_t D_tb ((zStar, γStar), (tStar, tbStar))
  have hvStar_ne_bot : vStar ≠ ⊥ := by
    rw [show vStar = smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ_ε 0 (fun p ↦ ‖p‖) D_t D_tb ((zStar, γStar), (tStar, tbStar)) from rfl,
      smoothedCorruptedRockafellian_def]
    dsimp only [f₀]
    have add_ne_bot : ∀ {a b : EReal}, a ≠ ⊥ → b ≠ ⊥ → a + b ≠ ⊥ :=
      fun ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩
    have hI_ne_bot : ∀ x : ℝ≥0∞, (2 : EReal) * (x : EReal) ≠ ⊥ := fun x ↦ ne_of_gt
      ((EReal.bot_lt_coe 0).trans_le
        (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num)) (EReal.coe_ennreal_nonneg x)))
    exact add_ne_bot
      (add_ne_bot
        (add_ne_bot
          (add_ne_bot (add_ne_bot (EReal.coe_ne_bot 0) (EReal.coe_ne_bot γStar)) (hI_ne_bot _))
          (EReal.coe_ne_bot (1 * ‖(tStar, tbStar)‖)))
        (TauCeti.erealIndicator_ne_bot D_t tStar))
      (TauCeti.erealIndicator_ne_bot D_tb tbStar)
  have hle0 : vStar ≤
      smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1 f₀ g s ρ_ε 0
        (fun p ↦ ‖p‖) D_t D_tb ((0, 0), (t₁, 0)) :=
    hmin 0 (mem_singleton 0) 0 t₁ 0
  rw [hval 0] at hle0
  lift vStar to ℝ using ⟨(hle0.trans_lt (EReal.coe_lt_top _)).ne, hvStar_ne_bot⟩ with r hr
  have hle_neg := hmin 0 (mem_singleton 0) (r - ‖(t₁, (0 : Lp ℝ 2 μ))‖ - 1) t₁ 0
  rw [show smoothedCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1 f₀ g s ρ_ε 0
      (fun p ↦ ‖p‖) D_t D_tb ((zStar, γStar), (tStar, tbStar)) = (r : EReal) from hr.symm,
    hval (r - ‖(t₁, (0 : Lp ℝ 2 μ))‖ - 1), EReal.coe_le_coe_iff] at hle_neg
  linarith

end PaperPDomainCounterexample

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 4.1 -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 4.1
(`exists_minimizer_smoothedCorruptedRockafellian_of_isBounded`) on `μ = volume.restrict [0, 1]`
with `W = Wb = ℝ`, nonzero compact injective rank-one operators `ιW, ιWb`, direct-sum penalty
`H = enrichedDirectSumPenalty`, `Z_ad = [-1, 1]`, `f₀ z = z ^ 2`, `g u = u ^ 2`, `s ξ z = ξ + z`,
and Chen–Mangasarian kernel `ζ`. -/
theorem witness_exists_minimizer_smoothedCorruptedRockafellian : (
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let hS : MeasurableSet (univ : Set ℝ) := MeasurableSet.univ
    ∃ (ρ_ε idT η_ε : Lp ℝ 2 μ)
      (ιW : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict (univ : Set ℝ)))
      (ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict (univ : Set ℝ))),
      let S_ρ := densitySpanSubmodule μ 2 (univ : Set ℝ) ρ_ε
      let S_η := supportSpanSubmodule μ 2 (univ : Set ℝ) idT η_ε
      let H := enrichedDirectSumPenalty hS ιW S_ρ ιWb S_η
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
      let g : ℝ → ℝ := fun u ↦ u ^ 2
      let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
      IsCompactOperator ιW ∧ Injective ιW ∧ Disjoint (LinearMap.range ιW.toLinearMap) S_ρ ∧
      IsCompactOperator ιWb ∧ Injective ιWb ∧ Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
      ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
        ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ 2 μ)) ∩
          {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 (univ : Set ℝ)},
        ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp ℝ 2 μ)),
          ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ 2 μ) (tb : Lp ℝ 2 μ),
            smoothedCorruptedRockafellian μ 2 2 (univ : Set ℝ) chenMangasarianKernel 1 2 1
              f₀ g s ρ_ε η_ε H
              ((enrichedRange hS ιW S_ρ : Set (Lp ℝ 2 μ)) ∩
                {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 (univ : Set ℝ)})
              (enrichedRange hS ιWb S_η : Set (Lp ℝ 2 μ)) ((zStar, γStar), (tStar, tbStar)) ≤
            smoothedCorruptedRockafellian μ 2 2 (univ : Set ℝ) chenMangasarianKernel 1 2 1
              f₀ g s ρ_ε η_ε H
              ((enrichedRange hS ιW S_ρ : Set (Lp ℝ 2 μ)) ∩
                {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 (univ : Set ℝ)})
              (enrichedRange hS ιWb S_η : Set (Lp ℝ 2 μ)) ((z, γ), (t, tb))) := by
  let μ : Measure ℝ := unitIccMeas
  have hμ_univ : μ univ = 1 := unitIccMeas_univ
  have hν_eq : μ.restrict (univ : Set ℝ) = unitIccMeas := Measure.restrict_univ
  let ρ_ε : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hξ.1]
    exact hξ.2
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  have hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
  let e₁ := orthoWave1On hν_eq
  let e₂ := orthoWave2On hν_eq
  let ιW := rankOneCLM e₁
  let ιWb := rankOneCLM e₂
  let S_ρ := densitySpanSubmodule μ 2 (univ : Set ℝ) ρ_ε
  let S_η := supportSpanSubmodule μ 2 (univ : Set ℝ) idT ρ_ε
  refine ⟨ρ_ε, idT, ρ_ε, ιW, ιWb, ?_⟩
  have hρ_mem : ρ_ε ∈ probDensityLpSubSet μ 2 (univ : Set ℝ) := by
    refine mem_probDensityLpSubSet_iff.mpr ⟨?_, ae_iff.mpr (by simp), ?_⟩
    · filter_upwards [hρ_ae] with ξ hξ; rw [hξ]; exact zero_le_one
    · rw [Measure.restrict_univ, integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ]
      norm_num
  have hρ_rest_ae : (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε : ℝ → ℝ) =ᵐ[
      μ.restrict (univ : Set ℝ)] fun _ ↦ (1 : ℝ) :=
    (LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε).trans (ae_restrict_of_ae hρ_ae)
  have hid_rest_ae : (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) idT : ℝ → ℝ) =ᵐ[
      μ.restrict (univ : Set ℝ)] id :=
    (LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) idT).trans (ae_restrict_of_ae hid_ae)
  have hιW_comp : IsCompactOperator ιW := isCompactOperator_rankOneCLM e₁
  have hιW_inj : Injective ιW := injective_rankOneCLM (orthoWave1On_ne_zero hν_eq)
  have hdisj_W : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ :=
    disjoint_range_rankOneCLM_of_ortho (orthoWave1On_ne_zero hν_eq) fun _ hv ↦ by
      dsimp only [S_ρ] at hv
      rw [densitySpanSubmodule_def] at hv
      exact inner_orthoWave1On_span_eq_zero hν_eq hρ_rest_ae hv
  have hιWb_comp : IsCompactOperator ιWb := isCompactOperator_rankOneCLM e₂
  have hιWb_inj : Injective ιWb := injective_rankOneCLM (orthoWave2On_ne_zero hν_eq)
  have hdisj_Wb : Disjoint (LinearMap.range ιWb.toLinearMap) S_η :=
    disjoint_range_rankOneCLM_of_ortho (orthoWave2On_ne_zero hν_eq) fun _ hv ↦ by
      dsimp only [S_η] at hv
      rw [supportSpanSubmodule_def] at hv
      exact inner_orthoWave2On_span_pair_eq_zero hν_eq hid_rest_ae (Or.inl hρ_rest_ae) hv
  have hpen := penaltyAssump_pullback_enrichedDirectSumPenalty MeasurableSet.univ
    hιW_inj hdisj_W hιWb_inj hdisj_Wb (S_ρ := S_ρ) (S_η := S_η)
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun z ↦ measurable_id.add_const z
      weak_tendsto := fun hξ hz ↦
        tendsto_toWeakSpace_real_iff.mpr (hξ.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun z ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦ by
        have hlim : Tendsto (fun n ↦ ((u n ^ 2 : ℝ) : EReal)) atTop (𝓝 ((z ^ 2 : ℝ) : EReal)) :=
          (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
            ((tendsto_toWeakSpace_real_iff.mp hu).pow 2)
        exact hlim.liminf_eq.ge
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun u v hv ↦ by
        have hlim : Tendsto (fun n ↦ ((v n ^ 2 : ℝ) : EReal)) atTop (𝓝 ((u ^ 2 : ℝ) : EReal)) :=
          (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
            ((tendsto_toWeakSpace_real_iff.mp hv).pow 2)
        exact hlim.liminf_eq.ge }
  refine ⟨hιW_comp, hιW_inj, hdisj_W, hιWb_comp, hιWb_inj, hdisj_Wb, ?_⟩
  exact exists_minimizer_smoothedCorruptedRockafellian_of_isBounded (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    MeasurableSet.univ (hμ_univ ▸ ENNReal.one_lt_top)
    smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (1 : ℝ) < 2) zero_lt_one
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    hs hfg ⟨0, fun u ↦ sq_nonneg u⟩ hρ_mem ρ_ε
    hιW_comp S_ρ hιWb_comp S_η hpen.nonneg hpen.weakLsc hpen.coercive

end NonVacuityWitness

end Papers.arxiv_2604_00226
