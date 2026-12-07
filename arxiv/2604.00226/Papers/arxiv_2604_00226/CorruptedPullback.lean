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
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.SmoothingStability
import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Direct-Sum Penalties and Abstract Pullback Existence for Corrupted Rockafellians

This module constructs the canonical direct-sum penalty `enrichedDirectSumPenalty` on the enriched
perturbation spaces from Sections 4.1–4.2 of Antil, Bustos, Carney, and Venegas
(`arXiv:2604.00226v2`), proves `PenaltyAssump` for its pullback, shows that compactly embedded
ambient `L^q` norms fail coercivity in infinite dimensions, establishes Bochner and admissibility
lemmas for `smoothedCorruptedRockafellian`, and proves weak lower semicontinuity, coercivity, and
existence of minimizers for `abstractRockafellianPullback`.

## Main declarations

* `Papers.«arxiv-2604.00226».enrichedDirectSumPenalty`, `enrichedDirectSumPenalty_def`,
  `enrichedDirectSumPenalty_nonneg`, `enrichedDirectSumPenalty_embed_apply`,
  `enrichedDirectSumPenalty_zero`, `penaltyAssump_directSumNorm`, `PenaltyAssump.add_prod`,
  `PenaltyAssump.weakLsc_pullback`, `penaltyAssump_pullback_enrichedDirectSumPenalty`,
  `not_isNormCoercive_norm_comp_of_isCompactOperator`.
* `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellian_eq_bochner`,
  `smoothedCorruptedRockafellian_eq_top_of_notMem`,
  `mem_admissible_of_isMinOn_smoothedCorruptedRockafellian`.
* `Papers.«arxiv-2604.00226».ofReal_mul_le_liminf_ofReal`, `isWeakSeqClosed_prod`,
  `isWeakSeqClosed_preimage_clm`, `exists_subseq_ae_tendsto_add_enrichedEmbedCLM`.
* `Papers.«arxiv-2604.00226».abstractIntegralPullback`, `abstractIntegralPullback_def`,
  `abstractRockafellianPullback`, `abstractRockafellianPullback_def`,
  `isWeakSeqLowerSemicontinuousOn_abstractIntegralPullback`,
  `isNormCoerciveOn_abstractRockafellianPullback`, `exists_minimizer_abstractRockafellianPullback`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.10) and Assumption 4.3:
  `Papers.«arxiv-2604.00226».enrichedDirectSumPenalty`,
  `penaltyAssump_pullback_enrichedDirectSumPenalty`, `smoothedCorruptedRockafellian_eq_bochner`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Theorem 4.1:
  `Papers.«arxiv-2604.00226».mem_admissible_of_isMinOn_smoothedCorruptedRockafellian`,
  `isWeakSeqLowerSemicontinuousOn_abstractIntegralPullback`,
  `isNormCoerciveOn_abstractRockafellianPullback`, `exists_minimizer_abstractRockafellianPullback`.

## Source notes

* In `arXiv:2604.00226v2`, Section 4.1 and the proof of Theorem 4.1 deduce coercivity on
  `Z × ℝ × T_ε × 𝐓_ε` from coercivity of `H` in the ambient `L^q × L^{q'}`
  norm, which fails when `W_ε` is infinite-dimensional and compactly embedded
  (`Papers.«arxiv-2604.00226».not_isNormCoercive_norm_comp_of_isCompactOperator`). Requiring weak
  sequential lower semicontinuity and norm coercivity of `H` on the pulled-back direct-sum space
  (inhabited by `Papers.«arxiv-2604.00226».enrichedDirectSumPenalty`) restores the argument.
* In `Papers.«arxiv-2604.00226».isNormCoerciveOn_abstractRockafellianPullback` and
  `exists_minimizer_abstractRockafellianPullback`, an explicit uniform lower bound on `g` is
  included even when `Z_ad` is bounded, because varying the unbounded support perturbation `tb`
  can otherwise drive the objective to `-∞`.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Enriched direct-sum penalty functionals and compact-embedding sharpness -/

section EnrichedDirectSumPenalty

private noncomputable def enrichedSubspacePenalty {Ξ E W : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) (t : Lp E r μ) : ℝ := by
  classical
  exact if ht : t ∈ enrichedRange hS ιW S_sub then
    directSumNorm (mem_enrichedRange_iff.mp ht).choose
  else 0

private lemma enrichedSubspacePenalty_nonneg {Ξ E W : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) (t : Lp E r μ) :
    0 ≤ enrichedSubspacePenalty hS ιW S_sub t := by
  by_cases ht : t ∈ enrichedRange hS ιW S_sub
  · have heq : enrichedSubspacePenalty hS ιW S_sub t =
        directSumNorm (mem_enrichedRange_iff.mp ht).choose := by
      classical simp [enrichedSubspacePenalty, ht]
    exact heq ▸ (norm_nonneg _).trans (norm_le_directSumNorm (mem_enrichedRange_iff.mp ht).choose)
  · have heq : enrichedSubspacePenalty hS ιW S_sub t = 0 := by
      classical simp [enrichedSubspacePenalty, ht]
    exact heq.ge

private lemma enrichedSubspacePenalty_embed_apply {Ξ E W : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))}
    (hιW_inj : Injective ιW) (hdisj : Disjoint (LinearMap.range ιW.toLinearMap) S_sub)
    (w : W × S_sub × Lp E r (μ.restrict S_setᶜ)) :
    enrichedSubspacePenalty hS ιW S_sub (enrichedEmbedCLM hS ιW S_sub w) = directSumNorm w := by
  have ht : enrichedEmbedCLM hS ιW S_sub w ∈ enrichedRange hS ιW S_sub :=
    mem_enrichedRange_iff.mpr ⟨w, rfl⟩
  have heq : enrichedSubspacePenalty hS ιW S_sub (enrichedEmbedCLM hS ιW S_sub w) =
      directSumNorm (mem_enrichedRange_iff.mp ht).choose := by
    classical simp [enrichedSubspacePenalty, ht]
  exact heq.trans (congrArg directSumNorm
    (injective_enrichedEmbedCLM hS hιW_inj hdisj (mem_enrichedRange_iff.mp ht).choose_spec))

section DirectSumDefs

variable {Ξ W Wb : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]
  {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] {S_set : Set Ξ}

/-- Canonical direct-sum norm penalty `‖t‖_{T_ε} + ‖tb‖_{𝐓_ε}` on `Lp ℝ q μ × Lp Ξ q' μ`,
evaluating `directSumNorm w + directSumNorm wb` on the embedded perturbation subspaces and `0`
outside. -/
noncomputable def enrichedDirectSumPenalty (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)) (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set)))
    (ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)) (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set)))
    (p : Lp ℝ q μ × Lp Ξ q' μ) : ℝ :=
  enrichedSubspacePenalty hS ιW S_ρ p.1 + enrichedSubspacePenalty hS ιWb S_η p.2

/-- Definitional characterization of `enrichedDirectSumPenalty` in terms of `enrichedRange`
witnesses. -/
theorem enrichedDirectSumPenalty_def (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)) (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set)))
    (ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)) (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set)))
    (p : Lp ℝ q μ × Lp Ξ q' μ) :
    enrichedDirectSumPenalty hS ιW S_ρ ιWb S_η p =
      (by classical exact if ht : p.1 ∈ enrichedRange hS ιW S_ρ then
        directSumNorm (mem_enrichedRange_iff.mp ht).choose else 0) +
      (by classical exact if htb : p.2 ∈ enrichedRange hS ιWb S_η then
        directSumNorm (mem_enrichedRange_iff.mp htb).choose else 0) := by rfl

/-- `enrichedDirectSumPenalty` is everywhere nonnegative on `Lp ℝ q μ × Lp Ξ q' μ`. -/
theorem enrichedDirectSumPenalty_nonneg (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)) (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set)))
    (ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)) (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set)))
    (p : Lp ℝ q μ × Lp Ξ q' μ) :
    0 ≤ enrichedDirectSumPenalty hS ιW S_ρ ιWb S_η p :=
  add_nonneg (enrichedSubspacePenalty_nonneg hS ιW S_ρ p.1)
    (enrichedSubspacePenalty_nonneg hS ιWb S_η p.2)

/-- Evaluation of `enrichedDirectSumPenalty` on embedded perturbation pairs `(w, wb)`. -/
@[simp, grind =]
theorem enrichedDirectSumPenalty_embed_apply (hS : MeasurableSet S_set)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} {S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))}
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} {S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))}
    (hιW_inj : Injective ιW) (hdisj_W : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ)
    (hιWb_inj : Injective ιWb) (hdisj_Wb : Disjoint (LinearMap.range ιWb.toLinearMap) S_η)
    (w : W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) (wb : Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) :
    enrichedDirectSumPenalty hS ιW S_ρ ιWb S_η
      (enrichedEmbedCLM hS ιW S_ρ w, enrichedEmbedCLM hS ιWb S_η wb) =
      directSumNorm w + directSumNorm wb := by
  simp only [enrichedDirectSumPenalty, enrichedSubspacePenalty_embed_apply hS hιW_inj hdisj_W,
    enrichedSubspacePenalty_embed_apply hS hιWb_inj hdisj_Wb]

/-- Under injectivity and disjointness, `enrichedDirectSumPenalty` vanishes at `(0, 0)`. -/
theorem enrichedDirectSumPenalty_zero (hS : MeasurableSet S_set)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} {S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))}
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} {S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))}
    (hιW_inj : Injective ιW) (hdisj_W : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ)
    (hιWb_inj : Injective ιWb) (hdisj_Wb : Disjoint (LinearMap.range ιWb.toLinearMap) S_η) :
    enrichedDirectSumPenalty hS ιW S_ρ ιWb S_η (0, 0) = 0 := by
  rw [← map_zero (enrichedEmbedCLM hS ιW S_ρ), ← map_zero (enrichedEmbedCLM hS ιWb S_η),
    enrichedDirectSumPenalty_embed_apply hS hιW_inj hdisj_W hιWb_inj hdisj_Wb]
  simp [directSumNorm_def]

end DirectSumDefs

/-- The `ℓ¹` direct-sum norm `directSumNorm` on `W × S_sub × Lp E r (μ.restrict S_setᶜ)` satisfies
`PenaltyAssump`. -/
theorem penaltyAssump_directSumNorm {Ξ E W : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) :
    PenaltyAssump (directSumNorm : (W × S_sub × Lp E r (μ.restrict S_setᶜ)) → ℝ) where
  nonneg p := (norm_nonneg p).trans (norm_le_directSumNorm p)
  map_zero := by simp [directSumNorm_def]
  weakLsc := by
    let f : W × S_sub × Lp E r (μ.restrict S_setᶜ) → ℝ := directSumNorm
    have hconv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h1 := convexOn_univ_norm.2 (mem_univ x.1) (mem_univ y.1) ha hb hab
      have h2 := convexOn_univ_norm.2 (mem_univ x.2.1) (mem_univ y.2.1) ha hb hab
      have h3 := convexOn_univ_norm.2 (mem_univ x.2.2) (mem_univ y.2.2) ha hb hab
      simp only [f, directSumNorm_def, smul_eq_mul] at h1 h2 h3 ⊢
      change ‖a • x.1 + b • y.1‖ + ‖a • x.2.1 + b • y.2.1‖ + ‖a • x.2.2 + b • y.2.2‖ ≤ _; linarith⟩
    have hcont : Continuous f := by
      rw [show f = fun p ↦ ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ from funext directSumNorm_def]
      exact (continuous_fst.norm.add (continuous_fst.comp continuous_snd).norm).add
        (continuous_snd.comp continuous_snd).norm
    exact TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp
      (hconv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hcont.lowerSemicontinuous.lowerSemicontinuousOn univ))
  coercive := TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one le_rfl (β := 0) fun p ↦ by
    simpa using norm_le_directSumNorm p
  tendsto_zero_of_tendsto_zero u hu := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg (u n)) (fun n ↦ norm_le_directSumNorm (u n)) hu)

/-- Coordinatewise addition of two `PenaltyAssump` functionals yields a `PenaltyAssump` functional
on the product space. -/
theorem PenaltyAssump.add_prod {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁] [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {H₁ : X₁ → ℝ} {H₂ : X₂ → ℝ} (h₁ : PenaltyAssump H₁) (h₂ : PenaltyAssump H₂) :
    PenaltyAssump (fun p : X₁ × X₂ ↦ H₁ p.1 + H₂ p.2) where
  nonneg p := add_nonneg (h₁.nonneg p.1) (h₂.nonneg p.2)
  map_zero := by simp [h₁.map_zero, h₂.map_zero]
  weakLsc := by
    have hl₁ : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : X₁ × X₂ ↦ (H₁ p.1 : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hlim ↦
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp h₁.weakLsc
          (tendsto_toWeakSpace_prod_iff.mp hlim).1
    have hl₂ : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : X₁ × X₂ ↦ (H₂ p.2 : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hlim ↦
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp h₂.weakLsc
          (tendsto_toWeakSpace_prod_iff.mp hlim).2
    simpa only [EReal.coe_add] using hl₁.add hl₂
  coercive := TauCeti.isNormCoercive_iff.mpr fun t ↦
    ((TauCeti.isNormCoercive_iff.mp h₁.coercive t).prod
      (TauCeti.isNormCoercive_iff.mp h₂.coercive t)).subset fun p hp ↦
      ⟨EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hp, h₂.nonneg p.2]),
        EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hp, h₁.nonneg p.1])⟩
  tendsto_zero_of_tendsto_zero u hu := by
    simpa only [Prod.mk.eta, Prod.mk_zero_zero] using
      (h₁.tendsto_zero_of_tendsto_zero _ (squeeze_zero (fun n ↦ h₁.nonneg (u n).1)
        (fun n ↦ le_add_of_nonneg_right (h₂.nonneg (u n).2)) hu)).prodMk_nhds
      (h₂.tendsto_zero_of_tendsto_zero _ (squeeze_zero (fun n ↦ h₂.nonneg (u n).2)
        (fun n ↦ le_add_of_nonneg_left (h₁.nonneg (u n).1)) hu))

/-- Pulling back any `PenaltyAssump` functional along a continuous linear map preserves sequential
weak lower semicontinuity. -/
theorem PenaltyAssump.weakLsc_pullback {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Y → ℝ} (hH : PenaltyAssump H) (L : X →L[ℝ] Y) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x : X ↦ (H (L x) : EReal)) :=
  TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hu ↦
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH.weakLsc
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (f.comp L))

/-- Under injectivity and disjointness of `ιW` and `ιWb`, the pullback of
`enrichedDirectSumPenalty` to the enriched direct-sum space satisfies `PenaltyAssump` (for
arbitrary, including infinite-dimensional, normed spaces `W` and `Wb`). -/
theorem penaltyAssump_pullback_enrichedDirectSumPenalty {Ξ W Wb : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} {S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))}
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} {S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))}
    (hιW_inj : Injective ιW) (hdisj_W : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ)
    (hιWb_inj : Injective ιWb) (hdisj_Wb : Disjoint (LinearMap.range ιWb.toLinearMap) S_η) :
    PenaltyAssump (fun w :
        (W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ)) ×
          (Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ)) ↦
      enrichedDirectSumPenalty hS ιW S_ρ ιWb S_η
        (enrichedEmbedCLM hS ιW S_ρ w.1, enrichedEmbedCLM hS ιWb S_η w.2)) := by
  simpa only [enrichedDirectSumPenalty_embed_apply hS hιW_inj hdisj_W hιWb_inj hdisj_Wb] using
    (penaltyAssump_directSumNorm S_ρ).add_prod (penaltyAssump_directSumNorm S_η)

/-- For any infinite-dimensional real Banach space `W` and any compact continuous linear operator
`K : W →L[ℝ] F` into a real seminormed space `F`, the pulled-back norm functional
`w ↦ (‖K w‖ : EReal)` is never norm-coercive on `W`. -/
theorem not_isNormCoercive_norm_comp_of_isCompactOperator {W F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {K : W →L[ℝ] F} (hK : IsCompactOperator K) (hinf : ¬ FiniteDimensional ℝ W) :
    ¬ TauCeti.IsNormCoercive (fun w : W ↦ (‖K w‖ : EReal)) := by
  intro hcoerc
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (TauCeti.isNormCoercive_iff.mp hcoerc 1)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hle_R : ∀ w : W, ‖K w‖ ≤ 1 → ‖w‖ ≤ R := fun w hw ↦
    (hR₀ w (EReal.coe_le_coe_iff.mpr hw)).trans (le_max_left R₀ 1)
  have hbound : ∀ u : W, ‖u‖ ≤ R * ‖K u‖ := fun u ↦ by
    by_cases hKu : ‖K u‖ = 0
    · rw [hKu, mul_zero]; by_contra! hu_pos
      have hcu := hle_R (((R + 1) / ‖u‖) • u)
        (by rw [map_smul, norm_smul, hKu, mul_zero]; exact zero_le_one)
      rw [norm_smul, Real.norm_of_nonneg (div_pos (by linarith) hu_pos).le,
        div_mul_cancel₀ _ hu_pos.ne'] at hcu
      linarith
    · have hKu_pos : 0 < ‖K u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hKu)
      have hv := hle_R ((‖K u‖)⁻¹ • u) (by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKu_pos.le),
          inv_mul_cancel₀ hKu_pos.ne'])
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKu_pos.le)] at hv
      have hmul := mul_le_mul_of_nonneg_right hv hKu_pos.le
      rwa [show ‖K u‖⁻¹ * ‖u‖ * ‖K u‖ = ‖u‖ by field_simp [hKu_pos.ne']] at hmul
  refine hinf (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one
    (isCompact_iff_isSeqCompact.mpr fun x hx ↦ ?_))
  obtain ⟨M, hM_comp, hM_sub⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hM_comp.isSeqCompact (fun n ↦ hM_sub ⟨x n, hx n, rfl⟩)
  have hcauchy : CauchySeq (fun k ↦ x (φ k)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / R) (div_pos hε hR_pos)
    exact ⟨N, fun m hm n hn ↦ by
      calc dist (x (φ m)) (x (φ n)) = ‖x (φ m) - x (φ n)‖ := dist_eq_norm _ _
        _ ≤ R * ‖K (x (φ m) - x (φ n))‖ := hbound _
        _ = R * dist (K (x (φ m))) (K (x (φ n))) := by rw [map_sub, dist_eq_norm]
        _ < R * (ε / R) := mul_lt_mul_of_pos_left (hN m hm n hn) hR_pos
        _ = ε := mul_div_cancel₀ ε hR_pos.ne'⟩
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨w₀, Metric.isClosed_closedBall.mem_of_tendsto hw₀
    (Eventually.of_forall fun k ↦ hx (φ k)), φ, hφ, hw₀⟩

end EnrichedDirectSumPenalty

/-! ### Bochner representation and admissibility for `smoothedCorruptedRockafellian` -/

section SmoothedCorruptedRockafellianProperties

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩

private lemma measurable_of_weakLsc_ereal {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {g : U → ℝ} (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal))) :
    Measurable g :=
  LowerSemicontinuous.measurable fun u y hy ↦ by
    filter_upwards [hg.lowerSemicontinuous u (y : EReal) (EReal.coe_lt_coe_iff.mpr hy)] with v hv
    exact EReal.coe_lt_coe_iff.mp hv

/-- Under `GrowthAssump g s` and Hölder-conjugate exponents `q, q'`, on `D_t ×ˢ D_tb` with
`0 ≤ᵐ[μ] (ρ_ε + t)`, `smoothedCorruptedRockafellian` agrees with its Bochner integral formula. -/
theorem smoothedCorruptedRockafellian_eq_bochner {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [NormedAddCommGroup Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1]
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (κ θ : ℝ) (f₀ : Z → EReal) {g : U → ℝ} {s : Ξ → Z → U}
    (hgrowth : GrowthAssump g s) (hs_meas : ∀ z : Z, Measurable (fun ξ ↦ s ξ z))
    (hg_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (ht : p.2.1 ∈ D_t) (htb : p.2.2 ∈ D_tb) (hnn : 0 ≤ᵐ[μ] (ρ_ε + p.2.1)) :
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p =
      f₀ p.1.1 + (p.1.2 : EReal) +
        (κ : EReal) *
          ((∫ ξ in S_set,
            smoothPosPart ζ δ (g (s ((η_ε + p.2.2) ξ) p.1.1) - p.1.2) *
              ((ρ_ε + p.2.1) ξ) ∂μ : ℝ) : EReal) +
        ((θ * H p.2 : ℝ) : EReal) := by
  rw [smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem ht,
    TauCeti.erealIndicator_of_mem htb, add_zero, add_zero]
  have hInt := integrableOn_smoothPosPart_mul_density hSfin hζ hδ hgrowth p.1.1 p.1.2
    ((measurable_of_weakLsc_ereal hg_lsc).comp (hs_meas p.1.1)) (η_ε + p.2.2) (ρ_ε + p.2.1)
  have hae_nn : 0 ≤ᵐ[μ.restrict S_set] fun ξ ↦
      smoothPosPart ζ δ (g (s ((η_ε + p.2.2) ξ) p.1.1) - p.1.2) * ((ρ_ε + p.2.1) ξ) := by
    filter_upwards [ae_restrict_of_ae hnn] with ξ hξ
    exact mul_nonneg (smoothPosPart_nonneg hζ hδ _) hξ
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hae_nn, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hae_nn)]

/-- Outside `D_t ×ˢ D_tb`, when `0 ≤ κ` and `f₀` is proper, `smoothedCorruptedRockafellian` takes
the value `⊤`. -/
theorem smoothedCorruptedRockafellian_eq_top_of_notMem {Ξ Z U : Type*}
    [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] {μ : Measure Ξ} {q q' : ℝ≥0∞} {S_set : Set Ξ}
    {ζ : ℝ → ℝ} {δ κ θ : ℝ} (hκ : 0 ≤ κ) {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀)
    (g : U → ℝ) (s : Ξ → Z → U) (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ)
    (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ) {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)}
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) (hnot : p.2.1 ∉ D_t ∨ p.2.2 ∉ D_tb) :
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p = ⊤ := by
  rw [smoothedCorruptedRockafellian_def]
  have hf_bot : f₀ p.1.1 ≠ ⊥ := (TauCeti.isProper_iff.mp hf₀).1 p.1.1
  have hI_nn : (0 : EReal) ≤ (κ : EReal) * ((∫⁻ ξ in S_set, ENNReal.ofReal
      (smoothPosPart ζ δ (g (s ((η_ε + p.2.2) ξ) p.1.1) - p.1.2) * ((ρ_ε + p.2.1) ξ)) ∂μ :
        ℝ≥0∞) : EReal) := mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg _)
  have hbase_bot := ereal_add_ne_bot (ereal_add_ne_bot
    (ereal_add_ne_bot hf_bot (EReal.coe_ne_bot p.1.2))
    (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hI_nn))) (EReal.coe_ne_bot (θ * H p.2))
  rcases hnot with ht | htb
  · rw [TauCeti.erealIndicator_of_notMem ht, EReal.add_top_of_ne_bot hbase_bot,
      EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot D_tb p.2.2)]
  · rw [TauCeti.erealIndicator_of_notMem htb,
      EReal.add_top_of_ne_bot
        (ereal_add_ne_bot hbase_bot (TauCeti.erealIndicator_ne_bot D_t p.2.1))]

/-- Whenever `0 ∈ D_t`, `0 ∈ D_tb`, `0 ≤ᵐ[μ] ρ_ε`, `GrowthAssump g s` holds, and `Z_ad` contains a
point `z₀` where `f₀ z₀ ≠ ⊤`, any minimizer of `smoothedCorruptedRockafellian` on
`(Z_ad ×ˢ univ) ×ˢ univ` takes a value `< ⊤` and lies in `(Z_ad ×ˢ univ) ×ˢ (D_t ×ˢ D_tb)`. -/
theorem mem_admissible_of_isMinOn_smoothedCorruptedRockafellian {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [NormedAddCommGroup Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1] {S_set : Set Ξ}
    (hSfin : μ S_set < ⊤) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (θ : ℝ) {Z_ad : Set Z} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hf₀ : TauCeti.IsProper f₀) (hz₀ : ∃ z₀ ∈ Z_ad, f₀ z₀ ≠ ⊤)
    (hgrowth : GrowthAssump g s) (hs_meas : ∀ z : Z, Measurable (fun ξ ↦ s ξ z))
    (hg_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    {ρ_ε : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ_ε) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)}
    (h0t : (0 : Lp ℝ q μ) ∈ D_t) (h0tb : (0 : Lp Ξ q' μ) ∈ D_tb)
    {pStar : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) pStar) :
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb pStar ≠ ⊤ ∧
      pStar.2.1 ∈ D_t ∧ pStar.2.2 ∈ D_tb := by
  obtain ⟨z₀, hz₀_mem, hz₀_top⟩ := hz₀
  have hle := isMinOn_iff.mp hmin ((z₀, 0), (0, 0)) ⟨⟨hz₀_mem, mem_univ 0⟩, mem_univ (0, 0)⟩
  have hval0 := smoothedCorruptedRockafellian_eq_bochner hSfin hζ hδ κ θ f₀ hgrowth hs_meas
    hg_lsc ρ_ε η_ε H (p := ((z₀, 0), (0, 0))) h0t h0tb (by simpa only [add_zero] using hρ_nn)
  lift f₀ z₀ to ℝ using ⟨hz₀_top, (TauCeti.isProper_iff.mp hf₀).1 z₀⟩ with v₀
  rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add] at hval0
  have hpStar_ne_top := (hle.trans_lt (hval0 ▸ EReal.coe_lt_top _)).ne
  refine ⟨hpStar_ne_top, ?_⟩
  by_contra hnot
  exact hpStar_ne_top (smoothedCorruptedRockafellian_eq_top_of_notMem hκ hf₀ g s ρ_ε η_ε H pStar
    (not_and_or.mp hnot))

end SmoothedCorruptedRockafellianProperties

/-! ### Weak-sequential closedness, `liminf` product, and subsequence extraction helpers -/

section PullbackHelpers

private lemma coe_ennreal_liminf_eq (a : ℕ → ℝ≥0∞) :
    ((liminf a atTop : ℝ≥0∞) : EReal) = liminf (fun n ↦ (a n : EReal)) atTop :=
  Monotone.map_liminf_of_continuousAt (F := atTop)
    (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) a
    continuous_coe_ennreal_ereal.continuousAt (by isBoundedDefault) (by isBoundedDefault)

/-- Lower semicontinuity of `ENNReal.ofReal (u n * v n)` when `a ≤ liminf u n` and `v n → b`
with nonnegative terms. -/
theorem ofReal_mul_le_liminf_ofReal {a b : ℝ} {u v : ℕ → ℝ}
    (ha : 0 ≤ a) (hu : ∀ n, 0 ≤ u n) (hb : 0 ≤ b) (hv : ∀ n, 0 ≤ v n)
    (halim : (a : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop)
    (hvlim : Tendsto v atTop (𝓝 b)) :
    ENNReal.ofReal (a * b) ≤ liminf (fun n ↦ ENNReal.ofReal (u n * v n)) atTop := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_ennreal_liminf_eq,
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg ha hb)]
  have heq : (fun n ↦ (ENNReal.ofReal (u n * v n) : EReal)) =
      fun n ↦ ((u n * v n : ℝ) : EReal) :=
    funext fun n ↦ by rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (hu n) (hv n))]
  rw [heq, le_liminf_iff]
  intro y hy
  induction y with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hy
    rcases lt_or_ge r 0 with hr | hr
    · exact Eventually.of_forall fun n ↦
        EReal.coe_lt_coe_iff.mpr (hr.trans_le (mul_nonneg (hu n) (hv n)))
    · have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ by
        rw [← h, mul_zero] at hy; exact not_lt_of_ge hr hy
      obtain ⟨c, hrc_lt_ca⟩ := exists_between ((div_lt_iff₀ hb_pos).mpr hy)
      have hc_pos : 0 < c := (div_nonneg hr hb_pos.le).trans_lt hrc_lt_ca.1
      obtain ⟨d, hrd_lt_db⟩ := exists_between
        ((div_lt_iff₀ hc_pos).mpr (mul_comm c b ▸ (div_lt_iff₀ hb_pos).mp hrc_lt_ca.1))
      have hu_ev : ∀ᶠ n in atTop, c < u n :=
        (eventually_lt_of_lt_liminf
          ((EReal.coe_lt_coe_iff.mpr hrc_lt_ca.2).trans_le halim)).mono fun _ hn ↦
          EReal.coe_lt_coe_iff.mp hn
      filter_upwards [hu_ev, hvlim.eventually (Ioi_mem_nhds hrd_lt_db.2)] with n hun hvn
      exact EReal.coe_lt_coe_iff.mpr
        ((mul_comm d c ▸ (div_lt_iff₀ hc_pos).mp hrd_lt_db.1).trans
          (mul_lt_mul hun hvn.le ((div_nonneg hr hc_pos.le).trans_lt hrd_lt_db.1) (hu n)))

/-- The Cartesian product of two weakly sequentially closed sets is weakly sequentially closed. -/
theorem isWeakSeqClosed_prod {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set X} {B : Set Y} (hA : TauCeti.IsWeakSeqClosed A) (hB : TauCeti.IsWeakSeqClosed B) :
    TauCeti.IsWeakSeqClosed (A ×ˢ B) :=
  TauCeti.isWeakSeqClosed_iff.mpr fun _ _ hu hlim ↦
    ⟨TauCeti.isWeakSeqClosed_iff.mp hA (fun n ↦ (hu n).1) (tendsto_toWeakSpace_prod_iff.mp hlim).1,
      TauCeti.isWeakSeqClosed_iff.mp hB (fun n ↦ (hu n).2)
        (tendsto_toWeakSpace_prod_iff.mp hlim).2⟩

/-- The preimage of a weakly sequentially closed set under a continuous linear map is weakly
sequentially closed. -/
theorem isWeakSeqClosed_preimage_clm {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {S : Set Y} (hS : TauCeti.IsWeakSeqClosed S) :
    TauCeti.IsWeakSeqClosed (L ⁻¹' S) :=
  TauCeti.isWeakSeqClosed_iff.mpr fun _ _ hu hlim ↦
    TauCeti.isWeakSeqClosed_iff.mp hS hu
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (f.comp L))

/-- Given a weakly convergent sequence `u` in `W × S_sub × Lp E r (μ.restrict S_setᶜ)` and a fixed
reference element `f₀ : Lp E r μ`, there exists a subsequence along which
`f₀ + enrichedEmbedCLM hS ιW S_sub (u (φ k))` converges `μ.restrict S_set`-almost everywhere. -/
theorem exists_subseq_ae_tendsto_add_enrichedEmbedCLM {Ξ E W : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) [FiniteDimensional ℝ S_sub]
    (f₀ : Lp E r μ) {u : ℕ → W × S_sub × Lp E r (μ.restrict S_setᶜ)}
    {x : W × S_sub × Lp E r (μ.restrict S_setᶜ)}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
      Tendsto (fun k ↦ (f₀ + enrichedEmbedCLM hS ιW S_sub (u (φ k))) ξ) atTop
        (𝓝 ((f₀ + enrichedEmbedCLM hS ιW S_sub x) ξ)) := by
  have hadd_ae (w : W × S_sub × Lp E r (μ.restrict S_setᶜ)) :
      ((f₀ + enrichedEmbedCLM hS ιW S_sub w : Lp E r μ) : Ξ → E) =ᵐ[μ.restrict S_set]
        fun ξ ↦ f₀ ξ + enrichedRestrictCLM ιW S_sub w ξ := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f₀ (enrichedEmbedCLM hS ιW S_sub w)),
      enrichedEmbedCLM_restrict_ae hS ιW S_sub w.1 w.2.1 w.2.2] with ξ hadd hrest
    rw [hadd, Pi.add_apply, hrest, enrichedRestrictCLM_def]
  obtain ⟨φ, hφ, hae_w⟩ := exists_subseq_ae_tendsto_restrict_of_tendsto_toWeakSpace hιW S_sub hlim
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hae_w, ae_all_iff.mpr fun k ↦ hadd_ae (u (φ k)), hadd_ae x] with ξ hw_ξ hk hx
  rw [hx]
  exact (tendsto_const_nhds.add hw_ξ).congr fun k ↦ (hk k).symm

private lemma exists_lower_bound_on_of_iInf_ne_bot {Z : Type*} {Z_ad : Set Z} {f₀ : Z → EReal}
    (hne : (⨅ z ∈ Z_ad, f₀ z) ≠ ⊥) : ∃ m₀ : ℝ, ∀ z ∈ Z_ad, (m₀ : EReal) ≤ f₀ z := by
  set m : EReal := ⨅ z ∈ Z_ad, f₀ z
  induction hm : m with
  | bot => exact False.elim (hne hm)
  | top => exact ⟨0, fun z hz ↦ le_top.trans (hm ▸ biInf_le f₀ hz)⟩
  | coe r => exact ⟨r, fun z hz ↦ hm ▸ biInf_le f₀ hz⟩

private lemma coe_ennreal_eq_coe_toReal {I : ℝ≥0∞} (hI : I ≠ ⊤) :
    (I : EReal) = (I.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hI, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]

end PullbackHelpers

/-! ### Abstract pullback Rockafellian and variational existence -/

section AbstractPullback

variable {Ξ Z U P₁ P₂ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [MeasurableSpace Ξ]
  [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]

/-- Pullback of the Lebesgue integral term in `smoothedCorruptedRockafellian` along continuous
linear embeddings `emb₁ : P₁ →L[ℝ] Lp ℝ q μ` and `emb₂ : P₂ →L[ℝ] Lp Ξ q' μ`. -/
noncomputable def abstractIntegralPullback
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U) (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) (p : (Z × ℝ) × (P₁ × P₂)) : EReal :=
  ((∫⁻ ξ in S_set, ENNReal.ofReal
    (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) - p.1.2) *
      ((ρ_ε + emb₁ p.2.1) ξ)) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional formula for `abstractIntegralPullback`. -/
theorem abstractIntegralPullback_def
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U) (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) (p : (Z × ℝ) × (P₁ × P₂)) :
    abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ p =
      ((∫⁻ ξ in S_set, ENNReal.ofReal
        (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) - p.1.2) *
          ((ρ_ε + emb₁ p.2.1) ξ)) ∂μ : ℝ≥0∞) : EReal) := by rfl

/-- Pullback of `smoothedCorruptedRockafellian` along continuous linear embeddings
`emb₁ : P₁ →L[ℝ] Lp ℝ q μ` and `emb₂ : P₂ →L[ℝ] Lp Ξ q' μ`, excluding indicator terms. -/
noncomputable def abstractRockafellianPullback
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) (p : (Z × ℝ) × (P₁ × P₂)) : EReal :=
  f₀ p.1.1 + (p.1.2 : EReal) +
    (κ : EReal) * abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ p +
    ((θ * H (emb₁ p.2.1, emb₂ p.2.2) : ℝ) : EReal)

/-- Definitional formula for `abstractRockafellianPullback`. -/
theorem abstractRockafellianPullback_def
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) (p : (Z × ℝ) × (P₁ × P₂)) :
    abstractRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε η_ε H emb₁ emb₂ p =
      f₀ p.1.1 + (p.1.2 : EReal) +
        (κ : EReal) * abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ p +
        ((θ * H (emb₁ p.2.1, emb₂ p.2.2) : ℝ) : EReal) := by rfl

/-- Sequential weak lower semicontinuity of `abstractIntegralPullback` on the admissible domain
under almost-everywhere subsequence extraction hypotheses `hsub₁`, `hsub₂` on `S_set`. -/
theorem isWeakSeqLowerSemicontinuousOn_abstractIntegralPullback
    [BorelSpace Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (S_set : Set Ξ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    (Z_ad : Set Z) {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ)
    (hsub₁ : ∀ {v : ℕ → P₁} {x : P₁},
      Tendsto (fun n ↦ toWeakSpace ℝ P₁ (v n)) atTop (𝓝 (toWeakSpace ℝ P₁ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (ρ_ε + emb₁ (v (φ k))) ξ) atTop (𝓝 ((ρ_ε + emb₁ x) ξ)))
    (hsub₂ : ∀ {v : ℕ → P₂} {x : P₂},
      Tendsto (fun n ↦ toWeakSpace ℝ P₂ (v n)) atTop (𝓝 (toWeakSpace ℝ P₂ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (η_ε + emb₂ (v (φ k))) ξ) atTop (𝓝 ((η_ε + emb₂ x) ξ))) :
    TauCeti.IsWeakSeqLowerSemicontinuousOn
      (abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂)
      ((Z_ad ×ˢ univ) ×ˢ ({w | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set} ×ˢ univ)) := by
  have hg_meas : Measurable g := measurable_of_weakLsc_ereal hg
  have hsm_meas : Measurable (smoothPosPart ζ δ) :=
    (lipschitzWith_one_smoothPosPart hζ hδ).continuous.measurable
  rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
  intro p hp u hu hlim
  set F := abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂
  set L : EReal := liminf (fun n ↦ F (u n)) atTop
  by_cases hL_top : L = ⊤
  · rw [hL_top]; exact le_top
  have hL_nn : 0 ≤ L :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ EReal.coe_ennreal_nonneg _)
  lift L to ℝ using ⟨hL_top, ne_of_gt ((EReal.bot_lt_coe 0).trans_le hL_nn)⟩ with r hr
  have hfreq : ∀ m : ℕ, ∃ᶠ n in atTop, F (u n) < ((r + 1 / ((m : ℝ) + 1) : ℝ) : EReal) :=
    fun m ↦ frequently_lt_of_liminf_lt (by isBoundedDefault)
      (hr.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r (by positivity))))
  obtain ⟨σ, hσ, hσ_lt⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨hzγ_lim, hwwb_lim⟩ := tendsto_toWeakSpace_prod_iff.mp hlim
  obtain ⟨hz_lim, hγ_weak⟩ := tendsto_toWeakSpace_prod_iff.mp hzγ_lim
  have hγ_lim : Tendsto (fun n ↦ (u n).1.2) atTop (𝓝 p.1.2) :=
    tendsto_toWeakSpace_real_iff.mp hγ_weak
  obtain ⟨hw_lim, hwb_lim⟩ := tendsto_toWeakSpace_prod_iff.mp hwwb_lim
  obtain ⟨φ₁, hφ₁, hae_ρ⟩ := hsub₁ (hw_lim.comp hσ.tendsto_atTop)
  obtain ⟨φ₂, hφ₂, hae_η⟩ := hsub₂ ((hwb_lim.comp hσ.tendsto_atTop).comp hφ₁.tendsto_atTop)
  let τ : ℕ → ℕ := fun k ↦ σ (φ₁ (φ₂ k))
  have hτ : StrictMono τ := hσ.comp (hφ₁.comp hφ₂)
  have hae_nn_seq : ∀ᵐ ξ ∂(μ.restrict S_set), ∀ k : ℕ, 0 ≤ (ρ_ε + emb₁ (u (τ k)).2.1) ξ :=
    ae_all_iff.mpr fun k ↦ ae_restrict_of_ae (mem_probDensityLpSubSet_iff.mp (hu (τ k)).2.1).1
  have hae_pointwise : ∀ᵐ ξ ∂(μ.restrict S_set),
      ENNReal.ofReal (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) - p.1.2) *
          ((ρ_ε + emb₁ p.2.1) ξ)) ≤
      liminf (fun k ↦ ENNReal.ofReal
        (smoothPosPart ζ δ (g (s ((η_ε + emb₂ (u (τ k)).2.2) ξ) (u (τ k)).1.1) - (u (τ k)).1.2) *
          ((ρ_ε + emb₁ (u (τ k)).2.1) ξ))) atTop := by
    filter_upwards [hae_ρ, hae_η, hae_nn_seq,
      ae_restrict_of_ae (mem_probDensityLpSubSet_iff.mp hp.2.1).1] with ξ hρ_ξ hη_ξ hnn_k hnn_0
    have hg_lim := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hg
      (hs.weak_tendsto hη_ξ (hz_lim.comp hτ.tendsto_atTop))
    have hneg_γ : liminf (fun k ↦ (-(u (τ k)).1.2 : EReal)) atTop = (-p.1.2 : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-p.1.2)).comp
        (hγ_lim.comp hτ.tendsto_atTop).neg).liminf_eq
    have hsub_lim : ((g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) - p.1.2 : ℝ) : EReal) ≤
        liminf (fun k ↦
          ((g (s ((η_ε + emb₂ (u (τ k)).2.2) ξ) (u (τ k)).1.1) - (u (τ k)).1.2 : ℝ) : EReal))
          atTop := by
      have hadd : (g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) : EReal) + (-p.1.2 : EReal) ≤
          liminf (fun k ↦ (g (s ((η_ε + emb₂ (u (τ k)).2.2) ξ) (u (τ k)).1.1) : EReal) +
            (-(u (τ k)).1.2 : EReal)) atTop :=
        (add_le_add hg_lim hneg_γ.ge).trans EReal.le_liminf_add
      simpa only [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hadd
    exact ofReal_mul_le_liminf_ofReal (smoothPosPart_nonneg hζ hδ _)
      (fun _ ↦ smoothPosPart_nonneg hζ hδ _) hnn_0 hnn_k
      (smoothPosPart_le_liminf_of_le_liminf hζ hδ hsub_lim) (hρ_ξ.comp hφ₂.tendsto_atTop)
  have hmeas_k : ∀ k : ℕ, Measurable (fun ξ ↦ ENNReal.ofReal
      (smoothPosPart ζ δ (g (s ((η_ε + emb₂ (u (τ k)).2.2) ξ) (u (τ k)).1.1) - (u (τ k)).1.2) *
        ((ρ_ε + emb₁ (u (τ k)).2.1) ξ))) := fun k ↦ ENNReal.measurable_ofReal.comp
    ((hsm_meas.comp (((hg_meas.comp (hs.measurable_fst _)).comp
      (Lp.stronglyMeasurable _).measurable).sub measurable_const)).mul
      (Lp.stronglyMeasurable _).measurable)
  have hfatou : F p ≤ liminf (fun k ↦ F (u (τ k))) atTop := by
    dsimp only [F, abstractIntegralPullback]
    rw [← coe_ennreal_liminf_eq]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      ((lintegral_mono_ae hae_pointwise).trans (lintegral_liminf_le hmeas_k))
  have hupper_tendsto :
      Tendsto (fun k ↦ ((r + 1 / (((φ₁ (φ₂ k) : ℕ) : ℝ) + 1) : ℝ) : EReal)) atTop
        (𝓝 (r : EReal)) :=
    (continuous_coe_real_ereal.tendsto r).comp (by
      have h := (tendsto_const_nhds (x := r)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ₁.comp hφ₂).tendsto_atTop)
      rwa [add_zero] at h)
  exact hfatou.trans ((liminf_le_liminf
    (Eventually.of_forall fun k ↦ (hσ_lt (φ₁ (φ₂ k))).le)).trans_eq hupper_tendsto.liminf_eq)

/-- Norm coercivity of `abstractRockafellianPullback` on the admissible domain when `Z_ad` is
bounded or `f₀` is norm-coercive on `Z_ad`, `g` is bounded below, `δ > 0`, `1 < κ`, `0 < θ`, and
`H` is nonnegative and norm-coercive on `P₁ × P₂`. -/
theorem isNormCoerciveOn_abstractRockafellianPullback
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] {S_set : Set Ξ}
    (hSfin : μ S_set < ⊤) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} (s : Ξ → Z → U)
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : P₁ × P₂, 0 ≤ H (emb₁ w.1, emb₂ w.2))
    (hH_coerc : TauCeti.IsNormCoercive (fun w : P₁ × P₂ ↦ (H (emb₁ w.1, emb₂ w.2) : EReal))) :
    TauCeti.IsNormCoerciveOn
      (abstractRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε η_ε H emb₁ emb₂)
      ((Z_ad ×ˢ univ) ×ˢ ({w | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set} ×ˢ univ)) := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨c, hc⟩ := hg_bdd
  set C_δ : ℝ := δ * smoothingLowerConst ζ
  have hsm_lb : ∀ x : ℝ, x - C_δ ≤ smoothPosPart ζ δ x := fun x ↦ by
    have hlo := (smoothPosPart_sub_posPart_bounds hζ hδ x).1; linarith [le_max_right (0 : ℝ) x]
  have hf₀_ne_bot := TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn hZ hZad_ne
    (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
    (hf₀_lsc.isWeakSeqLowerSemicontinuousOn Z_ad) hZ_coerc
    fun z _ ↦ (TauCeti.isProper_iff.mp hf₀_proper).1 z
  obtain ⟨m₀, hm₀⟩ := exists_lower_bound_on_of_iInf_ne_bot hf₀_ne_bot
  rw [TauCeti.isNormCoerciveOn_iff]; intro t
  set r₀ : ℝ := min 0 (κ * (c - C_δ))
  have hZ_sub_bdd : IsBounded {z ∈ Z_ad | f₀ z ≤ ((t - r₀ : ℝ) : EReal)} := by
    rcases hZ_coerc with hB | hC
    · exact hB.subset fun _ hz ↦ hz.1
    · exact TauCeti.isNormCoerciveOn_iff.mp hC (t - r₀)
  set M_γ : ℝ := max (|t - m₀|) (|(t - m₀ - κ * (c - C_δ)) / (κ - 1)|)
  have hW_bdd := TauCeti.isNormCoercive_iff.mp hH_coerc ((t - m₀ - r₀) / θ)
  refine ((hZ_sub_bdd.prod (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M_γ))).prod
    hW_bdd).subset fun p ⟨hpC, hp_le⟩ ↦ ?_
  set I : ℝ≥0∞ := ∫⁻ ξ in S_set, ENNReal.ofReal
    (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) - p.1.2) * ((ρ_ε + emb₁ p.2.1) ξ)) ∂μ
  set Hval : ℝ := H (emb₁ p.2.1, emb₂ p.2.2)
  have hHval_nn : 0 ≤ Hval := hH_nn p.2
  have hbound : f₀ p.1.1 + (p.1.2 : EReal) + (κ : EReal) * (I : EReal) +
      ((θ * Hval : ℝ) : EReal) ≤ (t : EReal) := hp_le
  have hf_ne_bot : f₀ p.1.1 ≠ ⊥ := (TauCeti.isProper_iff.mp hf₀_proper).1 p.1.1
  have hI_ne_top : I ≠ ⊤ := fun hItop ↦ by
    rw [hItop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hκ_pos,
      EReal.add_top_of_ne_bot (ereal_add_ne_bot hf_ne_bot (EReal.coe_ne_bot p.1.2)),
      EReal.top_add_coe] at hbound
    exact not_le_of_gt (EReal.coe_lt_top t) hbound
  have hf_ne_top : f₀ p.1.1 ≠ ⊤ := fun hftop ↦ by
    rw [hftop, coe_ennreal_eq_coe_toReal hI_ne_top, ← EReal.coe_mul,
      EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe] at hbound
    exact not_le_of_gt (EReal.coe_lt_top t) hbound
  lift f₀ p.1.1 to ℝ using ⟨hf_ne_top, hf_ne_bot⟩ with fz hfz
  rw [coe_ennreal_eq_coe_toReal hI_ne_top, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hbound
  have hm₀_fz : m₀ ≤ fz := EReal.coe_le_coe_iff.mp (hfz ▸ hm₀ p.1.1 hpC.1.1)
  obtain ⟨hρt_nn, -, hρt_int1⟩ := mem_probDensityLpSubSet_iff.mp hpC.2.1
  have hρt_lintegral : ∫⁻ ξ in S_set, ENNReal.ofReal ((ρ_ε + emb₁ p.2.1) ξ) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp _).restrict S_set).integrable (Fact.out : 1 ≤ q)) (ae_restrict_of_ae hρt_nn),
      hρt_int1, ENNReal.ofReal_one]
  have hI_ge_ofReal : ENNReal.ofReal (c - C_δ - p.1.2) ≤ I := by
    rcases le_or_gt (c - C_δ - p.1.2) 0 with hnp | hpos
    · rw [ENNReal.ofReal_of_nonpos hnp]; exact bot_le
    · rw [← mul_one (ENNReal.ofReal (c - C_δ - p.1.2)), ← hρt_lintegral,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hρt_nn] with ξ hξ_nn
      rw [← ENNReal.ofReal_mul hpos.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hξ_nn)
      linarith [hsm_lb (g (s ((η_ε + emb₂ p.2.2) ξ) p.1.1) - p.1.2),
        hc (s ((η_ε + emb₂ p.2.2) ξ) p.1.1)]
  have hI_toReal_ge : c - C_δ - p.1.2 ≤ I.toReal := by
    have h1 := ENNReal.toReal_mono hI_ne_top hI_ge_ofReal
    rcases le_or_gt 0 (c - C_δ - p.1.2) with hnn | hneg
    · rwa [ENNReal.toReal_ofReal hnn] at h1
    · exact hneg.le.trans ENNReal.toReal_nonneg
  have hI_toReal_nn : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  have hr₀_le : r₀ ≤ p.1.2 + κ * I.toReal := by
    rcases le_or_gt 0 p.1.2 with hnn | hneg
    · exact (min_le_left 0 _).trans (by nlinarith)
    · exact (min_le_right 0 _).trans (by nlinarith)
  have hγ_hi : p.1.2 ≤ t - m₀ := by nlinarith
  have hγ_lo : -((t - m₀ - κ * (c - C_δ)) / (κ - 1)) ≤ p.1.2 := by
    have hdiv : -p.1.2 ≤ (t - m₀ - κ * (c - C_δ)) / (κ - 1) :=
      (le_div_iff₀ (sub_pos.mpr hκ)).mpr (by nlinarith)
    linarith
  refine ⟨⟨⟨hpC.1.1, ?_⟩, ?_⟩, ?_⟩
  · rw [← hfz]; exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hγ_hi.trans (le_abs_self _)).trans (le_max_left _ _)⟩
    linarith [neg_le_neg (le_abs_self ((t - m₀ - κ * (c - C_δ)) / (κ - 1))),
      le_max_right (|t - m₀|) (|(t - m₀ - κ * (c - C_δ)) / (κ - 1)|)]
  · exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hθ).mpr (by nlinarith))

/-- Existence of a minimizer for `abstractRockafellianPullback` on the admissible domain in
reflexive spaces `Z`, `P₁`, `P₂` under subsequence extraction `hsub₁`, `hsub₂` and pulled-back
weak lower semicontinuity and coercivity of `H`. -/
theorem exists_minimizer_abstractRockafellianPullback
    [BorelSpace Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] {S_set : Set Ξ}
    (hSfin : μ S_set < ⊤) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hP₁ : Surjective (NormedSpace.inclusionInDoubleDual ℝ P₁))
    (hP₂ : Surjective (NormedSpace.inclusionInDoubleDual ℝ P₂))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u) {ρ_ε : Lp ℝ q μ}
    (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ)
    (hsub₁ : ∀ {v : ℕ → P₁} {x : P₁},
      Tendsto (fun n ↦ toWeakSpace ℝ P₁ (v n)) atTop (𝓝 (toWeakSpace ℝ P₁ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (ρ_ε + emb₁ (v (φ k))) ξ) atTop (𝓝 ((ρ_ε + emb₁ x) ξ)))
    (hsub₂ : ∀ {v : ℕ → P₂} {x : P₂},
      Tendsto (fun n ↦ toWeakSpace ℝ P₂ (v n)) atTop (𝓝 (toWeakSpace ℝ P₂ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (η_ε + emb₂ (v (φ k))) ξ) atTop (𝓝 ((η_ε + emb₂ x) ξ)))
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH_nn : ∀ w : P₁ × P₂, 0 ≤ H (emb₁ w.1, emb₂ w.2))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun w : P₁ × P₂ ↦ (H (emb₁ w.1, emb₂ w.2) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w : P₁ × P₂ ↦ (H (emb₁ w.1, emb₂ w.2) : EReal))) :
    ∃ qStar ∈ (Z_ad ×ˢ (univ : Set ℝ)) ×ˢ
        ({w : P₁ | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set} ×ˢ (univ : Set P₂)),
      IsMinOn (abstractRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε η_ε H emb₁ emb₂)
        ((Z_ad ×ˢ (univ : Set ℝ)) ×ˢ
          ({w : P₁ | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set} ×ˢ (univ : Set P₂)))
        qStar := by
  have hTotal := surjective_inclusionInDoubleDual_prod
    (surjective_inclusionInDoubleDual_prod hZ
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ)))
    (surjective_inclusionInDoubleDual_prod hP₁ hP₂)
  set D_W : Set P₁ := {w | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set}
  set C := (Z_ad ×ˢ (univ : Set ℝ)) ×ˢ (D_W ×ˢ (univ : Set P₂))
  have h0_DW : (0 : P₁) ∈ D_W := by
    change ρ_ε + emb₁ 0 ∈ probDensityLpSubSet μ q S_set; simpa only [map_zero, add_zero] using hρ
  have hC_ne : C.Nonempty :=
    (hZad_ne.prod univ_nonempty).prod (Set.Nonempty.prod ⟨(0 : P₁), h0_DW⟩ univ_nonempty)
  have hC_closed : TauCeti.IsWeakSeqClosed C := isWeakSeqClosed_prod
    (isWeakSeqClosed_prod (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
      TauCeti.isWeakSeqClosed_univ)
    (isWeakSeqClosed_prod (isWeakSeqClosed_preimage_clm emb₁
      (isWeakSeqClosed_preimage_add_left_probDensityLpSubSet hSfin ρ_ε))
      TauCeti.isWeakSeqClosed_univ)
  have hκ_nn : 0 ≤ κ := zero_le_one.trans hκ.le
  have hΨ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn
      (abstractRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε η_ε H emb₁ emb₂) C := by
    have hf₀_p : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : (Z × ℝ) × (P₁ × P₂) ↦ f₀ p.1.1) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hl ↦
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_f₀
          (tendsto_toWeakSpace_prod_iff.mp (tendsto_toWeakSpace_prod_iff.mp hl).1).1
    have hγ_p : TauCeti.IsWeakSeqLowerSemicontinuous
        (fun p : (Z × ℝ) × (P₁ × P₂) ↦ (p.1.2 : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun q _ hl ↦ (((continuous_coe_real_ereal.tendsto
        q.1.2).comp (tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp
          (tendsto_toWeakSpace_prod_iff.mp hl).1).2)).liminf_eq).ge
    have hH_p : TauCeti.IsWeakSeqLowerSemicontinuous
        (fun p : (Z × ℝ) × (P₁ × P₂) ↦ ((θ * H (emb₁ p.2.1, emb₂ p.2.2) : ℝ) : EReal)) := by
      have hsub : TauCeti.IsWeakSeqLowerSemicontinuous
          (fun p : (Z × ℝ) × (P₁ × P₂) ↦ (H (emb₁ p.2.1, emb₂ p.2.2) : EReal)) :=
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hl ↦
          TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_lsc (tendsto_toWeakSpace_prod_iff.mp hl).2
      simpa only [EReal.coe_mul] using hsub.const_mul hθ.le
    have hI_on := isWeakSeqLowerSemicontinuousOn_abstractIntegralPullback S_set hζ hδ Z_ad hs
      hfg.weakLsc_g ρ_ε η_ε emb₁ emb₂ hsub₁ hsub₂
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]; intro q hqC u huC hl
    have hI_mul : (κ : EReal) * abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ q ≤
        liminf (fun n ↦ (κ : EReal) *
          abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ (u n)) atTop := by
      rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hκ_nn)
        (EReal.coe_ne_top κ)]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp hI_on hqC huC hl)
        (EReal.coe_nonneg.mpr hκ_nn)
    have h123 : f₀ q.1.1 + (q.1.2 : EReal) +
          (κ : EReal) * abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ q ≤
        liminf (fun n ↦ f₀ (u n).1.1 + ((u n).1.2 : EReal) +
          (κ : EReal) * abstractIntegralPullback S_set ζ δ g s ρ_ε η_ε emb₁ emb₂ (u n)) atTop := by
      have h := (add_le_add (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp (hf₀_p.add hγ_p) hl)
        hI_mul).trans EReal.le_liminf_add
      rwa [Pi.add_def] at h
    have hfull := (add_le_add h123 (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_p hl)).trans
      EReal.le_liminf_add
    rw [Pi.add_def] at hfull
    simpa only [abstractRockafellianPullback_def] using hfull
  obtain ⟨qStar, hqStarC, hmin_Ψ, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hTotal hC_ne hC_closed hΨ_lsc
      (Or.inr (isNormCoerciveOn_abstractRockafellianPullback hSfin hζ hδ hκ hθ hZ hZad_ne
        hZad_closed hZad_conv s hfg.proper_f₀ hfg.weakLsc_f₀ hZ_coerc hg_bdd ρ_ε η_ε emb₁ emb₂
        hH_nn hH_coerc))
  exact ⟨qStar, hqStarC, hmin_Ψ⟩

end AbstractPullback

end Papers.arxiv_2604_00226
