module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_29036.ContinuousDisintegrationMap

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Proper-Metric Lipschitz Path Spaces and Discontinuity of `δ'` on `𝒴_μ`

Formalization of proper-metric-space and Euclidean `L`-Lipschitz admissible path spaces
(`markov_measure_v4.tex`, Section 1.3.1, lines 346–348) and a planar incompressible shear-flow
counterexample showing that `continuousDisintegrationMap` (`δ' : 𝒴_μ → C_c(ℝ; 𝒳_μ)`) in
Section 6.5 (`\label{lem_d'}`, lines 2092–2103) of Jules Pitcho, *On the existence of Markovian
measures on continuous paths* (`arXiv:2605.29036v2`), is neither uniformly continuous nor
continuous on all of `𝒴_μ`, proved under standard Lean axioms.

## Main declarations

- **Proper-metric & Euclidean Lipschitz path spaces**: `lipschitzPathSpaceMetric`,
  `lipschitzPathSpaceMetric_def`, `mem_lipschitzPathSpaceMetric_iff`,
  `isGluingClosed_lipschitzPathSpaceMetric`, `euclideanLipschitzPathSpace`,
  `euclideanLipschitzPathSpace_def`, `mem_euclideanLipschitzPathSpace_iff`,
  `isGluingClosed_euclideanLipschitzPathSpace`.
- **Planar shear-flow counterexample**: `shearPath`, `shearMeasureSeq`,
  `hasContinuousDisintegration_shearMeasureSeq`, `shearLimitMeasure`,
  `hasContinuousDisintegration_shearLimitMeasure`,
  `exists_tendsto_not_tendsto_continuousDisintegrationMap`,
  `not_continuous_continuousDisintegrationMap_lipschitz_prod`,
  `not_uniformContinuous_continuousDisintegrationMap_lipschitz_prod`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Section 1.3.1 (lines 346–348) and Section 6.5, Lemma `\label{lem_d'}` (lines 2092–2103).

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, Lemma `\label{lem_d'}`, lines 2092–2103),
  `δ' : 𝒴_μ → C_c(ℝ; 𝒳_μ)` is claimed to be uniformly continuous by writing `δ' = δ ∘ ι` for
  `ι : 𝒴_μ ↪ ℳ_μ(Γ)`. On `Y = ℝ × ℝ` with `μ = volume` and
  `Γ = lipschitzPathSpaceMetric (ℝ × ℝ) 1`, pushing `volume` forward along the oscillating
  unit-Lipschitz shear paths `s ↦ (x₁ + sin(2π(n + 1)x₂) s, x₂)` produces a sequence in `𝒴_μ`
  converging vaguely to the phase-averaged shear measure while its continuous disintegrations at
  `t = 0` stay pinned to `δ_{const (0, 0)}` along `x₂ = 0`, refuting continuity in `C_c(ℝ; 𝒳_μ)`
  (`not_continuous_continuousDisintegrationMap_lipschitz_prod`,
  `not_uniformContinuous_continuousDisintegrationMap_lipschitz_prod`). Uniform continuity holds on
  compact-valued families (`uniformContinuousOn_continuousDisintegrationMap_of_compact_valued`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Proper-Metric-Space and Euclidean `L`-Lipschitz Admissible Path Spaces -/

section ProperLipschitzPathSpace

/-- The admissible path space of `L`-Lipschitz continuous paths `ℝ → Y` into any proper metric
space `Y`. -/
def lipschitzPathSpaceMetric (Y : Type*) [MetricSpace Y] [ProperSpace Y] (L : ℝ≥0) :
    AdmissiblePathSpace Y where
  carrier := {γ : C(ℝ, Y) | LipschitzWith L γ}
  isCompact_biUnion_preimage_eval := by
    intro I hI K hK
    by_cases hY : Nonempty Y
    · let y₀ : Y := Classical.choice hY
      let S : Set C(ℝ, Y) := {γ : C(ℝ, Y) | LipschitzWith L γ ∧ ∃ t ∈ I, γ t ∈ K}
      have hS_closed : IsClosed S := by
        let _ : CompactSpace I := isCompact_iff_compactSpace.mp hI
        let ev : C(ℝ, Y) × I → Y := fun p ↦ p.1 p.2.1
        have hev : Continuous ev := continuous_eval.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        have heq : {γ : C(ℝ, Y) | ∃ t ∈ I, γ t ∈ K} = Prod.fst '' (ev ⁻¹' K) := by
          ext γ; simp [ev]
        exact ((isClosed_setOfPred_lipschitzWith L).preimage continuous_coeFun).inter
          (heq ▸ isClosedMap_fst_of_compactSpace _ (hK.isClosed.preimage hev))
      have hS_equi : Equicontinuous (fun γ : S ↦ (γ.1 : ℝ → Y)) :=
        (LipschitzWith.uniformEquicontinuous (fun γ : S ↦ (γ.1 : ℝ → Y)) L
          fun γ ↦ γ.2.1).equicontinuous
      have hS_pt (s : ℝ) : IsCompact (closure ((fun γ : C(ℝ, Y) ↦ γ s) '' S)) := by
        obtain ⟨R_I, hRI⟩ := hI.isBounded.subset_closedBall (0 : ℝ)
        obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall y₀
        let R : ℝ := L * (|s| + R_I) + R_K
        have hsub : (fun γ : C(ℝ, Y) ↦ γ s) '' S ⊆ Metric.closedBall y₀ R := by
          rintro _ ⟨γ, ⟨hγL, t, htI, hγtK⟩, rfl⟩
          have ht_ball : |t| ≤ R_I := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRI htI
          have hdist_st : dist s t ≤ |s| + R_I := by rw [Real.dist_eq]; linarith [abs_sub s t]
          refine Metric.mem_closedBall.mpr ((dist_triangle _ (γ t) _).trans ?_)
          exact (add_le_add (hγL.dist_le_mul s t) le_rfl).trans (add_le_add
            (mul_le_mul_of_nonneg_left hdist_st L.coe_nonneg)
            (Metric.mem_closedBall.mp (hRK hγtK)))
        exact (isCompact_closedBall y₀ R).of_isClosed_subset isClosed_closure
          (closure_minimal hsub Metric.isClosed_closedBall)
      exact PaperLib.ContinuousMap.isCompact_iff_equicontinuous.mpr ⟨hS_closed, hS_equi, hS_pt⟩
    · have _ : IsEmpty Y := not_nonempty_iff.mp hY
      have hemp : {γ : C(ℝ, Y) | γ ∈ {γ : C(ℝ, Y) | LipschitzWith L γ} ∧ ∃ t ∈ I, γ t ∈ K} = ∅ :=
        eq_empty_of_forall_notMem fun γ _ ↦ isEmptyElim (γ 0)
      exact hemp ▸ isCompact_empty
  timeShift_image_eq := by
    intro h; ext γ; simp only [mem_image, mem_ofPred_eq]
    refine ⟨?_, fun hγL ↦ ⟨timeShift (-h) γ, fun t₁ t₂ ↦ ?_,
        by rw [← timeShift_add, add_neg_cancel, timeShift_zero]⟩⟩
    · rintro ⟨η, hηL, rfl⟩ t₁ t₂
      have hed : edist (t₁ - h) (t₂ - h) = edist t₁ t₂ := by simp [edist_dist, Real.dist_eq]
      simpa [timeShift_apply, hed] using hηL (t₁ - h) (t₂ - h)
    · have hed : edist (t₁ - -h) (t₂ - -h) = edist t₁ t₂ := by simp [edist_dist, Real.dist_eq]
      simpa [timeShift_apply, hed] using hγL (t₁ - -h) (t₂ - -h)

/-- Carrier characterization of `lipschitzPathSpaceMetric Y L`. -/
theorem lipschitzPathSpaceMetric_def (Y : Type*) [MetricSpace Y] [ProperSpace Y] (L : ℝ≥0) :
    (lipschitzPathSpaceMetric Y L).carrier = {γ : C(ℝ, Y) | LipschitzWith L γ} := by rfl

@[simp, grind =]
theorem mem_lipschitzPathSpaceMetric_iff {Y : Type*} [MetricSpace Y] [ProperSpace Y] {L : ℝ≥0}
    {γ : C(ℝ, Y)} : γ ∈ lipschitzPathSpaceMetric Y L ↔ LipschitzWith L γ := by rfl

/-- `lipschitzPathSpaceMetric Y L` is closed under piecewise path gluing at matching fibers. -/
theorem isGluingClosed_lipschitzPathSpaceMetric (Y : Type*) [MetricSpace Y] [ProperSpace Y]
    (L : ℝ≥0) : (lipschitzPathSpaceMetric Y L).IsGluingClosed := by
  rw [AdmissiblePathSpace.isGluingClosed_iff]; intro γ₁ γ₂ t h
  rw [mem_lipschitzPathSpaceMetric_iff]; intro s₁ s₂
  have h1 : LipschitzWith L γ₁.1 := mem_lipschitzPathSpaceMetric_iff.mp γ₁.2
  have h2 : LipschitzWith L γ₂.1 := mem_lipschitzPathSpaceMetric_iff.mp γ₂.2
  have hcross {a b : ℝ} (ha : a ≤ t) (hb : t ≤ b) : edist (γ₁.1 a) (γ₂.1 b) ≤ L * edist a b := by
    have htri : edist (γ₁.1 a) (γ₂.1 b) ≤
        edist (γ₁.1 a) (γ₁.1 t) + edist (γ₂.1 t) (γ₂.1 b) := h ▸ edist_triangle _ _ _
    have hadd : edist a t + edist t b = edist a b := by
      simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      congr 1; rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; ring
    exact htri.trans ((add_le_add (h1 a t) (h2 t b)).trans_eq (by rw [← mul_add, hadd]))
  by_cases hs₁ : s₁ ≤ t <;> by_cases hs₂ : s₂ ≤ t
  · rw [gluePath_apply_of_le _ _ _ hs₁, gluePath_apply_of_le _ _ _ hs₂]; exact h1 s₁ s₂
  · rw [gluePath_apply_of_le _ _ _ hs₁, gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₂)]
    exact hcross hs₁ (le_of_not_ge hs₂)
  · rw [gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₁), gluePath_apply_of_le _ _ _ hs₂,
      edist_comm, edist_comm s₁ s₂]
    exact hcross hs₂ (le_of_not_ge hs₁)
  · rw [gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₁),
      gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₂)]
    exact h2 s₁ s₂

/-- Admissible path space of `L`-Lipschitz continuous paths in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanLipschitzPathSpace (d : ℕ) (L : ℝ≥0) :
    AdmissiblePathSpace (EuclideanSpace ℝ (Fin d)) :=
  lipschitzPathSpaceMetric (EuclideanSpace ℝ (Fin d)) L

/-- Definitional unfolding of `euclideanLipschitzPathSpace`. -/
theorem euclideanLipschitzPathSpace_def (d : ℕ) (L : ℝ≥0) :
    euclideanLipschitzPathSpace d L = lipschitzPathSpaceMetric (EuclideanSpace ℝ (Fin d)) L := by
  rfl

@[simp, grind =]
theorem mem_euclideanLipschitzPathSpace_iff {d : ℕ} {L : ℝ≥0}
    {γ : C(ℝ, EuclideanSpace ℝ (Fin d))} :
    γ ∈ euclideanLipschitzPathSpace d L ↔ LipschitzWith L γ := by
  rw [euclideanLipschitzPathSpace_def, mem_lipschitzPathSpaceMetric_iff]

/-- `euclideanLipschitzPathSpace d L` is closed under piecewise path gluing. -/
theorem isGluingClosed_euclideanLipschitzPathSpace (d : ℕ) (L : ℝ≥0) :
    (euclideanLipschitzPathSpace d L).IsGluingClosed := by
  rw [euclideanLipschitzPathSpace_def]; exact isGluingClosed_lipschitzPathSpaceMetric _ L

end ProperLipschitzPathSpace

/-! ### 2. Planar Shear-Flow Counterexample to Unconditional Continuity of `δ'` -/

section ShearFlowCounterexample

private abbrev planarPaths : AdmissiblePathSpace (ℝ × ℝ) := lipschitzPathSpaceMetric (ℝ × ℝ) 1
private abbrev planarVol : VagueRadon (ℝ × ℝ) := VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))

/-- Unit-Lipschitz planar shear path `s ↦ (x₁ + v * s, x₂)` in
`lipschitzPathSpaceMetric (ℝ × ℝ) 1` for `|v| ≤ 1`. -/
def shearPath (x₁ x₂ v : ℝ) (hv : |v| ≤ 1) : lipschitzPathSpaceMetric (ℝ × ℝ) 1 :=
  ⟨⟨fun s ↦ (x₁ + v * s, x₂),
      (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const⟩,
    mem_lipschitzPathSpaceMetric_iff.mpr <| LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      simp only [ContinuousMap.coe_mk, NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq,
        sub_self, abs_zero]
      refine max_le ?_ (abs_nonneg _)
      rw [show x₁ + v * s₁ - (x₁ + v * s₂) = v * (s₁ - s₂) by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans_eq (one_mul _)⟩

@[simp]
theorem shearPath_apply (x₁ x₂ v : ℝ) (hv : |v| ≤ 1) (s : ℝ) :
    (shearPath x₁ x₂ v hv : C(ℝ, ℝ × ℝ)) s = (x₁ + v * s, x₂) := by rfl

private def shearSin (p : ℝ × ℝ) (θ : ℝ) : planarPaths :=
  shearPath p.1 p.2 (Real.sin (2 * Real.pi * θ)) (Real.abs_sin_le_one _)
private lemma shearSin_apply (p : ℝ × ℝ) (θ s : ℝ) :
    (shearSin p θ : C(ℝ, ℝ × ℝ)) s = (p.1 + Real.sin (2 * Real.pi * θ) * s, p.2) := rfl
private lemma evalAt_zero_shearSin (p : ℝ × ℝ) (θ : ℝ) :
    planarPaths.evalAt 0 (shearSin p θ) = p := by
  ext <;> simp [AdmissiblePathSpace.evalAt_apply, shearSin_apply]
private lemma shearSin_add_one (p : ℝ × ℝ) (θ : ℝ) : shearSin p (θ + 1) = shearSin p θ :=
  Subtype.ext <| ContinuousMap.ext fun s ↦ by
    simp only [shearSin_apply, mul_add, mul_one, Real.sin_add_two_pi]

private lemma continuous_shearSin : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ shearSin q.1 q.2) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  change Continuous fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦
    (r.1.1.1 + Real.sin (2 * Real.pi * r.1.2) * r.2, r.1.1.2)
  fun_prop

private lemma map_planar_shear_eq_volume {g : ℝ → ℝ} (hg : Measurable g) (t : ℝ) :
    (volume : Measure (ℝ × ℝ)).map (fun p : ℝ × ℝ ↦ (p.1 + g p.2 * t, p.2)) = volume := by
  have hT : Measurable (fun p : ℝ × ℝ ↦ (p.1 + g p.2 * t, p.2)) :=
    (measurable_fst.add ((hg.comp measurable_snd).mul measurable_const)).prodMk measurable_snd
  ext S hS; rw [Measure.map_apply hT hS]
  change (volume.prod volume) ((fun p : ℝ × ℝ ↦ (p.1 + g p.2 * t, p.2)) ⁻¹' S) =
    (volume.prod volume) S
  rw [Measure.prod_apply_symm (hT hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun x₂ ↦ ?_
  have hslice : MeasurableSet ((fun z : ℝ ↦ (z, x₂)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  have happ := congrArg (fun m : Measure ℝ ↦ m ((fun z : ℝ ↦ (z, x₂)) ⁻¹' S))
    (map_add_right_eq_self (volume : Measure ℝ) (g x₂ * t))
  rwa [Measure.map_apply (measurable_add_const _) hslice] at happ

private def shearCoord (c t : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((q.1.1 + Real.sin (2 * Real.pi * (c * q.1.2 + q.2)) * t, q.1.2), q.2)
private lemma measurable_shearCoord (c t : ℝ) : Measurable (shearCoord c t) := by
  unfold shearCoord; fun_prop

private lemma map_prod_shear_eq (c t : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ((volume : Measure (ℝ × ℝ)).prod ν).map (shearCoord c t) =
      (volume : Measure (ℝ × ℝ)).prod ν := by
  have hS := measurable_shearCoord c t
  ext A hA
  rw [Measure.map_apply hS hA, Measure.prod_apply_symm (hS hA), Measure.prod_apply_symm hA]
  refine lintegral_congr fun θ ↦ ?_
  have hslice : MeasurableSet ((fun p : ℝ × ℝ ↦ (p, θ)) ⁻¹' A) :=
    (measurable_id.prodMk measurable_const) hA
  have happ := congrArg (fun m : Measure (ℝ × ℝ) ↦ m ((fun p : ℝ × ℝ ↦ (p, θ)) ⁻¹' A))
    (map_planar_shear_eq_volume
      (g := fun x₂ : ℝ ↦ Real.sin (2 * Real.pi * (c * x₂ + θ))) (by fun_prop) t)
  rwa [Measure.map_apply (by fun_prop) hslice] at happ

private def genShearMap (c : ℝ) (q : (ℝ × ℝ) × ℝ) : planarPaths :=
  shearSin q.1 (c * q.1.2 + q.2)
private lemma continuous_genShearMap (c : ℝ) : Continuous (genShearMap c) :=
  continuous_shearSin.comp
    (continuous_fst.prodMk ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
      continuous_snd))

private lemma isFiniteMeasureOnCompacts_genShear (c : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    IsFiniteMeasureOnCompacts (((volume : Measure (ℝ × ℝ)).prod ν).map (genShearMap c)) :=
  ⟨fun K hK ↦ by
    rw [Measure.map_apply (continuous_genShearMap c).measurable hK.isClosed.measurableSet]
    have hsub : genShearMap c ⁻¹' K ⊆ (planarPaths.evalAt 0 '' K) ×ˢ univ := fun q hq ↦
      ⟨⟨genShearMap c q, hq, evalAt_zero_shearSin q.1 _⟩, trivial⟩
    refine (measure_mono hsub).trans_lt ?_; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (hK.image (planarPaths.continuous_evalAt 0)).measure_lt_top
      (measure_lt_top _ _)⟩

private def genShearMeasure (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MuInvariantMeasure planarPaths planarVol :=
  let _ := isFiniteMeasureOnCompacts_genShear c ν
  ⟨VagueRadon.ofMeasure (((volume : Measure (ℝ × ℝ)).prod ν).map (genShearMap c)), fun t ↦ by
    simp only [VagueRadon.toMeasure_ofMeasure, VagueRadon.toMeasure_ofRegular]
    rw [Measure.map_map (planarPaths.measurable_evalAt t) (continuous_genShearMap c).measurable]
    have hcomp : planarPaths.evalAt t ∘ genShearMap c = Prod.fst ∘ shearCoord c t := by
      ext q <;> simp [genShearMap, shearCoord, AdmissiblePathSpace.evalAt_apply, shearSin_apply]
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_shearCoord c t),
      map_prod_shear_eq c t ν, Measure.map_fst_prod]
    simp [measure_univ]⟩

private lemma toMeasure_genShearMeasure (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (genShearMeasure c ν).toMeasure =
      ((volume : Measure (ℝ × ℝ)).prod ν).map (genShearMap c) := by
  dsimp only [genShearMeasure]
  rw [MuInvariantMeasure.toMeasure_mk, VagueRadon.toMeasure_ofMeasure]

private def fiberShearMap (c t : ℝ) (y : ℝ × ℝ) (θ : ℝ) : planarPaths :=
  shearSin (y.1 - Real.sin (2 * Real.pi * (c * y.2 + θ)) * t, y.2) (c * y.2 + θ)

private lemma exists_genShearMeasure_disintegration (c : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    ∃ hη : HasContinuousDisintegration planarPaths planarVol (genShearMeasure c ν),
      ∀ (t : ℝ) (x : planarVol.toMeasure.support),
        ((continuousDisintegrationMap planarPaths planarVol
          ⟨genShearMeasure c ν, hη⟩ t).1 x).toMeasure = ν.map (fiberShearMap c t x.1) := by
  have hH : Continuous (fun r : (ℝ × (ℝ × ℝ)) × ℝ ↦ fiberShearMap c r.1.1 r.1.2 r.2) :=
    continuous_shearSin.comp (show Continuous fun r : (ℝ × (ℝ × ℝ)) × ℝ ↦
      ((r.1.2.1 - Real.sin (2 * Real.pi * (c * r.1.2.2 + r.2)) * r.1.1, r.1.2.2),
        c * r.1.2.2 + r.2) by fun_prop)
  have hHq_meas (q : ℝ × (ℝ × ℝ)) : Measurable (fiberShearMap c q.1 q.2) :=
    (hH.comp (continuous_const.prodMk continuous_id)).measurable
  have hprob (q : ℝ × (ℝ × ℝ)) : IsProbabilityMeasure (ν.map (fiberShearMap c q.1 q.2)) :=
    ⟨by rw [Measure.map_apply (hHq_meas q) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let F : ℝ × (ℝ × ℝ) → VagueProb planarPaths := fun q ↦
    let _ := hprob q; VagueProb.ofMeasure (ν.map (fiberShearMap c q.1 q.2))
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ VagueProb.tendsto_iff.mpr fun Φ ↦ ?_
    have hint_eq (q : ℝ × (ℝ × ℝ)) :
        ∫ γ, Φ γ ∂(F q).toMeasure = ∫ θ, Φ (fiberShearMap c q.1 q.2 θ) ∂ν := by
      simp only [F, VagueProb.toMeasure_ofMeasure]
      exact integral_map (hHq_meas q).aemeasurable
        (f := fun γ ↦ Φ γ) Φ.continuous.aestronglyMeasurable
    simp only [hint_eq]
    exact tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖Φ.toBoundedContinuousFunction‖)
      (Filter.Eventually.of_forall fun _ ↦ (Φ.continuous.comp
        (hH.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
        BoundedContinuousFunction.norm_coe_le_norm Φ.toBoundedContinuousFunction _)
      (integrable_const _) (Filter.Eventually.of_forall fun _ ↦
        (Φ.continuous.comp (hH.comp (continuous_id.prodMk continuous_const))).tendsto q₀)
  have hF_conc (t : ℝ) (y : ℝ × ℝ) :
      (F (t, y)).toMeasure (planarPaths.evalAt t ⁻¹' {y})ᶜ = 0 := by
    simp only [F, VagueProb.toMeasure_ofMeasure]
    rw [Measure.map_apply (hHq_meas (t, y))
      ((planarPaths.measurable_evalAt t) (measurableSet_singleton y)).compl]
    have hemp : fiberShearMap c t y ⁻¹' (planarPaths.evalAt t ⁻¹' {y})ᶜ = ∅ := by
      ext θ; simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_not]
      ext <;> simp [fiberShearMap, AdmissiblePathSpace.evalAt_apply, shearSin_apply]
    simp [hemp]
  have hF_int (t : ℝ) (B : Set planarPaths) (hB : MeasurableSet B) :
      ∫⁻ y, (F (t, y)).toMeasure B ∂planarVol.toMeasure = (genShearMeasure c ν).toMeasure B := by
    simp only [F, VagueProb.toMeasure_ofMeasure, VagueRadon.toMeasure_ofRegular,
      toMeasure_genShearMeasure]
    let g_t : (ℝ × ℝ) × ℝ → planarPaths := fun q ↦ fiberShearMap c t q.1 q.2
    have hg_t : Measurable g_t :=
      (hH.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
    have hcomp : genShearMap c = g_t ∘ shearCoord c t := funext fun q ↦ Subtype.ext <|
      ContinuousMap.ext fun s ↦ by
        simp [genShearMap, g_t, fiberShearMap, shearCoord, shearSin_apply]
    rw [hcomp, ← Measure.map_map hg_t (measurable_shearCoord c t), map_prod_shear_eq c t ν,
      Measure.map_apply hg_t hB, Measure.prod_apply (hg_t hB)]
    exact lintegral_congr fun y ↦ by rw [Measure.map_apply (hHq_meas (t, y)) hB]; rfl
  let f₀ : C(ℝ, C(planarVol.toMeasure.support, VagueProb planarPaths)) :=
    ⟨fun t ↦ ⟨fun x ↦ F (t, x.1), hF_cont.comp (continuous_const.prodMk continuous_subtype_val)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _
        (hF_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  let f : C(ℝ, ContinuousDisintegration planarPaths planarVol) :=
    ⟨fun t ↦ ⟨f₀ t, t, fun x ↦ hF_conc t x.1⟩, Continuous.subtype_mk f₀.continuous _⟩
  have hf_eq : compCanonicalInjection planarPaths planarVol f =
      disintegrationMap planarPaths planarVol (genShearMeasure c ν) := by
    ext t; rw [compCanonicalInjection_apply, disintegrationMap_apply, canonicalInjection_def]
    let κ : Kernel (ℝ × ℝ) planarPaths := VagueProb.toKernel (fun y ↦ F (t, y))
      (hF_cont.comp (continuous_const.prodMk continuous_id)).measurable
    have hκ : IsRadonDisintegration (planarPaths.evalAt t) (genShearMeasure c ν).toMeasure
        planarVol.toMeasure κ :=
      isRadonDisintegration_iff.mpr ⟨inferInstance,
        Filter.Eventually.of_forall fun y ↦ by simpa [κ] using hF_conc t y,
        fun B hB ↦ by simpa [κ] using hF_int t B hB⟩
    exact (disintegrationAt_eq_of_isRadonDisintegration hκ
      (Filter.Eventually.of_forall fun _ ↦ rfl)).symm
  have hη : HasContinuousDisintegration planarPaths planarVol (genShearMeasure c ν) :=
    (hasContinuousDisintegration_def planarPaths planarVol _).mpr ⟨f, hf_eq⟩
  have hmap : f = continuousDisintegrationMap planarPaths planarVol ⟨genShearMeasure c ν, hη⟩ :=
    eq_continuousDisintegrationMap_of_compCanonicalInjection_eq hf_eq
  refine ⟨hη, fun t x ↦ ?_⟩
  have hval := DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun hmap.symm t)) x
  have hF_to : (F (t, x.1)).toMeasure = ν.map (fiberShearMap c t x.1) := by
    let _ := hprob (t, x.1); exact VagueProb.toMeasure_ofMeasure _
  exact (congrArg VagueProb.toMeasure hval).trans hF_to

private def unitIntervalProb : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
private instance instIsProbabilityMeasureUnitIntervalProb :
    IsProbabilityMeasure unitIntervalProb := ⟨by simp [unitIntervalProb, Real.volume_Icc]⟩

/-- The `n`-th oscillating planar shear path measure in `ℳ_μ(Γ)` for `μ = volume` on `ℝ × ℝ` and
`Γ = lipschitzPathSpaceMetric (ℝ × ℝ) 1`. -/
def shearMeasureSeq (n : ℕ) :
    MuInvariantMeasure (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
      (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))) :=
  genShearMeasure ((n : ℝ) + 1) (Measure.dirac 0)

/-- Each shear path measure `shearMeasureSeq n` belongs to `𝒴_μ`. -/
theorem hasContinuousDisintegration_shearMeasureSeq (n : ℕ) :
    HasContinuousDisintegration (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
      (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))) (shearMeasureSeq n) :=
  (exists_genShearMeasure_disintegration ((n : ℝ) + 1) (Measure.dirac 0)).1

/-- The phase-averaged planar shear path measure in `ℳ_μ(Γ)`, pushing
`volume.prod (volume|_{[0, 1]})` forward along `((x₁, x₂), θ) ↦ shearPath x₁ x₂ (sin (2π θ))`. -/
def shearLimitMeasure :
    MuInvariantMeasure (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
      (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))) :=
  genShearMeasure 0 unitIntervalProb

/-- The phase-averaged shear measure `shearLimitMeasure` belongs to `𝒴_μ`. -/
theorem hasContinuousDisintegration_shearLimitMeasure :
    HasContinuousDisintegration (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
      (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))) shearLimitMeasure :=
  (exists_genShearMeasure_disintegration 0 unitIntervalProb).1

private lemma continuous_intervalIntegral_param {Z : Type*} [MetricSpace Z] [ProperSpace Z]
    {F : ℝ × Z → ℝ} (hF : Continuous F) {c d : ℝ} (hcd : c ≤ d) :
    Continuous (fun z : Z ↦ ∫ x in c..d, F (x, z)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  simp only [ContinuousAt, intervalIntegral.integral_of_le hcd]
  have _ : Fact (volume (Ioc c d) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hK : IsCompact ((fun p ↦ ‖F p‖) '' (Icc c d ×ˢ Metric.closedBall z₀ 1)) :=
    (isCompact_Icc.prod (isCompact_closedBall z₀ 1)).image hF.norm
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ sSup ((fun p ↦ ‖F p‖) '' (Icc c d ×ˢ Metric.closedBall z₀ 1)))
    (Filter.Eventually.of_forall fun _ ↦
      (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.closedBall_mem_nhds z₀ zero_lt_one) fun z hz ↦
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
        le_csSup hK.bddAbove ⟨(x, z), ⟨⟨hx.1.le, hx.2⟩, hz⟩, rfl⟩)
    (integrable_const _) (Filter.Eventually.of_forall fun _ ↦
      (hF.comp (continuous_const.prodMk continuous_id)).tendsto z₀)

private lemma periodic_integral_comp_freq {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) (a : ℝ)
    (n : ℕ) :
    ∫ x in a..(a + ((n : ℝ) + 1)⁻¹), f (((n : ℝ) + 1) * x) =
      ((n : ℝ) + 1)⁻¹ * ∫ θ in (0 : ℝ)..1, f θ := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (f := f) hn,
    show ((n : ℝ) + 1) * (a + ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1) * a + 1 by
      rw [mul_add, mul_inv_cancel₀ hn],
    hf_per.intervalIntegral_add_eq (((n : ℝ) + 1) * a) 0, zero_add, smul_eq_mul]

private lemma riemann_lebesgue_periodic_avg {G : ℝ × ℝ → ℝ} (hG_cont : Continuous G)
    (hG_per : ∀ x₂ : ℝ, Function.Periodic (fun θ ↦ G (x₂, θ)) 1) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun n : ℕ ↦ ∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, ((n : ℝ) + 1) * x₂)) atTop
      (𝓝 (∫ θ in (0 : ℝ)..1, (∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, θ)))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
  have huc : UniformContinuousOn G (Icc (-(M : ℝ)) M ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (6 * (M : ℝ)))
    (div_pos hε (by positivity))
  have hG_diff {x₂ y₂ : ℝ} (hx : x₂ ∈ Icc (-(M : ℝ)) M) (hy : y₂ ∈ Icc (-(M : ℝ)) M)
      (hxy : |x₂ - y₂| < δ) (u : ℝ) : |G (x₂, u) - G (y₂, u)| ≤ ε / (6 * (M : ℝ)) := by
    have hfr : Int.fract u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have hper_eq (z : ℝ) : G (z, Int.fract u) = G (z, u) := by
      simpa [Int.fract, sub_eq_add_neg] using (hG_per z).sub_int_mul_eq (⌊u⌋)
    rw [← hper_eq x₂, ← hper_eq y₂]
    exact (hδ (x₂, Int.fract u) ⟨hx, hfr⟩ (y₂, Int.fract u) ⟨hy, hfr⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using hxy)).le
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos : 0 < h := by positivity
  have hh_lt_δ : h < δ := by
    have hlt : 1 / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (Nat.le_succ N) (Nat.succ_le_succ hn))
    exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hlt])
  let K : ℕ := 2 * M * (n + 1)
  let a : ℕ → ℝ := fun j ↦ -(M : ℝ) + (j : ℝ) * h
  have ha0 : a 0 = -(M : ℝ) := by simp [a]
  have haK : a K = (M : ℝ) := by
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [a, K, h, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]; ring
  have ha_succ (j : ℕ) : a (j + 1) = a j + h := by simp [a, add_mul]; ring
  have ha_le_M {m : ℕ} (hm : m ≤ K) : a m ≤ M := by
    have h1 : a m ≤ a K := by
      have : (m : ℝ) ≤ K := by exact_mod_cast hm
      simp only [a]; gcongr
    exact h1.trans_eq haK
  have hosc_cont : Continuous (fun x₂ : ℝ ↦ G (x₂, ((n : ℝ) + 1) * x₂)) :=
    hG_cont.comp (continuous_id.prodMk (continuous_const.mul continuous_id))
  have hsum_osc : (∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, ((n : ℝ) + 1) * x₂)) =
      ∑ j ∈ Finset.range K, ∫ x₂ in a j..a (j + 1), G (x₂, ((n : ℝ) + 1) * x₂) := by
    rw [← ha0, ← haK]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      hosc_cont.intervalIntegrable _ _).symm
  have hsum_avg : (∫ θ in (0 : ℝ)..1, (∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, θ))) =
      ∑ j ∈ Finset.range K, ∫ θ in (0 : ℝ)..1, (∫ x₂ in a j..a (j + 1), G (x₂, θ)) := by
    have hpt (θ : ℝ) : (∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, θ)) =
        ∑ j ∈ Finset.range K, ∫ x₂ in a j..a (j + 1), G (x₂, θ) := by
      rw [← ha0, ← haK]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
        (hG_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _).symm
    simp_rw [hpt]
    have hrec : ∀ m : ℕ, IntervalIntegrable
        (fun θ ↦ ∑ j ∈ Finset.range m, ∫ x₂ in a j..a (j + 1), G (x₂, θ)) volume 0 1 ∧
        (∫ θ in (0 : ℝ)..1, ∑ j ∈ Finset.range m, ∫ x₂ in a j..a (j + 1), G (x₂, θ)) =
          ∑ j ∈ Finset.range m, ∫ θ in (0 : ℝ)..1, (∫ x₂ in a j..a (j + 1), G (x₂, θ)) := by
      intro m; induction m with
      | zero => simp
      | succ k ih =>
        have hi_k : IntervalIntegrable (fun θ ↦ ∫ x₂ in a k..a (k + 1), G (x₂, θ)) volume 0 1 :=
          (continuous_intervalIntegral_param hG_cont
            (by rw [ha_succ]; linarith)).intervalIntegrable 0 1
        simp only [Finset.sum_range_succ]
        exact ⟨ih.1.add hi_k, by rw [intervalIntegral.integral_add ih.1 hi_k, ih.2]⟩
    exact (hrec K).2
  rw [Real.dist_eq, hsum_osc, hsum_avg, ← Finset.sum_sub_distrib]
  have hterm (j : ℕ) (hj : j ∈ Finset.range K) :
      |(∫ x₂ in a j..a (j + 1), G (x₂, ((n : ℝ) + 1) * x₂)) -
        (∫ θ in (0 : ℝ)..1, (∫ x₂ in a j..a (j + 1), G (x₂, θ)))| ≤
        (ε / (3 * (M : ℝ))) * h := by
    have hjK : j + 1 ≤ K := Finset.mem_range.mp hj
    have haj_mem : a j ∈ Icc (-(M : ℝ)) M :=
      ⟨by simp only [a, le_add_iff_nonneg_right]; positivity, ha_le_M (Nat.le_of_succ_le hjK)⟩
    have hle_j : a j ≤ a (j + 1) := by rw [ha_succ]; linarith
    have hx_mem {x₂ : ℝ} (hx : x₂ ∈ uIoc (a j) (a (j + 1))) :
        x₂ ∈ Icc (-(M : ℝ)) M ∧ |x₂ - a j| < δ := by
      rw [uIoc_of_le hle_j] at hx
      refine ⟨⟨le_trans haj_mem.1 hx.1.le, le_trans hx.2 (ha_le_M hjK)⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]; linarith [ha_succ j, hx.2]
    have hlen : |a (j + 1) - a j| = h := by rw [ha_succ, add_sub_cancel_left, abs_of_pos hh_pos]
    let mid : ℝ := h * ∫ θ in (0 : ℝ)..1, G (a j, θ)
    have hb1 : |(∫ x₂ in a j..a (j + 1), G (x₂, ((n : ℝ) + 1) * x₂)) - mid| ≤
        (ε / (6 * (M : ℝ))) * h := by
      have hmid1 : mid = ∫ x₂ in a j..a (j + 1), G (a j, ((n : ℝ) + 1) * x₂) := by
        rw [ha_succ, periodic_integral_comp_freq (hG_per (a j)) (a j) n]
      have hi1 : IntervalIntegrable (fun x₂ ↦ G (x₂, ((n : ℝ) + 1) * x₂))
          volume (a j) (a (j + 1)) := hosc_cont.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x₂ ↦ G (a j, ((n : ℝ) + 1) * x₂))
          volume (a j) (a (j + 1)) :=
        (hG_cont.comp (continuous_const.prodMk
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [hmid1, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs, ← hlen]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun x₂ hx₂ ↦ by
        rw [Real.norm_eq_abs]; exact hG_diff (hx_mem hx₂).1 haj_mem (hx_mem hx₂).2 _
    have hb2 : |mid - (∫ θ in (0 : ℝ)..1, (∫ x₂ in a j..a (j + 1), G (x₂, θ)))| ≤
        (ε / (6 * (M : ℝ))) * h := by
      have hmid2 : mid = ∫ θ in (0 : ℝ)..1, (∫ _x₂ in a j..a (j + 1), G (a j, θ)) := by
        simp [mid, ha_succ, intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      have hi1 : IntervalIntegrable (fun θ ↦ ∫ x₂ in a j..a (j + 1), G (x₂, θ)) volume 0 1 :=
        (continuous_intervalIntegral_param hG_cont hle_j).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ ↦ ∫ _x₂ in a j..a (j + 1), G (a j, θ)) volume 0 1 :=
        (continuous_intervalIntegral_param (hG_cont.comp (continuous_const.prodMk continuous_snd))
          hle_j).intervalIntegrable _ _
      rw [abs_sub_comm, hmid2, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (ε / (6 * (M : ℝ))) * h) fun θ _ ↦ ?_).trans_eq (by norm_num)
      have hth1 : IntervalIntegrable (fun x₂ ↦ G (x₂, θ)) volume (a j) (a (j + 1)) :=
        (hG_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hth1 intervalIntegrable_const, ← hlen]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun x₂ hx₂ ↦ by
        rw [Real.norm_eq_abs]; exact hG_diff (hx_mem hx₂).1 haj_mem (hx_mem hx₂).2 θ
    exact (abs_sub_le _ mid _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt ?_)
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hval : (∑ _j ∈ Finset.range K, (ε / (3 * (M : ℝ))) * h) = 2 * ε / 3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, K, h, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hn0, hM0]
  linarith

private lemma integrable_of_bdd_on_set {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {S : Set α} (hSm : MeasurableSet S) (hSfin : ν S ≠ ⊤) {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) {C : ℝ} (hC : ∀ x ∈ S, ‖f x‖ ≤ C)
    (h0 : ∀ x, x ∉ S → f x = 0) : Integrable f ν := by
  refine Integrable.mono' (g := S.indicator fun _ ↦ C)
    ((integrableOn_const (C := C) (hs := hSfin)).integrable_indicator hSm) hf
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]; exact hC x hx
  · rw [indicator_of_notMem hx, h0 x hx, norm_zero]

private lemma tendsto_shearMeasureSeq_vague :
    Tendsto (fun n : ℕ ↦ (⟨shearMeasureSeq n, hasContinuousDisintegration_shearMeasureSeq n⟩ :
      ContinuousDisintegrationMeasure planarPaths planarVol)) atTop
      (𝓝 ⟨shearLimitMeasure, hasContinuousDisintegration_shearLimitMeasure⟩) := by
  rw [tendsto_subtype_rng, MuInvariantMeasure.tendsto_iff]; intro Φ
  have hK₀ : IsCompact (planarPaths.evalAt 0 '' tsupport (Φ : planarPaths → ℝ)) :=
    Φ.hasCompactSupport.image (planarPaths.continuous_evalAt 0)
  obtain ⟨R₁, hR₁⟩ := (hK₀.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := (hK₀.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max R₁ 0
  let M : ℕ := Nat.floor (max R₂ 0) + 1
  have hR₂_lt : R₂ < (M : ℝ) :=
    (le_max_left R₂ 0).trans_lt (by simpa [M] using Nat.lt_floor_add_one (max R₂ 0))
  have hvanish {x₁ x₂ θ : ℝ} (h_out : x₁ ∉ Icc (-B) B ∨ x₂ ∉ Ioo (-(M : ℝ)) M) :
      Φ (shearSin (x₁, x₂) θ) = 0 := by
    by_contra hne
    have hmem : (x₁, x₂) ∈ planarPaths.evalAt 0 '' tsupport (Φ : planarPaths → ℝ) :=
      ⟨shearSin (x₁, x₂) θ, subset_tsupport _ hne, evalAt_zero_shearSin (x₁, x₂) θ⟩
    have hx₁ : |x₁| ≤ B := by
      have hle := Metric.mem_closedBall.mp (hR₁ ⟨(x₁, x₂), hmem, rfl⟩)
      rw [Real.dist_eq, sub_zero] at hle; exact hle.trans (le_max_left R₁ 0)
    have hx₂ : |x₂| < (M : ℝ) := by
      have hle := Metric.mem_closedBall.mp (hR₂ ⟨(x₁, x₂), hmem, rfl⟩)
      rw [Real.dist_eq, sub_zero] at hle; exact hle.trans_lt hR₂_lt
    exact h_out.elim (fun h ↦ h (abs_le.mp hx₁)) (fun h ↦ h (abs_lt.mp hx₂))
  let G : ℝ × ℝ → ℝ := fun q ↦ ∫ x₁ in (-B)..B, Φ (shearSin (x₁, q.1) q.2)
  have hB_le : -B ≤ B := by linarith [le_max_right R₁ 0]
  have hG_cont : Continuous G := continuous_intervalIntegral_param
    (Φ.continuous.comp (continuous_shearSin.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))) hB_le
  have hG_per (x₂ : ℝ) : Function.Periodic (fun θ ↦ G (x₂, θ)) 1 := fun θ ↦ by
    simp only [G, shearSin_add_one]
  have hG_zero {x₂ : ℝ} (hx₂ : x₂ ∉ Ioo (-(M : ℝ)) M) (θ : ℝ) : G (x₂, θ) = 0 := by
    simp only [G]; simp [hvanish (Or.inr hx₂)]
  let K2 : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc (-(M : ℝ)) M
  have hK2_m : MeasurableSet K2 := measurableSet_Icc.prod measurableSet_Icc
  have hK2_fin : (volume.prod volume) K2 ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hout_K2 {p : ℝ × ℝ} (hp : p ∉ K2) : p.1 ∉ Icc (-B) B ∨ p.2 ∉ Ioo (-(M : ℝ)) M := by
    by_contra hnot; push Not at hnot; exact hp ⟨hnot.1, Ioo_subset_Icc_self hnot.2⟩
  have hint_gen (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      ∫ γ, Φ γ ∂(genShearMeasure c ν).toMeasure =
        ∫ θ, (∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, c * x₂ + θ)) ∂ν := by
    rw [toMeasure_genShearMeasure, integral_map (continuous_genShearMap c).aemeasurable
      (f := fun γ ↦ Φ γ) Φ.continuous.aestronglyMeasurable]
    have hKbox_fin : ((volume : Measure (ℝ × ℝ)).prod ν) (K2 ×ˢ univ) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top
        (measure_lt_top _ _)).ne
    have hint_3 := integrable_of_bdd_on_set (f := fun q : (ℝ × ℝ) × ℝ ↦ Φ (genShearMap c q))
      (hK2_m.prod MeasurableSet.univ) hKbox_fin
      (Φ.continuous.comp (continuous_genShearMap c)).aestronglyMeasurable
      (fun _ _ ↦ BoundedContinuousFunction.norm_coe_le_norm Φ.toBoundedContinuousFunction _)
      (fun q hq ↦ hvanish (hout_K2 fun h ↦ hq ⟨h, trivial⟩))
    rw [integral_prod_symm _ hint_3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hint_p := integrable_of_bdd_on_set (f := fun p : ℝ × ℝ ↦ Φ (genShearMap c (p, θ)))
      hK2_m hK2_fin
      (Φ.continuous.comp ((continuous_genShearMap c).comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (fun _ _ ↦ BoundedContinuousFunction.norm_coe_le_norm Φ.toBoundedContinuousFunction _)
      (fun p hp ↦ hvanish (hout_K2 hp))
    change ∫ p : ℝ × ℝ, Φ (genShearMap c (p, θ)) ∂(volume.prod volume) = _
    rw [integral_prod_symm _ hint_p,
      intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc (-(M : ℝ)) M)
        fun x₂ (hx₂ : x₂ ∉ Ioc (-(M : ℝ)) M) ↦ hG_zero (fun h ↦ hx₂ ⟨h.1, h.2.le⟩) _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    dsimp only [G, genShearMap]
    rw [intervalIntegral.integral_of_le hB_le, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Icc (-B) B)
        fun x₁ (hx₁ : x₁ ∉ Icc (-B) B) ↦ hvanish (Or.inl hx₁)]
  have hint_n (n : ℕ) :
      ∫ γ, Φ γ ∂(shearMeasureSeq n).toMeasure =
        ∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, ((n : ℝ) + 1) * x₂) := by
    change ∫ γ, Φ γ ∂(genShearMeasure ((n : ℝ) + 1) (Measure.dirac 0)).toMeasure = _
    rw [hint_gen, integral_dirac]; simp
  have hint_inf :
      ∫ γ, Φ γ ∂shearLimitMeasure.toMeasure =
        ∫ θ in (0 : ℝ)..1, (∫ x₂ in (-(M : ℝ))..(M : ℝ), G (x₂, θ)) := by
    change ∫ γ, Φ γ ∂(genShearMeasure 0 unitIntervalProb).toMeasure = _
    rw [hint_gen, unitIntervalProb, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    simp only [zero_mul, zero_add]
  simp_rw [hint_n, hint_inf]
  exact riemann_lebesgue_periodic_avg hG_cont hG_per (Nat.le_add_left 1 _)

private lemma not_tendsto_continuousDisintegrationMap_shearMeasureSeq :
    ¬ Tendsto (fun n : ℕ ↦ continuousDisintegrationMap planarPaths planarVol
        ⟨shearMeasureSeq n, hasContinuousDisintegration_shearMeasureSeq n⟩)
      atTop (𝓝 (continuousDisintegrationMap planarPaths planarVol
        ⟨shearLimitMeasure, hasContinuousDisintegration_shearLimitMeasure⟩)) := by
  intro hconv
  have h0_supp : ((0 : ℝ), (0 : ℝ)) ∈ planarVol.toMeasure.support := by
    rw [VagueRadon.toMeasure_ofRegular, Measure.mem_support_iff_forall]
    intro U hU; obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp hU
    exact (hW_open.measure_pos volume ⟨(0, 0), h0W⟩).trans_le (measure_mono hW_sub)
  let x₀ : planarVol.toMeasure.support := ⟨(0, 0), h0_supp⟩
  have hev_cont : Continuous (fun f : C(ℝ, ContinuousDisintegration planarPaths planarVol) ↦
      (f 0).1 x₀) :=
    (continuous_eval_const x₀).comp (continuous_subtype_val.comp (continuous_eval_const (0 : ℝ)))
  have hpt_lim := (hev_cont.tendsto _).comp hconv
  have hpt_const (n : ℕ) :
      (continuousDisintegrationMap planarPaths planarVol
        ⟨shearMeasureSeq n, hasContinuousDisintegration_shearMeasureSeq n⟩ 0).1 x₀ =
        VagueProb.ofMeasure (Measure.dirac (shearSin (0, 0) 0)) := by
    refine VagueProb.ext ?_; rw [VagueProb.toMeasure_ofMeasure]
    have hspec := (exists_genShearMeasure_disintegration ((n : ℝ) + 1) (Measure.dirac 0)).2 0 x₀
    have hmeas : Measurable (fiberShearMap ((n : ℝ) + 1) 0 x₀.1) :=
      (continuous_shearSin.comp (show Continuous fun θ : ℝ ↦
        ((x₀.1.1 - Real.sin (2 * Real.pi * (((n : ℝ) + 1) * x₀.1.2 + θ)) * 0, x₀.1.2),
          ((n : ℝ) + 1) * x₀.1.2 + θ) by fun_prop)).measurable
    refine hspec.trans ?_; ext B hB
    rw [Measure.map_apply hmeas hB, Measure.dirac_apply' _ (hmeas hB), Measure.dirac_apply' _ hB]
    have hf0 : fiberShearMap ((n : ℝ) + 1) 0 x₀.1 0 = shearSin (0, 0) 0 :=
      Subtype.ext <| ContinuousMap.ext fun s ↦ by simp [fiberShearMap, x₀, shearSin_apply]
    exact congrArg (B.indicator 1) hf0
  have hpt_eq := tendsto_nhds_unique hpt_lim
    (tendsto_const_nhds.congr fun n ↦ (hpt_const n).symm)
  have hfib0 : fiberShearMap 0 0 x₀.1 = fun θ ↦ shearSin (0, 0) θ :=
    funext fun θ ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ by
      simp [fiberShearMap, x₀, shearSin_apply]
  have hlhs : ((continuousDisintegrationMap planarPaths planarVol
      ⟨shearLimitMeasure, hasContinuousDisintegration_shearLimitMeasure⟩ 0).1 x₀).toMeasure =
      unitIntervalProb.map (fun θ ↦ shearSin (0, 0) θ) :=
    hfib0 ▸ (exists_genShearMeasure_disintegration 0 unitIntervalProb).2 0 x₀
  have hmeas_eq : unitIntervalProb.map (fun θ ↦ shearSin (0, 0) θ) =
      Measure.dirac (shearSin (0, 0) 0) :=
    hlhs.symm.trans
      ((congrArg VagueProb.toMeasure hpt_eq).trans (VagueProb.toMeasure_ofMeasure _))
  let E : Set planarPaths := (planarPaths.evalAt 1 ⁻¹' {((0 : ℝ), (0 : ℝ))})ᶜ
  have hE_meas : MeasurableSet E :=
    ((planarPaths.measurable_evalAt 1) (measurableSet_singleton _)).compl
  have hE_eval := congrArg (fun m : Measure planarPaths ↦ m E) hmeas_eq
  have hrhs : (Measure.dirac (shearSin (0, 0) 0)) E = 0 := by
    rw [Measure.dirac_apply' _ hE_meas]
    exact indicator_of_notMem (notMem_compl_iff.mpr
      (by simp [AdmissiblePathSpace.evalAt_apply, shearSin_apply])) _
  have htheta_meas : Measurable (fun θ : ℝ ↦ shearSin (0, 0) θ) :=
    (continuous_shearSin.comp (continuous_const.prodMk continuous_id)).measurable
  rw [hrhs, Measure.map_apply htheta_meas hE_meas] at hE_eval
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ (fun θ : ℝ ↦ shearSin (0, 0) θ) ⁻¹' E := fun θ hθ heq ↦ by
    have h1 := congrArg Prod.fst (mem_singleton_iff.mp heq)
    simp only [AdmissiblePathSpace.evalAt_apply, shearSin_apply, zero_add, mul_one] at h1
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos two_pos Real.pi_pos) hθ.1)
      (by nlinarith [Real.pi_pos, hθ.2])).ne' h1
  have hpos_meas : 0 < unitIntervalProb ((fun θ : ℝ ↦ shearSin (0, 0) θ) ⁻¹' E) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [unitIntervalProb, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos_meas.ne' hE_eval

/-- Existence of a sequence in `𝒴_μ` on `(ℝ × ℝ, volume)` with
`Γ = lipschitzPathSpaceMetric (ℝ × ℝ) 1` that converges vaguely in `𝒴_μ` while its image under
`continuousDisintegrationMap` fails to converge in `C(ℝ, ContinuousDisintegration Γ μ)`. -/
theorem exists_tendsto_not_tendsto_continuousDisintegrationMap :
    ∃ (η : ℕ → ContinuousDisintegrationMeasure (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
        (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))))
      (η_inf : ContinuousDisintegrationMeasure (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
        (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ)))),
      Tendsto η atTop (𝓝 η_inf) ∧
        ¬ Tendsto (fun n ↦ continuousDisintegrationMap (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
            (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))) (η n))
          atTop (𝓝 (continuousDisintegrationMap (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
            (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ))) η_inf)) :=
  ⟨fun n ↦ ⟨shearMeasureSeq n, hasContinuousDisintegration_shearMeasureSeq n⟩,
    ⟨shearLimitMeasure, hasContinuousDisintegration_shearLimitMeasure⟩,
    tendsto_shearMeasureSeq_vague, not_tendsto_continuousDisintegrationMap_shearMeasureSeq⟩

/-- The continuous-disintegration map `continuousDisintegrationMap` (`δ' : 𝒴_μ → C_c(ℝ; 𝒳_μ)`) is
not continuous for `Γ = lipschitzPathSpaceMetric (ℝ × ℝ) 1` and `μ = volume` on `ℝ × ℝ`. -/
theorem not_continuous_continuousDisintegrationMap_lipschitz_prod :
    ¬ Continuous (continuousDisintegrationMap (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
        (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ)))) :=
  fun hcont ↦ let ⟨_, η_inf, hlim, hnlim⟩ :=
    exists_tendsto_not_tendsto_continuousDisintegrationMap
  hnlim ((hcont.tendsto η_inf).comp hlim)

/-- The continuous-disintegration map `continuousDisintegrationMap` (`δ' : 𝒴_μ → C_c(ℝ; 𝒳_μ)`) is
not uniformly continuous for `Γ = lipschitzPathSpaceMetric (ℝ × ℝ) 1` and `μ = volume` on
`ℝ × ℝ`. -/
theorem not_uniformContinuous_continuousDisintegrationMap_lipschitz_prod :
    ¬ UniformContinuous (continuousDisintegrationMap (lipschitzPathSpaceMetric (ℝ × ℝ) 1)
        (VagueRadon.ofRegular (volume : Measure (ℝ × ℝ)))) :=
  fun huc ↦ not_continuous_continuousDisintegrationMap_lipschitz_prod huc.continuous

end ShearFlowCounterexample

end Papers.arxiv_2605_29036
