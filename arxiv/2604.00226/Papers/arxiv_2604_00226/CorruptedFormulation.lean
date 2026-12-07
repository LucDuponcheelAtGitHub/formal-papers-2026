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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.PerturbationSpaces
import Papers.arxiv_2604_00226.SmoothingStability

/-!
# Corrupted Objectives, Enriched Submodules, Penalty Assumptions, and Rockafellians

This module formalizes the direct-sum norm equivalence on enriched perturbation spaces, the finite-
dimensional density and support enrichment submodules `𝒮_ε^ρ` and `𝒮_ε^η`, the standing
assumptions on penalty functionals (`PenaltyAssump`) and growth bounds (`GrowthAssump`), `L^{q'}`
integrability of smoothed integrands, the smoothed-corrupted objective `φ_ε^δ`, and the
smoothed-corrupted Rockafellian `Φ_ε^δ` from Section 4.1 of Antil, Bustos, Carney, and Venegas
(`arXiv:2604.00226v2`).

## Main declarations

* `Papers.«arxiv-2604.00226».directSumNorm`,
  `Papers.«arxiv-2604.00226».norm_le_directSumNorm`,
  `Papers.«arxiv-2604.00226».directSumNorm_le_three_mul_norm`.
* `Papers.«arxiv-2604.00226».densitySpanSubmodule`,
  `Papers.«arxiv-2604.00226».supportSpanSubmodule`.
* `Papers.«arxiv-2604.00226».PenaltyAssump`, `Papers.«arxiv-2604.00226».penaltyAssump_norm`,
  `Papers.«arxiv-2604.00226».penaltyAssump_norm_sq`.
* `Papers.«arxiv-2604.00226».GrowthAssump`,
  `Papers.«arxiv-2604.00226».memLp_smoothPosPart_comp`,
  `Papers.«arxiv-2604.00226».integrableOn_smoothPosPart_mul_density`.
* `Papers.«arxiv-2604.00226».smoothedCorruptedObj`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».isRockafellian_smoothedCorruptedRockafellian`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.8), eq. (4.9) (direct-sum norms and
  enrichment submodules `𝒮_ε^ρ`, `𝒮_ε^η`): `Papers.«arxiv-2604.00226».directSumNorm`,
  `Papers.«arxiv-2604.00226».densitySpanSubmodule`,
  `Papers.«arxiv-2604.00226».supportSpanSubmodule`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.6):
  `Papers.«arxiv-2604.00226».smoothedCorruptedObj`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.10): `Papers.«arxiv-2604.00226».PenaltyAssump`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».isRockafellian_smoothedCorruptedRockafellian`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 4.3: `Papers.«arxiv-2604.00226».GrowthAssump`,
  `Papers.«arxiv-2604.00226».memLp_smoothPosPart_comp`,
  `Papers.«arxiv-2604.00226».integrableOn_smoothPosPart_mul_density`.

## Source notes

None.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Direct-sum norms and enrichment submodules -/

section DirectSumNorm

variable {Ξ E W : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W]

/-- The `ℓ¹` direct-sum norm `‖w‖ + ‖v‖ + ‖g‖` on the enriched perturbation space
`W × S_sub × Lp E r (μ.restrict S_setᶜ)`. -/
noncomputable def directSumNorm {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))}
    (p : W × S_sub × Lp E r (μ.restrict S_setᶜ)) : ℝ :=
  ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖

/-- Definitional formula for `directSumNorm`. -/
theorem directSumNorm_def {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))}
    (p : W × S_sub × Lp E r (μ.restrict S_setᶜ)) :
    directSumNorm p = ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ := by rfl

/-- The product supremum norm is bounded above by `directSumNorm`. -/
theorem norm_le_directSumNorm {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))}
    (p : W × S_sub × Lp E r (μ.restrict S_setᶜ)) :
    ‖p‖ ≤ directSumNorm p := by
  rw [directSumNorm_def, Prod.norm_def, Prod.norm_def]
  have h1 : 0 ≤ ‖p.1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖p.2.1‖ := norm_nonneg _
  have h3 : 0 ≤ ‖p.2.2‖ := norm_nonneg _
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- `directSumNorm` is bounded above by three times the product supremum norm, establishing norm
equivalence. -/
theorem directSumNorm_le_three_mul_norm {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))}
    (p : W × S_sub × Lp E r (μ.restrict S_setᶜ)) :
    directSumNorm p ≤ 3 * ‖p‖ := by
  rw [directSumNorm_def, Prod.norm_def, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) := le_max_left _ _
  have h2 : ‖p.2.1‖ ≤ max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ‖p.2.2‖ ≤ max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

end DirectSumNorm

section EnrichmentSubmodules

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The one-dimensional enrichment submodule `𝒮_ε^ρ = span {ρ_ε|_{S_set}}` in
`Lp ℝ q (μ.restrict S_set)`. -/
noncomputable def densitySpanSubmodule (μ : Measure Ξ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (S_set : Set Ξ)
    (ρ_ε : Lp ℝ q μ) : Submodule ℝ (Lp ℝ q (μ.restrict S_set)) :=
  Submodule.span ℝ {LpToLpRestrictCLM Ξ ℝ ℝ μ q S_set ρ_ε}

/-- Definitional formula for `densitySpanSubmodule`. -/
theorem densitySpanSubmodule_def (μ : Measure Ξ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (S_set : Set Ξ)
    (ρ_ε : Lp ℝ q μ) :
    densitySpanSubmodule μ q S_set ρ_ε =
      Submodule.span ℝ {LpToLpRestrictCLM Ξ ℝ ℝ μ q S_set ρ_ε} := by rfl

/-- `densitySpanSubmodule` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalDensitySpanSubmodule (μ : Measure Ξ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (S_set : Set Ξ) (ρ_ε : Lp ℝ q μ) :
    FiniteDimensional ℝ (densitySpanSubmodule μ q S_set ρ_ε) := by
  rw [densitySpanSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)

/-- The at-most-two-dimensional enrichment submodule `𝒮_ε^η = span {I|_{S_set}, η_ε|_{S_set}}` in
`Lp Ξ q' (μ.restrict S_set)`. -/
noncomputable def supportSpanSubmodule [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (μ : Measure Ξ) (q' : ℝ≥0∞) [Fact (1 ≤ q')] (S_set : Set Ξ)
    (idT η_ε : Lp Ξ q' μ) : Submodule ℝ (Lp Ξ q' (μ.restrict S_set)) :=
  Submodule.span ℝ {LpToLpRestrictCLM Ξ Ξ ℝ μ q' S_set idT,
    LpToLpRestrictCLM Ξ Ξ ℝ μ q' S_set η_ε}

/-- Definitional formula for `supportSpanSubmodule`. -/
theorem supportSpanSubmodule_def [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (μ : Measure Ξ) (q' : ℝ≥0∞) [Fact (1 ≤ q')] (S_set : Set Ξ)
    (idT η_ε : Lp Ξ q' μ) :
    supportSpanSubmodule μ q' S_set idT η_ε =
      Submodule.span ℝ {LpToLpRestrictCLM Ξ Ξ ℝ μ q' S_set idT,
        LpToLpRestrictCLM Ξ Ξ ℝ μ q' S_set η_ε} := by rfl

/-- `supportSpanSubmodule` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalSupportSpanSubmodule [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (μ : Measure Ξ) (q' : ℝ≥0∞) [Fact (1 ≤ q')] (S_set : Set Ξ)
    (idT η_ε : Lp Ξ q' μ) :
    FiniteDimensional ℝ (supportSpanSubmodule μ q' S_set idT η_ε) := by
  rw [supportSpanSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)

end EnrichmentSubmodules

/-! ### Penalty functional assumptions -/

section PenaltyFunctional

variable {X : Type*}

/-- Standing assumptions on a Rockafellian penalty functional `H : X → ℝ`: nonnegativity, vanishing
at `0`, sequential weak lower semicontinuity, norm coercivity, and strong convergence to `0`
whenever `H (u n) → 0`. -/
structure PenaltyAssump [SeminormedAddCommGroup X] [NormedSpace ℝ X] (H : X → ℝ) : Prop where
  /-- `H` is nonnegative everywhere. -/
  nonneg : ∀ x, 0 ≤ H x
  /-- `H` vanishes at the origin. -/
  map_zero : H 0 = 0
  /-- `H` is sequentially weakly lower semicontinuous as an extended-real functional. -/
  weakLsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (H x : EReal))
  /-- `H` is norm-coercive as an extended-real functional. -/
  coercive : TauCeti.IsNormCoercive (fun x ↦ (H x : EReal))
  /-- Vanishing penalty forces strong norm convergence to `0`. -/
  tendsto_zero_of_tendsto_zero :
    ∀ u : ℕ → X, Tendsto (fun n ↦ H (u n)) atTop (𝓝 0) → Tendsto u atTop (𝓝 0)

/-- The norm `x ↦ ‖x‖` on a real normed space satisfies `PenaltyAssump`. -/
theorem penaltyAssump_norm [NormedAddCommGroup X] [NormedSpace ℝ X] :
    PenaltyAssump (fun x : X ↦ ‖x‖) where
  nonneg := norm_nonneg
  map_zero := norm_zero
  weakLsc := TauCeti.isWeakSeqLowerSemicontinuous_norm
  coercive := TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one le_rfl (β := 0) fun x ↦ by
    simp
  tendsto_zero_of_tendsto_zero _ h := tendsto_zero_iff_norm_tendsto_zero.mpr h

/-- The squared norm `x ↦ ‖x‖ ^ 2` on a real normed space satisfies `PenaltyAssump`. -/
theorem penaltyAssump_norm_sq [NormedAddCommGroup X] [NormedSpace ℝ X] :
    PenaltyAssump (fun x : X ↦ ‖x‖ ^ 2) where
  nonneg x := sq_nonneg ‖x‖
  map_zero := by simp
  weakLsc := by
    have h := TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := X) (p := 2) (by norm_num)
    simpa only [Real.rpow_two] using h
  coercive := TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one (p := 2) (by norm_num)
    (β := 0) fun x ↦ by simp
  tendsto_zero_of_tendsto_zero u h := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end PenaltyFunctional

/-! ### Growth condition and `L¹(Ξ_ε)` integrability -/

section GrowthAndIntegrability

/-- Linear growth condition on the composed map `(ξ, z) ↦ g (s ξ z)` with respect to `‖ξ‖`:
there exists a nonnegative radial bound `ϱ : ℝ → ℝ` with `|g (s ξ z)| ≤ ϱ ‖z‖ * ‖ξ‖`. -/
structure GrowthAssump {Ξ Z U : Type*} [NormedAddCommGroup Ξ] [NormedAddCommGroup Z]
    (g : U → ℝ) (s : Ξ → Z → U) : Prop where
  /-- Existence of a nonnegative control-dependent linear growth factor `ϱ`. -/
  exists_bound : ∃ ϱ : ℝ → ℝ, (∀ r ≥ 0, 0 ≤ ϱ r) ∧ ∀ ξ z, |g (s ξ z)| ≤ ϱ ‖z‖ * ‖ξ‖

/-- Under `GrowthAssump g s` and `SmoothingKernelAssump ζ`, for any finite-measure set `S_set` and
any `ω : Lp Ξ q' μ`, the smoothed integrand `ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ)` belongs to
`L^{q'}(μ.restrict S_set)`. -/
theorem memLp_smoothPosPart_comp {Ξ Z U : Type*} [NormedAddCommGroup Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [NormedAddCommGroup Z]
    {μ : Measure Ξ} {q' : ℝ≥0∞} {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {g : U → ℝ} {s : Ξ → Z → U} (hgrowth : GrowthAssump g s)
    (z : Z) (γ : ℝ) (hmeas : Measurable (fun ξ ↦ g (s ξ z))) (ω : Lp Ξ q' μ) :
    MemLp (fun ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ)) q' (μ.restrict S_set) := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  obtain ⟨ϱ, hϱ_nonneg, hϱ_bound⟩ := hgrowth.exists_bound
  have hϱz : 0 ≤ ϱ ‖z‖ := hϱ_nonneg ‖z‖ (norm_nonneg z)
  have hcont_sm : Continuous (smoothPosPart ζ δ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothPosPart hζ hδ t).continuousAt
  have haesm : AEStronglyMeasurable
      (fun ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ)) (μ.restrict S_set) := by
    have hω : AEMeasurable (fun ξ ↦ ω ξ) (μ.restrict S_set) :=
      ((Lp.aestronglyMeasurable ω).mono_measure Measure.restrict_le_self).aemeasurable
    have hgs : AEMeasurable (fun ξ ↦ g (s (ω ξ) z)) (μ.restrict S_set) :=
      hmeas.comp_aemeasurable hω
    exact (hcont_sm.measurable.comp_aemeasurable (hgs.sub aemeasurable_const)).aestronglyMeasurable
  have hnorm_mem : MemLp (fun ξ ↦ ϱ ‖z‖ * ‖ω ξ‖ + (|γ| + smoothPosPart ζ δ 0))
      q' (μ.restrict S_set) :=
    ((((Lp.memLp ω).restrict S_set).norm).const_mul (ϱ ‖z‖)).add (memLp_const _)
  refine hnorm_mem.mono' haesm (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (smoothPosPart_nonneg hζ hδ _)]
  have h1 : smoothPosPart ζ δ (g (s (ω ξ) z) - γ) ≤ |g (s (ω ξ) z) - γ| + smoothPosPart ζ δ 0 :=
    smoothPosPart_le_abs_add_zero hζ hδ _
  have h2 : |g (s (ω ξ) z) - γ| ≤ |g (s (ω ξ) z)| + |γ| := abs_sub _ _
  have h3 : |g (s (ω ξ) z)| ≤ ϱ ‖z‖ * ‖ω ξ‖ := hϱ_bound (ω ξ) z
  linarith

/-- Under `GrowthAssump g s`, `SmoothingKernelAssump ζ`, and Hölder-conjugate exponents `q, q'`,
for any finite-measure set `S_set`, any `ω : Lp Ξ q' μ`, and any `ρt : Lp ℝ q μ`, the product
`ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ) * ρt ξ` is integrable on `S_set`. -/
theorem integrableOn_smoothPosPart_mul_density {Ξ Z U : Type*} [NormedAddCommGroup Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [NormedAddCommGroup Z]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1]
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {g : U → ℝ} {s : Ξ → Z → U} (hgrowth : GrowthAssump g s)
    (z : Z) (γ : ℝ) (hmeas : Measurable (fun ξ ↦ g (s ξ z)))
    (ω : Lp Ξ q' μ) (ρt : Lp ℝ q μ) :
    IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ) * ρt ξ) S_set μ := by
  have h1 : MemLp (fun ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ)) q' (μ.restrict S_set) :=
    memLp_smoothPosPart_comp hSfin hζ hδ hgrowth z γ hmeas ω
  have h2 : MemLp (fun ξ ↦ ρt ξ) q (μ.restrict S_set) := (Lp.memLp ρt).restrict S_set
  exact h1.integrable_mul h2

end GrowthAndIntegrability

/-! ### Smoothed-corrupted objective functional and Rockafellian -/

section SmoothedCorruptedDefs

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]

/-- The smoothed-corrupted objective functional `φ_ε^δ : Z × ℝ → EReal` (eq. (4.6)):
`φ_ε^δ(z, γ) = f₀(z) + γ + κ ∫_{S_set} (g(s(η_ε(ξ), z)) - γ)_{+, δ} ρ_ε(ξ) dμ(ξ)`. -/
noncomputable def smoothedCorruptedObj (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) : EReal :=
  f₀ p.1 + (p.2 : EReal) +
    (κ : EReal) *
      ((∫⁻ ξ in S_set,
        ENNReal.ofReal (smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ_ε ξ) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional formula for `smoothedCorruptedObj`. -/
theorem smoothedCorruptedObj_def (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) :
    smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε p =
      f₀ p.1 + (p.2 : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ in S_set,
            ENNReal.ofReal
              (smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ_ε ξ) ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- The smoothed-corrupted Rockafellian functional `Φ_ε^δ` (eq. (4.10)), parameterized by admissible
perturbation sets `D_t` and `D_tb`. -/
noncomputable def smoothedCorruptedRockafellian (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal :=
  f₀ p.1.1 + (p.1.2 : EReal) +
    (κ : EReal) *
      ((∫⁻ ξ in S_set,
        ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ((η_ε + p.2.2) ξ) p.1.1) - p.1.2) *
            ((ρ_ε + p.2.1) ξ)) ∂μ : ℝ≥0∞) : EReal) +
    ((θ * H p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_t p.2.1 + TauCeti.erealIndicator D_tb p.2.2

/-- Definitional formula for `smoothedCorruptedRockafellian`. -/
theorem smoothedCorruptedRockafellian_def (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p =
      f₀ p.1.1 + (p.1.2 : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ in S_set,
            ENNReal.ofReal
              (smoothPosPart ζ δ (g (s ((η_ε + p.2.2) ξ) p.1.1) - p.1.2) *
                ((ρ_ε + p.2.1) ξ)) ∂μ : ℝ≥0∞) : EReal) +
        ((θ * H p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_t p.2.1 +
          TauCeti.erealIndicator D_tb p.2.2 := by
  rfl

/-- When `0 ∈ D_t`, `0 ∈ D_tb`, and `H (0, 0) = 0`, `smoothedCorruptedRockafellian` is a
Rockafellian for `smoothedCorruptedObj` anchored at `(0, 0)`. -/
theorem isRockafellian_smoothedCorruptedRockafellian {μ : Measure Ξ} {q q' : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {ρ_ε : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)}
    (h0t : (0 : Lp ℝ q μ) ∈ D_t) (h0tb : (0 : Lp Ξ q' μ) ∈ D_tb) (hH0 : H (0, 0) = 0) :
    IsRockafellian (smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε)
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb)
      (0, 0) := by
  rw [isRockafellian_iff]
  intro p
  rw [smoothedCorruptedRockafellian_def, smoothedCorruptedObj_def,
    add_zero, add_zero, hH0, mul_zero, EReal.coe_zero, add_zero,
    TauCeti.erealIndicator_of_mem h0t, add_zero, TauCeti.erealIndicator_of_mem h0tb, add_zero]

end SmoothedCorruptedDefs

end Papers.arxiv_2604_00226
