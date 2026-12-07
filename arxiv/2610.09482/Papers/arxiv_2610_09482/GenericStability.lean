module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriel Lacerda, "Typical expansive measures for
infinite-dimensional maps", arXiv:2610.09482 (v1), https://arxiv.org/abs/2610.09482. Original paper
copyright (c) 2026 Gabriel Lacerda, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Topological.MeasureExpansive.Genericity
public import PaperLib.Dynamics.Topological.MeasureExpansive.TopologicalStability
public import Papers.arxiv_2610_09482.ShiftExpansiveness

/-!
# Generic Measure-Expansiveness, POTP, and Topologically Stable Measures on the Hilbert Cube

This module formalizes the generic measure-expansivity criterion for compact metric homeomorphisms,
its specialization to a canonical dense $G_\delta$ set
$\mathcal{D} \subseteq \mathcal{M}(\mathbf{Q})$ of expansive probability measures for the Hilbert
cube shift $\sigma : \mathbf{Q} \simeq_t \mathbf{Q}$, explicit coordinate-zero pseudo-orbit
shadowing and the pseudo-orbit tracing property (POTP) for $\sigma$ and general compact metric
bilateral shifts, and topological stability of every expansive measure in $\mathcal{D}$.

Specifically, we prove:
1. Full-support sufficient condition for generic measure-expansivity on compact metric Borel spaces
   (`Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_of_exists_fullSupport_probMeasure`,
   `exists_dense_isGδ_expansiveMeasures_of_exists_fullSupport_probMeasure`,
   and their
   direct probability-measure binder forms), together with identity-of-indiscernibles for
   Prokhorov's one-sided distance (`Papers.«arxiv-2610.09482».prokhorovOneSidedDist_eq_zero_iff`).
2. Dense-$G_\delta$ measure-expansiveness of the Hilbert cube shift $\sigma$ witnessed by
   $\mathcal{D} = \mathcal{E}_{1 / 4}(\sigma)$
   (`Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet`,
   `Papers.«arxiv-2610.09482».hilbertCubeLebesgue_mem_hilbertCubeDenseExpansiveSet`,
   `Papers.«arxiv-2610.09482».dense_hilbertCubeDenseExpansiveSet`,
   `Papers.«arxiv-2610.09482».isGδ_hilbertCubeDenseExpansiveSet`,
   `Papers.«arxiv-2610.09482».isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet`,
   `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_hilbertCubeShift`,
   `Papers.«arxiv-2610.09482».exists_dense_isGδ_expansiveMeasures_hilbertCubeShift`).
3. Explicit coordinate-zero shadowing $\eta_k = \xi^{(k)}_0$ for closed-threshold
   $\delta$-pseudo-orbits on $K^{\mathbb{Z}}$ over any compact metric space $K$
   (`Papers.«arxiv-2610.09482».twoSidedShift_exists_pos_closedShadowedBy_coordZero`) and on the
   Hilbert cube
   $\mathbf{Q}$
   (`Papers.«arxiv-2610.09482».hilbertCubeShift_exists_pos_closedShadowedBy_coordZero`), implying
   topological POTP (`Papers.«arxiv-2610.09482».hasPseudoOrbitTracing_hilbertCubeShift`) and POTP in
   measure
   (`Papers.«arxiv-2610.09482».hasMeasurePseudoOrbitTracing_hilbertCubeShift`).
4. Topological stability of every expansive Borel measure for $\sigma$
   (`IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift`),
   of every measure
   in $\mathcal{D}$
   (`Papers.«arxiv-2610.09482».isTopologicallyStableMeasure_of_mem_hilbertCubeDenseExpansiveSet`),
   of $\mathfrak{L}$ and Oxtoby–Ulam product measures $\mathfrak{N} = \nu^{\mathbb{Z}}$, and the
   combined dense-$G_\delta$ generic expansivity and topological stability theorem on $\mathbf{Q}$
   (`exists_dense_isGδ_expansive_and_topologicallyStable_hilbertCubeShift`).

## Main declarations

- `Papers.«arxiv-2610.09482».prokhorovOneSidedDist_eq_zero_iff`,
  `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_of_probMeasure_support_eq_univ`,
  `Papers.«arxiv-2610.09482».exists_dense_isGδ_expansiveMeasures_of_probMeasure_support_eq_univ`,
  `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_of_exists_fullSupport_probMeasure`,
  `exists_dense_isGδ_expansiveMeasures_of_exists_fullSupport_probMeasure`.
- `Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».hilbertCubeLebesgue_mem_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».dense_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isGδ_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».exists_dense_isGδ_expansiveMeasures_hilbertCubeShift`.
- `Papers.«arxiv-2610.09482».twoSidedShift_exists_pos_closedShadowedBy_coordZero`,
  `Papers.«arxiv-2610.09482».hilbertCubeShift_exists_pos_closedShadowedBy_coordZero`,
  `Papers.«arxiv-2610.09482».hasPseudoOrbitTracing_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».hasMeasurePseudoOrbitTracing_hilbertCubeShift`.
-
  `IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».isTopologicallyStableMeasure_of_mem_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isTopologicallyStableMeasure_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.isTopologicallyStableMeasure_hilbertCubeShift_product`,
  `exists_dense_isGδ_expansive_and_topologicallyStable_hilbertCubeShift`.

## Source correspondence

Corresponds to Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*,
`arXiv:2610.09482v1`:

- Section 1 and Section 2, Theorem B
  (`\label{thm:full-support-expansive-measures-imply-densely-measure-expansive}` and
  `\label{eq:prohorov-metric-definition}`):
  `Papers.«arxiv-2610.09482».prokhorovOneSidedDist_eq_zero_iff`,
  `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_of_probMeasure_support_eq_univ`,
  `Papers.«arxiv-2610.09482».exists_dense_isGδ_expansiveMeasures_of_probMeasure_support_eq_univ`,
  `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_of_exists_fullSupport_probMeasure`,
  `exists_dense_isGδ_expansiveMeasures_of_exists_fullSupport_probMeasure`.
- Section 1 and Section 2, Corollary 1 (`\label{coro:dense_set_expansive_measures}`):
  `Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».hilbertCubeLebesgue_mem_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».dense_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isGδ_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isDenselyMeasureExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».exists_dense_isGδ_expansiveMeasures_hilbertCubeShift`.
- Section 2, Proposition 2.1 (POTP of $\sigma : \mathbf{Q} \to \mathbf{Q}$) and Remark 2.3:
  `Papers.«arxiv-2610.09482».twoSidedShift_exists_pos_closedShadowedBy_coordZero`,
  `Papers.«arxiv-2610.09482».hilbertCubeShift_exists_pos_closedShadowedBy_coordZero`,
  `Papers.«arxiv-2610.09482».hasPseudoOrbitTracing_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».hasMeasurePseudoOrbitTracing_hilbertCubeShift`.
- Section 1 and Section 2, Corollary 2 (`\label{coro:dense_topologically_stable_measures}`):
  `IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».isTopologicallyStableMeasure_of_mem_hilbertCubeDenseExpansiveSet`,
  `Papers.«arxiv-2610.09482».isTopologicallyStableMeasure_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.isTopologicallyStableMeasure_hilbertCubeShift_product`,
  `exists_dense_isGδ_expansive_and_topologicallyStable_hilbertCubeShift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09482

open Dynamics PaperLib.Dynamics Set Filter Topology MeasureTheory
open scoped Papers.arxiv_2610_09482 ENNReal unitInterval

/-! ### Section 1: Full-Support Generic Measure-Expansiveness on Compact Metric Spaces -/

section FullSupportGenericity

/-- On a metric Borel space, Prokhorov's one-sided distance vanishes between two Borel probability
measures `μ, ν` if and only if `μ = ν`. -/
theorem prokhorovOneSidedDist_eq_zero_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : MeasureTheory.ProbabilityMeasure X) :
    prokhorovOneSidedDist (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure X) = 0 ↔
      μ = ν := by
  rw [prokhorovOneSidedDist_eq_dist_levyProkhorov, dist_eq_zero]
  exact MeasureTheory.LevyProkhorov.toMeasure_injective.eq_iff.symm

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric Borel space, any self-homeomorphism `f : X ≃ₜ X` admitting a Borel
probability measure `μ` of full topological support (`μ.support = Set.univ`) with respect to which
`f` is measure-expansive is densely measure-expansive. -/
theorem isDenselyMeasureExpansive_of_probMeasure_support_eq_univ {f : X ≃ₜ X}
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    (hsupp : μ.support = Set.univ) (hexp : IsMeasureExpansive f μ) :
    IsDenselyMeasureExpansive f :=
  isDenselyMeasureExpansive_of_support_eq_univ hsupp hexp

/-- On a compact metric Borel space, if `f : X ≃ₜ X` admits a Borel probability measure `μ` with
`μ.support = Set.univ` and `IsMeasureExpansive f μ`, then `Dynamics.expansiveProbLocus f` contains
a dense $G_\delta$ subset of `MeasureTheory.ProbabilityMeasure X` in the weak* topology. -/
theorem exists_dense_isGδ_expansiveMeasures_of_probMeasure_support_eq_univ {f : X ≃ₜ X}
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    (hsupp : μ.support = Set.univ) (hexp : IsMeasureExpansive f μ) :
    ∃ D : Set (MeasureTheory.ProbabilityMeasure X),
      Dense D ∧ IsGδ D ∧ D ⊆ expansiveProbLocus f :=
  exists_dense_isGDelta_subset_expansiveProbLocus_of_support_eq_univ hsupp hexp

/-- On a compact metric Borel space, if there exists an expansive Borel probability measure for
`f : X ≃ₜ X` with full topological support, then `f` is densely measure-expansive. -/
theorem isDenselyMeasureExpansive_of_exists_fullSupport_probMeasure {f : X ≃ₜ X}
    (h : ∃ μ : MeasureTheory.ProbabilityMeasure X,
      (μ : MeasureTheory.Measure X).support = Set.univ ∧
      IsMeasureExpansive f (μ : MeasureTheory.Measure X)) :
    IsDenselyMeasureExpansive f := by
  obtain ⟨μ, hsupp, hexp⟩ := h
  exact isDenselyMeasureExpansive_of_probMeasure_support_eq_univ hsupp hexp

/-- On a compact metric Borel space, if there exists an expansive Borel probability measure for
`f : X ≃ₜ X` with full topological support, then the set of expansive Borel probability measures
for `f` contains a dense $G_\delta$ subset of `MeasureTheory.ProbabilityMeasure X`. -/
theorem exists_dense_isGδ_expansiveMeasures_of_exists_fullSupport_probMeasure {f : X ≃ₜ X}
    (h : ∃ μ : MeasureTheory.ProbabilityMeasure X,
      (μ : MeasureTheory.Measure X).support = Set.univ ∧
      IsMeasureExpansive f (μ : MeasureTheory.Measure X)) :
    ∃ D : Set (MeasureTheory.ProbabilityMeasure X),
      Dense D ∧ IsGδ D ∧ D ⊆ expansiveProbLocus f := by
  obtain ⟨μ, hsupp, hexp⟩ := h
  exact exists_dense_isGδ_expansiveMeasures_of_probMeasure_support_eq_univ hsupp hexp

end FullSupportGenericity

/-! ### Section 2: Canonical Dense $G_\delta$ Set of Expansive Measures on the Hilbert Cube -/

section HilbertCubeGenericity

attribute [local instance] hilbertCubeMetricSpace

/-- The canonical dense $G_\delta$ subset
$\mathcal{D} \coloneqq \mathcal{E}_{1 / 4}(\sigma) \subseteq \mathcal{M}(\mathbf{Q})$ of Borel
probability measures on the Hilbert cube `ℤ → unitInterval` that are `(1 / 4)`-expansive for
`Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
noncomputable def hilbertCubeDenseExpansiveSet :
    Set (MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)) :=
  expansiveProbLocusWith (1 / 4) hilbertCubeShift

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet`. -/
lemma hilbertCubeDenseExpansiveSet_def :
    hilbertCubeDenseExpansiveSet = expansiveProbLocusWith (1 / 4) hilbertCubeShift := rfl

@[simp, grind =]
lemma mem_hilbertCubeDenseExpansiveSet_iff
    {μ : MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)} :
    μ ∈ hilbertCubeDenseExpansiveSet ↔
      IsMeasureExpansiveWith (1 / 4) hilbertCubeShift
        (μ : MeasureTheory.Measure (ℤ → unitInterval)) :=
  Iff.rfl

/-- The product Lebesgue probability measure `Papers.«arxiv-2610.09482».hilbertCubeLebesgue` belongs
to
`Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet`. -/
theorem hilbertCubeLebesgue_mem_hilbertCubeDenseExpansiveSet :
    (⟨hilbertCubeLebesgue, inferInstance⟩ :
      MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)) ∈ hilbertCubeDenseExpansiveSet :=
  mem_hilbertCubeDenseExpansiveSet_iff.mpr
    (isMeasureExpansiveWith_hilbertCubeShift_lebesgue (by norm_num) (by norm_num))

/-- `Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet` is dense in
`MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)` with respect to the weak* topology. -/
theorem dense_hilbertCubeDenseExpansiveSet : Dense hilbertCubeDenseExpansiveSet := by
  rw [hilbertCubeDenseExpansiveSet_def]
  exact dense_expansiveProbLocusWith_of_support_eq_univ support_hilbertCubeLebesgue
    (isMeasureExpansiveWith_hilbertCubeShift_lebesgue (by norm_num) (by norm_num))

/-- `Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet` is a $G_\delta$ subset of
`MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)` in the weak* topology. -/
theorem isGδ_hilbertCubeDenseExpansiveSet : IsGδ hilbertCubeDenseExpansiveSet := by
  rw [hilbertCubeDenseExpansiveSet_def]
  exact isGDelta_expansiveProbLocusWith (1 / 4) hilbertCubeShift

/-- Every probability measure in `Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet` is an
expansive measure
for `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet :
    ∀ μ ∈ hilbertCubeDenseExpansiveSet,
      IsMeasureExpansive hilbertCubeShift (μ : MeasureTheory.Measure (ℤ → unitInterval)) :=
  fun _ hμ ↦ ⟨1 / 4, mem_hilbertCubeDenseExpansiveSet_iff.mp hμ⟩

/-- The shift homeomorphism `Papers.«arxiv-2610.09482».hilbertCubeShift` on the Hilbert cube `ℤ →
unitInterval` is
densely measure-expansive. -/
theorem isDenselyMeasureExpansive_hilbertCubeShift :
    IsDenselyMeasureExpansive hilbertCubeShift :=
  isDenselyMeasureExpansive_of_probMeasure_support_eq_univ support_hilbertCubeLebesgue
    isMeasureExpansive_hilbertCubeShift_lebesgue

/-- There exists a dense $G_\delta$ subset `D` of
`MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)` (with respect to the weak* topology) every
member of which is an expansive probability measure for
`Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem exists_dense_isGδ_expansiveMeasures_hilbertCubeShift :
    ∃ D : Set (MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)),
      Dense D ∧ IsGδ D ∧
      ∀ μ ∈ D, IsMeasureExpansive hilbertCubeShift
        (μ : MeasureTheory.Measure (ℤ → unitInterval)) :=
  ⟨hilbertCubeDenseExpansiveSet, dense_hilbertCubeDenseExpansiveSet,
    isGδ_hilbertCubeDenseExpansiveSet, isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet⟩

end HilbertCubeGenericity

/-! ### Section 3: Explicit Coordinate-Zero Shadowing and POTP on the Hilbert Cube -/

section PseudoOrbitTracingShift

private lemma exists_nat_diam_tail_lt_compact (K : Type*) [PseudoMetricSpace K] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) < ε := by
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmul : Tendsto (fun N : ℕ ↦ (Metric.diam (Set.univ : Set K) * 2) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeom.const_mul (Metric.diam (Set.univ : Set K) * 2)
  have htend : Tendsto (fun N : ℕ ↦ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N))
      atTop (𝓝 0) := hmul.congr fun N ↦ by rw [one_div, inv_pow]; ring
  exact ((tendsto_order.mp htend).2 ε hε).exists

section GeneralCompactShiftShadowing

variable (K : Type*) [MetricSpace K] [CompactSpace K]

attribute [local instance] shiftWeightedMetricSpace

private lemma dist_coord_step_le {δ : ℝ} {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (k i : ℤ) :
    dist (ξ k (i + 1)) (ξ (k + 1) i) ≤ δ * (2 : ℝ) ^ i.natAbs := by
  have hdiv : dist (twoSidedShift K (ξ k) i) (ξ (k + 1) i) / (2 : ℝ) ^ i.natAbs ≤ δ :=
    (div_two_pow_le_shiftWeightedDist (twoSidedShift K (ξ k)) (ξ (k + 1)) i).trans
      (isClosedPseudoOrbit_iff.mp hξ k)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i.natAbs := by positivity
  have hmul := mul_le_mul_of_nonneg_right hdiv hpos.le
  rwa [div_mul_cancel₀ _ hpos.ne', twoSidedShift_apply] at hmul

private lemma dist_coord_nonneg {δ : ℝ} {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (m : ℕ) (k : ℤ) :
    dist (ξ (k + (m : ℤ)) 0) (ξ k (m : ℤ)) ≤ δ * ((2 : ℝ) ^ m - 1) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h1 := ih (k + 1)
    have h2 : dist (ξ k ((m : ℤ) + 1)) (ξ (k + 1) (m : ℤ)) ≤ δ * (2 : ℝ) ^ m := by
      simpa only [Int.natAbs_natCast] using dist_coord_step_le K hξ k (m : ℤ)
    rw [show k + ((m + 1 : ℕ) : ℤ) = (k + 1) + (m : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]
    calc dist (ξ ((k + 1) + (m : ℤ)) 0) (ξ k ((m : ℤ) + 1))
        ≤ dist (ξ ((k + 1) + (m : ℤ)) 0) (ξ (k + 1) (m : ℤ)) +
            dist (ξ (k + 1) (m : ℤ)) (ξ k ((m : ℤ) + 1)) := dist_triangle _ _ _
      _ ≤ δ * ((2 : ℝ) ^ m - 1) + δ * (2 : ℝ) ^ m := by
          rw [dist_comm (ξ (k + 1) (m : ℤ))]; exact add_le_add h1 h2
      _ = δ * ((2 : ℝ) ^ (m + 1) - 1) := by rw [pow_succ]; ring

private lemma dist_coord_neg {δ : ℝ} {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (m : ℕ) (k : ℤ) :
    dist (ξ (k - (m : ℤ)) 0) (ξ k (-(m : ℤ))) ≤ 2 * δ * ((2 : ℝ) ^ m - 1) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h1 := ih (k - 1)
    have h2 : dist (ξ (k - 1) (-(m : ℤ))) (ξ k (-((m + 1 : ℕ) : ℤ))) ≤ 2 * δ * (2 : ℝ) ^ m := by
      have hstep := dist_coord_step_le K hξ (k - 1) (-((m + 1 : ℕ) : ℤ))
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega, show k - 1 + 1 = k by omega,
        show (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 by omega, pow_succ] at hstep
      linarith
    rw [show k - ((m + 1 : ℕ) : ℤ) = (k - 1) - (m : ℤ) by omega]
    calc dist (ξ ((k - 1) - (m : ℤ)) 0) (ξ k (-((m + 1 : ℕ) : ℤ)))
        ≤ dist (ξ ((k - 1) - (m : ℤ)) 0) (ξ (k - 1) (-(m : ℤ))) +
            dist (ξ (k - 1) (-(m : ℤ))) (ξ k (-((m + 1 : ℕ) : ℤ))) := dist_triangle _ _ _
      _ ≤ 2 * δ * ((2 : ℝ) ^ m - 1) + 2 * δ * (2 : ℝ) ^ m := add_le_add h1 h2
      _ = 2 * δ * ((2 : ℝ) ^ (m + 1) - 1) := by rw [pow_succ]; ring

private lemma dist_coord_div_two_pow_le_two_mul {δ : ℝ} (hδ : 0 ≤ δ) {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (k i : ℤ) :
    dist (ξ (i + k) 0) (ξ k i) / (2 : ℝ) ^ i.natAbs ≤ 2 * δ := by
  set m : ℕ := i.natAbs
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpos]
  rcases Int.natAbs_eq i with hi | hi
  · rw [show i = (m : ℤ) from hi, add_comm (m : ℤ) k]
    have h := dist_coord_nonneg K hξ m k
    have hd : 0 ≤ δ * (2 : ℝ) ^ m := mul_nonneg hδ hpos.le
    linarith
  · rw [show i = -(m : ℤ) from hi, show -(m : ℤ) + k = k - (m : ℤ) by omega]
    linarith [dist_coord_neg K hξ m k]

/-- **Explicit coordinate-zero shadowing on compact weighted shifts**: for any compact metric space
`K` (equipping `ℤ → K` with `Dynamics.shiftWeightedMetricSpace K`) and every `ε > 0`, there exists
`δ > 0` such that every closed-threshold `δ`-pseudo-orbit `ξ : ℤ → (ℤ → K)` of `twoSidedShift K` is
closed-threshold `ε`-shadowed by the explicit point `k ↦ ξ k 0`. -/
theorem twoSidedShift_exists_pos_closedShadowedBy_coordZero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℤ → ℤ → K,
      IsClosedPseudoOrbit (twoSidedShift K) δ ξ →
        IsClosedShadowedBy (twoSidedShift K) ε (fun k ↦ ξ k 0) ξ := by
  obtain ⟨N, hN⟩ := exists_nat_diam_tail_lt_compact K (half_pos hε)
  let W : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  let δ : ℝ := ε / (4 * (W.card : ℝ))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ isClosedShadowedBy_iff.mpr fun k ↦ ?_⟩
  have hsum_le :
      (∑ i ∈ W, dist (((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) i) (ξ k i) / (2 : ℝ) ^ i.natAbs) ≤
        ε / 2 := by
    calc ∑ i ∈ W, dist (((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) i) (ξ k i) / (2 : ℝ) ^ i.natAbs
        = ∑ i ∈ W, dist (ξ (i + k) 0) (ξ k i) / (2 : ℝ) ^ i.natAbs :=
          Finset.sum_congr rfl fun i _ ↦ by rw [twoSidedShift_zpow_apply]
      _ ≤ ∑ _i ∈ W, (2 * δ) := Finset.sum_le_sum fun i _ ↦
          dist_coord_div_two_pow_le_two_mul K hδ_pos.le hξ k i
      _ = (W.card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ε / 2 := by dsimp only [δ]; field_simp [hW_pos.ne']; ring
  have hsplit := shiftWeightedDist_le_sum_Icc_add_tail
    ((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) (ξ k) N
  change shiftWeightedDist ((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) (ξ k) ≤ ε
  linarith

end GeneralCompactShiftShadowing

section HilbertCubePOTP

attribute [local instance] hilbertCubeMetricSpace

/-- **Explicit coordinate-zero shadowing on the Hilbert cube**: for every `ε > 0`, there exists
`δ > 0` such that every closed-threshold `δ`-pseudo-orbit `ξ : ℤ → (ℤ → unitInterval)` of
`Papers.«arxiv-2610.09482».hilbertCubeShift` is closed-threshold `ε`-shadowed by the point `k ↦ ξ k
0`. -/
theorem hilbertCubeShift_exists_pos_closedShadowedBy_coordZero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℤ → ℤ → unitInterval,
      IsClosedPseudoOrbit hilbertCubeShift δ ξ →
        IsClosedShadowedBy hilbertCubeShift ε (fun k ↦ ξ k 0) ξ :=
  twoSidedShift_exists_pos_closedShadowedBy_coordZero unitInterval hε

/-- The shift homeomorphism `Papers.«arxiv-2610.09482».hilbertCubeShift` on the Hilbert cube `ℤ →
unitInterval`
satisfies the two-sided pseudo-orbit tracing property (`Dynamics.HasPseudoOrbitTracing`). -/
theorem hasPseudoOrbitTracing_hilbertCubeShift : HasPseudoOrbitTracing hilbertCubeShift :=
  hasPseudoOrbitTracing_iff.mpr fun _ hε ↦
    let ⟨δ, hδ, hshad⟩ := hilbertCubeShift_exists_pos_closedShadowedBy_coordZero hε
    ⟨δ, hδ, fun ξ hξ ↦ isClosedShadowed_iff.mpr ⟨fun k ↦ ξ k 0, hshad ξ hξ⟩⟩

/-- Every Borel measure `μ` on the Hilbert cube `ℤ → unitInterval` satisfies the pseudo-orbit
tracing property in measure (`Dynamics.HasMeasurePseudoOrbitTracing`) with respect to
`Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem hasMeasurePseudoOrbitTracing_hilbertCubeShift
    (μ : MeasureTheory.Measure (ℤ → unitInterval)) :
    HasMeasurePseudoOrbitTracing hilbertCubeShift μ :=
  hasPseudoOrbitTracing_hilbertCubeShift.hasMeasurePseudoOrbitTracing μ

end HilbertCubePOTP

end PseudoOrbitTracingShift

/-! ### Section 4: Topologically Stable Measures on the Hilbert Cube -/

section HilbertCubeStability

attribute [local instance] hilbertCubeMetricSpace

/-- Every expansive Borel measure `μ` for `Papers.«arxiv-2610.09482».hilbertCubeShift` on `ℤ →
unitInterval` is a
topologically stable measure for `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift
    {μ : MeasureTheory.Measure (ℤ → unitInterval)} (hexp : IsMeasureExpansive hilbertCubeShift μ) :
    IsTopologicallyStableMeasure hilbertCubeShift μ :=
  hexp.isTopologicallyStableMeasure_of_hasPseudoOrbitTracing hasPseudoOrbitTracing_hilbertCubeShift

/-- Every probability measure in the canonical dense $G_\delta$ set
`Papers.«arxiv-2610.09482».hilbertCubeDenseExpansiveSet` is a topologically stable measure for
`Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem isTopologicallyStableMeasure_of_mem_hilbertCubeDenseExpansiveSet :
    ∀ μ ∈ hilbertCubeDenseExpansiveSet,
      IsTopologicallyStableMeasure hilbertCubeShift
        (μ : MeasureTheory.Measure (ℤ → unitInterval)) :=
  fun μ hμ ↦
    IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift
      (isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet μ hμ)

/-- The product Lebesgue probability measure `Papers.«arxiv-2610.09482».hilbertCubeLebesgue` is
topologically stable
with respect to `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem isTopologicallyStableMeasure_hilbertCubeShift_lebesgue :
    IsTopologicallyStableMeasure hilbertCubeShift hilbertCubeLebesgue :=
  IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift
    isMeasureExpansive_hilbertCubeShift_lebesgue

/-- For any Oxtoby–Ulam good measure `ν` on `unitInterval`, the induced product probability measure
`Papers.«arxiv-2610.09482».hilbertCubeProductMeasure ν` is topologically stable with respect to
`Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem IsGoodIntervalMeasure.isTopologicallyStableMeasure_hilbertCubeShift_product
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    IsTopologicallyStableMeasure hilbertCubeShift (hilbertCubeProductMeasure ν) :=
  IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift
    hν.isMeasureExpansive_hilbertCubeShift_product

/-- **Generic expansiveness and topological stability on the Hilbert cube**: there exists a dense
$G_\delta$ subset `D` of `MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)` (with respect to the
weak* topology) every member of which is simultaneously an expansive measure and a topologically
stable measure for `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem exists_dense_isGδ_expansive_and_topologicallyStable_hilbertCubeShift :
    ∃ D : Set (MeasureTheory.ProbabilityMeasure (ℤ → unitInterval)),
      Dense D ∧ IsGδ D ∧
      ∀ μ ∈ D,
        IsMeasureExpansive hilbertCubeShift (μ : MeasureTheory.Measure (ℤ → unitInterval)) ∧
        IsTopologicallyStableMeasure hilbertCubeShift
          (μ : MeasureTheory.Measure (ℤ → unitInterval)) :=
  ⟨hilbertCubeDenseExpansiveSet, dense_hilbertCubeDenseExpansiveSet,
    isGδ_hilbertCubeDenseExpansiveSet, fun μ hμ ↦
      ⟨isMeasureExpansive_of_mem_hilbertCubeDenseExpansiveSet μ hμ,
        isTopologicallyStableMeasure_of_mem_hilbertCubeDenseExpansiveSet μ hμ⟩⟩

end HilbertCubeStability

end Papers.arxiv_2610_09482
