module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2603_10483.RefractorProps

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Closedness, Measurability, and Limit Inclusions of the Trace Mapping

This module formalizes the second half of Section 3.3 (*Properties of the refractor*) of Feida
Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of Energy in Negative Refractive
Index Material*, `arXiv:2603.10483v1`, proving closedness of traces of closed/compact/singleton
target sets (`Lemma 3.5`), the complement, union, almost-everywhere disjointness, and
Lebesgue-measurable $\sigma$-algebra properties of $\mathcal{T}_{\mathcal{R}}$ (`Lemma 3.6`),
and limit stability of near-field refractors together with the upper and lower limit inclusions for
$\mathcal{T}_{\mathcal{R}_k}$ (`Lemma 3.9`) across both regimes $\kappa < -1$ and
$-1 < \kappa < 0$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.10483».exists_pos_lower_bound_of_isNearFieldRefractorLtNegOne`,
  `Papers.«arxiv-2603.10483».exists_pos_lower_bound_of_isNearFieldRefractorGtNegOne`: uniform
  positive lower bound $C > 0$ on $\overline{\Omega}$ for any single near-field refractor.
* `Papers.«arxiv-2603.10483».isClosed_traceMapLtNegOne_of_isClosed`,
  `Papers.«arxiv-2603.10483».isClosed_traceMapLtNegOne_of_isCompact`,
  `Papers.«arxiv-2603.10483».isClosed_traceMapLtNegOne_singleton`,
  `Papers.«arxiv-2603.10483».isClosed_traceMapGtNegOne_of_isClosed`,
  `Papers.«arxiv-2603.10483».isClosed_traceMapGtNegOne_of_isCompact`,
  `Papers.«arxiv-2603.10483».isClosed_traceMapGtNegOne_singleton`: closedness of
  $\mathcal{T}_{\mathcal{R}}(F)$ for closed/compact $F$ and singletons $\{P\}$ (`Lemma 3.5`).
* `Papers.«arxiv-2603.10483».compl_traceMapLtNegOne_subset`,
  `Papers.«arxiv-2603.10483».compl_traceMapGtNegOne_subset`,
  `Papers.«arxiv-2603.10483».traceMapLtNegOne_inter_subset_singularSet_of_disjoint`,
  `Papers.«arxiv-2603.10483».traceMapGtNegOne_inter_subset_singularSet_of_disjoint`,
  `Papers.«arxiv-2603.10483».traceMeasurableSpaceLtNegOne`,
  `Papers.«arxiv-2603.10483».traceMeasurableSpaceGtNegOne`,
  `Papers.«arxiv-2603.10483».borel_le_traceMeasurableSpaceLtNegOne`,
  `Papers.«arxiv-2603.10483».borel_le_traceMeasurableSpaceGtNegOne`,
  `Papers.«arxiv-2603.10483».nullMeasurableSet_traceMapLtNegOne_of_measurableSet`,
  `Papers.«arxiv-2603.10483».nullMeasurableSet_traceMapGtNegOne_of_measurableSet`: trace set
  identities, null overlap on disjoint sets, and the $\sigma$-algebra $\mathcal{M}$ containing all
  Borel sets (`Lemma 3.6`).
* `Papers.«arxiv-2603.10483».isNearFieldRefractorLtNegOne_of_tendsto`,
  `Papers.«arxiv-2603.10483».isNearFieldRefractorGtNegOne_of_tendsto`,
  `Papers.«arxiv-2603.10483».limsup_traceMapLtNegOne_subset`,
  `Papers.«arxiv-2603.10483».limsup_traceMapGtNegOne_subset`,
  `Papers.«arxiv-2603.10483».traceMapLtNegOne_subset_liminf_union_singularSet`,
  `Papers.«arxiv-2603.10483».traceMapGtNegOne_subset_liminf_union_singularSet`: limit refractor
  theorem and `limsup` / `liminf` trace inclusions (`Lemma 3.9`).

## Source correspondence

* `Lemma 3.5`: `isClosed_traceMapLtNegOne_singleton`, `isClosed_traceMapGtNegOne_singleton`,
  `isClosed_traceMapLtNegOne_of_isCompact`, `isClosed_traceMapGtNegOne_of_isCompact`.
* `Lemma 3.6`: `compl_traceMapLtNegOne_subset`, `compl_traceMapGtNegOne_subset`,
  `traceMapLtNegOne_iUnion`, `traceMapGtNegOne_iUnion`,
  `measure_traceMapLtNegOne_inter_eq_zero_of_disjoint`,
  `measure_traceMapGtNegOne_inter_eq_zero_of_disjoint`,
  `traceMeasurableSpaceLtNegOne`, `traceMeasurableSpaceGtNegOne`,
  `borel_le_traceMeasurableSpaceLtNegOne`, `borel_le_traceMeasurableSpaceGtNegOne`,
  `nullMeasurableSet_traceMapLtNegOne_of_measurableSet`,
  `nullMeasurableSet_traceMapGtNegOne_of_measurableSet`.
* `Lemma 3.9`: `isNearFieldRefractorLtNegOne_of_tendsto`,
  `isNearFieldRefractorGtNegOne_of_tendsto`, `limsup_traceMapLtNegOne_subset`,
  `limsup_traceMapGtNegOne_subset`, `traceMapLtNegOne_subset_liminf_union_singularSet`,
  `traceMapGtNegOne_subset_liminf_union_singularSet`,
  `isNearFieldRefractorLtNegOne_of_tendstoUniformlyOn`,
  `isNearFieldRefractorGtNegOne_of_tendstoUniformlyOn`.

## Formalization notes

None in `Lemma 3.5`, `Lemma 3.6`, or `Lemma 3.9`; `Lemma 3.9` relies on the
repaired supporting-oval bounds from `Papers.«arxiv-2603.10483».RefractorProps`.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Uniform positive lower bound and basic set algebra of `traceMap` -/

private lemma isCompact_closure_sphere {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    IsCompact (closure Ω) :=
  isClosed_closure.isCompact

private lemma tendsto_of_lipschitzOnWith_closure {n : ℕ} {L : ℝ≥0}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hlip : LipschitzOnWith L ρ (closure Ω))
    {x : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx_mem : ∀ k, x k ∈ closure Ω) (hx₀ : x₀ ∈ closure Ω)
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ ρ (x k)) atTop (𝓝 (ρ x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdist : Tendsto (fun k ↦ (L : ℝ) * dist (x k) x₀) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul (L : ℝ)
  refine (hdist.eventually (gt_mem_nhds hε)).mono fun k hk ↦ ?_
  exact (hlip.dist_le_mul (x k) (hx_mem k) x₀ hx₀).trans_lt hk

/-- Every near-field refractor $\rho$ for $\kappa < -1$ under `AdmissibleDomainsLtNegOne` attains a
strictly positive uniform lower bound $C_1 > 0$ on the compact set $\overline{\Omega}$. -/
theorem exists_pos_lower_bound_of_isNearFieldRefractorLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    ∃ C₁ > 0, ∀ x ∈ closure Ω, C₁ ≤ ρ x := by
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleLtNegOne hadm
  have hne : (closure Ω).Nonempty :=
    (((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.1).closure
  obtain ⟨x_min, hx_min, hmin⟩ :=
    (isCompact_closure_sphere Ω).exists_isMinOn hne (hlip_all ρ hρ).continuousOn
  exact ⟨ρ x_min, ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 x_min hx_min).1, hmin⟩

/-- Every near-field refractor $\rho$ for $-1 < \kappa < 0$ under `AdmissibleDomainsGtNegOne`
attains a strictly positive uniform lower bound $C_2 > 0$ on $\overline{\Omega}$. -/
theorem exists_pos_lower_bound_of_isNearFieldRefractorGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    ∃ C₂ > 0, ∀ x ∈ closure Ω, C₂ ≤ ρ x := by
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleGtNegOne hadm
  have hne : (closure Ω).Nonempty :=
    (((admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.1).closure
  obtain ⟨x_min, hx_min, hmin⟩ :=
    (isCompact_closure_sphere Ω).exists_isMinOn hne (hlip_all ρ hρ).continuousOn
  exact ⟨ρ x_min, ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 x_min hx_min).1, hmin⟩

/-- Basic set-theoretic identities for `traceMapLtNegOne`: empty trace, intersection with
$\overline{D}$, monotonicity, and arbitrary union preservation. -/
@[simp]
theorem traceMapLtNegOne_empty {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    traceMapLtNegOne κ Ω D ρ ∅ = ∅ := by
  ext x
  simp

/-- Intersecting the target set $F$ with $\overline{D}$ leaves `traceMapLtNegOne` unchanged. -/
theorem traceMapLtNegOne_inter_closure_eq {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    traceMapLtNegOne κ Ω D ρ (F ∩ closure D) = traceMapLtNegOne κ Ω D ρ F := by
  ext x
  simp only [mem_traceMapLtNegOne_iff, mem_inter_iff, mem_refractorMapLtNegOne_iff]
  tauto

/-- Monotonicity of `traceMapLtNegOne` in the target set $F$. -/
theorem traceMapLtNegOne_mono {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} (h : F₁ ⊆ F₂) :
    traceMapLtNegOne κ Ω D ρ F₁ ⊆ traceMapLtNegOne κ Ω D ρ F₂ := by
  intro x hx
  rcases mem_traceMapLtNegOne_iff.mp hx with ⟨hx_cl, P, hP₁, hP_map⟩
  exact mem_traceMapLtNegOne_iff.mpr ⟨hx_cl, P, h hP₁, hP_map⟩

/-- `traceMapLtNegOne` commutes with indexed unions (`Lemma 3.6(b)`). -/
theorem traceMapLtNegOne_iUnion {ι : Sort*} {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : ι → Set (EuclideanSpace ℝ (Fin n))) :
    traceMapLtNegOne κ Ω D ρ (⋃ i, F i) = ⋃ i, traceMapLtNegOne κ Ω D ρ (F i) := by
  ext x
  simp only [mem_traceMapLtNegOne_iff, mem_iUnion]
  constructor
  · rintro ⟨hx, P, ⟨i, hPi⟩, hP⟩
    exact ⟨i, hx, P, hPi, hP⟩
  · rintro ⟨i, hx, P, hPi, hP⟩
    exact ⟨hx, P, ⟨i, hPi⟩, hP⟩

/-- Empty-set identity for `traceMapGtNegOne`. -/
@[simp]
theorem traceMapGtNegOne_empty {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    traceMapGtNegOne κ Ω D ρ ∅ = ∅ := by
  ext x
  simp

/-- Intersecting the target set $F$ with $\overline{D}$ leaves `traceMapGtNegOne` unchanged. -/
theorem traceMapGtNegOne_inter_closure_eq {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    traceMapGtNegOne κ Ω D ρ (F ∩ closure D) = traceMapGtNegOne κ Ω D ρ F := by
  ext x
  simp only [mem_traceMapGtNegOne_iff, mem_inter_iff, mem_refractorMapGtNegOne_iff]
  tauto

/-- Monotonicity of `traceMapGtNegOne` in the target set $F$. -/
theorem traceMapGtNegOne_mono {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} (h : F₁ ⊆ F₂) :
    traceMapGtNegOne κ Ω D ρ F₁ ⊆ traceMapGtNegOne κ Ω D ρ F₂ := by
  intro x hx
  rcases mem_traceMapGtNegOne_iff.mp hx with ⟨hx_cl, P, hP₁, hP_map⟩
  exact mem_traceMapGtNegOne_iff.mpr ⟨hx_cl, P, h hP₁, hP_map⟩

/-- `traceMapGtNegOne` commutes with indexed unions (`Lemma 3.6(b)`). -/
theorem traceMapGtNegOne_iUnion {ι : Sort*} {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : ι → Set (EuclideanSpace ℝ (Fin n))) :
    traceMapGtNegOne κ Ω D ρ (⋃ i, F i) = ⋃ i, traceMapGtNegOne κ Ω D ρ (F i) := by
  ext x
  simp only [mem_traceMapGtNegOne_iff, mem_iUnion]
  constructor
  · rintro ⟨hx, P, ⟨i, hPi⟩, hP⟩
    exact ⟨i, hx, P, hPi, hP⟩
  · rintro ⟨i, hx, P, hPi, hP⟩
    exact ⟨hx, P, ⟨i, hPi⟩, hP⟩

/-! ### Section 2: Closedness of traces (`Lemma 3.5`) -/

/-- For any closed set $F \subseteq \mathbb{R}^n$, $\mathcal{T}_{\mathcal{R}}(F)$ is closed in
$S^{n-1}$ for a near-field refractor in the regime $\kappa < -1$. -/
theorem isClosed_traceMapLtNegOne_of_isClosed {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hF : IsClosed F) :
    IsClosed (traceMapLtNegOne κ Ω D ρ F) := by
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleLtNegOne hadm
  have hlip := hlip_all ρ hρ
  obtain ⟨C₁, hC₁_pos, hC₁_le⟩ := exists_pos_lower_bound_of_isNearFieldRefractorLtNegOne hadm hρ
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, hD_comp, -⟩
  have hK : IsCompact (F ∩ closure D) := hD_comp.inter_left hF
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hx_mem hx_lim
  have hx_cl : ∀ k, x k ∈ closure Ω := fun k ↦ (mem_traceMapLtNegOne_iff.mp (hx_mem k)).1
  have hx₀_cl : x₀ ∈ closure Ω :=
    isClosed_closure.mem_of_tendsto hx_lim (Eventually.of_forall hx_cl)
  have hρ_lim : Tendsto (fun k ↦ ρ (x k)) atTop (𝓝 (ρ x₀)) :=
    tendsto_of_lipschitzOnWith_closure hlip hx_cl hx₀_cl hx_lim
  have hex : ∀ k, ∃ P ∈ F ∩ closure D, ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ (x k) P b := by
    intro k
    rcases mem_traceMapLtNegOne_iff.mp (hx_mem k) with ⟨-, P, hPF, hP_map⟩
    rcases mem_refractorMapLtNegOne_iff.mp hP_map with ⟨hPD, b, hsupp⟩
    exact ⟨P, ⟨hPF, hPD⟩, b, hsupp⟩
  choose P hP_mem b hsupp using hex
  have hρ_ub : ∀ k, ρ (x k) ≤ r₀ :=
    fun k ↦ ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 (x k) (hx_cl k)).2
  obtain ⟨-, P₀, hP₀_mem, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    exists_subseq_supporting_oval_lt_neg_one hadm hK inter_subset_right hC₁_pos hx_cl hP_mem
      (fun k ↦ hC₁_le (x k) (hx_cl k)) hρ_ub hsupp
  have hsupp₀ : IsSupportingOvalLtNegOne κ Ω ρ x₀ P₀ b₀ :=
    isSupportingOvalLtNegOne_of_tendsto hκ hb₁ hb₂
      (hx_lim.comp hφ_mono.tendsto_atTop) hP_lim hb_lim
      (fun _ _ ↦ tendsto_const_nhds) (hρ_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hsupp (φ j))
  exact mem_traceMapLtNegOne_iff.mpr
    ⟨hx₀_cl, P₀, hP₀_mem.1, mem_refractorMapLtNegOne_iff.mpr ⟨hP₀_mem.2, b₀, hsupp₀⟩⟩

/-- For any compact set $K \subseteq \mathbb{R}^n$, $\mathcal{T}_{\mathcal{R}}(K)$ is closed in
$S^{n-1}$ in the regime $\kappa < -1$. -/
theorem isClosed_traceMapLtNegOne_of_isCompact {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hK : IsCompact K) :
    IsClosed (traceMapLtNegOne κ Ω D ρ K) :=
  isClosed_traceMapLtNegOne_of_isClosed hadm hρ hK.isClosed

/-- Lemma 3.5 for $\kappa < -1$: for any $P \in \mathbb{R}^n$ (in particular
$P \in \overline{D}$), $\mathcal{T}_{\mathcal{R}}(\{P\})$ is closed. -/
theorem isClosed_traceMapLtNegOne_singleton {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (P : EuclideanSpace ℝ (Fin n)) :
    IsClosed (traceMapLtNegOne κ Ω D ρ {P}) :=
  isClosed_traceMapLtNegOne_of_isClosed hadm hρ isClosed_singleton

/-- For any closed set $F \subseteq \mathbb{R}^n$, $\mathcal{T}_{\mathcal{R}}(F)$ is closed in
$S^{n-1}$ for a near-field refractor in the regime $-1 < \kappa < 0$. -/
theorem isClosed_traceMapGtNegOne_of_isClosed {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hF : IsClosed F) :
    IsClosed (traceMapGtNegOne κ Ω D ρ F) := by
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleGtNegOne hadm
  have hlip := hlip_all ρ hρ
  obtain ⟨C₂, hC₂_pos, hC₂_le⟩ := exists_pos_lower_bound_of_isNearFieldRefractorGtNegOne hadm hρ
  have hD_comp := ((admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.1
  have hK : IsCompact (F ∩ closure D) := hD_comp.inter_left hF
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hx_mem hx_lim
  have hx_cl : ∀ k, x k ∈ closure Ω := fun k ↦ (mem_traceMapGtNegOne_iff.mp (hx_mem k)).1
  have hx₀_cl : x₀ ∈ closure Ω :=
    isClosed_closure.mem_of_tendsto hx_lim (Eventually.of_forall hx_cl)
  have hρ_lim : Tendsto (fun k ↦ ρ (x k)) atTop (𝓝 (ρ x₀)) :=
    tendsto_of_lipschitzOnWith_closure hlip hx_cl hx₀_cl hx_lim
  have hex : ∀ k, ∃ P ∈ F ∩ closure D, ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ (x k) P b := by
    intro k
    rcases mem_traceMapGtNegOne_iff.mp (hx_mem k) with ⟨-, P, hPF, hP_map⟩
    rcases mem_refractorMapGtNegOne_iff.mp hP_map with ⟨hPD, b, hsupp⟩
    exact ⟨P, ⟨hPF, hPD⟩, b, hsupp⟩
  choose P hP_mem b hsupp using hex
  have hρ_ub : ∀ k, ρ (x k) ≤ r₀ :=
    fun k ↦ ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 (x k) (hx_cl k)).2
  obtain ⟨-, P₀, hP₀_mem, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    exists_subseq_supporting_oval_gt_neg_one hadm hK inter_subset_right hC₂_pos hP_mem
      (fun k ↦ hC₂_le (x k) (hx_cl k)) hρ_ub hsupp
  have hsupp₀ : IsSupportingOvalGtNegOne κ Ω ρ x₀ P₀ b₀ :=
    isSupportingOvalGtNegOne_of_tendsto κ hb₁ hb₂
      (hx_lim.comp hφ_mono.tendsto_atTop) hP_lim hb_lim
      (fun _ _ ↦ tendsto_const_nhds) (hρ_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hsupp (φ j))
  exact mem_traceMapGtNegOne_iff.mpr
    ⟨hx₀_cl, P₀, hP₀_mem.1, mem_refractorMapGtNegOne_iff.mpr ⟨hP₀_mem.2, b₀, hsupp₀⟩⟩

/-- For any compact set $K \subseteq \mathbb{R}^n$, $\mathcal{T}_{\mathcal{R}}(K)$ is closed in
$S^{n-1}$ in the regime $-1 < \kappa < 0$. -/
theorem isClosed_traceMapGtNegOne_of_isCompact {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hK : IsCompact K) :
    IsClosed (traceMapGtNegOne κ Ω D ρ K) :=
  isClosed_traceMapGtNegOne_of_isClosed hadm hρ hK.isClosed

/-- Lemma 3.5 for $-1 < \kappa < 0$: for any $P \in \mathbb{R}^n$ (in particular
$P \in \overline{D}$), $\mathcal{T}_{\mathcal{R}}(\{P\})$ is closed. -/
theorem isClosed_traceMapGtNegOne_singleton {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (P : EuclideanSpace ℝ (Fin n)) :
    IsClosed (traceMapGtNegOne κ Ω D ρ {P}) :=
  isClosed_traceMapGtNegOne_of_isClosed hadm hρ isClosed_singleton

/-! ### Section 3: Complement inclusion, null overlap, and $\sigma$-algebra (`Lemma 3.6`) -/

/-- Lemma 3.6(a) for $\kappa < -1$: the relative complement
$\overline{\Omega} \setminus \mathcal{T}_{\mathcal{R}}(F)$ is contained in
$\mathcal{T}_{\mathcal{R}}(\overline{D} \setminus F)$, and in fact
$\mathcal{T}_{\mathcal{R}}(\overline{D} \setminus F) = (\overline{\Omega} \setminus
\mathcal{T}_{\mathcal{R}}(F)) \cup (\mathcal{T}_{\mathcal{R}}(\overline{D} \setminus F) \cap
\mathcal{T}_{\mathcal{R}}(F))$. -/
theorem compl_traceMapLtNegOne_subset {n : ℕ} {κ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    closure Ω \ traceMapLtNegOne κ Ω D ρ F ⊆ traceMapLtNegOne κ Ω D ρ (closure D \ F) ∧
      traceMapLtNegOne κ Ω D ρ (closure D \ F) = traceMapLtNegOne κ Ω D ρ Fᶜ ∧
      traceMapLtNegOne κ Ω D ρ Fᶜ =
        (closure Ω \ traceMapLtNegOne κ Ω D ρ F) ∪
          (traceMapLtNegOne κ Ω D ρ Fᶜ ∩ traceMapLtNegOne κ Ω D ρ F) := by
  have hsub : closure Ω \ traceMapLtNegOne κ Ω D ρ F ⊆
      traceMapLtNegOne κ Ω D ρ (closure D \ F) := by
    rintro x ⟨hx_cl, hx_not⟩
    obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).2 x hx_cl
    have hP_map : P ∈ refractorMapLtNegOne κ Ω D ρ x :=
      mem_refractorMapLtNegOne_iff.mpr ⟨hPD, b, hsupp⟩
    have hPF : P ∉ F := fun hPF ↦ hx_not (mem_traceMapLtNegOne_iff.mpr ⟨hx_cl, P, hPF, hP_map⟩)
    exact mem_traceMapLtNegOne_iff.mpr ⟨hx_cl, P, ⟨hPD, hPF⟩, hP_map⟩
  have heq_compl : traceMapLtNegOne κ Ω D ρ (closure D \ F) = traceMapLtNegOne κ Ω D ρ Fᶜ := by
    rw [Set.sdiff_eq, inter_comm, traceMapLtNegOne_inter_closure_eq]
  refine ⟨hsub, heq_compl, Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_cases hxF : x ∈ traceMapLtNegOne κ Ω D ρ F
    · exact Or.inr ⟨hx, hxF⟩
    · exact Or.inl ⟨(mem_traceMapLtNegOne_iff.mp hx).1, hxF⟩
  · rintro x (hx_diff | ⟨hx_c, -⟩)
    · exact heq_compl ▸ hsub hx_diff
    · exact hx_c

/-- Disjoint target sets have traces intersecting only inside `refractorSingularSet Ω ρ`
($\kappa < -1$). -/
theorem traceMapLtNegOne_inter_subset_singularSet_of_disjoint {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hdisj : Disjoint F₁ F₂) :
    traceMapLtNegOne κ Ω D ρ F₁ ∩ traceMapLtNegOne κ Ω D ρ F₂ ⊆ refractorSingularSet Ω ρ := by
  rintro x ⟨hx₁, hx₂⟩
  rcases mem_traceMapLtNegOne_iff.mp hx₁ with ⟨hx_cl, P₁, hP₁F, hP₁⟩
  rcases mem_traceMapLtNegOne_iff.mp hx₂ with ⟨-, P₂, hP₂F, hP₂⟩
  by_contra hnsing
  have hsub := subsingleton_refractorMapLtNegOne_of_notMem_singularSet hadm hρ ⟨hx_cl, hnsing⟩
  exact hdisj.le_bot ⟨hP₁F, hsub hP₁ hP₂ ▸ hP₂F⟩

/-- Traces of disjoint target sets have spherical measure zero intersection ($\kappa < -1$). -/
theorem measure_traceMapLtNegOne_inter_eq_zero_of_disjoint {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hdisj : Disjoint F₁ F₂) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (traceMapLtNegOne κ Ω D ρ F₁ ∩ traceMapLtNegOne κ Ω D ρ F₂) = 0 :=
  measure_mono_null (traceMapLtNegOne_inter_subset_singularSet_of_disjoint hadm hρ hdisj)
    (measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ)

/-- Lemma 3.6(b) for $\kappa < -1$: the collection $\mathcal{M}$ of sets
$F \subseteq \mathbb{R}^n$ whose trace $\mathcal{T}_{\mathcal{R}}(F)$ is Lebesgue-measurable
(`NullMeasurableSet` with respect to spherical measure) forms a $\sigma$-algebra. -/
@[instance_reducible]
def traceMeasurableSpaceLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) where
  MeasurableSet' F :=
    NullMeasurableSet (traceMapLtNegOne κ Ω D ρ F)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  measurableSet_empty := by
    rw [traceMapLtNegOne_empty]
    exact MeasurableSet.empty.nullMeasurableSet
  measurableSet_compl F hF := by
    rw [(compl_traceMapLtNegOne_subset hρ F).2.2]
    exact (isClosed_closure.nullMeasurableSet.diff hF).union
      (NullMeasurableSet.of_null
        (measure_traceMapLtNegOne_inter_eq_zero_of_disjoint hadm hρ disjoint_compl_left))
  measurableSet_iUnion f hf := by
    rw [traceMapLtNegOne_iUnion]
    exact NullMeasurableSet.iUnion hf

/-- Lemma 3.6(b) for $\kappa < -1$: `traceMeasurableSpaceLtNegOne` contains the
entire Borel $\sigma$-algebra on $\mathbb{R}^n$ (and hence all Borel subsets of $\overline{D}$). -/
theorem borel_le_traceMeasurableSpaceLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    borel (EuclideanSpace ℝ (Fin n)) ≤ traceMeasurableSpaceLtNegOne hadm hρ := by
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
  exact (isClosed_traceMapLtNegOne_of_isClosed hadm hρ hF).nullMeasurableSet

/-- Every Borel set $F \subseteq \mathbb{R}^n$ has a `volume.toSphere`-null-measurable trace
$\mathcal{T}_{\mathcal{R}}(F)$ in the regime $\kappa < -1$. -/
theorem nullMeasurableSet_traceMapLtNegOne_of_measurableSet {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hF : MeasurableSet F) :
    NullMeasurableSet (traceMapLtNegOne κ Ω D ρ F)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hborel : MeasurableSet[borel (EuclideanSpace ℝ (Fin n))] F := by
    rwa [← BorelSpace.measurable_eq]
  exact borel_le_traceMeasurableSpaceLtNegOne hadm hρ F hborel

/-- Lemma 3.6(a) for $-1 < \kappa < 0$: complement inclusion and decomposition
for `traceMapGtNegOne`. -/
theorem compl_traceMapGtNegOne_subset {n : ℕ} {κ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    closure Ω \ traceMapGtNegOne κ Ω D ρ F ⊆ traceMapGtNegOne κ Ω D ρ (closure D \ F) ∧
      traceMapGtNegOne κ Ω D ρ (closure D \ F) = traceMapGtNegOne κ Ω D ρ Fᶜ ∧
      traceMapGtNegOne κ Ω D ρ Fᶜ =
        (closure Ω \ traceMapGtNegOne κ Ω D ρ F) ∪
          (traceMapGtNegOne κ Ω D ρ Fᶜ ∩ traceMapGtNegOne κ Ω D ρ F) := by
  have hsub : closure Ω \ traceMapGtNegOne κ Ω D ρ F ⊆
      traceMapGtNegOne κ Ω D ρ (closure D \ F) := by
    rintro x ⟨hx_cl, hx_not⟩
    obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorGtNegOne_iff.mp hρ).2 x hx_cl
    have hP_map : P ∈ refractorMapGtNegOne κ Ω D ρ x :=
      mem_refractorMapGtNegOne_iff.mpr ⟨hPD, b, hsupp⟩
    have hPF : P ∉ F := fun hPF ↦ hx_not (mem_traceMapGtNegOne_iff.mpr ⟨hx_cl, P, hPF, hP_map⟩)
    exact mem_traceMapGtNegOne_iff.mpr ⟨hx_cl, P, ⟨hPD, hPF⟩, hP_map⟩
  have heq_compl : traceMapGtNegOne κ Ω D ρ (closure D \ F) = traceMapGtNegOne κ Ω D ρ Fᶜ := by
    rw [Set.sdiff_eq, inter_comm, traceMapGtNegOne_inter_closure_eq]
  refine ⟨hsub, heq_compl, Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_cases hxF : x ∈ traceMapGtNegOne κ Ω D ρ F
    · exact Or.inr ⟨hx, hxF⟩
    · exact Or.inl ⟨(mem_traceMapGtNegOne_iff.mp hx).1, hxF⟩
  · rintro x (hx_diff | ⟨hx_c, -⟩)
    · exact heq_compl ▸ hsub hx_diff
    · exact hx_c

/-- Disjoint target sets have traces intersecting only inside `refractorSingularSet Ω ρ`
($-1 < \kappa < 0$). -/
theorem traceMapGtNegOne_inter_subset_singularSet_of_disjoint {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hdisj : Disjoint F₁ F₂) :
    traceMapGtNegOne κ Ω D ρ F₁ ∩ traceMapGtNegOne κ Ω D ρ F₂ ⊆ refractorSingularSet Ω ρ := by
  rintro x ⟨hx₁, hx₂⟩
  rcases mem_traceMapGtNegOne_iff.mp hx₁ with ⟨hx_cl, P₁, hP₁F, hP₁⟩
  rcases mem_traceMapGtNegOne_iff.mp hx₂ with ⟨-, P₂, hP₂F, hP₂⟩
  by_contra hnsing
  have hsub := subsingleton_refractorMapGtNegOne_of_notMem_singularSet hadm hρ ⟨hx_cl, hnsing⟩
  exact hdisj.le_bot ⟨hP₁F, hsub hP₁ hP₂ ▸ hP₂F⟩

/-- Traces of disjoint target sets have spherical measure zero intersection ($-1 < \kappa < 0$). -/
theorem measure_traceMapGtNegOne_inter_eq_zero_of_disjoint {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hdisj : Disjoint F₁ F₂) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (traceMapGtNegOne κ Ω D ρ F₁ ∩ traceMapGtNegOne κ Ω D ρ F₂) = 0 :=
  measure_mono_null (traceMapGtNegOne_inter_subset_singularSet_of_disjoint hadm hρ hdisj)
    (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ)

/-- Lemma 3.6(b) for $-1 < \kappa < 0$: the collection $\mathcal{M}$ of sets
$F \subseteq \mathbb{R}^n$ whose trace $\mathcal{T}_{\mathcal{R}}(F)$ is Lebesgue-measurable forms
a $\sigma$-algebra. -/
@[instance_reducible]
def traceMeasurableSpaceGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) where
  MeasurableSet' F :=
    NullMeasurableSet (traceMapGtNegOne κ Ω D ρ F)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  measurableSet_empty := by
    rw [traceMapGtNegOne_empty]
    exact MeasurableSet.empty.nullMeasurableSet
  measurableSet_compl F hF := by
    rw [(compl_traceMapGtNegOne_subset hρ F).2.2]
    exact (isClosed_closure.nullMeasurableSet.diff hF).union
      (NullMeasurableSet.of_null
        (measure_traceMapGtNegOne_inter_eq_zero_of_disjoint hadm hρ disjoint_compl_left))
  measurableSet_iUnion f hf := by
    rw [traceMapGtNegOne_iUnion]
    exact NullMeasurableSet.iUnion hf

/-- Lemma 3.6(b) for $-1 < \kappa < 0$: `traceMeasurableSpaceGtNegOne` contains
the Borel $\sigma$-algebra on $\mathbb{R}^n$. -/
theorem borel_le_traceMeasurableSpaceGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    borel (EuclideanSpace ℝ (Fin n)) ≤ traceMeasurableSpaceGtNegOne hadm hρ := by
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
  exact (isClosed_traceMapGtNegOne_of_isClosed hadm hρ hF).nullMeasurableSet

/-- Every Borel set $F \subseteq \mathbb{R}^n$ has a `volume.toSphere`-null-measurable trace
$\mathcal{T}_{\mathcal{R}}(F)$ in the regime $-1 < \kappa < 0$. -/
theorem nullMeasurableSet_traceMapGtNegOne_of_measurableSet {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hF : MeasurableSet F) :
    NullMeasurableSet (traceMapGtNegOne κ Ω D ρ F)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hborel : MeasurableSet[borel (EuclideanSpace ℝ (Fin n))] F := by
    rwa [← BorelSpace.measurable_eq]
  exact borel_le_traceMeasurableSpaceGtNegOne hadm hρ F hborel

/-! ### Section 4: Limit refractor and trace `limsup` / `liminf` inclusions (`Lemma 3.9`) -/

/-- Lemma 3.9(a) for $\kappa < -1$: if a sequence of near-field refractors
$\rho_k$ satisfies $0 < C_1 \le \rho_k(x) \le r_0$ on $\overline{\Omega}$ and converges pointwise on
$\overline{\Omega}$ to $\rho_0$, then $\rho_0$ is also a near-field refractor with
$C_1 \le \rho_0(x) \le r_0$ on $\overline{\Omega}$. -/
theorem isNearFieldRefractorLtNegOne_of_tendsto {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x))) :
    IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ₀ ∧ ∀ x ∈ closure Ω, C₁ ≤ ρ₀ x := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hρ₀_bounds : ∀ x ∈ closure Ω, C₁ ≤ ρ₀ x ∧ ρ₀ x ≤ r₀ := fun x hx ↦
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hlim x hx)
        (Eventually.of_forall fun k ↦ hρ_lb k x hx),
      le_of_tendsto_of_tendsto (hlim x hx) tendsto_const_nhds
        (Eventually.of_forall fun k ↦ ((isNearFieldRefractorLtNegOne_iff.mp (hρ k)).1 x hx).2)⟩
  refine ⟨isNearFieldRefractorLtNegOne_iff.mpr
    ⟨fun x hx ↦ ⟨hC₁_pos.trans_le (hρ₀_bounds x hx).1, (hρ₀_bounds x hx).2⟩, fun x₀ hx₀ ↦ ?_⟩,
    fun x hx ↦ (hρ₀_bounds x hx).1⟩
  choose P hPD b hsupp using fun k ↦ (isNearFieldRefractorLtNegOne_iff.mp (hρ k)).2 x₀ hx₀
  obtain ⟨-, -, P₀, hP₀, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    supporting_oval_bounds_lt_neg_one hadm hρ hC₁_pos hρ_lb hx₀ hPD hsupp
  refine ⟨P₀, hP₀, b₀, isSupportingOvalLtNegOne_of_tendsto hκ hb₁ hb₂ tendsto_const_nhds hP_lim
    hb_lim (fun y hy ↦ (hlim y hy).comp hφ_mono.tendsto_atTop)
    ((hlim x₀ hx₀).comp hφ_mono.tendsto_atTop) (fun j ↦ hsupp (φ j))⟩

/-- Uniform-convergence specialization of `isNearFieldRefractorLtNegOne_of_tendsto`
(`Lemma 3.9(a)`). -/
theorem isNearFieldRefractorLtNegOne_of_tendstoUniformlyOn {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hunif : TendstoUniformlyOn ρ ρ₀ atTop (closure Ω)) :
    IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ₀ ∧ ∀ x ∈ closure Ω, C₁ ≤ ρ₀ x :=
  isNearFieldRefractorLtNegOne_of_tendsto hadm hρ hC₁_pos hρ_lb
    fun _ hx ↦ hunif.tendsto_at hx

/-- Lemma 3.9(b) for $\kappa < -1$: for any compact set $K \subseteq
\overline{D}$, $\limsup_{k \to \infty} \mathcal{T}_{\mathcal{R}_k}(K) \subseteq
\mathcal{T}_{\mathcal{R}}(K)$. -/
theorem limsup_traceMapLtNegOne_subset {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hK : IsCompact K) (hK_sub : K ⊆ closure D) :
    limsup (fun k ↦ traceMapLtNegOne κ Ω D (ρ k) K) atTop ⊆ traceMapLtNegOne κ Ω D ρ₀ K := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  intro x₀ hx₀_ls
  rw [Filter.mem_limsup_iff_frequently_mem] at hx₀_ls
  obtain ⟨ψ, hψ_mono, hψ_mem⟩ := Filter.extraction_of_frequently_atTop hx₀_ls
  have hx₀_cl : x₀ ∈ closure Ω := (mem_traceMapLtNegOne_iff.mp (hψ_mem 0)).1
  have hex : ∀ j, ∃ P ∈ K, ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω (ρ (ψ j)) x₀ P b := by
    intro j
    rcases mem_traceMapLtNegOne_iff.mp (hψ_mem j) with ⟨-, P, hPK, hP_map⟩
    rcases mem_refractorMapLtNegOne_iff.mp hP_map with ⟨-, b, hsupp⟩
    exact ⟨P, hPK, b, hsupp⟩
  choose P hPK b hsupp using hex
  obtain ⟨-, P₀, hP₀_K, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    exists_subseq_supporting_oval_lt_neg_one (ρ := fun j ↦ ρ (ψ j)) (x := fun _ ↦ x₀)
      hadm hK hK_sub hC₁_pos (fun _ ↦ hx₀_cl) hPK
      (fun j ↦ hρ_lb (ψ j) x₀ hx₀_cl)
      (fun j ↦ ((isNearFieldRefractorLtNegOne_iff.mp (hρ (ψ j))).1 x₀ hx₀_cl).2) hsupp
  have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
  have hsupp₀ : IsSupportingOvalLtNegOne κ Ω ρ₀ x₀ P₀ b₀ :=
    isSupportingOvalLtNegOne_of_tendsto (ρ := fun j ↦ ρ (ψ (φ j))) (x := fun _ ↦ x₀)
      hκ hb₁ hb₂ tendsto_const_nhds hP_lim hb_lim
      (fun y hy ↦ (hlim y hy).comp hcomp_mono.tendsto_atTop)
      ((hlim x₀ hx₀_cl).comp hcomp_mono.tendsto_atTop)
      (fun j ↦ hsupp (φ j))
  exact mem_traceMapLtNegOne_iff.mpr
    ⟨hx₀_cl, P₀, hP₀_K, mem_refractorMapLtNegOne_iff.mpr ⟨hK_sub hP₀_K, b₀, hsupp₀⟩⟩

/-- Lemma 3.9(c) for $\kappa < -1$: for any $G \subseteq \mathbb{R}^n$ whose
relative complement $\overline{D} \setminus G$ is closed (covering both ambient open sets $G$ and
relatively open subsets $G \subseteq \overline{D}$),
$\mathcal{T}_{\mathcal{R}}(G) \subseteq \liminf_{k \to \infty} \mathcal{T}_{\mathcal{R}_k}(G) \cup
E$, where $E = \mathrm{refractorSingularSet}\;\Omega\;\rho_0$. -/
theorem traceMapLtNegOne_subset_liminf_union_singularSet {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D G : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hG : IsClosed (closure D \ G)) :
    traceMapLtNegOne κ Ω D ρ₀ G ⊆
      liminf (fun k ↦ traceMapLtNegOne κ Ω D (ρ k) G) atTop ∪ refractorSingularSet Ω ρ₀ := by
  have hρ₀ := (isNearFieldRefractorLtNegOne_of_tendsto hadm hρ hC₁_pos hρ_lb hlim).1
  have hD_comp := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.1
  have hK_comp : IsCompact (closure D \ G) := hD_comp.of_isClosed_subset hG sdiff_subset
  intro x₀ hx₀
  by_cases hsing : x₀ ∈ refractorSingularSet Ω ρ₀
  · exact Or.inr hsing
  · refine Or.inl ?_
    by_contra hnot_li
    rw [Filter.mem_liminf_iff_eventually_mem] at hnot_li
    have hfreq : ∃ᶠ k in atTop, x₀ ∉ traceMapLtNegOne κ Ω D (ρ k) G := by
      simpa only [Filter.not_eventually] using hnot_li
    have hx₀_cl : x₀ ∈ closure Ω := (mem_traceMapLtNegOne_iff.mp hx₀).1
    have hfreq_K : ∃ᶠ k in atTop, x₀ ∈ traceMapLtNegOne κ Ω D (ρ k) (closure D \ G) :=
      hfreq.mono fun k hk ↦ (compl_traceMapLtNegOne_subset (hρ k) G).1 ⟨hx₀_cl, hk⟩
    have hx₀_K : x₀ ∈ traceMapLtNegOne κ Ω D ρ₀ (closure D \ G) :=
      limsup_traceMapLtNegOne_subset hadm hρ hC₁_pos hρ_lb hlim hK_comp sdiff_subset
        (Filter.mem_limsup_iff_frequently_mem.mpr hfreq_K)
    exact hsing (traceMapLtNegOne_inter_subset_singularSet_of_disjoint hadm hρ₀
      disjoint_sdiff_self_right ⟨hx₀, hx₀_K⟩)

/-- Ambient-open specialization of `traceMapLtNegOne_subset_liminf_union_singularSet`. -/
theorem traceMapLtNegOne_subset_liminf_union_singularSet_of_isOpen {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D G : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hG : IsOpen G) :
    traceMapLtNegOne κ Ω D ρ₀ G ⊆
      liminf (fun k ↦ traceMapLtNegOne κ Ω D (ρ k) G) atTop ∪ refractorSingularSet Ω ρ₀ :=
  traceMapLtNegOne_subset_liminf_union_singularSet hadm hρ hC₁_pos hρ_lb hlim
    (isClosed_closure.sdiff hG)

/-- Lemma 3.9(a) for $-1 < \kappa < 0$: pointwise limit stability of near-field
refractors with uniform lower bound $C_2 > 0$. -/
theorem isNearFieldRefractorGtNegOne_of_tendsto {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x))) :
    IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ₀ ∧ ∀ x ∈ closure Ω, C₂ ≤ ρ₀ x := by
  have hρ₀_bounds : ∀ x ∈ closure Ω, C₂ ≤ ρ₀ x ∧ ρ₀ x ≤ r₀ := fun x hx ↦
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hlim x hx)
        (Eventually.of_forall fun k ↦ hρ_lb k x hx),
      le_of_tendsto_of_tendsto (hlim x hx) tendsto_const_nhds
        (Eventually.of_forall fun k ↦ ((isNearFieldRefractorGtNegOne_iff.mp (hρ k)).1 x hx).2)⟩
  refine ⟨isNearFieldRefractorGtNegOne_iff.mpr
    ⟨fun x hx ↦ ⟨hC₂_pos.trans_le (hρ₀_bounds x hx).1, (hρ₀_bounds x hx).2⟩, fun x₀ hx₀ ↦ ?_⟩,
    fun x hx ↦ (hρ₀_bounds x hx).1⟩
  choose P hPD b hsupp using fun k ↦ (isNearFieldRefractorGtNegOne_iff.mp (hρ k)).2 x₀ hx₀
  obtain ⟨-, -, P₀, hP₀, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    supporting_oval_bounds_gt_neg_one hadm hρ hC₂_pos hρ_lb hx₀ hPD hsupp
  refine ⟨P₀, hP₀, b₀, isSupportingOvalGtNegOne_of_tendsto κ hb₁ hb₂ tendsto_const_nhds hP_lim
    hb_lim (fun y hy ↦ (hlim y hy).comp hφ_mono.tendsto_atTop)
    ((hlim x₀ hx₀).comp hφ_mono.tendsto_atTop) (fun j ↦ hsupp (φ j))⟩

/-- Uniform-convergence specialization of `isNearFieldRefractorGtNegOne_of_tendsto`
(`Lemma 3.9(a)`). -/
theorem isNearFieldRefractorGtNegOne_of_tendstoUniformlyOn {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hunif : TendstoUniformlyOn ρ ρ₀ atTop (closure Ω)) :
    IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ₀ ∧ ∀ x ∈ closure Ω, C₂ ≤ ρ₀ x :=
  isNearFieldRefractorGtNegOne_of_tendsto hadm hρ hC₂_pos hρ_lb
    fun _ hx ↦ hunif.tendsto_at hx

/-- Lemma 3.9(b) for $-1 < \kappa < 0$: for any compact set $K \subseteq
\overline{D}$, $\limsup_{k \to \infty} \mathcal{T}_{\mathcal{R}_k}(K) \subseteq
\mathcal{T}_{\mathcal{R}}(K)$. -/
theorem limsup_traceMapGtNegOne_subset {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hK : IsCompact K) (hK_sub : K ⊆ closure D) :
    limsup (fun k ↦ traceMapGtNegOne κ Ω D (ρ k) K) atTop ⊆ traceMapGtNegOne κ Ω D ρ₀ K := by
  intro x₀ hx₀_ls
  rw [Filter.mem_limsup_iff_frequently_mem] at hx₀_ls
  obtain ⟨ψ, hψ_mono, hψ_mem⟩ := Filter.extraction_of_frequently_atTop hx₀_ls
  have hx₀_cl : x₀ ∈ closure Ω := (mem_traceMapGtNegOne_iff.mp (hψ_mem 0)).1
  have hex : ∀ j, ∃ P ∈ K, ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω (ρ (ψ j)) x₀ P b := by
    intro j
    rcases mem_traceMapGtNegOne_iff.mp (hψ_mem j) with ⟨-, P, hPK, hP_map⟩
    rcases mem_refractorMapGtNegOne_iff.mp hP_map with ⟨-, b, hsupp⟩
    exact ⟨P, hPK, b, hsupp⟩
  choose P hPK b hsupp using hex
  obtain ⟨-, P₀, hP₀_K, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    exists_subseq_supporting_oval_gt_neg_one (ρ := fun j ↦ ρ (ψ j)) (x := fun _ ↦ x₀)
      hadm hK hK_sub hC₂_pos hPK
      (fun j ↦ hρ_lb (ψ j) x₀ hx₀_cl)
      (fun j ↦ ((isNearFieldRefractorGtNegOne_iff.mp (hρ (ψ j))).1 x₀ hx₀_cl).2) hsupp
  have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
  have hsupp₀ : IsSupportingOvalGtNegOne κ Ω ρ₀ x₀ P₀ b₀ :=
    isSupportingOvalGtNegOne_of_tendsto (ρ := fun j ↦ ρ (ψ (φ j))) (x := fun _ ↦ x₀)
      κ hb₁ hb₂ tendsto_const_nhds hP_lim hb_lim
      (fun y hy ↦ (hlim y hy).comp hcomp_mono.tendsto_atTop)
      ((hlim x₀ hx₀_cl).comp hcomp_mono.tendsto_atTop)
      (fun j ↦ hsupp (φ j))
  exact mem_traceMapGtNegOne_iff.mpr
    ⟨hx₀_cl, P₀, hP₀_K, mem_refractorMapGtNegOne_iff.mpr ⟨hK_sub hP₀_K, b₀, hsupp₀⟩⟩

/-- Lemma 3.9(c) for $-1 < \kappa < 0$: for any $G \subseteq \mathbb{R}^n$ with
`IsClosed (closure D \ G)`, $\mathcal{T}_{\mathcal{R}}(G) \subseteq \liminf_{k \to \infty}
\mathcal{T}_{\mathcal{R}_k}(G) \cup E$. -/
theorem traceMapGtNegOne_subset_liminf_union_singularSet {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D G : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hG : IsClosed (closure D \ G)) :
    traceMapGtNegOne κ Ω D ρ₀ G ⊆
      liminf (fun k ↦ traceMapGtNegOne κ Ω D (ρ k) G) atTop ∪ refractorSingularSet Ω ρ₀ := by
  have hρ₀ := (isNearFieldRefractorGtNegOne_of_tendsto hadm hρ hC₂_pos hρ_lb hlim).1
  have hD_comp := ((admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.1
  have hK_comp : IsCompact (closure D \ G) := hD_comp.of_isClosed_subset hG sdiff_subset
  intro x₀ hx₀
  by_cases hsing : x₀ ∈ refractorSingularSet Ω ρ₀
  · exact Or.inr hsing
  · refine Or.inl ?_
    by_contra hnot_li
    rw [Filter.mem_liminf_iff_eventually_mem] at hnot_li
    have hfreq : ∃ᶠ k in atTop, x₀ ∉ traceMapGtNegOne κ Ω D (ρ k) G := by
      simpa only [Filter.not_eventually] using hnot_li
    have hx₀_cl : x₀ ∈ closure Ω := (mem_traceMapGtNegOne_iff.mp hx₀).1
    have hfreq_K : ∃ᶠ k in atTop, x₀ ∈ traceMapGtNegOne κ Ω D (ρ k) (closure D \ G) :=
      hfreq.mono fun k hk ↦ (compl_traceMapGtNegOne_subset (hρ k) G).1 ⟨hx₀_cl, hk⟩
    have hx₀_K : x₀ ∈ traceMapGtNegOne κ Ω D ρ₀ (closure D \ G) :=
      limsup_traceMapGtNegOne_subset hadm hρ hC₂_pos hρ_lb hlim hK_comp sdiff_subset
        (Filter.mem_limsup_iff_frequently_mem.mpr hfreq_K)
    exact hsing (traceMapGtNegOne_inter_subset_singularSet_of_disjoint hadm hρ₀
      disjoint_sdiff_self_right ⟨hx₀, hx₀_K⟩)

/-- Ambient-open specialization of `traceMapGtNegOne_subset_liminf_union_singularSet`. -/
theorem traceMapGtNegOne_subset_liminf_union_singularSet_of_isOpen {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D G : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hG : IsOpen G) :
    traceMapGtNegOne κ Ω D ρ₀ G ⊆
      liminf (fun k ↦ traceMapGtNegOne κ Ω D (ρ k) G) atTop ∪ refractorSingularSet Ω ρ₀ :=
  traceMapGtNegOne_subset_liminf_union_singularSet hadm hρ hC₂_pos hρ_lb hlim
    (isClosed_closure.sdiff hG)

end

end Papers.arxiv_2603_10483
