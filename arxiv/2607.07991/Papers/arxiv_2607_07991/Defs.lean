module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumFree
public import PaperLib.Geometry.Convex.DifferenceBody
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Extremal Densities of Sum-Free and $\Delta$-Free Sets in Symmetric Regions

This module develops the foundational definitions and reduction lemmas for sum-free and
$\Delta$-free subsets of additive structures, probability spaces, Euclidean regions, unit spheres,
and finite subsets of $\mathbb{R}^d$.

## Main declarations

- **$\Delta$-free sets and dilation/half-space closure**:
  `IsDeltaFree`, `isDeltaFree_def`, `isDeltaFree_iff`, `not_isDeltaFree_iff`,
  `isDeltaFree_empty`, `IsDeltaFree.mono`, `IsDeltaFree.zero_notMem`,
  `IsDeltaFree.neg`, `isDeltaFree_neg_iff`, `IsDeltaFree.preimage`,
  `isDeltaFree_preimage_iff`, `isDeltaFree_image_iff`,
  `isDeltaFree_smul_set_iff`, `isSumFree_smul_set_iff`, `isDeltaFree_setOf_pos`,
  `isDeltaFree_union_neg_of_isSumFree_of_pos`, `isDeltaFree_Ioi_real`,
  `isSumFree_and_not_isDeltaFree_neg_two_one`.
- **Measure-level extremal densities**:
  `maxSumFreeDensity`, `maxDeltaFreeDensity`, nonemptiness and
  `BddAbove` lemmas (`nonempty_setOf_isSumFree_measureReal`,
  `nonempty_setOf_isDeltaFree_measureReal`,
  `bddAbove_setOf_isSumFree_measureReal`,
  `bddAbove_setOf_isDeltaFree_measureReal`), bounds
  (`maxSumFreeDensity_nonneg`, `maxDeltaFreeDensity_nonneg`,
  `maxSumFreeDensity_le_measureReal_univ`,
  `maxDeltaFreeDensity_le_measureReal_univ`, `maxSumFreeDensity_le_one`,
  `maxDeltaFreeDensity_le_one`, `measureReal_le_maxSumFreeDensity`,
  `measureReal_le_maxDeltaFreeDensity`), supremum characterizations
  (`maxSumFreeDensity_le_iff`, `maxDeltaFreeDensity_le_iff`), and
  zero/subsingleton vanishing (`maxSumFreeDensity_zero`,
  `maxDeltaFreeDensity_zero`,
  `maxSumFreeDensity_eq_zero_of_subsingleton`,
  `maxDeltaFreeDensity_eq_zero_of_subsingleton`).
- **Region, unit-sphere, and finite-set specializations**:
  `uniformRegionMeasure`, `regionSumFreeDensity`,
  `regionDeltaFreeDensity`, `isProbabilityMeasure_uniformRegionMeasure`,
  `isProbabilityMeasure_uniformRegionMeasure_of_isConvexBody`,
  `regionSumFreeDensity_eq_sSup_subset`,
  `regionDeltaFreeDensity_eq_sSup_subset`,
  `regionSumFreeDensity_le_iff_subset`,
  `regionDeltaFreeDensity_le_iff_subset`,
  `uniformRegionMeasure_ball_eq_closedBall`,
  `regionSumFreeDensity_ball_eq_closedBall`,
  `regionDeltaFreeDensity_ball_eq_closedBall`,
  `ambientUniformSphereMeasure`, `sphereSumFreeDensity`,
  `sphereDeltaFreeDensity`,
  `isProbabilityMeasure_ambientUniformSphereMeasure`,
  `sphereSumFreeDensity_eq_sSup_sphere`,
  `sphereDeltaFreeDensity_eq_sSup_sphere`,
  `sphereSumFreeDensity_le_iff_sphere`,
  `sphereDeltaFreeDensity_le_iff_sphere`,
  `uniformSphereMeasure_real_le_sphereSumFreeDensity`,
  `uniformSphereMeasure_real_le_sphereDeltaFreeDensity`,
  `regionSumFreeDensity_ball_le_sphereSumFreeDensity`,
  `uniformFinsetMeasure`, `finsetSumFreeDensity`,
  `finsetDeltaFreeDensity`, `isProbabilityMeasure_uniformFinsetMeasure`,
  `uniformFinsetMeasure_real_apply`, `card_div_le_finsetSumFreeDensity`,
  `card_div_le_finsetDeltaFreeDensity`,
  `finsetSumFreeDensity_le_iff_finset`,
  `finsetDeltaFreeDensity_le_iff_finset`.

## Source correspondence

Corresponds to `arXiv:2607.07991` (`main.tex`):
- Abstract and Section 1 (`\section{Introduction}`): sum-free and $\Delta$-free subsets
  (`Set.IsSumFree`, `IsDeltaFree`), open half-spaces (`isDeltaFree_setOf_pos`), and
  half-space symmetrization (`isDeltaFree_union_neg_of_isSumFree_of_pos`, used in the final
  subsection of Section 3).
- Section 2 (`\label{sec: proofs}`): measure-level densities `maxSumFreeDensity`
  ($\sigma(\mu)$) and `maxDeltaFreeDensity` ($\tau(\mu)$), together with the region,
  unit-sphere, and finite-subset specializations `uniformRegionMeasure`,
  `regionSumFreeDensity` ($\sigma(R)$), `regionDeltaFreeDensity`
  ($\tau(R)$), `ambientUniformSphereMeasure`, `sphereSumFreeDensity`
  ($\sigma(\mathbb{S}^{d-1})$), `sphereDeltaFreeDensity`
  ($\tau(\mathbb{S}^{d-1})$), `uniformFinsetMeasure`,
  `finsetSumFreeDensity`, and `finsetDeltaFreeDensity`.
- Section 2.5 (`\subsection{Harmonic analysis on the sphere}`): spherical shell reduction
  `regionSumFreeDensity_ball_le_sphereSumFreeDensity` reducing
  $\sigma(\mathbb{B}^d(0, 1))$ to $\sigma(\mathbb{S}^{d-1})$.

-/

@[expose] public section

namespace Papers.arxiv_2607_07991

open MeasureTheory
open scoped ENNReal Finset Pointwise

/-! ### 1. $\Delta$-free sets, homomorphisms, dilations, and half-space symmetrization -/

section AddZero

variable {G : Type*} [Add G] [Zero G]

/-- A subset `S` of a type with addition and zero is *$\Delta$-free* (`IsDeltaFree`) if there
are no `a, b, c ∈ S` satisfying `a + b + c = 0`. -/
def IsDeltaFree (S : Set G) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → a + b + c ≠ 0

theorem isDeltaFree_def (S : Set G) :
    IsDeltaFree S = ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → a + b + c ≠ 0 := rfl

@[grind =]
theorem isDeltaFree_iff {S : Set G} :
    IsDeltaFree S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → a + b + c ≠ 0 := Iff.rfl

/-- A subset fails to be $\Delta$-free if and only if it contains three elements (not necessarily
distinct) whose sum equals `0`. -/
theorem not_isDeltaFree_iff {S : Set G} :
    ¬ IsDeltaFree S ↔ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = 0 := by
  simp only [isDeltaFree_iff]; push Not; rfl

@[simp]
theorem isDeltaFree_empty : IsDeltaFree (∅ : Set G) := fun _ ha ↦ False.elim ha

/-- Being $\Delta$-free is hereditary under taking subsets. -/
theorem IsDeltaFree.mono {S T : Set G} (hTS : T ⊆ S) (hS : IsDeltaFree S) : IsDeltaFree T :=
  fun _ ha _ hb _ hc ↦ hS (hTS ha) (hTS hb) (hTS hc)

end AddZero

section AddZeroClass

variable {G : Type*} [AddZeroClass G]

/-- Every $\Delta$-free subset of an `AddZeroClass` avoids `0`. -/
theorem IsDeltaFree.zero_notMem {S : Set G} (hS : IsDeltaFree S) : (0 : G) ∉ S :=
  fun h0 ↦ hS h0 h0 h0 (by simp)

/-- Every open half-space `{x : G | 0 < f x}` defined by an additive homomorphism `f : G →+ ℝ` is
$\Delta$-free. -/
theorem isDeltaFree_setOf_pos (f : G →+ ℝ) : IsDeltaFree {x : G | 0 < f x} := by
  intro a ha b hb c hc habc
  simp only [Set.mem_ofPred_eq] at ha hb hc
  have hpos : 0 < f (a + b + c) := by rw [map_add, map_add]; linarith
  rw [habc, map_zero] at hpos
  exact lt_irrefl 0 hpos

end AddZeroClass

section HomPullback

variable {G H F : Type*} [AddZero G] [AddZero H] [FunLike F G H] [AddMonoidHomClass F G H]

/-- Pulling back a $\Delta$-free subset along any map preserving `+` and `0` yields a
$\Delta$-free subset. -/
theorem IsDeltaFree.preimage (f : F) {S : Set H} (hS : IsDeltaFree S) : IsDeltaFree (f ⁻¹' S) := by
  intro a ha b hb c hc habc
  exact hS ha hb hc (by rw [← map_add, ← map_add, habc, map_zero])

end HomPullback

section AddCommGroup

variable {G : Type*} [AddCommGroup G]

/-- Negating a $\Delta$-free subset of an additive commutative group preserves $\Delta$-freeness. -/
theorem IsDeltaFree.neg {S : Set G} (hS : IsDeltaFree S) : IsDeltaFree (-S) := by
  intro a ha b hb c hc habc
  apply hS (Set.mem_neg.mp ha) (Set.mem_neg.mp hb) (Set.mem_neg.mp hc)
  have hneg : -(a + b + c) = 0 := by simp [habc]
  rwa [show -(a + b + c) = -a + -b + -c by abel] at hneg

@[simp]
theorem isDeltaFree_neg_iff {S : Set G} : IsDeltaFree (-S) ↔ IsDeltaFree S :=
  ⟨fun h ↦ neg_neg S ▸ h.neg, IsDeltaFree.neg⟩

/-- Symmetrization of a sum-free subset contained in an open half-space: if `S ⊆ G` is sum-free and
every element of `S` has strictly positive image under `f : G →+ ℝ`, then `S ∪ -S` is
$\Delta$-free. -/
theorem isDeltaFree_union_neg_of_isSumFree_of_pos (f : G →+ ℝ) {S : Set G}
    (hS : S.IsSumFree) (hf : ∀ x ∈ S, 0 < f x) : IsDeltaFree (S ∪ -S) := by
  have hsum : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y - z ≠ 0 := fun x hx y hy z hz h ↦
    hS hx hy (sub_eq_zero.mp h ▸ hz)
  intro a ha b hb c hc habc
  rcases ha with haS | haN <;> rcases hb with hbS | hbN <;> rcases hc with hcS | hcN
  · exact isDeltaFree_setOf_pos f (hf a haS) (hf b hbS) (hf c hcS) habc
  · exact hsum a haS b hbS (-c) (Set.mem_neg.mp hcN) (by simpa [sub_neg_eq_add] using habc)
  · exact hsum a haS c hcS (-b) (Set.mem_neg.mp hbN) (by rw [← habc]; abel)
  · exact hsum (-b) (Set.mem_neg.mp hbN) (-c) (Set.mem_neg.mp hcN) a haS
      (by rw [← neg_eq_zero]; rw [← habc]; abel)
  · exact hsum b hbS c hcS (-a) (Set.mem_neg.mp haN) (by rw [← habc]; abel)
  · exact hsum (-a) (Set.mem_neg.mp haN) (-c) (Set.mem_neg.mp hcN) b hbS
      (by rw [← neg_eq_zero]; rw [← habc]; abel)
  · exact hsum (-a) (Set.mem_neg.mp haN) (-b) (Set.mem_neg.mp hbN) c hcS
      (by rw [← neg_eq_zero]; rw [← habc]; abel)
  · exact isDeltaFree_setOf_pos f (hf (-a) (Set.mem_neg.mp haN)) (hf (-b) (Set.mem_neg.mp hbN))
      (hf (-c) (Set.mem_neg.mp hcN))
      (by rw [show -a + -b + -c = -(a + b + c) by abel, habc, neg_zero])

end AddCommGroup

section AddEquivTransfer

variable {G H : Type*} [AddZeroClass G] [AddZeroClass H]

@[simp]
theorem isDeltaFree_preimage_iff (e : G ≃+ H) {S : Set H} :
    IsDeltaFree (e ⁻¹' S) ↔ IsDeltaFree S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e.toAddMonoidHom⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  exact hpre ▸ h.preimage e.symm.toAddMonoidHom

@[simp]
theorem isDeltaFree_image_iff (e : G ≃+ H) {S : Set G} :
    IsDeltaFree (e '' S) ↔ IsDeltaFree S := by
  have himg : e '' S = e.symm ⁻¹' S := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [himg, isDeltaFree_preimage_iff]

end AddEquivTransfer

section ModuleScaling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Nonzero real scalar dilation preserves and reflects `IsDeltaFree`. -/
theorem isDeltaFree_smul_set_iff {r : ℝ} (hr : r ≠ 0) {S : Set E} :
    IsDeltaFree (r • S) ↔ IsDeltaFree S := by
  let e : E ≃+ E := DistribMulAction.toAddEquiv E (Units.mk0 r hr)
  have himg : (r • S : Set E) = e '' S := by ext x; simp [e, Units.smul_def, Set.mem_smul_set]
  rw [himg, isDeltaFree_image_iff]

/-- Nonzero real scalar dilation preserves and reflects `Set.IsSumFree`. -/
theorem isSumFree_smul_set_iff {r : ℝ} (hr : r ≠ 0) {S : Set E} :
    (r • S).IsSumFree ↔ S.IsSumFree := by
  let e : E ≃+ E := DistribMulAction.toAddEquiv E (Units.mk0 r hr)
  have himg : (r • S : Set E) = e '' S := by ext x; simp [e, Units.smul_def, Set.mem_smul_set]
  rw [himg, AddEquiv.isSumFree_image_iff]

end ModuleScaling

section Benchmarks

/-- The positive open ray `(0, ∞) ⊆ ℝ` is $\Delta$-free. -/
theorem isDeltaFree_Ioi_real : IsDeltaFree (Set.Ioi (0 : ℝ)) :=
  isDeltaFree_setOf_pos (AddMonoidHom.id ℝ)

/-- Benchmark separating `Set.IsSumFree` from `IsDeltaFree` on `ℝ`: the two-point set
`{-2, 1}` is sum-free, yet not $\Delta$-free because `1 + 1 + (-2) = 0`. -/
theorem isSumFree_and_not_isDeltaFree_neg_two_one :
    ({(-2 : ℝ), 1} : Set ℝ).IsSumFree ∧ ¬ IsDeltaFree ({(-2 : ℝ), 1} : Set ℝ) := by
  refine ⟨fun a ha b hb hab ↦ ?_, not_isDeltaFree_iff.mpr
    ⟨1, Or.inr rfl, 1, Or.inr rfl, -2, Or.inl rfl, by norm_num⟩⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hab with h | h <;> norm_num at h

end Benchmarks

/-! ### 2. Measure-level extremal sum-free and $\Delta$-free densities -/

section SumFreeMeasure

variable {G : Type*} [Add G] [MeasurableSpace G]

/-- The maximal real measure `σ(μ)` of a measurable sum-free subset `S ⊆ G` under a measure `μ`. -/
noncomputable def maxSumFreeDensity (μ : Measure G) : ℝ :=
  sSup {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ S.IsSumFree ∧ μ.real S = r}

theorem maxSumFreeDensity_def (μ : Measure G) :
    maxSumFreeDensity μ =
      sSup {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ S.IsSumFree ∧ μ.real S = r} := rfl

/-- The set of real measures of measurable sum-free subsets contains `0` (witnessed by `∅`). -/
theorem nonempty_setOf_isSumFree_measureReal (μ : Measure G) :
    {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ S.IsSumFree ∧ μ.real S = r}.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, Set.isSumFree_empty, measureReal_empty⟩

/-- Under a finite measure `μ`, the real measures of measurable sum-free subsets are bounded above
by `μ.real Set.univ`. -/
theorem bddAbove_setOf_isSumFree_measureReal (μ : Measure G) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ S.IsSumFree ∧ μ.real S = r} :=
  ⟨μ.real Set.univ, fun _ ⟨S, _, _, hr⟩ ↦ hr ▸ measureReal_mono (Set.subset_univ S)⟩

/-- Every measurable sum-free subset `S ⊆ G` has real measure bounded by `maxSumFreeDensity μ` when
`μ` is a finite measure. -/
theorem measureReal_le_maxSumFreeDensity {μ : Measure G} [IsFiniteMeasure μ] {S : Set G}
    (hSm : MeasurableSet S) (hS : S.IsSumFree) :
    μ.real S ≤ maxSumFreeDensity μ :=
  le_csSup (bddAbove_setOf_isSumFree_measureReal μ) ⟨S, hSm, hS, rfl⟩

/-- The maximal sum-free density of a finite measure is nonnegative. -/
theorem maxSumFreeDensity_nonneg (μ : Measure G) [IsFiniteMeasure μ] :
    0 ≤ maxSumFreeDensity μ := by
  simpa only [measureReal_empty] using
    measureReal_le_maxSumFreeDensity (μ := μ) MeasurableSet.empty Set.isSumFree_empty

/-- The maximal sum-free density of a finite measure is at most `μ.real Set.univ`. -/
theorem maxSumFreeDensity_le_measureReal_univ (μ : Measure G) [IsFiniteMeasure μ] :
    maxSumFreeDensity μ ≤ μ.real Set.univ :=
  csSup_le (nonempty_setOf_isSumFree_measureReal μ) fun _ ⟨S, _, _, hr⟩ ↦
    hr ▸ measureReal_mono (Set.subset_univ S)

/-- Under a probability measure, `maxSumFreeDensity μ ≤ 1`. -/
theorem maxSumFreeDensity_le_one (μ : Measure G) [IsProbabilityMeasure μ] :
    maxSumFreeDensity μ ≤ 1 :=
  (maxSumFreeDensity_le_measureReal_univ μ).trans_eq probReal_univ

/-- Least-upper-bound characterization of `maxSumFreeDensity μ ≤ c` for `0 ≤ c` and finite `μ`. -/
theorem maxSumFreeDensity_le_iff {μ : Measure G} [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    maxSumFreeDensity μ ≤ c ↔ ∀ S : Set G, MeasurableSet S → S.IsSumFree → μ.real S ≤ c := by
  refine ⟨fun h S hSm hS ↦ (measureReal_le_maxSumFreeDensity hSm hS).trans h, fun h ↦ ?_⟩
  rcases (Set.eq_empty_or_nonempty
      {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ S.IsSumFree ∧ μ.real S = r}) with hemp | hne
  · rw [maxSumFreeDensity_def, hemp, Real.sSup_empty]; exact hc
  · rw [maxSumFreeDensity_def]; exact csSup_le hne fun _ ⟨S, hSm, hS, hr⟩ ↦ hr ▸ h S hSm hS

@[simp]
theorem maxSumFreeDensity_zero : maxSumFreeDensity (0 : Measure G) = 0 :=
  le_antisymm ((maxSumFreeDensity_le_measureReal_univ 0).trans_eq (by simp))
    (maxSumFreeDensity_nonneg 0)

end SumFreeMeasure

section DeltaFreeMeasure

variable {G : Type*} [Add G] [Zero G] [MeasurableSpace G]

/-- The maximal real measure `τ(μ)` of a measurable $\Delta$-free subset `S ⊆ G` under a measure
`μ`. -/
noncomputable def maxDeltaFreeDensity (μ : Measure G) : ℝ :=
  sSup {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ IsDeltaFree S ∧ μ.real S = r}

theorem maxDeltaFreeDensity_def (μ : Measure G) :
    maxDeltaFreeDensity μ =
      sSup {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ IsDeltaFree S ∧ μ.real S = r} := rfl

/-- The set of real measures of measurable $\Delta$-free subsets contains `0` (witnessed by `∅`). -/
theorem nonempty_setOf_isDeltaFree_measureReal (μ : Measure G) :
    {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ IsDeltaFree S ∧ μ.real S = r}.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, isDeltaFree_empty, measureReal_empty⟩

/-- Under a finite measure `μ`, the real measures of measurable $\Delta$-free subsets are bounded
above by `μ.real Set.univ`. -/
theorem bddAbove_setOf_isDeltaFree_measureReal (μ : Measure G) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ IsDeltaFree S ∧ μ.real S = r} :=
  ⟨μ.real Set.univ, fun _ ⟨S, _, _, hr⟩ ↦ hr ▸ measureReal_mono (Set.subset_univ S)⟩

/-- Every measurable $\Delta$-free subset `S ⊆ G` has real measure bounded by
`maxDeltaFreeDensity μ` when `μ` is a finite measure. -/
theorem measureReal_le_maxDeltaFreeDensity {μ : Measure G} [IsFiniteMeasure μ] {S : Set G}
    (hSm : MeasurableSet S) (hS : IsDeltaFree S) :
    μ.real S ≤ maxDeltaFreeDensity μ :=
  le_csSup (bddAbove_setOf_isDeltaFree_measureReal μ) ⟨S, hSm, hS, rfl⟩

/-- The maximal $\Delta$-free density of a finite measure is nonnegative. -/
theorem maxDeltaFreeDensity_nonneg (μ : Measure G) [IsFiniteMeasure μ] :
    0 ≤ maxDeltaFreeDensity μ := by
  simpa only [measureReal_empty] using
    measureReal_le_maxDeltaFreeDensity (μ := μ) MeasurableSet.empty isDeltaFree_empty

/-- The maximal $\Delta$-free density of a finite measure is at most `μ.real Set.univ`. -/
theorem maxDeltaFreeDensity_le_measureReal_univ (μ : Measure G) [IsFiniteMeasure μ] :
    maxDeltaFreeDensity μ ≤ μ.real Set.univ :=
  csSup_le (nonempty_setOf_isDeltaFree_measureReal μ) fun _ ⟨S, _, _, hr⟩ ↦
    hr ▸ measureReal_mono (Set.subset_univ S)

/-- Under a probability measure, `maxDeltaFreeDensity μ ≤ 1`. -/
theorem maxDeltaFreeDensity_le_one (μ : Measure G) [IsProbabilityMeasure μ] :
    maxDeltaFreeDensity μ ≤ 1 :=
  (maxDeltaFreeDensity_le_measureReal_univ μ).trans_eq probReal_univ

/-- Least-upper-bound characterization of `maxDeltaFreeDensity μ ≤ c` for `0 ≤ c` and finite `μ`. -/
theorem maxDeltaFreeDensity_le_iff {μ : Measure G} [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    maxDeltaFreeDensity μ ≤ c ↔ ∀ S : Set G, MeasurableSet S → IsDeltaFree S → μ.real S ≤ c := by
  refine ⟨fun h S hSm hS ↦ (measureReal_le_maxDeltaFreeDensity hSm hS).trans h, fun h ↦ ?_⟩
  rcases (Set.eq_empty_or_nonempty
      {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ IsDeltaFree S ∧ μ.real S = r}) with hemp | hne
  · rw [maxDeltaFreeDensity_def, hemp, Real.sSup_empty]; exact hc
  · rw [maxDeltaFreeDensity_def]; exact csSup_le hne fun _ ⟨S, hSm, hS, hr⟩ ↦ hr ▸ h S hSm hS

@[simp]
theorem maxDeltaFreeDensity_zero : maxDeltaFreeDensity (0 : Measure G) = 0 :=
  le_antisymm ((maxDeltaFreeDensity_le_measureReal_univ 0).trans_eq (by simp))
    (maxDeltaFreeDensity_nonneg 0)

end DeltaFreeMeasure

section SubsingletonDensity

variable {G : Type*} [AddZeroClass G] [Subsingleton G] [MeasurableSpace G]

/-- On a subsingleton additive monoid, every nonempty subset contains `0` and therefore fails to be
sum-free; hence `maxSumFreeDensity μ = 0` for any measure `μ`. -/
theorem maxSumFreeDensity_eq_zero_of_subsingleton (μ : Measure G) : maxSumFreeDensity μ = 0 := by
  have hset : {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ S.IsSumFree ∧ μ.real S = r} = {0} := by
    ext r; refine ⟨fun ⟨S, _, hS, hr⟩ ↦ ?_,
      fun hr ↦ ⟨∅, .empty, Set.isSumFree_empty, by simpa using hr.symm⟩⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using hr.symm
    · exact False.elim (hS.zero_notMem ⟨x, hx⟩ (Subsingleton.elim x 0 ▸ hx))
  rw [maxSumFreeDensity_def, hset, csSup_singleton]

/-- On a subsingleton additive monoid, every nonempty subset contains `0` and therefore fails to be
$\Delta$-free; hence `maxDeltaFreeDensity μ = 0` for any measure `μ`. -/
theorem maxDeltaFreeDensity_eq_zero_of_subsingleton (μ : Measure G) :
    maxDeltaFreeDensity μ = 0 := by
  have hset : {r : ℝ | ∃ S : Set G, MeasurableSet S ∧ IsDeltaFree S ∧ μ.real S = r} = {0} := by
    ext r; refine ⟨fun ⟨S, _, hS, hr⟩ ↦ ?_,
      fun hr ↦ ⟨∅, .empty, isDeltaFree_empty, by simpa using hr.symm⟩⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using hr.symm
    · exact False.elim (hS.zero_notMem (Subsingleton.elim x 0 ▸ hx))
  rw [maxDeltaFreeDensity_def, hset, csSup_singleton]

end SubsingletonDensity

/-! ### 3. Region, unit-sphere, and finite-set specializations -/

section EuclideanRegions

/-- The normalized Lebesgue probability measure `μ_R` on a region `R ⊆ ℝ^d`, defined as the
conditional volume measure `ProbabilityTheory.cond volume R`. -/
noncomputable def uniformRegionMeasure (d : ℕ)
    (R : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond volume R

theorem uniformRegionMeasure_def (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))) :
    uniformRegionMeasure d R = ProbabilityTheory.cond volume R := rfl

/-- The maximal sum-free volume proportion `σ(R)` of a region `R ⊆ ℝ^d`. -/
noncomputable def regionSumFreeDensity (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  maxSumFreeDensity (uniformRegionMeasure d R)

theorem regionSumFreeDensity_def (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))) :
    regionSumFreeDensity d R = maxSumFreeDensity (uniformRegionMeasure d R) := rfl

/-- The maximal $\Delta$-free volume proportion `τ(R)` of a region `R ⊆ ℝ^d`. -/
noncomputable def regionDeltaFreeDensity (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  maxDeltaFreeDensity (uniformRegionMeasure d R)

theorem regionDeltaFreeDensity_def (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))) :
    regionDeltaFreeDensity d R = maxDeltaFreeDensity (uniformRegionMeasure d R) := rfl

/-- When `R ⊆ ℝ^d` has nonzero finite Lebesgue measure, `uniformRegionMeasure d R` is a probability
measure. -/
theorem isProbabilityMeasure_uniformRegionMeasure {d : ℕ}
    {R : Set (EuclideanSpace ℝ (Fin d))} (hR₀ : volume R ≠ 0) (hR_top : volume R ≠ ∞) :
    IsProbabilityMeasure (uniformRegionMeasure d R) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite hR₀ hR_top

/-- Restriction characterization of `regionSumFreeDensity d R` for a measurable region `R`: taking
the supremum over all measurable sum-free sets in `ℝ^d` agrees with taking the supremum over
measurable sum-free subsets `S ⊆ R`. -/
theorem regionSumFreeDensity_eq_sSup_subset {d : ℕ} {R : Set (EuclideanSpace ℝ (Fin d))}
    (hRm : MeasurableSet R) :
    regionSumFreeDensity d R =
      sSup {r : ℝ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ R ∧ MeasurableSet S ∧ S.IsSumFree ∧ (uniformRegionMeasure d R).real S = r} := by
  rw [regionSumFreeDensity_def, maxSumFreeDensity_def]
  congr 1; ext r
  refine ⟨fun ⟨S, hSm, hS, hr⟩ ↦ ⟨S ∩ R, Set.inter_subset_right, hSm.inter hRm,
    hS.mono Set.inter_subset_left, ?_⟩, fun ⟨S, _, hSm, hS, hr⟩ ↦ ⟨S, hSm, hS, hr⟩⟩
  rw [← hr, uniformRegionMeasure_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_restrict_apply (hSm.inter hRm),
    measureReal_restrict_apply hSm, Set.inter_assoc, Set.inter_self]

/-- Restriction characterization of `regionDeltaFreeDensity d R` for a measurable region `R`:
taking the supremum over all measurable $\Delta$-free sets in `ℝ^d` agrees with taking the supremum
over measurable $\Delta$-free subsets `S ⊆ R`. -/
theorem regionDeltaFreeDensity_eq_sSup_subset {d : ℕ} {R : Set (EuclideanSpace ℝ (Fin d))}
    (hRm : MeasurableSet R) :
    regionDeltaFreeDensity d R =
      sSup {r : ℝ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ R ∧ MeasurableSet S ∧ IsDeltaFree S ∧ (uniformRegionMeasure d R).real S = r} := by
  rw [regionDeltaFreeDensity_def, maxDeltaFreeDensity_def]
  congr 1; ext r
  refine ⟨fun ⟨S, hSm, hS, hr⟩ ↦ ⟨S ∩ R, Set.inter_subset_right, hSm.inter hRm,
    hS.mono Set.inter_subset_left, ?_⟩, fun ⟨S, _, hSm, hS, hr⟩ ↦ ⟨S, hSm, hS, hr⟩⟩
  rw [← hr, uniformRegionMeasure_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_restrict_apply (hSm.inter hRm),
    measureReal_restrict_apply hSm, Set.inter_assoc, Set.inter_self]

private lemma uniformRegionMeasure_real_eq_div {d : ℕ}
    {R S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S) :
    (uniformRegionMeasure d R).real S = volume.real (S ∩ R) / volume.real R := by
  rw [uniformRegionMeasure_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply hSm, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def]

/-- Volume-ratio characterization of `regionSumFreeDensity d R ≤ c` over measurable sum-free
subsets `S ⊆ R` when `R` is measurable with positive finite Lebesgue volume and `0 ≤ c`. -/
theorem regionSumFreeDensity_le_iff_subset {d : ℕ} {R : Set (EuclideanSpace ℝ (Fin d))}
    (hRm : MeasurableSet R) (hR₀ : volume R ≠ 0) (hR_top : volume R ≠ ∞)
    {c : ℝ} (hc : 0 ≤ c) :
    regionSumFreeDensity d R ≤ c ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ R → MeasurableSet S → S.IsSumFree → volume.real S ≤ c * volume.real R := by
  have : IsProbabilityMeasure (uniformRegionMeasure d R) :=
    isProbabilityMeasure_uniformRegionMeasure hR₀ hR_top
  have hvol_pos : 0 < volume.real R := ENNReal.toReal_pos hR₀ hR_top
  rw [regionSumFreeDensity_def, maxSumFreeDensity_le_iff hc]
  refine ⟨fun h S hSR hSm hS ↦ ?_, fun h S hSm hS ↦ ?_⟩
  · have hle := h S hSm hS
    rwa [uniformRegionMeasure_real_eq_div hSm, Set.inter_eq_self_of_subset_left hSR,
      div_le_iff₀ hvol_pos] at hle
  · rw [uniformRegionMeasure_real_eq_div hSm, div_le_iff₀ hvol_pos]
    exact h (S ∩ R) Set.inter_subset_right (hSm.inter hRm) (hS.mono Set.inter_subset_left)

/-- Volume-ratio characterization of `regionDeltaFreeDensity d R ≤ c` over measurable $\Delta$-free
subsets `S ⊆ R` when `R` is measurable with positive finite Lebesgue volume and `0 ≤ c`. -/
theorem regionDeltaFreeDensity_le_iff_subset {d : ℕ} {R : Set (EuclideanSpace ℝ (Fin d))}
    (hRm : MeasurableSet R) (hR₀ : volume R ≠ 0) (hR_top : volume R ≠ ∞)
    {c : ℝ} (hc : 0 ≤ c) :
    regionDeltaFreeDensity d R ≤ c ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ R → MeasurableSet S → IsDeltaFree S → volume.real S ≤ c * volume.real R := by
  have : IsProbabilityMeasure (uniformRegionMeasure d R) :=
    isProbabilityMeasure_uniformRegionMeasure hR₀ hR_top
  have hvol_pos : 0 < volume.real R := ENNReal.toReal_pos hR₀ hR_top
  rw [regionDeltaFreeDensity_def, maxDeltaFreeDensity_le_iff hc]
  refine ⟨fun h S hSR hSm hS ↦ ?_, fun h S hSm hS ↦ ?_⟩
  · have hle := h S hSm hS
    rwa [uniformRegionMeasure_real_eq_div hSm, Set.inter_eq_self_of_subset_left hSR,
      div_le_iff₀ hvol_pos] at hle
  · rw [uniformRegionMeasure_real_eq_div hSm, div_le_iff₀ hvol_pos]
    exact h (S ∩ R) Set.inter_subset_right (hSm.inter hRm) (hS.mono Set.inter_subset_left)

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- In positive dimension `1 ≤ d`, the boundary unit sphere is Lebesgue-null, so the uniform region
measures on the open unit ball and the closed unit ball coincide. -/
theorem uniformRegionMeasure_ball_eq_closedBall {d : ℕ} (hd : 1 ≤ d) :
    uniformRegionMeasure d (Metric.ball 0 1) = uniformRegionMeasure d (Metric.closedBall 0 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hd
  have hnull : (volume : Measure E) (Metric.sphere (0 : E) 1) = 0 :=
    Measure.addHaar_sphere volume (0 : E) 1
  have hae : (Metric.ball (0 : E) 1 : Set E) =ᵐ[volume] Metric.closedBall (0 : E) 1 := by
    rw [← Metric.ball_union_sphere]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)).symm
  rw [uniformRegionMeasure_def, uniformRegionMeasure_def, ProbabilityTheory.cond,
    ProbabilityTheory.cond, measure_congr hae, Measure.restrict_congr_set hae]

/-- In positive dimension `1 ≤ d`, the open and closed unit balls have identical maximal sum-free
density. -/
theorem regionSumFreeDensity_ball_eq_closedBall {d : ℕ} (hd : 1 ≤ d) :
    regionSumFreeDensity d (Metric.ball 0 1) = regionSumFreeDensity d (Metric.closedBall 0 1) := by
  rw [regionSumFreeDensity_def, regionSumFreeDensity_def,
    uniformRegionMeasure_ball_eq_closedBall hd]

/-- In positive dimension `1 ≤ d`, the open and closed unit balls have identical maximal
$\Delta$-free density. -/
theorem regionDeltaFreeDensity_ball_eq_closedBall {d : ℕ} (hd : 1 ≤ d) :
    regionDeltaFreeDensity d (Metric.ball 0 1) =
      regionDeltaFreeDensity d (Metric.closedBall 0 1) := by
  rw [regionDeltaFreeDensity_def, regionDeltaFreeDensity_def,
    uniformRegionMeasure_ball_eq_closedBall hd]

/-- Every full-dimensional convex body `K ⊆ ℝ^d` has positive finite volume, so
`uniformRegionMeasure d K` is a probability measure. -/
theorem isProbabilityMeasure_uniformRegionMeasure_of_isConvexBody {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K) :
    IsProbabilityMeasure (uniformRegionMeasure d K) :=
  isProbabilityMeasure_uniformRegionMeasure hK.volume_ne_zero hK.volume_ne_top

end EuclideanRegions

section UnitSphere

/-- The uniform surface probability measure on the unit sphere `𝕊^{d-1}`, pushed forward into the
ambient space `ℝ^d` along `Subtype.val`. -/
noncomputable def ambientUniformSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val

theorem ambientUniformSphereMeasure_def (d : ℕ) :
    ambientUniformSphereMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val := rfl

/-- For every dimension `d`, `ambientUniformSphereMeasure d` is a finite measure on `ℝ^d`. -/
instance isFiniteMeasure_ambientUniformSphereMeasure (d : ℕ) :
    IsFiniteMeasure (ambientUniformSphereMeasure d) := by
  rw [ambientUniformSphereMeasure_def]; infer_instance

/-- The maximal sum-free surface density `σ(𝕊^{d-1})` on the unit sphere in `ℝ^d`. -/
noncomputable def sphereSumFreeDensity (d : ℕ) : ℝ :=
  maxSumFreeDensity (ambientUniformSphereMeasure d)

theorem sphereSumFreeDensity_def (d : ℕ) :
    sphereSumFreeDensity d = maxSumFreeDensity (ambientUniformSphereMeasure d) := rfl

/-- The maximal $\Delta$-free surface density `τ(𝕊^{d-1})` on the unit sphere in `ℝ^d`. -/
noncomputable def sphereDeltaFreeDensity (d : ℕ) : ℝ :=
  maxDeltaFreeDensity (ambientUniformSphereMeasure d)

theorem sphereDeltaFreeDensity_def (d : ℕ) :
    sphereDeltaFreeDensity d = maxDeltaFreeDensity (ambientUniformSphereMeasure d) := rfl

/-- In positive dimension `1 ≤ d`, `ambientUniformSphereMeasure d` is a probability measure on
`ℝ^d`. -/
theorem isProbabilityMeasure_ambientUniformSphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (ambientUniformSphereMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [ambientUniformSphereMeasure_def]; infer_instance

private lemma ambientUniformSphereMeasure_real_image {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    MeasurableSet (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' A) ∧
    (ambientUniformSphereMeasure d).real (Subtype.val '' A) =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A := by
  have hemb : MeasurableEmbedding
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have himg : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hAm
  refine ⟨himg, ?_⟩
  rw [ambientUniformSphereMeasure_def, map_measureReal_apply measurable_subtype_coe himg,
    Set.preimage_image_eq A Subtype.val_injective]

/-- Every Borel subset `A ⊆ 𝕊^{d-1}` whose ambient image in `ℝ^d` is sum-free has normalized
surface measure at most `sphereSumFreeDensity d`. -/
theorem uniformSphereMeasure_real_le_sphereSumFreeDensity {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A)
    (hA : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' A).IsSumFree) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      sphereSumFreeDensity d := by
  obtain ⟨himg, hreal⟩ := ambientUniformSphereMeasure_real_image hAm
  rw [← hreal, sphereSumFreeDensity_def]
  exact measureReal_le_maxSumFreeDensity himg hA

/-- Every Borel subset `A ⊆ 𝕊^{d-1}` whose ambient image in `ℝ^d` is $\Delta$-free has normalized
surface measure at most `sphereDeltaFreeDensity d`. -/
theorem uniformSphereMeasure_real_le_sphereDeltaFreeDensity {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A)
    (hA : IsDeltaFree (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' A)) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      sphereDeltaFreeDensity d := by
  obtain ⟨himg, hreal⟩ := ambientUniformSphereMeasure_real_image hAm
  rw [← hreal, sphereDeltaFreeDensity_def]
  exact measureReal_le_maxDeltaFreeDensity himg hA

/-- Intrinsic characterization of `sphereSumFreeDensity d` as the supremum of the normalized
surface measure over Borel subsets `A ⊆ 𝕊^{d-1}` whose ambient image `(↑) '' A ⊆ ℝ^d` is
sum-free. -/
theorem sphereSumFreeDensity_eq_sSup_sphere (d : ℕ) :
    sphereSumFreeDensity d =
      sSup {r : ℝ | ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        MeasurableSet A ∧ (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) '' A).IsSumFree ∧
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A = r} := by
  rw [sphereSumFreeDensity_def, maxSumFreeDensity_def]
  congr 1; ext r
  refine ⟨fun ⟨S, hSm, hS, hr⟩ ↦ ⟨Subtype.val ⁻¹' S, hSm.preimage measurable_subtype_coe,
    hS.mono (Set.image_preimage_subset Subtype.val S), ?_⟩, fun ⟨A, hAm, hA, hr⟩ ↦ ?_⟩
  · rw [← hr, ambientUniformSphereMeasure_def, map_measureReal_apply measurable_subtype_coe hSm]
  · obtain ⟨himg, hreal⟩ := ambientUniformSphereMeasure_real_image hAm
    exact ⟨Subtype.val '' A, himg, hA, hreal.trans hr⟩

/-- Intrinsic characterization of `sphereDeltaFreeDensity d` as the supremum of the normalized
surface measure over Borel subsets `A ⊆ 𝕊^{d-1}` whose ambient image `(↑) '' A ⊆ ℝ^d` is
$\Delta$-free. -/
theorem sphereDeltaFreeDensity_eq_sSup_sphere (d : ℕ) :
    sphereDeltaFreeDensity d =
      sSup {r : ℝ | ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        MeasurableSet A ∧ IsDeltaFree (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) '' A) ∧
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A = r} := by
  rw [sphereDeltaFreeDensity_def, maxDeltaFreeDensity_def]
  congr 1; ext r
  refine ⟨fun ⟨S, hSm, hS, hr⟩ ↦ ⟨Subtype.val ⁻¹' S, hSm.preimage measurable_subtype_coe,
    hS.mono (Set.image_preimage_subset Subtype.val S), ?_⟩, fun ⟨A, hAm, hA, hr⟩ ↦ ?_⟩
  · rw [← hr, ambientUniformSphereMeasure_def, map_measureReal_apply measurable_subtype_coe hSm]
  · obtain ⟨himg, hreal⟩ := ambientUniformSphereMeasure_real_image hAm
    exact ⟨Subtype.val '' A, himg, hA, hreal.trans hr⟩

/-- Intrinsic upper-bound characterization of `sphereSumFreeDensity d ≤ c` over Borel sum-free
subsets of the unit sphere for `0 ≤ c`. -/
theorem sphereSumFreeDensity_le_iff_sphere {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    sphereSumFreeDensity d ≤ c ↔
      ∀ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        MeasurableSet A →
        (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) '' A).IsSumFree →
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ c := by
  refine ⟨fun h A hAm hA ↦ (uniformSphereMeasure_real_le_sphereSumFreeDensity hAm hA).trans h,
    fun h ↦ ?_⟩
  rw [sphereSumFreeDensity_def, maxSumFreeDensity_le_iff hc]
  intro S hSm hS
  rw [ambientUniformSphereMeasure_def, map_measureReal_apply measurable_subtype_coe hSm]
  exact h (Subtype.val ⁻¹' S) (hSm.preimage measurable_subtype_coe)
    (hS.mono (Set.image_preimage_subset Subtype.val S))

/-- Intrinsic upper-bound characterization of `sphereDeltaFreeDensity d ≤ c` over Borel
$\Delta$-free subsets of the unit sphere for `0 ≤ c`. -/
theorem sphereDeltaFreeDensity_le_iff_sphere {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    sphereDeltaFreeDensity d ≤ c ↔
      ∀ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        MeasurableSet A →
        IsDeltaFree (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) '' A) →
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ c := by
  refine ⟨fun h A hAm hA ↦ (uniformSphereMeasure_real_le_sphereDeltaFreeDensity hAm hA).trans h,
    fun h ↦ ?_⟩
  rw [sphereDeltaFreeDensity_def, maxDeltaFreeDensity_le_iff hc]
  intro S hSm hS
  rw [ambientUniformSphereMeasure_def, map_measureReal_apply measurable_subtype_coe hSm]
  exact h (Subtype.val ⁻¹' S) (hSm.preimage measurable_subtype_coe)
    (hS.mono (Set.image_preimage_subset Subtype.val S))

private lemma volume_inter_ball_eq_polar {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S) :
    volume (S ∩ Metric.ball 0 1) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (d - 1)) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
            {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
              r • (u : EuclideanSpace ℝ (Fin d)) ∈ S} := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hd
  have hB : MeasurableSet (S ∩ Metric.ball (0 : E) 1) := hSm.inter measurableSet_ball
  let f : E → ℝ≥0∞ := (S ∩ Metric.ball (0 : E) 1).indicator 1
  have hf : Measurable f := measurable_one.indicator hB
  calc
    volume (S ∩ Metric.ball (0 : E) 1) = ∫⁻ x : E, f x := (lintegral_indicator_one hB).symm
    _ = ∫⁻ u : Metric.sphere (0 : E) 1,
          (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E)))
          ∂(volume : Measure E).toSphere :=
        TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf
    _ = ∫⁻ r in Set.Ioi (0 : ℝ),
          (∫⁻ u : Metric.sphere (0 : E) 1,
            ENNReal.ofReal (r ^ (d - 1)) * f (r • (u : E))
            ∂(volume : Measure E).toSphere) := by
        have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
        simp_rw [hdim]
        have hsmul_prod : Measurable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := by
          fun_prop
        have hmeas_prod : Measurable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦
            ENNReal.ofReal (p.2 ^ (d - 1)) * f (p.2 • (p.1 : E))) :=
          ((measurable_snd.pow_const (d - 1)).ennreal_ofReal).mul (hf.comp hsmul_prod)
        exact lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (d - 1)) *
            (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 | r • (u : E) ∈ S} := by
        have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
            (∫⁻ u : Metric.sphere (0 : E) 1,
              ENNReal.ofReal (r ^ (d - 1)) * f (r • (u : E))
              ∂(volume : Measure E).toSphere) =
            (Set.Iio (1 : ℝ)).indicator (fun r ↦
              ENNReal.ofReal (r ^ (d - 1)) *
                (volume : Measure E).toSphere
                  {u : Metric.sphere (0 : E) 1 | r • (u : E) ∈ S}) r := by
          intro r hr
          have hr_pos : 0 < r := hr
          have hball : ∀ u : Metric.sphere (0 : E) 1,
              r • (u : E) ∈ Metric.ball (0 : E) 1 ↔ r < 1 := fun u ↦ by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere u, mul_one,
              Real.norm_of_nonneg hr_pos.le]
          by_cases hr1 : r < 1
          · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hr1), lintegral_const_mul _ (by fun_prop)]
            congr 1
            have hray_meas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ r • (u : E)) := by
              fun_prop
            have hA_meas : MeasurableSet {u : Metric.sphere (0 : E) 1 | r • (u : E) ∈ S} :=
              hSm.preimage hray_meas
            rw [← lintegral_indicator_one hA_meas]
            refine lintegral_congr fun u ↦ ?_
            by_cases hu : r • (u : E) ∈ S
            · have hub : r • (u : E) ∈ S ∩ Metric.ball (0 : E) 1 := ⟨hu, (hball u).mpr hr1⟩
              simp [f, hub, hu]
            · have hub : r • (u : E) ∉ S ∩ Metric.ball (0 : E) 1 := fun h ↦ hu h.1
              simp [f, hub, hu]
          · rw [Set.indicator_of_notMem (by simpa using hr1)]
            have hzero : ∀ u : Metric.sphere (0 : E) 1,
                ENNReal.ofReal (r ^ (d - 1)) * f (r • (u : E)) = 0 := fun u ↦ by
              have hub : r • (u : E) ∉ S ∩ Metric.ball (0 : E) 1 :=
                fun h ↦ hr1 ((hball u).mp h.2)
              simp [f, hub]
            simp [hzero]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]

/-- **Spherical shell reduction**: in every positive dimension `1 ≤ d`, the maximal sum-free volume
density `σ(𝔹^d(0, 1))` of the open unit ball is at most the maximal sum-free surface density
`σ(𝕊^{d-1})` of the unit sphere. -/
theorem regionSumFreeDensity_ball_le_sphereSumFreeDensity {d : ℕ} (hd : 1 ≤ d) :
    regionSumFreeDensity d (Metric.ball 0 1) ≤ sphereSumFreeDensity d := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hd
  have hball_ne_zero : volume (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
  have hball_ne_top : volume (Metric.ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  set c := sphereSumFreeDensity d
  have hc_nonneg : 0 ≤ c := maxSumFreeDensity_nonneg (ambientUniformSphereMeasure d)
  rw [regionSumFreeDensity_le_iff_subset measurableSet_ball hball_ne_zero hball_ne_top hc_nonneg]
  intro S hSB hSm hS
  have hσ_ne_zero : (volume : Measure E).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hσ_ne_top : (volume : Measure E).toSphere Set.univ ≠ ∞ := measure_ne_top _ _
  have hslice : ∀ r : ℝ, 0 < r →
      (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 | r • (u : E) ∈ S} ≤
        ENNReal.ofReal c * (volume : Measure E).toSphere Set.univ := by
    intro r hr
    let A : Set (Metric.sphere (0 : E) 1) := {u | r • (u : E) ∈ S}
    have hray_meas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ r • (u : E)) := by fun_prop
    have hAm : MeasurableSet A := hSm.preimage hray_meas
    have hsub : (((↑) : Metric.sphere (0 : E) 1 → E) '' A) ⊆ r⁻¹ • S := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨r • (u : E), hu, inv_smul_smul₀ hr.ne' (u : E)⟩
    have hA_sf : (((↑) : Metric.sphere (0 : E) 1 → E) '' A).IsSumFree :=
      ((isSumFree_smul_set_iff (inv_ne_zero hr.ne')).mpr hS).mono hsub
    have henn_le : TauCeti.Probability.uniformSphereMeasure E A ≤ ENNReal.ofReal c := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (uniformSphereMeasure_real_le_sphereSumFreeDensity hAm hA_sf)
    calc
      (volume : Measure E).toSphere A
        = TauCeti.Probability.uniformSphereMeasure E A *
            (volume : Measure E).toSphere Set.univ := by
            rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
              ← ENNReal.div_eq_inv_mul, ENNReal.div_mul_cancel hσ_ne_zero hσ_ne_top]
      _ ≤ ENNReal.ofReal c * (volume : Measure E).toSphere Set.univ := by gcongr
  have hvol_ball : volume (Metric.ball (0 : E) 1) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (d - 1)) * (volume : Measure E).toSphere Set.univ := by
    have hu := volume_inter_ball_eq_polar hd (S := (Set.univ : Set E)) MeasurableSet.univ
    rwa [Set.univ_inter] at hu
  have hrad_meas : Measurable
      (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) * (volume : Measure E).toSphere Set.univ) :=
    ((measurable_id.pow_const (d - 1)).ennreal_ofReal).mul measurable_const
  have henn_ineq : volume S ≤ ENNReal.ofReal c * volume (Metric.ball (0 : E) 1) := by
    rw [← Set.inter_eq_self_of_subset_left hSB, volume_inter_ball_eq_polar hd hSm, hvol_ball,
      ← lintegral_const_mul (ENNReal.ofReal c) hrad_meas]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    calc
      ENNReal.ofReal (r ^ (d - 1)) *
          (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 | r • (u : E) ∈ S}
        ≤ ENNReal.ofReal (r ^ (d - 1)) *
            (ENNReal.ofReal c * (volume : Measure E).toSphere Set.univ) := by
          gcongr; exact hslice r hr.1
      _ = ENNReal.ofReal c * (ENNReal.ofReal (r ^ (d - 1)) *
            (volume : Measure E).toSphere Set.univ) := by ring
  calc
    volume.real S ≤ (ENNReal.ofReal c * volume (Metric.ball (0 : E) 1)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_ne_top) henn_ineq
    _ = c * volume.real (Metric.ball (0 : E) 1) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg, measureReal_def]

end UnitSphere

section FiniteSubsets

/-- The normalized counting measure on a finite subset `D : Finset E`, assigning mass `(#D)⁻¹` to
each point of `D`. -/
noncomputable def uniformFinsetMeasure {E : Type*} [MeasurableSpace E] (D : Finset E) :
    Measure E :=
  ((D.card : ℝ≥0∞)⁻¹) • ∑ x ∈ D, Measure.dirac x

theorem uniformFinsetMeasure_def {E : Type*} [MeasurableSpace E] (D : Finset E) :
    uniformFinsetMeasure D = ((D.card : ℝ≥0∞)⁻¹) • ∑ x ∈ D, Measure.dirac x := rfl

/-- The maximal sum-free proportion `σ(D)` of a finite subset `D ⊆ ℝ^d` under its uniform counting
measure. -/
noncomputable def finsetSumFreeDensity (d : ℕ) (D : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  maxSumFreeDensity (uniformFinsetMeasure D)

theorem finsetSumFreeDensity_def (d : ℕ) (D : Finset (EuclideanSpace ℝ (Fin d))) :
    finsetSumFreeDensity d D = maxSumFreeDensity (uniformFinsetMeasure D) := rfl

/-- The maximal $\Delta$-free proportion `τ(D)` of a finite subset `D ⊆ ℝ^d` under its uniform
counting measure. -/
noncomputable def finsetDeltaFreeDensity (d : ℕ) (D : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  maxDeltaFreeDensity (uniformFinsetMeasure D)

theorem finsetDeltaFreeDensity_def (d : ℕ) (D : Finset (EuclideanSpace ℝ (Fin d))) :
    finsetDeltaFreeDensity d D = maxDeltaFreeDensity (uniformFinsetMeasure D) := rfl

/-- For every nonempty finite subset `D`, `uniformFinsetMeasure D` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinsetMeasure {E : Type*} [MeasurableSpace E]
    {D : Finset E} (hD : D.Nonempty) :
    IsProbabilityMeasure (uniformFinsetMeasure D) where
  measure_univ := by
    have hcard_ne_zero : (D.card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hD).ne'
    have hcard_ne_top : (D.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top D.card
    rw [uniformFinsetMeasure_def, smul_apply, sum_apply, smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top

/-- On a measurable space with measurable singletons, the real measure of an arbitrary subset
`S ⊆ E` under `uniformFinsetMeasure D` equals `#(D.filter (· ∈ S)) / #D`. -/
theorem uniformFinsetMeasure_real_apply {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (D : Finset E) (S : Set E) [DecidablePred (· ∈ S)] :
    (uniformFinsetMeasure D).real S = ((D.filter (· ∈ S)).card : ℝ) / (D.card : ℝ) := by
  have hsum : (∑ x ∈ D, Measure.dirac x) S = ((D.filter (· ∈ S)).card : ℝ≥0∞) := by
    rw [sum_apply, Finset.card_filter]
    simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [measureReal_def, uniformFinsetMeasure_def, smul_apply, smul_eq_mul, hsum,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    inv_mul_eq_div]

/-- Every sum-free subset `A ⊆ D` of a nonempty finite set `D ⊆ ℝ^d` satisfies
`#A / #D ≤ finsetSumFreeDensity d D`. -/
theorem card_div_le_finsetSumFreeDensity {d : ℕ} {D A : Finset (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (hAD : A ⊆ D) (hA : (A : Set (EuclideanSpace ℝ (Fin d))).IsSumFree) :
    (A.card : ℝ) / (D.card : ℝ) ≤ finsetSumFreeDensity d D := by
  classical
  have : IsProbabilityMeasure (uniformFinsetMeasure D) :=
    isProbabilityMeasure_uniformFinsetMeasure hD
  have hle := measureReal_le_maxSumFreeDensity (μ := uniformFinsetMeasure D) A.measurableSet hA
  have hfilter : D.filter (· ∈ (A : Set (EuclideanSpace ℝ (Fin d)))) = A := by
    ext x; simp only [Finset.mem_filter, Finset.mem_coe]; exact ⟨And.right, fun h ↦ ⟨hAD h, h⟩⟩
  rwa [uniformFinsetMeasure_real_apply D (A : Set (EuclideanSpace ℝ (Fin d))), hfilter,
    ← finsetSumFreeDensity_def] at hle

/-- Every $\Delta$-free subset `A ⊆ D` of a nonempty finite set `D ⊆ ℝ^d` satisfies
`#A / #D ≤ finsetDeltaFreeDensity d D`. -/
theorem card_div_le_finsetDeltaFreeDensity {d : ℕ} {D A : Finset (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (hAD : A ⊆ D) (hA : IsDeltaFree (A : Set (EuclideanSpace ℝ (Fin d)))) :
    (A.card : ℝ) / (D.card : ℝ) ≤ finsetDeltaFreeDensity d D := by
  classical
  have : IsProbabilityMeasure (uniformFinsetMeasure D) :=
    isProbabilityMeasure_uniformFinsetMeasure hD
  have hle := measureReal_le_maxDeltaFreeDensity (μ := uniformFinsetMeasure D) A.measurableSet hA
  have hfilter : D.filter (· ∈ (A : Set (EuclideanSpace ℝ (Fin d)))) = A := by
    ext x; simp only [Finset.mem_filter, Finset.mem_coe]; exact ⟨And.right, fun h ↦ ⟨hAD h, h⟩⟩
  rwa [uniformFinsetMeasure_real_apply D (A : Set (EuclideanSpace ℝ (Fin d))), hfilter,
    ← finsetDeltaFreeDensity_def] at hle

/-- Combinatorial characterization of `finsetSumFreeDensity d D ≤ c` for a nonempty finite set
`D ⊆ ℝ^d` and `0 ≤ c` in terms of sum-free subsets `A ⊆ D`. -/
theorem finsetSumFreeDensity_le_iff_finset {d : ℕ} {D : Finset (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    finsetSumFreeDensity d D ≤ c ↔
      ∀ A ⊆ D, (A : Set (EuclideanSpace ℝ (Fin d))).IsSumFree →
        (A.card : ℝ) / (D.card : ℝ) ≤ c := by
  classical
  have : IsProbabilityMeasure (uniformFinsetMeasure D) :=
    isProbabilityMeasure_uniformFinsetMeasure hD
  refine ⟨fun h A hAD hA ↦ (card_div_le_finsetSumFreeDensity hD hAD hA).trans h, fun h ↦ ?_⟩
  rw [finsetSumFreeDensity_def, maxSumFreeDensity_le_iff hc]
  intro S _ hS; rw [uniformFinsetMeasure_real_apply D S]
  exact h (D.filter (· ∈ S)) (Finset.filter_subset _ D)
    (hS.mono fun _ hx ↦ (Finset.mem_filter.mp hx).2)

/-- Combinatorial characterization of `finsetDeltaFreeDensity d D ≤ c` for a nonempty finite set
`D ⊆ ℝ^d` and `0 ≤ c` in terms of $\Delta$-free subsets `A ⊆ D`. -/
theorem finsetDeltaFreeDensity_le_iff_finset {d : ℕ} {D : Finset (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    finsetDeltaFreeDensity d D ≤ c ↔
      ∀ A ⊆ D, IsDeltaFree (A : Set (EuclideanSpace ℝ (Fin d))) →
        (A.card : ℝ) / (D.card : ℝ) ≤ c := by
  classical
  have : IsProbabilityMeasure (uniformFinsetMeasure D) :=
    isProbabilityMeasure_uniformFinsetMeasure hD
  refine ⟨fun h A hAD hA ↦ (card_div_le_finsetDeltaFreeDensity hD hAD hA).trans h, fun h ↦ ?_⟩
  rw [finsetDeltaFreeDensity_def, maxDeltaFreeDensity_le_iff hc]
  intro S _ hS; rw [uniformFinsetMeasure_real_apply D S]
  exact h (D.filter (· ∈ S)) (Finset.filter_subset _ D)
    (hS.mono fun _ hx ↦ (Finset.mem_filter.mp hx).2)

end FiniteSubsets

end Papers.arxiv_2607_07991
